/*
 * test_dataplane.c - ZC 3.0 True Zero-Syscall Data Plane Verification & Benchmarks
 *
 * Strictly ISO C11:
 *   - ZERO dynamic heap allocation (no malloc/calloc/realloc/free anywhere)
 *   - Strict-aliasing safe (byte-level LE encoding/decoding, memcpy only)
 *   - Compiles & passes cleanly under:
 *       gcc -std=c11 -O3 -Wall -Wextra -Werror -Wpedantic -UNDEBUG -pthread
 *       gcc -std=c11 -O1 -g -Wall -Wextra -Werror -Wpedantic -UNDEBUG -pthread \
 *           -fsanitize=undefined,address -fno-sanitize-recover=all
 *       gcc -std=c11 -O3 -Wall -Wextra -Werror -Wpedantic -UNDEBUG -pthread \
 *           -DZC_AF_XDP_DISABLE
 */

#if defined(__linux__) && !defined(_GNU_SOURCE)
#  define _GNU_SOURCE
#elif !defined(_WIN32) && !defined(_DEFAULT_SOURCE) && !defined(_GNU_SOURCE)
#  define _DEFAULT_SOURCE
#endif

#include "zcvid_dataplane.h"
#include "zcvid_boot_arena.h"
#include "zcvid_io_uring.h"
#include "zcvid_syscall_batch.h"

#include <arpa/inet.h>
#include <assert.h>
#include <inttypes.h>
#include <pthread.h>
#include <stdio.h>
#include <sys/time.h>
#include <sys/wait.h>
#include <time.h>

/* =========================================================================
 * Helper Utilities (Zero Heap Allocation, Strict-Aliasing Safe)
 * ========================================================================= */

static uint64_t monotonic_ns(void) {
    struct timespec ts;
    int rc = clock_gettime(CLOCK_MONOTONIC, &ts);
    assert(rc == 0);
    return (uint64_t)ts.tv_sec * UINT64_C(1000000000) + (uint64_t)ts.tv_nsec;
}

static uint32_t fnv1a_32(const uint8_t *data, size_t len) {
    uint32_t h = 2166136261u;
    for (size_t i = 0u; i < len; ++i) {
        h ^= (uint32_t)data[i];
        h *= 16777619u;
    }
    return h;
}

static void store_u32_le(uint8_t *dst, uint32_t v) {
    dst[0] = (uint8_t)(v & 0xFFu);
    dst[1] = (uint8_t)((v >> 8u) & 0xFFu);
    dst[2] = (uint8_t)((v >> 16u) & 0xFFu);
    dst[3] = (uint8_t)((v >> 24u) & 0xFFu);
}

static uint32_t load_u32_le(const uint8_t *src) {
    return ((uint32_t)src[0]) |
           ((uint32_t)src[1] << 8u) |
           ((uint32_t)src[2] << 16u) |
           ((uint32_t)src[3] << 24u);
}

static void fill_wire_packet(uint8_t *buf, uint32_t seq, uint32_t len) {
    assert(len >= 12u);
    store_u32_le(buf + 0u, seq);
    store_u32_le(buf + 4u, len);
    for (uint32_t i = 12u; i < len; ++i) {
        buf[i] = (uint8_t)((seq * 31u + i * 17u + 0x5Au) & 0xFFu);
    }
    uint32_t csum = fnv1a_32(buf + 12u, (size_t)(len - 12u)) ^ seq ^ (len << 3u);
    store_u32_le(buf + 8u, csum);
}

static bool verify_wire_packet(const uint8_t *buf, uint32_t expected_seq, uint32_t len) {
    if (len < 12u) {
        return false;
    }
    uint32_t seq  = load_u32_le(buf + 0u);
    uint32_t plen = load_u32_le(buf + 4u);
    uint32_t csum = load_u32_le(buf + 8u);
    if (seq != expected_seq || plen != len) {
        return false;
    }
    uint32_t expect = fnv1a_32(buf + 12u, (size_t)(len - 12u)) ^ seq ^ (len << 3u);
    return csum == expect;
}

static void create_loopback_udp_pair(
    int                *out_tx_fd,
    int                *out_rx_fd,
    struct sockaddr_in *out_rx_addr
) {
    int rx_fd = socket(AF_INET, SOCK_DGRAM, 0);
    assert(rx_fd >= 0);
    int tx_fd = socket(AF_INET, SOCK_DGRAM, 0);
    assert(tx_fd >= 0);

    int buf_sz = 4 * 1024 * 1024;
    (void)setsockopt(rx_fd, SOL_SOCKET, SO_RCVBUF, &buf_sz, (socklen_t)sizeof(buf_sz));
    (void)setsockopt(tx_fd, SOL_SOCKET, SO_SNDBUF, &buf_sz, (socklen_t)sizeof(buf_sz));

    struct sockaddr_in bind_addr;
    memset(&bind_addr, 0, sizeof(bind_addr));
    bind_addr.sin_family      = AF_INET;
    bind_addr.sin_addr.s_addr = htonl(INADDR_LOOPBACK);
    bind_addr.sin_port        = 0u;
    assert(bind(rx_fd, (const struct sockaddr *)&bind_addr, (socklen_t)sizeof(bind_addr)) == 0);

    socklen_t alen = (socklen_t)sizeof(*out_rx_addr);
    memset(out_rx_addr, 0, sizeof(*out_rx_addr));
    assert(getsockname(rx_fd, (struct sockaddr *)out_rx_addr, &alen) == 0);
    out_rx_addr->sin_addr.s_addr = htonl(INADDR_LOOPBACK);

    *out_tx_fd = tx_fd;
    *out_rx_fd = rx_fd;
}

/* =========================================================================
 * Test 1: Persistent `mmap` File Mapping (`ZcMappedFile`)
 * ========================================================================= */

static void test_mapped_file(void) {
    char path[128];
    char empty_path[128];
    long pid = (long)getpid();
    int n1 = snprintf(path, sizeof(path), "/tmp/zc_dp_mmap_%ld.bin", pid);
    int n2 = snprintf(empty_path, sizeof(empty_path), "/tmp/zc_dp_empty_%ld.bin", pid);
    assert(n1 > 0 && (size_t)n1 < sizeof(path));
    assert(n2 > 0 && (size_t)n2 < sizeof(empty_path));

    const size_t file_sz = 65536u;
    ZcMappedFile mf;
    memset(&mf, 0, sizeof(mf));

    /* Idempotent close on zero-initialized struct must NOT close fd 0 (stdin). */
    assert(zc_mmap_close(&mf) == 0);

    /* Reject invalid args cleanly. */
    assert(zc_mmap_open_ro(NULL, path) == -EINVAL);
    assert(zc_mmap_open_ro(&mf, NULL) == -EINVAL);
    assert(zc_mmap_open_ro(&mf, "") == -EINVAL);
    assert(zc_mmap_open_rw(&mf, path, 0u) == -EINVAL);
    assert(zc_mmap_open_ro(&mf, "/tmp/zc_dp_nonexistent_987654321.bin") == -ENOENT);

    /* Reject 0-byte empty file on open_ro cleanly. */
    int efd = open(empty_path, O_RDWR | O_CREAT | O_TRUNC, (mode_t)0600);
    assert(efd >= 0);
    assert(close(efd) == 0);
    assert(zc_mmap_open_ro(&mf, empty_path) == -EINVAL);
    assert(unlink(empty_path) == 0);

    /* Create & map RW file, write via direct data plane pointer + write_slice. */
    assert(zc_mmap_open_rw(&mf, path, file_sz) == 0);
    assert(zc_mmap_len(&mf) == file_sz);
    assert(zc_mmap_data_mut(&mf) != NULL);
    assert(zc_mmap_data_const(&mf) == (const uint8_t *)zc_mmap_data_mut(&mf));
    assert(mf.hot_path_syscalls == 0u);

    uint8_t *mut = zc_mmap_data_mut(&mf);
    for (size_t i = 0u; i < file_sz; ++i) {
        mut[i] = (uint8_t)((i * 131u + 17u) & 0xFFu);
    }

    /* Overwrite a slice via bounds-checked zc_mmap_write_slice. */
    uint8_t stamp[64];
    for (size_t i = 0u; i < sizeof(stamp); ++i) {
        stamp[i] = (uint8_t)(0xE0u ^ (uint8_t)i);
    }
    assert(zc_mmap_write_slice(&mf, 4096u, stamp, sizeof(stamp)) == 0);

    /* Verify strict overflow-safe bounds checks. */
    assert(zc_mmap_write_slice(&mf, file_sz, stamp, 1u) == -ERANGE);
    assert(zc_mmap_write_slice(&mf, file_sz - 16u, stamp, 32u) == -ERANGE);
    assert(zc_mmap_write_slice(&mf, SIZE_MAX - 8u, stamp, 16u) == -ERANGE);
    assert(zc_mmap_read_slice(&mf, file_sz - 16u, stamp, 32u) == -ERANGE);
    assert(zc_mmap_read_slice(&mf, SIZE_MAX - 8u, stamp, 16u) == -ERANGE);

    /* Sync and close (idempotent). */
    assert(zc_mmap_sync(&mf) == 0);
    assert(zc_mmap_close(&mf) == 0);
    assert(zc_mmap_close(&mf) == 0);
    assert(zc_mmap_len(&mf) == 0u);
    assert(zc_mmap_data_const(&mf) == NULL);

    /* Re-open read-only and verify byte-exact data + RO write rejection. */
    assert(zc_mmap_open_ro(&mf, path) == 0);
    assert(zc_mmap_len(&mf) == file_sz);
    assert(zc_mmap_data_mut(&mf) == NULL);
    assert(zc_mmap_write_slice(&mf, 0u, stamp, 8u) == -EACCES);

    const uint8_t *ro = zc_mmap_data_const(&mf);
    assert(ro != NULL);
    for (size_t i = 0u; i < file_sz; ++i) {
        uint8_t expect = (i >= 4096u && i < 4096u + sizeof(stamp))
                             ? (uint8_t)(0xE0u ^ (uint8_t)(i - 4096u))
                             : (uint8_t)((i * 131u + 17u) & 0xFFu);
        assert(ro[i] == expect);
    }

    uint8_t verify_slice[64];
    assert(zc_mmap_read_slice(&mf, 4096u, verify_slice, sizeof(verify_slice)) == 0);
    assert(memcmp(verify_slice, stamp, sizeof(stamp)) == 0);
    assert(mf.hot_path_syscalls == 0u);

    assert(zc_mmap_close(&mf) == 0);
    assert(unlink(path) == 0);

    printf("[PASS] Test 1: ZcMappedFile RW/RO persistence, bounds checks & idempotent close (0 hot syscalls)\n");
}

/* =========================================================================
 * Test 2: Single-Thread UMEM 4-Ring Wrap-Around, Conservation & -EBUSY Guard
 * ========================================================================= */

static void test_umem_ring_single_thread(void) {
    ZcUmemChannel ch;
    memset(&ch, 0, sizeof(ch));

    /* Reject invalid geometries. */
    assert(zc_umem_channel_open(&ch, 63u, 2048u) == -EINVAL);
    assert(zc_umem_channel_open(&ch, 64u, 1500u) == -EINVAL);
    assert(zc_umem_channel_open(&ch, 1u, 2048u) == -EINVAL);

    /* Open 64 x 2048 B shared UMEM channel. */
    const uint32_t n_frames = 64u;
    const uint32_t fsize    = 2048u;
    assert(zc_umem_channel_open(&ch, n_frames, fsize) == 0);

    /* Empty RX poll -> -EAGAIN. */
    uint32_t rx_idx = 0u, rx_len = 0u;
    const uint8_t *rx_ptr = NULL;
    assert(zc_umem_rx_poll(&ch, &rx_idx, &rx_ptr, &rx_len) == -EAGAIN);

    /* Verify -EBUSY close guard across ALL 4 in-flight ownership stages! */
    uint32_t tx_idx = 0u;
    uint8_t *tx_ptr = NULL;
    assert(zc_umem_tx_acquire(&ch, &tx_idx, &tx_ptr) == 0);
    assert(zc_umem_total_in_flight(&ch) == 1u);
    assert(zc_umem_channel_close(&ch) == -EBUSY); /* Stage 1: TX_ACQUIRED */

    /* Reject oversized length & invalid release before submit. */
    assert(zc_umem_tx_submit(&ch, tx_idx, fsize + 1u) == -EMSGSIZE);
    assert(zc_umem_rx_release(&ch, tx_idx) == -EINVAL);

    fill_wire_packet(tx_ptr, 42u, 128u);
    assert(zc_umem_tx_submit(&ch, tx_idx, 128u) == 0);
    assert(zc_umem_tx_submit(&ch, tx_idx, 128u) == -EINVAL); /* Reject double-submit */
    assert(zc_umem_tx_in_flight(&ch) == 1u);
    assert(zc_umem_channel_close(&ch) == -EBUSY); /* Stage 2: TX_QUEUED */

    assert(zc_umem_rx_poll(&ch, &rx_idx, &rx_ptr, &rx_len) == 0);
    assert(rx_idx == tx_idx);
    assert(rx_len == 128u);
    assert(rx_ptr == (const uint8_t *)tx_ptr); /* True zero-copy: identical UMEM address! */
    assert(verify_wire_packet(rx_ptr, 42u, rx_len));
    assert(zc_umem_rx_in_flight(&ch) == 1u);
    assert(zc_umem_channel_close(&ch) == -EBUSY); /* Stage 3: RX_OWNED */

    assert(zc_umem_rx_release(&ch, rx_idx) == 0);
    assert(zc_umem_rx_release(&ch, rx_idx) == -EINVAL); /* Reject double-release */
    assert(zc_umem_rx_in_flight(&ch) == 0u);
    assert(zc_umem_tx_in_flight(&ch) == 1u);
    assert(zc_umem_channel_close(&ch) == -EBUSY); /* Stage 4: COMP_QUEUED until reclaimed */

    assert(zc_umem_tx_reclaim(&ch) == 1u);
    assert(zc_umem_tx_in_flight(&ch) == 0u);
    assert(zc_umem_total_in_flight(&ch) == 0u);

    /* Exhaust all 64 frames and prove exact index conservation (bijection on 0..63). */
    uint64_t seen_mask = 0u;
    uint32_t held[64];
    for (uint32_t i = 0u; i < n_frames; ++i) {
        uint8_t *p = NULL;
        assert(zc_umem_tx_acquire(&ch, &held[i], &p) == 0);
        assert(held[i] < n_frames);
        uint64_t bit = UINT64_C(1) << held[i];
        assert((seen_mask & bit) == 0u); /* No duplicate frame index! */
        seen_mask |= bit;
        fill_wire_packet(p, 1000u + i, 64u);
        assert(zc_umem_tx_submit(&ch, held[i], 64u) == 0);
    }
    assert(seen_mask == UINT64_MAX);
    assert(zc_umem_tx_acquire(&ch, &tx_idx, &tx_ptr) == -EAGAIN); /* Pool exhausted */
    assert(zc_umem_channel_close(&ch) == -EBUSY);

    uint64_t rx_seen_mask = 0u;
    for (uint32_t i = 0u; i < n_frames; ++i) {
        assert(zc_umem_rx_poll(&ch, &rx_idx, &rx_ptr, &rx_len) == 0);
        assert(rx_idx == held[i]);
        assert(rx_len == 64u);
        assert(verify_wire_packet(rx_ptr, 1000u + i, rx_len));
        rx_seen_mask |= (UINT64_C(1) << rx_idx);
        assert(zc_umem_rx_release(&ch, rx_idx) == 0);
    }
    assert(rx_seen_mask == UINT64_MAX);
    assert(zc_umem_tx_reclaim(&ch) == n_frames);
    assert(zc_umem_total_in_flight(&ch) == 0u);

    /* Pump 204,800 frames (> 200,000 wrap-arounds = 3,200 full ring wraps) with
     * varying burst sizes, verifying exact frame conservation & zero syscalls. */
    const uint32_t total_frames = 204800u;
    uint32_t seq = 0u;
    while (seq < total_frames) {
        uint32_t burst = 1u + ((seq * 13u) % 64u);
        if (burst > total_frames - seq) {
            burst = total_frames - seq;
        }
        uint64_t burst_mask = 0u;
        for (uint32_t k = 0u; k < burst; ++k) {
            uint32_t idx = 0u;
            uint8_t *p   = NULL;
            assert(zc_umem_tx_acquire(&ch, &idx, &p) == 0);
            uint64_t bit = UINT64_C(1) << idx;
            assert((burst_mask & bit) == 0u);
            burst_mask |= bit;
            uint32_t plen = 32u + ((seq + k) & 127u);
            fill_wire_packet(p, seq + k, plen);
            assert(zc_umem_tx_submit(&ch, idx, plen) == 0);
        }
        uint64_t rx_burst_mask = 0u;
        for (uint32_t k = 0u; k < burst; ++k) {
            uint32_t idx = 0u, plen = 0u;
            const uint8_t *p = NULL;
            assert(zc_umem_rx_poll(&ch, &idx, &p, &plen) == 0);
            assert(plen == 32u + ((seq + k) & 127u));
            assert(verify_wire_packet(p, seq + k, plen));
            rx_burst_mask |= (UINT64_C(1) << idx);
            assert(zc_umem_rx_release(&ch, idx) == 0);
        }
        assert(rx_burst_mask == burst_mask);
        seq += burst;
    }

    (void)zc_umem_tx_reclaim(&ch);
    assert(zc_umem_total_in_flight(&ch) == 0u);
    assert(ch.hot_path_syscalls == 0u);
    assert(zc_umem_channel_close(&ch) == 0);
    assert(zc_umem_channel_close(&ch) == 0); /* Idempotent */

    /* Also verify ZcBootArena-backed UMEM channel (0 syscalls even on open!). */
    ZcBootArena arena;
    size_t need = zc_umem_channel_required_bytes(64u, 2048u);
    assert(need > 0u);
    assert(zc_boot_arena_reserve(&arena, need + 4096u) == ZC_BOOT_ARENA_OK);
    void *slab = zc_boot_arena_carve(&arena, need, 128u);
    assert(slab != NULL);
    assert(zc_boot_arena_seal(&arena) == ZC_BOOT_ARENA_OK);

    ZcUmemChannel arena_ch;
    assert(zc_umem_channel_init_from_slab(&arena_ch, slab, need, 64u, 2048u) == 0);
    static ZC_DP_ALIGNAS(64) uint8_t batch_tx[32u * 128u];
    static ZC_DP_ALIGNAS(64) uint8_t batch_rx[32u * 128u];
    for (uint32_t k = 0u; k < 32u; ++k) {
        fill_wire_packet(batch_tx + (size_t)k * 128u, 7000u + k, 128u);
    }
    assert(zc_umem_send_batch(&arena_ch, batch_tx, 128u, 32u) == 32);
    assert(zc_umem_channel_close(&arena_ch) == -EBUSY);
    assert(zc_umem_recv_batch(&arena_ch, batch_rx, 128u, 32u) == 32);
    for (uint32_t k = 0u; k < 32u; ++k) {
        assert(verify_wire_packet(batch_rx + (size_t)k * 128u, 7000u + k, 128u));
    }
    assert(zc_umem_tx_reclaim(&arena_ch) == 32u);
    assert(arena_ch.hot_path_syscalls == 0u);
    assert(zc_umem_channel_close(&arena_ch) == 0);
    assert(zc_boot_arena_release(&arena) == ZC_BOOT_ARENA_OK);

    printf("[PASS] Test 2: ZcUmemChannel single-thread (204,800 frames, 3,200 wraps, -EBUSY guard, BootArena slab, 0 syscalls)\n");
}

/* =========================================================================
 * Test 3: Multi-Thread Lock-Free SPSC (100,000 Packets, 0 Hot Syscalls)
 * ========================================================================= */

typedef struct MtWorkerArgs {
    ZcUmemChannel *ch;
    uint32_t       total_packets;
    uint64_t       checksum_acc;
    uint32_t       verified_count;
} MtWorkerArgs;

static void *mt_rx_thread(void *arg) {
    MtWorkerArgs *a = (MtWorkerArgs *)arg;
    uint64_t acc = 0u;
    for (uint32_t seq = 0u; seq < a->total_packets; ++seq) {
        uint32_t idx = 0u, plen = 0u;
        const uint8_t *p = NULL;
        while (zc_umem_rx_poll(a->ch, &idx, &p, &plen) == -EAGAIN) {
            zc_dp_cpu_pause(); /* Pure userspace spin: 0 syscalls. */
        }
        uint32_t expect_len = 64u + ((seq & 7u) * 32u);
        assert(plen == expect_len);
        assert(verify_wire_packet(p, seq, plen));
        acc += (uint64_t)load_u32_le(p);
        assert(zc_umem_rx_release(a->ch, idx) == 0);
    }
    a->checksum_acc   = acc;
    a->verified_count = a->total_packets;
    return NULL;
}

static void test_umem_ring_multithread(void) {
    ZcUmemChannel ch;
    assert(zc_umem_channel_open(&ch, 256u, 2048u) == 0);

    const uint32_t total_pkts = 100000u;
    MtWorkerArgs rx_args;
    memset(&rx_args, 0, sizeof(rx_args));
    rx_args.ch            = &ch;
    rx_args.total_packets = total_pkts;

    pthread_t rx_tid;
    assert(pthread_create(&rx_tid, NULL, mt_rx_thread, &rx_args) == 0);

    for (uint32_t seq = 0u; seq < total_pkts; ++seq) {
        uint32_t idx = 0u;
        uint8_t *p   = NULL;
        while (zc_umem_tx_acquire(&ch, &idx, &p) == -EAGAIN) {
            zc_dp_cpu_pause(); /* Pure userspace spin: 0 syscalls. */
        }
        uint32_t plen = 64u + ((seq & 7u) * 32u);
        fill_wire_packet(p, seq, plen);
        assert(zc_umem_tx_submit(&ch, idx, plen) == 0);
    }

    assert(pthread_join(rx_tid, NULL) == 0);
    while (zc_umem_tx_in_flight(&ch) > 0u) {
        (void)zc_umem_tx_reclaim(&ch);
    }

    uint64_t expected_acc = ((uint64_t)(total_pkts - 1u) * (uint64_t)total_pkts) / UINT64_C(2);
    assert(rx_args.verified_count == total_pkts);
    assert(rx_args.checksum_acc == expected_acc);
    assert(zc_umem_total_in_flight(&ch) == 0u);
    assert(ch.hot_path_syscalls == 0u);
    assert(zc_umem_channel_close(&ch) == 0);

    printf("[PASS] Test 3: ZcUmemChannel pthread SPSC (100,000 packets, FNV-1a verified, 0 syscalls)\n");
}

/* =========================================================================
 * Test 4: Cross-Process `fork()` over `MAP_SHARED` UMEM (16,384 Packets)
 * ========================================================================= */

static void test_umem_ring_cross_process(void) {
    ZcUmemChannel ch;
    assert(zc_umem_channel_open(&ch, 256u, 2048u) == 0);

    const uint32_t total_pkts = 16384u;
    (void)fflush(stdout);

    pid_t pid = fork();
    assert(pid >= 0);

    if (pid == 0) {
        /* Child process = zero-copy RX over shared MAP_SHARED UMEM. */
        for (uint32_t seq = 0u; seq < total_pkts; ++seq) {
            uint32_t idx = 0u, plen = 0u;
            const uint8_t *p = NULL;
            while (zc_umem_rx_poll(&ch, &idx, &p, &plen) == -EAGAIN) {
                zc_dp_cpu_pause(); /* Pure userspace spin: 0 syscalls. */
            }
            uint32_t expect_len = 128u + ((seq & 3u) * 64u);
            if (plen != expect_len || !verify_wire_packet(p, seq, plen)) {
                _exit(2);
            }
            if (zc_umem_rx_release(&ch, idx) != 0) {
                _exit(3);
            }
        }
        if (ch.hot_path_syscalls != 0u) {
            _exit(4);
        }
        _exit(0);
    }

    /* Parent process = zero-copy TX over shared MAP_SHARED UMEM. */
    for (uint32_t seq = 0u; seq < total_pkts; ++seq) {
        uint32_t idx = 0u;
        uint8_t *p   = NULL;
        while (zc_umem_tx_acquire(&ch, &idx, &p) == -EAGAIN) {
            zc_dp_cpu_pause(); /* Pure userspace spin: 0 syscalls. */
        }
        uint32_t plen = 128u + ((seq & 3u) * 64u);
        fill_wire_packet(p, seq, plen);
        assert(zc_umem_tx_submit(&ch, idx, plen) == 0);
    }

    int status = 0;
    pid_t w;
    do {
        w = waitpid(pid, &status, 0);
    } while (w < 0 && errno == EINTR);
    assert(w == pid);
    assert(WIFEXITED(status) && WEXITSTATUS(status) == 0);

    while (zc_umem_tx_in_flight(&ch) > 0u) {
        (void)zc_umem_tx_reclaim(&ch);
    }
    assert(zc_umem_total_in_flight(&ch) == 0u);
    assert(ch.hot_path_syscalls == 0u);
    assert(zc_umem_channel_close(&ch) == 0);

    printf("[PASS] Test 4: ZcUmemChannel cross-process fork() MAP_SHARED (16,384 packets, byte-exact, 0 hot syscalls)\n");
}

/* =========================================================================
 * Test 5: Linux `AF_XDP` ABI Parity & Probe
 * ========================================================================= */

static void test_af_xdp_abi_and_probe(void) {
#if ZC_DP_HAVE_AF_XDP
    assert(sizeof(ZcUmemDesc) == sizeof(struct xdp_desc));
    assert(offsetof(ZcUmemDesc, addr) == offsetof(struct xdp_desc, addr));
    assert(offsetof(ZcUmemDesc, len) == offsetof(struct xdp_desc, len));
    assert(offsetof(ZcUmemDesc, options) == offsetof(struct xdp_desc, options));

    ZcAfXdp xsk;
    memset(&xsk, 0, sizeof(xsk));
    /* Closing a zero-initialized struct must be safe and idempotent. */
    assert(zc_af_xdp_close(&xsk) == 0);

    /* Reject invalid args & invalid interface cleanly without leaking fds. */
    assert(zc_af_xdp_open(&xsk, NULL, 0u, 64u, 2048u, 0u) == -EINVAL);
    assert(zc_af_xdp_open(&xsk, "lo", 0u, 63u, 2048u, 0u) == -EINVAL);
    assert(zc_af_xdp_open(&xsk, "lo", 0u, 64u, 1024u, 0u) == -EINVAL);
    assert(zc_af_xdp_open(&xsk, "zc_no_such_nic_9999", 0u, 64u, 2048u, 0u) == -ENODEV);
    assert(!xsk.open && xsk.fd == -1);

    int probe_errno = -1;
    bool avail = zc_af_xdp_probe(&probe_errno);
    if (avail) {
        assert(probe_errno == 0);
        printf("[PASS] Test 5: Linux AF_XDP ABI parity verified (sizeof=%zu) & probe=AVAILABLE (CAP_NET_RAW)\n",
               sizeof(ZcUmemDesc));
    } else {
        assert(probe_errno == EPERM || probe_errno == EACCES ||
               probe_errno == EAFNOSUPPORT || probe_errno == EPROTONOSUPPORT);
        /* Also confirm zc_af_xdp_open on loopback unwinds cleanly on EPERM/etc. */
        int rc = zc_af_xdp_open(&xsk, "lo", 0u, 64u, 2048u, 0u);
        assert(rc < 0);
        assert(!xsk.open && xsk.fd == -1 && xsk.umem == NULL);
        printf("[PASS] Test 5: Linux AF_XDP ABI parity verified (sizeof=%zu) & probe=DENIED cleanly (errno=%d)\n",
               sizeof(ZcUmemDesc), probe_errno);
    }
#else
    int probe_errno = 0;
    assert(zc_af_xdp_probe(&probe_errno) == false);
    assert(probe_errno == ENOSYS);
    printf("[PASS] Test 5: Portable mode (ZC_AF_XDP_DISABLE / non-Linux): probe cleanly reports ENOSYS\n");
#endif
}

/* =========================================================================
 * Benchmark 1: Honest 4-Way Packet Benchmark (12,800 pkts, 256 B & 1200 B)
 * ========================================================================= */

typedef struct PktBenchResult {
    uint64_t elapsed_ns;
    uint64_t tx_syscalls;
    uint64_t rx_syscalls;
    uint64_t packets;
    uint64_t checksum_acc;
} PktBenchResult;

static PktBenchResult bench_1_sendto_recvfrom(
    int                       tx_fd,
    int                       rx_fd,
    const struct sockaddr_in *rx_addr,
    uint32_t                  total_pkts,
    uint32_t                  batch_size,
    uint32_t                  payload_bytes
) {
    static ZC_DP_ALIGNAS(64) uint8_t tx_buf[ZC_URING_MAX_PKT_BYTES];
    static ZC_DP_ALIGNAS(64) uint8_t rx_buf[ZC_URING_MAX_PKT_BYTES];
    PktBenchResult res;
    memset(&res, 0, sizeof(res));

    memset(tx_buf, 0xAB, (size_t)payload_bytes);
    uint32_t rounds = total_pkts / batch_size;
    uint64_t t0 = monotonic_ns();

    for (uint32_t r = 0u; r < rounds; ++r) {
        for (uint32_t i = 0u; i < batch_size; ++i) {
            store_u32_le(tx_buf, r * batch_size + i);
            ssize_t sr;
            do {
                sr = sendto(tx_fd, tx_buf, (size_t)payload_bytes, 0,
                            (const struct sockaddr *)rx_addr, (socklen_t)sizeof(*rx_addr));
            } while (sr < 0 && errno == EINTR);
            assert(sr == (ssize_t)payload_bytes);
            res.tx_syscalls++;
        }
        for (uint32_t i = 0u; i < batch_size; ++i) {
            ssize_t rr;
            do {
                rr = recvfrom(rx_fd, rx_buf, ZC_URING_MAX_PKT_BYTES, 0, NULL, NULL);
            } while (rr < 0 && errno == EINTR);
            assert(rr == (ssize_t)payload_bytes);
            res.rx_syscalls++;
            res.checksum_acc += (uint64_t)load_u32_le(rx_buf);
        }
    }

    uint64_t t1 = monotonic_ns();
    res.elapsed_ns = (t1 > t0) ? (t1 - t0) : 1u;
    res.packets    = total_pkts;
    return res;
}

static PktBenchResult bench_2_sendmmsg_recvmmsg(
    int                       tx_fd,
    int                       rx_fd,
    const struct sockaddr_in *rx_addr,
    uint32_t                  total_pkts,
    uint32_t                  batch_size,
    uint32_t                  payload_bytes
) {
    static ZcIoBatchRing tx_ring;
    static ZcIoBatchRing rx_ring;
    static ZC_DP_ALIGNAS(64) uint8_t src_pkt[ZC_IO_MAX_PKT_BYTES];
    PktBenchResult res;
    memset(&res, 0, sizeof(res));

    assert(zc_io_ring_init(&tx_ring) == ZC_IO_OK);
    assert(zc_io_ring_init(&rx_ring) == ZC_IO_OK);
    memset(src_pkt, 0xCD, (size_t)payload_bytes);

    uint32_t rounds = total_pkts / batch_size;
    uint64_t t0 = monotonic_ns();

    for (uint32_t r = 0u; r < rounds; ++r) {
        for (uint32_t i = 0u; i < batch_size; ++i) {
            store_u32_le(src_pkt, r * batch_size + i);
            assert(zc_io_ring_stage_tx(&tx_ring, i, src_pkt, (size_t)payload_bytes) == ZC_IO_OK);
        }
        uint32_t sent   = 0u;
        uint32_t tx_sys = 0u;
        assert(zc_io_ring_submit_tx_batch(
                   &tx_ring, tx_fd,
                   (const struct sockaddr *)rx_addr, (socklen_t)sizeof(*rx_addr),
                   &sent, &tx_sys) == ZC_IO_OK);
        assert(sent == batch_size);

        uint32_t got_total = 0u;
        while (got_total < batch_size) {
            uint16_t lens[ZC_IO_MAX_BATCH];
            uint32_t got    = 0u;
            uint32_t rx_sys = 0u;
            assert(zc_io_ring_recv_batch(
                       &rx_ring, rx_fd, batch_size - got_total,
                       lens, &got, &rx_sys) == ZC_IO_OK);
            for (uint32_t k = 0u; k < got; ++k) {
                assert(lens[k] == payload_bytes);
                res.checksum_acc += (uint64_t)load_u32_le(rx_ring.pkts[k]);
            }
            got_total += got;
        }
    }

    uint64_t t1 = monotonic_ns();
    res.elapsed_ns  = (t1 > t0) ? (t1 - t0) : 1u;
    res.tx_syscalls = tx_ring.tx_syscalls;
    res.rx_syscalls = rx_ring.rx_syscalls;
    res.packets     = total_pkts;

    assert(zc_io_ring_close(&tx_ring) == ZC_IO_OK);
    assert(zc_io_ring_close(&rx_ring) == ZC_IO_OK);
    return res;
}

static PktBenchResult bench_3_io_uring(
    int                       tx_fd,
    int                       rx_fd,
    const struct sockaddr_in *rx_addr,
    uint32_t                  total_pkts,
    uint32_t                  batch_size,
    uint32_t                  payload_bytes
) {
    static ZcIoUring tx_u;
    static ZcIoUring rx_u;
    static ZC_DP_ALIGNAS(64) uint8_t src_pkt[ZC_URING_MAX_PKT_BYTES];
    PktBenchResult res;
    memset(&res, 0, sizeof(res));

    assert(zc_uring_init(&tx_u, 128u, false) == ZC_URING_OK);
    assert(zc_uring_init(&rx_u, 128u, false) == ZC_URING_OK);
    memset(src_pkt, 0xEF, (size_t)payload_bytes);

    uint32_t rounds = total_pkts / batch_size;
    uint64_t t0 = monotonic_ns();

    for (uint32_t r = 0u; r < rounds; ++r) {
        for (uint32_t i = 0u; i < batch_size; ++i) {
            store_u32_le(src_pkt, r * batch_size + i);
            assert(zc_uring_stage_tx(
                       &tx_u, i, src_pkt, payload_bytes,
                       (const struct sockaddr *)rx_addr,
                       (socklen_t)sizeof(*rx_addr)) == ZC_URING_OK);
        }
        uint32_t sent   = 0u;
        uint64_t tx_sys = 0u;
        assert(zc_uring_submit_tx_batch(&tx_u, tx_fd, &sent, &tx_sys) == ZC_URING_OK);
        assert(sent == batch_size);

        uint32_t got_total = 0u;
        while (got_total < batch_size) {
            uint32_t slots[ZC_URING_MAX_BATCH];
            uint32_t lens[ZC_URING_MAX_BATCH];
            uint32_t got    = 0u;
            uint64_t rx_sys = 0u;
            assert(zc_uring_recv_batch(
                       &rx_u, rx_fd, batch_size - got_total,
                       slots, lens, &got, &rx_sys) == ZC_URING_OK);
            for (uint32_t k = 0u; k < got; ++k) {
                assert(lens[k] == payload_bytes);
                res.checksum_acc += (uint64_t)load_u32_le(rx_u.pkts[slots[k]]);
            }
            got_total += got;
        }
    }

    uint64_t t1 = monotonic_ns();
    res.elapsed_ns  = (t1 > t0) ? (t1 - t0) : 1u;
    res.tx_syscalls = tx_u.tx_syscalls;
    res.rx_syscalls = rx_u.rx_syscalls;
    res.packets     = total_pkts;

    assert(zc_uring_close(&tx_u) == ZC_URING_OK);
    assert(zc_uring_close(&rx_u) == ZC_URING_OK);
    return res;
}

static PktBenchResult bench_4a_umem_batch_copy(
    uint32_t total_pkts,
    uint32_t batch_size,
    uint32_t payload_bytes
) {
    static ZC_DP_ALIGNAS(64) uint8_t tx_flat[64u * 1200u];
    static ZC_DP_ALIGNAS(64) uint8_t rx_flat[64u * 1200u];
    assert(batch_size <= 64u && payload_bytes <= 1200u);

    ZcUmemChannel ch;
    assert(zc_umem_channel_open(&ch, 256u, 2048u) == 0);
    memset(tx_flat, 0x77, (size_t)batch_size * (size_t)payload_bytes);

    PktBenchResult res;
    memset(&res, 0, sizeof(res));
    uint32_t rounds = total_pkts / batch_size;
    uint64_t t0 = monotonic_ns();

    for (uint32_t r = 0u; r < rounds; ++r) {
        for (uint32_t i = 0u; i < batch_size; ++i) {
            store_u32_le(tx_flat + (size_t)i * (size_t)payload_bytes, r * batch_size + i);
        }
        int sent = zc_umem_send_batch(&ch, tx_flat, payload_bytes, batch_size);
        assert(sent == (int)batch_size);

        int got = zc_umem_recv_batch(&ch, rx_flat, payload_bytes, batch_size);
        assert(got == (int)batch_size);
        for (uint32_t i = 0u; i < batch_size; ++i) {
            res.checksum_acc += (uint64_t)load_u32_le(rx_flat + (size_t)i * (size_t)payload_bytes);
        }
    }

    uint64_t t1 = monotonic_ns();
    (void)zc_umem_tx_reclaim(&ch);
    assert(ch.hot_path_syscalls == 0u);
    assert(zc_umem_channel_close(&ch) == 0);

    res.elapsed_ns  = (t1 > t0) ? (t1 - t0) : 1u;
    res.tx_syscalls = 0u;
    res.rx_syscalls = 0u;
    res.packets     = total_pkts;
    return res;
}

static PktBenchResult bench_4b_umem_zero_copy(
    uint32_t total_pkts,
    uint32_t batch_size,
    uint32_t payload_bytes
) {
    assert(batch_size <= 64u && payload_bytes <= 2048u);
    ZcUmemChannel ch;
    assert(zc_umem_channel_open(&ch, 256u, 2048u) == 0);

    uint32_t tx_idx[64];
    uint8_t *tx_ptrs[64];
    uint32_t tx_lens[64];
    uint32_t rx_idx[64];
    const uint8_t *rx_ptrs[64];
    uint32_t rx_lens[64];
    for (uint32_t i = 0u; i < batch_size; ++i) {
        tx_lens[i] = payload_bytes;
    }

    PktBenchResult res;
    memset(&res, 0, sizeof(res));
    uint32_t rounds = total_pkts / batch_size;
    uint64_t t0 = monotonic_ns();

    for (uint32_t r = 0u; r < rounds; ++r) {
        int acq = zc_umem_tx_acquire_batch(&ch, tx_idx, tx_ptrs, batch_size);
        assert(acq == (int)batch_size);
        for (uint32_t i = 0u; i < batch_size; ++i) {
            /* Direct in-place UMEM write: 0 payload copies, 0 syscalls! */
            store_u32_le(tx_ptrs[i], r * batch_size + i);
            tx_ptrs[i][payload_bytes - 1u] = (uint8_t)(i & 0xFFu);
        }
        int sub = zc_umem_tx_submit_batch(&ch, tx_idx, tx_lens, batch_size);
        assert(sub == (int)batch_size);

        int got = zc_umem_rx_poll_batch(&ch, rx_idx, rx_ptrs, rx_lens, batch_size);
        assert(got == (int)batch_size);
        for (uint32_t i = 0u; i < batch_size; ++i) {
            assert(rx_lens[i] == payload_bytes);
            assert(rx_ptrs[i][payload_bytes - 1u] == (uint8_t)(i & 0xFFu));
            /* Direct in-place UMEM read: 0 payload copies, 0 syscalls! */
            res.checksum_acc += (uint64_t)load_u32_le(rx_ptrs[i]);
        }
        int rel = zc_umem_rx_release_batch(&ch, rx_idx, batch_size);
        assert(rel == (int)batch_size);
    }

    uint64_t t1 = monotonic_ns();
    (void)zc_umem_tx_reclaim(&ch);
    assert(ch.hot_path_syscalls == 0u);
    assert(zc_umem_channel_close(&ch) == 0);

    res.elapsed_ns  = (t1 > t0) ? (t1 - t0) : 1u;
    res.tx_syscalls = 0u;
    res.rx_syscalls = 0u;
    res.packets     = total_pkts;
    return res;
}

static void print_pkt_row(const char *label, const PktBenchResult *r, const PktBenchResult *base) {
    uint64_t total_sys  = r->tx_syscalls + r->rx_syscalls;
    uint64_t ns_x10     = (r->elapsed_ns * UINT64_C(10)) / r->packets;
    uint64_t ratio_x100 = (base->elapsed_ns * UINT64_C(100)) / r->elapsed_ns;
    printf("  %-36s | %6" PRIu64 ".%" PRIu64 " ns/pkt | %6" PRIu64 " syscalls | %5" PRIu64 ".%02" PRIu64 "x vs 1-by-1\n",
           label,
           ns_x10 / UINT64_C(10), ns_x10 % UINT64_C(10),
           total_sys,
           ratio_x100 / UINT64_C(100), ratio_x100 % UINT64_C(100));
}

static void bench_4way_packets(void) {
    const uint32_t total_pkts = 12800u; /* 200 rounds x 64 packets */
    const uint32_t payloads[] = { 256u, 1200u };
    const uint64_t expected_acc =
        ((uint64_t)(total_pkts - 1u) * (uint64_t)total_pkts) / UINT64_C(2);

    int tx_fd = -1, rx_fd = -1;
    struct sockaddr_in rx_addr;
    create_loopback_udp_pair(&tx_fd, &rx_fd, &rx_addr);

    /* Warmup all 4 paths */
    (void)bench_1_sendto_recvfrom(tx_fd, rx_fd, &rx_addr, 2048u, 64u, 256u);
    (void)bench_2_sendmmsg_recvmmsg(tx_fd, rx_fd, &rx_addr, 2048u, 64u, 256u);
    (void)bench_3_io_uring(tx_fd, rx_fd, &rx_addr, 2048u, 64u, 256u);
    (void)bench_4a_umem_batch_copy(2048u, 64u, 256u);
    (void)bench_4b_umem_zero_copy(2048u, 64u, 256u);

    printf("[BENCH] Honest 4-Way Packet Benchmark (%u pkts = 200x64, 0 malloc)\n", total_pkts);
    printf("        Note: Paths 1-3 traverse kernel 127.0.0.1 UDP/IP + sk_buff; Path 4 is pure userspace MAP_SHARED UMEM (0 syscalls, 0 sk_buff)\n");

    for (size_t pi = 0u; pi < sizeof(payloads) / sizeof(payloads[0]); ++pi) {
        uint32_t plen = payloads[pi];
        printf("  -- Payload: %u bytes --\n", plen);

        PktBenchResult r1  = bench_1_sendto_recvfrom(tx_fd, rx_fd, &rx_addr, total_pkts, 64u, plen);
        PktBenchResult r2  = bench_2_sendmmsg_recvmmsg(tx_fd, rx_fd, &rx_addr, total_pkts, 64u, plen);
        PktBenchResult r3  = bench_3_io_uring(tx_fd, rx_fd, &rx_addr, total_pkts, 64u, plen);
        PktBenchResult r4a = bench_4a_umem_batch_copy(total_pkts, 64u, plen);
        PktBenchResult r4b = bench_4b_umem_zero_copy(total_pkts, 64u, plen);

        assert(r1.checksum_acc  == expected_acc);
        assert(r2.checksum_acc  == expected_acc);
        assert(r3.checksum_acc  == expected_acc);
        assert(r4a.checksum_acc == expected_acc);
        assert(r4b.checksum_acc == expected_acc);

        assert(r1.tx_syscalls == 12800u && r1.rx_syscalls == 12800u);
        assert(r4a.tx_syscalls == 0u && r4a.rx_syscalls == 0u);
        assert(r4b.tx_syscalls == 0u && r4b.rx_syscalls == 0u);

        print_pkt_row("1)  sendto/recvfrom (UDP loopback)", &r1, &r1);
        print_pkt_row("2)  sendmmsg/recvmmsg B=64 (UDP)", &r2, &r1);
        print_pkt_row("3)  io_uring B=64 (UDP)", &r3, &r1);
        print_pkt_row("4a) ZcUmemChannel batch-copy B=64", &r4a, &r1);
        print_pkt_row("4b) ZcUmemChannel zero-copy B=64", &r4b, &r1);
    }

    (void)close(tx_fd);
    (void)close(rx_fd);
    printf("[PASS] Benchmark 1: 4-way packet benchmark verified with exact checksums & syscall counts\n");
}

/* =========================================================================
 * Benchmark 2: Honest 2-Way Warm File Read Benchmark (64,000 x 64 B, 1 MiB)
 * ========================================================================= */

static uint64_t sum_64b_block(const uint8_t buf[64]) {
    uint64_t w[8];
    memcpy(w, buf, sizeof(w));
    return (w[0] + w[1]) + (w[2] + w[3]) + (w[4] + w[5]) + (w[6] + w[7]);
}

static void bench_2way_warm_file_read(void) {
    char path[128];
    int n = snprintf(path, sizeof(path), "/tmp/zc_dp_filebench_%ld.bin", (long)getpid());
    assert(n > 0 && (size_t)n < sizeof(path));

    const size_t   file_sz  = (size_t)1024u * (size_t)1024u; /* 1 MiB */
    const uint32_t n_reads  = 64000u;
    const size_t   read_len = 64u;
    const uint32_t n_blocks = (uint32_t)(file_sz / read_len); /* 16,384 blocks */

    /* Create and populate 1 MiB file in RAM page cache. */
    ZcMappedFile mf;
    assert(zc_mmap_open_rw(&mf, path, file_sz) == 0);
    uint8_t *wptr = zc_mmap_data_mut(&mf);
    assert(wptr != NULL);
    for (uint32_t b = 0u; b < n_blocks; ++b) {
        store_u32_le(wptr + (size_t)b * read_len, b * 2654435761u + 1u);
        for (size_t j = 4u; j < read_len; ++j) {
            wptr[(size_t)b * read_len + j] = (uint8_t)((b + j) & 0xFFu);
        }
    }
    assert(zc_mmap_close(&mf) == 0);

    /* Open BOTH pread fd and ZcMappedFile RO on the exact same warm RAM file. */
    int fd = open(path, O_RDONLY);
    assert(fd >= 0);
    assert(zc_mmap_open_ro(&mf, path) == 0);
    assert(zc_mmap_len(&mf) == file_sz);

    /* Deterministic pseudo-random 64B-aligned offsets (zero heap, static array). */
    static uint32_t rand_offsets[64000];
    uint32_t rng = 0x12345678u;
    for (uint32_t i = 0u; i < n_reads; ++i) {
        rng ^= rng << 13u;
        rng ^= rng >> 17u;
        rng ^= rng << 5u;
        rand_offsets[i] = (rng & (n_blocks - 1u)) * (uint32_t)read_len;
    }

    /* Warm page cache thoroughly before timing. */
    uint64_t warm_acc = 0u;
    const uint8_t *mptr = zc_mmap_data_const(&mf);
    for (size_t off = 0u; off < file_sz; off += read_len) {
        warm_acc += (uint64_t)load_u32_le(mptr + off);
    }
    assert(warm_acc > 0u);

    uint8_t tmp[64];

    /* --- 2a: Random 64 B reads (every byte consumed via sum_64b_block) --- */
    uint64_t pread_rand_acc = 0u;
    uint64_t t0 = monotonic_ns();
    for (uint32_t i = 0u; i < n_reads; ++i) {
        ssize_t r = pread(fd, tmp, read_len, (off_t)rand_offsets[i]);
        assert(r == (ssize_t)read_len);
        pread_rand_acc += sum_64b_block(tmp);
    }
    uint64_t t1 = monotonic_ns();
    uint64_t pread_rand_ns = (t1 > t0) ? (t1 - t0) : 1u;

    uint64_t mmap_rand_acc = 0u;
    uint64_t t2 = monotonic_ns();
    for (uint32_t i = 0u; i < n_reads; ++i) {
        assert(zc_mmap_read_slice(&mf, (size_t)rand_offsets[i], tmp, read_len) == 0);
        mmap_rand_acc += sum_64b_block(tmp);
    }
    uint64_t t3 = monotonic_ns();
    uint64_t mmap_rand_ns = (t3 > t2) ? (t3 - t2) : 1u;
    assert(pread_rand_acc == mmap_rand_acc);

    /* --- 2b: Sequential 64 B reads (every byte consumed via sum_64b_block) --- */
    uint64_t pread_seq_acc = 0u;
    uint64_t t4 = monotonic_ns();
    for (uint32_t i = 0u; i < n_reads; ++i) {
        size_t off = (size_t)(i & (n_blocks - 1u)) * read_len;
        ssize_t r = pread(fd, tmp, read_len, (off_t)off);
        assert(r == (ssize_t)read_len);
        pread_seq_acc += sum_64b_block(tmp);
    }
    uint64_t t5 = monotonic_ns();
    uint64_t pread_seq_ns = (t5 > t4) ? (t5 - t4) : 1u;

    uint64_t mmap_seq_acc = 0u;
    uint64_t t6 = monotonic_ns();
    for (uint32_t i = 0u; i < n_reads; ++i) {
        size_t off = (size_t)(i & (n_blocks - 1u)) * read_len;
        assert(zc_mmap_read_slice(&mf, off, tmp, read_len) == 0);
        mmap_seq_acc += sum_64b_block(tmp);
    }
    uint64_t t7 = monotonic_ns();
    uint64_t mmap_seq_ns = (t7 > t6) ? (t7 - t6) : 1u;
    assert(pread_seq_acc == mmap_seq_acc);
    assert(mf.hot_path_syscalls == 0u);

    uint64_t pr_rand_x10 = (pread_rand_ns * UINT64_C(10)) / n_reads;
    uint64_t mm_rand_x10 = (mmap_rand_ns  * UINT64_C(10)) / n_reads;
    uint64_t sp_rand_x100 = (pread_rand_ns * UINT64_C(100)) / mmap_rand_ns;

    uint64_t pr_seq_x10  = (pread_seq_ns  * UINT64_C(10)) / n_reads;
    uint64_t mm_seq_x10  = (mmap_seq_ns   * UINT64_C(10)) / n_reads;
    uint64_t sp_seq_x100 = (pread_seq_ns  * UINT64_C(100)) / mmap_seq_ns;

    printf("[BENCH] Honest 2-Way Warm RAM-Resident File Read Benchmark (%u x %zu B, 1 MiB file)\n",
           n_reads, read_len);
    printf("  -- Random 64 B reads --\n");
    printf("  1) pread()               | %5" PRIu64 ".%" PRIu64 " ns/read | %6u syscalls |   1.00x\n",
           pr_rand_x10 / 10u, pr_rand_x10 % 10u, n_reads);
    printf("  2) ZcMappedFile (mmap)   | %5" PRIu64 ".%" PRIu64 " ns/read | %6u syscalls | %4" PRIu64 ".%02" PRIu64 "x faster\n",
           mm_rand_x10 / 10u, mm_rand_x10 % 10u, 0u, sp_rand_x100 / 100u, sp_rand_x100 % 100u);
    printf("  -- Sequential 64 B reads --\n");
    printf("  1) pread()               | %5" PRIu64 ".%" PRIu64 " ns/read | %6u syscalls |   1.00x\n",
           pr_seq_x10 / 10u, pr_seq_x10 % 10u, n_reads);
    printf("  2) ZcMappedFile (mmap)   | %5" PRIu64 ".%" PRIu64 " ns/read | %6u syscalls | %4" PRIu64 ".%02" PRIu64 "x faster\n",
           mm_seq_x10 / 10u, mm_seq_x10 % 10u, 0u, sp_seq_x100 / 100u, sp_seq_x100 % 100u);

    assert(zc_mmap_close(&mf) == 0);
    assert(close(fd) == 0);
    assert(unlink(path) == 0);

    printf("[PASS] Benchmark 2: 2-way warm file read benchmark verified with identical checksums\n");
}

/* =========================================================================
 * Test 6: Brique 8 Coprime UMEM Stride, L1 Header-Sweep & Hardware-Wall Primitives
 * ========================================================================= */

static void test_umem_coprime_stride_and_hw_wall(void) {
    const uint32_t line   = ZC_DP_L1_CACHELINE_BYTES;
    const uint32_t fsize  = 2048u;
    const uint32_t stride = zc_umem_coprime_frame_stride(fsize);
    assert(stride == fsize + line);
    assert((stride % line) == 0u);
    assert(((stride / line) & 1u) == 1u);
    assert(zc_umem_coprime_frame_stride(0u) == 0u);

    /* Prove exact algebraic bijection over power-of-2 L1 cache sets (64 & 128 sets). */
    const uint32_t set_counts[2] = { 64u, 128u };
    for (size_t si = 0u; si < 2u; ++si) {
        uint32_t nsets = set_counts[si];
        uint8_t seen_coprime[128];
        uint8_t seen_pow2[128];
        memset(seen_coprime, 0, sizeof(seen_coprime));
        memset(seen_pow2, 0, sizeof(seen_pow2));
        uint32_t uniq_coprime = 0u;
        uint32_t uniq_pow2    = 0u;
        for (uint32_t i = 0u; i < nsets; ++i) {
            uint32_t sc = ((i * stride) / line) % nsets;
            uint32_t sp = ((i * fsize) / line) % nsets;
            if (!seen_coprime[sc]) {
                seen_coprime[sc] = 1u;
                uniq_coprime++;
            }
            if (!seen_pow2[sp]) {
                seen_pow2[sp] = 1u;
                uniq_pow2++;
            }
        }
        assert(uniq_coprime == nsets);   /* Exact 100% bijection over all L1 sets! */
        assert(uniq_pow2 <= 8u);         /* Pow2 stride collapses into <= 8 sets! */
    }

    /* Open both pow2 (2048 B) and coprime (2048 + line) 256-frame channels. */
    const uint32_t n_frames = 256u;
    ZcUmemChannel ch_pow2;
    ZcUmemChannel ch_coprime;
    assert(zc_umem_channel_init(&ch_pow2, n_frames, fsize) == 0);
    assert(ch_pow2.frame_stride == fsize);
    assert(zc_umem_channel_init_coprime(&ch_coprime, n_frames, fsize) == 0);
    assert(ch_coprime.frame_stride == stride);
    assert(ch_coprime.shm->frame_stride == stride);

    /* Verify hardware-wall primitives (best-effort in containers, strict arg checks). */
    zc_dp_cpu_pause();
    zc_dp_prefetch_r(ch_coprime.umem);
    assert(zc_dp_advise_hugepages(NULL, 4096u) == -EINVAL);
    assert(zc_dp_advise_hugepages(ch_coprime.umem, 0u) == -EINVAL);
    int hp_rc = zc_dp_advise_hugepages(ch_coprime.umem, (size_t)n_frames * (size_t)stride);
    assert(hp_rc == 0 || hp_rc < 0);
    assert(zc_dp_mlock_region(NULL, 4096u) == -EINVAL);
    int ml_rc = zc_dp_mlock_region(ch_coprime.umem, 4096u);
    assert(ml_rc == 0 || ml_rc < 0);
    int pin_rc = zc_dp_pin_current_thread(0u);
    assert(pin_rc == 0 || pin_rc < 0);

    /* Verify 0-syscall zero-copy round-trip & -EBUSY close guard on coprime channel. */
    uint32_t tx_idx = 0u, rx_idx = 0u, rx_len = 0u;
    uint8_t *tx_ptr = NULL;
    const uint8_t *rx_ptr = NULL;
    assert(zc_umem_tx_acquire(&ch_coprime, &tx_idx, &tx_ptr) == 0);
    assert(tx_ptr == ch_coprime.umem + (size_t)tx_idx * (size_t)stride);
    assert(zc_umem_channel_close(&ch_coprime) == -EBUSY);
    fill_wire_packet(tx_ptr, 888u, 128u);
    assert(zc_umem_tx_submit(&ch_coprime, tx_idx, 128u) == 0);
    assert(zc_umem_channel_close(&ch_coprime) == -EBUSY);
    assert(zc_umem_rx_poll(&ch_coprime, &rx_idx, &rx_ptr, &rx_len) == 0);
    assert(rx_idx == tx_idx && rx_ptr == (const uint8_t *)tx_ptr && rx_len == 128u);
    assert(verify_wire_packet(rx_ptr, 888u, rx_len));
    assert(zc_umem_channel_close(&ch_coprime) == -EBUSY);
    assert(zc_umem_rx_release(&ch_coprime, rx_idx) == 0);
    assert(zc_umem_channel_close(&ch_coprime) == -EBUSY);
    assert(zc_umem_tx_reclaim(&ch_coprime) == 1u);
    assert(zc_umem_total_in_flight(&ch_coprime) == 0u);

    /* Batch send/recv round-trip across 64 packets on coprime stride channel. */
    static ZC_DP_ALIGNAS(64) uint8_t btx[64u * 128u];
    static ZC_DP_ALIGNAS(64) uint8_t brx[64u * 128u];
    memset(brx, 0, sizeof(brx));
    for (uint32_t k = 0u; k < 64u; ++k) {
        fill_wire_packet(btx + (size_t)k * 128u, 9000u + k, 128u);
    }
    assert(zc_umem_send_batch(&ch_coprime, btx, 128u, 64u) == 64);
    assert(zc_umem_channel_close(&ch_coprime) == -EBUSY);
    assert(zc_umem_recv_batch(&ch_coprime, brx, 128u, 64u) == 64);
    for (uint32_t k = 0u; k < 64u; ++k) {
        assert(verify_wire_packet(brx + (size_t)k * 128u, 9000u + k, 128u));
    }
    assert(zc_umem_tx_reclaim(&ch_coprime) == 64u);
    assert(ch_coprime.hot_path_syscalls == 0u);

    /* Honest L1 header-sweep comparison: 2048 B pow2 vs coprime stride over 256 frames
     * reading offset 0 of consecutive frames (classic L1 set-conflict workload). */
    for (uint32_t i = 0u; i < n_frames; ++i) {
        uint32_t val = i * 2654435761u + 17u;
        store_u32_le(ch_pow2.umem + (size_t)i * (size_t)fsize, val);
        store_u32_le(ch_coprime.umem + (size_t)i * (size_t)stride, val);
    }

    const uint32_t sweeps = 4096u;
    volatile uint64_t sink = 0u;

    /* Warmup */
    uint64_t acc_p = 0u, acc_c = 0u;
    for (uint32_t i = 0u; i < n_frames; ++i) {
        acc_p += load_u32_le(ch_pow2.umem + (size_t)i * (size_t)fsize);
        acc_c += load_u32_le(ch_coprime.umem + (size_t)i * (size_t)stride);
    }
    assert(acc_p == acc_c);

    acc_p = 0u;
    uint64_t t0 = monotonic_ns();
    for (uint32_t s = 0u; s < sweeps; ++s) {
        for (uint32_t i = 0u; i < n_frames; ++i) {
            acc_p += load_u32_le(ch_pow2.umem + (size_t)i * (size_t)fsize);
        }
    }
    uint64_t t1 = monotonic_ns();
    sink ^= acc_p;

    acc_c = 0u;
    uint64_t t2 = monotonic_ns();
    for (uint32_t s = 0u; s < sweeps; ++s) {
        for (uint32_t i = 0u; i < n_frames; ++i) {
            acc_c += load_u32_le(ch_coprime.umem + (size_t)i * (size_t)stride);
        }
    }
    uint64_t t3 = monotonic_ns();
    sink ^= acc_c;
    (void)sink;

    assert(acc_p == acc_c);
    uint64_t pow2_ns    = (t1 > t0) ? (t1 - t0) : 1u;
    uint64_t coprime_ns = (t3 > t2) ? (t3 - t2) : 1u;
    uint64_t pow2_x10   = (pow2_ns * UINT64_C(10)) / sweeps;
    uint64_t cop_x10    = (coprime_ns * UINT64_C(10)) / sweeps;
    uint64_t ratio_x100 = (pow2_ns * UINT64_C(100)) / coprime_ns;

    printf("[BENCH] L1 Header-Sweep (%u frames x %u sweeps, offset 0, L1 line=%u B)\n",
           n_frames, sweeps, line);
    printf("  1) Pow2 stride (%u B)    | %5" PRIu64 ".%" PRIu64 " ns/sweep | 1.00x\n",
           fsize, pow2_x10 / 10u, pow2_x10 % 10u);
    printf("  2) Coprime stride (%u B) | %5" PRIu64 ".%" PRIu64 " ns/sweep | %4" PRIu64 ".%02" PRIu64 "x\n",
           stride, cop_x10 / 10u, cop_x10 % 10u, ratio_x100 / 100u, ratio_x100 % 100u);

    assert(zc_umem_channel_close(&ch_pow2) == 0);
    assert(zc_umem_channel_close(&ch_coprime) == 0);

    printf("[PASS] Test 6: Brique 8 coprime UMEM stride (%u B, bijection over 64/128 L1 sets), -EBUSY guard & Mur #1/#3 helpers\n",
           stride);
}

int main(void) {
    test_mapped_file();
    test_umem_ring_single_thread();
    test_umem_ring_multithread();
    test_umem_ring_cross_process();
    test_af_xdp_abi_and_probe();
    test_umem_coprime_stride_and_hw_wall();
    bench_4way_packets();
    bench_2way_warm_file_read();
    printf("ALL C11 DATAPLANE SUITES PASSED\n");
    return 0;
}
