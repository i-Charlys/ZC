/*
 * test_io_uring.c - Real Linux io_uring Direct-Syscall Zero-Malloc UDP Batching
 * Verification & 3-Way Honest Real-OS Loopback UDP Benchmark
 *
 * Strictly ISO C11:
 *   - ZERO dynamic heap allocation (no malloc/calloc/realloc/free anywhere)
 *   - Strict-aliasing safe (byte-level LE encoding/decoding, memcpy only)
 *   - Compiles & passes cleanly under:
 *       gcc -std=c11 -O3 -Wall -Wextra -Werror -Wpedantic -UNDEBUG
 *       gcc -std=c11 -O1 -g -Wall -Wextra -Werror -Wpedantic -UNDEBUG \
 *           -fsanitize=undefined,address -fno-sanitize-recover=all
 *       gcc -std=c11 -O3 -Wall -Wextra -Werror -Wpedantic -UNDEBUG \
 *           -DZC_URING_FORCE_FALLBACK
 */

#if defined(__linux__) && !defined(_GNU_SOURCE)
#define _GNU_SOURCE
#endif

#include "zcvid_io_uring.h"
#include "zcvid_syscall_batch.h"

#include <arpa/inet.h>
#include <assert.h>
#include <inttypes.h>
#include <stdio.h>
#include <sys/select.h>
#include <sys/time.h>
#include <time.h>

#if ZC_URING_COMPILE_NATIVE && defined(__has_include)
#if __has_include(<linux/filter.h>) && __has_include(<linux/seccomp.h>) && \
    __has_include(<sys/prctl.h>) && __has_include(<sys/wait.h>)
#include <linux/filter.h>
#include <linux/seccomp.h>
#include <sys/prctl.h>
#include <sys/wait.h>
#define ZC_TEST_HAVE_SECCOMP 1
#else
#define ZC_TEST_HAVE_SECCOMP 0
#endif
#else
#define ZC_TEST_HAVE_SECCOMP 0
#endif

/* =========================================================================
 * Helper Utilities (Zero Heap Allocation, Strict-Aliasing Safe)
 * ========================================================================= */

static uint64_t monotonic_ns(void) {
    struct timespec ts;
    int rc = clock_gettime(CLOCK_MONOTONIC, &ts);
    assert(rc == 0);
    return (uint64_t)ts.tv_sec * UINT64_C(1000000000) + (uint64_t)ts.tv_nsec;
}

static bool wait_fd_readable(int fd, int timeout_ms) {
    int rc;
    do {
        fd_set rfds;
        FD_ZERO(&rfds);
        FD_SET(fd, &rfds);
        struct timeval tv;
        tv.tv_sec  = timeout_ms / 1000;
        tv.tv_usec = (timeout_ms % 1000) * 1000;
        rc = select(fd + 1, &rfds, NULL, NULL, &tv);
    } while (rc < 0 && errno == EINTR);
    return rc > 0;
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

/* Deterministic checksummed wire packet (min 16 bytes):
 *   [0..3]   batch_id
 *   [4..7]   seq
 *   [8..11]  pkt_len
 *   [12..15] fnv1a_32 checksum over header[0..11] + payload[16..pkt_len-1]
 *   [16..]   deterministic payload pattern
 */
static void build_test_packet(
    uint8_t *buf,
    uint32_t batch_id,
    uint32_t seq,
    uint32_t pkt_len
) {
    assert(pkt_len >= 16u && pkt_len <= ZC_URING_MAX_PKT_BYTES);
    store_u32_le(buf + 0u, batch_id);
    store_u32_le(buf + 4u, seq);
    store_u32_le(buf + 8u, pkt_len);
    store_u32_le(buf + 12u, 0u);
    for (uint32_t i = 16u; i < pkt_len; ++i) {
        buf[i] = (uint8_t)((batch_id * 41u + seq * 137u + i * 19u) & 0xFFu);
    }
    uint32_t h = fnv1a_32(buf, 12u);
    for (uint32_t i = 16u; i < pkt_len; ++i) {
        h ^= (uint32_t)buf[i];
        h *= 16777619u;
    }
    store_u32_le(buf + 12u, h);
}

static bool verify_test_packet(
    const uint8_t *buf,
    uint32_t       actual_len,
    uint32_t       expected_batch_id,
    uint32_t      *out_seq
) {
    if (actual_len < 16u || actual_len > ZC_URING_MAX_PKT_BYTES) {
        return false;
    }
    uint32_t batch_id = load_u32_le(buf + 0u);
    uint32_t seq      = load_u32_le(buf + 4u);
    uint32_t pkt_len  = load_u32_le(buf + 8u);
    uint32_t wire_sum = load_u32_le(buf + 12u);
    if (batch_id != expected_batch_id || pkt_len != actual_len) {
        return false;
    }
    uint32_t h = fnv1a_32(buf, 12u);
    for (uint32_t i = 16u; i < actual_len; ++i) {
        h ^= (uint32_t)buf[i];
        h *= 16777619u;
    }
    if (h != wire_sum) {
        return false;
    }
    if (out_seq != NULL) {
        *out_seq = seq;
    }
    return true;
}

static void assert_uring_invariant(const ZcIoUring *u) {
    assert(u->in_flight == zc_uring_count_in_flight(u));
}

static void create_loopback_udp_pair(
    int                *out_tx_fd,
    int                *out_rx_fd,
    struct sockaddr_in *out_rx_addr
) {
    int rx_fd = socket(AF_INET, SOCK_DGRAM, 0);
    int tx_fd = socket(AF_INET, SOCK_DGRAM, 0);
    assert(rx_fd >= 0);
    assert(tx_fd >= 0);

    int buf_bytes = 2 * 1024 * 1024;
    (void)setsockopt(rx_fd, SOL_SOCKET, SO_RCVBUF, &buf_bytes, (socklen_t)sizeof(buf_bytes));
    (void)setsockopt(tx_fd, SOL_SOCKET, SO_SNDBUF, &buf_bytes, (socklen_t)sizeof(buf_bytes));

    struct timeval rcv_to;
    rcv_to.tv_sec  = 2;
    rcv_to.tv_usec = 0;
    (void)setsockopt(rx_fd, SOL_SOCKET, SO_RCVTIMEO, &rcv_to, (socklen_t)sizeof(rcv_to));

    struct sockaddr_in addr;
    memset(&addr, 0, sizeof(addr));
    addr.sin_family = AF_INET;
    addr.sin_port   = 0;
    int pton_rc = inet_pton(AF_INET, "127.0.0.1", &addr.sin_addr);
    assert(pton_rc == 1);

    int bind_rc = bind(rx_fd, (const struct sockaddr *)&addr, (socklen_t)sizeof(addr));
    assert(bind_rc == 0);

    socklen_t alen = (socklen_t)sizeof(addr);
    int name_rc = getsockname(rx_fd, (struct sockaddr *)&addr, &alen);
    assert(name_rc == 0);
    assert(addr.sin_port != 0);

    *out_tx_fd   = tx_fd;
    *out_rx_fd   = rx_fd;
    *out_rx_addr = addr;
}

/* =========================================================================
 * Suite 1: State-Machine, InFlight Safety, Wraparound & Fallback Parity
 * ========================================================================= */

static void suite_1_state_machine_and_safety(void) {
    static ZcIoUring u;
    static ZcIoUring sat;
    uint8_t sample[32];
    uint8_t poison[32];
    uint8_t max_pkt[ZC_URING_MAX_PKT_BYTES];
    struct sockaddr_in dummy_addr;

    memset(&dummy_addr, 0, sizeof(dummy_addr));
    dummy_addr.sin_family = AF_INET;
    dummy_addr.sin_port   = htons(9999);
    assert(inet_pton(AF_INET, "127.0.0.1", &dummy_addr.sin_addr) == 1);

    for (uint32_t i = 0u; i < 32u; ++i) {
        sample[i] = (uint8_t)(0xA0u + i);
        poison[i] = (uint8_t)(0x55u ^ i);
    }
    memset(max_pkt, 0x3Cu, sizeof(max_pkt));

    /* Alignment & invalid init checks */
    assert((((uintptr_t)&u.pkts[0][0]) & 63u) == 0u);
    assert(zc_uring_init(NULL, 64u, false) == ZC_URING_ERR_INVALID_ARG);
    assert(zc_uring_init(&u, 0u, false) == ZC_URING_ERR_INVALID_ARG);

    assert(zc_uring_init(&u, 64u, false) == ZC_URING_OK);
    assert(u.open == true);
    assert(u.in_flight == 0u);
    assert_uring_invariant(&u);

#if defined(ZC_URING_FORCE_FALLBACK)
    assert(u.using_io_uring == false);
#elif ZC_URING_COMPILE_NATIVE
    assert(u.using_io_uring == true);
#endif

    /* OOB slot, oversized payload (> 1500 B), NULL data, bad addr checks */
    assert(zc_uring_stage_tx(
               &u, ZC_URING_MAX_BATCH, sample, 32u,
               (const struct sockaddr *)&dummy_addr, (socklen_t)sizeof(dummy_addr)) ==
           ZC_URING_ERR_OOB_SLOT);
    assert(zc_uring_stage_tx(
               &u, UINT32_MAX, sample, 32u,
               (const struct sockaddr *)&dummy_addr, (socklen_t)sizeof(dummy_addr)) ==
           ZC_URING_ERR_OOB_SLOT);
    assert(zc_uring_stage_tx(
               &u, 0u, max_pkt, ZC_URING_MAX_PKT_BYTES + 1u,
               (const struct sockaddr *)&dummy_addr, (socklen_t)sizeof(dummy_addr)) ==
           ZC_URING_ERR_PKT_TOO_LARGE);
    assert(zc_uring_stage_tx(
               &u, 0u, NULL, 16u,
               (const struct sockaddr *)&dummy_addr, (socklen_t)sizeof(dummy_addr)) ==
           ZC_URING_ERR_INVALID_ARG);
    assert(zc_uring_stage_tx(&u, 0u, sample, 16u, NULL, 16) == ZC_URING_ERR_INVALID_ARG);
    assert(zc_uring_stage_tx(
               &u, 0u, sample, 16u,
               (const struct sockaddr *)&dummy_addr, 0) == ZC_URING_ERR_INVALID_ARG);

    /* Boundary 0-byte and 1500-byte staging */
    assert(zc_uring_stage_tx(
               &u, 0u, NULL, 0u,
               (const struct sockaddr *)&dummy_addr, (socklen_t)sizeof(dummy_addr)) ==
           ZC_URING_OK);
    assert(u.states[0] == ZC_URING_STAGED && u.pkt_lens[0] == 0u);
    assert(zc_uring_stage_tx(
               &u, 1u, max_pkt, ZC_URING_MAX_PKT_BYTES,
               (const struct sockaddr *)&dummy_addr, (socklen_t)sizeof(dummy_addr)) ==
           ZC_URING_OK);
    assert(u.states[1] == ZC_URING_STAGED && u.pkt_lens[1] == ZC_URING_MAX_PKT_BYTES);
    assert(zc_uring_stage_tx(
               &u, 5u, sample, 32u,
               (const struct sockaddr *)&dummy_addr, (socklen_t)sizeof(dummy_addr)) ==
           ZC_URING_OK);
    assert(zc_uring_count_staged(&u) == 3u);

    /* Re-staging or reclaiming a STAGED slot MUST be rejected */
    assert(zc_uring_stage_tx(
               &u, 5u, poison, 32u,
               (const struct sockaddr *)&dummy_addr, (socklen_t)sizeof(dummy_addr)) ==
           ZC_URING_ERR_SLOT_STAGED);
    assert(memcmp(u.pkts[5], sample, 32u) == 0);
    assert(zc_uring_reclaim_slot(&u, 5u) == ZC_URING_ERR_SLOT_STAGED);

    /* Transition STAGED -> IN_FLIGHT */
    uint32_t inflight_slots[ZC_URING_MAX_BATCH];
    uint32_t inflight_count = 0u;
    assert(zc_uring_mark_staged_in_flight(&u, inflight_slots, &inflight_count) == ZC_URING_OK);
    assert(inflight_count == 3u);
    assert(inflight_slots[0] == 0u && inflight_slots[1] == 1u && inflight_slots[2] == 5u);
    assert(u.in_flight == 3u);
    assert_uring_invariant(&u);

    /* Safety Theorem 2: stage_tx & reclaim_slot on IN_FLIGHT slot MUST be rejected */
    assert(zc_uring_stage_tx(
               &u, 5u, poison, 32u,
               (const struct sockaddr *)&dummy_addr, (socklen_t)sizeof(dummy_addr)) ==
           ZC_URING_ERR_SLOT_IN_FLIGHT);
    assert(memcmp(u.pkts[5], sample, 32u) == 0);
    assert(zc_uring_reclaim_slot(&u, 5u) == ZC_URING_ERR_SLOT_IN_FLIGHT);
    assert(u.states[5] == ZC_URING_IN_FLIGHT);

    /* Safety Theorem 3: zc_uring_close with in_flight > 0 MUST be rejected */
    assert(zc_uring_close(&u) == ZC_URING_ERR_IN_FLIGHT);
    assert(u.open == true);
    assert_uring_invariant(&u);

    /* Complete slot 5 -> COMPLETED; stage slot 6 -> STAGED; reclaim_all_completed
     * must ONLY reclaim slot 5 and leave IN_FLIGHT (0, 1) and STAGED (6) untouched. */
    assert(zc_uring_complete_slot(&u, 5u) == ZC_URING_OK);
    assert(u.states[5] == ZC_URING_COMPLETED && u.in_flight == 2u);
    assert(zc_uring_stage_tx(
               &u, 6u, sample, 32u,
               (const struct sockaddr *)&dummy_addr, (socklen_t)sizeof(dummy_addr)) ==
           ZC_URING_OK);
    assert(zc_uring_reclaim_all_completed(&u) == ZC_URING_OK);
    assert(u.states[5] == ZC_URING_IDLE);
    assert(u.states[0] == ZC_URING_IN_FLIGHT);
    assert(u.states[1] == ZC_URING_IN_FLIGHT);
    assert(u.states[6] == ZC_URING_STAGED);
    assert(u.in_flight == 2u);
    assert(zc_uring_close(&u) == ZC_URING_ERR_IN_FLIGHT);

    /* Saturated ring recv_batch rejection (STAGED and IN_FLIGHT) */
    assert(zc_uring_init(&sat, 64u, false) == ZC_URING_OK);
    for (uint32_t i = 0u; i < ZC_URING_MAX_BATCH; ++i) {
        assert(zc_uring_stage_tx(
                   &sat, i, sample, 32u,
                   (const struct sockaddr *)&dummy_addr, (socklen_t)sizeof(dummy_addr)) ==
               ZC_URING_OK);
    }
    uint32_t dummy_recvd = 99u;
    uint64_t dummy_sys   = 99u;
    assert(zc_uring_recv_batch(&sat, 0, 8u, NULL, NULL, &dummy_recvd, &dummy_sys) ==
           ZC_URING_ERR_SLOT_STAGED);
    assert(dummy_recvd == 0u && dummy_sys == 0u);
    assert(zc_uring_mark_staged_in_flight(&sat, NULL, NULL) == ZC_URING_OK);
    assert(sat.in_flight == ZC_URING_MAX_BATCH);
    assert(zc_uring_recv_batch(&sat, 0, 8u, NULL, NULL, &dummy_recvd, &dummy_sys) ==
           ZC_URING_ERR_SLOT_IN_FLIGHT);
    assert(zc_uring_close(&sat) == ZC_URING_ERR_IN_FLIGHT);
    assert(zc_uring_complete_all(&sat) == ZC_URING_OK);
    assert(sat.in_flight == 0u);
    assert(zc_uring_close(&sat) == ZC_URING_OK);

    /* Drain remaining in_flight on u -> close succeeds -> double-close safe */
    assert(zc_uring_complete_all(&u) == ZC_URING_OK);
    assert(u.in_flight == 0u);
    assert_uring_invariant(&u);
    assert(zc_uring_close(&u) == ZC_URING_OK);
    assert(u.open == false);
    assert(u.ring_fd == -1);
    assert(u.sq_ring == NULL && u.cq_ring == NULL && u.sqes == NULL);

    /* Double-close & closed-ring terminal guards */
    assert(zc_uring_close(&u) == ZC_URING_ERR_CLOSED);
    assert(zc_uring_close(&u) == ZC_URING_ERR_CLOSED);
    assert(zc_uring_stage_tx(
               &u, 0u, sample, 32u,
               (const struct sockaddr *)&dummy_addr, (socklen_t)sizeof(dummy_addr)) ==
           ZC_URING_ERR_CLOSED);
    assert(zc_uring_reclaim_slot(&u, 0u) == ZC_URING_ERR_CLOSED);
    assert(zc_uring_reclaim_all_completed(&u) == ZC_URING_ERR_CLOSED);
    assert(zc_uring_submit_tx_batch(&u, 0, NULL, NULL) == ZC_URING_ERR_CLOSED);
    assert(zc_uring_recv_batch(&u, 0, 1u, NULL, NULL, NULL, NULL) == ZC_URING_ERR_CLOSED);

    /* Power-of-two SQ/CQ wraparound across UINT32_MAX - 5 .. UINT32_MAX + 5 */
    const uint32_t sizes[] = { 1u, 2u, 4u, 16u, 64u, 128u, 256u };
    for (size_t si = 0u; si < sizeof(sizes) / sizeof(sizes[0]); ++si) {
        uint32_t cap  = sizes[si];
        uint32_t mask = cap - 1u;
        for (int32_t dh = -5; dh <= 5; ++dh) {
            uint32_t head = (uint32_t)((uint64_t)UINT32_MAX + (uint64_t)(int64_t)dh);
            for (uint32_t occ = 0u; occ <= cap; ++occ) {
                uint32_t tail = head + occ; /* intentional uint32_t wrap */
                assert(zc_uring_ring_used(head, tail) == occ);
                assert(zc_uring_ring_free(head, tail, cap) == cap - occ);
            }
            uint32_t idx = zc_uring_ring_index(head, mask);
            assert(idx == (head % cap));
        }
    }

    printf("[PASS] Suite 1: State-Machine, InFlight Safety, Double-Close & Ring Wraparound "
           "(mode: %s)\n",
#if defined(ZC_URING_FORCE_FALLBACK)
           "ZC_URING_FORCE_FALLBACK"
#elif ZC_URING_COMPILE_NATIVE
           "native Linux io_uring"
#else
           "platform fallback"
#endif
    );
}

/* =========================================================================
 * Suite 2: Real Linux Kernel io_uring Loopback UDP Correctness
 * ========================================================================= */

static void run_udp_batch_roundtrip(
    ZcIoUring                *tx_u,
    ZcIoUring                *rx_u,
    int                       tx_fd,
    int                       rx_fd,
    const struct sockaddr_in *rx_addr,
    uint32_t                  batch_id,
    uint32_t                  batch_size,
    uint64_t                  expected_syscalls
) {
    uint8_t  expected_pkts[ZC_URING_MAX_BATCH][ZC_URING_MAX_PKT_BYTES];
    uint32_t expected_lens[ZC_URING_MAX_BATCH];
    bool     seen[ZC_URING_MAX_BATCH];
    memset(seen, 0, sizeof(seen));

    /* Stage `batch_size` uniquely checksummed packets of varying sizes */
    for (uint32_t i = 0u; i < batch_size; ++i) {
        uint32_t plen = 16u + ((i * 197u + batch_id * 53u) % (ZC_URING_MAX_PKT_BYTES - 16u + 1u));
        if (i == batch_size - 1u) {
            plen = ZC_URING_MAX_PKT_BYTES; /* explicitly test full 1500 B MTU */
        }
        expected_lens[i] = plen;
        build_test_packet(expected_pkts[i], batch_id, i, plen);
        assert(zc_uring_stage_tx(
                   tx_u, i, expected_pkts[i], plen,
                   (const struct sockaddr *)rx_addr, (socklen_t)sizeof(*rx_addr)) ==
               ZC_URING_OK);
    }

    uint32_t sent   = 0u;
    uint64_t tx_sys = 0u;
    assert(zc_uring_submit_tx_batch(tx_u, tx_fd, &sent, &tx_sys) == ZC_URING_OK);
    assert(sent == batch_size);
    if (!tx_u->sqpoll_active) {
        if (tx_u->using_io_uring || ZC_URING_HAVE_MMSG) {
            assert(tx_sys == expected_syscalls);
        } else {
            assert(tx_sys == (uint64_t)batch_size);
        }
    }
    assert(tx_u->in_flight == 0u);
    assert_uring_invariant(tx_u);
    for (uint32_t i = 0u; i < batch_size; ++i) {
        assert(tx_u->states[i] == ZC_URING_COMPLETED);
    }
    assert(zc_uring_reclaim_all_completed(tx_u) == ZC_URING_OK);

    /* Receive batch & verify 100% bit-exact payload parity */
    uint32_t got_total = 0u;
    uint32_t spins     = 0u;
    uint64_t rx_calls  = 0u;
    while (got_total < batch_size) {
        uint32_t rx_slots[ZC_URING_MAX_BATCH];
        uint32_t rx_lens[ZC_URING_MAX_BATCH];
        uint32_t got    = 0u;
        uint64_t rx_sys = 0u;
        assert(zc_uring_recv_batch(
                   rx_u, rx_fd, batch_size - got_total,
                   rx_slots, rx_lens, &got, &rx_sys) == ZC_URING_OK);
        rx_calls += rx_sys;
        assert(rx_u->in_flight == 0u);
        assert_uring_invariant(rx_u);
        if (got == 0u) {
            assert(++spins < 100000u);
            if (spins > 64u) {
                (void)wait_fd_readable(rx_fd, 100);
            }
            continue;
        }
        for (uint32_t k = 0u; k < got; ++k) {
            uint32_t slot = rx_slots[k];
            uint32_t plen = rx_lens[k];
            uint32_t seq  = UINT32_MAX;
            assert(slot < ZC_URING_MAX_BATCH);
            assert(rx_u->states[slot] == ZC_URING_COMPLETED);
            assert(rx_u->pkt_lens[slot] == plen);
            assert(verify_test_packet(rx_u->pkts[slot], plen, batch_id, &seq));
            assert(seq < batch_size);
            assert(!seen[seq]);
            assert(plen == expected_lens[seq]);
            assert(memcmp(rx_u->pkts[slot], expected_pkts[seq], (size_t)plen) == 0);
            seen[seq] = true;
        }
        got_total += got;
        assert(zc_uring_reclaim_all_completed(rx_u) == ZC_URING_OK);
    }

    for (uint32_t i = 0u; i < batch_size; ++i) {
        assert(seen[i]);
    }
    if (!rx_u->sqpoll_active && expected_syscalls == 1u) {
        if (rx_u->using_io_uring || ZC_URING_HAVE_MMSG) {
            assert(rx_calls == 1u);
        } else {
            assert(rx_calls >= (uint64_t)batch_size);
        }
    }
}

static void suite_2_real_io_uring_loopback_correctness(void) {
    static ZcIoUring tx_u;
    static ZcIoUring rx_u;
    static ZcIoUring shared_u;
    static ZcIoUring small_tx;
    static ZcIoUring small_rx;
    static ZcIoUring sqpoll_tx;
    static ZcIoUring sqpoll_rx;

    int tx_fd = -1;
    int rx_fd = -1;
    struct sockaddr_in rx_addr;
    create_loopback_udp_pair(&tx_fd, &rx_fd, &rx_addr);

    assert(zc_uring_init(&tx_u, 64u, false) == ZC_URING_OK);
    assert(zc_uring_init(&rx_u, 64u, false) == ZC_URING_OK);

#if defined(ZC_URING_FORCE_FALLBACK)
    assert(tx_u.using_io_uring == false);
    assert(rx_u.using_io_uring == false);
#elif ZC_URING_COMPILE_NATIVE
    /* Verify real Linux kernel io_uring is active on this kernel! */
    assert(tx_u.using_io_uring == true);
    assert(rx_u.using_io_uring == true);
    assert(tx_u.ring_fd >= 0 && rx_u.ring_fd >= 0);
    assert(tx_u.sq_entries >= 64u && rx_u.sq_entries >= 64u);
#endif

    /* 2a. Exact batches of 1, 7, 32, 64 uniquely checksummed UDP packets */
    const uint32_t batches[] = { 1u, 7u, 32u, 64u };
    for (size_t bi = 0u; bi < sizeof(batches) / sizeof(batches[0]); ++bi) {
        run_udp_batch_roundtrip(
            &tx_u, &rx_u, tx_fd, rx_fd, &rx_addr,
            (uint32_t)(100u + bi), batches[bi], 1u);
    }

    /* 2b. Zero-byte UDP datagram roundtrip */
    {
        uint32_t sent = 0u, got = 0u;
        uint32_t rx_slots[4];
        uint32_t rx_lens[4];
        uint64_t tx_sys = 0u, rx_sys = 0u;
        assert(zc_uring_stage_tx(
                   &tx_u, 0u, NULL, 0u,
                   (const struct sockaddr *)&rx_addr, (socklen_t)sizeof(rx_addr)) ==
               ZC_URING_OK);
        assert(zc_uring_submit_tx_batch(&tx_u, tx_fd, &sent, &tx_sys) == ZC_URING_OK);
        assert(sent == 1u && tx_sys == 1u);
        for (uint32_t attempt = 0u; attempt < 32u && got == 0u; ++attempt) {
            assert(wait_fd_readable(rx_fd, 100));
            assert(zc_uring_recv_batch(&rx_u, rx_fd, 4u, rx_slots, rx_lens, &got, &rx_sys) ==
                   ZC_URING_OK);
        }
        assert(got == 1u);
        if (rx_u.using_io_uring || ZC_URING_HAVE_MMSG) {
            assert(rx_sys == 1u);
        } else {
            assert(rx_sys == 2u); /* 1 datagram + 1 EAGAIN */
        }
        assert(rx_lens[0] == 0u);
        assert(rx_u.states[rx_slots[0]] == ZC_URING_COMPLETED);
        assert(zc_uring_reclaim_all_completed(&tx_u) == ZC_URING_OK);
        assert(zc_uring_reclaim_all_completed(&rx_u) == ZC_URING_OK);
    }

    /* 2c. Partial RX (queue 7, request 64 -> 7 COMPLETED + 57 IDLE via -EAGAIN, 1 syscall)
     *     and Empty RX (queue 0, request 16 -> 0 received, 1 syscall, ZC_URING_OK) */
    {
        uint8_t pkt[64];
        for (uint32_t i = 0u; i < 7u; ++i) {
            build_test_packet(pkt, 777u, i, 64u);
            assert(zc_uring_stage_tx(
                       &tx_u, i, pkt, 64u,
                       (const struct sockaddr *)&rx_addr, (socklen_t)sizeof(rx_addr)) ==
                   ZC_URING_OK);
        }
        uint32_t sent = 0u, got = 0u;
        uint64_t tx_sys = 0u, rx_sys = 0u;
        uint32_t rx_slots[ZC_URING_MAX_BATCH];
        uint32_t rx_lens[ZC_URING_MAX_BATCH];
        assert(zc_uring_submit_tx_batch(&tx_u, tx_fd, &sent, &tx_sys) == ZC_URING_OK);
        assert(sent == 7u);
        if (tx_u.using_io_uring || ZC_URING_HAVE_MMSG) {
            assert(tx_sys == 1u);
        } else {
            assert(tx_sys == 7u);
        }

        bool seen7[7] = { false, false, false, false, false, false, false };
        uint32_t got_total = 0u;
        uint64_t total_rx_sys = 0u;
        for (uint32_t attempt = 0u; attempt < 32u && got_total < 7u; ++attempt) {
            assert(wait_fd_readable(rx_fd, 100));
            got = 0u;
            rx_sys = 0u;
            assert(zc_uring_recv_batch(
                       &rx_u, rx_fd, 64u, rx_slots, rx_lens, &got, &rx_sys) == ZC_URING_OK);
            total_rx_sys += rx_sys;
            assert(rx_u.in_flight == 0u);
            assert_uring_invariant(&rx_u);
            for (uint32_t k = 0u; k < got; ++k) {
                uint32_t seq = UINT32_MAX;
                assert(verify_test_packet(rx_u.pkts[rx_slots[k]], rx_lens[k], 777u, &seq));
                assert(seq < 7u && !seen7[seq]);
                seen7[seq] = true;
            }
            got_total += got;
            assert(zc_uring_reclaim_all_completed(&rx_u) == ZC_URING_OK);
        }
        assert(got_total == 7u);
        if (rx_u.using_io_uring || ZC_URING_HAVE_MMSG) {
            assert(total_rx_sys == 1u);
        } else {
            assert(total_rx_sys >= 8u); /* 7 datagrams + >=1 EAGAIN */
        }
        assert(zc_uring_reclaim_all_completed(&tx_u) == ZC_URING_OK);

        /* Empty socket drain -> 0 packets, 1 syscall, all slots IDLE */
        got = 99u;
        rx_sys = 99u;
        assert(zc_uring_recv_batch(
                   &rx_u, rx_fd, 16u, rx_slots, rx_lens, &got, &rx_sys) == ZC_URING_OK);
        assert(got == 0u && rx_sys == 1u);
        assert(rx_u.in_flight == 0u);
        for (uint32_t i = 0u; i < 16u; ++i) {
            assert(rx_u.states[i] == ZC_URING_IDLE);
        }
    }

    /* 2d. Interleaved TX+RX on a SINGLE ring:
     *     slots 0..3 staged TX while slots 4..7 receive RX via IORING_OP_RECVMSG! */
    {
        int peer_tx_fd = -1, peer_rx_fd = -1;
        struct sockaddr_in peer_rx_addr;
        create_loopback_udp_pair(&peer_tx_fd, &peer_rx_fd, &peer_rx_addr);

        assert(zc_uring_init(&shared_u, 64u, false) == ZC_URING_OK);

        uint8_t tx_expected[4][256];
        uint8_t rx_expected[4][192];

        /* Stage slots 0..3 for outbound TX on shared_u */
        for (uint32_t i = 0u; i < 4u; ++i) {
            build_test_packet(tx_expected[i], 901u, i, 256u);
            assert(zc_uring_stage_tx(
                       &shared_u, i, tx_expected[i], 256u,
                       (const struct sockaddr *)&peer_rx_addr,
                       (socklen_t)sizeof(peer_rx_addr)) == ZC_URING_OK);
        }

        /* External peer sends 4 distinct packets into rx_fd */
        for (uint32_t i = 0u; i < 4u; ++i) {
            build_test_packet(rx_expected[i], 902u, i, 192u);
            ssize_t sr = sendto(peer_tx_fd, rx_expected[i], 192u, 0,
                                (const struct sockaddr *)&rx_addr,
                                (socklen_t)sizeof(rx_addr));
            assert(sr == 192);
        }

        /* shared_u receives into free slots 4..7 without disturbing STAGED 0..3 */
        uint32_t rx_slots[4];
        uint32_t rx_lens[4];
        uint32_t last_rx_slots[4] = { 0u, 0u, 0u, 0u };
        uint32_t last_rx_count    = 0u;
        uint32_t total_recvd      = 0u;
        uint64_t total_rx_sys     = 0u;
        bool rx_seen[4] = { false, false, false, false };
        for (uint32_t attempt = 0u; attempt < 32u && total_recvd < 4u; ++attempt) {
            assert(wait_fd_readable(rx_fd, 100));
            uint32_t recvd  = 0u;
            uint64_t rx_sys = 0u;
            assert(zc_uring_recv_batch(
                       &shared_u, rx_fd, 4u - total_recvd, rx_slots, rx_lens, &recvd, &rx_sys) == ZC_URING_OK);
            total_rx_sys += rx_sys;
            assert(shared_u.in_flight == 0u);
            assert_uring_invariant(&shared_u);
            for (uint32_t k = 0u; k < recvd; ++k) {
                uint32_t slot = rx_slots[k];
                uint32_t seq  = UINT32_MAX;
                assert(slot >= 4u && slot <= 7u);
                assert(shared_u.states[slot] == ZC_URING_COMPLETED);
                assert(verify_test_packet(shared_u.pkts[slot], rx_lens[k], 902u, &seq));
                assert(seq < 4u && !rx_seen[seq]);
                assert(memcmp(shared_u.pkts[slot], rx_expected[seq], 192u) == 0);
                rx_seen[seq] = true;
                last_rx_slots[k] = slot;
            }
            if (recvd > 0u) {
                last_rx_count = recvd;
            }
            total_recvd += recvd;
        }
        assert(total_recvd == 4u && last_rx_count >= 1u);
        if (shared_u.using_io_uring || ZC_URING_HAVE_MMSG) {
            assert(total_rx_sys == 1u);
            assert(last_rx_count == 4u);
        } else {
            assert(total_rx_sys >= 4u);
        }
        /* Slots 0..3 must still be STAGED with intact TX payloads */
        for (uint32_t i = 0u; i < 4u; ++i) {
            assert(shared_u.states[i] == ZC_URING_STAGED);
            assert(memcmp(shared_u.pkts[i], tx_expected[i], 256u) == 0);
        }

        /* Now submit STAGED TX slots 0..3; COMPLETED RX slots 4..7 stay intact */
        uint32_t sent   = 0u;
        uint64_t tx_sys = 0u;
        assert(zc_uring_submit_tx_batch(&shared_u, tx_fd, &sent, &tx_sys) == ZC_URING_OK);
        assert(sent == 4u);
        if (shared_u.using_io_uring || ZC_URING_HAVE_MMSG) {
            assert(tx_sys == 1u);
        } else {
            assert(tx_sys == 4u);
        }
        assert(shared_u.in_flight == 0u);
        for (uint32_t i = 0u; i < 4u; ++i) {
            assert(shared_u.states[i] == ZC_URING_COMPLETED);
        }
        for (uint32_t k = 0u; k < last_rx_count; ++k) {
            uint32_t slot = last_rx_slots[k];
            uint32_t seq  = UINT32_MAX;
            assert(shared_u.states[slot] == ZC_URING_COMPLETED);
            assert(verify_test_packet(shared_u.pkts[slot], 192u, 902u, &seq));
            assert(memcmp(shared_u.pkts[slot], rx_expected[seq], 192u) == 0);
        }

        /* Verify peer received all 4 outbound TX packets bit-for-bit */
        bool tx_seen[4] = { false, false, false, false };
        for (uint32_t i = 0u; i < 4u; ++i) {
            uint8_t buf[256];
            ssize_t rr = recvfrom(peer_rx_fd, buf, sizeof(buf), 0, NULL, NULL);
            assert(rr == 256);
            uint32_t seq = UINT32_MAX;
            assert(verify_test_packet(buf, 256u, 901u, &seq));
            assert(seq < 4u && !tx_seen[seq]);
            assert(memcmp(buf, tx_expected[seq], 256u) == 0);
            tx_seen[seq] = true;
        }

        assert(zc_uring_close(&shared_u) == ZC_URING_OK);
        (void)close(peer_tx_fd);
        (void)close(peer_rx_fd);
    }

    /* 2e. Small ring (entries = 16) chunked 64-packet batch test */
    {
        assert(zc_uring_init(&small_tx, 16u, false) == ZC_URING_OK);
        assert(zc_uring_init(&small_rx, 16u, false) == ZC_URING_OK);
        uint64_t expected_chunks = small_tx.using_io_uring ? (64u / small_tx.sq_entries) : 1u;
        if (expected_chunks == 0u) {
            expected_chunks = 1u;
        }
        run_udp_batch_roundtrip(
            &small_tx, &small_rx, tx_fd, rx_fd, &rx_addr,
            555u, 64u, expected_chunks);
        assert(zc_uring_close(&small_tx) == ZC_URING_OK);
        assert(zc_uring_close(&small_rx) == ZC_URING_OK);
    }

#if ZC_URING_COMPILE_NATIVE
    /* 2f. Real async kernel IN_FLIGHT protection test */
    if (tx_u.using_io_uring) {
        uint8_t p0[128], p1[128];
        build_test_packet(p0, 888u, 0u, 128u);
        build_test_packet(p1, 888u, 1u, 128u);
        assert(zc_uring_stage_tx(
                   &tx_u, 0u, p0, 128u,
                   (const struct sockaddr *)&rx_addr, (socklen_t)sizeof(rx_addr)) == ZC_URING_OK);
        assert(zc_uring_stage_tx(
                   &tx_u, 1u, p1, 128u,
                   (const struct sockaddr *)&rx_addr, (socklen_t)sizeof(rx_addr)) == ZC_URING_OK);

        uint32_t sub = 0u;
        uint64_t sys = 0u;
        assert(zc_uring_submit_tx_async(&tx_u, tx_fd, &sub, &sys) == ZC_URING_OK);
        assert(sub == 2u && tx_u.in_flight == 2u);
        assert_uring_invariant(&tx_u);

        /* Real kernel IN_FLIGHT slots reject overwrite, manual bypass & ring close! */
        assert(zc_uring_stage_tx(
                   &tx_u, 0u, p1, 128u,
                   (const struct sockaddr *)&rx_addr, (socklen_t)sizeof(rx_addr)) ==
               ZC_URING_ERR_SLOT_IN_FLIGHT);
        assert(zc_uring_complete_slot(&tx_u, 0u) == ZC_URING_ERR_SLOT_IN_FLIGHT);
        assert(zc_uring_complete_all(&tx_u) == ZC_URING_ERR_IN_FLIGHT);
        assert(zc_uring_close(&tx_u) == ZC_URING_ERR_IN_FLIGHT);
        /* Over-waiting beyond submitted async TX count rejects instead of deadlocking */
        assert(zc_uring_wait_tx_completions(&tx_u, 3u, NULL, NULL) == ZC_URING_ERR_INVALID_ARG);

        /* Drain real kernel CQEs */
        uint32_t comp = 0u;
        uint64_t wsys = 0u;
        assert(zc_uring_wait_tx_completions(&tx_u, 2u, &comp, &wsys) == ZC_URING_OK);
        assert(comp == 2u && tx_u.in_flight == 0u);
        assert(tx_u.states[0] == ZC_URING_COMPLETED && tx_u.states[1] == ZC_URING_COMPLETED);
        assert(zc_uring_reclaim_all_completed(&tx_u) == ZC_URING_OK);

        /* Drain those 2 UDP packets from rx_fd */
        uint32_t rx_slots[2], rx_lens[2], got = 0u;
        uint64_t rsys = 0u;
        assert(zc_uring_recv_batch(&rx_u, rx_fd, 2u, rx_slots, rx_lens, &got, &rsys) ==
               ZC_URING_OK);
        assert(got == 2u);
        assert(zc_uring_reclaim_all_completed(&rx_u) == ZC_URING_OK);

        /* 2f-ii. Interleaved async TX + sync RX and async TX + sync TX on a SINGLE ring:
         *        verifies strict CQE tag+bitmask dispatch (zero misattributed RX slots,
         *        zero false rollbacks, zero leaked CQEs in kernel CQ ring). */
        {
            static ZcIoUring mix_u;
            assert(zc_uring_init(&mix_u, 64u, false) == ZC_URING_OK);
            assert(mix_u.using_io_uring == true);

            /* Part A: async TX on slot 0 -> sync recv_batch on SAME ring */
            assert(zc_uring_stage_tx(
                       &mix_u, 0u, p0, 128u,
                       (const struct sockaddr *)&rx_addr, (socklen_t)sizeof(rx_addr)) ==
                   ZC_URING_OK);
            uint32_t asub = 0u;
            assert(zc_uring_submit_tx_async(&mix_u, tx_fd, &asub, NULL) == ZC_URING_OK);
            assert(asub == 1u && mix_u.in_flight == 1u);

            uint32_t mslots[2] = { 99u, 99u };
            uint32_t mlens[2]  = { 99u, 99u };
            uint32_t mgot      = 0u;
            assert(zc_uring_recv_batch(&mix_u, rx_fd, 1u, mslots, mlens, &mgot, NULL) ==
                   ZC_URING_OK);
            assert(mgot == 1u);
            assert(mslots[0] == 1u); /* MUST be RX slot 1, never TX slot 0! */
            assert(mlens[0] == 128u);
            assert(memcmp(mix_u.pkts[1], p0, 128u) == 0);
            assert(mix_u.states[0] == ZC_URING_COMPLETED);
            assert(mix_u.states[1] == ZC_URING_COMPLETED);
            assert(mix_u.in_flight == 0u);
            assert_uring_invariant(&mix_u);

            _Atomic uint32_t *cq_hp = zc_uring_atomic_u32_at(mix_u.cq_ring, mix_u.cq_off_head);
            _Atomic uint32_t *cq_tp = zc_uring_atomic_u32_at(mix_u.cq_ring, mix_u.cq_off_tail);
            assert(zc_uring_ring_used(
                       atomic_load_explicit(cq_hp, memory_order_relaxed),
                       atomic_load_explicit(cq_tp, memory_order_acquire)) == 0u);

            uint32_t mcomp = 0u;
            uint64_t mwsys = 99u;
            assert(zc_uring_wait_tx_completions(&mix_u, 1u, &mcomp, &mwsys) == ZC_URING_OK);
            assert(mcomp == 1u && mwsys == 0u);
            assert(zc_uring_wait_tx_completions(&mix_u, 1u, &mcomp, &mwsys) ==
                   ZC_URING_ERR_INVALID_ARG);
            assert(zc_uring_reclaim_all_completed(&mix_u) == ZC_URING_OK);

            /* Part B: async TX on slot 0 -> sync submit_tx_batch on slot 1 */
            uint64_t pkts_before = mix_u.tx_packets;
            assert(zc_uring_stage_tx(
                       &mix_u, 0u, p0, 128u,
                       (const struct sockaddr *)&rx_addr, (socklen_t)sizeof(rx_addr)) ==
                   ZC_URING_OK);
            assert(zc_uring_submit_tx_async(&mix_u, tx_fd, &asub, NULL) == ZC_URING_OK);
            assert(zc_uring_stage_tx(
                       &mix_u, 1u, p1, 128u,
                       (const struct sockaddr *)&rx_addr, (socklen_t)sizeof(rx_addr)) ==
                   ZC_URING_OK);
            uint32_t msent = 0u;
            assert(zc_uring_submit_tx_batch(&mix_u, tx_fd, &msent, NULL) == ZC_URING_OK);
            assert(msent == 1u);
            assert(mix_u.states[0] == ZC_URING_COMPLETED);
            assert(mix_u.states[1] == ZC_URING_COMPLETED);
            assert(mix_u.in_flight == 0u);
            assert(zc_uring_ring_used(
                       atomic_load_explicit(cq_hp, memory_order_relaxed),
                       atomic_load_explicit(cq_tp, memory_order_acquire)) == 0u);
            assert(zc_uring_wait_tx_completions(&mix_u, 1u, &mcomp, &mwsys) == ZC_URING_OK);
            assert(mcomp == 1u && mwsys == 0u);
            assert(mix_u.tx_packets == pkts_before + 2u); /* zero double-counting */
            assert(zc_uring_close(&mix_u) == ZC_URING_OK);

            /* Drain the 2 packets sent in Part B from rx_fd */
            assert(zc_uring_recv_batch(&rx_u, rx_fd, 2u, rx_slots, rx_lens, &got, &rsys) ==
                   ZC_URING_OK);
            assert(got == 2u);
            assert(zc_uring_reclaim_all_completed(&rx_u) == ZC_URING_OK);
        }
    }
#endif

    /* 2g. Cross-destination per-slot TX batching (64 pkts -> 2 distinct UDP ports)
     *     + failed/partial SENDMSG rollback invariant verification */
    {
        int rx2_tx_dummy = -1, rx2_fd = -1;
        struct sockaddr_in rx2_addr;
        create_loopback_udp_pair(&rx2_tx_dummy, &rx2_fd, &rx2_addr);

        uint8_t expected_pkts[ZC_URING_MAX_BATCH][128];
        for (uint32_t i = 0u; i < ZC_URING_MAX_BATCH; ++i) {
            build_test_packet(expected_pkts[i], 950u + (i & 1u), i, 128u);
            const struct sockaddr *dst =
                ((i & 1u) == 0u) ? (const struct sockaddr *)&rx_addr
                                 : (const struct sockaddr *)&rx2_addr;
            assert(zc_uring_stage_tx(
                       &tx_u, i, expected_pkts[i], 128u, dst, (socklen_t)sizeof(rx_addr)) ==
                   ZC_URING_OK);
        }
        uint32_t sent = 0u;
        uint64_t tsys = 0u;
        assert(zc_uring_submit_tx_batch(&tx_u, tx_fd, &sent, &tsys) == ZC_URING_OK);
        assert(sent == ZC_URING_MAX_BATCH && tx_u.in_flight == 0u);
        if (tx_u.using_io_uring || ZC_URING_HAVE_MMSG) {
            assert(tsys == 1u);
        }
        assert(zc_uring_reclaim_all_completed(&tx_u) == ZC_URING_OK);

        bool seen_even[ZC_URING_MAX_BATCH];
        bool seen_odd[ZC_URING_MAX_BATCH];
        memset(seen_even, 0, sizeof(seen_even));
        memset(seen_odd, 0, sizeof(seen_odd));

        uint32_t rx_slots[ZC_URING_MAX_BATCH], rx_lens[ZC_URING_MAX_BATCH];
        uint32_t got_a = 0u, got_b = 0u;
        uint32_t total_a = 0u, total_b = 0u;
        for (uint32_t attempt = 0u; attempt < 64u && total_a < 32u; ++attempt) {
            assert(wait_fd_readable(rx_fd, 100));
            got_a = 0u;
            assert(zc_uring_recv_batch(&rx_u, rx_fd, 64u, rx_slots, rx_lens, &got_a, NULL) ==
                   ZC_URING_OK);
            for (uint32_t k = 0u; k < got_a; ++k) {
                uint32_t seq = UINT32_MAX;
                assert(verify_test_packet(rx_u.pkts[rx_slots[k]], rx_lens[k], 950u, &seq));
                assert(seq < ZC_URING_MAX_BATCH && (seq & 1u) == 0u && !seen_even[seq]);
                seen_even[seq] = true;
            }
            total_a += got_a;
            assert(zc_uring_reclaim_all_completed(&rx_u) == ZC_URING_OK);
        }
        assert(total_a == 32u);

        for (uint32_t attempt = 0u; attempt < 64u && total_b < 32u; ++attempt) {
            assert(wait_fd_readable(rx2_fd, 100));
            got_b = 0u;
            assert(zc_uring_recv_batch(&rx_u, rx2_fd, 64u, rx_slots, rx_lens, &got_b, NULL) ==
                   ZC_URING_OK);
            for (uint32_t k = 0u; k < got_b; ++k) {
                uint32_t seq = UINT32_MAX;
                assert(verify_test_packet(rx_u.pkts[rx_slots[k]], rx_lens[k], 951u, &seq));
                assert(seq < ZC_URING_MAX_BATCH && (seq & 1u) == 1u && !seen_odd[seq]);
                seen_odd[seq] = true;
            }
            total_b += got_b;
            assert(zc_uring_reclaim_all_completed(&rx_u) == ZC_URING_OK);
        }
        assert(total_b == 32u);

        /* Bad-fd TX error rollback: all slots return to STAGED and in_flight == 0 */
        int bad_fd = dup(tx_fd);
        assert(bad_fd >= 0);
        assert(close(bad_fd) == 0);
        for (uint32_t i = 0u; i < 4u; ++i) {
            assert(zc_uring_stage_tx(
                       &tx_u, i, expected_pkts[i], 128u,
                       (const struct sockaddr *)&rx_addr, (socklen_t)sizeof(rx_addr)) ==
                   ZC_URING_OK);
        }
        uint32_t bad_sent = 99u;
        assert(zc_uring_submit_tx_batch(&tx_u, bad_fd, &bad_sent, NULL) == ZC_URING_ERR_SYSCALL);
        assert(bad_sent == 0u && tx_u.in_flight == 0u && zc_uring_count_staged(&tx_u) == 4u);
        assert_uring_invariant(&tx_u);

        /* Retry those exact rolled-back STAGED slots on valid tx_fd -> all 4 succeed! */
        assert(zc_uring_submit_tx_batch(&tx_u, tx_fd, &sent, NULL) == ZC_URING_OK);
        assert(sent == 4u && tx_u.in_flight == 0u);
        assert(zc_uring_reclaim_all_completed(&tx_u) == ZC_URING_OK);
        uint32_t total_retry = 0u;
        for (uint32_t attempt = 0u; attempt < 32u && total_retry < 4u; ++attempt) {
            assert(wait_fd_readable(rx_fd, 100));
            got_a = 0u;
            assert(zc_uring_recv_batch(&rx_u, rx_fd, 4u - total_retry, rx_slots, rx_lens, &got_a, NULL) ==
                   ZC_URING_OK);
            total_retry += got_a;
            assert(zc_uring_reclaim_all_completed(&rx_u) == ZC_URING_OK);
        }
        assert(total_retry == 4u);

        (void)close(rx2_tx_dummy);
        (void)close(rx2_fd);
    }

#if ZC_TEST_HAVE_SECCOMP
    /* 2h. Real Linux kernel runtime seccomp EPERM & ENOSYS fallback test */
    {
        const int deny_errnos[2] = { EPERM, ENOSYS };
        for (size_t ei = 0u; ei < 2u; ++ei) {
            int deny_err = deny_errnos[ei];
            pid_t pid = fork();
            assert(pid >= 0);
            if (pid == 0) {
                struct sock_filter filter[] = {
                    BPF_STMT(BPF_LD | BPF_W | BPF_ABS,
                             (unsigned int)offsetof(struct seccomp_data, nr)),
                    BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, (unsigned int)SYS_io_uring_setup, 0, 1),
                    BPF_STMT(BPF_RET | BPF_K,
                             SECCOMP_RET_ERRNO | ((unsigned int)deny_err & SECCOMP_RET_DATA)),
                    BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_ALLOW),
                };
                struct sock_fprog prog;
                prog.len    = (unsigned short)(sizeof(filter) / sizeof(filter[0]));
                prog.filter = filter;
                assert(prctl(PR_SET_NO_NEW_PRIVS, 1, 0, 0, 0) == 0);
                assert(prctl(PR_SET_SECCOMP, SECCOMP_MODE_FILTER, &prog) == 0);

                static ZcIoUring fb_tx, fb_rx;
                assert(zc_uring_init(&fb_tx, 64u, true) == ZC_URING_OK);
                assert(zc_uring_init(&fb_rx, 64u, false) == ZC_URING_OK);
                assert(fb_tx.using_io_uring == false && fb_tx.last_setup_errno == deny_err);
                assert(fb_rx.using_io_uring == false && fb_rx.last_setup_errno == deny_err);

                int c_tx = -1, c_rx = -1;
                struct sockaddr_in c_addr;
                create_loopback_udp_pair(&c_tx, &c_rx, &c_addr);
                uint8_t pkt[64];
                build_test_packet(pkt, 999u, 0u, 64u);
                assert(zc_uring_stage_tx(
                           &fb_tx, 0u, pkt, 64u,
                           (const struct sockaddr *)&c_addr, (socklen_t)sizeof(c_addr)) ==
                       ZC_URING_OK);
                uint32_t c_sent = 0u, c_got = 0u, c_slot = 99u, c_len = 99u;
                assert(zc_uring_submit_tx_batch(&fb_tx, c_tx, &c_sent, NULL) == ZC_URING_OK);
                assert(c_sent == 1u);
                assert(zc_uring_recv_batch(&fb_rx, c_rx, 4u, &c_slot, &c_len, &c_got, NULL) ==
                       ZC_URING_OK);
                assert(c_got == 1u && c_len == 64u && memcmp(fb_rx.pkts[c_slot], pkt, 64u) == 0);
                assert(zc_uring_close(&fb_tx) == ZC_URING_OK);
                assert(zc_uring_close(&fb_rx) == ZC_URING_OK);
                (void)close(c_tx);
                (void)close(c_rx);
                _exit(0);
            }
            int wstatus = 0;
            assert(waitpid(pid, &wstatus, 0) == pid);
            assert(WIFEXITED(wstatus) && WEXITSTATUS(wstatus) == 0);
        }
    }
#endif

    /* 2i. Optional IORING_SETUP_SQPOLL transparent probe & 64-packet roundtrip */
    assert(zc_uring_init(&sqpoll_tx, 64u, true) == ZC_URING_OK);
    assert(zc_uring_init(&sqpoll_rx, 64u, true) == ZC_URING_OK);
    run_udp_batch_roundtrip(
        &sqpoll_tx, &sqpoll_rx, tx_fd, rx_fd, &rx_addr, 666u, 64u, 1u);
    printf("[PASS] Suite 2: Loopback UDP Correctness (batches 1/7/32/64 + 0B + partial/empty RX "
           "+ interleaved single-ring + mixed async/sync + 2-port TX + error rollback + "
           "seccomp runtime fallback | io_uring=%s, SQPOLL=%s, "
           "SQPOLL_64pkt_syscalls=TX:%" PRIu64 "/RX:%" PRIu64 ")\n",
           tx_u.using_io_uring ? "true" : "false",
           sqpoll_tx.sqpoll_active ? "active" : "fallback-std",
           sqpoll_tx.tx_syscalls, sqpoll_rx.rx_syscalls);

    assert(zc_uring_close(&sqpoll_tx) == ZC_URING_OK);
    assert(zc_uring_close(&sqpoll_rx) == ZC_URING_OK);
    assert(zc_uring_close(&tx_u) == ZC_URING_OK);
    assert(zc_uring_close(&rx_u) == ZC_URING_OK);
    (void)close(tx_fd);
    (void)close(rx_fd);
}

/* =========================================================================
 * Suite 3: Honest 3-Way Real-OS Loopback UDP Benchmark (12,800 pkts)
 * ========================================================================= */

typedef struct BenchResult {
    uint64_t elapsed_ns;
    uint64_t tx_syscalls;
    uint64_t rx_syscalls;
    uint64_t packets;
    uint64_t checksum_acc;
} BenchResult;

static BenchResult bench_1by1_sendto_recvfrom(
    int                       tx_fd,
    int                       rx_fd,
    const struct sockaddr_in *rx_addr,
    uint32_t                  total_pkts,
    uint32_t                  batch_size,
    uint32_t                  payload_bytes
) {
    static ZC_URING_ALIGNAS(64) uint8_t tx_buf[ZC_URING_MAX_PKT_BYTES];
    static ZC_URING_ALIGNAS(64) uint8_t rx_buf[ZC_URING_MAX_PKT_BYTES];
    BenchResult res;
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
            res.checksum_acc += load_u32_le(rx_buf);
        }
    }

    uint64_t t1 = monotonic_ns();
    res.elapsed_ns = (t1 > t0) ? (t1 - t0) : 1u;
    res.packets    = total_pkts;
    return res;
}

static BenchResult bench_mmsg_batch64(
    int                       tx_fd,
    int                       rx_fd,
    const struct sockaddr_in *rx_addr,
    uint32_t                  total_pkts,
    uint32_t                  batch_size,
    uint32_t                  payload_bytes
) {
    static ZcIoBatchRing tx_ring;
    static ZcIoBatchRing rx_ring;
    static ZC_URING_ALIGNAS(64) uint8_t src_pkt[ZC_IO_MAX_PKT_BYTES];
    BenchResult res;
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
        uint32_t spins     = 0u;
        while (got_total < batch_size) {
            uint16_t lens[ZC_IO_MAX_BATCH];
            uint32_t got    = 0u;
            uint32_t rx_sys = 0u;
            assert(zc_io_ring_recv_batch(
                       &rx_ring, rx_fd, batch_size - got_total,
                       lens, &got, &rx_sys) == ZC_IO_OK);
            if (got == 0u) {
                assert(++spins < 100000u);
                if (spins > 64u) {
                    (void)wait_fd_readable(rx_fd, 100);
                }
                continue;
            }
            for (uint32_t k = 0u; k < got; ++k) {
                assert(lens[k] == payload_bytes);
                res.checksum_acc += load_u32_le(rx_ring.pkts[k]);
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

static BenchResult bench_io_uring_batch64(
    int                       tx_fd,
    int                       rx_fd,
    const struct sockaddr_in *rx_addr,
    uint32_t                  total_pkts,
    uint32_t                  batch_size,
    uint32_t                  payload_bytes,
    bool                      try_sqpoll,
    bool                     *out_sqpoll_active
) {
    static ZcIoUring tx_u;
    static ZcIoUring rx_u;
    static ZC_URING_ALIGNAS(64) uint8_t src_pkt[ZC_URING_MAX_PKT_BYTES];
    BenchResult res;
    memset(&res, 0, sizeof(res));

    assert(zc_uring_init(&tx_u, 128u, try_sqpoll) == ZC_URING_OK);
    assert(zc_uring_init(&rx_u, 128u, try_sqpoll) == ZC_URING_OK);
    if (out_sqpoll_active != NULL) {
        *out_sqpoll_active = tx_u.sqpoll_active && rx_u.sqpoll_active;
    }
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
        uint32_t spins     = 0u;
        while (got_total < batch_size) {
            uint32_t slots[ZC_URING_MAX_BATCH];
            uint32_t lens[ZC_URING_MAX_BATCH];
            uint32_t got    = 0u;
            uint64_t rx_sys = 0u;
            assert(zc_uring_recv_batch(
                       &rx_u, rx_fd, batch_size - got_total,
                       slots, lens, &got, &rx_sys) == ZC_URING_OK);
            if (got == 0u) {
                assert(++spins < 100000u);
                if (spins > 64u) {
                    (void)wait_fd_readable(rx_fd, 100);
                }
                continue;
            }
            for (uint32_t k = 0u; k < got; ++k) {
                assert(lens[k] == payload_bytes);
                res.checksum_acc += load_u32_le(rx_u.pkts[slots[k]]);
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

static void print_bench_row(const char *label, const BenchResult *r, const BenchResult *base) {
    uint64_t total_sys    = r->tx_syscalls + r->rx_syscalls;
    uint64_t base_sys     = base->tx_syscalls + base->rx_syscalls;
    uint64_t ns_per_pkt   = r->elapsed_ns / r->packets;
    uint64_t ratio_x100   = (base->elapsed_ns * UINT64_C(100)) / r->elapsed_ns;
    if (total_sys == 0u) {
        printf("  %-32s | %5" PRIu64 " ns/pkt | %6" PRIu64 " syscalls (TX:%5" PRIu64
               " RX:%5" PRIu64 ") | %2" PRIu64 ".%02" PRIu64 "x vs 1-by-1 | 0 syscalls (SQPOLL)\n",
               label, ns_per_pkt, total_sys, r->tx_syscalls, r->rx_syscalls,
               ratio_x100 / UINT64_C(100), ratio_x100 % UINT64_C(100));
    } else {
        uint64_t sys_red_x100 = (base_sys * UINT64_C(100)) / total_sys;
        printf("  %-32s | %5" PRIu64 " ns/pkt | %6" PRIu64 " syscalls (TX:%5" PRIu64
               " RX:%5" PRIu64 ") | %2" PRIu64 ".%02" PRIu64 "x vs 1-by-1 | %2" PRIu64
               ".%02" PRIu64 "x fewer syscalls\n",
               label, ns_per_pkt, total_sys, r->tx_syscalls, r->rx_syscalls,
               ratio_x100 / UINT64_C(100), ratio_x100 % UINT64_C(100),
               sys_red_x100 / UINT64_C(100), sys_red_x100 % UINT64_C(100));
    }
}

static void suite_3_honest_3way_benchmark(void) {
    const uint32_t total_pkts = 12800u; /* 200 rounds x 64 packets */
    const uint32_t payloads[] = { 256u, 1200u };
    const uint64_t expected_acc =
        ((uint64_t)(total_pkts - 1u) * (uint64_t)total_pkts) / UINT64_C(2);

    int tx_fd = -1, rx_fd = -1;
    struct sockaddr_in rx_addr;
    create_loopback_udp_pair(&tx_fd, &rx_fd, &rx_addr);

    /* Warmup 2048 packets across all 3 paths */
    (void)bench_1by1_sendto_recvfrom(tx_fd, rx_fd, &rx_addr, 2048u, 64u, 256u);
    (void)bench_mmsg_batch64(tx_fd, rx_fd, &rx_addr, 2048u, 64u, 256u);
    (void)bench_io_uring_batch64(tx_fd, rx_fd, &rx_addr, 2048u, 64u, 256u, false, NULL);

    printf("[BENCH] Suite 3: Honest 3-Way Real-OS 127.0.0.1 Loopback UDP "
           "(%u pkts = 200x64, 0 malloc)\n", total_pkts);

    for (size_t pi = 0u; pi < sizeof(payloads) / sizeof(payloads[0]); ++pi) {
        uint32_t plen = payloads[pi];
        printf("  -- Payload: %u bytes --\n", plen);

        BenchResult r_1by1 = bench_1by1_sendto_recvfrom(
            tx_fd, rx_fd, &rx_addr, total_pkts, 64u, plen);
        BenchResult r_mmsg = bench_mmsg_batch64(
            tx_fd, rx_fd, &rx_addr, total_pkts, 64u, plen);
        BenchResult r_uring = bench_io_uring_batch64(
            tx_fd, rx_fd, &rx_addr, total_pkts, 64u, plen, false, NULL);

        assert(r_1by1.checksum_acc  == expected_acc);
        assert(r_mmsg.checksum_acc  == expected_acc);
        assert(r_uring.checksum_acc == expected_acc);

        assert(r_1by1.tx_syscalls == 12800u && r_1by1.rx_syscalls == 12800u);
#if ZC_IO_HAVE_MMSG
        assert(r_mmsg.tx_syscalls == 200u && r_mmsg.rx_syscalls == 200u);
#endif
#if ZC_URING_COMPILE_NATIVE || ZC_URING_HAVE_MMSG
        assert(r_uring.tx_syscalls == 200u && r_uring.rx_syscalls == 200u);
#endif

        print_bench_row("1) 1-by-1 sendto/recvfrom", &r_1by1, &r_1by1);
        print_bench_row("2) sendmmsg/recvmmsg B=64", &r_mmsg, &r_1by1);
#if defined(ZC_URING_FORCE_FALLBACK)
        print_bench_row("3) io_uring (FORCED FALLBACK)", &r_uring, &r_1by1);
#else
        print_bench_row("3) io_uring SENDMSG/RECVMSG B=64", &r_uring, &r_1by1);
#endif

#if ZC_URING_COMPILE_NATIVE
        bool sqpoll_ok = false;
        BenchResult r_sqpoll = bench_io_uring_batch64(
            tx_fd, rx_fd, &rx_addr, total_pkts, 64u, plen, true, &sqpoll_ok);
        assert(r_sqpoll.checksum_acc == expected_acc);
        if (sqpoll_ok) {
            print_bench_row("3b) io_uring SQPOLL B=64", &r_sqpoll, &r_1by1);
        }
#endif
    }

    (void)close(tx_fd);
    (void)close(rx_fd);
    printf("[PASS] Suite 3: 3-Way benchmark completed with exact packet/checksum/syscall accounting\n");
}

/* =========================================================================
 * Suite 4: Wave 2 DEFER_TASKRUN, SEND_ZC 2-CQE Lifecycle & Fixed Buffer Pool
 * ========================================================================= */

static void suite_4_send_zc_2cqe_and_fixed_pool(void) {
    /* 4a. Extended init with ZC_URING_FLAG_DEFER_TASKRUN (graceful fallback safe) */
    static ZcIoUring defer_ring;
    assert(zc_uring_init_ex(&defer_ring, 64u, ZC_URING_FLAG_DEFER_TASKRUN) == ZC_URING_OK);
    assert(defer_ring.open);
    assert_uring_invariant(&defer_ring);
    assert(zc_uring_close(&defer_ring) == ZC_URING_OK);

    /* 4b. Single ZcSendZcSlot 2-CQE strict lifetime verification */
    ZcSendZcSlot slot;
    zc_sendzc_slot_init(&slot, 7u);
    assert(slot.state == ZC_SENDZC_IDLE);
    assert(!zc_sendzc_slot_is_in_flight(&slot));
    assert(zc_sendzc_slot_reusable(&slot));

    /* Submit SEND_ZC -> SUBMITTED (IN_FLIGHT) */
    assert(zc_sendzc_slot_submit(&slot, 512u, 1u) == ZC_URING_OK);
    assert(slot.state == ZC_SENDZC_SUBMITTED);
    assert(zc_sendzc_slot_is_in_flight(&slot));
    assert(!zc_sendzc_slot_reusable(&slot));
    assert(zc_sendzc_slot_reclaim(&slot) == ZC_URING_ERR_SLOT_IN_FLIGHT);
    assert(zc_sendzc_slot_submit(&slot, 512u, 2u) == ZC_URING_ERR_SLOT_IN_FLIGHT);
    /* Out-of-order NOTIF before CQE1 must be rejected */
    assert(zc_sendzc_slot_on_cqe(&slot, 0, ZC_URING_CQE_F_NOTIF) == ZC_URING_ERR_INVALID_ARG);

    /* CQE1 with IORING_CQE_F_MORE -> AWAIT_NOTIF (MUST STAY IN_FLIGHT!) */
    assert(zc_sendzc_slot_on_cqe(&slot, 512, ZC_URING_CQE_F_MORE) == ZC_URING_OK);
    assert(slot.state == ZC_SENDZC_AWAIT_NOTIF);
    assert(slot.cqe1_seen && !slot.notif_seen && slot.tx_res == 512);
    assert(zc_sendzc_slot_is_in_flight(&slot));
    assert(!zc_sendzc_slot_reusable(&slot));
    assert(zc_sendzc_slot_reclaim(&slot) == ZC_URING_ERR_SLOT_IN_FLIGHT);
    assert(zc_sendzc_slot_submit(&slot, 512u, 3u) == ZC_URING_ERR_SLOT_IN_FLIGHT);
    /* Non-NOTIF CQE while awaiting NOTIF must be rejected */
    assert(zc_sendzc_slot_on_cqe(&slot, 512, 0u) == ZC_URING_ERR_INVALID_ARG);

    /* CQE2 with IORING_CQE_F_NOTIF -> COMPLETE (safe to reclaim!) */
    assert(zc_sendzc_slot_on_cqe(&slot, 0, ZC_URING_CQE_F_NOTIF) == ZC_URING_OK);
    assert(slot.state == ZC_SENDZC_COMPLETE);
    assert(slot.notif_seen);
    assert(!zc_sendzc_slot_is_in_flight(&slot));
    assert(zc_sendzc_slot_reusable(&slot));
    assert(zc_sendzc_slot_reclaim(&slot) == ZC_URING_OK);
    assert(slot.state == ZC_SENDZC_IDLE);

    /* 1-CQE fallback (CQE1 without F_MORE) completes immediately */
    assert(zc_sendzc_slot_submit(&slot, 256u, 4u) == ZC_URING_OK);
    assert(zc_sendzc_slot_on_cqe(&slot, 256, 0u) == ZC_URING_OK);
    assert(slot.state == ZC_SENDZC_COMPLETE);
    assert(!zc_sendzc_slot_is_in_flight(&slot));
    assert(zc_sendzc_slot_reclaim(&slot) == ZC_URING_OK);

    /* 4c. Fixed Pre-Registered Buffer Pool (64 slots, 0 malloc, premature reuse blocked) */
    static ZcUringFixedBufPool pool;
    zc_uring_pool_init(&pool);
    assert(zc_uring_pool_verify_invariant(&pool));
    assert(zc_uring_pool_can_close(&pool));

    uint32_t idxs[ZC_URING_MAX_BATCH];
    uint8_t *ptrs[ZC_URING_MAX_BATCH];
    for (uint32_t i = 0u; i < ZC_URING_MAX_BATCH; ++i) {
        assert(zc_uring_pool_acquire(&pool, &idxs[i], &ptrs[i]) == ZC_URING_OK);
        assert(idxs[i] == i && ptrs[i] == pool.bufs[i]);
        memset(ptrs[i], (int)(i & 0xFFu), 128u);
        assert(zc_uring_pool_submit_send_zc(&pool, idxs[i], 128u) == ZC_URING_OK);
    }
    /* Pool exhausted: 65th acquire must fail cleanly without malloc */
    {
        uint32_t extra_idx = 0u;
        uint8_t *extra_ptr = NULL;
        assert(zc_uring_pool_acquire(&pool, &extra_idx, &extra_ptr) == ZC_URING_ERR_SLOT_IN_FLIGHT);
    }
    assert(pool.in_flight_count == ZC_URING_MAX_BATCH);
    assert(!zc_uring_pool_can_close(&pool));
    assert(zc_uring_pool_verify_invariant(&pool));

    /* Deliver CQE1 (F_MORE) to all 64 slots: ALL must still block release & close! */
    for (uint32_t i = 0u; i < ZC_URING_MAX_BATCH; ++i) {
        assert(zc_uring_pool_on_cqe(&pool, i, 128, ZC_URING_CQE_F_MORE) == ZC_URING_OK);
        assert(zc_uring_pool_release(&pool, i) == ZC_URING_ERR_SLOT_IN_FLIGHT);
    }
    assert(pool.in_flight_count == ZC_URING_MAX_BATCH);
    assert(pool.premature_reuse_blocks == ZC_URING_MAX_BATCH);
    assert(!zc_uring_pool_can_close(&pool));
    assert(zc_uring_pool_verify_invariant(&pool));

    /* Deliver CQE2 (F_NOTIF) to all 64 slots: release & close now succeed */
    for (uint32_t i = 0u; i < ZC_URING_MAX_BATCH; ++i) {
        assert(zc_uring_pool_on_cqe(&pool, i, 0, ZC_URING_CQE_F_NOTIF) == ZC_URING_OK);
        assert(zc_uring_pool_release(&pool, i) == ZC_URING_OK);
    }
    assert(pool.in_flight_count == 0u);
    assert(pool.leased_mask == 0u);
    assert(zc_uring_pool_can_close(&pool));
    assert(zc_uring_pool_verify_invariant(&pool));

    /* 512 recycling rounds proving 0 leaks and 0 heap allocations */
    for (uint32_t r = 0u; r < 512u; ++r) {
        uint32_t idx = 0u;
        uint8_t *ptr = NULL;
        assert(zc_uring_pool_acquire(&pool, &idx, &ptr) == ZC_URING_OK);
        assert(zc_uring_pool_submit_send_zc(&pool, idx, 256u) == ZC_URING_OK);
        assert(zc_uring_pool_on_cqe(&pool, idx, 256, ZC_URING_CQE_F_MORE) == ZC_URING_OK);
        assert(zc_uring_pool_on_cqe(&pool, idx, 0, ZC_URING_CQE_F_NOTIF) == ZC_URING_OK);
        assert(zc_uring_pool_release(&pool, idx) == ZC_URING_OK);
    }
    assert(zc_uring_pool_can_close(&pool));
    assert(zc_uring_pool_verify_invariant(&pool));

    printf("[PASS] Suite 4: DEFER_TASKRUN + SEND_ZC 2-CQE lifecycle + fixed pool "
           "(leases=%" PRIu64 ", premature_blocks=%" PRIu64 ", defer_active=%d)\n",
           pool.total_leases, pool.premature_reuse_blocks,
           defer_ring.defer_taskrun_active ? 1 : 0);
}

int main(void) {
    suite_1_state_machine_and_safety();
    suite_2_real_io_uring_loopback_correctness();
    suite_3_honest_3way_benchmark();
    suite_4_send_zc_2cqe_and_fixed_pool();
    printf("ALL C11 IO_URING SUITES PASSED\n");
    return 0;
}
