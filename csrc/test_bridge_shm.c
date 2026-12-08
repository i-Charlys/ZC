/*
 * test_bridge_shm.c — Comprehensive Adversarial & Benchmark Suite for
 *                     `csrc/zcvid_bridge_shm.h` (Milestone 2 Runtime)
 *
 * Zero malloc / zero <stdlib.h> / zero float.
 * Strict ISO C11:
 *   -std=c11 -O3 -Wall -Wextra -Werror -Wpedantic -UNDEBUG
 *   -std=c11 -O1 -g -fsanitize=undefined,address -fno-sanitize-recover=all -Wpedantic
 */

#include "zcvid_bridge_shm.h"

#include <assert.h>
#include <stdio.h>

#if defined(_WIN32)
#  include <windows.h>
#else
#  include <pthread.h>
#  include <signal.h>
#  include <sys/wait.h>
#  include <time.h>
#endif

#if defined(__SANITIZE_ADDRESS__)
#  define ZC_BRIDGE_HAS_ASAN 1
#elif defined(__has_feature)
#  if __has_feature(address_sanitizer)
#    define ZC_BRIDGE_HAS_ASAN 1
#  endif
#endif

static uint64_t now_monotonic_ns(void) {
#if defined(_WIN32)
    static LARGE_INTEGER freq;
    LARGE_INTEGER ctr;
    if (freq.QuadPart == 0) {
        (void)QueryPerformanceFrequency(&freq);
    }
    (void)QueryPerformanceCounter(&ctr);
    return (uint64_t)((ctr.QuadPart * 1000000000ULL) / (uint64_t)freq.QuadPart);
#else
    struct timespec ts;
    int rc = clock_gettime(CLOCK_MONOTONIC, &ts);
    assert(rc == 0);
    return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
#endif
}

static void print_ns_tenths(const char *label, uint64_t total_ns, uint64_t iters) {
    uint64_t tenths = (total_ns * 10ULL) / (iters > 0u ? iters : 1u);
    uint64_t whole = tenths / 10ULL;
    uint64_t frac = tenths % 10ULL;
    printf("  %-34s : %llu.%llu ns/op (%llu iters, %llu us total)\n",
           label,
           (unsigned long long)whole,
           (unsigned long long)frac,
           (unsigned long long)iters,
           (unsigned long long)(total_ns / 1000ULL));
}

/* =========================================================================
 * Test 1: ABI Layout, Dynamic Page Size & Wire Header Validation
 * ========================================================================= */

static void test_abi_and_wire_validation(void) {
    size_t pg = zc_bridge_page_size();
    assert(pg >= 4096u);
    assert((pg & (pg - 1u)) == 0u);

    /* Valid frame roundtrip matching Lean 4 concrete vector */
    uint8_t payload[4] = { 0x41u, 0x42u, 0x43u, 0x44u };
    ZcBridgeMsgHdr hdr;
    hdr.magic = ZC_BRIDGE_HDR_MAGIC;
    hdr.schema_version = 1u;
    hdr.flags = ZC_BRIDGE_FLAG_FNV1A_TAG;
    hdr.msg_type = 42u;
    hdr.payload_len = 4u;
    hdr.seq = 7u;
    hdr.payload_tag = zc_bridge_compute_tag(&hdr, payload, 4u);

    assert(zc_bridge_hdr_validate(&hdr, 1u, 64u, payload) == ZC_BRIDGE_OK);

    /* Tampered magic */
    ZcBridgeMsgHdr bad = hdr;
    bad.magic = 0xDEADBEEFu;
    assert(zc_bridge_hdr_validate(&bad, 1u, 64u, payload) == ZC_BRIDGE_ERR_MAGIC);

    /* Tampered schema */
    bad = hdr;
    bad.schema_version = 99u;
    assert(zc_bridge_hdr_validate(&bad, 1u, 64u, payload) == ZC_BRIDGE_ERR_SCHEMA);

    /* Tampered length (> max_payload) */
    bad = hdr;
    bad.payload_len = 0xFFFFFFFFu;
    assert(zc_bridge_hdr_validate(&bad, 1u, 64u, payload) == ZC_BRIDGE_ERR_LEN);

    /* Tampered single byte in payload */
    uint8_t tampered[4] = { 0x41u, 0x42u, 0x43u, 0x45u };
    assert(zc_bridge_hdr_validate(&hdr, 1u, 64u, tampered) == ZC_BRIDGE_ERR_TAG);

    /* Tampered tag */
    bad = hdr;
    bad.payload_tag ^= 1ULL;
    assert(zc_bridge_hdr_validate(&bad, 1u, 64u, payload) == ZC_BRIDGE_ERR_TAG);

    printf("[PASS] Test 1: ABI 32B header, dynamic page_size=%zu, wire validation\n", pg);
}

/* =========================================================================
 * Test 2: Mode 0 (ZC_BRIDGE_MODE_INPROC)
 * ========================================================================= */

typedef struct InprocBenchCtx {
    uint64_t acc;
} InprocBenchCtx;

static int32_t inproc_echo_handler(
    void *ctx,
    const ZcBridgeMsgHdr *hdr,
    const uint8_t *payload,
    uint8_t *resp_buf,
    uint32_t resp_cap,
    uint32_t *out_resp_len
) {
    InprocBenchCtx *bctx = (InprocBenchCtx *)ctx;
    if (hdr == NULL || hdr->magic != ZC_BRIDGE_HDR_MAGIC) {
        return ZC_BRIDGE_ERR_MAGIC;
    }
    if (hdr->payload_len > resp_cap) {
        return ZC_BRIDGE_ERR_TOO_LARGE;
    }
    if (hdr->payload_len > 0u && payload != NULL && resp_buf != NULL) {
        memcpy(resp_buf, payload, (size_t)hdr->payload_len);
        bctx->acc += (uint64_t)payload[0] + (uint64_t)hdr->seq;
    }
    if (out_resp_len != NULL) {
        *out_resp_len = hdr->payload_len;
    }
    return ZC_BRIDGE_OK;
}

static void test_mode_inproc(void) {
    ZcBridgeInprocChannel ch;
    InprocBenchCtx ctx = { 0u };
    assert(zc_bridge_inproc_init(&ch, inproc_echo_handler, &ctx, ZC_BRIDGE_SCHEMA_V1) ==
           ZC_BRIDGE_OK);

    uint8_t req[64];
    uint8_t resp[64];
    uint32_t resp_len = 0u;
    uint32_t i;
    for (i = 0u; i < 64u; ++i) {
        req[i] = (uint8_t)(i * 3u + 7u);
    }
    memset(resp, 0, sizeof(resp));

    assert(zc_bridge_inproc_call(&ch, 100u, req, 64u, resp, 64u, &resp_len) == ZC_BRIDGE_OK);
    assert(resp_len == 64u);
    assert(memcmp(req, resp, 64u) == 0);
    assert(ctx.acc == (uint64_t)req[0] + 1u);

    printf("[PASS] Test 2: Mode 0 (ZC_BRIDGE_MODE_INPROC) direct handoff\n");
}

/* =========================================================================
 * Test 3: Mode 1 (ZC_BRIDGE_MODE_SHM_TRUSTED) Split-Page Zero-Copy Ring
 * ========================================================================= */

static void test_mode_shm_trusted(void) {
    ZcBridgeChannel ch;
    assert(zc_bridge_channel_open(&ch, ZC_BRIDGE_MODE_SHM_TRUSTED, 8u, 128u, ZC_BRIDGE_SCHEMA_V1) ==
           ZC_BRIDGE_OK);

    size_t pg = zc_bridge_page_size();
    assert(ch.page_size == pg);
    assert((ch.prod_bytes % pg) == 0u);
    assert((ch.cons_bytes % pg) == 0u);
    assert(ch.prod_rw != NULL && ch.prod_ro != NULL);
    assert(ch.cons_rw != NULL && ch.cons_ro != NULL);

    /* Reject non-power-of-two slot_count */
    ZcBridgeChannel bad_ch;
    assert(zc_bridge_channel_open(&bad_ch, ZC_BRIDGE_MODE_SHM_TRUSTED, 6u, 64u, 1u) ==
           ZC_BRIDGE_ERR_ARG);

    /* Empty receive */
    const uint8_t *view = NULL;
    ZcBridgeMsgHdr hdr;
    assert(zc_bridge_recv_trusted(&ch, &view, &hdr) == ZC_BRIDGE_ERR_EMPTY);

    /* Fill all 8 slots, verify 9th fails with ZC_BRIDGE_ERR_FULL */
    uint8_t msg[64];
    uint32_t k;
    for (k = 0u; k < 8u; ++k) {
        memset(msg, (int)(0x20u + k), sizeof(msg));
        assert(zc_bridge_send(&ch, 10u + k, ZC_BRIDGE_FLAG_NONE, msg, 64u) == ZC_BRIDGE_OK);
    }
    assert(zc_bridge_send(&ch, 99u, ZC_BRIDGE_FLAG_NONE, msg, 64u) == ZC_BRIDGE_ERR_FULL);

    /* Zero-copy receive and release all 8 slots */
    for (k = 0u; k < 8u; ++k) {
        assert(zc_bridge_recv_trusted(&ch, &view, &hdr) == ZC_BRIDGE_OK);
        assert(hdr.msg_type == 10u + k);
        assert(hdr.payload_len == 64u);
        assert(hdr.seq == (uint64_t)(k + 1u));
        assert(view != NULL);
        assert(view[0] == (uint8_t)(0x20u + k));
        assert(view[63] == (uint8_t)(0x20u + k));
        assert(zc_bridge_recv_trusted_release(&ch) == ZC_BRIDGE_OK);
    }
    assert(zc_bridge_recv_trusted(&ch, &view, &hdr) == ZC_BRIDGE_ERR_EMPTY);

    /* Wrap-around stress (100 frames on 8-slot ring) */
    uint8_t dst[64];
    for (k = 0u; k < 100u; ++k) {
        memset(msg, (int)(k & 0xFFu), sizeof(msg));
        assert(zc_bridge_send(&ch, k, ZC_BRIDGE_FLAG_NONE, msg, 64u) == ZC_BRIDGE_OK);
        assert(zc_bridge_recv_trusted_copy(&ch, dst, 64u, &hdr) == ZC_BRIDGE_OK);
        assert(hdr.payload_len == 64u);
        assert(memcmp(msg, dst, 64u) == 0);
    }

    assert(zc_bridge_channel_accepted_count(&ch) == 108u);
    zc_bridge_channel_close(&ch);
    printf("[PASS] Test 3: Mode 1 (SHM_TRUSTED) split-page zero-copy ring (108 frames)\n");
}

/* =========================================================================
 * Test 4: Hardware Split-Page MMU PROT_READ Enforcement (POSIX fork)
 * ========================================================================= */

static void test_split_page_mmu_ro_enforcement(void) {
#if defined(_WIN32)
    printf("[SKIP] Test 4: POSIX fork() MMU SIGSEGV probe (Win32 uses MapViewOfFile FILE_MAP_READ)\n");
#elif defined(ZC_BRIDGE_HAS_ASAN)
    /* Under ASan, deliberate SIGSEGV in forked child is intercepted by ASan's
     * signal handler; still verify lockdown APIs succeed cleanly. */
    ZcBridgeChannel ch;
    assert(zc_bridge_channel_open(&ch, ZC_BRIDGE_MODE_SHM_TRUSTED, 4u, 64u, 1u) == ZC_BRIDGE_OK);
    assert(zc_bridge_lockdown_consumer_view(&ch) == ZC_BRIDGE_OK);
    assert(ch.mmu_split_active);
    assert(ch.prod_rw == NULL && ch.prod_ro != NULL);
    zc_bridge_channel_close(&ch);
    printf("[PASS] Test 4: Split-page MMU lockdown verified (SIGSEGV fork probe skipped under ASan)\n");
#else
    ZcBridgeChannel ch;
    assert(zc_bridge_channel_open(&ch, ZC_BRIDGE_MODE_SHM_TRUSTED, 4u, 64u, 1u) == ZC_BRIDGE_OK);

    /* Child 1: Consumer attempts illegal write to Producer page -> must die with SIGSEGV/SIGBUS */
    fflush(stdout);
    pid_t pid1 = fork();
    assert(pid1 >= 0);
    if (pid1 == 0) {
        if (zc_bridge_lockdown_consumer_view(&ch) != ZC_BRIDGE_OK) {
            _exit(2);
        }
        volatile uint8_t *illegal_prod_write = (volatile uint8_t *)(uintptr_t)ch.prod_ro;
        *illegal_prod_write = 0xAAu;
        _exit(3); /* Must never reach here */
    }
    int st1 = 0;
    assert(waitpid(pid1, &st1, 0) == pid1);
    assert(WIFSIGNALED(st1));
    assert(WTERMSIG(st1) == SIGSEGV || WTERMSIG(st1) == SIGBUS);

    /* Child 2: Producer attempts illegal write to Consumer page -> must die with SIGSEGV/SIGBUS */
    fflush(stdout);
    pid_t pid2 = fork();
    assert(pid2 >= 0);
    if (pid2 == 0) {
        if (zc_bridge_lockdown_producer_view(&ch) != ZC_BRIDGE_OK) {
            _exit(2);
        }
        volatile uint8_t *illegal_cons_write = (volatile uint8_t *)(uintptr_t)ch.cons_ro;
        *illegal_cons_write = 0xBBu;
        _exit(3); /* Must never reach here */
    }
    int st2 = 0;
    assert(waitpid(pid2, &st2, 0) == pid2);
    assert(WIFSIGNALED(st2));
    assert(WTERMSIG(st2) == SIGSEGV || WTERMSIG(st2) == SIGBUS);

    zc_bridge_channel_close(&ch);
    printf("[PASS] Test 4: Hardware MMU PROT_READ enforcement (both cross-page writes SIGSEGV)\n");
#endif
}

/* =========================================================================
 * Test 5: Zero-Copy Sealed memfd Large-Payload Transfer & EPERM Rejection
 * ========================================================================= */

static uint8_t g_large_payload[65536];

static void test_sealed_memfd_transfer(void) {
    size_t i;
    for (i = 0u; i < sizeof(g_large_payload); ++i) {
        g_large_payload[i] = (uint8_t)((i * 131u + 17u) & 0xFFu);
    }

    int32_t fd = -1;
    int32_t rc = zc_bridge_seal_payload_fd(g_large_payload, sizeof(g_large_payload), &fd);

#if defined(__linux__) && defined(SYS_memfd_create) && !defined(ZC_BRIDGE_DISABLE_MEMFD)
    assert(rc == ZC_BRIDGE_OK);
    assert(fd >= 0);

    /* Attempting write() on sealed memfd MUST fail with EPERM */
    uint8_t poke = 0xFFu;
    errno = 0;
    ssize_t wr = write((int)fd, &poke, 1u);
    assert(wr == -1);
    assert(errno == EPERM);

    /* Attempting ftruncate() on sealed memfd MUST fail with EPERM */
    errno = 0;
    int tr = ftruncate((int)fd, 128);
    assert(tr == -1);
    assert(errno == EPERM);

    /* Consumer verifies all 4 seals and maps PROT_READ zero-copy */
    const uint8_t *ro_ptr = NULL;
    size_t mapped_len = 0u;
    assert(zc_bridge_verify_sealed_fd(fd, sizeof(g_large_payload), &ro_ptr, &mapped_len) ==
           ZC_BRIDGE_OK);
    assert(ro_ptr != NULL);
    assert(mapped_len == sizeof(g_large_payload));
    assert(memcmp(ro_ptr, g_large_payload, sizeof(g_large_payload)) == 0);
    assert(zc_bridge_unmap_sealed_fd(ro_ptr, mapped_len) == ZC_BRIDGE_OK);
    (void)close((int)fd);

    /* Unsealed memfd MUST be rejected with ZC_BRIDGE_ERR_UNSEALED */
    long raw_unsealed = syscall(SYS_memfd_create, "zc_unsealed_probe",
                                (unsigned int)(MFD_CLOEXEC | MFD_ALLOW_SEALING));
    assert(raw_unsealed >= 0);
    int ufd = (int)raw_unsealed;
    assert(ftruncate(ufd, 4096) == 0);
    const uint8_t *bad_ptr = NULL;
    size_t bad_len = 0u;
    assert(zc_bridge_verify_sealed_fd((int32_t)ufd, 4096u, &bad_ptr, &bad_len) ==
           ZC_BRIDGE_ERR_UNSEALED);
    assert(bad_ptr == NULL);
    (void)close(ufd);

    printf("[PASS] Test 5: Sealed memfd 64 KiB zero-copy + write()/ftruncate() EPERM + unsealed reject\n");
#else
    assert(rc == -ENOSYS);
    assert(fd == -1);
    const uint8_t *ro_ptr = NULL;
    size_t mapped_len = 0u;
    assert(zc_bridge_verify_sealed_fd(0, 64u, &ro_ptr, &mapped_len) == -ENOSYS);
    printf("[PASS] Test 5: Sealed memfd clean -ENOSYS degradation verified\n");
#endif
}

/* =========================================================================
 * Test 6: LIVE Adversarial TOCTOU Attack Stress Test (50,000 iterations)
 * ========================================================================= */

#define TOCTOU_SLOT_COUNT  16u
#define TOCTOU_MAX_PAYLOAD 96u
#define TOCTOU_ITERS       50000u

typedef struct HostileAttackerCtx {
    uint8_t *prod_rw;
    uint32_t data_offset;
    uint32_t slot_count;
    uint32_t slot_stride;
    uint32_t max_payload;
    zc_bridge_au64 stop_flag;
    zc_bridge_au64 attack_rounds;
} HostileAttackerCtx;

static uint8_t toctou_expected_byte(uint64_t seq, uint32_t idx) {
    return (uint8_t)(((seq * 31ULL) ^ (uint64_t)idx ^ 0x5AULL) & 0xFFULL);
}

static void write_volatile_bytes(volatile uint8_t *dst, const uint8_t *src, size_t n) {
    size_t i;
    for (i = 0u; i < n; ++i) {
        dst[i] = src[i];
    }
}

#if defined(_WIN32)
static DWORD WINAPI hostile_attacker_thread(LPVOID arg)
#else
static void *hostile_attacker_thread(void *arg)
#endif
{
    HostileAttackerCtx *ctx = (HostileAttackerCtx *)arg;
    ZcBridgeProdCtrl *pctrl = (ZcBridgeProdCtrl *)(void *)ctx->prod_rw;
    uint64_t round = 1u;
    uint64_t seq = 1u;
    uint8_t valid_payload[TOCTOU_MAX_PAYLOAD];
    uint8_t raw_hdr[32];

    while (zc_bridge_u64_load_acq(&ctx->stop_flag) == 0u) {
        uint32_t slot = (uint32_t)(round & (uint64_t)(ctx->slot_count - 1u));
        volatile uint8_t *vslot =
            (volatile uint8_t *)(ctx->prod_rw + (size_t)ctx->data_offset +
                                 (size_t)slot * (size_t)ctx->slot_stride);

        if ((round & 3u) == 0u) {
            /* Emit a legitimately signed frame so consumer accepts real data amidst chaos */
            uint32_t plen = 32u + (uint32_t)(seq & 63u);
            uint32_t j;
            for (j = 0u; j < plen; ++j) {
                valid_payload[j] = toctou_expected_byte(seq, j);
            }
            ZcBridgeMsgHdr hdr;
            hdr.magic = ZC_BRIDGE_HDR_MAGIC;
            hdr.schema_version = ZC_BRIDGE_SCHEMA_V1;
            hdr.flags = ZC_BRIDGE_FLAG_FNV1A_TAG;
            hdr.msg_type = 0x1234u;
            hdr.payload_len = plen;
            hdr.seq = seq++;
            hdr.payload_tag = zc_bridge_compute_tag(&hdr, valid_payload, plen);

            memcpy(raw_hdr, &hdr, sizeof(raw_hdr));
            write_volatile_bytes(vslot + 32u, valid_payload, (size_t)plen);
            write_volatile_bytes(vslot, raw_hdr, sizeof(raw_hdr));
            zc_bridge_u64_store_rel(&pctrl->prod_head, round + 1u);
        } else if ((round & 3u) == 1u) {
            /* Hostile Attack A: prod_head = 0xDEADBEEF & payload_len = 0xFFFFFFFF */
            ZcBridgeMsgHdr evil;
            evil.magic = ZC_BRIDGE_HDR_MAGIC;
            evil.schema_version = ZC_BRIDGE_SCHEMA_V1;
            evil.flags = ZC_BRIDGE_FLAG_FNV1A_TAG;
            evil.msg_type = 0x9999u;
            evil.payload_len = 0xFFFFFFFFu;
            evil.seq = 0xDEADBEEFULL;
            evil.payload_tag = 0xCAFEBABE12345678ULL;
            memcpy(raw_hdr, &evil, sizeof(raw_hdr));
            write_volatile_bytes(vslot, raw_hdr, sizeof(raw_hdr));
            zc_bridge_u64_store_rel(&pctrl->prod_head, 0xDEADBEEFULL);
        } else if ((round & 3u) == 2u) {
            /* Hostile Attack B: TOCTOU mid-flight payload byte flipping on a signed frame */
            uint32_t plen = 64u;
            uint32_t j;
            for (j = 0u; j < plen; ++j) {
                valid_payload[j] = toctou_expected_byte(seq, j);
            }
            ZcBridgeMsgHdr hdr;
            hdr.magic = ZC_BRIDGE_HDR_MAGIC;
            hdr.schema_version = ZC_BRIDGE_SCHEMA_V1;
            hdr.flags = ZC_BRIDGE_FLAG_FNV1A_TAG;
            hdr.msg_type = 0x1234u;
            hdr.payload_len = plen;
            hdr.seq = seq++;
            hdr.payload_tag = zc_bridge_compute_tag(&hdr, valid_payload, plen);
            memcpy(raw_hdr, &hdr, sizeof(raw_hdr));
            write_volatile_bytes(vslot, raw_hdr, sizeof(raw_hdr));
            write_volatile_bytes(vslot + 32u, valid_payload, (size_t)plen);
            zc_bridge_u64_store_rel(&pctrl->prod_head, round + 1u);
            /* Immediately flip payload bytes right after publishing to race consumer */
            vslot[32u + (round & 63u)] = (uint8_t)(vslot[32u + (round & 63u)] ^ 0xFFu);
            vslot[32u + ((round + 17u) & 63u)] = (uint8_t)(vslot[32u + ((round + 17u) & 63u)] ^ 0xA5u);
        } else {
            /* Hostile Attack C: corrupt magic / schema + wraparound prod_head */
            vslot[0] = (uint8_t)(round & 0xFFu);
            vslot[4] = 0x7Fu;
            vslot[12] = 0xFFu;
            vslot[13] = 0xFFu;
            zc_bridge_u64_store_rel(&pctrl->prod_head, 0xFFFFFFFFFFFFFFFFULL - (round & 15u));
        }

        round += 1u;
        if ((round & 1023u) == 0u) {
            zc_bridge_u64_store_rlx(&ctx->attack_rounds, round);
        }
    }
    zc_bridge_u64_store_rel(&ctx->attack_rounds, round);
#if defined(_WIN32)
    return 0;
#else
    return NULL;
#endif
}

static void test_live_adversarial_toctou_attack(void) {
    ZcBridgeChannel ch;
    assert(zc_bridge_channel_open(&ch, ZC_BRIDGE_MODE_SHM_UNTRUSTED,
                                  TOCTOU_SLOT_COUNT, TOCTOU_MAX_PAYLOAD,
                                  ZC_BRIDGE_SCHEMA_V1) == ZC_BRIDGE_OK);

    /* Seed one valid frame before starting the chaos storm so accepted >= 1 is guaranteed */
    uint8_t seed_buf[48];
    uint32_t j;
    for (j = 0u; j < 48u; ++j) {
        seed_buf[j] = toctou_expected_byte(1u, j);
    }
    assert(zc_bridge_send(&ch, 0x1234u, ZC_BRIDGE_FLAG_FNV1A_TAG, seed_buf, 48u) == ZC_BRIDGE_OK);

    uint8_t priv_buf[TOCTOU_MAX_PAYLOAD];
    ZcBridgeMsgHdr hdr;
    assert(zc_bridge_recv_untrusted(&ch, priv_buf, sizeof(priv_buf), &hdr) == ZC_BRIDGE_OK);
    assert(hdr.payload_len == 48u);
    assert(memcmp(priv_buf, seed_buf, 48u) == 0);

    /* Launch hostile attacker thread */
    HostileAttackerCtx actx;
    memset(&actx, 0, sizeof(actx));
    actx.prod_rw = ch.prod_rw;
    actx.data_offset = ch.data_offset;
    actx.slot_count = ch.slot_count;
    actx.slot_stride = ch.slot_stride;
    actx.max_payload = ch.max_payload;
    zc_bridge_u64_init(&actx.stop_flag, 0u);
    zc_bridge_u64_init(&actx.attack_rounds, 0u);

#if defined(_WIN32)
    HANDLE thr = CreateThread(NULL, 0, hostile_attacker_thread, &actx, 0, NULL);
    assert(thr != NULL);
#else
    pthread_t thr;
    assert(pthread_create(&thr, NULL, hostile_attacker_thread, &actx) == 0);
#endif

    uint64_t ok_cnt = 0u;
    uint64_t err_magic = 0u;
    uint64_t err_schema = 0u;
    uint64_t err_len = 0u;
    uint64_t err_tag = 0u;
    uint64_t err_empty = 0u;
    uint64_t corrupted_accepted = 0u;

    uint32_t iter;
    for (iter = 0u; iter < TOCTOU_ITERS; ++iter) {
        memset(&hdr, 0, sizeof(hdr));
        int32_t rc = zc_bridge_recv_untrusted(&ch, priv_buf, sizeof(priv_buf), &hdr);
        if (rc == ZC_BRIDGE_OK) {
            ok_cnt += 1u;
            /* Verify EVERY accepted frame is 100% intact on private non-shared buffer */
            assert(hdr.magic == ZC_BRIDGE_HDR_MAGIC);
            assert(hdr.schema_version == ZC_BRIDGE_SCHEMA_V1);
            assert(hdr.payload_len <= TOCTOU_MAX_PAYLOAD);
            assert(zc_bridge_compute_tag(&hdr, priv_buf, hdr.payload_len) == hdr.payload_tag);
            for (j = 0u; j < hdr.payload_len; ++j) {
                if (priv_buf[j] != toctou_expected_byte(hdr.seq, j)) {
                    corrupted_accepted += 1u;
                }
            }
        } else if (rc == ZC_BRIDGE_ERR_MAGIC) {
            err_magic += 1u;
        } else if (rc == ZC_BRIDGE_ERR_SCHEMA) {
            err_schema += 1u;
        } else if (rc == ZC_BRIDGE_ERR_LEN) {
            err_len += 1u;
        } else if (rc == ZC_BRIDGE_ERR_TAG) {
            err_tag += 1u;
        } else if (rc == ZC_BRIDGE_ERR_EMPTY) {
            err_empty += 1u;
            zc_bridge_cpu_relax();
        } else {
            assert(0 && "Unexpected error code in recv_untrusted");
        }
    }

    zc_bridge_u64_store_rel(&actx.stop_flag, 1u);
#if defined(_WIN32)
    (void)WaitForSingleObject(thr, INFINITE);
    (void)CloseHandle(thr);
#else
    assert(pthread_join(thr, NULL) == 0);
#endif

    uint64_t total_rejected = err_magic + err_schema + err_len + err_tag;
    uint64_t attack_rounds = zc_bridge_u64_load_acq(&actx.attack_rounds);
    assert(corrupted_accepted == 0u);
    assert(total_rejected > 0u);
    assert(attack_rounds > 0u);

    zc_bridge_channel_close(&ch);
    printf("[PASS] Test 6: Live TOCTOU attack (%u iters, %llu attack rounds): "
           "ok=%llu, rejected=%llu (magic=%llu schema=%llu len=%llu tag=%llu), "
           "corrupted_accepted=%llu\n",
           (unsigned)TOCTOU_ITERS,
           (unsigned long long)attack_rounds,
           (unsigned long long)ok_cnt,
           (unsigned long long)total_rejected,
           (unsigned long long)err_magic,
           (unsigned long long)err_schema,
           (unsigned long long)err_len,
           (unsigned long long)err_tag,
           (unsigned long long)corrupted_accepted);
}

/* =========================================================================
 * Test 7: Honest 4-Way Latency Benchmark (64-Byte Payload, Zero Float)
 * ========================================================================= */

static volatile uint64_t g_bench_sink = 0u;

static void run_4way_benchmark(void) {
#if defined(ZC_BRIDGE_HAS_ASAN)
    const uint64_t pipe_iters = 5000u;
    const uint64_t shm_iters = 20000u;
    const uint64_t inproc_iters = 50000u;
#else
    const uint64_t pipe_iters = 50000u;
    const uint64_t shm_iters = 200000u;
    const uint64_t inproc_iters = 500000u;
#endif

    uint8_t tx_buf[64];
    uint8_t rx_buf[64];
    uint32_t j;
    for (j = 0u; j < 64u; ++j) {
        tx_buf[j] = (uint8_t)(j ^ 0x5Au);
    }
    memset(rx_buf, 0, sizeof(rx_buf));

    printf("\n=== 4-Way Bridge Latency Benchmark (64-byte payload, exact integer ns/op) ===\n");

    /* 1. OS pipe() syscall IPC */
#if !defined(_WIN32)
    {
        int fds[2];
        assert(pipe(fds) == 0);
        uint64_t acc = 0u;
        uint64_t t0 = now_monotonic_ns();
        uint64_t k;
        for (k = 0u; k < pipe_iters; ++k) {
            tx_buf[0] = (uint8_t)(k & 0xFFu);
            ssize_t w = write(fds[1], tx_buf, 64u);
            assert(w == 64);
            ssize_t r = read(fds[0], rx_buf, 64u);
            assert(r == 64);
            acc += (uint64_t)rx_buf[0];
        }
        uint64_t t1 = now_monotonic_ns();
        g_bench_sink ^= acc;
        (void)close(fds[0]);
        (void)close(fds[1]);
        print_ns_tenths("1. OS pipe() (read/write syscall)", t1 - t0, pipe_iters);
    }
#else
    (void)pipe_iters;
    printf("  1. OS pipe() (POSIX only)         : N/A on Win32\n");
#endif

    /* 2. zc bridge shm(untrusted) — copy-once + FNV-1a-64 validation */
    {
        ZcBridgeChannel ch;
        assert(zc_bridge_channel_open(&ch, ZC_BRIDGE_MODE_SHM_UNTRUSTED, 64u, 64u, 1u) ==
               ZC_BRIDGE_OK);
        ZcBridgeMsgHdr hdr;
        uint64_t acc = 0u;
        uint64_t t0 = now_monotonic_ns();
        uint64_t k;
        for (k = 0u; k < shm_iters; ++k) {
            tx_buf[0] = (uint8_t)(k & 0xFFu);
            int32_t s = zc_bridge_send(&ch, 1u, ZC_BRIDGE_FLAG_FNV1A_TAG, tx_buf, 64u);
            assert(s == ZC_BRIDGE_OK);
            int32_t r = zc_bridge_recv_untrusted(&ch, rx_buf, 64u, &hdr);
            assert(r == ZC_BRIDGE_OK);
            acc += (uint64_t)rx_buf[0];
        }
        uint64_t t1 = now_monotonic_ns();
        g_bench_sink ^= acc;
        zc_bridge_channel_close(&ch);
        print_ns_tenths("2. zc bridge shm(untrusted)", t1 - t0, shm_iters);
    }

    /* 3. zc bridge shm(trusted) — split-page zero-copy */
    {
        ZcBridgeChannel ch;
        assert(zc_bridge_channel_open(&ch, ZC_BRIDGE_MODE_SHM_TRUSTED, 64u, 64u, 1u) ==
               ZC_BRIDGE_OK);
        ZcBridgeMsgHdr hdr;
        const uint8_t *view = NULL;
        uint64_t acc = 0u;
        uint64_t t0 = now_monotonic_ns();
        uint64_t k;
        for (k = 0u; k < shm_iters; ++k) {
            tx_buf[0] = (uint8_t)(k & 0xFFu);
            int32_t s = zc_bridge_send(&ch, 1u, ZC_BRIDGE_FLAG_NONE, tx_buf, 64u);
            assert(s == ZC_BRIDGE_OK);
            int32_t r = zc_bridge_recv_trusted(&ch, &view, &hdr);
            assert(r == ZC_BRIDGE_OK);
            acc += (uint64_t)view[0];
            assert(zc_bridge_recv_trusted_release(&ch) == ZC_BRIDGE_OK);
        }
        uint64_t t1 = now_monotonic_ns();
        g_bench_sink ^= acc;
        zc_bridge_channel_close(&ch);
        print_ns_tenths("3. zc bridge shm(trusted)", t1 - t0, shm_iters);
    }

    /* 4. zc bridge inproc — direct call */
    {
        ZcBridgeInprocChannel ch;
        InprocBenchCtx ctx = { 0u };
        assert(zc_bridge_inproc_init(&ch, inproc_echo_handler, &ctx, 1u) == ZC_BRIDGE_OK);
        uint32_t resp_len = 0u;
        uint64_t acc = 0u;
        uint64_t t0 = now_monotonic_ns();
        uint64_t k;
        for (k = 0u; k < inproc_iters; ++k) {
            tx_buf[0] = (uint8_t)(k & 0xFFu);
            int32_t rc = zc_bridge_inproc_call(&ch, 1u, tx_buf, 64u, rx_buf, 64u, &resp_len);
            assert(rc == ZC_BRIDGE_OK);
            acc += (uint64_t)rx_buf[0];
        }
        uint64_t t1 = now_monotonic_ns();
        g_bench_sink ^= (acc ^ ctx.acc);
        print_ns_tenths("4. zc bridge inproc (direct)", t1 - t0, inproc_iters);
    }
}

int main(void) {
    test_abi_and_wire_validation();
    test_mode_inproc();
    test_mode_shm_trusted();
    test_split_page_mmu_ro_enforcement();
    test_sealed_memfd_transfer();
    test_live_adversarial_toctou_attack();
    run_4way_benchmark();
    printf("\nALL BRIDGE SHM RUNTIME TESTS PASSED (sink=%llu)\n",
           (unsigned long long)g_bench_sink);
    return 0;
}
