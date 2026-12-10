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
#  include <sys/socket.h>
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

#define TOCTOU_POLYMAC_K1 0xA1B2C3D4E5F60718ULL
#define TOCTOU_POLYMAC_K2 0x9988776655443322ULL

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
            hdr.flags = ZC_BRIDGE_FLAG_POLYMAC_TAG;
            hdr.msg_type = 0x1234u;
            hdr.payload_len = plen;
            hdr.seq = seq++;
            hdr.payload_tag = zc_bridge_compute_polymac(
                &hdr, valid_payload, plen, TOCTOU_POLYMAC_K1, TOCTOU_POLYMAC_K2);

            memcpy(raw_hdr, &hdr, sizeof(raw_hdr));
            write_volatile_bytes(vslot + 32u, valid_payload, (size_t)plen);
            write_volatile_bytes(vslot, raw_hdr, sizeof(raw_hdr));
            zc_bridge_u64_store_rel(&pctrl->prod_head, round + 1u);
        } else if ((round & 3u) == 1u) {
            /* Hostile Attack A: prod_head = 0xDEADBEEF & payload_len = 0xFFFFFFFF */
            ZcBridgeMsgHdr evil;
            evil.magic = ZC_BRIDGE_HDR_MAGIC;
            evil.schema_version = ZC_BRIDGE_SCHEMA_V1;
            evil.flags = ZC_BRIDGE_FLAG_POLYMAC_TAG;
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
            hdr.flags = ZC_BRIDGE_FLAG_POLYMAC_TAG;
            hdr.msg_type = 0x1234u;
            hdr.payload_len = plen;
            hdr.seq = seq++;
            hdr.payload_tag = zc_bridge_compute_polymac(
                &hdr, valid_payload, plen, TOCTOU_POLYMAC_K1, TOCTOU_POLYMAC_K2);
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

    /* Verify unkeyed SHM_UNTRUSTED fails closed (no silent FNV-1a fallback) */
    uint8_t seed_buf[48];
    uint32_t j;
    for (j = 0u; j < 48u; ++j) {
        seed_buf[j] = toctou_expected_byte(1u, j);
    }
    uint8_t priv_buf[TOCTOU_MAX_PAYLOAD];
    ZcBridgeMsgHdr hdr;
    assert(zc_bridge_send(&ch, 0x1234u, ZC_BRIDGE_FLAG_NONE, seed_buf, 48u) ==
           ZC_BRIDGE_ERR_AUTH);
    assert(zc_bridge_recv_untrusted(&ch, priv_buf, sizeof(priv_buf), &hdr) ==
           ZC_BRIDGE_ERR_AUTH);

    /* Configure keyed PolyMAC authenticator and seed one valid frame */
    assert(zc_bridge_channel_set_auth_key(&ch, TOCTOU_POLYMAC_K1, TOCTOU_POLYMAC_K2) ==
           ZC_BRIDGE_OK);
    assert(zc_bridge_send(&ch, 0x1234u, ZC_BRIDGE_FLAG_NONE, seed_buf, 48u) == ZC_BRIDGE_OK);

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

    /* Wait until attacker thread has actually started mutating shared slots
     * (prevents 2-core CI VM startup race where receiver finishes before attacker runs). */
    while (zc_bridge_u64_load_acq(&actx.attack_rounds) < 64u) {
        zc_bridge_cpu_relax();
    }

    uint64_t ok_cnt = 0u;
    uint64_t err_magic = 0u;
    uint64_t err_schema = 0u;
    uint64_t err_len = 0u;
    uint64_t err_tag = 0u;
    uint64_t err_replay = 0u;
    uint64_t err_empty = 0u;
    uint64_t corrupted_accepted = 0u;
    uint64_t prev_accepted_seq = hdr.seq;

    uint32_t iter;
    for (iter = 0u; iter < TOCTOU_ITERS * 4u; ++iter) {
        if (iter >= TOCTOU_ITERS &&
            (err_magic + err_schema + err_len + err_tag + err_replay) > 0u) {
            break;
        }
        memset(&hdr, 0, sizeof(hdr));
        int32_t rc = zc_bridge_recv_untrusted(&ch, priv_buf, sizeof(priv_buf), &hdr);
        if (rc == ZC_BRIDGE_OK) {
            ok_cnt += 1u;
            /* Verify EVERY accepted frame is 100% intact & strictly monotonic on private buffer */
            assert(hdr.magic == ZC_BRIDGE_HDR_MAGIC);
            assert(hdr.schema_version == ZC_BRIDGE_SCHEMA_V1);
            assert(hdr.payload_len <= TOCTOU_MAX_PAYLOAD);
            assert(hdr.seq > prev_accepted_seq);
            prev_accepted_seq = hdr.seq;
            assert(zc_bridge_compute_polymac(&hdr, priv_buf, hdr.payload_len,
                                             TOCTOU_POLYMAC_K1, TOCTOU_POLYMAC_K2) ==
                   hdr.payload_tag);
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
        } else if (rc == ZC_BRIDGE_ERR_TAG || rc == ZC_BRIDGE_ERR_AUTH) {
            err_tag += 1u;
        } else if (rc == ZC_BRIDGE_ERR_REPLAY) {
            err_replay += 1u;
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

    uint64_t total_rejected = err_magic + err_schema + err_len + err_tag + err_replay;
    uint64_t attack_rounds = zc_bridge_u64_load_acq(&actx.attack_rounds);
    assert(corrupted_accepted == 0u);
    assert(total_rejected > 0u);
    assert(attack_rounds > 0u);

    zc_bridge_channel_close(&ch);
    printf("[PASS] Test 6: Live TOCTOU attack (%u iters, %llu attack rounds): "
           "ok=%llu, rejected=%llu (magic=%llu schema=%llu len=%llu tag=%llu replay=%llu empty=%llu), "
           "corrupted_accepted=%llu\n",
           (unsigned)TOCTOU_ITERS,
           (unsigned long long)attack_rounds,
           (unsigned long long)ok_cnt,
           (unsigned long long)total_rejected,
           (unsigned long long)err_magic,
           (unsigned long long)err_schema,
           (unsigned long long)err_len,
           (unsigned long long)err_tag,
           (unsigned long long)err_replay,
           (unsigned long long)err_empty,
           (unsigned long long)corrupted_accepted);
}

/* =========================================================================
 * Test 8: Keyed Dual-RNS PolyMAC, Forgery Rejection, CT Compare & Secure Zero
 * ========================================================================= */

static void inject_raw_slot_frame(
    ZcBridgeChannel *ch,
    const ZcBridgeMsgHdr *hdr,
    const uint8_t *payload,
    uint32_t payload_len
) {
    uint64_t head = ch->local_prod_head;
    uint32_t slot_idx = (uint32_t)(head & (uint64_t)ch->slot_mask);
    uint8_t *slot_ptr =
        ch->prod_rw + (size_t)ch->data_offset + (size_t)slot_idx * (size_t)ch->slot_stride;
    memcpy(slot_ptr, hdr, sizeof(ZcBridgeMsgHdr));
    if (payload_len > 0u && payload != NULL) {
        memcpy(slot_ptr + sizeof(ZcBridgeMsgHdr), payload, (size_t)payload_len);
    }
    ch->local_prod_head = head + 1u;
    ZcBridgeProdCtrl *pctrl = (ZcBridgeProdCtrl *)(void *)ch->prod_rw;
    zc_bridge_u64_store_rel(&pctrl->prod_head, head + 1u);
}

static void test_polymac_auth_and_forgery_rejection(void) {
    /* 1. Constant-time u64 equality */
    assert(zc_bridge_ct_eq_u64(0ULL, 0ULL));
    assert(zc_bridge_ct_eq_u64(0xCAFEBABE12345678ULL, 0xCAFEBABE12345678ULL));
    assert(zc_bridge_ct_eq_u64(UINT64_MAX, UINT64_MAX));
    assert(!zc_bridge_ct_eq_u64(0ULL, 1ULL));
    assert(!zc_bridge_ct_eq_u64(0ULL, 1ULL << 63));
    assert(!zc_bridge_ct_eq_u64(0ULL, UINT64_MAX));
    assert(!zc_bridge_ct_eq_u64(0x123456789ABCDEF0ULL, 0x123456789ABCDEF1ULL));
    assert(!zc_bridge_ct_eq_u64(0x123456789ABCDEF0ULL, 0x923456789ABCDEF0ULL));

    /* 2. Volatile secure zero */
    uint8_t secret_buf[32];
    uint32_t i;
    for (i = 0u; i < 32u; ++i) {
        secret_buf[i] = (uint8_t)(0xA0u + i);
    }
    zc_bridge_secure_zero(secret_buf, sizeof(secret_buf));
    for (i = 0u; i < 32u; ++i) {
        assert(secret_buf[i] == 0u);
    }

    /* 3. Deterministic PolyMAC vector for Python/Rust cross-verification */
    const uint64_t k1 = 0x0123456789ABCDEFULL;
    const uint64_t k2 = 0xFEDCBA9876543210ULL;
    uint8_t vec_payload[4] = { 0x41u, 0x42u, 0x43u, 0x44u };
    ZcBridgeMsgHdr vec_hdr;
    vec_hdr.magic = ZC_BRIDGE_HDR_MAGIC;
    vec_hdr.schema_version = 1u;
    vec_hdr.flags = ZC_BRIDGE_FLAG_POLYMAC_TAG;
    vec_hdr.msg_type = 42u;
    vec_hdr.payload_len = 4u;
    vec_hdr.seq = 7u;
    vec_hdr.payload_tag = zc_bridge_compute_polymac(&vec_hdr, vec_payload, 4u, k1, k2);
    assert(zc_bridge_hdr_validate_auth(&vec_hdr, 1u, 64u, vec_payload, true, k1, k2) ==
           ZC_BRIDGE_OK);
    assert(zc_bridge_hdr_validate_auth(&vec_hdr, 1u, 64u, vec_payload, true, k1 ^ 1ULL, k2) ==
           ZC_BRIDGE_ERR_AUTH);

    /* 4. Live untrusted channel with keyed PolyMAC enabled */
    ZcBridgeChannel ch;
    assert(zc_bridge_channel_open(&ch, ZC_BRIDGE_MODE_SHM_UNTRUSTED, 16u, 128u, 1u) ==
           ZC_BRIDGE_OK);
    assert(zc_bridge_channel_set_auth_key(&ch, k1, k2) == ZC_BRIDGE_OK);

    /* Legitimate send + recv */
    uint8_t msg[32];
    for (i = 0u; i < 32u; ++i) {
        msg[i] = (uint8_t)(i * 7u + 3u);
    }
    assert(zc_bridge_send(&ch, 77u, ZC_BRIDGE_FLAG_NONE, msg, 32u) == ZC_BRIDGE_OK);
    uint8_t priv[32];
    memset(priv, 0xEE, sizeof(priv));
    ZcBridgeMsgHdr out_hdr;
    assert(zc_bridge_recv_untrusted(&ch, priv, sizeof(priv), &out_hdr) == ZC_BRIDGE_OK);
    assert((out_hdr.flags & ZC_BRIDGE_FLAG_POLYMAC_TAG) != 0u);
    assert(out_hdr.seq == 1u);
    assert(memcmp(priv, msg, 32u) == 0);

    /* Attack A: Forged frame with valid FNV-1a tag but NO PolyMAC flag -> ZC_BRIDGE_ERR_AUTH */
    ZcBridgeMsgHdr forged;
    forged.magic = ZC_BRIDGE_HDR_MAGIC;
    forged.schema_version = 1u;
    forged.flags = ZC_BRIDGE_FLAG_FNV1A_TAG;
    forged.msg_type = 77u;
    forged.payload_len = 32u;
    forged.seq = 2u;
    forged.payload_tag = zc_bridge_compute_tag(&forged, msg, 32u);
    inject_raw_slot_frame(&ch, &forged, msg, 32u);
    assert(zc_bridge_recv_untrusted(&ch, priv, sizeof(priv), &out_hdr) == ZC_BRIDGE_ERR_AUTH);

    /* Attack B: PolyMAC forged with WRONG key -> ZC_BRIDGE_ERR_AUTH + private_buf scrubbed */
    memset(priv, 0xDD, sizeof(priv));
    forged.flags = ZC_BRIDGE_FLAG_POLYMAC_TAG;
    forged.seq = 3u;
    forged.payload_tag = zc_bridge_compute_polymac(&forged, msg, 32u, k1 ^ 0xFFULL, k2);
    inject_raw_slot_frame(&ch, &forged, msg, 32u);
    assert(zc_bridge_recv_untrusted(&ch, priv, sizeof(priv), &out_hdr) == ZC_BRIDGE_ERR_AUTH);
    for (i = 0u; i < 32u; ++i) {
        assert(priv[i] == 0u);
    }

    /* Attack C: Single-byte payload tamper on valid PolyMAC -> ZC_BRIDGE_ERR_AUTH + scrub */
    uint8_t tampered[32];
    memcpy(tampered, msg, 32u);
    forged.seq = 4u;
    forged.payload_tag = zc_bridge_compute_polymac(&forged, msg, 32u, k1, k2);
    tampered[19] ^= 0x01u;
    inject_raw_slot_frame(&ch, &forged, tampered, 32u);
    memset(priv, 0xCC, sizeof(priv));
    assert(zc_bridge_recv_untrusted(&ch, priv, sizeof(priv), &out_hdr) == ZC_BRIDGE_ERR_AUTH);
    for (i = 0u; i < 32u; ++i) {
        assert(priv[i] == 0u);
    }

    /* Next legitimate send still succeeds cleanly (last_accepted_seq was NOT poisoned!) */
    assert(ch.last_accepted_seq == 1u);
    assert(zc_bridge_send(&ch, 78u, ZC_BRIDGE_FLAG_NONE, msg, 32u) == ZC_BRIDGE_OK);
    assert(zc_bridge_recv_untrusted(&ch, priv, sizeof(priv), &out_hdr) == ZC_BRIDGE_OK);
    assert(out_hdr.seq == 2u);
    assert(zc_bridge_channel_accepted_count(&ch) == 2u);
    assert(zc_bridge_channel_rejected_count(&ch) == 3u);

    zc_bridge_channel_close(&ch);
    printf("[PASS] Test 8: Keyed PolyMAC forgery reject, CT compare, secure zero "
           "(vec_mac=0x%016llx)\n",
           (unsigned long long)vec_hdr.payload_tag);
}

/* =========================================================================
 * Test 9: Strict Anti-Replay Protection (ZC_BRIDGE_ERR_REPLAY)
 * ========================================================================= */

static void test_strict_anti_replay(void) {
    ZcBridgeChannel ch;
    assert(zc_bridge_channel_open(&ch, ZC_BRIDGE_MODE_SHM_UNTRUSTED, 16u, 64u, 1u) ==
           ZC_BRIDGE_OK);
    const uint64_t k1 = 0x1111222233334444ULL;
    const uint64_t k2 = 0x5555666677778888ULL;
    assert(zc_bridge_channel_set_auth_key(&ch, k1, k2) == ZC_BRIDGE_OK);

    uint8_t msg[16] = { 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16 };
    uint8_t priv[16];
    ZcBridgeMsgHdr hdr;
    ZcBridgeMsgHdr saved_hdr1;
    ZcBridgeMsgHdr saved_hdr3;
    memset(&saved_hdr1, 0, sizeof(saved_hdr1));
    memset(&saved_hdr3, 0, sizeof(saved_hdr3));

    /* Accept seq 1, 2, 3 */
    uint32_t k;
    for (k = 1u; k <= 3u; ++k) {
        assert(zc_bridge_send(&ch, 10u + k, ZC_BRIDGE_FLAG_NONE, msg, 16u) == ZC_BRIDGE_OK);
        assert(zc_bridge_recv_untrusted(&ch, priv, sizeof(priv), &hdr) == ZC_BRIDGE_OK);
        assert(hdr.seq == (uint64_t)k);
        if (k == 1u) {
            saved_hdr1 = hdr;
        }
        if (k == 3u) {
            saved_hdr3 = hdr;
        }
    }
    assert(ch.last_accepted_seq == 3u);

    /* Replay 1: seq == 0 -> ZC_BRIDGE_ERR_REPLAY */
    ZcBridgeMsgHdr zero_seq = saved_hdr1;
    zero_seq.seq = 0u;
    zero_seq.payload_tag = zc_bridge_compute_polymac(&zero_seq, msg, 16u, k1, k2);
    inject_raw_slot_frame(&ch, &zero_seq, msg, 16u);
    assert(zc_bridge_recv_untrusted(&ch, priv, sizeof(priv), &hdr) == ZC_BRIDGE_ERR_REPLAY);

    /* Replay 2: exact captured valid frame seq == 1 -> ZC_BRIDGE_ERR_REPLAY */
    inject_raw_slot_frame(&ch, &saved_hdr1, msg, 16u);
    assert(zc_bridge_recv_untrusted(&ch, priv, sizeof(priv), &hdr) == ZC_BRIDGE_ERR_REPLAY);

    /* Replay 3: exact captured valid frame seq == 3 (duplicate) -> ZC_BRIDGE_ERR_REPLAY */
    inject_raw_slot_frame(&ch, &saved_hdr3, msg, 16u);
    assert(zc_bridge_recv_untrusted(&ch, priv, sizeof(priv), &hdr) == ZC_BRIDGE_ERR_REPLAY);

    /* Poison attempt: huge seq == 999999 with bad tag -> ZC_BRIDGE_ERR_AUTH, must NOT advance seq */
    ZcBridgeMsgHdr poison = saved_hdr3;
    poison.seq = 999999ULL;
    poison.payload_tag ^= 0x1234ULL;
    inject_raw_slot_frame(&ch, &poison, msg, 16u);
    assert(zc_bridge_recv_untrusted(&ch, priv, sizeof(priv), &hdr) == ZC_BRIDGE_ERR_AUTH);
    assert(ch.last_accepted_seq == 3u);

    /* Legitimate seq == 4 MUST still succeed without stall */
    assert(zc_bridge_send(&ch, 14u, ZC_BRIDGE_FLAG_NONE, msg, 16u) == ZC_BRIDGE_OK);
    assert(zc_bridge_recv_untrusted(&ch, priv, sizeof(priv), &hdr) == ZC_BRIDGE_OK);
    assert(hdr.seq == 4u);
    assert(ch.last_accepted_seq == 4u);
    assert(zc_bridge_channel_accepted_count(&ch) == 4u);
    assert(zc_bridge_channel_rejected_count(&ch) == 4u);

    zc_bridge_channel_close(&ch);
    printf("[PASS] Test 9: Strict Anti-Replay (seq=0/stale/dup rejected, unpoisoned monotonic seq)\n");
}

/* =========================================================================
 * Test 10: Fused Single-Pass Parity & ZC_BRIDGE_ERR_TOO_LARGE UX Retry
 * ========================================================================= */

static void test_fused_parity_and_too_large_retry(void) {
    static const uint32_t test_lens[11] = { 0u, 1u, 7u, 8u, 9u, 15u, 16u, 24u, 31u, 64u, 127u };
    uint8_t src[128];
    uint8_t dst1[128];
    uint8_t dst2[128];
    uint32_t i;
    for (i = 0u; i < 128u; ++i) {
        src[i] = (uint8_t)((i * 53u + 19u) & 0xFFu);
    }

    const uint64_t k1 = 0xDEADBEEF00112233ULL;
    const uint64_t k2 = 0x445566778899AABBULL;
    uint32_t idx;
    for (idx = 0u; idx < 11u; ++idx) {
        uint32_t len = test_lens[idx];
        ZcBridgeMsgHdr hdr;
        hdr.magic = ZC_BRIDGE_HDR_MAGIC;
        hdr.schema_version = 1u;
        hdr.flags = ZC_BRIDGE_FLAG_FNV1A_TAG;
        hdr.msg_type = 500u + len;
        hdr.payload_len = len;
        hdr.seq = 100u + (uint64_t)idx;
        hdr.payload_tag = 0u;

        uint8_t prefix[24];
        zc_bridge_encode_hdr_prefix(&hdr, len, prefix);

        /* FNV-1a fused vs two-pass */
        uint64_t ref_fnv = zc_bridge_compute_tag(&hdr, src, len);
        uint64_t seed_h = zc_bridge_fnv1a_update(ZC_BRIDGE_FNV1A_OFFSET, prefix, sizeof(prefix));
        memset(dst1, 0, sizeof(dst1));
        uint64_t fused_fnv = zc_bridge_read_once_and_fnv1a(dst1, src, (size_t)len, seed_h);
        assert(fused_fnv == ref_fnv);
        if (len > 0u) {
            assert(memcmp(dst1, src, (size_t)len) == 0);
        }

        /* PolyMAC: 8-byte blocked vs naive byte-by-byte vs fused single-pass */
        hdr.flags = ZC_BRIDGE_FLAG_POLYMAC_TAG;
        zc_bridge_encode_hdr_prefix(&hdr, len, prefix);
        uint64_t blocked_mac = zc_bridge_compute_polymac(&hdr, src, len, k1, k2);
        uint32_t dk1 = 0u, dk2 = 0u, dh1 = 0u, dh2 = 0u;
        zc_bridge_polymac_derive_keys(k1, k2, &dk1, &dk2, &dh1, &dh2);
        zc_bridge_polymac_update_bytes(prefix, sizeof(prefix), dk1, dk2, &dh1, &dh2);
        uint32_t naive_h1 = dh1;
        uint32_t naive_h2 = dh2;
        if (len > 0u) {
            zc_bridge_polymac_update_bytes(src, (size_t)len, dk1, dk2, &naive_h1, &naive_h2);
        }
        uint64_t naive_mac = (((uint64_t)naive_h1) << 31) | ((uint64_t)naive_h2);
        assert(blocked_mac == naive_mac);
        memset(dst2, 0, sizeof(dst2));
        uint64_t fused_mac =
            zc_bridge_read_once_and_polymac(dst2, src, (size_t)len, dh1, dh2, dk1, dk2);
        assert(fused_mac == naive_mac);
        if (len > 0u) {
            assert(memcmp(dst2, src, (size_t)len) == 0);
        }
    }

    /* ZC_BRIDGE_ERR_TOO_LARGE populates *out_hdr so caller knows exact payload_len to retry */
    ZcBridgeChannel ch;
    assert(zc_bridge_channel_open(&ch, ZC_BRIDGE_MODE_SHM_UNTRUSTED, 8u, 128u, 1u) ==
           ZC_BRIDGE_OK);
    assert(zc_bridge_channel_set_auth_key(&ch, k1, k2) == ZC_BRIDGE_OK);
    assert(zc_bridge_send(&ch, 888u, ZC_BRIDGE_FLAG_NONE, src, 64u) == ZC_BRIDGE_OK);

    uint8_t small_buf[16];
    ZcBridgeMsgHdr probe_hdr;
    memset(&probe_hdr, 0, sizeof(probe_hdr));
    int32_t rc = zc_bridge_recv_untrusted(&ch, small_buf, sizeof(small_buf), &probe_hdr);
    assert(rc == ZC_BRIDGE_ERR_TOO_LARGE);
    assert(probe_hdr.magic == ZC_BRIDGE_HDR_MAGIC);
    assert(probe_hdr.msg_type == 888u);
    assert(probe_hdr.payload_len == 64u);
    assert(probe_hdr.seq == 1u);

    /* Retry with exact required capacity -> succeeds */
    uint8_t right_buf[64];
    ZcBridgeMsgHdr ok_hdr;
    memset(&ok_hdr, 0, sizeof(ok_hdr));
    assert(zc_bridge_recv_untrusted(&ch, right_buf, probe_hdr.payload_len, &ok_hdr) ==
           ZC_BRIDGE_OK);
    assert(ok_hdr.payload_len == 64u);
    assert(memcmp(right_buf, src, 64u) == 0);

    zc_bridge_channel_close(&ch);
    printf("[PASS] Test 10: Fused single-pass parity (FNV-1a & PolyMAC) + TOO_LARGE retry UX\n");
}

/* =========================================================================
 * Test 11: Batched SPSC Send & Zero-Copy Trusted Batch Receive
 * ========================================================================= */

static void test_batched_spsc(void) {
    ZcBridgeChannel ch;
    assert(zc_bridge_channel_open(&ch, ZC_BRIDGE_MODE_SHM_TRUSTED, 32u, 64u, 1u) ==
           ZC_BRIDGE_OK);

    uint8_t payloads[32][32];
    ZcBridgeBatchSendItem tx_items[32];
    ZcBridgeBatchRecvItem rx_items[32];
    uint32_t round;
    for (round = 0u; round < 5u; ++round) {
        uint32_t i;
        for (i = 0u; i < 32u; ++i) {
            memset(payloads[i], (int)((round * 32u + i) & 0xFFu), 32u);
            tx_items[i].msg_type = round * 100u + i;
            tx_items[i].flags = ZC_BRIDGE_FLAG_NONE;
            tx_items[i].reserved = 0u;
            tx_items[i].payload = payloads[i];
            tx_items[i].payload_len = 32u;
        }
        uint32_t sent = 0u;
        assert(zc_bridge_send_batch(&ch, tx_items, 32u, &sent) == ZC_BRIDGE_OK);
        assert(sent == 32u);

        /* Ring is full -> batch send returns ZC_BRIDGE_ERR_FULL */
        uint32_t extra = 99u;
        assert(zc_bridge_send_batch(&ch, tx_items, 4u, &extra) == ZC_BRIDGE_ERR_FULL);
        assert(extra == 0u);

        /* Receive all 32 in one zero-copy batch */
        uint32_t got = 0u;
        assert(zc_bridge_recv_trusted_batch(&ch, rx_items, 32u, &got) == ZC_BRIDGE_OK);
        assert(got == 32u);
        for (i = 0u; i < 32u; ++i) {
            assert(rx_items[i].hdr.msg_type == round * 100u + i);
            assert(rx_items[i].hdr.payload_len == 32u);
            assert(rx_items[i].payload != NULL);
            assert(memcmp(rx_items[i].payload, payloads[i], 32u) == 0);
        }
        assert(zc_bridge_recv_trusted_batch_release(&ch) == ZC_BRIDGE_OK);
    }

    assert(zc_bridge_channel_accepted_count(&ch) == 160u);
    zc_bridge_channel_close(&ch);
    printf("[PASS] Test 11: Batched SPSC send & zero-copy trusted batch recv (160 frames)\n");
}

/* =========================================================================
 * Test 12: Full-Duplex Bidirectional RPC (Trusted & Untrusted + PolyMAC)
 * ========================================================================= */

static void test_duplex_rpc(void) {
    /* 12a. Trusted mode duplex RPC */
    {
        ZcBridgeDuplex dup;
        assert(zc_bridge_duplex_init(&dup, ZC_BRIDGE_MODE_SHM_TRUSTED, 16u, 64u, 1u) ==
               ZC_BRIDGE_OK);
        uint8_t req[16] = { 10, 20, 30, 40, 50, 60, 70, 80, 1, 2, 3, 4, 5, 6, 7, 8 };
        uint8_t rx_req[64];
        uint8_t resp[16];
        uint8_t rx_resp[64];
        uint64_t req_seq = 0u;
        ZcBridgeMsgHdr hdr_req;
        ZcBridgeMsgHdr hdr_resp;

        assert(zc_bridge_duplex_send_req(&dup, 1u, ZC_BRIDGE_FLAG_NONE, req, 16u, &req_seq) ==
               ZC_BRIDGE_OK);
        assert(req_seq == 1u);
        assert(zc_bridge_duplex_recv_req(&dup, rx_req, sizeof(rx_req), &hdr_req) == ZC_BRIDGE_OK);
        assert(hdr_req.seq == req_seq);
        assert(memcmp(rx_req, req, 16u) == 0);

        uint32_t i;
        for (i = 0u; i < 16u; ++i) {
            resp[i] = (uint8_t)(rx_req[i] ^ 0xFFu);
        }
        assert(zc_bridge_duplex_send_resp(&dup, hdr_req.seq, 2u, ZC_BRIDGE_FLAG_NONE, resp, 16u) ==
               ZC_BRIDGE_OK);
        assert(zc_bridge_duplex_recv_resp(&dup, req_seq, rx_resp, sizeof(rx_resp), &hdr_resp) ==
               ZC_BRIDGE_OK);
        assert(hdr_resp.seq == req_seq);
        assert(memcmp(rx_resp, resp, 16u) == 0);
        zc_bridge_duplex_close(&dup);
    }

    /* 12b. Untrusted + Keyed PolyMAC duplex RPC + correlation mismatch + reflection attack */
    {
        ZcBridgeDuplex dup;
        assert(zc_bridge_duplex_init(&dup, ZC_BRIDGE_MODE_SHM_UNTRUSTED, 16u, 64u, 1u) ==
               ZC_BRIDGE_OK);
        const uint64_t k1 = 0xAA11BB22CC33DD44ULL;
        const uint64_t k2 = 0x55EE66FF77008899ULL;
        assert(zc_bridge_duplex_set_auth_key(&dup, k1, k2) == ZC_BRIDGE_OK);

        uint8_t req[24];
        uint8_t rx_req[64];
        uint8_t resp[24];
        uint8_t rx_resp[64];
        uint32_t i;
        for (i = 0u; i < 24u; ++i) {
            req[i] = (uint8_t)(i + 11u);
        }

        uint64_t req_seq = 0u;
        ZcBridgeMsgHdr hdr_req;
        ZcBridgeMsgHdr hdr_resp;
        assert(zc_bridge_duplex_send_req(&dup, 100u, ZC_BRIDGE_FLAG_NONE, req, 24u, &req_seq) ==
               ZC_BRIDGE_OK);
        assert(zc_bridge_duplex_recv_req(&dup, rx_req, sizeof(rx_req), &hdr_req) == ZC_BRIDGE_OK);
        assert(hdr_req.seq == req_seq);
        assert(memcmp(rx_req, req, 24u) == 0);

        for (i = 0u; i < 24u; ++i) {
            resp[i] = (uint8_t)(rx_req[i] + 1u);
        }
        assert(zc_bridge_duplex_send_resp(&dup, hdr_req.seq, 200u, ZC_BRIDGE_FLAG_NONE, resp, 24u) ==
               ZC_BRIDGE_OK);
        assert(zc_bridge_duplex_recv_resp(&dup, req_seq, rx_resp, sizeof(rx_resp), &hdr_resp) ==
               ZC_BRIDGE_OK);
        assert(hdr_resp.seq == req_seq);
        assert(memcmp(rx_resp, resp, 24u) == 0);

        /* Mismatched seq correlation -> ZC_BRIDGE_ERR_REPLAY + scrub */
        assert(zc_bridge_duplex_send_req(&dup, 101u, ZC_BRIDGE_FLAG_NONE, req, 24u, &req_seq) ==
               ZC_BRIDGE_OK);
        assert(zc_bridge_duplex_recv_req(&dup, rx_req, sizeof(rx_req), &hdr_req) == ZC_BRIDGE_OK);
        assert(zc_bridge_duplex_send_resp(&dup, hdr_req.seq + 5u, 201u, ZC_BRIDGE_FLAG_NONE,
                                          resp, 24u) == ZC_BRIDGE_OK);
        memset(rx_resp, 0xAB, sizeof(rx_resp));
        assert(zc_bridge_duplex_recv_resp(&dup, req_seq, rx_resp, sizeof(rx_resp), &hdr_resp) ==
               ZC_BRIDGE_ERR_REPLAY);
        for (i = 0u; i < 24u; ++i) {
            assert(rx_resp[i] == 0u);
        }

        /* Cross-direction reflection attack: inject client c2r frame directly into r2c -> AUTH err */
        ZcBridgeMsgHdr reflected = hdr_req;
        reflected.seq = 100u;
        reflected.payload_tag = zc_bridge_compute_polymac(&reflected, req, 24u, k1, k2);
        inject_raw_slot_frame(&dup.r2c, &reflected, req, 24u);
        assert(zc_bridge_duplex_recv_resp(&dup, 100u, rx_resp, sizeof(rx_resp), &hdr_resp) ==
               ZC_BRIDGE_ERR_AUTH);

        zc_bridge_duplex_close(&dup);
    }

    printf("[PASS] Test 12: Full-Duplex RPC (trusted + untrusted PolyMAC + seq corr + reflection reject)\n");
}

/* =========================================================================
 * Test 13: ZC-HALT AEAD Bridge Auth + U_8 Sperner Cap Domains + OTP Immunity
 * ========================================================================= */

static void test_halt_aead_bridge_auth(void) {
    static const uint8_t key32[32] = {
        0x10u, 0x11u, 0x12u, 0x13u, 0x14u, 0x15u, 0x16u, 0x17u,
        0x18u, 0x19u, 0x1Au, 0x1Bu, 0x1Cu, 0x1Du, 0x1Eu, 0x1Fu,
        0x20u, 0x21u, 0x22u, 0x23u, 0x24u, 0x25u, 0x26u, 0x27u,
        0x28u, 0x29u, 0x2Au, 0x2Bu, 0x2Cu, 0x2Du, 0x2Eu, 0x2Fu
    };
    const uint8_t cap_a = 31u;  /* U_8[0] */
    const uint8_t cap_b = 47u;  /* U_8[1] */

    ZcBridgeChannel ch;
    assert(zc_bridge_channel_open(&ch, ZC_BRIDGE_MODE_SHM_UNTRUSTED, 16u, 128u, 1u) ==
           ZC_BRIDGE_OK);

    /* Invalid U_8 capability domains MUST be rejected */
    assert(zc_bridge_channel_set_halt_key(&ch, key32, 0u) == ZC_BRIDGE_ERR_ARG);
    assert(zc_bridge_channel_set_halt_key(&ch, key32, 1u) == ZC_BRIDGE_ERR_ARG);
    assert(zc_bridge_channel_set_halt_key(&ch, key32, 0xFFu) == ZC_BRIDGE_ERR_ARG);

    /* Valid U_8 Sperner domain succeeds */
    assert(zc_bridge_channel_set_halt_key(&ch, key32, cap_a) == ZC_BRIDGE_OK);
    assert(ch.halt_aead_enabled);
    assert(ch.anti_replay_enabled);

    /* Identical payloads with seq=1 and seq=2 MUST produce distinct tags (fresh OTP S_seq) */
    uint8_t msg[48];
    uint32_t i;
    for (i = 0u; i < 48u; ++i) {
        msg[i] = (uint8_t)(0x30u + i);
    }
    uint8_t priv1[48];
    uint8_t priv2[48];
    ZcBridgeMsgHdr hdr1;
    ZcBridgeMsgHdr hdr2;
    assert(zc_bridge_send(&ch, 501u, ZC_BRIDGE_FLAG_NONE, msg, 48u) == ZC_BRIDGE_OK);
    assert(zc_bridge_send(&ch, 501u, ZC_BRIDGE_FLAG_NONE, msg, 48u) == ZC_BRIDGE_OK);
    assert(zc_bridge_recv_untrusted(&ch, priv1, sizeof(priv1), &hdr1) == ZC_BRIDGE_OK);
    assert(zc_bridge_recv_untrusted(&ch, priv2, sizeof(priv2), &hdr2) == ZC_BRIDGE_OK);
    assert((hdr1.flags & ZC_BRIDGE_FLAG_HALT_AEAD) != 0u);
    assert((hdr2.flags & ZC_BRIDGE_FLAG_HALT_AEAD) != 0u);
    assert(hdr1.seq == 1u && hdr2.seq == 2u);
    assert(hdr1.payload_tag != hdr2.payload_tag);
    assert(memcmp(priv1, msg, 48u) == 0);
    assert(memcmp(priv2, msg, 48u) == 0);

    /* Cross-domain U_8 forgery: frame tagged with cap_b MUST fail on cap_a channel + scrub */
    ZcBridgeMsgHdr cross = hdr2;
    cross.seq = 3u;
    cross.payload_tag = zc_bridge_compute_halt_tag64(&cross, msg, 48u, key32, cap_b);
    inject_raw_slot_frame(&ch, &cross, msg, 48u);
    memset(priv1, 0xDD, sizeof(priv1));
    assert(zc_bridge_recv_untrusted(&ch, priv1, sizeof(priv1), &hdr1) == ZC_BRIDGE_ERR_AUTH);
    for (i = 0u; i < 48u; ++i) {
        assert(priv1[i] == 0u);
    }

    /* Single-bit tamper on HALT payload -> ZC_BRIDGE_ERR_AUTH + scrub */
    uint8_t tampered[48];
    memcpy(tampered, msg, 48u);
    ZcBridgeMsgHdr good_hdr = hdr2;
    good_hdr.seq = 4u;
    good_hdr.payload_tag = zc_bridge_compute_halt_tag64(&good_hdr, msg, 48u, key32, cap_a);
    tampered[23] ^= 0x80u;
    inject_raw_slot_frame(&ch, &good_hdr, tampered, 48u);
    memset(priv1, 0xCC, sizeof(priv1));
    assert(zc_bridge_recv_untrusted(&ch, priv1, sizeof(priv1), &hdr1) == ZC_BRIDGE_ERR_AUTH);
    for (i = 0u; i < 48u; ++i) {
        assert(priv1[i] == 0u);
    }

    /* Replay of seq=2 -> ZC_BRIDGE_ERR_REPLAY (and last_accepted_seq stays unpoisoned == 2) */
    assert(ch.last_accepted_seq == 2u);
    inject_raw_slot_frame(&ch, &hdr2, msg, 48u);
    assert(zc_bridge_recv_untrusted(&ch, priv1, sizeof(priv1), &hdr1) == ZC_BRIDGE_ERR_REPLAY);

    /* Next legitimate seq=3 succeeds */
    assert(zc_bridge_send(&ch, 502u, ZC_BRIDGE_FLAG_NONE, msg, 48u) == ZC_BRIDGE_OK);
    assert(zc_bridge_recv_untrusted(&ch, priv1, sizeof(priv1), &hdr1) == ZC_BRIDGE_OK);
    assert(hdr1.seq == 3u);
    zc_bridge_channel_close(&ch);

    /* Duplex HALT AEAD: identical cap domains rejected, distinct U_8 domains succeed */
    ZcBridgeDuplex dup;
    assert(zc_bridge_duplex_init(&dup, ZC_BRIDGE_MODE_SHM_UNTRUSTED, 8u, 64u, 1u) == ZC_BRIDGE_OK);
    assert(zc_bridge_duplex_set_halt_key(&dup, key32, cap_a, cap_a) == ZC_BRIDGE_ERR_ARG);
    assert(zc_bridge_duplex_set_halt_key(&dup, key32, cap_a, cap_b) == ZC_BRIDGE_OK);
    uint64_t rseq = 0u;
    assert(zc_bridge_duplex_send_req(&dup, 11u, ZC_BRIDGE_FLAG_NONE, msg, 32u, &rseq) == ZC_BRIDGE_OK);
    assert(zc_bridge_duplex_recv_req(&dup, priv1, 32u, &hdr1) == ZC_BRIDGE_OK);
    assert((hdr1.flags & ZC_BRIDGE_FLAG_HALT_AEAD) != 0u);
    assert(zc_bridge_duplex_send_resp(&dup, hdr1.seq, 22u, ZC_BRIDGE_FLAG_NONE, msg, 32u) == ZC_BRIDGE_OK);
    assert(zc_bridge_duplex_recv_resp(&dup, rseq, priv2, 32u, &hdr2) == ZC_BRIDGE_OK);
    assert((hdr2.flags & ZC_BRIDGE_FLAG_HALT_AEAD) != 0u);
    assert(memcmp(priv2, msg, 32u) == 0);
    zc_bridge_duplex_close(&dup);

    printf("[PASS] Test 13: ZC-HALT AEAD bridge auth + U_8 Sperner domain isolation + scrub\n");
}

/* =========================================================================
 * Test 14: Real Cross-Process AF_UNIX SCM_RIGHTS FD Attach (POSIX) / Win32 Named
 * ========================================================================= */

static void test_cross_process_ipc_attach(void) {
    static const uint8_t key32[32] = {
        0xA1u, 0xB2u, 0xC3u, 0xD4u, 0xE5u, 0xF6u, 0x07u, 0x18u,
        0x29u, 0x3Au, 0x4Bu, 0x5Cu, 0x6Du, 0x7Eu, 0x8Fu, 0x90u,
        0x11u, 0x22u, 0x33u, 0x44u, 0x55u, 0x66u, 0x77u, 0x88u,
        0x99u, 0xAAu, 0xBBu, 0xCCu, 0xDDu, 0xEEu, 0xFFu, 0x01u
    };
    const uint8_t cap_u8 = 55u; /* U_8[2] */

#if defined(_WIN32)
    ZcBridgeChannel prod;
    ZcBridgeChannel cons;
    assert(zc_bridge_channel_create_named(&prod, "Local\\zc_bridge_test_ipc",
                                          ZC_BRIDGE_MODE_SHM_UNTRUSTED, 16u, 64u, 1u) ==
           ZC_BRIDGE_OK);
    assert(zc_bridge_channel_attach_named(&cons, "Local\\zc_bridge_test_ipc",
                                          ZC_BRIDGE_ROLE_CONSUMER, 1u) == ZC_BRIDGE_OK);
    assert(cons.prod_rw == NULL && cons.prod_ro != NULL && cons.cons_rw != NULL);
    assert(zc_bridge_channel_set_halt_key(&prod, key32, cap_u8) == ZC_BRIDGE_OK);
    assert(zc_bridge_channel_set_halt_key(&cons, key32, cap_u8) == ZC_BRIDGE_OK);
    uint8_t tx[32];
    uint8_t rx[32];
    uint32_t i;
    for (i = 0u; i < 32u; ++i) { tx[i] = (uint8_t)(i ^ 0x5Au); }
    ZcBridgeMsgHdr hdr;
    assert(zc_bridge_send(&prod, 700u, ZC_BRIDGE_FLAG_NONE, tx, 32u) == ZC_BRIDGE_OK);
    assert(zc_bridge_recv_untrusted(&cons, rx, 32u, &hdr) == ZC_BRIDGE_OK);
    assert(memcmp(tx, rx, 32u) == 0);
    zc_bridge_channel_close(&cons);
    zc_bridge_channel_close(&prod);
    printf("[PASS] Test 14: Win32 Named FileMapping role-isolated attach + HALT AEAD\n");
#else
    ZcBridgeChannel ch;
    assert(zc_bridge_channel_open(&ch, ZC_BRIDGE_MODE_SHM_UNTRUSTED, 16u, 64u,
                                  ZC_BRIDGE_SCHEMA_V1) == ZC_BRIDGE_OK);
    if (ch.prod_fd < 0 || ch.cons_fd < 0) {
        /* Fallback build (-DZC_BRIDGE_DISABLE_MEMFD) uses anon mmap without fds */
        zc_bridge_channel_close(&ch);
        printf("[PASS] Test 14: Cross-process SCM_RIGHTS skipped (no memfd backend active)\n");
        return;
    }
    assert(zc_bridge_channel_set_halt_key(&ch, key32, cap_u8) == ZC_BRIDGE_OK);

    int sv[2] = { -1, -1 };
    assert(socketpair(AF_UNIX, SOCK_STREAM, 0, sv) == 0);

    fflush(stdout);
    pid_t pid = fork();
    assert(pid >= 0);
    if (pid == 0) {
        /* Child process: close parent's channel view and attach FRESH via SCM_RIGHTS! */
        (void)close(sv[0]);
        zc_bridge_channel_close(&ch);

        int32_t r_prod_fd = -1;
        int32_t r_cons_fd = -1;
        if (zc_bridge_ipc_recv_fds(sv[1], &r_prod_fd, &r_cons_fd) != ZC_BRIDGE_OK) {
            _exit(10);
        }
        (void)close(sv[1]);

        ZcBridgeChannel child_ch;
        if (zc_bridge_channel_attach_fds(&child_ch, r_prod_fd, r_cons_fd,
                                         ZC_BRIDGE_ROLE_CONSUMER,
                                         ZC_BRIDGE_SCHEMA_V1) != ZC_BRIDGE_OK) {
            _exit(11);
        }
        /* Consumer MUST have zero write mapping to producer page */
        if (child_ch.prod_rw != NULL || child_ch.prod_ro == NULL ||
            child_ch.cons_rw == NULL || !child_ch.mmu_split_active) {
            _exit(12);
        }
        if (zc_bridge_channel_set_halt_key(&child_ch, key32, cap_u8) != ZC_BRIDGE_OK) {
            _exit(13);
        }

        uint8_t rx[64];
        ZcBridgeMsgHdr hdr;
        uint32_t received = 0u;
        while (received < 32u) {
            int32_t rc = zc_bridge_recv_untrusted(&child_ch, rx, sizeof(rx), &hdr);
            if (rc == ZC_BRIDGE_ERR_EMPTY) {
                zc_bridge_cpu_relax();
                continue;
            }
            if (rc != ZC_BRIDGE_OK) {
                _exit(14);
            }
            if ((hdr.flags & ZC_BRIDGE_FLAG_HALT_AEAD) == 0u ||
                hdr.seq != (uint64_t)(received + 1u) ||
                hdr.payload_len != 32u) {
                _exit(15);
            }
            uint32_t j;
            for (j = 0u; j < 32u; ++j) {
                if (rx[j] != (uint8_t)((received * 7u + j) & 0xFFu)) {
                    _exit(16);
                }
            }
            received += 1u;
        }
        zc_bridge_channel_close(&child_ch);
        _exit(0);
    }

    /* Parent process: lock down producer view, pass fds via SCM_RIGHTS, send 32 HALT frames */
    (void)close(sv[1]);
    assert(zc_bridge_ipc_send_fds(sv[0], ch.prod_fd, ch.cons_fd) == ZC_BRIDGE_OK);
    (void)close(sv[0]);
    assert(zc_bridge_lockdown_producer_view(&ch) == ZC_BRIDGE_OK);
    assert(ch.cons_rw == NULL && ch.cons_ro != NULL);

    uint8_t tx[32];
    uint32_t k;
    for (k = 0u; k < 32u; ++k) {
        uint32_t j;
        for (j = 0u; j < 32u; ++j) {
            tx[j] = (uint8_t)((k * 7u + j) & 0xFFu);
        }
        uint32_t full_spins = 0u;
        for (;;) {
            int32_t rc = zc_bridge_send(&ch, 900u + k, ZC_BRIDGE_FLAG_NONE, tx, 32u);
            if (rc == ZC_BRIDGE_ERR_FULL) {
                full_spins += 1u;
                if ((full_spins & 0xFFFFu) == 0u) {
                    int child_st = 0;
                    pid_t wp = waitpid(pid, &child_st, WNOHANG);
                    assert(wp == 0 && "Test 14 child exited prematurely while ring full");
                }
                zc_bridge_cpu_relax();
                continue;
            }
            assert(rc == ZC_BRIDGE_OK);
            break;
        }
    }

    int status = 0;
    assert(waitpid(pid, &status, 0) == pid);
    assert(WIFEXITED(status));
    assert(WEXITSTATUS(status) == 0);
    assert(zc_bridge_channel_accepted_count(&ch) == 32u);
    zc_bridge_channel_close(&ch);
    printf("[PASS] Test 14: Real cross-process fork() + AF_UNIX SCM_RIGHTS attach + 32 HALT frames\n");
#endif
}

/* =========================================================================
 * Test 15: True 2-Phase Zero-Copy TX `memfd` Freeze (0 write() Syscall Copy)
 * ========================================================================= */

static void test_zero_copy_tx_memfd_freeze(void) {
    ZcBridgeZcBuf zcb;
    int32_t rc = zc_bridge_zc_alloc(&zcb, sizeof(g_large_payload));
#if defined(__linux__) && defined(SYS_memfd_create) && !defined(ZC_BRIDGE_DISABLE_MEMFD)
    assert(rc == ZC_BRIDGE_OK);
    assert(zcb.rw_ptr != NULL);
    assert(zcb.fd >= 0);
    assert(!zcb.frozen);

    /* Producer writes 64 KiB payload directly in-place via mmap RW (0 write() copy!) */
    size_t i;
    for (i = 0u; i < sizeof(g_large_payload); ++i) {
        uint8_t v = (uint8_t)((i * 97u + 41u) & 0xFFu);
        g_large_payload[i] = v;
        zcb.rw_ptr[i] = v;
    }

    /* Phase 2: munmap RW view + F_SEAL_WRITE|SHRINK|GROW|SEAL + F_GET_SEALS verify */
    int32_t frozen_fd = -1;
    assert(zc_bridge_zc_seal_freeze(&zcb, &frozen_fd) == ZC_BRIDGE_OK);
    assert(zcb.rw_ptr == NULL);
    assert(zcb.fd == -1);
    assert(zcb.frozen);
    assert(frozen_fd >= 0);

    /* Post-freeze write() and ftruncate() MUST fail with EPERM */
    uint8_t poke = 0x5Au;
    errno = 0;
    assert(write((int)frozen_fd, &poke, 1u) == -1 && errno == EPERM);
    errno = 0;
    assert(ftruncate((int)frozen_fd, 64) == -1 && errno == EPERM);

    /* Consumer maps PROT_READ zero-copy and verifies exact bytes */
    const uint8_t *ro_ptr = NULL;
    size_t mapped_len = 0u;
    assert(zc_bridge_verify_sealed_fd(frozen_fd, sizeof(g_large_payload),
                                      &ro_ptr, &mapped_len) == ZC_BRIDGE_OK);
    assert(ro_ptr != NULL && mapped_len == sizeof(g_large_payload));
    assert(memcmp(ro_ptr, g_large_payload, sizeof(g_large_payload)) == 0);
    assert(zc_bridge_unmap_sealed_fd(ro_ptr, mapped_len) == ZC_BRIDGE_OK);
    (void)close((int)frozen_fd);

    /* Also verify abort path cleans up cleanly */
    ZcBridgeZcBuf aborted;
    assert(zc_bridge_zc_alloc(&aborted, 4096u) == ZC_BRIDGE_OK);
    zc_bridge_zc_abort(&aborted);
    assert(aborted.rw_ptr == NULL && aborted.fd == -1);

    printf("[PASS] Test 15: True 2-phase zero-copy TX memfd freeze (64 KiB, 0 write() copy, EPERM)\n");
#else
    assert(rc == -ENOSYS);
    printf("[PASS] Test 15: Zero-copy TX memfd freeze clean -ENOSYS degradation verified\n");
#endif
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

    printf("\n=== Bridge v2 Latency Benchmark (64-byte payload, exact integer ns/op) ===\n");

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

    /* 2. zc bridge shm(untrusted, fail-closed unkeyed check + PolyMAC alt key) */
    {
        ZcBridgeChannel ch;
        assert(zc_bridge_channel_open(&ch, ZC_BRIDGE_MODE_SHM_UNTRUSTED, 64u, 64u, 1u) ==
               ZC_BRIDGE_OK);
        ZcBridgeMsgHdr hdr;
        assert(zc_bridge_recv_untrusted(&ch, rx_buf, 64u, &hdr) == ZC_BRIDGE_ERR_AUTH);
        assert(zc_bridge_channel_set_auth_key(&ch, 0x1122334455667788ULL,
                                              0x8877665544332211ULL) == ZC_BRIDGE_OK);
        uint64_t acc = 0u;
        uint64_t t0 = now_monotonic_ns();
        uint64_t k;
        for (k = 0u; k < shm_iters; ++k) {
            tx_buf[0] = (uint8_t)(k & 0xFFu);
            int32_t s = zc_bridge_send(&ch, 1u, ZC_BRIDGE_FLAG_NONE, tx_buf, 64u);
            assert(s == ZC_BRIDGE_OK);
            int32_t r = zc_bridge_recv_untrusted(&ch, rx_buf, 64u, &hdr);
            assert(r == ZC_BRIDGE_OK);
            acc += (uint64_t)rx_buf[0];
        }
        uint64_t t1 = now_monotonic_ns();
        g_bench_sink ^= acc;
        zc_bridge_channel_close(&ch);
        print_ns_tenths("2. shm(untrusted, PolyMAC key2)", t1 - t0, shm_iters);
    }

    /* 3. zc bridge shm(untrusted, Keyed PolyMAC fused + anti-replay) */
    {
        ZcBridgeChannel ch;
        assert(zc_bridge_channel_open(&ch, ZC_BRIDGE_MODE_SHM_UNTRUSTED, 64u, 64u, 1u) ==
               ZC_BRIDGE_OK);
        assert(zc_bridge_channel_set_auth_key(&ch, 0x0123456789ABCDEFULL,
                                              0xFEDCBA9876543210ULL) == ZC_BRIDGE_OK);
        ZcBridgeMsgHdr hdr;
        uint64_t acc = 0u;
        uint64_t t0 = now_monotonic_ns();
        uint64_t k;
        for (k = 0u; k < shm_iters; ++k) {
            tx_buf[0] = (uint8_t)(k & 0xFFu);
            int32_t s = zc_bridge_send(&ch, 1u, ZC_BRIDGE_FLAG_NONE, tx_buf, 64u);
            assert(s == ZC_BRIDGE_OK);
            int32_t r = zc_bridge_recv_untrusted(&ch, rx_buf, 64u, &hdr);
            assert(r == ZC_BRIDGE_OK);
            acc += (uint64_t)rx_buf[0];
        }
        uint64_t t1 = now_monotonic_ns();
        g_bench_sink ^= acc;
        zc_bridge_channel_close(&ch);
        print_ns_tenths("3. shm(untrusted, PolyMAC fused)", t1 - t0, shm_iters);
    }

    /* 4. zc bridge shm(trusted, 1-frame) — split-page zero-copy */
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
        print_ns_tenths("4. shm(trusted, 1-frame)", t1 - t0, shm_iters);
    }

    /* 5. zc bridge shm(trusted, batch-32) — single fence per 32 frames */
    {
        ZcBridgeChannel ch;
        assert(zc_bridge_channel_open(&ch, ZC_BRIDGE_MODE_SHM_TRUSTED, 64u, 64u, 1u) ==
               ZC_BRIDGE_OK);
        ZcBridgeBatchSendItem tx_items[32];
        ZcBridgeBatchRecvItem rx_items[32];
        uint32_t bi;
        for (bi = 0u; bi < 32u; ++bi) {
            tx_items[bi].msg_type = 1u;
            tx_items[bi].flags = ZC_BRIDGE_FLAG_NONE;
            tx_items[bi].reserved = 0u;
            tx_items[bi].payload = tx_buf;
            tx_items[bi].payload_len = 64u;
        }
        const uint64_t batches = shm_iters / 32u;
        uint64_t acc = 0u;
        uint64_t t0 = now_monotonic_ns();
        uint64_t k;
        for (k = 0u; k < batches; ++k) {
            tx_buf[0] = (uint8_t)(k & 0xFFu);
            uint32_t sent = 0u;
            uint32_t got = 0u;
            assert(zc_bridge_send_batch(&ch, tx_items, 32u, &sent) == ZC_BRIDGE_OK);
            assert(sent == 32u);
            assert(zc_bridge_recv_trusted_batch(&ch, rx_items, 32u, &got) == ZC_BRIDGE_OK);
            assert(got == 32u);
            acc += (uint64_t)rx_items[0].payload[0] + (uint64_t)rx_items[31].payload[0];
            assert(zc_bridge_recv_trusted_batch_release(&ch) == ZC_BRIDGE_OK);
        }
        uint64_t t1 = now_monotonic_ns();
        g_bench_sink ^= acc;
        zc_bridge_channel_close(&ch);
        print_ns_tenths("5. shm(trusted, batch-32)", t1 - t0, batches * 32u);
    }

    /* 6. zc bridge duplex RPC (untrusted + PolyMAC, full req+resp roundtrip) */
    {
        ZcBridgeDuplex dup;
        assert(zc_bridge_duplex_init(&dup, ZC_BRIDGE_MODE_SHM_UNTRUSTED, 64u, 64u, 1u) ==
               ZC_BRIDGE_OK);
        assert(zc_bridge_duplex_set_auth_key(&dup, 0x0123456789ABCDEFULL,
                                             0xFEDCBA9876543210ULL) == ZC_BRIDGE_OK);
        uint8_t req_rx[64];
        uint8_t resp_rx[64];
        ZcBridgeMsgHdr hdr_req;
        ZcBridgeMsgHdr hdr_resp;
        const uint64_t rpc_iters = shm_iters / 2u;
        uint64_t acc = 0u;
        uint64_t t0 = now_monotonic_ns();
        uint64_t k;
        for (k = 0u; k < rpc_iters; ++k) {
            uint64_t rseq = 0u;
            tx_buf[0] = (uint8_t)(k & 0xFFu);
            assert(zc_bridge_duplex_send_req(&dup, 1u, ZC_BRIDGE_FLAG_NONE, tx_buf, 64u, &rseq) ==
                   ZC_BRIDGE_OK);
            assert(zc_bridge_duplex_recv_req(&dup, req_rx, 64u, &hdr_req) == ZC_BRIDGE_OK);
            assert(zc_bridge_duplex_send_resp(&dup, hdr_req.seq, 2u, ZC_BRIDGE_FLAG_NONE,
                                              req_rx, 64u) == ZC_BRIDGE_OK);
            assert(zc_bridge_duplex_recv_resp(&dup, rseq, resp_rx, 64u, &hdr_resp) ==
                   ZC_BRIDGE_OK);
            acc += (uint64_t)resp_rx[0];
        }
        uint64_t t1 = now_monotonic_ns();
        g_bench_sink ^= acc;
        zc_bridge_duplex_close(&dup);
        print_ns_tenths("6. duplex RPC (untrusted+PolyMAC)", t1 - t0, rpc_iters);
    }

    /* 7. zc bridge inproc — direct call */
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
        print_ns_tenths("7. zc bridge inproc (direct)", t1 - t0, inproc_iters);
    }

    /* 8. zc bridge shm(untrusted, ZC-HALT AEAD) — 64B authenticated copy-once */
    {
        static const uint8_t hkey[32] = {
            1u, 2u, 3u, 4u, 5u, 6u, 7u, 8u, 9u, 10u, 11u, 12u, 13u, 14u, 15u, 16u,
            17u, 18u, 19u, 20u, 21u, 22u, 23u, 24u, 25u, 26u, 27u, 28u, 29u, 30u, 31u, 32u
        };
        ZcBridgeChannel ch;
        assert(zc_bridge_channel_open(&ch, ZC_BRIDGE_MODE_SHM_UNTRUSTED, 64u, 64u, 1u) ==
               ZC_BRIDGE_OK);
        assert(zc_bridge_channel_set_halt_key(&ch, hkey, 31u) == ZC_BRIDGE_OK);
        ZcBridgeMsgHdr hdr;
        const uint64_t halt_iters = shm_iters / 4u;
        uint64_t acc = 0u;
        uint64_t t0 = now_monotonic_ns();
        uint64_t k;
        for (k = 0u; k < halt_iters; ++k) {
            tx_buf[0] = (uint8_t)(k & 0xFFu);
            assert(zc_bridge_send(&ch, 1u, ZC_BRIDGE_FLAG_NONE, tx_buf, 64u) == ZC_BRIDGE_OK);
            assert(zc_bridge_recv_untrusted(&ch, rx_buf, 64u, &hdr) == ZC_BRIDGE_OK);
            acc += (uint64_t)rx_buf[0];
        }
        uint64_t t1 = now_monotonic_ns();
        g_bench_sink ^= acc;
        zc_bridge_channel_close(&ch);
        print_ns_tenths("8. shm(untrusted, ZC-HALT AEAD)", t1 - t0, halt_iters);
    }

    /* 9. Honest 9-Axis Bridge v3 Summary: 64B vs 64KiB, Lazy vs Eager, Arrow Zero-Copy */
    {
        static uint8_t eager_dst[65536];
        static int64_t arrow_i64[8192]; /* 64 KiB i64 column */
        uint32_t i;
        for (i = 0u; i < 65536u; ++i) {
            g_large_payload[i] = (uint8_t)((i * 37u + 11u) & 0xFFu);
        }
        for (i = 0u; i < 8192u; ++i) {
            arrow_i64[i] = (int64_t)i * 7;
        }
        const ZcBridgeLazyFieldDesc fields[4] = {
            {     0u,    64u, 1u, 0u },
            {    64u,   256u, 2u, 0u },
            {   320u, 65024u, 3u, 0u },
            { 65344u,   192u, 4u, 0u }
        };
        const uint64_t large_iters = shm_iters / 20u;
        uint8_t f0_buf[64];
        uint8_t f3_buf[192];

        /* 9a. Eager 64 KiB full copy */
        uint64_t acc_eager = 0u;
        uint64_t t0_e = now_monotonic_ns();
        uint64_t k;
        for (k = 0u; k < large_iters; ++k) {
            zc_bridge_read_once_bytes(eager_dst, g_large_payload, sizeof(g_large_payload));
            acc_eager += (uint64_t)eager_dst[0] + (uint64_t)eager_dst[65344];
        }
        uint64_t t1_e = now_monotonic_ns();

        /* 9b. Lazy Value Handle (RO attach): lower only 256B of 64KiB (65280B skipped = 0 copies!) */
        uint64_t acc_lazy = 0u;
        uint64_t lazy_copied_last = 0u;
        uint64_t lazy_skipped_last = 0u;
        uint64_t t0_l = now_monotonic_ns();
        for (k = 0u; k < large_iters; ++k) {
            ZcBridgeLazyHandle lh;
            uint32_t len0 = 0u;
            uint32_t len3 = 0u;
            assert(zc_bridge_lazy_attach_ro(g_large_payload, sizeof(g_large_payload),
                                            fields, 4u, &lh) == ZC_BRIDGE_OK);
            assert(zc_bridge_lazy_lower_field(&lh, 0u, f0_buf, sizeof(f0_buf), &len0) ==
                   ZC_BRIDGE_OK);
            assert(zc_bridge_lazy_lower_field(&lh, 3u, f3_buf, sizeof(f3_buf), &len3) ==
                   ZC_BRIDGE_OK);
            acc_lazy += (uint64_t)f0_buf[0] + (uint64_t)f3_buf[0];
            assert(zc_bridge_lazy_finish(&lh, &lazy_copied_last, &lazy_skipped_last) ==
                   ZC_BRIDGE_OK);
        }
        uint64_t t1_l = now_monotonic_ns();

        /* 9c. Apache Arrow C Device Data 64 KiB zero-copy export + release */
        uint64_t acc_arrow = 0u;
        uint64_t t0_a = now_monotonic_ns();
        for (k = 0u; k < large_iters; ++k) {
            ZcBridgeArrowI64Owner owner;
            ZcArrowSchema schema;
            ZcArrowDeviceArray dev;
            assert(zc_bridge_arrow_device_export_i64(
                       arrow_i64, 8192, NULL, 0, ZC_ARROW_DEVICE_CPU, 0, NULL,
                       &owner, &schema, &dev) == ZC_BRIDGE_OK);
            const int64_t *ptr = (const int64_t *)dev.array.buffers[1];
            acc_arrow += (uint64_t)ptr[k & 8191u];
            zc_bridge_arrow_release(&schema, &dev.array);
        }
        uint64_t t1_a = now_monotonic_ns();

        g_bench_sink ^= (acc_eager ^ acc_lazy ^ acc_arrow);
        printf("\n=== Bridge v3 Honest 9-Axis Benchmark Summary (64B vs 64KiB, Zero Float) ===\n");
        print_ns_tenths("9a. Eager 64KiB read-once copy", t1_e - t0_e, large_iters);
        print_ns_tenths("9b. Lazy Handle 64KiB (256B read)", t1_l - t0_l, large_iters);
        print_ns_tenths("9c. Arrow C Device 64KiB (0-copy)", t1_a - t0_a, large_iters);
        printf("  9-Axis Summary: payload_64B_vs_64KiB=tested, batching=1_vs_32, "
               "lazy_copied=%lluB, lazy_skipped=%lluB, eager_copied=65536B, "
               "arrow_copied=0B, malloc_calls=0, hot_syscalls=0, "
               "safety_tiers=INPROC|SHM_TRUSTED|LAZY_SEALED|FNV1A|HALT_AEAD\n",
               (unsigned long long)lazy_copied_last,
               (unsigned long long)lazy_skipped_last);
    }
}

/* =========================================================================
 * Test 16: Wasm-1.0-Style Lazy Value Handles (0 Bytes Copied for Skipped Fields)
 * ========================================================================= */

static void test_lazy_value_handles(void) {
    size_t i;
    for (i = 0u; i < sizeof(g_large_payload); ++i) {
        g_large_payload[i] = (uint8_t)((i * 73u + 29u) & 0xFFu);
    }

    const ZcBridgeLazyFieldDesc fields[4] = {
        {     0u,    64u, 10u, 0u }, /* header */
        {    64u,   256u, 11u, 0u }, /* unread metadata */
        {   320u, 65024u, 12u, 0u }, /* unread 63.5 KiB blob */
        { 65344u,   192u, 13u, 0u }  /* trailer */
    };

    ZcBridgeLazyHandle h;
    assert(zc_bridge_lazy_publish(g_large_payload, sizeof(g_large_payload),
                                  fields, 4u, &h) == ZC_BRIDGE_OK);
    assert(h.active);
    assert(h.table.magic == ZC_BRIDGE_LAZY_MAGIC);
    assert(h.table.field_count == 4u);
    assert(h.table.total_payload_bytes == 65536u);
    assert(h.bytes_copied == 0u);

    /* Lower ONLY field 0 (64B) and field 3 (192B); fields 1 and 2 are NEVER touched! */
    uint8_t hdr_stack[64];
    uint8_t trl_stack[192];
    uint32_t out_len = 0u;

    assert(zc_bridge_lazy_lower_field(&h, 0u, hdr_stack, sizeof(hdr_stack), &out_len) ==
           ZC_BRIDGE_OK);
    assert(out_len == 64u);
    assert(memcmp(hdr_stack, g_large_payload, 64u) == 0);

    /* Too-small destination stack buffer rejected with ZC_BRIDGE_ERR_TOO_LARGE */
    uint8_t tiny[16];
    assert(zc_bridge_lazy_lower_field(&h, 3u, tiny, sizeof(tiny), &out_len) ==
           ZC_BRIDGE_ERR_TOO_LARGE);

    /* OOB field index rejected with ZC_BRIDGE_ERR_LEN */
    assert(zc_bridge_lazy_lower_field(&h, 4u, trl_stack, sizeof(trl_stack), &out_len) ==
           ZC_BRIDGE_ERR_LEN);
    assert(zc_bridge_lazy_lower_field(&h, 0xFFFFFFFFu, trl_stack, sizeof(trl_stack), &out_len) ==
           ZC_BRIDGE_ERR_LEN);

    /* Lower field 3 cleanly */
    assert(zc_bridge_lazy_lower_field(&h, 3u, trl_stack, sizeof(trl_stack), &out_len) ==
           ZC_BRIDGE_OK);
    assert(out_len == 192u);
    assert(memcmp(trl_stack, g_large_payload + 65344u, 192u) == 0);
    assert(h.fields_lowered == 2u);

    uint64_t copied = 0u;
    uint64_t skipped = 0u;
    assert(zc_bridge_lazy_finish(&h, &copied, &skipped) == ZC_BRIDGE_OK);
    assert(copied == 256u);
    assert(skipped == 65280u);
    assert(copied + skipped == 65536u);
    assert(!h.active);

    /* OOB & integer-overflow field descriptors MUST be rejected at publish time */
    const ZcBridgeLazyFieldDesc bad_oob[1] = { { 65500u, 64u, 1u, 0u } };
    assert(zc_bridge_lazy_publish(g_large_payload, sizeof(g_large_payload),
                                  bad_oob, 1u, &h) == ZC_BRIDGE_ERR_LEN);
    const ZcBridgeLazyFieldDesc bad_ovf[1] = { { 0xFFFFFFF0u, 0x20u, 1u, 0u } };
    assert(zc_bridge_lazy_publish(g_large_payload, sizeof(g_large_payload),
                                  bad_ovf, 1u, &h) == ZC_BRIDGE_ERR_LEN);

    printf("[PASS] Test 16: Lazy Value Handles (256B copied, 65280B skipped = 0B unread copy + OOB reject)\n");
}

/* =========================================================================
 * Test 17: Apache Arrow C Data & C Device Data Zero-Copy + 24B Reserved==0
 * ========================================================================= */

static void test_arrow_c_and_device_data(void) {
    static const int64_t vals[8] = { 10, 20, 0, 40, 50, 0, 70, 80 };
    static const uint8_t validity[1] = { 0xDBu }; /* bits 2 and 5 are null -> null_count = 2 */

    ZcBridgeArrowI64Owner owner;
    ZcArrowSchema schema;
    ZcArrowArray arr;

    /* Missing explicit validity bitmap when null_count > 0 MUST fail closed */
    assert(zc_bridge_arrow_export_i64(vals, 8, NULL, 2, &owner, &schema, &arr) ==
           ZC_BRIDGE_ERR_ARG);

    /* Valid zero-copy CPU Arrow C Data export with explicit buffers[0] validity bitmap */
    assert(zc_bridge_arrow_export_i64(vals, 8, validity, 2, &owner, &schema, &arr) ==
           ZC_BRIDGE_OK);
    assert(schema.format != NULL && schema.format[0] == 'l' && schema.format[1] == '\0');
    assert(arr.length == 8 && arr.null_count == 2 && arr.n_buffers == 2);
    assert(arr.buffers != NULL);
    assert(arr.buffers[0] == (const void *)validity);
    assert(arr.buffers[1] == (const void *)vals); /* strict zero-copy pointer identity */
    assert(!owner.released && owner.release_count == 0u);

    /* Release callback fires once and is idempotent on repeat call */
    zc_bridge_arrow_release(&schema, &arr);
    assert(owner.released && owner.release_count == 1u);
    assert(schema.release == NULL && arr.release == NULL);
    zc_bridge_arrow_release(&schema, &arr);
    assert(owner.release_count == 1u);

    /* Arrow C Device Data export: verify 24B reserved == 0 + validation + tamper reject */
    ZcArrowDeviceArray dev;
    assert(zc_bridge_arrow_device_export_i64(
               vals, 8, validity, 2, ZC_ARROW_DEVICE_METAL, 1, NULL,
               &owner, &schema, &dev) == ZC_BRIDGE_OK);
    assert(sizeof(dev.reserved) == 24u);
    assert(dev.device_type == ZC_ARROW_DEVICE_METAL && dev.device_id == 1);
    assert(dev.reserved[0] == 0 && dev.reserved[1] == 0 && dev.reserved[2] == 0);
    assert(zc_bridge_arrow_validate_device_array(&dev) == ZC_BRIDGE_OK);

    /* Non-zero reserved byte MUST fail ABI validation */
    dev.reserved[1] = 1;
    assert(zc_bridge_arrow_validate_device_array(&dev) == ZC_BRIDGE_ERR_MAGIC);
    dev.reserved[1] = 0;
    assert(zc_bridge_arrow_validate_device_array(&dev) == ZC_BRIDGE_OK);

    zc_bridge_arrow_release(&schema, &dev.array);
    assert(owner.released && owner.release_count == 1u);

    printf("[PASS] Test 17: Arrow C Data & C Device Data zero-copy (24B reserved==0, explicit buffers[0], release)\n");
}

/* =========================================================================
 * Test 18: Linux 5.1+ F_SEAL_FUTURE_WRITE & 6.3+ MFD_NOEXEC_SEAL Graceful Check
 * ========================================================================= */

static void test_future_write_and_noexec_seal(void) {
    ZcBridgeZcBuf zcb;
    int32_t rc = zc_bridge_zc_alloc(&zcb, 4096u);
#if defined(__linux__) && defined(SYS_memfd_create) && !defined(ZC_BRIDGE_DISABLE_MEMFD)
    assert(rc == ZC_BRIDGE_OK);
    assert(zcb.rw_ptr != NULL && zcb.fd >= 0);

    uint32_t i;
    for (i = 0u; i < 4096u; ++i) {
        zcb.rw_ptr[i] = (uint8_t)((i * 19u + 5u) & 0xFFu);
    }

    int32_t sealed_fd = -1;
    bool used_fw = false;
    assert(zc_bridge_zc_seal_future_write(&zcb, &sealed_fd, &used_fw) == ZC_BRIDGE_OK);
    assert(sealed_fd >= 0 && zcb.frozen && zcb.rw_ptr == NULL && zcb.fd == -1);

    /* Post-seal write() & ftruncate() MUST fail with EPERM */
    uint8_t poke = 0xAAu;
    errno = 0;
    assert(write((int)sealed_fd, &poke, 1u) == -1 && errno == EPERM);
    errno = 0;
    assert(ftruncate((int)sealed_fd, 64) == -1 && errno == EPERM);

    /* Consumer verifies future-write/write seal & maps PROT_READ zero-copy */
    const uint8_t *ro_ptr = NULL;
    size_t mapped_len = 0u;
    assert(zc_bridge_verify_future_write_fd(sealed_fd, 4096u, &ro_ptr, &mapped_len) ==
           ZC_BRIDGE_OK);
    assert(ro_ptr != NULL && mapped_len == 4096u);
    for (i = 0u; i < 4096u; ++i) {
        assert(ro_ptr[i] == (uint8_t)((i * 19u + 5u) & 0xFFu));
    }
    assert(zc_bridge_unmap_sealed_fd(ro_ptr, mapped_len) == ZC_BRIDGE_OK);
    (void)close((int)sealed_fd);

    /* Also probe MFD_NOEXEC_SEAL helper directly (graceful EINVAL fallback on <6.3) */
    bool noexec_used = false;
    long probe_fd = zc_bridge_memfd_create_hardened(
        "zc_noexec_probe", (unsigned int)(MFD_CLOEXEC | MFD_ALLOW_SEALING), &noexec_used);
    assert(probe_fd >= 0);
    (void)close((int)probe_fd);

    printf("[PASS] Test 18: F_SEAL_FUTURE_WRITE (used=%d) & MFD_NOEXEC_SEAL (used=%d) verified\n",
           used_fw ? 1 : 0, noexec_used ? 1 : 0);
#else
    assert(rc == -ENOSYS);
    int32_t sealed_fd = -1;
    bool used_fw = false;
    assert(zc_bridge_zc_seal_future_write(&zcb, &sealed_fd, &used_fw) == -EINVAL);
    const uint8_t *ro_ptr = NULL;
    size_t mapped_len = 0u;
    assert(zc_bridge_verify_future_write_fd(0, 64u, &ro_ptr, &mapped_len) == -ENOSYS);
    printf("[PASS] Test 18: F_SEAL_FUTURE_WRITE / MFD_NOEXEC_SEAL clean -ENOSYS degradation verified\n");
#endif
}

int main(void) {
    test_abi_and_wire_validation();
    test_mode_inproc();
    test_mode_shm_trusted();
    test_split_page_mmu_ro_enforcement();
    test_sealed_memfd_transfer();
    test_live_adversarial_toctou_attack();
    test_polymac_auth_and_forgery_rejection();
    test_strict_anti_replay();
    test_fused_parity_and_too_large_retry();
    test_batched_spsc();
    test_duplex_rpc();
    test_halt_aead_bridge_auth();
    test_cross_process_ipc_attach();
    test_zero_copy_tx_memfd_freeze();
    test_lazy_value_handles();
    test_arrow_c_and_device_data();
    test_future_write_and_noexec_seal();
    run_4way_benchmark();
    printf("\nALL BRIDGE SHM RUNTIME TESTS PASSED (sink=%llu)\n",
           (unsigned long long)g_bench_sink);
    return 0;
}
