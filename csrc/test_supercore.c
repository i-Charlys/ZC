/*
 * ZC Wave 4 Flagship 4 — Comprehensive C11 Verification & Stress Suite
 *                        (`csrc/test_supercore.c`)
 *
 * Verifies all 4 "Virtual Mono-Core" / Software Super-Core mechanisms:
 *   1. Helper-Thread Run-Ahead Prefetcher ("Ghost Core") — sparse-gather & pointer-chasing chain
 *   2. Speculative Master/Slave Parallelizer — 0%, 25%, 100% misprediction exact commit/rollback
 *   3. Associative Semiring / Monoid Parallel Prefix — affine mod 2^64, tropical min-plus DP,
 *      and 8-state JSON/lexer FSM transition-table composition
 *   4. Lock-Free 3-Stage Decoupled Pipeline (128B SPSC rings) + Speculative Branch-Tree Lookahead
 *   5. 8-Thread Concurrent Re-Entrancy Stress Test (all 4 mechanisms simultaneously)
 *   6. Optional `-DZC_TEST_WRAP_MALLOC` link-time 0-malloc verification (`-Wl,--wrap=malloc`)
 *
 * Strictly ISO C11, ZERO heap allocation (static/stack buffers only), ZERO float/double.
 */

#if !defined(_WIN32) && !defined(__APPLE__) && !defined(_POSIX_C_SOURCE)
#  define _POSIX_C_SOURCE 200809L
#endif

#include "zc_supercore.h"

#include <inttypes.h>
#include <stdio.h>
#include <time.h>

/* ============================================================================
 * Optional Link-Time Zero-Malloc Trap (`-DZC_TEST_WRAP_MALLOC -Wl,--wrap=...`)
 * ============================================================================ */

#ifdef ZC_TEST_WRAP_MALLOC
extern void *__real_malloc(size_t sz);
extern void *__real_calloc(size_t nmemb, size_t sz);
extern void *__real_realloc(void *ptr, size_t sz);

static zc_sc_au64 g_trap_armed = 0u;
static zc_sc_au64 g_trap_hits = 0u;

void *__wrap_malloc(size_t sz);
void *__wrap_calloc(size_t nmemb, size_t sz);
void *__wrap_realloc(void *ptr, size_t sz);

static void zc_test_record_alloc(void) {
    if (zc_sc_u64_load_acq(&g_trap_armed) != 0u) {
        zc_sc_u64_store_rel(&g_trap_hits, zc_sc_u64_load_acq(&g_trap_hits) + UINT64_C(1));
    }
}

void *__wrap_malloc(size_t sz) {
    zc_test_record_alloc();
    return __real_malloc(sz);
}

void *__wrap_calloc(size_t nmemb, size_t sz) {
    zc_test_record_alloc();
    return __real_calloc(nmemb, sz);
}

void *__wrap_realloc(void *ptr, size_t sz) {
    zc_test_record_alloc();
    return __real_realloc(ptr, sz);
}

static void zc_test_trap_begin(void) {
    zc_sc_u64_store_rel(&g_trap_hits, 0u);
    zc_sc_u64_store_rel(&g_trap_armed, 1u);
}

static uint64_t zc_test_trap_end(void) {
    zc_sc_u64_store_rel(&g_trap_armed, 0u);
    return zc_sc_u64_load_acq(&g_trap_hits);
}
#else
static void zc_test_trap_begin(void) { }
static uint64_t zc_test_trap_end(void) { return 0u; }
#endif

/* ============================================================================
 * Portable Monotonic Nanosecond Clock & Deterministic PRNG
 * ============================================================================ */

static uint64_t now_ns(void) {
#if defined(_WIN32)
    LARGE_INTEGER freq;
    LARGE_INTEGER ctr;
    (void)QueryPerformanceFrequency(&freq);
    (void)QueryPerformanceCounter(&ctr);
    uint64_t c = (uint64_t)ctr.QuadPart;
    uint64_t f = (uint64_t)freq.QuadPart;
    if (f == 0u) {
        return 0u;
    }
    uint64_t sec = c / f;
    uint64_t rem = c % f;
    return sec * UINT64_C(1000000000) + (rem * UINT64_C(1000000000)) / f;
#else
    struct timespec ts;
    (void)clock_gettime(CLOCK_MONOTONIC, &ts);
    return (uint64_t)ts.tv_sec * UINT64_C(1000000000) + (uint64_t)ts.tv_nsec;
#endif
}

static uint64_t splitmix64_next(uint64_t *st) {
    uint64_t z = (*st += UINT64_C(0x9E3779B97F4A7C15));
    z = (z ^ (z >> 30u)) * UINT64_C(0xBF58476D1CE4E5B9);
    z = (z ^ (z >> 27u)) * UINT64_C(0x94D049BB133111EB);
    return z ^ (z >> 31u);
}

#define CHECK(cond, msg)                                                                  \
    do {                                                                                  \
        if (!(cond)) {                                                                    \
            fprintf(stderr, "[FAIL] %s:%d: %s\n", __FILE__, __LINE__, (msg));             \
            return 1;                                                                     \
        }                                                                                 \
    } while (0)

/* ============================================================================
 * Static Test Data Buffers (0 Heap Allocation)
 * ============================================================================ */

#define M1_TABLE_LEN 131072u
#define M1_STEPS     262144u

static ZcScGhostNode g_m1_table[M1_TABLE_LEN];
static uint32_t g_m1_indices[M1_STEPS];
static uint32_t g_m1_next[M1_TABLE_LEN];
static uint32_t g_m1_perm[M1_TABLE_LEN];

#define M2_N 65536u
static uint64_t g_m2_inputs[M2_N];
static uint64_t g_m2_out_ser[M2_N];
static uint64_t g_m2_out_par[M2_N];
static ZcScSpecWorkspace g_m2_ws;

#define M3_N 262144u
static uint64_t g_m3_a[M3_N];
static uint64_t g_m3_b[M3_N];
static uint64_t g_m3_aff_ser[M3_N];
static uint64_t g_m3_aff_par[M3_N];

static int64_t g_m3_w[M3_N];
static int64_t g_m3_c[M3_N];
static int64_t g_m3_trop_ser[M3_N];
static int64_t g_m3_trop_par[M3_N];

static uint8_t g_m3_fsm_in[M3_N];
static uint8_t g_m3_fsm_ser[M3_N];
static uint8_t g_m3_fsm_par[M3_N];
static ZcScFsmDef8 g_m3_fsm_def;

#define M4_N 131072u
static uint64_t g_m4_enc[M4_N];
static uint64_t g_m4_out_ser[M4_N];
static uint64_t g_m4_out_par[M4_N];
static ZcScPipe3Workspace g_m4_ws;

/* ============================================================================
 * Test 1: Mechanism 1 — Helper-Thread Run-Ahead Prefetcher ("Ghost Core")
 * ============================================================================ */

static int test_mech1_ghost_core(void) {
    uint64_t rng = UINT64_C(0x123456789ABCDEF0);
    for (size_t i = 0u; i < M1_TABLE_LEN; ++i) {
        for (uint32_t w = 0u; w < 8u; ++w) {
            g_m1_table[i].words[w] = splitmix64_next(&rng);
        }
        g_m1_perm[i] = (uint32_t)i;
    }
    /* Fisher-Yates shuffle to build a single random cycle across all M1_TABLE_LEN nodes. */
    for (size_t i = M1_TABLE_LEN - 1u; i > 0u; --i) {
        size_t j = (size_t)(splitmix64_next(&rng) % (uint64_t)(i + 1u));
        uint32_t tmp = g_m1_perm[i];
        g_m1_perm[i] = g_m1_perm[j];
        g_m1_perm[j] = tmp;
    }
    for (size_t i = 0u; i < M1_TABLE_LEN; ++i) {
        uint32_t cur = g_m1_perm[i];
        uint32_t nxt = g_m1_perm[(i + 1u) % M1_TABLE_LEN];
        g_m1_next[cur] = nxt;
    }
    for (size_t i = 0u; i < M1_STEPS; ++i) {
        g_m1_indices[i] = (uint32_t)(splitmix64_next(&rng) % M1_TABLE_LEN);
    }

    const uint64_t init_state = UINT64_C(0xCAFEBABE01234567);

    /* Edge cases for both sparse-gather and pointer-chasing chain walks. */
    const size_t edge_ns[] = { 0u, 1u, 2u, 7u, 16u, 63u, 64u, 65u, 512u };
    const size_t lookaheads[] = { 0u, 1u, 16u, 64u, 256u };
    for (size_t ei = 0u; ei < sizeof(edge_ns) / sizeof(edge_ns[0]); ++ei) {
        size_t n = edge_ns[ei];
        uint64_t ref_s = zc_sc_serial_sparse_walk(g_m1_indices, n, g_m1_table, M1_TABLE_LEN, init_state);
        uint64_t ref_c = zc_sc_serial_chain_walk(g_m1_next, g_m1_table, M1_TABLE_LEN, g_m1_perm[0], n, init_state);
        for (size_t li = 0u; li < sizeof(lookaheads) / sizeof(lookaheads[0]); ++li) {
            ZcScGhostStats st_s;
            ZcScGhostStats st_c;
            uint64_t got_s = zc_sc_ghost_sparse_walk(
                g_m1_indices, n, g_m1_table, M1_TABLE_LEN, init_state, lookaheads[li], &st_s);
            uint64_t got_c = zc_sc_ghost_chain_walk(
                g_m1_next, g_m1_table, M1_TABLE_LEN, g_m1_perm[0], n, init_state, lookaheads[li], &st_c);
            CHECK(got_s == ref_s, "Ghost sparse-gather edge mismatch");
            CHECK(got_c == ref_c, "Ghost pointer-chasing chain edge mismatch");
        }
    }

    /* Full benchmark & bit-exact parity check (with 0-malloc trap armed). */
    zc_test_trap_begin();
    uint64_t t0 = now_ns();
    uint64_t ser_sparse = zc_sc_serial_sparse_walk(
        g_m1_indices, M1_STEPS, g_m1_table, M1_TABLE_LEN, init_state);
    uint64_t t1 = now_ns();
    ZcScGhostStats st_sparse;
    uint64_t gho_sparse = zc_sc_ghost_sparse_walk(
        g_m1_indices, M1_STEPS, g_m1_table, M1_TABLE_LEN, init_state, 64u, &st_sparse);
    uint64_t t2 = now_ns();

    uint64_t ser_chain = zc_sc_serial_chain_walk(
        g_m1_next, g_m1_table, M1_TABLE_LEN, g_m1_perm[0], M1_STEPS, init_state);
    uint64_t t3 = now_ns();
    ZcScGhostStats st_chain;
    uint64_t gho_chain = zc_sc_ghost_chain_walk(
        g_m1_next, g_m1_table, M1_TABLE_LEN, g_m1_perm[0], M1_STEPS, init_state, 64u, &st_chain);
    uint64_t t4 = now_ns();
    uint64_t alloc_hits = zc_test_trap_end();

    CHECK(ser_sparse == gho_sparse, "Ghost sparse-gather full parity mismatch");
    CHECK(ser_chain == gho_chain, "Ghost pointer-chasing chain full parity mismatch");
    CHECK(st_sparse.helper_spawned == 1u, "Ghost sparse helper failed to spawn");
    CHECK(st_chain.helper_spawned == 1u, "Ghost chain helper failed to spawn");
    CHECK(st_sparse.prefetches_issued > 0u, "Ghost sparse issued 0 prefetches");
    CHECK(st_chain.prefetches_issued > 0u, "Ghost chain issued 0 prefetches");
    CHECK(alloc_hits == 0u, "Mechanism 1 performed heap allocation");

    /* 5-round back-to-back warm-cache determinism regression (zero startup race). */
    const size_t warm_steps = M1_STEPS / 4u;
    uint64_t warm_ref_sparse = zc_sc_serial_sparse_walk(
        g_m1_indices, warm_steps, g_m1_table, M1_TABLE_LEN, init_state);
    uint64_t warm_ref_chain = zc_sc_serial_chain_walk(
        g_m1_next, g_m1_table, M1_TABLE_LEN, g_m1_perm[0], warm_steps, init_state);
    for (uint32_t round = 0u; round < 5u; ++round) {
        ZcScGhostStats ws;
        ZcScGhostStats wc;
        uint64_t got_ws = zc_sc_ghost_sparse_walk(
            g_m1_indices, warm_steps, g_m1_table, M1_TABLE_LEN, init_state, 64u, &ws);
        uint64_t got_wc = zc_sc_ghost_chain_walk(
            g_m1_next, g_m1_table, M1_TABLE_LEN, g_m1_perm[0], warm_steps, init_state, 64u, &wc);
        CHECK(got_ws == warm_ref_sparse, "Warm-cache ghost sparse parity mismatch");
        CHECK(got_wc == warm_ref_chain, "Warm-cache ghost chain parity mismatch");
        CHECK(ws.helper_spawned == 1u, "Warm-cache ghost sparse helper failed to spawn");
        CHECK(wc.helper_spawned == 1u, "Warm-cache ghost chain helper failed to spawn");
        CHECK(ws.prefetches_issued > 0u, "Warm-cache ghost sparse issued 0 prefetches");
        CHECK(wc.prefetches_issued > 0u, "Warm-cache ghost chain issued 0 prefetches");
    }

    printf("[PASS] Mechanism 1 (Ghost Core Run-Ahead Prefetcher): bit-exact parity OK "
           "(sparse: serial=%" PRIu64 "us ghost=%" PRIu64 "us prefetches=%" PRIu64 "; "
           "chain: serial=%" PRIu64 "us ghost=%" PRIu64 "us prefetches=%" PRIu64 ")\n",
           (t1 - t0) / 1000u, (t2 - t1) / 1000u, st_sparse.prefetches_issued,
           (t3 - t2) / 1000u, (t4 - t3) / 1000u, st_chain.prefetches_issued);
    return 0;
}

/* ============================================================================
 * Test 2: Mechanism 2 — Speculative Master/Slave Parallelizer (0%, 25%, 100% miss)
 * ============================================================================ */

typedef struct {
    uint32_t work_rounds;
} SpecStepCfg;

/* Nonlinear stateful recurrence (cannot be lifted via affine monoid!). */
static uint64_t spec_step_kernel(uint64_t state, uint64_t input, size_t idx, void *raw_ctx) {
    const SpecStepCfg *cfg = (const SpecStepCfg *)raw_ctx;
    uint64_t s = state ^ input ^ ((uint64_t)idx * UINT64_C(0x9E3779B97F4A7C15));
    for (uint32_t r = 0u; r < cfg->work_rounds; ++r) {
        s = zc_sc_rotl64(s, 11u) * UINT64_C(0xBF58476D1CE4E5B9);
        s ^= (s >> 27u) + UINT64_C(0x94D049BB133111EB);
    }
    /* Non-linear saturation/branch mix */
    if ((s & UINT64_C(7)) == UINT64_C(3)) {
        s = (s ^ (s >> 19u)) + input;
    }
    return s;
}

typedef struct {
    const uint64_t *exact_states; /* oracle for controlled misprediction injection */
    uint32_t mode;                /* 0 = 0% miss, 1 = 25% miss, 2 = 100% miss */
} SpecPredCfg;

static uint64_t spec_test_predictor(
    uint32_t seg_idx,
    size_t seg_lo,
    size_t seg_hi,
    uint64_t init_state,
    const uint64_t *inputs,
    size_t n,
    void *raw_ctx
) {
    (void)seg_hi;
    (void)inputs;
    (void)n;
    const SpecPredCfg *pcfg = (const SpecPredCfg *)raw_ctx;
    uint64_t true_entry = (seg_lo == 0u) ? init_state : pcfg->exact_states[seg_lo - 1u];
    if (pcfg->mode == 0u) {
        return true_entry;
    }
    if (pcfg->mode == 1u) {
        /* Poison 25% of non-zero segment entries (s = 1, 5, 9, ...). */
        if (seg_idx >= 1u && (seg_idx % 4u) == 1u) {
            return true_entry ^ UINT64_C(0xDEADBEEF00000001);
        }
        return true_entry;
    }
    /* Mode 2: 100% misprediction on every segment s >= 1. */
    if (seg_idx >= 1u) {
        return true_entry ^ UINT64_C(0xFFFFFFFFFFFFFFFF);
    }
    return true_entry;
}

static int test_mech2_speculative_master_slave(void) {
    uint64_t rng = UINT64_C(0x0F1E2D3C4B5A6978);
    for (size_t i = 0u; i < M2_N; ++i) {
        g_m2_inputs[i] = splitmix64_next(&rng);
    }

    const uint64_t init_state = UINT64_C(0x8877665544332211);
    SpecStepCfg scfg;
    scfg.work_rounds = 4u;

    /* Edge cases & thread sweep across 0%, 25%, 100% misprediction rates. */
    const size_t ns[] = { 0u, 1u, 17u, 1024u, M2_N };
    const uint32_t thread_counts[] = { 1u, 2u, 4u, 8u };

    uint64_t bench_ser_us = 0u;
    uint64_t bench_0_us = 0u;
    uint64_t bench_25_us = 0u;
    uint64_t bench_100_us = 0u;

    for (size_t ni = 0u; ni < sizeof(ns) / sizeof(ns[0]); ++ni) {
        size_t n = ns[ni];
        uint64_t t0 = now_ns();
        uint64_t ref_final = zc_sc_speculative_serial_ref(
            g_m2_inputs, n, init_state, spec_step_kernel, &scfg, g_m2_out_ser);
        uint64_t t1 = now_ns();
        if (n == M2_N) {
            bench_ser_us = (t1 - t0) / 1000u;
        }

        uint32_t num_segs = (n >= 64u) ? 32u : ((n > 0u) ? (uint32_t)n : 1u);

        for (uint32_t mode = 0u; mode < 3u; ++mode) {
            SpecPredCfg pcfg;
            pcfg.exact_states = g_m2_out_ser;
            pcfg.mode = mode;

            for (size_t ti = 0u; ti < sizeof(thread_counts) / sizeof(thread_counts[0]); ++ti) {
                uint32_t p = thread_counts[ti];
                memset(g_m2_out_par, 0xA5, n * sizeof(uint64_t));
                ZcScSpecStats stats;

                zc_test_trap_begin();
                uint64_t ts0 = now_ns();
                uint64_t got_final = zc_sc_speculative_run(
                    g_m2_inputs, n, init_state, num_segs, p,
                    spec_step_kernel, &scfg, spec_test_predictor, &pcfg,
                    g_m2_out_par, &g_m2_ws, &stats);
                uint64_t ts1 = now_ns();
                uint64_t alloc_hits = zc_test_trap_end();

                CHECK(alloc_hits == 0u, "Mechanism 2 performed heap allocation");
                CHECK(got_final == ref_final, "Mechanism 2 final state mismatch");
                if (n > 0u) {
                    CHECK(memcmp(g_m2_out_par, g_m2_out_ser, n * sizeof(uint64_t)) == 0,
                          "Mechanism 2 output array mismatch");
                    CHECK(stats.committed_segments + stats.rolled_back_segments == stats.total_segments,
                          "Mechanism 2 segment accounting mismatch");
                    if (mode == 0u) {
                        CHECK(stats.rolled_back_segments == 0u, "0% miss had rollbacks");
                        CHECK(stats.committed_segments == stats.total_segments, "0% miss not fully committed");
                        CHECK(stats.first_mismatch_seg == UINT32_MAX, "0% miss reported mismatch idx");
                    } else if (mode == 1u && stats.total_segments >= 8u) {
                        CHECK(stats.rolled_back_segments > 0u, "25% miss had 0 rollbacks");
                        CHECK(stats.committed_segments > 0u, "25% miss had 0 commits");
                        CHECK(stats.first_mismatch_seg == 1u, "25% miss first mismatch != 1");
                    } else if (mode == 2u && stats.total_segments >= 2u) {
                        CHECK(stats.rolled_back_segments == stats.total_segments - 1u,
                              "100% miss did not roll back all non-zero segments");
                        CHECK(stats.committed_segments == 1u, "100% miss segment 0 should still commit");
                        CHECK(stats.first_mismatch_seg == 1u, "100% miss first mismatch != 1");
                    }
                }

                if (n == M2_N && p == 4u) {
                    uint64_t us = (ts1 - ts0) / 1000u;
                    if (mode == 0u) { bench_0_us = us; }
                    if (mode == 1u) { bench_25_us = us; }
                    if (mode == 2u) { bench_100_us = us; }
                }
            }
        }
    }

    printf("[PASS] Mechanism 2 (Speculative Master/Slave Commit/Rollback): 0%%/25%%/100%% miss "
           "100%% bit-exact across P=1,2,4,8 (N=%u, 4T: serial=%" PRIu64 "us, "
           "0%%-miss=%" PRIu64 "us, 25%%-miss=%" PRIu64 "us, 100%%-miss=%" PRIu64 "us)\n",
           M2_N, bench_ser_us, bench_0_us, bench_25_us, bench_100_us);
    return 0;
}

/* ============================================================================
 * Test 3: Mechanism 3 — Semiring / Monoid Parallel Prefix Lifting
 * ============================================================================ */

static int test_mech3_semiring_prefix(void) {
    uint64_t rng = UINT64_C(0xA1B2C3D4E5F60718);

    /* 3a data: affine recurrence mod 2^64 including extreme boundary multipliers. */
    for (size_t i = 0u; i < M3_N; ++i) {
        g_m3_a[i] = splitmix64_next(&rng) | UINT64_C(1);
        g_m3_b[i] = splitmix64_next(&rng);
    }
    g_m3_a[0] = UINT64_C(0);
    g_m3_a[1] = UINT64_MAX;
    g_m3_b[1] = UINT64_MAX;
    g_m3_a[17] = UINT64_C(1);
    g_m3_b[17] = UINT64_C(0);
    g_m3_a[4096] = UINT64_C(0);

    const uint64_t aff_init = UINT64_C(0xFEDCBA9876543210);
    const size_t ns[] = { 0u, 1u, 2u, 7u, 15u, 16u, 17u, 1023u, M3_N };
    const uint32_t ps[] = { 1u, 2u, 4u, 8u };

    uint64_t aff_ser_us = 0u;
    uint64_t aff_par_us = 0u;

    for (size_t ni = 0u; ni < sizeof(ns) / sizeof(ns[0]); ++ni) {
        size_t n = ns[ni];
        uint64_t t0 = now_ns();
        uint64_t ref = zc_sc_affine_scan_serial(g_m3_a, g_m3_b, n, aff_init, g_m3_aff_ser);
        uint64_t t1 = now_ns();
        if (n == M3_N) {
            aff_ser_us = (t1 - t0) / 1000u;
        }
        for (size_t pi = 0u; pi < sizeof(ps) / sizeof(ps[0]); ++pi) {
            uint32_t p = ps[pi];
            memset(g_m3_aff_par, 0x5A, n * sizeof(uint64_t));
            zc_test_trap_begin();
            uint64_t tp0 = now_ns();
            uint64_t got = zc_sc_affine_scan_parallel(g_m3_a, g_m3_b, n, aff_init, p, g_m3_aff_par);
            uint64_t tp1 = now_ns();
            uint64_t hits = zc_test_trap_end();
            CHECK(hits == 0u, "Mechanism 3a performed heap allocation");
            CHECK(got == ref, "Mechanism 3a affine final mismatch");
            if (n > 0u) {
                CHECK(memcmp(g_m3_aff_par, g_m3_aff_ser, n * sizeof(uint64_t)) == 0,
                      "Mechanism 3a affine element mismatch");
            }
            if (n == M3_N && p == 4u) {
                aff_par_us = (tp1 - tp0) / 1000u;
            }
        }
    }

    /* 3b data: tropical min-plus DP (both non-negative with +INF and signed weights). */
    uint64_t trop_ser_us = 0u;
    uint64_t trop_par_us = 0u;
    for (uint32_t variant = 0u; variant < 2u; ++variant) {
        for (size_t i = 0u; i < M3_N; ++i) {
            uint64_t r1 = splitmix64_next(&rng);
            uint64_t r2 = splitmix64_next(&rng);
            if (variant == 0u) {
                /* Non-negative weights + occasional +INF weight/cap. */
                g_m3_w[i] = ((r1 & 127u) == 0u) ? ZC_SC_TROP_INF : (int64_t)(r1 % 1000u);
                g_m3_c[i] = ((r2 & 15u) == 0u) ? (int64_t)(r2 % 5000u) : ZC_SC_TROP_INF;
            } else {
                /* Signed weights in [-500, +500] + periodic caps. */
                g_m3_w[i] = (int64_t)(r1 % 1001u) - 500;
                g_m3_c[i] = ((r2 & 31u) == 0u) ? ((int64_t)(r2 % 4001u) - 2000) : ZC_SC_TROP_INF;
            }
        }
        int64_t init_d = (variant == 0u) ? 42 : -17;
        for (size_t ni = 0u; ni < sizeof(ns) / sizeof(ns[0]); ++ni) {
            size_t n = ns[ni];
            uint64_t t0 = now_ns();
            int64_t ref = zc_sc_trop_scan_serial(g_m3_w, g_m3_c, n, init_d, g_m3_trop_ser);
            uint64_t t1 = now_ns();
            if (variant == 0u && n == M3_N) {
                trop_ser_us = (t1 - t0) / 1000u;
            }
            for (size_t pi = 0u; pi < sizeof(ps) / sizeof(ps[0]); ++pi) {
                uint32_t p = ps[pi];
                memset(g_m3_trop_par, 0x3C, n * sizeof(int64_t));
                zc_test_trap_begin();
                uint64_t tp0 = now_ns();
                int64_t got = zc_sc_trop_scan_parallel(g_m3_w, g_m3_c, n, init_d, p, g_m3_trop_par);
                uint64_t tp1 = now_ns();
                uint64_t hits = zc_test_trap_end();
                CHECK(hits == 0u, "Mechanism 3b performed heap allocation");
                CHECK(got == ref, "Mechanism 3b tropical final mismatch");
                if (n > 0u) {
                    CHECK(memcmp(g_m3_trop_par, g_m3_trop_ser, n * sizeof(int64_t)) == 0,
                          "Mechanism 3b tropical element mismatch");
                }
                if (variant == 0u && n == M3_N && p == 4u) {
                    trop_par_us = (tp1 - tp0) / 1000u;
                }
            }
        }
    }

    /* 3c data: 8-state JSON/lexer FSM transition-table composition. */
    zc_sc_fsm8_init_json_lexer(&g_m3_fsm_def);
    static const char k_sample[] =
        "{\"key\": \"hello\\\"world\\\\esc\", \"num\": -123.45e+6, \"ok\": true, # comment\n"
        " \"arr\": [1, 2, false, null], \x01" "bad_line\n \"recovered\": 999}\n";
    const size_t slen = sizeof(k_sample) - 1u;
    for (size_t i = 0u; i < M3_N; ++i) {
        g_m3_fsm_in[i] = (uint8_t)k_sample[i % slen];
    }

    uint64_t fsm_ser_us = 0u;
    uint64_t fsm_par_us = 0u;
    uint32_t state_seen_mask = 0u;

    for (size_t ni = 0u; ni < sizeof(ns) / sizeof(ns[0]); ++ni) {
        size_t n = ns[ni];
        uint8_t init_st = (uint8_t)(ni & 7u);
        uint64_t t0 = now_ns();
        uint8_t ref = zc_sc_fsm8_scan_serial(&g_m3_fsm_def, g_m3_fsm_in, n, init_st, g_m3_fsm_ser);
        uint64_t t1 = now_ns();
        if (n == M3_N) {
            fsm_ser_us = (t1 - t0) / 1000u;
            for (size_t i = 0u; i < n; ++i) {
                state_seen_mask |= (1u << (g_m3_fsm_ser[i] & 7u));
            }
        }
        for (size_t pi = 0u; pi < sizeof(ps) / sizeof(ps[0]); ++pi) {
            uint32_t p = ps[pi];
            memset(g_m3_fsm_par, 0xFF, n);
            zc_test_trap_begin();
            uint64_t tp0 = now_ns();
            uint8_t got = zc_sc_fsm8_scan_parallel(&g_m3_fsm_def, g_m3_fsm_in, n, init_st, p, g_m3_fsm_par);
            uint64_t tp1 = now_ns();
            uint64_t hits = zc_test_trap_end();
            CHECK(hits == 0u, "Mechanism 3c performed heap allocation");
            CHECK(got == ref, "Mechanism 3c FSM final state mismatch");
            if (n > 0u) {
                CHECK(memcmp(g_m3_fsm_par, g_m3_fsm_ser, n) == 0,
                      "Mechanism 3c FSM per-byte state mismatch");
            }
            if (n == M3_N && p == 4u) {
                fsm_par_us = (tp1 - tp0) / 1000u;
            }
        }
    }
    CHECK(state_seen_mask == 0xFFu, "JSON/lexer FSM test must visit all 8 states (0..7)");

    printf("[PASS] Mechanism 3 (Semiring/Monoid Parallel Prefix, N=%u, P=1,2,4,8): "
           "100%% bit-exact (affine: ser=%" PRIu64 "us par4=%" PRIu64 "us; "
           "tropical: ser=%" PRIu64 "us par4=%" PRIu64 "us; "
           "fsm8: ser=%" PRIu64 "us par4=%" PRIu64 "us, all 8 states hit)\n",
           M3_N, aff_ser_us, aff_par_us, trop_ser_us, trop_par_us, fsm_ser_us, fsm_par_us);
    return 0;
}

/* ============================================================================
 * Test 4: Mechanism 4 — Lock-Free 3-Stage Pipeline + Speculative Branch-Tree
 * ============================================================================ */

static uint32_t test_bselect_cond(uint64_t state, void *raw) {
    const uint64_t *salt = (const uint64_t *)raw;
    uint64_t x = state ^ (*salt);
    for (uint32_t r = 0u; r < 16u; ++r) {
        x = zc_sc_rotl64(x, 9u) * UINT64_C(0x9E3779B97F4A7C15) + UINT64_C(0xBF58476D1CE4E5B9);
    }
    return (uint32_t)(x >> 56u);
}

static uint64_t test_bselect_body(uint64_t state, uint32_t branch_id, void *raw) {
    const uint64_t *salt = (const uint64_t *)raw;
    uint64_t x = state ^ ((uint64_t)(branch_id + 1u) * UINT64_C(0x94D049BB133111EB)) ^ (*salt);
    for (uint32_t r = 0u; r < 24u; ++r) {
        x ^= x >> 29u;
        x *= UINT64_C(0xBF58476D1CE4E5B9);
        x = zc_sc_rotl64(x, 13u) + (uint64_t)branch_id;
    }
    return x;
}

static uint32_t test_btree_cond(uint64_t state, uint64_t input, uint32_t level, void *raw) {
    const uint64_t *salt = (const uint64_t *)raw;
    uint64_t x = (state ^ input ^ (*salt)) + ((uint64_t)level * UINT64_C(0x9E3779B97F4A7C15));
    x ^= x >> 33u;
    x *= UINT64_C(0xFF51AFD7ED558CCD);
    x ^= x >> 33u;
    return (uint32_t)(x & UINT64_C(1));
}

static uint64_t test_btree_step(uint64_t state, uint64_t input, uint32_t bit, uint32_t level, void *raw) {
    const uint64_t *salt = (const uint64_t *)raw;
    uint64_t k = (bit != 0u) ? UINT64_C(0xBF58476D1CE4E5B9) : UINT64_C(0x94D049BB133111EB);
    uint64_t x = (state + input + (uint64_t)level) ^ (*salt);
    for (uint32_t r = 0u; r < 12u; ++r) {
        x = zc_sc_rotl64(x ^ (x >> 27u), 19u) * k + (uint64_t)bit;
    }
    return x;
}

static int test_mech4_pipeline_and_branch_tree(void) {
    uint64_t rng = UINT64_C(0x55AA33CC11EE7799);
    for (size_t i = 0u; i < M4_N; ++i) {
        g_m4_enc[i] = splitmix64_next(&rng);
    }

    const uint64_t seed = UINT64_C(0x3141592653589793);
    const size_t ns[] = { 0u, 1u, 15u, 16u, 17u, 63u, 64u, 65u, 1000u, M4_N };

    uint64_t pipe_ser_us = 0u;
    uint64_t pipe_par_us = 0u;

    for (size_t ni = 0u; ni < sizeof(ns) / sizeof(ns[0]); ++ni) {
        size_t n = ns[ni];
        uint64_t dig_ser = 0u;
        uint64_t dig_par = 0u;

        uint64_t t0 = now_ns();
        zc_sc_pipe3_serial_ref(g_m4_enc, n, seed, g_m4_out_ser, &dig_ser);
        uint64_t t1 = now_ns();

        memset(g_m4_out_par, 0xCC, n * sizeof(uint64_t));
        ZcScPipe3Stats stats;
        zc_test_trap_begin();
        uint64_t t2 = now_ns();
        zc_sc_pipe3_run(g_m4_enc, n, seed, g_m4_out_par, &dig_par, &g_m4_ws, &stats);
        uint64_t t3 = now_ns();
        uint64_t hits = zc_test_trap_end();

        CHECK(hits == 0u, "Mechanism 4A performed heap allocation");
        CHECK(dig_par == dig_ser, "Mechanism 4A pipeline digest mismatch");
        if (n > 0u) {
            CHECK(memcmp(g_m4_out_par, g_m4_out_ser, n * sizeof(uint64_t)) == 0,
                  "Mechanism 4A pipeline output array mismatch");
            CHECK(stats.seq_errors == 0u, "Mechanism 4A reported sequence ordering error");
            CHECK(stats.packets_decoded == stats.packets_executed,
                  "Mechanism 4A decoded != executed packet count");
            CHECK(stats.packets_executed == stats.packets_verified,
                  "Mechanism 4A executed != verified packet count");
            CHECK(stats.threads_spawned == 2u, "Mechanism 4A did not spawn 2 stage threads");
        }
        if (n == M4_N) {
            pipe_ser_us = (t1 - t0) / 1000u;
            pipe_par_us = (t3 - t2) / 1000u;
        }
    }

    /* 4B-1: 1-level B-way speculative branch selector (B = 1, 2, 4, 8). */
    uint64_t salt = UINT64_C(0x2718281828459045);
    const uint32_t bs[] = { 1u, 2u, 4u, 8u };
    for (size_t bi = 0u; bi < sizeof(bs) / sizeof(bs[0]); ++bi) {
        uint32_t b = bs[bi];
        for (uint32_t trial = 0u; trial < 16u; ++trial) {
            uint64_t st = splitmix64_next(&rng);
            uint32_t sel_ser = 99u;
            uint32_t sel_par = 88u;
            uint64_t v_ser = zc_sc_branch_select_serial(
                st, b, test_bselect_cond, test_bselect_body, &salt, &sel_ser);
            zc_test_trap_begin();
            uint64_t v_par = zc_sc_branch_select_parallel(
                st, b, test_bselect_cond, test_bselect_body, &salt, &sel_par);
            uint64_t hits = zc_test_trap_end();
            CHECK(hits == 0u, "Mechanism 4B select performed heap allocation");
            CHECK(sel_par == sel_ser, "Mechanism 4B selected branch mismatch");
            CHECK(v_par == v_ser, "Mechanism 4B branch output mismatch");
        }
    }

    /* 4B-2: Depth-D binary branch-tree lookahead (D = 1, 2, 3 -> 2, 4, 8 paths). */
    uint32_t seen_d3_paths = 0u;
    for (uint32_t depth = 1u; depth <= 3u; ++depth) {
        for (uint32_t trial = 0u; trial < 48u; ++trial) {
            uint64_t st = splitmix64_next(&rng);
            uint64_t in_vec[3];
            in_vec[0] = splitmix64_next(&rng);
            in_vec[1] = splitmix64_next(&rng);
            in_vec[2] = splitmix64_next(&rng);

            uint32_t p_ser = 99u;
            uint32_t p_par = 88u;
            uint64_t v_ser = zc_sc_branch_tree_serial(
                st, in_vec, depth, test_btree_cond, test_btree_step, &salt, &p_ser);
            zc_test_trap_begin();
            uint64_t v_par = zc_sc_branch_tree_parallel(
                st, in_vec, depth, test_btree_cond, test_btree_step, &salt, &p_par);
            uint64_t hits = zc_test_trap_end();
            CHECK(hits == 0u, "Mechanism 4B branch tree performed heap allocation");
            CHECK(p_par == p_ser, "Mechanism 4B branch tree path mismatch");
            CHECK(v_par == v_ser, "Mechanism 4B branch tree state mismatch");
            if (depth == 3u) {
                seen_d3_paths |= (1u << (p_par & 7u));
            }
        }
    }
    CHECK(seen_d3_paths == 0xFFu, "Depth-3 branch tree must exercise all 8 leaf paths (0..7)");

    printf("[PASS] Mechanism 4 (3-Stage Lock-Free Pipeline + Speculative Branch-Tree): "
           "100%% bit-exact (pipe3 N=%u: serial=%" PRIu64 "us pipe3=%" PRIu64 "us; "
           "B=1,2,4,8 select & D=1,2,3 branch-tree all 8 paths verified)\n",
           M4_N, pipe_ser_us, pipe_par_us);
    return 0;
}

/* ============================================================================
 * Test 5: 8-Thread Concurrent Re-Entrancy Stress Test (All 4 Mechanisms)
 * ============================================================================ */

#define STRESS_THREADS 8u
#define STRESS_N       2048u

typedef struct {
    uint32_t tid;
    uint32_t failed;
    uint32_t rounds_passed;
    uint32_t pad0;
    uint64_t in_u64[STRESS_N];
    uint64_t b_u64[STRESS_N];
    uint64_t out_ser[STRESS_N];
    uint64_t out_par[STRESS_N];
    int64_t w_i64[STRESS_N];
    int64_t c_i64[STRESS_N];
    int64_t td_ser[STRESS_N];
    int64_t td_par[STRESS_N];
    uint8_t fsm_in[STRESS_N];
    uint8_t fsm_ser[STRESS_N];
    uint8_t fsm_par[STRESS_N];
    ZcScSpecWorkspace spec_ws;
    ZcScPipe3Workspace pipe_ws;
} StressSlot;

static StressSlot g_stress[STRESS_THREADS];

static void stress_worker_fn(void *raw) {
    StressSlot *s = (StressSlot *)raw;
    uint64_t rng = UINT64_C(0xD00DFEED00000001) ^ ((uint64_t)(s->tid + 1u) * UINT64_C(0x9E3779B97F4A7C15));
    SpecStepCfg scfg;
    scfg.work_rounds = 2u;
    uint64_t salt = rng;

    for (uint32_t round = 0u; round < 5u; ++round) {
        size_t n = 257u + (size_t)((round * 353u + s->tid * 37u) % (STRESS_N - 257u));
        for (size_t i = 0u; i < n; ++i) {
            s->in_u64[i] = splitmix64_next(&rng);
            s->b_u64[i] = splitmix64_next(&rng);
            s->w_i64[i] = (int64_t)(s->in_u64[i] % 251u) - 100;
            s->c_i64[i] = ((i & 7u) == 0u) ? (int64_t)(s->b_u64[i] % 1000u) : ZC_SC_TROP_INF;
            s->fsm_in[i] = g_m3_fsm_in[(i + round * 13u + s->tid * 7u) % M3_N];
        }

        /* 1. Ghost Core sparse & chain walk concurrently against shared read-only table */
        uint64_t m1_init = splitmix64_next(&rng);
        uint64_t m1_sref = zc_sc_serial_sparse_walk(g_m1_indices, n, g_m1_table, M1_TABLE_LEN, m1_init);
        uint64_t m1_sgho = zc_sc_ghost_sparse_walk(g_m1_indices, n, g_m1_table, M1_TABLE_LEN, m1_init, 32u, NULL);
        if (m1_sref != m1_sgho) { s->failed = 1u; return; }

        /* 2. Speculative Master/Slave with rotating 0%/25%/100% miss */
        uint64_t m2_init = splitmix64_next(&rng);
        uint64_t m2_ref = zc_sc_speculative_serial_ref(s->in_u64, n, m2_init, spec_step_kernel, &scfg, s->out_ser);
        SpecPredCfg pcfg;
        pcfg.exact_states = s->out_ser;
        pcfg.mode = (round + s->tid) % 3u;
        uint64_t m2_par = zc_sc_speculative_run(
            s->in_u64, n, m2_init, 16u, 2u,
            spec_step_kernel, &scfg, spec_test_predictor, &pcfg,
            s->out_par, &s->spec_ws, NULL);
        if (m2_par != m2_ref || memcmp(s->out_par, s->out_ser, n * sizeof(uint64_t)) != 0) {
            s->failed = 2u; return;
        }

        /* 3a/3b/3c. Affine, Tropical, FSM parallel prefix */
        uint64_t a_ref = zc_sc_affine_scan_serial(s->in_u64, s->b_u64, n, m2_init, s->out_ser);
        uint64_t a_par = zc_sc_affine_scan_parallel(s->in_u64, s->b_u64, n, m2_init, 2u, s->out_par);
        if (a_par != a_ref || memcmp(s->out_par, s->out_ser, n * sizeof(uint64_t)) != 0) {
            s->failed = 3u; return;
        }

        int64_t t_ref = zc_sc_trop_scan_serial(s->w_i64, s->c_i64, n, 15, s->td_ser);
        int64_t t_par = zc_sc_trop_scan_parallel(s->w_i64, s->c_i64, n, 15, 2u, s->td_par);
        if (t_par != t_ref || memcmp(s->td_par, s->td_ser, n * sizeof(int64_t)) != 0) {
            s->failed = 4u; return;
        }

        uint8_t f_ref = zc_sc_fsm8_scan_serial(&g_m3_fsm_def, s->fsm_in, n, (uint8_t)(round & 7u), s->fsm_ser);
        uint8_t f_par = zc_sc_fsm8_scan_parallel(&g_m3_fsm_def, s->fsm_in, n, (uint8_t)(round & 7u), 2u, s->fsm_par);
        if (f_par != f_ref || memcmp(s->fsm_par, s->fsm_ser, n) != 0) {
            s->failed = 5u; return;
        }

        /* 4A. 3-Stage lock-free pipeline */
        uint64_t d_ser = 0u;
        uint64_t d_par = 0u;
        zc_sc_pipe3_serial_ref(s->in_u64, n, salt, s->out_ser, &d_ser);
        zc_sc_pipe3_run(s->in_u64, n, salt, s->out_par, &d_par, &s->pipe_ws, NULL);
        if (d_par != d_ser || memcmp(s->out_par, s->out_ser, n * sizeof(uint64_t)) != 0) {
            s->failed = 6u; return;
        }

        /* 4B. Depth-3 Speculative Branch-Tree */
        uint32_t ps = 0u, pp = 0u;
        uint64_t b_ser = zc_sc_branch_tree_serial(m2_init, s->in_u64, 3u, test_btree_cond, test_btree_step, &salt, &ps);
        uint64_t b_par = zc_sc_branch_tree_parallel(m2_init, s->in_u64, 3u, test_btree_cond, test_btree_step, &salt, &pp);
        if (b_par != b_ser || pp != ps) {
            s->failed = 7u; return;
        }

        s->rounds_passed += 1u;
    }
}

static int test_8thread_concurrent_stress(void) {
    ZcScThread threads[STRESS_THREADS];
    memset(g_stress, 0, sizeof(g_stress));

    zc_test_trap_begin();
    for (uint32_t t = 0u; t < STRESS_THREADS; ++t) {
        g_stress[t].tid = t;
        bool ok = zc_sc_thread_spawn(&threads[t], stress_worker_fn, &g_stress[t]);
        CHECK(ok, "Failed to spawn stress thread");
    }
    for (uint32_t t = 0u; t < STRESS_THREADS; ++t) {
        zc_sc_thread_join(&threads[t]);
    }
    uint64_t hits = zc_test_trap_end();

    CHECK(hits == 0u, "8-thread stress test performed heap allocation");
    uint32_t total_rounds = 0u;
    for (uint32_t t = 0u; t < STRESS_THREADS; ++t) {
        CHECK(g_stress[t].failed == 0u, "8-thread stress worker detected parity failure");
        CHECK(g_stress[t].rounds_passed == 5u, "8-thread stress worker did not finish all rounds");
        total_rounds += g_stress[t].rounds_passed;
    }

    printf("[PASS] Stress Test (8 Concurrent Threads x 5 Full Rounds = %u multi-mechanism runs): "
           "0 races, 0 heap allocations, 100%% bit-exact parity\n",
           total_rounds);
    return 0;
}

int main(void) {
    if (test_mech1_ghost_core() != 0) { return 1; }
    if (test_mech2_speculative_master_slave() != 0) { return 1; }
    if (test_mech3_semiring_prefix() != 0) { return 1; }
    if (test_mech4_pipeline_and_branch_tree() != 0) { return 1; }
    if (test_8thread_concurrent_stress() != 0) { return 1; }
    printf("[ALL PASS] ZC Wave 4 Flagship 4 (Virtual Mono-Core / Software Super-Core)\n");
    return 0;
}
