/*
 * test_hetero_mda.c — Unit Tests & Honest Wall-Clock Benchmarks for `zc_hetero_mda.h`
 *
 * Strictly ISO C11:
 *   - ZERO dynamic heap allocation (static BSS buffers only, no <stdlib.h>)
 *   - Pure integer scheduling/gate verification (zero floating-point decisions)
 *   - Dual-layered honest benchmarking:
 *       (A) 100% real host ARM64 NEON/scalar multi-threaded execution
 *           (lock-free double-ended work-stealing + sparse cull/compact vs warps)
 *       (B) Calibrated asymmetric GPU launch-latency models (UMA 8 us vs PCIe 25 us)
 *           demonstrating exact closed-form alpha* crossover.
 */

#include "zc_hetero_mda.h"

#include <assert.h>
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <time.h>

#ifdef _WIN32
#  ifndef WIN32_LEAN_AND_MEAN
#    define WIN32_LEAN_AND_MEAN
#  endif
#  include <windows.h>
typedef HANDLE ZcTestThread;
#else
#  include <pthread.h>
typedef pthread_t ZcTestThread;
#endif

/* =========================================================================
 * Timing & Deterministic PRNG Helpers
 * ========================================================================= */

static inline uint64_t now_ns(void) {
    struct timespec ts;
    (void)timespec_get(&ts, TIME_UTC);
    return (uint64_t)ts.tv_sec * UINT64_C(1000000000) + (uint64_t)ts.tv_nsec;
}

static inline uint64_t splitmix64_next(uint64_t *state) {
    uint64_t z = (*state += UINT64_C(0x9E3779B97F4A7C15));
    z = (z ^ (z >> 30)) * UINT64_C(0xBF58476D1CE4E5B9);
    z = (z ^ (z >> 27)) * UINT64_C(0x94D049BB133111EB);
    return z ^ (z >> 31);
}

static void print_ratio_x100(uint64_t num, uint64_t den) {
    if (den == 0u) {
        printf("inf");
        return;
    }
    uint64_t q100 = (num * UINT64_C(100)) / den;
    printf("%" PRIu64 ".%02" PRIu64 "x", q100 / 100u, q100 % 100u);
}

/* =========================================================================
 * Static BSS Buffers (Zero dynamic heap allocation)
 * ========================================================================= */

#define TORTURE_TILES    4096u
#define TORTURE_ROUNDS   32u
#define BENCH_SFR_TILES  2048u
#define BENCH_SIMP_TILES 4096u

static ZcMdaTileDesc g_tiles_sfr[BENCH_SFR_TILES];
static uint32_t g_out_sfr_ref[BENCH_SFR_TILES * ZC_MDA_TILE_LANES];
static uint32_t g_out_sfr_cur[BENCH_SFR_TILES * ZC_MDA_TILE_LANES];

static ZcMdaTileDesc g_tiles_sparse[BENCH_SIMP_TILES];
static ZcMdaTileDesc g_tiles_dense[BENCH_SIMP_TILES];
static uint32_t g_out_raw[BENCH_SIMP_TILES * ZC_MDA_TILE_LANES];
static uint32_t g_out_opt[BENCH_SIMP_TILES * ZC_MDA_TILE_LANES];
static uint32_t g_bucket_mem[ZC_MDA_MAT_COUNT][BENCH_SIMP_TILES];

static ZcMdaAtomicU64 g_exec_counts[TORTURE_TILES];
static ZcMdaDeqRing g_torture_deq;
static ZcMdaTimelineFence g_torture_fence;

/* Sovereign MDA v2 static BSS buffers (zero heap allocation) */
#define BENCH_MORTON_W     64u
#define BENCH_MORTON_H     32u
#define BENCH_MORTON_TILES (BENCH_MORTON_W * BENCH_MORTON_H)
#define BENCH_DELTA_COUNT  205u /* ~5% of 4096 tiles */
#define BENCH_STAB_FRAMES  256u
#define BENCH_MAX_DELTAS   512u

static uint32_t g_v2_params_a[ZC_MDA_MAT_COUNT][BENCH_SIMP_TILES * ZC_MDA_TILE_LANES];
static uint32_t g_v2_tile_ids_a[ZC_MDA_MAT_COUNT][BENCH_SIMP_TILES];
static uint8_t  g_v2_loc_fiber_a[BENCH_SIMP_TILES];
static uint32_t g_v2_loc_slot_a[BENCH_SIMP_TILES];

static uint32_t g_v2_params_b[ZC_MDA_MAT_COUNT][BENCH_SIMP_TILES * ZC_MDA_TILE_LANES];
static uint32_t g_v2_tile_ids_b[ZC_MDA_MAT_COUNT][BENCH_SIMP_TILES];
static uint8_t  g_v2_loc_fiber_b[BENCH_SIMP_TILES];
static uint32_t g_v2_loc_slot_b[BENCH_SIMP_TILES];

static uint32_t g_v2_fiber_out_a[ZC_MDA_MAT_COUNT][BENCH_SIMP_TILES * ZC_MDA_TILE_LANES];
static uint32_t g_v2_fiber_out_b[ZC_MDA_MAT_COUNT][BENCH_SIMP_TILES * ZC_MDA_TILE_LANES];
static ZcMdaTileDesc g_tiles_mut[BENCH_SIMP_TILES];
static ZcMdaTileDesc g_tiles_bench_sparse[BENCH_SIMP_TILES];
static uint32_t g_v2_delta_params[BENCH_MAX_DELTAS][ZC_MDA_TILE_LANES];
static ZcMdaTileDelta g_v2_deltas[BENCH_MAX_DELTAS];
static uint32_t g_out_v2_inc[BENCH_SIMP_TILES * ZC_MDA_TILE_LANES];
static uint32_t g_out_v2_bulk[BENCH_SIMP_TILES * ZC_MDA_TILE_LANES];

/* Bench 3 skewed Morton buffers (disjoint GPU & CPU output surfaces) */
static ZcMdaTileDesc g_tiles_skew[BENCH_MORTON_TILES];
static uint32_t g_skew_weights[BENCH_MORTON_TILES];
static uint32_t g_morton_order[BENCH_MORTON_TILES];
static uint32_t g_morton_codes[BENCH_MORTON_TILES];
static uint32_t g_morton_costs[BENCH_MORTON_TILES];
static uint64_t g_morton_prefix[BENCH_MORTON_TILES + 1u];
static uint32_t g_skew_out_ref[BENCH_MORTON_TILES * ZC_MDA_TILE_LANES];
static uint32_t g_skew_out_gpu[BENCH_MORTON_TILES * ZC_MDA_TILE_LANES];
static uint32_t g_skew_out_cpu[BENCH_MORTON_TILES * ZC_MDA_TILE_LANES];
static uint32_t g_skew_out_verify[BENCH_MORTON_TILES * ZC_MDA_TILE_LANES];

/* Bench 4 stability timing arrays */
static uint64_t g_stab_v1_ns[BENCH_STAB_FRAMES];
static uint64_t g_stab_v2_ns[BENCH_STAB_FRAMES];
static uint64_t g_stab_sort[BENCH_STAB_FRAMES];

/* =========================================================================
 * Portable Thread Wrappers
 * ========================================================================= */

#ifdef _WIN32
typedef DWORD(WINAPI *ZcTestThreadFn)(LPVOID);
static int zc_test_thread_spawn(ZcTestThread *t, ZcTestThreadFn fn, void *arg) {
    *t = CreateThread(NULL, 0, fn, arg, 0, NULL);
    return (*t != NULL) ? 0 : -1;
}
static void zc_test_thread_join(ZcTestThread t) {
    WaitForSingleObject(t, INFINITE);
    CloseHandle(t);
}
#define ZC_THREAD_RET DWORD WINAPI
#define ZC_THREAD_ARG LPVOID
#define ZC_THREAD_DONE return 0u
#else
typedef void *(*ZcTestThreadFn)(void *);
static int zc_test_thread_spawn(ZcTestThread *t, ZcTestThreadFn fn, void *arg) {
    return pthread_create(t, NULL, fn, arg);
}
static void zc_test_thread_join(ZcTestThread t) {
    (void)pthread_join(t, NULL);
}
#define ZC_THREAD_RET void *
#define ZC_THREAD_ARG void *
#define ZC_THREAD_DONE return NULL
#endif

static void init_tile_dataset(ZcMdaTileDesc *tiles, uint32_t count, bool sparse, uint64_t seed) {
    uint64_t rng = seed;
    for (uint32_t i = 0u; i < count; ++i) {
        uint64_t r = splitmix64_next(&rng);
        if (sparse) {
            /* ~85% empty bricks (sdf_bound > 100), ~15% active across 4 materials */
            bool is_active = ((r % 100u) < 15u);
            tiles[i].sdf_bound = is_active ? (int32_t)(r % 90u) : (int32_t)(200u + (r % 500u));
            tiles[i].material_id = (uint8_t)((r >> 8) & 3u);
        } else {
            /* 100% active, uniform material 0 (dense coherent workload) */
            tiles[i].sdf_bound = (int32_t)(r % 50u);
            tiles[i].material_id = 0u;
        }
        tiles[i].pad[0] = 0u;
        tiles[i].pad[1] = 0u;
        tiles[i].pad[2] = 0u;
        for (uint32_t l = 0u; l < ZC_MDA_TILE_LANES; ++l) {
            tiles[i].params[l] = (uint32_t)(splitmix64_next(&rng) & UINT32_C(0xFFFFFFFF));
        }
    }
}

/* =========================================================================
 * Unit Test 1: SFR Disjointness, Rebalance EMA & Exact Minimax Alpha*
 * ========================================================================= */

static void test_sfr_and_alpha(void) {
    static const uint32_t heights[4] = {1u, 17u, 1080u, 2160u};
    for (size_t i = 0u; i < 4u; ++i) {
        ZcMdaSfrSplit sp;
        zc_mda_sfr_init(&sp, 1920u, heights[i], 200u);
        assert(zc_mda_sfr_is_disjoint(&sp));
        assert(sp.y_split <= heights[i]);
    }

    /* Adaptive EMA converges toward balanced split when GPU takes 2x longer. */
    ZcMdaSfrSplit dyn;
    zc_mda_sfr_init(&dyn, 1920u, 1000u, 200u);
    assert(dyn.y_split == 800u);
    for (int step = 0; step < 32; ++step) {
        uint64_t g_ns = (uint64_t)dyn.y_split * 20u;
        uint64_t c_ns = (uint64_t)(dyn.height - dyn.y_split) * 80u;
        zc_mda_sfr_rebalance(&dyn, g_ns, c_ns, 64u);
        assert(zc_mda_sfr_is_disjoint(&dyn));
    }
    /* At equilibrium 20*y = 80*(1000-y) => y = 800. */
    assert(dyn.y_split == 800u);

    /* Shift when GPU suddenly becomes 2x slower (40*y = 80*(1000-y) => y = 666). */
    for (int step = 0; step < 32; ++step) {
        uint64_t g_ns = (uint64_t)dyn.y_split * 40u;
        uint64_t c_ns = (uint64_t)(dyn.height - dyn.y_split) * 80u;
        zc_mda_sfr_rebalance(&dyn, g_ns, c_ns, 64u);
        assert(zc_mda_sfr_is_disjoint(&dyn));
    }
    assert(dyn.y_split >= 660u && dyn.y_split <= 672u);

    /* Brute-force verification of exact integer minimax alpha* solver. */
    struct Case {
        uint64_t n, cc, cg, launch;
    } cases[] = {
        {1u, 1000u, 250u, 8000u},
        {8u, 1000u, 250u, 8000u},
        {32u, 1000u, 250u, 25000u},
        {32u, 1000u, 250u, 8000u},
        {256u, 1000u, 250u, 25000u},
        {2048u, 1000u, 250u, 8000u},
        {2048u, 1000u, 250u, 25000u},
        {500u, 333u, 111u, 17777u},
        {100u, 100u, 100u, 0u},
        {100u, 100u, 0u, 5000u},
        {100u, 0u, 100u, 5000u},
    };
    for (size_t ci = 0u; ci < sizeof(cases) / sizeof(cases[0]); ++ci) {
        uint64_t n = cases[ci].n;
        uint64_t cc = cases[ci].cc;
        uint64_t cg = cases[ci].cg;
        uint64_t lg = cases[ci].launch;
        uint64_t k_opt = zc_mda_optimal_cpu_tiles(n, cc, cg, lg);
        uint64_t t_opt = zc_mda_sfr_time_ns(n, cc, cg, lg, k_opt);
        uint64_t best_bf = UINT64_MAX;
        for (uint64_t k = 0u; k <= n; ++k) {
            uint64_t tk = zc_mda_sfr_time_ns(n, cc, cg, lg, k);
            if (tk < best_bf) {
                best_bf = tk;
            }
        }
        assert(t_opt == best_bf);
    }

    /* Small N strictly prefers 100% CPU when N * c_cpu <= launch_ns. */
    assert(zc_mda_optimal_cpu_tiles(8u, 1000u, 250u, 8000u) == 8u);
    assert(zc_mda_compute_alpha_permille(8u, 1000u, 250u, 8000u) == 1000u);
    assert(zc_mda_optimal_cpu_tiles(24u, 1000u, 250u, 25000u) == 24u);
    /* Large N with r_G = 4 * r_C approaches ~20% CPU / ~80% GPU. */
    uint32_t pm_large = zc_mda_compute_alpha_permille(2048u, 1000u, 250u, 8000u);
    assert(pm_large >= 198u && pm_large <= 205u);
    printf("[PASS] test_sfr_and_alpha (minimax exact + EMA converged to y=%u)\n", dyn.y_split);
}

/* =========================================================================
 * Unit Test 2: Concurrent Double-Ended Stealing Torture + Timeline Fence
 * ========================================================================= */

typedef struct TortureWorkerArgs {
    bool is_front;
    uint32_t batch;
    uint64_t fence_target;
    uint32_t stolen;
} TortureWorkerArgs;

static ZC_THREAD_RET torture_worker(ZC_THREAD_ARG raw) {
    TortureWorkerArgs *a = (TortureWorkerArgs *)raw;
    uint32_t lo = 0u, hi = 0u;
    a->stolen = 0u;
    for (;;) {
        bool ok = a->is_front
                      ? zc_mda_deq_steal_front(&g_torture_deq, a->batch, &lo, &hi)
                      : zc_mda_deq_steal_back(&g_torture_deq, a->batch, &lo, &hi);
        if (!ok) {
            break;
        }
        assert(lo < hi && hi <= TORTURE_TILES);
        for (uint32_t i = lo; i < hi; ++i) {
            uint64_t cur = zc_mda_atomic_load(&g_exec_counts[i]);
            while (!zc_mda_atomic_cas(&g_exec_counts[i], &cur, cur + 1u)) {
                zc_mda_cpu_relax();
            }
            a->stolen++;
        }
    }
    (void)zc_mda_fence_signal(&g_torture_fence, a->fence_target);
    ZC_THREAD_DONE;
}

static void test_deq_torture_and_fence(void) {
    zc_mda_fence_init(&g_torture_fence, 0u);
    for (uint32_t round = 1u; round <= TORTURE_ROUNDS; ++round) {
        for (uint32_t i = 0u; i < TORTURE_TILES; ++i) {
            zc_mda_atomic_init(&g_exec_counts[i], 0u);
        }
        zc_mda_deq_init(&g_torture_deq, TORTURE_TILES);

        TortureWorkerArgs args[4] = {
            {true, 32u, (uint64_t)round, 0u},
            {true, 17u, (uint64_t)round, 0u},
            {false, 5u, (uint64_t)round, 0u},
            {false, 1u, (uint64_t)round, 0u},
        };
        ZcTestThread th[4];
        for (int t = 0; t < 4; ++t) {
            assert(zc_test_thread_spawn(&th[t], torture_worker, &args[t]) == 0);
        }
        zc_mda_fence_wait_spin(&g_torture_fence, (uint64_t)round);
        for (int t = 0; t < 4; ++t) {
            zc_test_thread_join(th[t]);
        }
        assert(zc_mda_deq_remaining(&g_torture_deq) == 0u);
        assert(zc_mda_fence_completed(&g_torture_fence) >= (uint64_t)round);

        uint32_t sum_stolen = 0u;
        for (int t = 0; t < 4; ++t) {
            sum_stolen += args[t].stolen;
        }
        assert(sum_stolen == TORTURE_TILES);
        for (uint32_t i = 0u; i < TORTURE_TILES; ++i) {
            assert(zc_mda_atomic_load(&g_exec_counts[i]) == 1u);
        }
    }
    /* Monotonicity: signalling lower target must never regress fence. */
    assert(zc_mda_fence_signal(&g_torture_fence, 1u) == (uint64_t)TORTURE_ROUNDS);
    printf("[PASS] test_deq_torture_and_fence (%u rounds x %u tiles, 0 drops, 0 dups)\n",
           TORTURE_ROUNDS, TORTURE_TILES);
}

/* =========================================================================
 * Unit Test 3: Crossover Gate Logic & Bit-Exact Kernel Parity
 * ========================================================================= */

static void test_gate_and_kernel_parity(void) {
    /* Single-shot vs pipelined positive/negative controls */
    assert(zc_mda_eval_simplifier_gate(200u, 300u, 600u, false) == ZC_MDA_USE_SIMPLIFIER);
    assert(zc_mda_eval_simplifier_gate(400u, 300u, 600u, false) == ZC_MDA_BYPASS_DIRECT);
    assert(zc_mda_eval_simplifier_gate(400u, 300u, 600u, true) == ZC_MDA_USE_SIMPLIFIER);
    assert(zc_mda_eval_simplifier_gate(650u, 300u, 600u, true) == ZC_MDA_BYPASS_DIRECT);
    /* Overflow boundary check */
    assert(zc_mda_eval_simplifier_gate(UINT64_MAX - 5u, 10u, UINT64_MAX, false) == ZC_MDA_BYPASS_DIRECT);

    /* Online adaptive gate opens on sparse and closes on dense */
    ZcMdaAdaptiveGate g;
    bool is_probe = false;
    zc_mda_gate_init(&g, false, 64u, 980u);
    assert(zc_mda_gate_decide(&g, &is_probe) == ZC_MDA_BYPASS_DIRECT && is_probe);
    zc_mda_gate_record_raw(&g, 1000u);
    assert(zc_mda_gate_decide(&g, &is_probe) == ZC_MDA_USE_SIMPLIFIER && is_probe);
    zc_mda_gate_record_opt(&g, 100u, 250u);
    assert(zc_mda_gate_decide(&g, &is_probe) == ZC_MDA_USE_SIMPLIFIER && !is_probe);

    /* Now switch to dense workload where opt + prep > raw -> closes automatically. */
    for (int i = 0; i < 16; ++i) {
        zc_mda_gate_record_opt(&g, 120u, 1050u);
    }
    assert(zc_mda_gate_decide(&g, &is_probe) == ZC_MDA_BYPASS_DIRECT);

    /* NEON vs scalar exact bit parity for all 4 materials */
    uint32_t in_lanes[ZC_MDA_TILE_LANES];
    uint32_t out_s[ZC_MDA_TILE_LANES];
    uint32_t out_v[ZC_MDA_TILE_LANES];
    for (uint32_t i = 0u; i < ZC_MDA_TILE_LANES; ++i) {
        in_lanes[i] = UINT32_C(0x13579BDF) ^ (i * UINT32_C(0x10203041));
    }
    for (uint8_t m = 0u; m < ZC_MDA_MAT_COUNT; ++m) {
        zc_mda_shade_tile_scalar(m, in_lanes, out_s);
        zc_mda_shade_tile_branchless_mat(m, in_lanes, out_v);
        assert(memcmp(out_s, out_v, sizeof(out_s)) == 0);
    }

    /* Raw warp shader vs CPU cull+compact+specialist exact bit parity */
    init_tile_dataset(g_tiles_sparse, BENCH_SIMP_TILES, true, UINT64_C(0xA1B2C3D4E5F60718));
    init_tile_dataset(g_tiles_dense, BENCH_SIMP_TILES, false, UINT64_C(0x0F1E2D3C4B5A6978));

    uint32_t *buckets[ZC_MDA_MAT_COUNT] = {
        g_bucket_mem[0], g_bucket_mem[1], g_bucket_mem[2], g_bucket_mem[3]
    };

    zc_mda_specialist_raw_warps(g_tiles_sparse, BENCH_SIMP_TILES, 100, g_out_raw);
    ZcMdaCompactResult cs = zc_mda_cpu_cull_and_compact(
        g_tiles_sparse, BENCH_SIMP_TILES, 100, buckets, g_out_opt);
    zc_mda_specialist_compacted(g_tiles_sparse, buckets, &cs, g_out_opt);
    assert(memcmp(g_out_raw, g_out_opt, sizeof(g_out_raw)) == 0);

    zc_mda_specialist_raw_warps(g_tiles_dense, BENCH_SIMP_TILES, 100, g_out_raw);
    ZcMdaCompactResult cd = zc_mda_cpu_cull_and_compact(
        g_tiles_dense, BENCH_SIMP_TILES, 100, buckets, g_out_opt);
    zc_mda_specialist_compacted(g_tiles_dense, buckets, &cd, g_out_opt);
    assert(memcmp(g_out_raw, g_out_opt, sizeof(g_out_raw)) == 0);

    printf("[PASS] test_gate_and_kernel_parity (NEON==scalar, sparse rho=%u/1000, dense rho=%u/1000)\n",
           cs.rho_permille, cd.rho_permille);
}

/* =========================================================================
 * Benchmark 1A: Real Multi-Core Asymmetric Work-Stealing (`ZcMdaDeqRing`)
 *   100% real ARM64 NEON/scalar compute, ZERO synthetic sleeps.
 *   Models a 4-thread "Fast Adapter" (front) + 1-thread "CPU Wide-Wave" (back).
 * ========================================================================= */

static ZcMdaDeqRing g_bench_deq;
static ZcMdaAtomicU64 g_bench_front_tiles;
static ZcMdaAtomicU64 g_bench_back_tiles;

typedef struct SfrWorkerArgs {
    uint32_t mode;       /* 0 = static range, 1 = steal_front, 2 = steal_back */
    uint32_t lo;
    uint32_t hi;
    uint32_t batch;
    uint32_t done;
    uint32_t *out_buf;
} SfrWorkerArgs;

static void shade_range(uint32_t lo, uint32_t hi, uint32_t *out_buf) {
    for (uint32_t i = lo; i < hi; ++i) {
        const ZcMdaTileDesc *t = &g_tiles_sfr[i];
        zc_mda_shade_tile_branchless_mat(
            t->material_id, t->params, &out_buf[(size_t)i * ZC_MDA_TILE_LANES]);
    }
}

static ZC_THREAD_RET sfr_worker(ZC_THREAD_ARG raw) {
    SfrWorkerArgs *a = (SfrWorkerArgs *)raw;
    a->done = 0u;
    if (a->mode == 0u) {
        shade_range(a->lo, a->hi, a->out_buf);
        a->done = a->hi - a->lo;
    } else {
        uint32_t lo = 0u, hi = 0u;
        for (;;) {
            bool ok = (a->mode == 1u)
                          ? zc_mda_deq_steal_front(&g_bench_deq, a->batch, &lo, &hi)
                          : zc_mda_deq_steal_back(&g_bench_deq, a->batch, &lo, &hi);
            if (!ok) {
                break;
            }
            shade_range(lo, hi, a->out_buf);
            a->done += (hi - lo);
        }
    }
    ZC_THREAD_DONE;
}

static void run_bench_1a_real_stealing(void) {
    init_tile_dataset(g_tiles_sfr, BENCH_SFR_TILES, false, UINT64_C(0x5152535455565758));
    /* Give mixed materials so each tile has realistic work. */
    for (uint32_t i = 0u; i < BENCH_SFR_TILES; ++i) {
        g_tiles_sfr[i].material_id = (uint8_t)(i & 3u);
    }

    const int REPS = 25;

    /* Baseline 1: Single-thread CPU-only */
    uint64_t t_cpu1_best = UINT64_MAX;
    for (int r = 0; r < REPS; ++r) {
        uint64_t t0 = now_ns();
        shade_range(0u, BENCH_SFR_TILES, g_out_sfr_ref);
        uint64_t dt = now_ns() - t0;
        if (dt < t_cpu1_best) t_cpu1_best = dt;
    }

    /* Baseline 2: 4-thread Fast-Adapter-only (static equal split) */
    uint64_t t_fast4_best = UINT64_MAX;
    for (int r = 0; r < REPS; ++r) {
        SfrWorkerArgs args[4];
        ZcTestThread th[4];
        uint32_t chunk = BENCH_SFR_TILES / 4u;
        uint64_t t0 = now_ns();
        for (int i = 0; i < 4; ++i) {
            args[i].mode = 0u;
            args[i].lo = (uint32_t)i * chunk;
            args[i].hi = (i == 3) ? BENCH_SFR_TILES : (uint32_t)(i + 1) * chunk;
            args[i].out_buf = g_out_sfr_cur;
            assert(zc_test_thread_spawn(&th[i], sfr_worker, &args[i]) == 0);
        }
        for (int i = 0; i < 4; ++i) zc_test_thread_join(th[i]);
        uint64_t dt = now_ns() - t0;
        if (dt < t_fast4_best) t_fast4_best = dt;
    }
    assert(memcmp(g_out_sfr_ref, g_out_sfr_cur, sizeof(g_out_sfr_ref)) == 0);

    /* Strategy 3: Static 80/20 SFR (4-thread front owns [0..1638), 1-thread back owns [1638..2048)) */
    uint64_t t_stat_best = UINT64_MAX;
    uint32_t split_80 = (BENCH_SFR_TILES * 80u) / 100u;
    for (int r = 0; r < REPS; ++r) {
        SfrWorkerArgs args[5];
        ZcTestThread th[5];
        uint32_t fchunk = split_80 / 4u;
        uint64_t t0 = now_ns();
        for (int i = 0; i < 4; ++i) {
            args[i].mode = 0u;
            args[i].lo = (uint32_t)i * fchunk;
            args[i].hi = (i == 3) ? split_80 : (uint32_t)(i + 1) * fchunk;
            args[i].out_buf = g_out_sfr_cur;
            assert(zc_test_thread_spawn(&th[i], sfr_worker, &args[i]) == 0);
        }
        args[4].mode = 0u;
        args[4].lo = split_80;
        args[4].hi = BENCH_SFR_TILES;
        args[4].out_buf = g_out_sfr_cur;
        assert(zc_test_thread_spawn(&th[4], sfr_worker, &args[4]) == 0);
        for (int i = 0; i < 5; ++i) zc_test_thread_join(th[i]);
        uint64_t dt = now_ns() - t0;
        if (dt < t_stat_best) t_stat_best = dt;
    }
    assert(memcmp(g_out_sfr_ref, g_out_sfr_cur, sizeof(g_out_sfr_ref)) == 0);

    /* Strategy 4: Dynamic Lock-Free Double-Ended Stealing (`ZcMdaDeqRing`) */
    uint64_t t_dyn_best = UINT64_MAX;
    uint32_t best_front = 0u, best_back = 0u;
    for (int r = 0; r < REPS; ++r) {
        zc_mda_deq_init(&g_bench_deq, BENCH_SFR_TILES);
        SfrWorkerArgs args[5];
        ZcTestThread th[5];
        uint64_t t0 = now_ns();
        for (int i = 0; i < 4; ++i) {
            args[i].mode = 1u; /* front coarse batches */
            args[i].batch = 64u;
            args[i].out_buf = g_out_sfr_cur;
            assert(zc_test_thread_spawn(&th[i], sfr_worker, &args[i]) == 0);
        }
        args[4].mode = 2u; /* back fine batches */
        args[4].batch = 8u;
        args[4].out_buf = g_out_sfr_cur;
        assert(zc_test_thread_spawn(&th[4], sfr_worker, &args[4]) == 0);
        for (int i = 0; i < 5; ++i) zc_test_thread_join(th[i]);
        uint64_t dt = now_ns() - t0;
        if (dt < t_dyn_best) {
            t_dyn_best = dt;
            best_front = args[0].done + args[1].done + args[2].done + args[3].done;
            best_back = args[4].done;
        }
    }
    assert(best_front + best_back == BENCH_SFR_TILES);
    assert(memcmp(g_out_sfr_ref, g_out_sfr_cur, sizeof(g_out_sfr_ref)) == 0);
    zc_mda_atomic_init(&g_bench_front_tiles, best_front);
    zc_mda_atomic_init(&g_bench_back_tiles, best_back);

    printf("\n=== BENCH 1A: REAL HOST ARM64 MULTI-CORE WORK-STEALING (%u tiles, best-of-%d) ===\n",
           BENCH_SFR_TILES, REPS);
    printf("Note: 100%% real NEON/scalar compute + real OS threads (no sleep/sim).\n");
    printf("  1-thread CPU-only          : %7" PRIu64 " us (1.00x baseline)\n", t_cpu1_best / 1000u);
    printf("  4-thread Fast-Adapter-only : %7" PRIu64 " us (", t_fast4_best / 1000u);
    print_ratio_x100(t_cpu1_best, t_fast4_best);
    printf(" vs 1T)\n");
    printf("  Static 80/20 SFR (4F+1B)   : %7" PRIu64 " us (", t_stat_best / 1000u);
    print_ratio_x100(t_cpu1_best, t_stat_best);
    printf(" vs 1T, ");
    print_ratio_x100(t_fast4_best, t_stat_best);
    printf(" vs 4T)\n");
    printf("  Dynamic ZcMdaDeqRing (4F+1B): %6" PRIu64 " us (", t_dyn_best / 1000u);
    print_ratio_x100(t_cpu1_best, t_dyn_best);
    printf(" vs 1T, ");
    print_ratio_x100(t_fast4_best, t_dyn_best);
    printf(" vs 4T) [front=%u / back=%u tiles]\n", best_front, best_back);

    /* Calibrated launch-latency model using measured real 1T per-tile CPU cost. */
    uint64_t c_cpu_ns = (t_cpu1_best > 0u) ? (t_cpu1_best / BENCH_SFR_TILES) : 100u;
    if (c_cpu_ns == 0u) c_cpu_ns = 1u;
    uint64_t c_gpu_ns = (t_fast4_best > 0u) ? (t_fast4_best / BENCH_SFR_TILES) : 25u;
    if (c_gpu_ns == 0u) c_gpu_ns = 1u;

    printf("\n=== BENCH 1B: CALIBRATED MDA LAUNCH-LATENCY CROSSOVER (NO PHYSICAL VULKAN) ===\n");
    printf("Model inputs from Bench 1A real ARM64 timings: c_cpu=%" PRIu64 " ns/tile, c_gpu=%" PRIu64 " ns/tile\n",
           c_cpu_ns, c_gpu_ns);
    printf("Calibrated GPU RTT: UMA = 8 us (8000 ns), Discrete PCIe = 25 us (25000 ns)\n");
    static const uint64_t n_list[2] = {32u, 2048u};
    static const uint64_t rtt_list[2] = {8000u, 25000u};
    static const char *rtt_name[2] = {"UMA  8us", "PCIe 25us"};
    for (int ri = 0; ri < 2; ++ri) {
        for (int ni = 0; ni < 2; ++ni) {
            uint64_t n = n_list[ni];
            uint64_t lg = rtt_list[ri];
            uint64_t k_opt = zc_mda_optimal_cpu_tiles(n, c_cpu_ns, c_gpu_ns, lg);
            uint32_t alpha = zc_mda_compute_alpha_permille(n, c_cpu_ns, c_gpu_ns, lg);
            uint64_t t_cpu = zc_mda_sfr_time_ns(n, c_cpu_ns, c_gpu_ns, lg, n);
            uint64_t t_gpu = zc_mda_sfr_time_ns(n, c_cpu_ns, c_gpu_ns, lg, 0u);
            uint64_t t_opt = zc_mda_sfr_time_ns(n, c_cpu_ns, c_gpu_ns, lg, k_opt);
            uint64_t best_solo = (t_cpu < t_gpu) ? t_cpu : t_gpu;
            printf("  [%s | N=%4" PRIu64 "] alpha*=%u/1000 (cpu=%" PRIu64 ", gpu=%" PRIu64 ") | "
                   "CPU=%" PRIu64 " ns, GPU=%" PRIu64 " ns, MDA*=%" PRIu64 " ns (vs GPU: ",
                   rtt_name[ri], n, alpha, k_opt, n - k_opt, t_cpu, t_gpu, t_opt);
            print_ratio_x100(t_gpu, t_opt);
            printf(", vs best solo: ");
            print_ratio_x100(best_solo, t_opt);
            printf(")\n");
        }
    }
}

/* =========================================================================
 * Benchmark 2: Auto-Adaptive CPU-as-Simplifier -> GPU-as-Specialist Gate
 *   100% real ARM64 NEON/scalar wall-clock execution.
 * ========================================================================= */

static void run_bench_2_simplifier_gate(const char *label, const ZcMdaTileDesc *tiles, bool pipelined) {
    uint32_t *buckets[ZC_MDA_MAT_COUNT] = {
        g_bucket_mem[0], g_bucket_mem[1], g_bucket_mem[2], g_bucket_mem[3]
    };
    const int REPS = 25;

    uint64_t t_raw_best = UINT64_MAX;
    for (int r = 0; r < REPS; ++r) {
        uint64_t t0 = now_ns();
        zc_mda_specialist_raw_warps(tiles, BENCH_SIMP_TILES, 100, g_out_raw);
        uint64_t dt = now_ns() - t0;
        if (dt < t_raw_best) t_raw_best = dt;
    }

    uint64_t t_prep_best = UINT64_MAX;
    uint64_t t_spec_best = UINT64_MAX;
    ZcMdaCompactResult cr;
    memset(&cr, 0, sizeof(cr));
    for (int r = 0; r < REPS; ++r) {
        uint64_t t0 = now_ns();
        cr = zc_mda_cpu_cull_and_compact(tiles, BENCH_SIMP_TILES, 100, buckets, g_out_opt);
        uint64_t t1 = now_ns();
        zc_mda_specialist_compacted(tiles, buckets, &cr, g_out_opt);
        uint64_t t2 = now_ns();
        if ((t1 - t0) < t_prep_best) t_prep_best = (t1 - t0);
        if ((t2 - t1) < t_spec_best) t_spec_best = (t2 - t1);
    }
    assert(memcmp(g_out_raw, g_out_opt, sizeof(g_out_raw)) == 0);

    uint64_t t_single = t_prep_best + t_spec_best;
    uint64_t t_pipe = (t_prep_best > t_spec_best) ? t_prep_best : t_spec_best;
    ZcMdaGateDecision dec = zc_mda_eval_simplifier_gate(t_prep_best, t_spec_best, t_raw_best, pipelined);

    /* Confirm online adaptive controller matches steady-state decision. */
    ZcMdaAdaptiveGate ag;
    zc_mda_gate_init(&ag, pipelined, 64u, 980u);
    zc_mda_gate_record_raw(&ag, t_raw_best);
    zc_mda_gate_record_opt(&ag, t_prep_best, t_spec_best);
    bool is_probe = false;
    ZcMdaGateDecision online_dec = zc_mda_gate_decide(&ag, &is_probe);

    printf("  [%s | %s]\n", label, pipelined ? "pipelined" : "single-shot");
    printf("    active=%u/%u (rho=%u/1000) | raw=%" PRIu64 " us | prep=%" PRIu64 " us | opt=%" PRIu64 " us\n",
           cr.active_tiles, BENCH_SIMP_TILES, cr.rho_permille,
           t_raw_best / 1000u, t_prep_best / 1000u, t_spec_best / 1000u);
    printf("    single-shot=%" PRIu64 " us (", t_single / 1000u);
    print_ratio_x100(t_raw_best, t_single);
    printf(") | pipelined=%" PRIu64 " us (", t_pipe / 1000u);
    print_ratio_x100(t_raw_best, t_pipe);
    printf(") | gate=%s (online=%s)\n",
           (dec == ZC_MDA_USE_SIMPLIFIER) ? "OPEN (simplify)" : "CLOSED (auto-bypass)",
           (online_dec == ZC_MDA_USE_SIMPLIFIER) ? "OPEN" : "CLOSED");
}

/* =========================================================================
 * Sovereign MDA v2 Helpers, Unit Tests & Head-to-Head Benchmarks
 * ========================================================================= */

static void init_fiber_bank_a(ZcMdaFiberBank *bank, uint32_t wg_size) {
    uint32_t *p_buf[ZC_MDA_MAT_COUNT] = {
        g_v2_params_a[0], g_v2_params_a[1], g_v2_params_a[2], g_v2_params_a[3]
    };
    uint32_t *t_buf[ZC_MDA_MAT_COUNT] = {
        g_v2_tile_ids_a[0], g_v2_tile_ids_a[1], g_v2_tile_ids_a[2], g_v2_tile_ids_a[3]
    };
    assert(zc_mda_fiber_init(
        bank, p_buf, t_buf, g_v2_loc_fiber_a, g_v2_loc_slot_a, BENCH_SIMP_TILES, wg_size));
}

static void init_fiber_bank_b(ZcMdaFiberBank *bank, uint32_t wg_size) {
    uint32_t *p_buf[ZC_MDA_MAT_COUNT] = {
        g_v2_params_b[0], g_v2_params_b[1], g_v2_params_b[2], g_v2_params_b[3]
    };
    uint32_t *t_buf[ZC_MDA_MAT_COUNT] = {
        g_v2_tile_ids_b[0], g_v2_tile_ids_b[1], g_v2_tile_ids_b[2], g_v2_tile_ids_b[3]
    };
    assert(zc_mda_fiber_init(
        bank, p_buf, t_buf, g_v2_loc_fiber_b, g_v2_loc_slot_b, BENCH_SIMP_TILES, wg_size));
}

static void sort_u64_asc(uint64_t *arr, uint32_t n) {
    for (uint32_t i = 1u; i < n; ++i) {
        uint64_t key = arr[i];
        uint32_t j = i;
        while (j > 0u && arr[j - 1u] > key) {
            arr[j] = arr[j - 1u];
            j--;
        }
        arr[j] = key;
    }
}

static uint64_t percentile_ns(const uint64_t *data, uint32_t n, uint32_t pct_num, uint32_t pct_den) {
    memcpy(g_stab_sort, data, (size_t)n * sizeof(uint64_t));
    sort_u64_asc(g_stab_sort, n);
    uint32_t idx = (uint32_t)(((uint64_t)(n - 1u) * (uint64_t)pct_num) / (uint64_t)pct_den);
    if (idx >= n) {
        idx = n - 1u;
    }
    return g_stab_sort[idx];
}

static void test_v2_dbsp_fibers(void) {
    assert(sizeof(ZcMdaDispatchIndirect) == 12u);

    /* Hoisted NEON specialist matches scalar reference bit-for-bit on all 4 mats. */
    uint32_t test_in[4u * ZC_MDA_TILE_LANES];
    uint32_t test_out_v[4u * ZC_MDA_TILE_LANES];
    uint32_t test_out_s[ZC_MDA_TILE_LANES];
    uint64_t rng = UINT64_C(0xD1B54A32D192ED03);
    for (uint32_t i = 0u; i < 4u * ZC_MDA_TILE_LANES; ++i) {
        test_in[i] = (uint32_t)(splitmix64_next(&rng) & UINT32_C(0xFFFFFFFF));
    }
    for (uint8_t m = 0u; m < ZC_MDA_MAT_COUNT; ++m) {
        zc_mda_specialist_shade_fiber_mat(m, test_in, test_out_v, 4u);
        for (uint32_t k = 0u; k < 4u; ++k) {
            zc_mda_shade_tile_scalar(m, &test_in[k * ZC_MDA_TILE_LANES], test_out_s);
            assert(memcmp(&test_out_v[k * ZC_MDA_TILE_LANES], test_out_s, sizeof(test_out_s)) == 0);
        }
    }

    /* Exact DBSP crossover boundary tests (including overflow edge). */
    assert(zc_mda_use_dbsp_incremental(0u, 4096u, 50u, 10u) == true);
    assert(zc_mda_use_dbsp_incremental(205u, 4096u, 20u, 5u) == true);   /* 4100 < 20480 */
    assert(zc_mda_use_dbsp_incremental(1024u, 4096u, 20u, 5u) == false); /* 20480 == 20480 */
    assert(zc_mda_use_dbsp_incremental(1025u, 4096u, 20u, 5u) == false); /* 20500 > 20480 */
    assert(zc_mda_use_dbsp_incremental(UINT64_MAX, 1u, 2u, UINT64_MAX) == false);
    assert(zc_mda_use_dbsp_incremental(1u, 0u, 1u, 1u) == false);

    /* Bulk rebuild + dispatch indirect + resolve parity vs v1 raw warps. */
    memcpy(g_tiles_mut, g_tiles_sparse, sizeof(g_tiles_sparse));
    ZcMdaFiberBank bank_inc;
    ZcMdaFiberBank bank_bulk;
    init_fiber_bank_a(&bank_inc, 64u);
    init_fiber_bank_b(&bank_bulk, 64u);
    assert(zc_mda_fiber_rebuild_bulk(&bank_inc, g_tiles_mut, BENCH_SIMP_TILES, 100));
    assert(zc_mda_fiber_verify_invariants(&bank_inc));

    for (uint32_t m = 0u; m < ZC_MDA_MAT_COUNT; ++m) {
        uint32_t cnt = bank_inc.active_count[m];
        uint32_t exp_gx = (cnt == 0u) ? 0u : ((cnt + 63u) / 64u);
        assert(bank_inc.dispatch[m].group_count_x == exp_gx);
        assert(bank_inc.dispatch[m].group_count_y == 1u);
        assert(bank_inc.dispatch[m].group_count_z == 1u);
    }

    /* Fail-closed guards */
    assert(!zc_mda_fiber_apply_delta(NULL, NULL));
    ZcMdaTileDelta bad_delta = {ZC_MDA_DELTA_INSERT, BENCH_SIMP_TILES, 0u, NULL};
    assert(!zc_mda_fiber_apply_delta(&bank_inc, &bad_delta));
    bad_delta.tile_id = 0u;
    assert(!zc_mda_fiber_apply_delta(&bank_inc, &bad_delta));

    /* Apply 512 deterministic mixed DBSP deltas (insert, swap-remove, move, update). */
    rng = UINT64_C(0xCAFEBABE12345678);
    uint32_t nd = 0u;
    /* Force swap-remove edge cases: slot 0, last slot, already-culled, and move w/ NULL params. */
    for (uint32_t m = 0u; m < ZC_MDA_MAT_COUNT; ++m) {
        if (bank_inc.active_count[m] >= 2u) {
            uint32_t tid_first = bank_inc.tile_ids[m][0];
            uint32_t tid_last = bank_inc.tile_ids[m][bank_inc.active_count[m] - 1u];
            g_v2_deltas[nd].op = ZC_MDA_DELTA_REMOVE;
            g_v2_deltas[nd].tile_id = tid_first;
            g_v2_deltas[nd].material_id = (uint8_t)m;
            g_v2_deltas[nd].params = NULL;
            g_tiles_mut[tid_first].sdf_bound = 500;
            nd++;

            g_v2_deltas[nd].op = ZC_MDA_DELTA_MOVE_MAT;
            g_v2_deltas[nd].tile_id = tid_last;
            g_v2_deltas[nd].material_id = (uint8_t)((m + 1u) & 3u);
            g_v2_deltas[nd].params = NULL; /* Preserve existing params */
            g_tiles_mut[tid_last].material_id = (uint8_t)((m + 1u) & 3u);
            nd++;
        }
    }
    while (nd < BENCH_MAX_DELTAS) {
        uint64_t r = splitmix64_next(&rng);
        uint32_t tid = (uint32_t)(r % BENCH_SIMP_TILES);
        uint32_t kind = (uint32_t)((r >> 16) & 3u);
        uint8_t mat = (uint8_t)((r >> 20) & 3u);
        for (uint32_t l = 0u; l < ZC_MDA_TILE_LANES; ++l) {
            g_v2_delta_params[nd][l] = (uint32_t)(splitmix64_next(&rng) & UINT32_C(0xFFFFFFFF));
        }
        g_v2_deltas[nd].tile_id = tid;
        g_v2_deltas[nd].material_id = mat;
        g_v2_deltas[nd].params = g_v2_delta_params[nd];
        if (kind == 0u) {
            g_v2_deltas[nd].op = ZC_MDA_DELTA_INSERT;
            g_tiles_mut[tid].sdf_bound = 25;
            g_tiles_mut[tid].material_id = mat;
            memcpy(g_tiles_mut[tid].params, g_v2_delta_params[nd], ZC_MDA_TILE_LANES * sizeof(uint32_t));
        } else if (kind == 1u) {
            g_v2_deltas[nd].op = ZC_MDA_DELTA_REMOVE;
            g_v2_deltas[nd].params = NULL;
            g_tiles_mut[tid].sdf_bound = 400;
        } else if (kind == 2u) {
            g_v2_deltas[nd].op = ZC_MDA_DELTA_MOVE_MAT;
            if (g_tiles_mut[tid].sdf_bound <= 100) {
                g_tiles_mut[tid].material_id = mat;
                memcpy(g_tiles_mut[tid].params, g_v2_delta_params[nd], ZC_MDA_TILE_LANES * sizeof(uint32_t));
            }
        } else {
            g_v2_deltas[nd].op = ZC_MDA_DELTA_UPDATE_PARAMS;
            if (g_tiles_mut[tid].sdf_bound <= 100) {
                memcpy(g_tiles_mut[tid].params, g_v2_delta_params[nd], ZC_MDA_TILE_LANES * sizeof(uint32_t));
            }
        }
        nd++;
    }

    assert(zc_mda_fiber_apply_batch(&bank_inc, g_v2_deltas, nd));
    assert(zc_mda_fiber_verify_invariants(&bank_inc));
    assert(zc_mda_fiber_rebuild_bulk(&bank_bulk, g_tiles_mut, BENCH_SIMP_TILES, 100));
    assert(zc_mda_fiber_verify_invariants(&bank_bulk));

    assert(bank_inc.culled_count == bank_bulk.culled_count);
    for (uint32_t m = 0u; m < ZC_MDA_MAT_COUNT; ++m) {
        assert(bank_inc.active_count[m] == bank_bulk.active_count[m]);
        assert(bank_inc.dispatch[m].group_count_x == bank_bulk.dispatch[m].group_count_x);
    }

    uint32_t *fout_a[ZC_MDA_MAT_COUNT] = {
        g_v2_fiber_out_a[0], g_v2_fiber_out_a[1], g_v2_fiber_out_a[2], g_v2_fiber_out_a[3]
    };
    uint32_t *fout_b[ZC_MDA_MAT_COUNT] = {
        g_v2_fiber_out_b[0], g_v2_fiber_out_b[1], g_v2_fiber_out_b[2], g_v2_fiber_out_b[3]
    };
    zc_mda_specialist_fiber_direct(&bank_inc, fout_a);
    zc_mda_fiber_resolve_to_frame(&bank_inc, fout_a, g_out_v2_inc);
    zc_mda_specialist_fiber_direct(&bank_bulk, fout_b);
    zc_mda_fiber_resolve_to_frame(&bank_bulk, fout_b, g_out_v2_bulk);
    zc_mda_specialist_raw_warps(g_tiles_mut, BENCH_SIMP_TILES, 100, g_out_raw);

    assert(memcmp(g_out_v2_inc, g_out_v2_bulk, sizeof(g_out_v2_inc)) == 0);
    assert(memcmp(g_out_v2_inc, g_out_raw, sizeof(g_out_v2_inc)) == 0);

    printf("[PASS] test_v2_dbsp_fibers (512 deltas, active=%u, culled=%u, inc==bulk==raw)\n",
           zc_mda_fiber_total_active(&bank_inc), bank_inc.culled_count);
}

static void test_v2_morton_cost_cut(void) {
    /* Morton 2D encode/decode bijection on [0..255) x [0..255) + max corner. */
    for (uint32_t y = 0u; y < 255u; y += 3u) {
        for (uint32_t x = 0u; x < 255u; x += 3u) {
            uint32_t code = zc_mda_morton2d_encode((uint16_t)x, (uint16_t)y);
            uint16_t dx = 0u, dy = 0u;
            zc_mda_morton2d_decode(code, &dx, &dy);
            assert(dx == (uint16_t)x && dy == (uint16_t)y);
        }
    }
    assert(zc_mda_morton2d_encode(65535u, 65535u) == UINT32_C(0xFFFFFFFF));

    /* Build Morton order for 64x32 grid and verify strictly increasing unique keys. */
    assert(zc_mda_morton_build_grid_order(BENCH_MORTON_W, BENCH_MORTON_H, g_morton_order, g_morton_codes));
    for (uint32_t i = 1u; i < BENCH_MORTON_TILES; ++i) {
        assert(g_morton_codes[i] > g_morton_codes[i - 1u]);
        assert(g_morton_order[i] < BENCH_MORTON_TILES);
    }

    /* Skewed scene: top 80% cheap sky (cost 1) / bottom 20% 8x-heavy forest (cost 8). */
    uint32_t split_row = (BENCH_MORTON_TILES * 80u) / 100u; /* 1638 */
    uint64_t naive_gpu_cost = 0u, naive_cpu_cost = 0u;
    for (uint32_t i = 0u; i < BENCH_MORTON_TILES; ++i) {
        uint32_t w = (i < split_row) ? 1u : 8u;
        g_skew_weights[i] = w;
        if (i < split_row) {
            naive_gpu_cost += (uint64_t)w;
        } else {
            naive_cpu_cost += (uint64_t)w;
        }
    }
    for (uint32_t m_idx = 0u; m_idx < BENCH_MORTON_TILES; ++m_idx) {
        g_morton_costs[m_idx] = g_skew_weights[g_morton_order[m_idx]];
    }

    /* Fail-closed when surfaces alias. */
    ZcMdaMortonPlan plan;
    assert(!zc_mda_cost_weighted_cut(
        g_morton_costs, BENCH_MORTON_TILES, g_morton_prefix,
        1000u, 250u, 8000u, 64u, 7u, 7u, &plan));

    /* Compute balanced cut and verify brute-force exact optimality. */
    assert(zc_mda_cost_weighted_cut(
        g_morton_costs, BENCH_MORTON_TILES, g_morton_prefix,
        1000u, 250u, 8000u, 64u, 1u, 2u, &plan));
    assert(zc_mda_morton_plan_is_valid(&plan));
    assert(plan.gpu_cost + plan.cpu_cost == plan.total_cost);
    assert(plan.gpu_surface_id != plan.cpu_surface_id);
    assert(plan.gpu_dispatch.group_count_x ==
           ((plan.gpu_cut_k == 0u) ? 0u : (1u + (plan.gpu_cut_k - 1u) / 64u)));

    uint64_t bf_best = UINT64_MAX;
    for (uint32_t k = 0u; k <= BENCH_MORTON_TILES; ++k) {
        uint64_t gc = g_morton_prefix[k];
        uint64_t cc = plan.total_cost - gc;
        uint64_t tg = (k == 0u) ? 0u : (8000u + gc * 250u);
        uint64_t tc = (k == BENCH_MORTON_TILES) ? 0u : (cc * 1000u);
        uint64_t mk = (tg > tc) ? tg : tc;
        if (mk < bf_best) {
            bf_best = mk;
        }
    }
    assert(plan.predicted_makespan_ns == bf_best);

    uint64_t naive_tg = 8000u + naive_gpu_cost * 250u;
    uint64_t naive_tc = naive_cpu_cost * 1000u;
    uint64_t naive_mk = (naive_tg > naive_tc) ? naive_tg : naive_tc;
    assert(plan.predicted_makespan_ns < naive_mk);

    /* Small-N boundary prefers all-CPU (gpu_cut_k == 0, 0 dispatch groups). */
    uint32_t tiny_costs[4] = {1u, 1u, 1u, 1u};
    uint64_t tiny_pref[5];
    ZcMdaMortonPlan tiny_plan;
    assert(zc_mda_cost_weighted_cut(
        tiny_costs, 4u, tiny_pref, 1000u, 250u, 8000u, 64u, 1u, 2u, &tiny_plan));
    assert(tiny_plan.gpu_cut_k == 0u && tiny_plan.gpu_dispatch.group_count_x == 0u);

    printf("[PASS] test_v2_morton_cost_cut (k*=%u/%u, gpu_cost=%" PRIu64 ", cpu_cost=%" PRIu64
           ", pred=%" PRIu64 " us vs naive=%" PRIu64 " us)\n",
           plan.gpu_cut_k, BENCH_MORTON_TILES, plan.gpu_cost, plan.cpu_cost,
           plan.predicted_makespan_ns / 1000u, naive_mk / 1000u);
}

static void test_v2_predictive_gate(void) {
    /* 1. Small-N CPU-only bypass (N * c_cpu <= launch_ns). */
    ZcMdaPredictiveInput in;
    memset(&in, 0, sizeof(in));
    in.total_tiles = 8u;
    in.active_counts[0] = 8u;
    in.mat_weights[0] = 1u;
    in.mat_weights[1] = 2u;
    in.mat_weights[2] = 4u;
    in.mat_weights[3] = 8u;
    in.c_cpu_ns = 1000u;
    in.c_gpu_ns = 250u;
    in.c_delta_ns = 40u;
    in.c_scan_ns = 20u;
    in.launch_ns = 8000u;
    in.margin_permille = 950u;
    in.bw_saturated = false;
    in.prev_route = ZC_MDA_ROUTE_HYBRID_1SUBMIT_INDIRECT;

    ZcMdaPredictiveOutput out = zc_mda_eval_predictive_gate(&in);
    assert(out.route == ZC_MDA_ROUTE_CPU_ONLY);
    in.bw_saturated = true;
    out = zc_mda_eval_predictive_gate(&in);
    assert(out.route == ZC_MDA_ROUTE_CPU_ONLY);

    /* 2. UMA shared-LPDDR BW wall -> GPU_ONLY_BW_BOUND. */
    in.total_tiles = 4096u;
    in.active_counts[0] = 1024u;
    in.active_counts[1] = 1024u;
    in.active_counts[2] = 1024u;
    in.active_counts[3] = 1024u;
    in.delta_count = 205u;
    in.bw_saturated = true;
    out = zc_mda_eval_predictive_gate(&in);
    assert(out.route == ZC_MDA_ROUTE_GPU_ONLY_BW_BOUND);
    assert(out.cpu_permille == 0u);

    /* 3. Sparse divergent + low |Delta| -> DBSP incremental + PIPELINED_DBSP_FIBER. */
    in.bw_saturated = false;
    in.active_counts[0] = 154u;
    in.active_counts[1] = 154u;
    in.active_counts[2] = 153u;
    in.active_counts[3] = 153u;
    in.delta_count = 205u;
    in.prev_route = ZC_MDA_ROUTE_HYBRID_1SUBMIT_INDIRECT;
    out = zc_mda_eval_predictive_gate(&in);
    assert(out.use_dbsp_incremental == true);
    assert(out.route == ZC_MDA_ROUTE_PIPELINED_DBSP_FIBER);

    /* 4. Full invalidation -> bulk fallback flag (`use_dbsp_incremental == false`). */
    in.delta_count = 4096u;
    out = zc_mda_eval_predictive_gate(&in);
    assert(out.use_dbsp_incremental == false);

    /* 5. Dense uniform coherent -> HYBRID_1SUBMIT_INDIRECT (zero warp waste). */
    in.active_counts[0] = 4096u;
    in.active_counts[1] = 0u;
    in.active_counts[2] = 0u;
    in.active_counts[3] = 0u;
    in.delta_count = 4096u;
    in.prev_route = ZC_MDA_ROUTE_PIPELINED_DBSP_FIBER;
    out = zc_mda_eval_predictive_gate(&in);
    assert(out.est_raw_warp_ns == out.est_gpu_only_ns);
    assert(out.route == ZC_MDA_ROUTE_HYBRID_1SUBMIT_INDIRECT);

    /* 6. Deadband hysteresis stability: <5% difference holds previous route; +20% switches. */
    in.active_counts[0] = 1024u;
    in.active_counts[1] = 1024u;
    in.active_counts[2] = 0u;
    in.active_counts[3] = 0u;
    in.mat_weights[0] = 1u;
    in.mat_weights[1] = 1u;
    in.c_cpu_ns = 1000u;
    in.c_gpu_ns = 250u;
    in.launch_ns = 8000u;
    in.c_delta_ns = 1000u;
    in.c_scan_ns = 1000u;
    in.delta_count = 1u;
    in.margin_permille = 950u;
    ZcMdaPredictiveOutput ref_db = zc_mda_eval_predictive_gate(&in);
    assert(ref_db.est_hybrid_ns > ref_db.est_gpu_only_ns);
    /* Put t_pipe = t_prep ~1% above t_hybrid (strictly inside 5% deadband). */
    in.delta_count = (ref_db.est_hybrid_ns * 101u) / 100000u;
    in.prev_route = ZC_MDA_ROUTE_PIPELINED_DBSP_FIBER;
    ZcMdaPredictiveOutput hold_pipe = zc_mda_eval_predictive_gate(&in);
    in.prev_route = ZC_MDA_ROUTE_HYBRID_1SUBMIT_INDIRECT;
    ZcMdaPredictiveOutput hold_hyb = zc_mda_eval_predictive_gate(&in);
    assert(hold_pipe.route == ZC_MDA_ROUTE_PIPELINED_DBSP_FIBER);
    assert(hold_hyb.route == ZC_MDA_ROUTE_HYBRID_1SUBMIT_INDIRECT);
    /* Now push t_pipe +20% above t_hybrid -> must switch away immediately (0 probes). */
    in.delta_count = (ref_db.est_hybrid_ns * 120u) / 100000u;
    in.prev_route = ZC_MDA_ROUTE_PIPELINED_DBSP_FIBER;
    ZcMdaPredictiveOutput switched = zc_mda_eval_predictive_gate(&in);
    assert(switched.route == ZC_MDA_ROUTE_HYBRID_1SUBMIT_INDIRECT);

    printf("[PASS] test_v2_predictive_gate (CPU_ONLY, BW_BOUND, DBSP_FIBER, HYBRID, deadband)\n");
}

/* =========================================================================
 * Bench 2A & 2B: Head-to-Head v1 vs v2 (Dense & Sparse Temporal Coherence)
 * ========================================================================= */

static void run_bench_2a_dense_v1_vs_v2(void) {
    uint32_t *buckets[ZC_MDA_MAT_COUNT] = {
        g_bucket_mem[0], g_bucket_mem[1], g_bucket_mem[2], g_bucket_mem[3]
    };
    uint32_t *fout[ZC_MDA_MAT_COUNT] = {
        g_v2_fiber_out_a[0], g_v2_fiber_out_a[1], g_v2_fiber_out_a[2], g_v2_fiber_out_a[3]
    };
    ZcMdaFiberBank bank;
    init_fiber_bank_a(&bank, 64u);
    assert(zc_mda_fiber_rebuild_bulk(&bank, g_tiles_dense, BENCH_SIMP_TILES, 100));

    const int REPS = 35;
    uint64_t t_raw_best = UINT64_MAX;
    for (int r = 0; r < REPS; ++r) {
        uint64_t t0 = now_ns();
        zc_mda_specialist_raw_warps(g_tiles_dense, BENCH_SIMP_TILES, 100, g_out_raw);
        uint64_t dt = now_ns() - t0;
        if (dt < t_raw_best) t_raw_best = dt;
    }

    uint64_t t_v1_prep = UINT64_MAX, t_v1_spec = UINT64_MAX, t_v1_tot = UINT64_MAX;
    ZcMdaCompactResult cr;
    memset(&cr, 0, sizeof(cr));
    for (int r = 0; r < REPS; ++r) {
        uint64_t t0 = now_ns();
        cr = zc_mda_cpu_cull_and_compact(g_tiles_dense, BENCH_SIMP_TILES, 100, buckets, g_out_opt);
        uint64_t t1 = now_ns();
        zc_mda_specialist_compacted(g_tiles_dense, buckets, &cr, g_out_opt);
        uint64_t t2 = now_ns();
        if ((t1 - t0) < t_v1_prep) t_v1_prep = t1 - t0;
        if ((t2 - t1) < t_v1_spec) t_v1_spec = t2 - t1;
        if ((t2 - t0) < t_v1_tot) t_v1_tot = t2 - t0;
    }

    uint64_t t_v2_spec = UINT64_MAX;
    for (int r = 0; r < REPS; ++r) {
        uint64_t t0 = now_ns();
        zc_mda_specialist_fiber_direct(&bank, fout);
        uint64_t dt = now_ns() - t0;
        if (dt < t_v2_spec) t_v2_spec = dt;
    }

    /* Also measure v2 with cold frame-order resolve for full honesty. */
    uint64_t t_v2_resolve = UINT64_MAX;
    for (int r = 0; r < REPS; ++r) {
        uint64_t t0 = now_ns();
        zc_mda_fiber_resolve_to_frame(&bank, fout, g_out_v2_inc);
        uint64_t dt = now_ns() - t0;
        if (dt < t_v2_resolve) t_v2_resolve = dt;
    }
    assert(memcmp(g_out_raw, g_out_opt, sizeof(g_out_raw)) == 0);
    assert(memcmp(g_out_raw, g_out_v2_inc, sizeof(g_out_raw)) == 0);

    printf("\n=== BENCH 2A: DENSE 100%% ACTIVE v1 vs v2 (%u tiles, uniform mat 0, best-of-%d) ===\n",
           BENCH_SIMP_TILES, REPS);
    printf("  v1 raw warps                   : %7" PRIu64 " us (1.00x baseline)\n", t_raw_best / 1000u);
    printf("  v1 cull+compact (indirect)     : %7" PRIu64 " us [prep=%" PRIu64 " us + spec=%" PRIu64 " us] (",
           t_v1_tot / 1000u, t_v1_prep / 1000u, t_v1_spec / 1000u);
    print_ratio_x100(t_raw_best, t_v1_tot);
    printf(" vs raw)\n");
    printf("  v2 DBSP fiber direct (|D|=0)   : %7" PRIu64 " us [0 prep + contiguous NEON ILP] (",
           t_v2_spec / 1000u);
    print_ratio_x100(t_raw_best, t_v2_spec);
    printf(" vs raw, ");
    print_ratio_x100(t_v1_tot, t_v2_spec);
    printf(" vs v1 compact)\n");
    printf("  v2 direct + cold frame resolve : %7" PRIu64 " us [resolve=%" PRIu64 " us] (",
           (t_v2_spec + t_v2_resolve) / 1000u, t_v2_resolve / 1000u);
    print_ratio_x100(t_raw_best, t_v2_spec + t_v2_resolve);
    printf(" vs raw)\n");
}

static void run_bench_2b_sparse_temporal_v1_vs_v2(void) {
    uint32_t *buckets[ZC_MDA_MAT_COUNT] = {
        g_bucket_mem[0], g_bucket_mem[1], g_bucket_mem[2], g_bucket_mem[3]
    };
    uint32_t *fout[ZC_MDA_MAT_COUNT] = {
        g_v2_fiber_out_a[0], g_v2_fiber_out_a[1], g_v2_fiber_out_a[2], g_v2_fiber_out_a[3]
    };

    /* Build a deterministic temporal mutation batch of |Delta| = 205 (~5% of 4096 tiles). */
    memcpy(g_tiles_bench_sparse, g_tiles_sparse, sizeof(g_tiles_sparse));
    ZcMdaFiberBank bank;
    init_fiber_bank_a(&bank, 64u);
    assert(zc_mda_fiber_rebuild_bulk(&bank, g_tiles_bench_sparse, BENCH_SIMP_TILES, 100));

    uint64_t rng = UINT64_C(0x20261226ABCDEF01);
    for (uint32_t d = 0u; d < BENCH_DELTA_COUNT; ++d) {
        uint32_t tid = (d * 19u + 7u) % BENCH_SIMP_TILES;
        uint8_t new_mat = (uint8_t)((d + 1u) & 3u);
        for (uint32_t l = 0u; l < ZC_MDA_TILE_LANES; ++l) {
            g_v2_delta_params[d][l] = (uint32_t)(splitmix64_next(&rng) & UINT32_C(0xFFFFFFFF));
        }
        g_v2_deltas[d].tile_id = tid;
        g_v2_deltas[d].material_id = new_mat;
        g_v2_deltas[d].params = g_v2_delta_params[d];
        if ((d & 3u) == 0u) {
            g_v2_deltas[d].op = ZC_MDA_DELTA_INSERT;
        } else if ((d & 3u) == 1u) {
            g_v2_deltas[d].op = ZC_MDA_DELTA_REMOVE;
            g_v2_deltas[d].params = NULL;
        } else if ((d & 3u) == 2u) {
            g_v2_deltas[d].op = ZC_MDA_DELTA_MOVE_MAT;
        } else {
            g_v2_deltas[d].op = ZC_MDA_DELTA_UPDATE_PARAMS;
        }
    }

    const int REPS = 35;
    uint64_t t_raw_best = UINT64_MAX;
    uint64_t t_v1_prep = UINT64_MAX, t_v1_spec = UINT64_MAX, t_v1_tot = UINT64_MAX;
    uint64_t t_v2_prep = UINT64_MAX, t_v2_spec = UINT64_MAX, t_v2_tot = UINT64_MAX;
    uint64_t t_v2_resolve = UINT64_MAX;

    /* Baseline v1 on post-delta state */
    memcpy(g_tiles_mut, g_tiles_sparse, sizeof(g_tiles_sparse));
    for (uint32_t d = 0u; d < BENCH_DELTA_COUNT; ++d) {
        const ZcMdaTileDelta *dl = &g_v2_deltas[d];
        if (dl->op == ZC_MDA_DELTA_INSERT) {
            g_tiles_mut[dl->tile_id].sdf_bound = 30;
            g_tiles_mut[dl->tile_id].material_id = dl->material_id;
            memcpy(g_tiles_mut[dl->tile_id].params, dl->params, ZC_MDA_TILE_LANES * sizeof(uint32_t));
        } else if (dl->op == ZC_MDA_DELTA_REMOVE) {
            g_tiles_mut[dl->tile_id].sdf_bound = 400;
        } else if (dl->op == ZC_MDA_DELTA_MOVE_MAT) {
            if (g_tiles_mut[dl->tile_id].sdf_bound <= 100) {
                g_tiles_mut[dl->tile_id].material_id = dl->material_id;
                memcpy(g_tiles_mut[dl->tile_id].params, dl->params, ZC_MDA_TILE_LANES * sizeof(uint32_t));
            }
        } else if (g_tiles_mut[dl->tile_id].sdf_bound <= 100) {
            memcpy(g_tiles_mut[dl->tile_id].params, dl->params, ZC_MDA_TILE_LANES * sizeof(uint32_t));
        }
    }

    for (int r = 0; r < REPS; ++r) {
        uint64_t t0 = now_ns();
        zc_mda_specialist_raw_warps(g_tiles_mut, BENCH_SIMP_TILES, 100, g_out_raw);
        uint64_t dt = now_ns() - t0;
        if (dt < t_raw_best) t_raw_best = dt;
    }

    ZcMdaCompactResult cr;
    memset(&cr, 0, sizeof(cr));
    for (int r = 0; r < REPS; ++r) {
        uint64_t t0 = now_ns();
        cr = zc_mda_cpu_cull_and_compact(g_tiles_mut, BENCH_SIMP_TILES, 100, buckets, g_out_opt);
        uint64_t t1 = now_ns();
        zc_mda_specialist_compacted(g_tiles_mut, buckets, &cr, g_out_opt);
        uint64_t t2 = now_ns();
        if ((t1 - t0) < t_v1_prep) t_v1_prep = t1 - t0;
        if ((t2 - t1) < t_v1_spec) t_v1_spec = t2 - t1;
        if ((t2 - t0) < t_v1_tot) t_v1_tot = t2 - t0;
    }

    for (int r = 0; r < REPS; ++r) {
        assert(zc_mda_fiber_rebuild_bulk(&bank, g_tiles_sparse, BENCH_SIMP_TILES, 100));
        uint64_t t0 = now_ns();
        assert(zc_mda_fiber_apply_batch(&bank, g_v2_deltas, BENCH_DELTA_COUNT));
        uint64_t t1 = now_ns();
        zc_mda_specialist_fiber_direct(&bank, fout);
        uint64_t t2 = now_ns();
        if ((t1 - t0) < t_v2_prep) t_v2_prep = t1 - t0;
        if ((t2 - t1) < t_v2_spec) t_v2_spec = t2 - t1;
        if ((t2 - t0) < t_v2_tot) t_v2_tot = t2 - t0;
    }
    uint64_t tr0 = now_ns();
    zc_mda_fiber_resolve_to_frame(&bank, fout, g_out_v2_inc);
    t_v2_resolve = now_ns() - tr0;
    assert(memcmp(g_out_raw, g_out_opt, sizeof(g_out_raw)) == 0);
    assert(memcmp(g_out_raw, g_out_v2_inc, sizeof(g_out_raw)) == 0);

    uint64_t v1_pipe = (t_v1_prep > t_v1_spec) ? t_v1_prep : t_v1_spec;
    uint64_t v2_pipe = (t_v2_prep > t_v2_spec) ? t_v2_prep : t_v2_spec;

    printf("\n=== BENCH 2B: SPARSE 85%% EMPTY + 4 MATS, |Delta|=5%% (%u/%u tiles, best-of-%d) ===\n",
           BENCH_DELTA_COUNT, BENCH_SIMP_TILES, REPS);
    printf("  active=%u/%u (rho=%u/1000)\n", cr.active_tiles, BENCH_SIMP_TILES, cr.rho_permille);
    printf("  v1 raw warps                   : %7" PRIu64 " us (1.00x baseline)\n", t_raw_best / 1000u);
    printf("  v1 O(N) cull+compact           : prep=%5" PRIu64 " ns (%3" PRIu64 " us) | spec=%3" PRIu64 " us | "
           "single=%3" PRIu64 " us (",
           t_v1_prep, t_v1_prep / 1000u, t_v1_spec / 1000u, t_v1_tot / 1000u);
    print_ratio_x100(t_raw_best, t_v1_tot);
    printf(") | pipe=%3" PRIu64 " us (", v1_pipe / 1000u);
    print_ratio_x100(t_raw_best, v1_pipe);
    printf(")\n");
    printf("  v2 O(|D|) DBSP fiber direct    : prep=%5" PRIu64 " ns (%3" PRIu64 " us) | spec=%3" PRIu64 " us | "
           "single=%3" PRIu64 " us (",
           t_v2_prep, t_v2_prep / 1000u, t_v2_spec / 1000u, t_v2_tot / 1000u);
    print_ratio_x100(t_raw_best, t_v2_tot);
    printf(") | pipe=%3" PRIu64 " us (", v2_pipe / 1000u);
    print_ratio_x100(t_raw_best, v2_pipe);
    printf(")\n");
    printf("  Speedups: prep v2 vs v1 = ");
    print_ratio_x100(t_v1_prep, t_v2_prep);
    printf(" | spec v2 vs v1 = ");
    print_ratio_x100(t_v1_spec, t_v2_spec);
    printf(" | single v2 vs v1 = ");
    print_ratio_x100(t_v1_tot, t_v2_tot);
    printf(" | cold resolve = %" PRIu64 " us\n", t_v2_resolve / 1000u);
}

/* =========================================================================
 * Bench 3: Skewed Load (80% cheap sky / 20% 8x-heavy forest, 4F+1B threads)
 * ========================================================================= */

static inline void shade_tile_weighted(
    const ZcMdaTileDesc *t,
    uint32_t weight,
    uint32_t out_lanes[ZC_MDA_TILE_LANES]) {
    uint32_t cur[ZC_MDA_TILE_LANES];
    uint32_t nxt[ZC_MDA_TILE_LANES];
    memcpy(cur, t->params, sizeof(cur));
    for (uint32_t iter = 0u; iter < weight; ++iter) {
        zc_mda_shade_tile_branchless_mat(t->material_id, cur, nxt);
        memcpy(cur, nxt, sizeof(cur));
    }
    memcpy(out_lanes, cur, sizeof(cur));
}

typedef struct SkewWorkerArgs {
    bool use_order;
    bool use_deq;
    bool is_front;
    uint32_t lo;
    uint32_t hi;
    uint32_t batch;
    uint32_t *out_surface;
    uint64_t elapsed_ns;
    uint32_t tiles_done;
} SkewWorkerArgs;

typedef struct SkewPoolState {
    ZcMdaTimelineFence epoch;
    ZcMdaAtomicU64 done_count;
    bool stop;
    SkewWorkerArgs args[5];
} SkewPoolState;

static SkewPoolState g_skew_pool;

static void skew_exec_worker(SkewWorkerArgs *a) {
    uint64_t t0 = now_ns();
    a->tiles_done = 0u;
    if (a->use_deq) {
        uint32_t lo = 0u, hi = 0u;
        for (;;) {
            bool ok = a->is_front
                          ? zc_mda_deq_steal_front(&g_bench_deq, a->batch, &lo, &hi)
                          : zc_mda_deq_steal_back(&g_bench_deq, a->batch, &lo, &hi);
            if (!ok) {
                break;
            }
            for (uint32_t k = lo; k < hi; ++k) {
                uint32_t tid = g_morton_order[k];
                shade_tile_weighted(
                    &g_tiles_skew[tid], g_skew_weights[tid],
                    &a->out_surface[(size_t)k * ZC_MDA_TILE_LANES]);
                a->tiles_done++;
            }
        }
    } else {
        for (uint32_t k = a->lo; k < a->hi; ++k) {
            uint32_t tid = a->use_order ? g_morton_order[k] : k;
            shade_tile_weighted(
                &g_tiles_skew[tid], g_skew_weights[tid],
                &a->out_surface[(size_t)k * ZC_MDA_TILE_LANES]);
            a->tiles_done++;
        }
    }
    a->elapsed_ns = now_ns() - t0;
}

typedef struct SkewPoolSlot {
    int id;
} SkewPoolSlot;

static ZC_THREAD_RET skew_pool_thread(ZC_THREAD_ARG raw) {
    SkewPoolSlot *slot = (SkewPoolSlot *)raw;
    int id = slot->id;
    uint64_t seen_epoch = 0u;
    for (;;) {
        uint64_t ep = zc_mda_fence_completed(&g_skew_pool.epoch);
        while (ep == seen_epoch) {
            zc_mda_cpu_relax();
            ep = zc_mda_fence_completed(&g_skew_pool.epoch);
        }
        seen_epoch = ep;
        if (g_skew_pool.stop) {
            break;
        }
        skew_exec_worker(&g_skew_pool.args[id]);
        uint64_t cur = zc_mda_atomic_load(&g_skew_pool.done_count);
        while (!zc_mda_atomic_cas(&g_skew_pool.done_count, &cur, cur + 1u)) {
            zc_mda_cpu_relax();
        }
    }
    ZC_THREAD_DONE;
}

static uint64_t skew_pool_run_epoch(uint64_t next_epoch) {
    zc_mda_atomic_init(&g_skew_pool.done_count, 0u);
    uint64_t t0 = now_ns();
    (void)zc_mda_fence_signal(&g_skew_pool.epoch, next_epoch);
    while (zc_mda_atomic_load(&g_skew_pool.done_count) < 5u) {
        zc_mda_cpu_relax();
    }
    return now_ns() - t0;
}

static void run_bench_3_skewed_morton_cut(void) {
    init_tile_dataset(g_tiles_skew, BENCH_MORTON_TILES, false, UINT64_C(0xF0E1D2C3B4A59687));
    uint32_t split_row = (BENCH_MORTON_TILES * 80u) / 100u; /* 1638 */
    for (uint32_t i = 0u; i < BENCH_MORTON_TILES; ++i) {
        if (i < split_row) {
            g_tiles_skew[i].material_id = 0u; /* cheap sky */
            g_skew_weights[i] = 1u;
        } else {
            g_tiles_skew[i].material_id = 3u; /* 8x-heavy forest */
            g_skew_weights[i] = 8u;
        }
    }
    assert(zc_mda_morton_build_grid_order(BENCH_MORTON_W, BENCH_MORTON_H, g_morton_order, g_morton_codes));
    uint64_t total_cost = 0u;
    for (uint32_t k = 0u; k < BENCH_MORTON_TILES; ++k) {
        uint32_t w = g_skew_weights[g_morton_order[k]];
        g_morton_costs[k] = w;
        total_cost += (uint64_t)w;
    }

    /* Warmed reference 1T execution (also calibrates real ns/weight for the cut solver). */
    for (int w = 0; w < 3; ++w) {
        for (uint32_t i = 0u; i < BENCH_MORTON_TILES; ++i) {
            shade_tile_weighted(&g_tiles_skew[i], g_skew_weights[i], &g_skew_out_ref[(size_t)i * ZC_MDA_TILE_LANES]);
        }
    }
    uint64_t t_1t_ns = UINT64_MAX;
    for (int r = 0; r < 5; ++r) {
        uint64_t t_ref = now_ns();
        for (uint32_t i = 0u; i < BENCH_MORTON_TILES; ++i) {
            shade_tile_weighted(&g_tiles_skew[i], g_skew_weights[i], &g_skew_out_ref[(size_t)i * ZC_MDA_TILE_LANES]);
        }
        uint64_t dt = now_ns() - t_ref;
        if (dt < t_1t_ns) t_1t_ns = dt;
    }
    uint64_t c_cpu_w = (t_1t_ns > 0u) ? (t_1t_ns / total_cost) : 100u;
    if (c_cpu_w == 0u) c_cpu_w = 1u;
    /* 4F fast adapter ~= 4x throughput of 1B CPU worker. */
    uint64_t c_gpu_w = (c_cpu_w >= 4u) ? (c_cpu_w / 4u) : 1u;

    ZcMdaMortonPlan plan;
    assert(zc_mda_cost_weighted_cut(
        g_morton_costs, BENCH_MORTON_TILES, g_morton_prefix,
        c_cpu_w, c_gpu_w, 8000u, 64u, 1u, 2u, &plan));
    assert(zc_mda_morton_plan_is_valid(&plan));

    /* Persistent 5-thread pool (4F + 1B) eliminating pthread_create/join noise. */
    zc_mda_fence_init(&g_skew_pool.epoch, 0u);
    zc_mda_atomic_init(&g_skew_pool.done_count, 0u);
    g_skew_pool.stop = false;
    SkewPoolSlot slots[5];
    ZcTestThread pool_th[5];
    for (int i = 0; i < 5; ++i) {
        slots[i].id = i;
        assert(zc_test_thread_spawn(&pool_th[i], skew_pool_thread, &slots[i]) == 0);
    }
    uint64_t ep = 0u;
    const int REPS = 25;

    /* Strategy 1: v1 naive y_split 80/20 (4F owns [0..1638) sky, 1B owns [1638..2048) all forest!) */
    uint64_t t_naive_best = UINT64_MAX;
    uint64_t naive_f_ns = 0u, naive_b_ns = 0u;
    for (int r = 0; r < REPS; ++r) {
        uint32_t fchunk = split_row / 4u;
        for (int i = 0; i < 4; ++i) {
            g_skew_pool.args[i].use_order = false;
            g_skew_pool.args[i].use_deq = false;
            g_skew_pool.args[i].lo = (uint32_t)i * fchunk;
            g_skew_pool.args[i].hi = (i == 3) ? split_row : (uint32_t)(i + 1) * fchunk;
            g_skew_pool.args[i].out_surface = g_skew_out_gpu;
        }
        g_skew_pool.args[4].use_order = false;
        g_skew_pool.args[4].use_deq = false;
        g_skew_pool.args[4].lo = split_row;
        g_skew_pool.args[4].hi = BENCH_MORTON_TILES;
        g_skew_pool.args[4].out_surface = g_skew_out_cpu;
        uint64_t dt = skew_pool_run_epoch(++ep);
        if (dt < t_naive_best) {
            t_naive_best = dt;
            naive_f_ns = 0u;
            for (int i = 0; i < 4; ++i) {
                if (g_skew_pool.args[i].elapsed_ns > naive_f_ns) {
                    naive_f_ns = g_skew_pool.args[i].elapsed_ns;
                }
            }
            naive_b_ns = g_skew_pool.args[4].elapsed_ns;
        }
    }
    assert(memcmp(g_skew_out_ref, g_skew_out_gpu, (size_t)split_row * ZC_MDA_TILE_LANES * sizeof(uint32_t)) == 0);
    assert(memcmp(&g_skew_out_ref[(size_t)split_row * ZC_MDA_TILE_LANES],
                  &g_skew_out_cpu[(size_t)split_row * ZC_MDA_TILE_LANES],
                  (size_t)(BENCH_MORTON_TILES - split_row) * ZC_MDA_TILE_LANES * sizeof(uint32_t)) == 0);

    /* Strategy 2: v2 cost-weighted Morton 1-submit cut (ZERO CAS, disjoint GPU/CPU surfaces).
     * Inside the single GPU dispatch [0..k_cut), the 4 simulated GPU SM threads take
     * equal-cost sub-ranges from `g_morton_prefix` (modeling a balanced GPU work distributor
     * rather than dumping all Morton-clustered forest tiles onto one SM thread). */
    uint32_t gpu_bounds[5];
    gpu_bounds[0] = 0u;
    gpu_bounds[4] = plan.gpu_cut_k;
    for (int i = 1; i < 4; ++i) {
        uint64_t target_c = (plan.gpu_cost * (uint64_t)i) / 4u;
        uint32_t lo_b = gpu_bounds[i - 1];
        uint32_t hi_b = plan.gpu_cut_k;
        while (lo_b < hi_b) {
            uint32_t mid = lo_b + (hi_b - lo_b) / 2u;
            if (g_morton_prefix[mid] < target_c) {
                lo_b = mid + 1u;
            } else {
                hi_b = mid;
            }
        }
        gpu_bounds[i] = lo_b;
    }

    uint64_t t_morton_best = UINT64_MAX;
    uint64_t morton_f_ns = 0u, morton_b_ns = 0u;
    for (int r = 0; r < REPS; ++r) {
        uint32_t k_cut = plan.gpu_cut_k;
        for (int i = 0; i < 4; ++i) {
            g_skew_pool.args[i].use_order = true;
            g_skew_pool.args[i].use_deq = false;
            g_skew_pool.args[i].lo = gpu_bounds[i];
            g_skew_pool.args[i].hi = gpu_bounds[i + 1];
            g_skew_pool.args[i].out_surface = g_skew_out_gpu;
        }
        g_skew_pool.args[4].use_order = true;
        g_skew_pool.args[4].use_deq = false;
        g_skew_pool.args[4].lo = k_cut;
        g_skew_pool.args[4].hi = BENCH_MORTON_TILES;
        g_skew_pool.args[4].out_surface = g_skew_out_cpu;
        uint64_t dt = skew_pool_run_epoch(++ep);
        if (dt < t_morton_best) {
            t_morton_best = dt;
            morton_f_ns = 0u;
            for (int i = 0; i < 4; ++i) {
                if (g_skew_pool.args[i].elapsed_ns > morton_f_ns) {
                    morton_f_ns = g_skew_pool.args[i].elapsed_ns;
                }
            }
            morton_b_ns = g_skew_pool.args[4].elapsed_ns;
        }
    }
    for (uint32_t k = 0u; k < BENCH_MORTON_TILES; ++k) {
        const uint32_t *src = (k < plan.gpu_cut_k)
                                  ? &g_skew_out_gpu[(size_t)k * ZC_MDA_TILE_LANES]
                                  : &g_skew_out_cpu[(size_t)k * ZC_MDA_TILE_LANES];
        memcpy(&g_skew_out_verify[(size_t)g_morton_order[k] * ZC_MDA_TILE_LANES],
               src, ZC_MDA_TILE_LANES * sizeof(uint32_t));
    }
    assert(memcmp(g_skew_out_ref, g_skew_out_verify, sizeof(g_skew_out_ref)) == 0);

    /* Strategy 3 (reference): v1 dynamic ZcMdaDeqRing on same Morton order. */
    uint64_t t_deq_best = UINT64_MAX;
    for (int r = 0; r < REPS; ++r) {
        zc_mda_deq_init(&g_bench_deq, BENCH_MORTON_TILES);
        for (int i = 0; i < 4; ++i) {
            g_skew_pool.args[i].use_order = true;
            g_skew_pool.args[i].use_deq = true;
            g_skew_pool.args[i].is_front = true;
            g_skew_pool.args[i].batch = 64u;
            g_skew_pool.args[i].out_surface = g_skew_out_gpu;
        }
        g_skew_pool.args[4].use_order = true;
        g_skew_pool.args[4].use_deq = true;
        g_skew_pool.args[4].is_front = false;
        g_skew_pool.args[4].batch = 8u;
        g_skew_pool.args[4].out_surface = g_skew_out_cpu;
        uint64_t dt = skew_pool_run_epoch(++ep);
        if (dt < t_deq_best) t_deq_best = dt;
    }

    g_skew_pool.stop = true;
    (void)zc_mda_fence_signal(&g_skew_pool.epoch, ep + 1u);
    for (int i = 0; i < 5; ++i) {
        zc_test_thread_join(pool_th[i]);
    }

    uint64_t naive_gpu_cost = (uint64_t)split_row;
    uint64_t naive_cpu_cost = total_cost - naive_gpu_cost;
    printf("\n=== BENCH 3: SKEWED 80%% SKY / 20%% 8x-FOREST (persistent 4F+1B threads, %u tiles, best-of-%d) ===\n",
           BENCH_MORTON_TILES, REPS);
    printf("  Total weighted cost = %" PRIu64 " (sky=%u x 1, forest=%u x 8)\n",
           total_cost, split_row, BENCH_MORTON_TILES - split_row);
    printf("  v1 naive y_split 80/20         : %7" PRIu64 " us [4F=%3" PRIu64 " us | 1B=%3" PRIu64 " us] (1.00x baseline) [cost %" PRIu64 "/%" PRIu64 "]\n",
           t_naive_best / 1000u, naive_f_ns / 1000u, naive_b_ns / 1000u, naive_gpu_cost, naive_cpu_cost);
    printf("  v2 Morton 1-submit cut (0 CAS) : %7" PRIu64 " us [4F=%3" PRIu64 " us | 1B=%3" PRIu64 " us] (",
           t_morton_best / 1000u, morton_f_ns / 1000u, morton_b_ns / 1000u);
    print_ratio_x100(t_naive_best, t_morton_best);
    printf(" vs naive) [k*=%u, cost %" PRIu64 "/%" PRIu64 "]\n",
           plan.gpu_cut_k, plan.gpu_cost, plan.cpu_cost);
    printf("  v1 ZcMdaDeqRing (Morton+CAS)   : %7" PRIu64 " us (", t_deq_best / 1000u);
    print_ratio_x100(t_naive_best, t_deq_best);
    printf(" vs naive, ");
    print_ratio_x100(t_deq_best, t_morton_best);
    printf(" v2 vs deq)\n");
    printf("  Note: 5 threads on 4P+4E asymmetric CPUs (e.g. M1 Firestorm+Icestorm) can place 1 static\n"
           "        thread on a slower E-core (~4x slower), whereas analytical cost balance is exact\n"
           "        (naive 4F/1B cost %" PRIu64 "/%" PRIu64 " vs v2 %" PRIu64 "/%" PRIu64 ", including 8 us RTT).\n",
           naive_gpu_cost, naive_cpu_cost, plan.gpu_cost, plan.cpu_cost);
}

/* =========================================================================
 * Bench 4: Zero-Probe Stability Over 256 Frames (v1 probe vs v2 analytical)
 * ========================================================================= */

static void run_bench_4_zero_probe_stability(void) {
    uint32_t *fout[ZC_MDA_MAT_COUNT] = {
        g_v2_fiber_out_a[0], g_v2_fiber_out_a[1], g_v2_fiber_out_a[2], g_v2_fiber_out_a[3]
    };
    ZcMdaFiberBank bank;
    init_fiber_bank_a(&bank, 64u);
    assert(zc_mda_fiber_rebuild_bulk(&bank, g_tiles_sparse, BENCH_SIMP_TILES, 100));

    /* Warmup both paths to eliminate cold-cache/DVFS startup bias. */
    for (int w = 0; w < 8; ++w) {
        zc_mda_specialist_raw_warps(g_tiles_sparse, BENCH_SIMP_TILES, 100, g_out_raw);
        zc_mda_specialist_fiber_direct(&bank, fout);
    }

    /* v1 adaptive gate with probe_interval = 64. */
    ZcMdaAdaptiveGate v1_gate;
    zc_mda_gate_init(&v1_gate, true, 64u, 950u);
    uint32_t v1_probes = 0u;
    uint64_t v1_total = 0u;
    for (uint32_t f = 0u; f < BENCH_STAB_FRAMES; ++f) {
        bool is_probe = false;
        ZcMdaGateDecision dec = zc_mda_gate_decide(&v1_gate, &is_probe);
        if (is_probe) {
            v1_probes++;
        }
        uint64_t t0 = now_ns();
        if (dec == ZC_MDA_BYPASS_DIRECT) {
            zc_mda_specialist_raw_warps(g_tiles_sparse, BENCH_SIMP_TILES, 100, g_out_raw);
            uint64_t dt = now_ns() - t0;
            zc_mda_gate_record_raw(&v1_gate, dt);
            g_stab_v1_ns[f] = dt;
        } else {
            assert(zc_mda_fiber_apply_batch(&bank, g_v2_deltas, BENCH_DELTA_COUNT));
            uint64_t t1 = now_ns();
            zc_mda_specialist_fiber_direct(&bank, fout);
            uint64_t t2 = now_ns();
            zc_mda_gate_record_opt(&v1_gate, t1 - t0, t2 - t1);
            g_stab_v1_ns[f] = t2 - t0;
        }
        v1_total += g_stab_v1_ns[f];
    }

    /* v2 zero-probe analytical predictive gate (0 probe frames!). */
    assert(zc_mda_fiber_rebuild_bulk(&bank, g_tiles_sparse, BENCH_SIMP_TILES, 100));
    ZcMdaRoute prev_route = ZC_MDA_ROUTE_HYBRID_1SUBMIT_INDIRECT;
    uint32_t v2_probes = 0u;
    uint64_t v2_total = 0u;
    for (uint32_t f = 0u; f < BENCH_STAB_FRAMES; ++f) {
        ZcMdaPredictiveInput pin;
        memset(&pin, 0, sizeof(pin));
        pin.total_tiles = BENCH_SIMP_TILES;
        for (uint32_t m = 0u; m < ZC_MDA_MAT_COUNT; ++m) {
            pin.active_counts[m] = bank.active_count[m];
            pin.mat_weights[m] = 1u;
        }
        pin.delta_count = BENCH_DELTA_COUNT;
        pin.c_cpu_ns = 1000u;
        pin.c_gpu_ns = 250u;
        pin.c_delta_ns = 40u;
        pin.c_scan_ns = 20u;
        pin.launch_ns = 8000u;
        pin.margin_permille = 950u;
        pin.bw_saturated = false;
        pin.prev_route = prev_route;

        uint64_t t0 = now_ns();
        ZcMdaPredictiveOutput pout = zc_mda_eval_predictive_gate(&pin);
        prev_route = pout.route;
        if (pout.route == ZC_MDA_ROUTE_PIPELINED_DBSP_FIBER) {
            assert(zc_mda_fiber_apply_batch(&bank, g_v2_deltas, BENCH_DELTA_COUNT));
            zc_mda_specialist_fiber_direct(&bank, fout);
        } else {
            zc_mda_specialist_raw_warps(g_tiles_sparse, BENCH_SIMP_TILES, 100, g_out_raw);
        }
        uint64_t dt = now_ns() - t0;
        g_stab_v2_ns[f] = dt;
        v2_total += dt;
    }

    uint64_t v1_p50 = percentile_ns(g_stab_v1_ns, BENCH_STAB_FRAMES, 50u, 100u);
    uint64_t v1_p95 = percentile_ns(g_stab_v1_ns, BENCH_STAB_FRAMES, 95u, 100u);
    uint64_t v1_p99 = percentile_ns(g_stab_v1_ns, BENCH_STAB_FRAMES, 99u, 100u);
    uint64_t v1_max = percentile_ns(g_stab_v1_ns, BENCH_STAB_FRAMES, 100u, 100u);

    uint64_t v2_p50 = percentile_ns(g_stab_v2_ns, BENCH_STAB_FRAMES, 50u, 100u);
    uint64_t v2_p95 = percentile_ns(g_stab_v2_ns, BENCH_STAB_FRAMES, 95u, 100u);
    uint64_t v2_p99 = percentile_ns(g_stab_v2_ns, BENCH_STAB_FRAMES, 99u, 100u);
    uint64_t v2_max = percentile_ns(g_stab_v2_ns, BENCH_STAB_FRAMES, 100u, 100u);

    printf("\n=== BENCH 4: ZERO-PROBE STABILITY (%u frames, sparse 85%% empty, |D|=5%%) ===\n",
           BENCH_STAB_FRAMES);
    printf("  v1 probe_interval=64           : probes=%u | p50=%3" PRIu64 " us | p95=%3" PRIu64
           " us | p99=%3" PRIu64 " us | max=%3" PRIu64 " us | max/p50=",
           v1_probes, v1_p50 / 1000u, v1_p95 / 1000u, v1_p99 / 1000u, v1_max / 1000u);
    print_ratio_x100(v1_max, v1_p50);
    printf(" | total=%" PRIu64 " us\n", v1_total / 1000u);
    printf("  v2 zero-probe predictive gate  : probes=%u | p50=%3" PRIu64 " us | p95=%3" PRIu64
           " us | p99=%3" PRIu64 " us | max=%3" PRIu64 " us | max/p50=",
           v2_probes, v2_p50 / 1000u, v2_p95 / 1000u, v2_p99 / 1000u, v2_max / 1000u);
    print_ratio_x100(v2_max, v2_p50);
    printf(" | total=%" PRIu64 " us\n", v2_total / 1000u);
}

int main(void) {
    printf("=== ZC Heterogeneous MDA & Simplifier Gate Test Suite (v1 + v2) ===\n");
    printf("ISA path: %s\n", ZC_MDA_HAS_NEON ? "ARM64 NEON uint32x4_t" : "Portable ISO C11 scalar");

    test_sfr_and_alpha();
    test_deq_torture_and_fence();
    test_gate_and_kernel_parity();
    test_v2_dbsp_fibers();
    test_v2_morton_cost_cut();
    test_v2_predictive_gate();

    run_bench_1a_real_stealing();

    printf("\n=== BENCH 2 (v1 baseline): REAL CPU-AS-SIMPLIFIER -> SPECIALIST AUTO-GATE (%u tiles) ===\n",
           BENCH_SIMP_TILES);
    run_bench_2_simplifier_gate("Case A: Sparse 85% empty + 4 divergent mats", g_tiles_sparse, false);
    run_bench_2_simplifier_gate("Case A: Sparse 85% empty + 4 divergent mats", g_tiles_sparse, true);
    run_bench_2_simplifier_gate("Case B: Dense 100% active + uniform mat 0 ", g_tiles_dense, false);
    run_bench_2_simplifier_gate("Case B: Dense 100% active + uniform mat 0 ", g_tiles_dense, true);

    run_bench_2a_dense_v1_vs_v2();
    run_bench_2b_sparse_temporal_v1_vs_v2();
    run_bench_3_skewed_morton_cut();
    run_bench_4_zero_probe_stability();

    printf("\n[ALL PASS] test_hetero_mda\n");
    return 0;
}
