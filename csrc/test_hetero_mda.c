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

int main(void) {
    printf("=== ZC Heterogeneous MDA & Simplifier Gate Test Suite ===\n");
    printf("ISA path: %s\n", ZC_MDA_HAS_NEON ? "ARM64 NEON uint32x4_t" : "Portable ISO C11 scalar");

    test_sfr_and_alpha();
    test_deq_torture_and_fence();
    test_gate_and_kernel_parity();

    run_bench_1a_real_stealing();

    printf("\n=== BENCH 2: REAL CPU-AS-SIMPLIFIER -> SPECIALIST AUTO-GATE (%u tiles) ===\n",
           BENCH_SIMP_TILES);
    run_bench_2_simplifier_gate("Case A: Sparse 85% empty + 4 divergent mats", g_tiles_sparse, false);
    run_bench_2_simplifier_gate("Case A: Sparse 85% empty + 4 divergent mats", g_tiles_sparse, true);
    run_bench_2_simplifier_gate("Case B: Dense 100% active + uniform mat 0 ", g_tiles_dense, false);
    run_bench_2_simplifier_gate("Case B: Dense 100% active + uniform mat 0 ", g_tiles_dense, true);

    printf("\n[ALL PASS] test_hetero_mda\n");
    return 0;
}
