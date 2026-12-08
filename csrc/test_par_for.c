/*
 * ZC 5.0 — Comprehensive C11 Multi-Core Tests & Apple M1 Speedup Benchmark
 *
 * Strictly ISO C11:
 *   - ZERO malloc/calloc/realloc/free, NO <stdlib.h>
 *   - ZERO binary-radix fractional types (pure exact integer timing & math)
 *   - Compiles cleanly under:
 *       gcc -std=c11 -O3 -Wall -Wextra -Werror -Wpedantic -UNDEBUG -pthread
 *       gcc -std=c11 -O1 -g -Wall -Wextra -Werror -Wpedantic -fsanitize=undefined,address -fno-sanitize-recover=all -pthread
 */

#include "zcvid_par_for.h"

#include <assert.h>
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <time.h>

/* ============================================================================
 * Deterministic Pure-Integer SplitMix64 & Heavy Mixing Kernel
 * ============================================================================ */

static inline uint64_t splitmix64_once(uint64_t x) {
    x += UINT64_C(0x9e3779b97f4a7c15);
    x = (x ^ (x >> 30)) * UINT64_C(0xbf58476d1ce4e5b9);
    x = (x ^ (x >> 27)) * UINT64_C(0x94d049bb133111eb);
    return x ^ (x >> 31);
}

static inline uint64_t heavy_int_mix(uint64_t seed) {
    uint64_t x = seed + UINT64_C(0x243f6a8885a308d3);
    for (uint32_t r = 0u; r < 24u; ++r) {
        x ^= x >> 12;
        x ^= x << 25;
        x ^= x >> 27;
        x = x * UINT64_C(0x2545f4914f6cdd1d) + (uint64_t)r;
    }
    return x;
}

static inline int64_t now_ns_utc(void) {
    struct timespec ts;
    (void)timespec_get(&ts, TIME_UTC);
    return (int64_t)ts.tv_sec * INT64_C(1000000000) + (int64_t)ts.tv_nsec;
}

/* ============================================================================
 * Static BSS Buffers (ZERO heap allocation)
 * ============================================================================ */

#define TEST1_N  262144
#define TEST2_N  500000
#define TEST3_N  65536
#define BENCH_N  4000000

static int64_t  g_t1_a[TEST1_N];
static int64_t  g_t1_b[TEST1_N];
static int64_t  g_t1_out_ref[2 * TEST1_N];
static int64_t  g_t1_out_cur[2 * TEST1_N];

static int64_t  g_t2_i64[TEST2_N];
static uint64_t g_t2_u64[TEST2_N];

static int64_t  g_t3_ref[TEST3_N];
static int64_t  g_t3_cur[TEST3_N];

static uint64_t g_bench_out[BENCH_N];

/* ============================================================================
 * Test 1: `par for` Affine Multi-Lane Scatter (`out[2*i]`, `out[2*i+1]`)
 * ============================================================================ */

typedef struct {
    const int64_t *a;
    const int64_t *b;
    int64_t *out;
} MultiLaneCtx;

static void multilane_worker(int64_t chunk_lo, int64_t chunk_hi, uint32_t worker_id, void *raw_ctx) {
    (void)worker_id;
    MultiLaneCtx *c = (MultiLaneCtx *)raw_ctx;
    for (int64_t i = chunk_lo; i < chunk_hi; ++i) {
        int64_t ai = c->a[i];
        int64_t bi = c->b[i];
        c->out[2 * i]     = zc_par_add_wrap_i64(ai, bi);
        c->out[2 * i + 1] = zc_par_u64_to_i64(zc_par_i64_to_u64(ai) - zc_par_i64_to_u64(bi));
    }
}

typedef struct {
    int64_t base;
    int64_t *buf;
} NegRangeCtx;

static void neg_range_worker(int64_t chunk_lo, int64_t chunk_hi, uint32_t worker_id, void *raw_ctx) {
    (void)worker_id;
    NegRangeCtx *c = (NegRangeCtx *)raw_ctx;
    for (int64_t i = chunk_lo; i < chunk_hi; ++i) {
        c->buf[i - c->base] = i * 3 + 7;
    }
}

static void test_par_for_affine_multilane(void) {
    for (int64_t i = 0; i < TEST1_N; ++i) {
        g_t1_a[i] = zc_par_u64_to_i64(splitmix64_once((uint64_t)i * 2u + 1u));
        g_t1_b[i] = zc_par_u64_to_i64(splitmix64_once((uint64_t)i * 2u + 2u));
        g_t1_out_ref[2 * i]     = zc_par_add_wrap_i64(g_t1_a[i], g_t1_b[i]);
        g_t1_out_ref[2 * i + 1] = zc_par_u64_to_i64(
            zc_par_i64_to_u64(g_t1_a[i]) - zc_par_i64_to_u64(g_t1_b[i]));
    }

    const uint32_t thread_counts[4] = { 1u, 2u, 4u, 8u };
    MultiLaneCtx ctx;
    ctx.a = g_t1_a;
    ctx.b = g_t1_b;
    ctx.out = g_t1_out_cur;

    for (size_t t = 0u; t < 4u; ++t) {
        uint32_t p = thread_counts[t];
        memset(g_t1_out_cur, 0, sizeof(g_t1_out_cur));
        zc_par_for_range(0, TEST1_N, 1024, p, multilane_worker, &ctx);
        assert(memcmp(g_t1_out_cur, g_t1_out_ref, sizeof(g_t1_out_ref)) == 0);
    }

    /* Edge cases: negative lower bound, tiny sequential fast-path, empty range */
    int64_t neg_buf[257];
    memset(neg_buf, 0, sizeof(neg_buf));
    NegRangeCtx nctx;
    nctx.base = -128;
    nctx.buf = neg_buf;
    zc_par_for_range(-128, 129, 16, 8u, neg_range_worker, &nctx);
    for (int64_t i = -128; i < 129; ++i) {
        assert(neg_buf[i + 128] == i * 3 + 7);
    }
    zc_par_for_range(10, 10, 1, 8u, neg_range_worker, &nctx);
    zc_par_for_range(20, 10, 1, 8u, neg_range_worker, &nctx);

    printf("[PASS] test_par_for_affine_multilane (N=%d, P=1,2,4,8: 100%% bit-exact)\n", TEST1_N);
}

/* ============================================================================
 * Test 2: Deterministic Bit-Exact Monoid Tree Reduction (`i64` & `u64`)
 * ============================================================================ */

static int64_t map_arr_i64(int64_t idx, void *ctx) {
    const int64_t *arr = (const int64_t *)ctx;
    return arr[idx];
}

static uint64_t map_arr_u64(int64_t idx, void *ctx) {
    const uint64_t *arr = (const uint64_t *)ctx;
    return arr[idx];
}

static void test_par_reduce_bit_exact(void) {
    for (int64_t i = 0; i < TEST2_N; ++i) {
        uint64_t v = splitmix64_once((uint64_t)i + UINT64_C(0x123456789abcdef0));
        /* Force odd values so 64-bit wrapping MUL stays non-degenerate across 500k elements */
        uint64_t v_odd = v | UINT64_C(1);
        g_t2_u64[i] = v_odd;
        g_t2_i64[i] = zc_par_u64_to_i64(v_odd);
    }

    const ZcMonoidOp ops[5] = {
        ZC_MONOID_ADD, ZC_MONOID_MUL, ZC_MONOID_XOR, ZC_MONOID_MIN, ZC_MONOID_MAX
    };
    const char *op_names[5] = { "ADD", "MUL", "XOR", "MIN", "MAX" };
    const uint32_t thread_counts[4] = { 1u, 2u, 4u, 8u };

    for (size_t m = 0u; m < 5u; ++m) {
        ZcMonoidOp op = ops[m];

        /* Explicit sequential reference folds */
        int64_t ref_i64 = zc_monoid_identity_i64(op);
        uint64_t ref_u64 = zc_monoid_identity_u64(op);
        for (int64_t i = 0; i < TEST2_N; ++i) {
            ref_i64 = zc_monoid_combine_i64(op, ref_i64, g_t2_i64[i]);
            ref_u64 = zc_monoid_combine_u64(op, ref_u64, g_t2_u64[i]);
        }

        /* Empty range must return exact monoid identity */
        assert(zc_par_reduce_i64(5, 5, 1, 8u, op, map_arr_i64, g_t2_i64) == zc_monoid_identity_i64(op));
        assert(zc_par_reduce_u64(5, 5, 1, 8u, op, map_arr_u64, g_t2_u64) == zc_monoid_identity_u64(op));

        for (size_t t = 0u; t < 4u; ++t) {
            uint32_t p = thread_counts[t];
            int64_t got_i64 = zc_par_reduce_i64(0, TEST2_N, 1024, p, op, map_arr_i64, g_t2_i64);
            uint64_t got_u64 = zc_par_reduce_u64(0, TEST2_N, 1024, p, op, map_arr_u64, g_t2_u64);
            assert(got_i64 == ref_i64);
            assert(got_u64 == ref_u64);
        }

        /* Sanity: MUL must be non-zero and non-trivial */
        if (op == ZC_MONOID_MUL) {
            assert(ref_u64 != 0u && ref_u64 != 1u);
        }
        (void)op_names[m];
    }

    printf("[PASS] test_par_reduce_bit_exact (N=%d, 5 monoids x {i64,u64} x P=1,2,4,8: 100%% bit-exact)\n",
           TEST2_N);
}

/* ============================================================================
 * Test 3: 2-Phase Red-Black Parallel Stencil (`zc_par_stencil_1d_red_black`)
 * ============================================================================ */

static void stencil_update_1d(int64_t idx, void *raw_ctx) {
    int64_t *grid = (int64_t *)raw_ctx;
    int64_t left = grid[idx - 1];
    int64_t mid  = grid[idx];
    int64_t right = grid[idx + 1];
    /* Exact integer smoothing / Gauss-Seidel update (overflow-safe bounded state) */
    grid[idx] = (left + 2 * mid + right) / 4;
}

static void init_stencil_grid(int64_t *grid, int64_t n) {
    for (int64_t i = 0; i < n; ++i) {
        uint64_t h = splitmix64_once((uint64_t)i + UINT64_C(0xdeadbeef));
        grid[i] = (int64_t)(h % UINT64_C(2000001)) - INT64_C(1000000);
    }
    grid[0] = INT64_C(500000);
    grid[n - 1] = INT64_C(-500000);
}

static void test_red_black_stencil_2phase(void) {
    const int iters = 20;

    /* Explicit sequential 2-phase reference (even indices then odd indices) */
    init_stencil_grid(g_t3_ref, TEST3_N);
    for (int it = 0; it < iters; ++it) {
        for (int64_t i = 2; i < TEST3_N - 1; i += 2) {
            stencil_update_1d(i, g_t3_ref);
        }
        for (int64_t i = 1; i < TEST3_N - 1; i += 2) {
            stencil_update_1d(i, g_t3_ref);
        }
    }

    const uint32_t thread_counts[4] = { 1u, 2u, 4u, 8u };
    for (size_t t = 0u; t < 4u; ++t) {
        uint32_t p = thread_counts[t];
        init_stencil_grid(g_t3_cur, TEST3_N);
        for (int it = 0; it < iters; ++it) {
            zc_par_stencil_1d_red_black(1, TEST3_N - 1, 256, p, stencil_update_1d, g_t3_cur);
        }
        assert(memcmp(g_t3_cur, g_t3_ref, sizeof(g_t3_ref)) == 0);
    }

    printf("[PASS] test_red_black_stencil_2phase (N=%d, %d iters, P=1,2,4,8: 100%% bit-exact)\n",
           TEST3_N, iters);
}

/* ============================================================================
 * Test 4: Exact C11 Farkas Affine Dependency Verifier
 * ============================================================================ */

static void test_farkas_dependency_verifier(void) {
    /* 4a. Multi-lane scatter: out[2*i] = a[i]+b[i]; out[2*i+1] = a[i]-b[i] -> RACE_FREE */
    {
        ZcParAffineAccess accs[4] = {
            { 0u, 1u, 2, 0 }, /* write out[2*i]     */
            { 0u, 1u, 2, 1 }, /* write out[2*i + 1] */
            { 1u, 0u, 1, 0 }, /* read  a[i]         */
            { 2u, 0u, 1, 0 }  /* read  b[i]         */
        };
        ZcParFarkasResult r = zc_farkas_check_par_accesses(accs, 4u, 0, 262144);
        assert(r.status == ZC_PAR_CERT_RACE_FREE);
    }

    /* 4b. Loop-carried RAW: a[i] = a[i-1] + 1 -> CONFLICT with exact witness (i_w=0, i_r=1, idx=0) */
    {
        ZcParAffineAccess accs[2] = {
            { 0u, 1u, 1,  0 }, /* write a[i]     */
            { 0u, 0u, 1, -1 }  /* read  a[i - 1] */
        };
        ZcParFarkasResult r = zc_farkas_check_par_accesses(accs, 2u, 0, 1000);
        assert(r.status == ZC_PAR_CERT_CONFLICT);
        assert(r.access_a_idx == 0u && r.access_b_idx == 1u);
        assert(r.iter_a == 0 && r.iter_b == 1 && r.collided_index == 0);
        assert(1 * r.iter_a + 0 == r.collided_index);
        assert(1 * r.iter_b - 1 == r.collided_index);
    }

    /* 4c. Loop-carried WAR: a[i] = a[i+1] -> CONFLICT with exact witness (i_w=1, i_r=0, idx=1) */
    {
        ZcParAffineAccess accs[2] = {
            { 0u, 1u, 1, 0 }, /* write a[i]     */
            { 0u, 0u, 1, 1 }  /* read  a[i + 1] */
        };
        ZcParFarkasResult r = zc_farkas_check_par_accesses(accs, 2u, 0, 1000);
        assert(r.status == ZC_PAR_CERT_CONFLICT);
        assert(r.access_a_idx == 0u && r.access_b_idx == 1u);
        assert(r.iter_a == 1 && r.iter_b == 0 && r.collided_index == 1);
        assert(1 * r.iter_a + 0 == r.collided_index);
        assert(1 * r.iter_b + 1 == r.collided_index);
    }

    /* 4d. Same-iteration in-place update: a[i] = a[i] + 1 -> RACE_FREE */
    {
        ZcParAffineAccess accs[2] = {
            { 0u, 1u, 1, 0 },
            { 0u, 0u, 1, 0 }
        };
        ZcParFarkasResult r = zc_farkas_check_par_accesses(accs, 2u, 0, 1000);
        assert(r.status == ZC_PAR_CERT_RACE_FREE);
    }

    /* 4e. Interval-separated halves: a[i] (write) vs a[i + 100] (read) on [0, 100) -> RACE_FREE */
    {
        ZcParAffineAccess accs[2] = {
            { 0u, 1u, 1,   0 },
            { 0u, 0u, 1, 100 }
        };
        ZcParFarkasResult r = zc_farkas_check_par_accesses(accs, 2u, 0, 100);
        assert(r.status == ZC_PAR_CERT_RACE_FREE);
    }

    /* 4f. Stride-3 multi-lane scatter: out[3*i+0], out[3*i+1], out[3*i+2] -> RACE_FREE */
    {
        ZcParAffineAccess accs[3] = {
            { 0u, 1u, 3, 0 },
            { 0u, 1u, 3, 1 },
            { 0u, 1u, 3, 2 }
        };
        ZcParFarkasResult r = zc_farkas_check_par_accesses(accs, 3u, -50, 50);
        assert(r.status == ZC_PAR_CERT_RACE_FREE);
    }

    /* 4g. Non-unit coprime strides: write a[2*i] vs read a[3*j + 1] on [0, 20) -> CONFLICT */
    {
        ZcParAffineAccess accs[2] = {
            { 0u, 1u, 2, 0 },
            { 0u, 0u, 3, 1 }
        };
        ZcParFarkasResult r = zc_farkas_check_par_accesses(accs, 2u, 0, 20);
        assert(r.status == ZC_PAR_CERT_CONFLICT);
        assert(r.iter_a >= 0 && r.iter_a < 20);
        assert(r.iter_b >= 0 && r.iter_b < 20);
        assert(r.iter_a != r.iter_b);
        assert(2 * r.iter_a == r.collided_index);
        assert(3 * r.iter_b + 1 == r.collided_index);
    }

    /* 4h. Reverse-order loop collision: write a[99 - i] vs read a[i] on [0, 100) -> CONFLICT */
    {
        ZcParAffineAccess accs[2] = {
            { 0u, 1u, -1, 99 },
            { 0u, 0u,  1,  0 }
        };
        ZcParFarkasResult r = zc_farkas_check_par_accesses(accs, 2u, 0, 100);
        assert(r.status == ZC_PAR_CERT_CONFLICT);
        assert(r.iter_a != r.iter_b);
        assert(-r.iter_a + 99 == r.collided_index);
        assert(r.iter_b == r.collided_index);
    }

    /* 4i. Constant write race: write a[5] on [0, 10) -> CONFLICT (0, 1, 5) */
    {
        ZcParAffineAccess accs[1] = {
            { 0u, 1u, 0, 5 }
        };
        ZcParFarkasResult r = zc_farkas_check_par_accesses(accs, 1u, 0, 10);
        assert(r.status == ZC_PAR_CERT_CONFLICT);
        assert(r.iter_a == 0 && r.iter_b == 1 && r.collided_index == 5);
    }

    /* 4j. Invalid count > ZC_PAR_MAX_ACCESSES -> ZC_PAR_CERT_INVALID */
    {
        ZcParAffineAccess accs[1] = { { 0u, 1u, 1, 0 } };
        ZcParFarkasResult r = zc_farkas_check_par_accesses(accs, ZC_PAR_MAX_ACCESSES + 1u, 0, 10);
        assert(r.status == ZC_PAR_CERT_INVALID);
    }

    printf("[PASS] test_farkas_dependency_verifier (10 affine race/conflict/witness suites)\n");
}

/* ============================================================================
 * Benchmark 5: Honest Real Multi-Core Speedup on Apple M1 (N = 4,000,000)
 * ============================================================================ */

static void bench_par_for_worker(int64_t chunk_lo, int64_t chunk_hi, uint32_t worker_id, void *raw_ctx) {
    (void)worker_id;
    uint64_t *out = (uint64_t *)raw_ctx;
    for (int64_t i = chunk_lo; i < chunk_hi; ++i) {
        out[i] = heavy_int_mix((uint64_t)i);
    }
}

static uint64_t bench_reduce_map(int64_t idx, void *ctx) {
    (void)ctx;
    return heavy_int_mix((uint64_t)idx);
}

static void print_ms_and_speedup(const char *label, uint32_t p, int64_t elapsed_ns, int64_t base_ns) {
    if (elapsed_ns <= 0) {
        elapsed_ns = 1;
    }
    int64_t ms_whole = elapsed_ns / INT64_C(1000000);
    int64_t ms_frac  = (elapsed_ns % INT64_C(1000000)) / INT64_C(1000);
    int64_t spd_x100 = (base_ns * 100 + elapsed_ns / 2) / elapsed_ns;
    printf("  %-14s P=%u : %4" PRId64 ".%03" PRId64 " ms  (speedup %" PRId64 ".%02" PRId64 "x)\n",
           label, p, ms_whole, ms_frac, spd_x100 / 100, spd_x100 % 100);
}

static int64_t median3_i64(int64_t a, int64_t b, int64_t c) {
    if (a > b) { int64_t t = a; a = b; b = t; }
    if (b > c) { int64_t t = b; b = c; c = t; }
    if (a > b) { int64_t t = a; a = b; b = t; }
    return b;
}

static void bench_multicore_speedup(void) {
    const uint32_t thread_counts[4] = { 1u, 2u, 4u, 8u };

    printf("\n[BENCH] Heavy Integer Mixing Kernel (N=%d, 24 rounds/elem, median of 3 runs):\n", BENCH_N);

    /* Full-buffer warmup so P=1 never pays OS first-touch page faults */
    zc_par_for_range(0, BENCH_N, 4096, 4u, bench_par_for_worker, g_bench_out);

    /* 5a. par for benchmark */
    int64_t base_parfor_ns = 0;
    uint64_t ref_parfor_xor = 0u;
    for (size_t t = 0u; t < 4u; ++t) {
        uint32_t p = thread_counts[t];
        int64_t runs[3];
        for (int r = 0; r < 3; ++r) {
            int64_t t0 = now_ns_utc();
            zc_par_for_range(0, BENCH_N, 4096, p, bench_par_for_worker, g_bench_out);
            int64_t t1 = now_ns_utc();
            runs[r] = t1 - t0;
        }
        int64_t dt = median3_i64(runs[0], runs[1], runs[2]);
        if (t == 0u) {
            base_parfor_ns = dt;
        }
        uint64_t chk = 0u;
        for (int64_t i = 0; i < BENCH_N; i += 1024) {
            chk ^= g_bench_out[i];
        }
        if (t == 0u) {
            ref_parfor_xor = chk;
        } else {
            assert(chk == ref_parfor_xor);
        }
        print_ms_and_speedup("par for", p, dt, base_parfor_ns);
    }

    /* 5b. par reduce(+) benchmark */
    int64_t base_reduce_ns = 0;
    uint64_t ref_reduce_sum = 0u;
    for (size_t t = 0u; t < 4u; ++t) {
        uint32_t p = thread_counts[t];
        int64_t runs[3];
        uint64_t sum = 0u;
        for (int r = 0; r < 3; ++r) {
            int64_t t0 = now_ns_utc();
            sum = zc_par_reduce_u64(0, BENCH_N, 4096, p, ZC_MONOID_ADD, bench_reduce_map, NULL);
            int64_t t1 = now_ns_utc();
            runs[r] = t1 - t0;
        }
        int64_t dt = median3_i64(runs[0], runs[1], runs[2]);
        if (t == 0u) {
            base_reduce_ns = dt;
            ref_reduce_sum = sum;
        } else {
            assert(sum == ref_reduce_sum);
        }
        print_ms_and_speedup("par reduce(+)", p, dt, base_reduce_ns);
    }

    printf("  bit-exact reduce(+) sum = 0x%016" PRIx64 "\n", ref_reduce_sum);
}

int main(void) {
    test_par_for_affine_multilane();
    test_par_reduce_bit_exact();
    test_red_black_stencil_2phase();
    test_farkas_dependency_verifier();
    bench_multicore_speedup();
    printf("\nALL C11 PAR_FOR TESTS & BENCHMARKS PASSED.\n");
    return 0;
}
