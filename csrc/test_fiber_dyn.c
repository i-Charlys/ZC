/* test_fiber_dyn.c — Exhaustive tests + honest benchmark for zc_fiber_dyn.h */
#if !defined(_WIN32) && !defined(_POSIX_C_SOURCE) && !defined(_DEFAULT_SOURCE)
#  define _POSIX_C_SOURCE 200809L
#endif

#include <assert.h>
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#include "zc_fiber_dyn.h"

/* Classical AoS tagged box for honest baseline comparison */
typedef struct TaggedBox {
    uint32_t tag; /* 0 = i64, 1 = f64 */
    uint32_t pad;
    union {
        int64_t i;
        double f;
    } u;
} TaggedBox;

static double now_ms(void) {
#if defined(_POSIX_C_SOURCE) && _POSIX_C_SOURCE >= 199309L
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec * 1000.0 + (double)ts.tv_nsec / 1e6;
#else
    return (double)clock() * 1000.0 / (double)CLOCKS_PER_SEC;
#endif
}

static uint64_t splitmix64(uint64_t *state) {
    uint64_t z = (*state += UINT64_C(0x9E3779B97F4A7C15));
    z = (z ^ (z >> 30)) * UINT64_C(0xBF58476D1CE4E5B9);
    z = (z ^ (z >> 27)) * UINT64_C(0x94D049BB133111EB);
    return z ^ (z >> 31);
}

static volatile double g_sink_f64 = 0.0;
static volatile int64_t g_sink_i64 = 0;

int main(void) {
#if defined(ZC_DYN_TAGGED16)
    const char *profile = "TAGGED16 (16 bytes, CompCert-safe)";
#else
    const char *profile = "COMPACT64 (8 bytes, NaN-boxed)";
#endif
    printf("=== ZC Fiber-Dyn C11 Test Suite [%s] ===\n", profile);
    printf("Dynamic OS page size: %zu bytes\n", zc_dyn_os_page_size());

    /* 1. Round-trips & zero-header type checks */
    ZcDynVal vnull = zc_dyn_null();
    ZcDynVal vbt = zc_dyn_from_bool(true);
    ZcDynVal vbf = zc_dyn_from_bool(false);
    ZcDynVal vip = zc_dyn_from_i64(42);
    ZcDynVal vin = zc_dyn_from_i64(-123456789);
    ZcDynVal vf = zc_dyn_from_f64(3.25);
    ZcDynVal vneg0 = zc_dyn_from_f64(-0.0);
    double neg_qnan = 0.0;
    uint64_t neg_qnan_bits = UINT64_C(0xFFF8123456789ABC);
    memcpy(&neg_qnan, &neg_qnan_bits, sizeof(neg_qnan));
    ZcDynVal vnan = zc_dyn_from_f64(neg_qnan);

    assert(zc_dyn_is_null(vnull));
    assert(zc_dyn_is_bool(vbt) && zc_dyn_as_bool(vbt) == true);
    assert(zc_dyn_is_bool(vbf) && zc_dyn_as_bool(vbf) == false);
    assert(zc_dyn_is_int(vip) && zc_dyn_as_i64(vip) == 42);
    assert(zc_dyn_is_int(vin) && zc_dyn_as_i64(vin) == -123456789);
    assert(zc_dyn_is_f64(vf) && zc_dyn_as_f64(vf) == 3.25);
    assert(zc_dyn_is_f64(vneg0) && zc_dyn_as_f64(vneg0) == 0.0);
    assert(zc_dyn_is_f64(vnan) && isnan(zc_dyn_as_f64(vnan)));

    /* Law bitmasks (honest: f64 is NOT associative!) */
    assert((zc_dyn_laws(vip) & ZC_LAW_ASSOC) != 0u);
    assert((zc_dyn_laws(vip) & ZC_LAW_COMM) != 0u);
    assert((zc_dyn_laws(vf) & ZC_LAW_ASSOC) == 0u);
    assert(zc_dyn_is_err(zc_dyn_add(vbt, vip)));

    /* Standalone Ringed-Space O(log n) scalar pow */
    ZcDynVal p2_20 = zc_dyn_pow(zc_dyn_from_i64(2), 20u);
    assert(zc_dyn_is_int(p2_20) && zc_dyn_as_i64(p2_20) == 1048576);
    ZcDynVal pf = zc_dyn_pow(zc_dyn_from_f64(1.5), 4u);
    assert(zc_dyn_is_f64(pf) && zc_dyn_as_f64(pf) == 5.0625);
    printf("[PASS] 1. Round-trips, canonical NaN, law bitmasks, scalar pow\n");

    /* 2. Generational Arena UAF rejection + Ringed-Space Mat2 / ModInt / Str */
    ZcDynArena arena;
    assert(zc_dyn_arena_init(&arena));

    ZcDynVal m1 = zc_dyn_arena_new_modint(&arena, 7u, UINT64_C(1000000007));
    assert((zc_dyn_laws(m1) & ZC_LAW_ASSOC) != 0u);
    ZcDynVal mpow = zc_dyn_arena_repeat_mul(&arena, m1, UINT64_C(1000000));
    uint64_t mv = 0u, mm = 0u;
    assert(zc_dyn_arena_get_modint(&arena, mpow, &mv, &mm));
    assert(mv == UINT64_C(880007888) && mm == UINT64_C(1000000007));
    assert(zc_dyn_arena_free_modint(&arena, m1));
    assert(!zc_dyn_arena_get_modint(&arena, m1, &mv, &mm)); /* UAF rejected by gen mismatch! */

    /* Dynamic Mat2 Fibonacci: F(10^9) mod (10^9+7) == 21 in ~30 multiplications! */
    ZcDynVal fib_mat = zc_dyn_arena_new_mat2(&arena, 1u, 1u, 1u, 0u, UINT64_C(1000000007));
    assert((zc_dyn_laws(fib_mat) & ZC_LAW_ASSOC) != 0u);
    assert((zc_dyn_laws(fib_mat) & ZC_LAW_COMM) == 0u);
    double t0 = now_ms();
    ZcDynVal fib_1e9 = zc_dyn_arena_repeat_mul(&arena, fib_mat, UINT64_C(1000000000));
    double t_fib_ms = now_ms() - t0;
    uint64_t fm[4], fmod = 0u;
    assert(zc_dyn_arena_get_mat2(&arena, fib_1e9, fm, &fmod));
    assert(fm[1] == UINT64_C(21));
    assert(zc_dyn_arena_free_mat2(&arena, fib_mat));
    assert(!zc_dyn_arena_get_mat2(&arena, fib_mat, fm, &fmod));

    /* Associative string repeat ("zc" * 1024 -> 2048 bytes, O(log n) doublings) */
    ZcDynVal s_zc = zc_dyn_arena_new_str(&arena, "zc", 2u);
    assert((zc_dyn_laws(s_zc) & ZC_LAW_ASSOC) != 0u);
    assert((zc_dyn_laws(s_zc) & ZC_LAW_COMM) == 0u);
    ZcDynVal s_rep = zc_dyn_arena_repeat_mul(&arena, s_zc, 1024u);
    const char *sp = NULL;
    size_t slen = 0u;
    assert(zc_dyn_arena_get_str(&arena, s_rep, &sp, &slen));
    assert(slen == 2048u && sp[0] == 'z' && sp[1] == 'c' && sp[2046] == 'z' && sp[2047] == 'c');
    assert(zc_dyn_arena_free_str(&arena, s_zc));
    assert(!zc_dyn_arena_get_str(&arena, s_zc, &sp, &slen));
    zc_dyn_arena_free(&arena);
    printf("[PASS] 2. Arena gen-UAF, ModInt 7^1e6=%llu, Mat2 Fib(10^9)=%llu (%.4f ms), Str*1024 len=%zu\n",
           (unsigned long long)mv, (unsigned long long)fm[1], t_fib_ms, slen);

    /* 3. DBSP O(1) incremental fiber sum exactness */
    ZcDynSeq dseq;
    zc_dynseq_init(&dseq);
    uint64_t rng = UINT64_C(0x123456789ABCDEF0);
    for (size_t i = 0u; i < 100000u; ++i) {
        int64_t x = (int64_t)(splitmix64(&rng) % 1000u) - 500;
        assert(zc_dynseq_push_i64(&dseq, x));
    }
    assert(zc_dynseq_sum_i64_dbsp(&dseq) == zc_dynseq_sum_i64_fiber(&dseq));
    for (size_t k = 0u; k < 1000u; ++k) {
        size_t idx = (size_t)(splitmix64(&rng) % 100000u);
        int64_t nv = (int64_t)(splitmix64(&rng) % 2000u) - 1000;
        assert(zc_dynseq_update_i64_delta(&dseq, idx, nv));
    }
    assert(zc_dynseq_sum_i64_dbsp(&dseq) == zc_dynseq_sum_i64_fiber(&dseq));
    zc_dynseq_free(&dseq);
    printf("[PASS] 3. DBSP O(1) incremental updates exact over 100k elems + 1000 mutations\n");

    /* 4. Honest Benchmark: 1M randomly shuffled heterogeneous elements (50% i64, 50% f64) */
    const size_t N = 1000000u;
    const int ITERS = 20;
    ZcDynSeq seq;
    zc_dynseq_init(&seq);
    TaggedBox *aos = (TaggedBox *)malloc(N * sizeof(TaggedBox));
    assert(aos != NULL);
    int64_t ref_i = 0;
    double ref_f = 0.0;
    rng = UINT64_C(0xCAFEBABEDEADBEEF);
    for (size_t i = 0u; i < N; ++i) {
        uint64_t r = splitmix64(&rng);
        if ((r & 1u) == 0u) {
            int64_t v = (int64_t)((r >> 1) & 0xFFu);
            assert(zc_dynseq_push_i64(&seq, v));
            aos[i].tag = 0u;
            aos[i].pad = 0u;
            aos[i].u.i = v;
            ref_i += v;
        } else {
            double v = (double)((r >> 1) & 0xFFu) * 0.25;
            assert(zc_dynseq_push_f64(&seq, v));
            aos[i].tag = 1u;
            aos[i].pad = 0u;
            aos[i].u.f = v;
            ref_f += v;
        }
    }
    double ref_num = (double)ref_i + ref_f;
    assert(zc_dynseq_sum_i64_fiber(&seq) == ref_i);
    assert(fabs(zc_dynseq_sum_numeric_fiber(&seq) - ref_num) < 1e-6);

    /* Benchmark AoS tagged box (unpredictable 50/50 branch per element) */
    double t_aos_0 = now_ms();
    double aos_sum = 0.0;
    for (int it = 0; it < ITERS; ++it) {
        int64_t ai = 0;
        double af = 0.0;
        for (size_t i = 0u; i < N; ++i) {
            if (aos[i].tag == 0u) {
                ai += aos[i].u.i;
            } else {
                af += aos[i].u.f;
            }
        }
        aos_sum = (double)ai + af;
        g_sink_f64 = aos_sum;
    }
    double aos_ms = now_ms() - t_aos_0;

    /* Benchmark Sheaf-Fibered ZcDynSeq (0 tags, 0 branches, pure contiguous SIMD) */
    double t_fib_0 = now_ms();
    double fib_sum = 0.0;
    for (int it = 0; it < ITERS; ++it) {
        fib_sum = zc_dynseq_sum_numeric_fiber(&seq);
        g_sink_f64 = fib_sum;
    }
    double fib_ms = now_ms() - t_fib_0;

    /* Benchmark DBSP O(1) read */
    double t_dbsp_0 = now_ms();
    int64_t ds = 0;
    for (int it = 0; it < ITERS; ++it) {
        ds = zc_dynseq_sum_i64_dbsp(&seq);
        g_sink_i64 = ds;
    }
    double dbsp_ms = now_ms() - t_dbsp_0;

    assert(fabs(aos_sum - fib_sum) < 1e-6);
    assert(ds == ref_i);
    printf("[BENCH] 1M shuffled hetero (50%% i64 / 50%% f64) x %d iters:\n", ITERS);
    printf("  AoS TaggedBox (16B/elem, branchy) : %7.2f ms\n", aos_ms);
    printf("  Sheaf-Fibered ZcDynSeq (tag-free) : %7.2f ms (%.2fx vs AoS)\n",
           fib_ms, fib_ms > 0.0 ? aos_ms / fib_ms : 0.0);
    printf("  DBSP O(1) i64 fiber accumulator   : %7.4f ms (sum=%lld)\n",
           dbsp_ms, (long long)ds);
    printf("  Runs compressed: %zu runs for %zu elems\n", seq.len_runs, seq.total_len);

    free(aos);
    zc_dynseq_free(&seq);
    printf("=== ALL FIBER-DYN C11 TESTS PASSED ===\n");
    return 0;
}
