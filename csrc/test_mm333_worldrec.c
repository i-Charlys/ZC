/*
 * Standalone verification test for zc_mm333_worldrec.h (Wave 8 <3,3,3> Rank-23):
 *   - W1-55 (23 mults, 55 adds, zero basis change)
 *   - KS-51 (23 mults, 51 inner adds, unimodular GL(9,Z)^3 basis change)
 *
 * Pure ISO C11, zero malloc, zero float, -Wall -Wextra -Wpedantic -Werror & UBSan clean.
 */

#include <assert.h>
#include <stdint.h>
#include <stdio.h>

#include "zc_mm333_worldrec.h"

static uint64_t g_rng = UINT64_C(0x9E3779B97F4A7C15);

static uint64_t rng_next(void) {
    uint64_t x = g_rng;
    x ^= x >> 12u;
    x ^= x << 25u;
    x ^= x >> 27u;
    g_rng = x;
    return x * UINT64_C(0x2545F4914F6CDD1D);
}

static int64_t rng_i64_small(int64_t bound) {
    uint64_t span = (uint64_t)(2 * bound + 1);
    return (int64_t)(rng_next() % span) - bound;
}

int main(void) {
    /* 1. int64_t: 10,000 random 3x3 matrices (W1-55 & KS-51 vs Naive 27-mult) */
    for (int t = 0; t < 10000; ++t) {
        int64_t a[9], b[9], c_ref[9], c_w1[9], c_ks[9];
        for (int i = 0; i < 9; ++i) {
            a[i] = rng_i64_small(100);
            b[i] = rng_i64_small(100);
        }
        zc_wr_mm333_naive_i64(a, b, c_ref);
        zc_wr_mm333_w1_55_i64(a, b, c_w1);
        zc_wr_mm333_ks51_full_i64(a, b, c_ks);
        for (int i = 0; i < 9; ++i) {
            assert(c_w1[i] == c_ref[i]);
            assert(c_ks[i] == c_ref[i]);
        }
    }

    /* 2. Non-commutative Mat2(Z): 1,000 random 3x3 block matrices */
    for (int t = 0; t < 1000; ++t) {
        ZcWrMat2 a[9], b[9], c_ref[9], c_w1[9], c_ks[9];
        for (int i = 0; i < 9; ++i) {
            for (int k = 0; k < 4; ++k) {
                a[i].m[k] = rng_i64_small(20);
                b[i].m[k] = rng_i64_small(20);
            }
        }
        zc_wr_mm333_naive_mat2(a, b, c_ref);
        zc_wr_mm333_w1_55_mat2(a, b, c_w1);
        zc_wr_mm333_ks51_full_mat2(a, b, c_ks);
        for (int i = 0; i < 9; ++i) {
            assert(zc_wr_mat2_eq(&c_w1[i], &c_ref[i]));
            assert(zc_wr_mat2_eq(&c_ks[i], &c_ref[i]));
        }
    }

    /* 3. Poly32 Z[x]/(x^32): 200 random 3x3 polynomial matrices */
    for (int t = 0; t < 200; ++t) {
        ZcWrPoly32 a[9], b[9], c_ref[9], c_ks[9];
        for (int i = 0; i < 9; ++i) {
            for (int k = 0; k < 32; ++k) {
                a[i].c[k] = rng_i64_small(10);
                b[i].c[k] = rng_i64_small(10);
            }
        }
        zc_wr_mm333_naive_poly32(a, b, c_ref);
        zc_wr_mm333_ks51_full_poly32(a, b, c_ks);
        for (int i = 0; i < 9; ++i) {
            assert(zc_wr_poly32_eq(&c_ks[i], &c_ref[i]));
        }
    }

    printf("[PASS] test_mm333_worldrec: W1-55 & KS-51 verified (10000 i64, 1000 non-comm Mat2, 200 Poly32)\n");
    return 0;
}
