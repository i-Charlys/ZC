/*
 * test_farkas_cert.c - Brique 9 Comprehensive C11 Verification Suite
 *                      (Zero Heap, Strict ISO C11, UBSan + ASan Clean)
 *
 * Tests:
 *   Suite 1: Exact Portable 128-bit Arithmetic & Overflow Edge Cases
 *   Suite 2: Positive Certificates (2D Stencil, Fractional Strided BCE, Overflow-Freedom,
 *            Disjoint Slices, Infeasible Dead Branches, 16D Polyhedron, m=0/d=0)
 *   Suite 3: Adversarial Forged / Corrupted Certificates (100% Rejection)
 */

#include <assert.h>
#include <limits.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>

#include "zcvid_farkas_cert.h"

/* =========================================================================
 * Suite 1: Portable Pure ISO C11 128-bit Exact Arithmetic Edge Cases
 * ========================================================================= */

static void suite_1_i128_exact_arithmetic(void) {
    /* INT64_MIN * INT64_MIN = +2^126 = (2^62) * 2^64 + 0 */
    ZcFarkasI128 mm = zc_farkas_i128_mul_i64(INT64_MIN, INT64_MIN);
    assert(mm.hi == (INT64_C(1) << 62));
    assert(mm.lo == 0u);

    /* INT64_MIN * INT64_MAX = -(2^63 * (2^63 - 1)) = -2^126 + 2^63 */
    ZcFarkasI128 mM = zc_farkas_i128_mul_i64(INT64_MIN, INT64_MAX);
    ZcFarkasI128 sum;
    assert(zc_farkas_i128_add(mm, mM, &sum));
    /* mm + mM = 2^63 = { hi = 0, lo = 2^63 } */
    assert(sum.hi == 0);
    assert(sum.lo == (UINT64_C(1) << 63));

    /* INT64_MAX * INT64_MAX = (2^63 - 1)^2 = 2^126 - 2^64 + 1 */
    ZcFarkasI128 MM = zc_farkas_i128_mul_i64(INT64_MAX, INT64_MAX);
    assert(MM.hi == (INT64_C(1) << 62) - 1);
    assert(MM.lo == 1u);

    /* Overflow check: 2 * mm = 2^127 overflows signed 128-bit */
    ZcFarkasI128 ov;
    assert(!zc_farkas_i128_add(mm, mm, &ov));

    /* Negation of INT128_MIN overflows; negation of INT128_MIN + 1 = INT128_MAX succeeds */
    ZcFarkasI128 i128_min = { INT64_MIN, 0u };
    assert(!zc_farkas_i128_neg(i128_min, &ov));

    ZcFarkasI128 i128_min_plus_1 = { INT64_MIN, 1u };
    ZcFarkasI128 i128_max;
    assert(zc_farkas_i128_neg(i128_min_plus_1, &i128_max));
    assert(i128_max.hi == INT64_MAX && i128_max.lo == UINT64_MAX);

    /* Carry cancellation at INT64_MIN boundary: {INT64_MIN, 1} + {-1, UINT64_MAX} = {INT64_MIN, 0} */
    ZcFarkasI128 neg1 = zc_farkas_i128_from_i64(-1);
    ZcFarkasI128 back_to_min;
    assert(zc_farkas_i128_add(i128_min_plus_1, neg1, &back_to_min));
    assert(zc_farkas_i128_eq(back_to_min, i128_min));

    /* Subtraction by INT128_MIN when result fits: -1 - (-2^127) = 2^127 - 1 = INT128_MAX */
    ZcFarkasI128 sub_res;
    assert(zc_farkas_i128_sub(neg1, i128_min, &sub_res));
    assert(zc_farkas_i128_eq(sub_res, i128_max));

    /* Subtraction overflow: 0 - (-2^127) = 2^127 overflows */
    assert(!zc_farkas_i128_sub(zc_farkas_i128_zero(), i128_min, &ov));

    printf("[PASS] Suite 1: Portable 128-bit exact arithmetic & overflow guards\n");
}

/* =========================================================================
 * Suite 2: Positive Certificates (All Domains + Live Concrete Evaluation)
 * ========================================================================= */

static void suite_2_positive_certificates(void) {
    /* 2a. 2D Stencil: (y + 1) * W + (x - 1) on 4D polyhedron [y, x, H, W]
     *     Constraints: -y <= -1, y - H <= -2, -x <= -1, x - W <= -1
     */
    const int64_t A_stencil[4 * 4] = {
        -1,  0,  0,  0,
         1,  0, -1,  0,
         0, -1,  0,  0,
         0,  1,  0, -1
    };
    const int64_t b_stencil[4] = { -1, -2, -1, -1 };
    const ZcFarkasPoly poly_stencil = { 4u, 4u, A_stencil, b_stencil };

    const int64_t c_y[4] = { 1, 0, 0, 0 };
    const int64_t c_x[4] = { 0, 1, 0, 0 };
    const int64_t c_H[4] = { 0, 0, 1, 0 };
    const int64_t c_W[4] = { 0, 0, 0, 1 };
    const ZcFarkasAffine row_expr = { c_y,  1 }; /* y + 1 */
    const ZcFarkasAffine col_expr = { c_x, -1 }; /* x - 1 */
    const ZcFarkasAffine h_expr   = { c_H,  0 }; /* H */
    const ZcFarkasAffine w_expr   = { c_W,  0 }; /* W */

    const int64_t p_rlo[4] = { 1, 0, 0, 0 };
    const int64_t p_rhi[4] = { 0, 1, 0, 0 };
    const int64_t p_clo[4] = { 0, 0, 1, 0 };
    const int64_t p_chi[4] = { 0, 0, 0, 1 };
    const ZcFarkasCert cert_rlo = { p_rlo, 1 };
    const ZcFarkasCert cert_rhi = { p_rhi, 1 };
    const ZcFarkasCert cert_clo = { p_clo, 1 };
    const ZcFarkasCert cert_chi = { p_chi, 1 };

    assert(zc_farkas_verify_2d_stencil(
        &poly_stencil, &cert_rlo, &cert_rhi, &cert_clo, &cert_chi,
        &row_expr, &col_expr, &h_expr, &w_expr) == ZC_FARKAS_OK);

    /* Concrete sanity sweep over 2D grid instances */
    for (int64_t H = 3; H <= 10; ++H) {
        for (int64_t W = 2; W <= 10; ++W) {
            for (int64_t y = 1; y <= H - 2; ++y) {
                for (int64_t x = 1; x <= W - 1; ++x) {
                    int64_t idx = (y + 1) * W + (x - 1);
                    assert(0 <= idx && idx < H * W);
                }
            }
        }
    }

    /* 2b. Strided access 2*i + 3*j + 1 with fractional Farkas witness (q = 2)
     *     Variables: [i, j, n]
     *     Constraints: -i <= 0, -j <= 0, 4*i + 6*j - 2*n <= -4
     */
    const int64_t A_stride[3 * 3] = {
        -1,  0,  0,
         0, -1,  0,
         4,  6, -2
    };
    const int64_t b_stride[3] = { 0, 0, -4 };
    const ZcFarkasPoly poly_stride = { 3u, 3u, A_stride, b_stride };
    const int64_t c_idx[3] = { 2, 3, 0 };
    const int64_t c_n[3]   = { 0, 0, 1 };
    const ZcFarkasAffine idx_expr = { c_idx, 1 };
    const ZcFarkasAffine n_expr   = { c_n,   0 };

    const int64_t p_slo[3] = { 2, 3, 0 };
    const int64_t p_shi[3] = { 0, 0, 1 };
    const ZcFarkasCert cert_slo = { p_slo, 1 };
    const ZcFarkasCert cert_shi = { p_shi, 2 }; /* fractional y_2 = 1/2 */

    assert(zc_farkas_verify_bce(
        &poly_stride, &cert_slo, &cert_shi, &idx_expr, &n_expr) == ZC_FARKAS_OK);

    /* Constant-length strided BCE: 0 <= 2*i + 3*j + 1 < 64
     * Constraints: -i <= 0, -j <= 0, 6*i <= 90 (i<=15), 9*j <= 96 (3j<=32) -> 2i+3j+1 <= 30+32+1 = 63 < 64
     * Fractional witness: p = [0, 0, 1, 1], q = 3 -> (1/3)*6i + (1/3)*9j = 2i + 3j <= (90+96)/3 = 62 -> +1 <= 63
     */
    const int64_t A_cstride[4 * 2] = {
        -1,  0,
         0, -1,
         6,  0,
         0,  9
    };
    const int64_t b_cstride[4] = { 0, 0, 90, 96 };
    const ZcFarkasPoly poly_cstride = { 4u, 2u, A_cstride, b_cstride };
    const int64_t c_cidx[2] = { 2, 3 };
    const ZcFarkasAffine cidx_expr = { c_cidx, 1 };
    const int64_t p_clo2[4] = { 2, 3, 0, 0 };
    const int64_t p_chi2[4] = { 0, 0, 1, 1 };
    const ZcFarkasCert cert_clo2 = { p_clo2, 1 };
    const ZcFarkasCert cert_chi2 = { p_chi2, 3 }; /* fractional denominator q = 3 */

    assert(zc_farkas_verify_bce_const(
        &poly_cstride, &cert_clo2, &cert_chi2, &cidx_expr, 1, 63, 64) == ZC_FARKAS_OK);

    /* 2c. Overflow-Freedom for i32 and i64 (including INT64_MIN boundary!)
     *     Constraint: -x <= 1000000000, x <= 1000000000 -> -2e9 <= 2*x <= 2e9 in [INT32_MIN, INT32_MAX]
     */
    const int64_t A_ov[2 * 1] = { -1, 1 };
    const int64_t b_ov[2] = { 1000000000, 1000000000 };
    const ZcFarkasPoly poly_ov = { 2u, 1u, A_ov, b_ov };
    const int64_t c_2x[1] = { 2 };
    const ZcFarkasAffine expr_2x = { c_2x, 0 };
    const int64_t p_ovlo[2] = { 2, 0 };
    const int64_t p_ovhi[2] = { 0, 2 };
    const ZcFarkasCert cert_ovlo = { p_ovlo, 1 };
    const ZcFarkasCert cert_ovhi = { p_ovhi, 1 };

    assert(zc_farkas_verify_no_overflow(
        &poly_ov, &cert_ovlo, &cert_ovhi, &expr_2x, INT32_MIN, INT32_MAX) == ZC_FARKAS_OK);
    assert(zc_farkas_verify_no_overflow(
        &poly_ov, &cert_ovlo, &cert_ovhi, &expr_2x, INT64_MIN, INT64_MAX) == ZC_FARKAS_OK);

    /* 2d. Disjoint slices: [0, mid) vs [mid, n) (r1_before_r2 = true) */
    const int64_t A_split[2 * 2] = {
        -1,  0,
         1, -1
    };
    const int64_t b_split[2] = { 0, 0 };
    const ZcFarkasPoly poly_split = { 2u, 2u, A_split, b_split };
    const int64_t c_z2[2]   = { 0, 0 };
    const int64_t c_mid[2]  = { 1, 0 };
    const int64_t c_n2[2]   = { 0, 1 };
    const ZcFarkasRange r_left  = { { c_z2,  0 }, { c_mid, 0 } };
    const ZcFarkasRange r_right = { { c_mid, 0 }, { c_n2,  0 } };
    const int64_t p_zero2[2] = { 0, 0 };
    const ZcFarkasCert cert_split = { p_zero2, 1 };

    assert(zc_farkas_verify_disjoint(
        &poly_split, &cert_split, &r_left, &r_right, true) == ZC_FARKAS_OK);

    /* Reverse-order disjoint slices: r1 = [2*i + 4, 2*i + 8), r2 = [0, 2*i + 2)
     * Under i >= 0, r2.hi = 2*i + 2 <= 2*i + 4 = r1.lo (r1_before_r2 = false)
     */
    const int64_t A_rev[1 * 1] = { -1 };
    const int64_t b_rev[1] = { 0 };
    const ZcFarkasPoly poly_rev = { 1u, 1u, A_rev, b_rev };
    const int64_t c_2i[1] = { 2 };
    const int64_t c_0i[1] = { 0 };
    const ZcFarkasRange r_hi = { { c_2i, 4 }, { c_2i, 8 } };
    const ZcFarkasRange r_lo = { { c_0i, 0 }, { c_2i, 2 } };
    const int64_t p_rev[1] = { 0 };
    const ZcFarkasCert cert_rev = { p_rev, 1 };

    assert(zc_farkas_verify_disjoint(
        &poly_rev, &cert_rev, &r_hi, &r_lo, false) == ZC_FARKAS_OK);

    /* Non-trivial constraint-dependent disjoint slices:
     * Variables: [a, b, c, d], constraints: b - c <= -1 (b < c) -> [a, b) disjoint from [c, d)
     */
    const int64_t A_sep[1 * 4] = { 0, 1, -1, 0 };
    const int64_t b_sep[1] = { -1 };
    const ZcFarkasPoly poly_sep = { 1u, 4u, A_sep, b_sep };
    const int64_t e0[4] = { 1, 0, 0, 0 };
    const int64_t e1[4] = { 0, 1, 0, 0 };
    const int64_t e2[4] = { 0, 0, 1, 0 };
    const int64_t e3[4] = { 0, 0, 0, 1 };
    const ZcFarkasRange s1 = { { e0, 0 }, { e1, 0 } };
    const ZcFarkasRange s2 = { { e2, 0 }, { e3, 0 } };
    const int64_t p_sep[1] = { 1 };
    const ZcFarkasCert cert_sep = { p_sep, 1 };

    assert(zc_farkas_verify_disjoint(
        &poly_sep, &cert_sep, &s1, &s2, true) == ZC_FARKAS_OK);

    /* 2e. Infeasible dead branches:
     *     (i) x + y <= 4 and -2*x - 2*y <= -9 -> p = [2, 1] gives 0 <= -1
     */
    const int64_t A_dead[2 * 2] = {
         1,  1,
        -2, -2
    };
    const int64_t b_dead[2] = { 4, -9 };
    const ZcFarkasPoly poly_dead = { 2u, 2u, A_dead, b_dead };
    const int64_t p_dead[2] = { 2, 1 };
    assert(zc_farkas_verify_infeasible(&poly_dead, p_dead) == ZC_FARKAS_OK);

    /*     (ii) 3-cycle infeasibility: x - y <= -1, y - z <= -1, z - x <= -1 */
    const int64_t A_cyc[3 * 3] = {
         1, -1,  0,
         0,  1, -1,
        -1,  0,  1
    };
    const int64_t b_cyc[3] = { -1, -1, -1 };
    const ZcFarkasPoly poly_cyc = { 3u, 3u, A_cyc, b_cyc };
    const int64_t p_cyc[3] = { 1, 1, 1 };
    assert(zc_farkas_verify_infeasible(&poly_cyc, p_cyc) == ZC_FARKAS_OK);

    /* 2f. High-dimensional polyhedron (d = 16, m = 32): 0 <= x_k <= 10 for all k,
     *     verify sum_{k=0}^{15} (k + 1) * x_k <= 10 * 136 = 1360 in O(1) stack!
     */
    int64_t A_16[32 * 16];
    int64_t b_16[32];
    int64_t c_16[16];
    int64_t p_lo16[32];
    int64_t p_hi16[32];
    for (size_t i = 0u; i < 32u * 16u; ++i) A_16[i] = 0;
    for (size_t k = 0u; k < 16u; ++k) {
        A_16[k * 16u + k] = -1;            b_16[k] = 0;
        A_16[(k + 16u) * 16u + k] = 1;     b_16[k + 16u] = 10;
        c_16[k] = (int64_t)(k + 1u);
        p_lo16[k] = (int64_t)(k + 1u);     p_lo16[k + 16u] = 0;
        p_hi16[k] = 0;                     p_hi16[k + 16u] = (int64_t)(k + 1u);
    }
    const ZcFarkasPoly poly_16 = { 32u, 16u, A_16, b_16 };
    const ZcFarkasAffine expr_16 = { c_16, 0 };
    const ZcFarkasCert cert_lo16 = { p_lo16, 1 };
    const ZcFarkasCert cert_hi16 = { p_hi16, 1 };
    assert(zc_farkas_verify_bce_const(
        &poly_16, &cert_lo16, &cert_hi16, &expr_16, 0, 1360, 1361) == ZC_FARKAS_OK);

    /* 2g. Boundary m = 0 (unconstrained) & d = 0 (constant system) */
    const ZcFarkasPoly poly_empty = { 0u, 2u, NULL, NULL };
    const int64_t c_zero2[2] = { 0, 0 };
    const ZcFarkasAffine expr_const5 = { c_zero2, 5 };
    const ZcFarkasCert cert_empty = { NULL, 1 };
    assert(zc_farkas_verify_upper(&poly_empty, &cert_empty, &expr_const5, 5) == ZC_FARKAS_OK);
    assert(zc_farkas_verify_lower(&poly_empty, &cert_empty, &expr_const5, 5) == ZC_FARKAS_OK);

    const int64_t b_0d[1] = { -1 };
    const int64_t p_0d[1] = { 1 };
    const ZcFarkasPoly poly_0d = { 1u, 0u, NULL, b_0d };
    assert(zc_farkas_verify_infeasible(&poly_0d, p_0d) == ZC_FARKAS_OK);

    /* 2h. Extreme INT64_MIN / cancelling-offset exactness (zero spurious 128-bit overflow!) */
    const int64_t A_cancel[2 * 1] = { 0, 0 };
    const int64_t b_cancel[2] = { -INT64_MAX, -INT64_MAX };
    const int64_t p_cancel[2] = { INT64_MAX, INT64_MAX };
    const int64_t c_zero1[1] = { 0 };
    const ZcFarkasPoly poly_cancel = { 2u, 1u, A_cancel, b_cancel };
    const ZcFarkasCert cert_cancel = { p_cancel, INT64_MAX };
    const ZcFarkasAffine e_negmax = { c_zero1, -INT64_MAX };
    const ZcFarkasAffine e_posmax = { c_zero1,  INT64_MAX };
    assert(zc_farkas_verify_upper(&poly_cancel, &cert_cancel, &e_negmax, -INT64_MAX) == ZC_FARKAS_OK);
    assert(zc_farkas_verify_lower(&poly_cancel, &cert_cancel, &e_posmax,  INT64_MAX) == ZC_FARKAS_OK);
    assert(zc_farkas_verify_affine_upper(&poly_cancel, &cert_cancel, &e_negmax, &e_negmax) == ZC_FARKAS_OK);

    /* Lower bound with c[0] == INT64_MIN, c0 == INT64_MIN, L == INT64_MIN */
    const int64_t A_imin[2 * 1] = { 1, 1 };
    const int64_t b_imin[2] = { 0, 0 };
    const int64_t p_imin[2] = { INT64_C(1) << 62, INT64_C(1) << 62 }; /* sum = 2^63 = -INT64_MIN */
    const int64_t c_imin[1] = { INT64_MIN };
    const ZcFarkasPoly poly_imin = { 2u, 1u, A_imin, b_imin };
    const ZcFarkasCert cert_imin = { p_imin, 1 };
    const ZcFarkasAffine e_imin = { c_imin, INT64_MIN };
    assert(zc_farkas_verify_lower(&poly_imin, &cert_imin, &e_imin, INT64_MIN) == ZC_FARKAS_OK);

    printf("[PASS] Suite 2: Positive certificates (2D stencil, fractional BCE, overflow, disjoint, dead branch, 16D, INT64_MIN)\n");
}

/* =========================================================================
 * Suite 3: Adversarial Forged / Corrupted Certificates (100% Rejection!)
 * ========================================================================= */

static void suite_3_adversarial_rejections(void) {
    /* Base valid problem: -i <= 0, i <= 9, verify i <= 9 with p = [0, 1], q = 1 */
    const int64_t A[2 * 1] = { -1, 1 };
    const int64_t b[2] = { 0, 9 };
    const ZcFarkasPoly poly = { 2u, 1u, A, b };
    const int64_t c[1] = { 1 };
    const ZcFarkasAffine expr = { c, 0 };

    /* 3a. Negative multiplier p[i] < 0 -> MUST REJECT */
    const int64_t p_neg[2] = { -1, 0 }; /* (-1)*(-1) = +1 matches c, dot(p,b)=0 <= 0! Forged! */
    const ZcFarkasCert cert_neg = { p_neg, 1 };
    assert(zc_farkas_verify_upper(&poly, &cert_neg, &expr, 0) == ZC_FARKAS_ERR_NEG_MULTIPLIER);

    /* 3b. Non-positive denominator q <= 0 -> MUST REJECT */
    const int64_t p_ok[2] = { 0, 1 };
    const ZcFarkasCert cert_q0   = { p_ok, 0 };
    const ZcFarkasCert cert_qneg = { p_ok, -1 };
    const ZcFarkasCert cert_qmin = { p_ok, INT64_MIN };
    assert(zc_farkas_verify_upper(&poly, &cert_q0,   &expr, 9) == ZC_FARKAS_ERR_BAD_DENOM);
    assert(zc_farkas_verify_upper(&poly, &cert_qneg, &expr, 9) == ZC_FARKAS_ERR_BAD_DENOM);
    assert(zc_farkas_verify_upper(&poly, &cert_qmin, &expr, 9) == ZC_FARKAS_ERR_BAD_DENOM);
    assert(zc_farkas_verify_lower(&poly, &cert_q0,   &expr, 0) == ZC_FARKAS_ERR_BAD_DENOM);
    assert(zc_farkas_verify_lower(&poly, &cert_qneg, &expr, 0) == ZC_FARKAS_ERR_BAD_DENOM);

    /* 3c. Off-by-1 b (b[1] = 10 instead of 9 breaks U = 9) -> MUST REJECT */
    const int64_t b_off1[2] = { 0, 10 };
    const ZcFarkasPoly poly_off1 = { 2u, 1u, A, b_off1 };
    const ZcFarkasCert cert_ok = { p_ok, 1 };
    assert(zc_farkas_verify_upper(&poly_off1, &cert_ok, &expr, 9) == ZC_FARKAS_ERR_RHS_VIOLATED);

    /* 3d. Off-by-1 U (trying to prove i <= 8 when b[1] = 9) -> MUST REJECT */
    assert(zc_farkas_verify_upper(&poly, &cert_ok, &expr, 8) == ZC_FARKAS_ERR_RHS_VIOLATED);

    /* 3e. Off-by-1 BCE len (U == len) or L < 0 -> MUST REJECT */
    const int64_t p_lo[2] = { 1, 0 };
    const ZcFarkasCert cert_lo = { p_lo, 1 };
    assert(zc_farkas_verify_bce_const(&poly, &cert_lo, &cert_ok, &expr, 0, 9, 9) == ZC_FARKAS_ERR_BOUND_INVALID);
    assert(zc_farkas_verify_bce_const(&poly, &cert_lo, &cert_ok, &expr, -1, 9, 10) == ZC_FARKAS_ERR_BOUND_INVALID);

    /* 3f. Mismatched row combination (p = [0, 2], q = 1 gives 2*i != 1*i) -> MUST REJECT */
    const int64_t p_badcomb[2] = { 0, 2 };
    const ZcFarkasCert cert_badcomb = { p_badcomb, 1 };
    assert(zc_farkas_verify_upper(&poly, &cert_badcomb, &expr, 100) == ZC_FARKAS_ERR_COMB_MISMATCH);

    /* 3g. Overlapping slices [0, mid + 1) vs [mid, n) -> MUST REJECT in both directions! */
    const int64_t A_split[2 * 2] = { -1, 0, 1, -1 };
    const int64_t b_split[2] = { 0, 0 };
    const ZcFarkasPoly poly_split = { 2u, 2u, A_split, b_split };
    const int64_t c_z2[2]  = { 0, 0 };
    const int64_t c_mid[2] = { 1, 0 };
    const int64_t c_n2[2]  = { 0, 1 };
    const ZcFarkasRange r_ov1 = { { c_z2,  0 }, { c_mid, 1 } }; /* [0, mid + 1) */
    const ZcFarkasRange r_ov2 = { { c_mid, 0 }, { c_n2,  0 } }; /* [mid, n) */
    const int64_t p_z2[2] = { 0, 0 };
    const ZcFarkasCert cert_z2 = { p_z2, 1 };
    assert(zc_farkas_verify_disjoint(&poly_split, &cert_z2, &r_ov1, &r_ov2, true) == ZC_FARKAS_ERR_RHS_VIOLATED);
    assert(zc_farkas_verify_disjoint(&poly_split, &cert_z2, &r_ov1, &r_ov2, false) == ZC_FARKAS_ERR_COMB_MISMATCH);

    /* 3h. Feasible polyhedron masquerading as infeasible -> MUST REJECT */
    const int64_t A_feas[2 * 2] = { 1, 1, -2, -2 };
    const int64_t b_feas[2] = { 4, -8 }; /* 2*4 + (-8) = 0, NOT < 0! (x=4, y=0 is feasible!) */
    const ZcFarkasPoly poly_feas = { 2u, 2u, A_feas, b_feas };
    const int64_t p_feas[2] = { 2, 1 };
    assert(zc_farkas_verify_infeasible(&poly_feas, p_feas) == ZC_FARKAS_ERR_RHS_VIOLATED);

    /* Non-zero row combination in infeasible check -> MUST REJECT */
    const int64_t p_nz[2] = { 1, 1 };
    assert(zc_farkas_verify_infeasible(&poly_feas, p_nz) == ZC_FARKAS_ERR_COMB_MISMATCH);

    /* Negative multiplier in infeasible check -> MUST REJECT */
    const int64_t p_inf_neg[2] = { -2, -1 };
    assert(zc_farkas_verify_infeasible(&poly_feas, p_inf_neg) == ZC_FARKAS_ERR_NEG_MULTIPLIER);

    /* Empty polyhedron m = 0 cannot be infeasible -> MUST REJECT */
    const ZcFarkasPoly poly_empty = { 0u, 1u, NULL, NULL };
    assert(zc_farkas_verify_infeasible(&poly_empty, NULL) == ZC_FARKAS_ERR_RHS_VIOLATED);

    /* 3i. Integer overflow attacks in certificate (signed 128-bit overflow!) -> MUST REJECT */
    /* Attack 1: dot(p, b) overflows 128-bit signed (4 * INT64_MAX^2 ~ 2^128 > 2^127 - 1) */
    const int64_t A_ov1[4 * 1] = { 0, 0, 0, 0 };
    const int64_t b_ov1[4] = { INT64_MAX, INT64_MAX, INT64_MAX, INT64_MAX };
    const int64_t p_ov1[4] = { INT64_MAX, INT64_MAX, INT64_MAX, INT64_MAX };
    const ZcFarkasPoly poly_ov1 = { 4u, 1u, A_ov1, b_ov1 };
    const int64_t c_z1[1] = { 0 };
    const ZcFarkasAffine expr_z1 = { c_z1, 0 };
    const ZcFarkasCert cert_ov1 = { p_ov1, 1 };
    assert(zc_farkas_verify_upper(&poly_ov1, &cert_ov1, &expr_z1, 0) == ZC_FARKAS_ERR_OVERFLOW);
    assert(zc_farkas_verify_infeasible(&poly_ov1, p_ov1) == ZC_FARKAS_ERR_OVERFLOW);

    /* Attack 2: column combination sum p[i] * A[i, 0] overflows 128-bit signed */
    const int64_t A_ov2[4 * 1] = { INT64_MAX, INT64_MAX, INT64_MAX, INT64_MAX };
    const int64_t b_ov2[4] = { 0, 0, 0, 0 };
    const ZcFarkasPoly poly_ov2 = { 4u, 1u, A_ov2, b_ov2 };
    assert(zc_farkas_verify_upper(&poly_ov2, &cert_ov1, &expr_z1, 0) == ZC_FARKAS_ERR_OVERFLOW);

    /* Attack 3: pb + q * (c0 - U) genuinely overflows 128-bit signed
     * p = [INT64_MAX, INT64_MAX], b = [INT64_MAX, INT64_MAX] -> pb = 2 * (2^63-1)^2 < 2^127
     * q = INT64_MAX, c0 = INT64_MAX, U = 0 -> q * (c0 - U) = (2^63-1)^2
     * pb + q * (c0 - U) = 3 * (2^63-1)^2 > 2^127 - 1 -> OVERFLOW!
     */
    const int64_t A_ov3[2 * 1] = { 0, 0 };
    const int64_t b_ov3[2] = { INT64_MAX, INT64_MAX };
    const int64_t p_ov3[2] = { INT64_MAX, INT64_MAX };
    const ZcFarkasPoly poly_ov3 = { 2u, 1u, A_ov3, b_ov3 };
    const ZcFarkasAffine expr_ov3 = { c_z1, INT64_MAX };
    const ZcFarkasCert cert_ov3 = { p_ov3, INT64_MAX };
    assert(zc_farkas_verify_upper(&poly_ov3, &cert_ov3, &expr_ov3, 0) == ZC_FARKAS_ERR_OVERFLOW);

    /* Attack 4: NULL pointers (including unused range endpoints) & m*d overflow -> MUST REJECT */
    assert(zc_farkas_verify_upper(NULL, &cert_ok, &expr, 9) == ZC_FARKAS_ERR_INVALID_ARG);
    assert(zc_farkas_verify_upper(&poly, NULL, &expr, 9) == ZC_FARKAS_ERR_INVALID_ARG);
    assert(zc_farkas_verify_upper(&poly, &cert_ok, NULL, 9) == ZC_FARKAS_ERR_INVALID_ARG);
    const ZcFarkasRange r_null_lo = { { NULL, 0 }, { c_mid, 0 } };
    const ZcFarkasRange r_null_hi = { { c_mid, 0 }, { NULL, 0 } };
    assert(zc_farkas_verify_disjoint(&poly_split, &cert_z2, &r_null_lo, &r_ov2, true) == ZC_FARKAS_ERR_INVALID_ARG);
    assert(zc_farkas_verify_disjoint(&poly_split, &cert_z2, &r_ov1, &r_null_hi, true) == ZC_FARKAS_ERR_INVALID_ARG);
    assert(zc_farkas_verify_disjoint(NULL, &cert_z2, &r_ov1, &r_ov2, true) == ZC_FARKAS_ERR_INVALID_ARG);
    const ZcFarkasPoly poly_badmd = { SIZE_MAX / 2u + 1u, 4u, A, b };
    assert(zc_farkas_verify_upper(&poly_badmd, &cert_ok, &expr, 9) == ZC_FARKAS_ERR_OVERFLOW);

    /* Attack 5: Corrupted 2D stencil (col upper bound off by 1: x <= W instead of x <= W - 1) */
    const int64_t A_st_bad[4 * 4] = {
        -1,  0,  0,  0,
         1,  0, -1,  0,
         0, -1,  0,  0,
         0,  1,  0, -1
    };
    const int64_t b_st_bad[4] = { -1, -2, -1, 0 }; /* x - W <= 0 allows x = W -> col = W-1 still OK?
                                                    * Wait: col_expr = x + 0 = x! Let's test col_expr = x! */
    const ZcFarkasPoly poly_st_bad = { 4u, 4u, A_st_bad, b_st_bad };
    const int64_t c_y[4] = { 1, 0, 0, 0 };
    const int64_t c_x[4] = { 0, 1, 0, 0 };
    const int64_t c_H[4] = { 0, 0, 1, 0 };
    const int64_t c_W[4] = { 0, 0, 0, 1 };
    const ZcFarkasAffine r_e = { c_y, 1 };
    const ZcFarkasAffine c_e_oob = { c_x, 0 }; /* x can equal W -> OOB! */
    const ZcFarkasAffine h_e = { c_H, 0 };
    const ZcFarkasAffine w_e = { c_W, 0 };
    const int64_t p0[4] = { 1, 0, 0, 0 };
    const int64_t p1[4] = { 0, 1, 0, 0 };
    const int64_t p2[4] = { 0, 0, 1, 0 };
    const int64_t p3[4] = { 0, 0, 0, 1 };
    const ZcFarkasCert cr0 = { p0, 1 }, cr1 = { p1, 1 }, cc0 = { p2, 1 }, cc1 = { p3, 1 };
    assert(zc_farkas_verify_2d_stencil(
        &poly_st_bad, &cr0, &cr1, &cc0, &cc1, &r_e, &c_e_oob, &h_e, &w_e) == ZC_FARKAS_ERR_RHS_VIOLATED);

    printf("[PASS] Suite 3: Adversarial forged/corrupted certificates (100%% rejected)\n");
}

int main(void) {
    suite_1_i128_exact_arithmetic();
    suite_2_positive_certificates();
    suite_3_adversarial_rejections();
    printf("ALL BRIQUE 9 C11 FARKAS CERTIFICATE TESTS PASSED!\n");
    return 0;
}
