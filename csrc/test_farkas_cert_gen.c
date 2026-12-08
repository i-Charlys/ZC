/*
 * test_farkas_cert_gen.c - Verification Suite for Lean-4-Generated C11 Farkas Verifier
 *                          (csrc/zcvid_farkas_cert_gen.h <- lean4/ZcvidFarkasCertGen.lean)
 *
 * Guardrails:
 *   - Strict ISO C11 (-std=c11 -O3 -Wall -Wextra -Werror -Wpedantic -UNDEBUG)
 *   - Zero heap allocations (no malloc/calloc/realloc/free)
 *   - UBSan + ASan clean
 *
 * Suites:
 *   1. Portable 128-bit exact arithmetic & overflow boundary guards
 *   2. Positive certificates across all generated APIs + coexistence with zcvid_farkas_cert.h
 *   3. Adversarial forged / corrupted / overflowing certificates (100% rejected)
 *   4. Verbatim real certificates emitted by `bin/zc --emit-proof-cert` on
 *      `examples/11_zc_beyond_c_breakthroughs.zc` (const BCE, parametric BCE,
 *      2D stencil, upper bound, disjoint slices) + adversarial off-by-1 tampering
 */

#include <assert.h>
#include <limits.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>

#include "zcvid_farkas_cert.h"
#include "zcvid_farkas_cert_gen.h"

/* =========================================================================
 * Suite 1: Portable 128-bit Exact Arithmetic & Overflow Guards
 * ========================================================================= */

static void suite_1_i128_arithmetic(void) {
    ZcFarkasGenI128 mm = zc_farkas_gen_i128_mul_i64(INT64_MIN, INT64_MIN);
    assert(mm.hi == (INT64_C(1) << 62));
    assert(mm.lo == 0u);

    ZcFarkasGenI128 mM = zc_farkas_gen_i128_mul_i64(INT64_MIN, INT64_MAX);
    ZcFarkasGenI128 sum;
    assert(zc_farkas_gen_i128_add(mm, mM, &sum));
    assert(sum.hi == 0 && sum.lo == (UINT64_C(1) << 63));

    ZcFarkasGenI128 ov;
    assert(!zc_farkas_gen_i128_add(mm, mm, &ov));

    ZcFarkasGenI128 i128_min = { INT64_MIN, 0u };
    assert(!zc_farkas_gen_i128_neg(i128_min, &ov));

    ZcFarkasGenI128 i128_min_p1 = { INT64_MIN, 1u };
    ZcFarkasGenI128 i128_max;
    assert(zc_farkas_gen_i128_neg(i128_min_p1, &i128_max));
    assert(i128_max.hi == INT64_MAX && i128_max.lo == UINT64_MAX);

    assert(!zc_farkas_gen_i128_sub(zc_farkas_gen_i128_zero(), i128_min, &ov));

    /* Boundary tests for zc_farkas_gen_sub_i64_borrow at b == INT64_MIN, borrow in {0, 1} */
    int64_t hi_out = 0;
    assert(!zc_farkas_gen_sub_i64_borrow(0, INT64_MIN, 0u, &hi_out));
    assert(zc_farkas_gen_sub_i64_borrow(0, INT64_MIN, 1u, &hi_out) && hi_out == INT64_MAX);
    assert(zc_farkas_gen_sub_i64_borrow(-1, INT64_MIN, 0u, &hi_out) && hi_out == INT64_MAX);
    assert(zc_farkas_gen_sub_i64_borrow(-1, INT64_MIN, 1u, &hi_out) && hi_out == INT64_MAX - 1);
    assert(!zc_farkas_gen_sub_i64_borrow(1, INT64_MIN, 1u, &hi_out));
    assert(zc_farkas_gen_sub_i64_borrow(INT64_MIN, INT64_MIN, 0u, &hi_out) && hi_out == 0);
    assert(zc_farkas_gen_sub_i64_borrow(INT64_MIN, INT64_MIN, 1u, &hi_out) && hi_out == -1);
    /* b == INT64_MAX, borrow == 1 -> nb = -INT64_MAX - 1 == INT64_MIN */
    assert(zc_farkas_gen_sub_i64_borrow(0, INT64_MAX, 1u, &hi_out) && hi_out == INT64_MIN);
    assert(!zc_farkas_gen_sub_i64_borrow(-1, INT64_MAX, 1u, &hi_out));
    /* Full 128-bit sub crossing borrow at {0, 0} - {INT64_MIN, 1} == {INT64_MAX, UINT64_MAX} */
    ZcFarkasGenI128 sub_ok;
    assert(zc_farkas_gen_i128_sub(zc_farkas_gen_i128_zero(), i128_min_p1, &sub_ok));
    assert(sub_ok.hi == INT64_MAX && sub_ok.lo == UINT64_MAX);
    /* Carry boundary at INT64_MAX + (-1) + carry=1 == INT64_MAX and INT64_MAX + 0 + carry=1 overflow */
    assert(zc_farkas_gen_add_i64_carry(-1, INT64_MAX, 1u, &hi_out) && hi_out == INT64_MAX);
    assert(!zc_farkas_gen_add_i64_carry(0, INT64_MAX, 1u, &hi_out));

    printf("[PASS] Suite 1: Lean-generated 128-bit exact arithmetic & overflow guards\n");
}

/* =========================================================================
 * Suite 2: Positive Certificates Across All Generated APIs
 * ========================================================================= */

static void suite_2_positive_certificates(void) {
    /* 2a. Fractional strided parametric BCE: 0 <= 2*i + 3*j + 1 < n (q = 2) */
    const int64_t A_stride[3 * 3] = {
        -1,  0,  0,
         0, -1,  0,
         4,  6, -2
    };
    const int64_t b_stride[3] = { 0, 0, -4 };
    const ZcFarkasGenPoly poly_stride = { 3u, 3u, A_stride, b_stride };
    const int64_t c_idx[3] = { 2, 3, 0 };
    const int64_t c_n[3]   = { 0, 0, 1 };
    const ZcFarkasGenAffine idx_expr = { c_idx, 1 };
    const ZcFarkasGenAffine n_expr   = { c_n,   0 };
    const int64_t p_lo[3] = { 2, 3, 0 };
    const int64_t p_hi[3] = { 0, 0, 1 };
    const ZcFarkasGenCert cert_lo = { p_lo, 1 };
    const ZcFarkasGenCert cert_hi = { p_hi, 2 };
    assert(zc_farkas_gen_verify_bce(
        &poly_stride, &cert_lo, &cert_hi, &idx_expr, &n_expr) == ZC_FARKAS_GEN_OK);

    /* 2b. Constant-length BCE with fractional q = 3: 0 <= 2*i + 3*j + 1 < 64 */
    const int64_t A_c[4 * 2] = { -1, 0, 0, -1, 6, 0, 0, 9 };
    const int64_t b_c[4] = { 0, 0, 90, 96 };
    const ZcFarkasGenPoly poly_c = { 4u, 2u, A_c, b_c };
    const int64_t c_c[2] = { 2, 3 };
    const ZcFarkasGenAffine expr_c = { c_c, 1 };
    const int64_t p_clo[4] = { 2, 3, 0, 0 };
    const int64_t p_chi[4] = { 0, 0, 1, 1 };
    const ZcFarkasGenCert c_lo = { p_clo, 1 };
    const ZcFarkasGenCert c_hi = { p_chi, 3 };
    assert(zc_farkas_gen_verify_bce_const(
        &poly_c, &c_lo, &c_hi, &expr_c, 64) == ZC_FARKAS_GEN_OK);

    /* 2c. Infeasible dead branch: x + y <= 4 and -2*x - 2*y <= -9 */
    const int64_t A_dead[2 * 2] = { 1, 1, -2, -2 };
    const int64_t b_dead[2] = { 4, -9 };
    const ZcFarkasGenPoly poly_dead = { 2u, 2u, A_dead, b_dead };
    const int64_t p_dead[2] = { 2, 1 };
    assert(zc_farkas_gen_verify_infeasible(&poly_dead, p_dead) == ZC_FARKAS_GEN_OK);

    /* 2d. Empty polyhedron (m = 0) & degenerate (m > 0, d = 0) and (m = 0, d > 0) polyhedra */
    const ZcFarkasGenPoly poly_empty = { 0u, 0u, NULL, NULL };
    const ZcFarkasGenAffine expr_4095 = { NULL, 4095 };
    const ZcFarkasGenCert cert_empty = { NULL, 1 };
    assert(zc_farkas_gen_verify_bce_const(
        &poly_empty, &cert_empty, &cert_empty, &expr_4095, 4096) == ZC_FARKAS_GEN_OK);
    const ZcFarkasGenCert cert_qmax = { NULL, INT64_MAX };
    const ZcFarkasGenAffine expr_imax_m1 = { NULL, INT64_MAX - 1 };
    const ZcFarkasGenAffine expr_imax = { NULL, INT64_MAX };
    assert(zc_farkas_gen_verify_bce_const(
        &poly_empty, &cert_qmax, &cert_qmax, &expr_imax_m1, INT64_MAX) == ZC_FARKAS_GEN_OK);
    assert(zc_farkas_gen_verify_bce_const(
        &poly_empty, &cert_qmax, &cert_qmax, &expr_imax, INT64_MIN) == ZC_FARKAS_GEN_ERR_RHS_VIOLATED);
    const int64_t b_m2d0[2] = { -1, 0 };
    const int64_t p_m2d0[2] = { 1, 0 };
    const ZcFarkasGenPoly poly_m2d0 = { 2u, 0u, NULL, b_m2d0 };
    assert(zc_farkas_gen_verify_infeasible(&poly_m2d0, p_m2d0) == ZC_FARKAS_GEN_OK);
    const int64_t c_m0d2[2] = { 0, 0 };
    const ZcFarkasGenPoly poly_m0d2 = { 0u, 2u, NULL, NULL };
    const ZcFarkasGenAffine expr_m0d2 = { c_m0d2, 7 };
    assert(zc_farkas_gen_verify_upper(&poly_m0d2, &cert_empty, &expr_m0d2, 7) == ZC_FARKAS_GEN_OK);

    /* 2e. Direct verify_affine_le_shifted (positive/zero/negative delta) & verify_disjoint (r1_before_r2 = false) */
    const int64_t A_sh[2 * 2] = { 1, -1, -1, 0 };
    const int64_t b_sh[2] = { -5, 0 };
    const ZcFarkasGenPoly poly_sh = { 2u, 2u, A_sh, b_sh }; /* x - y <= -5, x >= 0 */
    const int64_t c_x[2] = { 1, 0 };
    const int64_t c_y[2] = { 0, 1 };
    const ZcFarkasGenAffine ex = { c_x, 0 };
    const ZcFarkasGenAffine ey = { c_y, 0 };
    const int64_t p_sh[2] = { 1, 0 };
    const ZcFarkasGenCert cert_sh = { p_sh, 1 };
    assert(zc_farkas_gen_verify_affine_le_shifted(&poly_sh, &cert_sh, &ex, &ey, 5) == ZC_FARKAS_GEN_OK);
    assert(zc_farkas_gen_verify_affine_le_shifted(&poly_sh, &cert_sh, &ex, &ey, -3) == ZC_FARKAS_GEN_OK);
    assert(zc_farkas_gen_verify_affine_le_shifted(&poly_sh, &cert_sh, &ex, &ey, 6) == ZC_FARKAS_GEN_ERR_RHS_VIOLATED);
    /* Disjoint with r1_before_r2 == false: r2 = [0, x) strictly before r1 = [y, y + 10) */
    const ZcFarkasGenAffine e_zero = { c_m0d2, 0 };
    const ZcFarkasGenAffine ey10 = { c_y, 10 };
    const ZcFarkasGenRange r1_after = { ey, ey10 };
    const ZcFarkasGenRange r2_before = { e_zero, ex };
    assert(zc_farkas_gen_verify_disjoint(&poly_sh, &cert_sh, &r1_after, &r2_before, false) == ZC_FARKAS_GEN_OK);
    const ZcFarkasGenRange r2_overlap = { e_zero, { c_x, 6 } };
    assert(zc_farkas_gen_verify_disjoint(&poly_sh, &cert_sh, &r1_after, &r2_overlap, false) == ZC_FARKAS_GEN_ERR_RHS_VIOLATED);

    /* 2f. Extreme INT64_MIN boundary in verify_lower (zero UB) */
    const int64_t A_imin[2 * 1] = { 1, 1 };
    const int64_t b_imin[2] = { 0, 0 };
    const int64_t p_imin[2] = { INT64_C(1) << 62, INT64_C(1) << 62 };
    const int64_t c_imin[1] = { INT64_MIN };
    const ZcFarkasGenPoly poly_imin = { 2u, 1u, A_imin, b_imin };
    const ZcFarkasGenCert cert_imin = { p_imin, 1 };
    const ZcFarkasGenAffine e_imin = { c_imin, INT64_MIN };
    assert(zc_farkas_gen_verify_lower(&poly_imin, &cert_imin, &e_imin, INT64_MIN) == ZC_FARKAS_GEN_OK);

    /* 2f. Cross-check parity against hand-written zcvid_farkas_cert.h */
    const ZcFarkasPoly hw_poly = { 3u, 3u, A_stride, b_stride };
    const ZcFarkasAffine hw_idx = { c_idx, 1 };
    const ZcFarkasAffine hw_n   = { c_n,   0 };
    const ZcFarkasCert hw_lo = { p_lo, 1 };
    const ZcFarkasCert hw_hi = { p_hi, 2 };
    assert(zc_farkas_verify_bce(&hw_poly, &hw_lo, &hw_hi, &hw_idx, &hw_n) == ZC_FARKAS_OK);

    printf("[PASS] Suite 2: Positive certificates & header coexistence verified\n");
}

/* =========================================================================
 * Suite 3: Adversarial Forged / Corrupted Certificates (100% Rejection)
 * ========================================================================= */

static void suite_3_adversarial_rejections(void) {
    const int64_t A[2 * 1] = { -1, 1 };
    const int64_t b[2] = { 0, 9 };
    const ZcFarkasGenPoly poly = { 2u, 1u, A, b };
    const int64_t c[1] = { 1 };
    const ZcFarkasGenAffine expr = { c, 0 };
    const int64_t p_ok[2] = { 0, 1 };
    const int64_t p_lo[2] = { 1, 0 };
    const ZcFarkasGenCert cert_ok = { p_ok, 1 };
    const ZcFarkasGenCert cert_lo = { p_lo, 1 };

    /* 3a. Negative multiplier */
    const int64_t p_neg[2] = { -1, 0 };
    const ZcFarkasGenCert cert_neg = { p_neg, 1 };
    assert(zc_farkas_gen_verify_upper(&poly, &cert_neg, &expr, 0) == ZC_FARKAS_GEN_ERR_NEG_MULTIPLIER);

    /* 3b. Bad denominator q <= 0 */
    const ZcFarkasGenCert cert_q0 = { p_ok, 0 };
    const ZcFarkasGenCert cert_qneg = { p_ok, -3 };
    const ZcFarkasGenCert cert_qmin = { p_ok, INT64_MIN };
    assert(zc_farkas_gen_verify_upper(&poly, &cert_q0, &expr, 9) == ZC_FARKAS_GEN_ERR_BAD_DENOM);
    assert(zc_farkas_gen_verify_upper(&poly, &cert_qneg, &expr, 9) == ZC_FARKAS_GEN_ERR_BAD_DENOM);
    assert(zc_farkas_gen_verify_upper(&poly, &cert_qmin, &expr, 9) == ZC_FARKAS_GEN_ERR_BAD_DENOM);
    assert(zc_farkas_gen_verify_lower(&poly, &cert_q0, &expr, 0) == ZC_FARKAS_GEN_ERR_BAD_DENOM);

    /* 3c. Off-by-1 U and off-by-1 BCE len */
    assert(zc_farkas_gen_verify_upper(&poly, &cert_ok, &expr, 8) == ZC_FARKAS_GEN_ERR_RHS_VIOLATED);
    assert(zc_farkas_gen_verify_bce_const(&poly, &cert_lo, &cert_ok, &expr, 9) == ZC_FARKAS_GEN_ERR_RHS_VIOLATED);
    assert(zc_farkas_gen_verify_bce_const(&poly, &cert_lo, &cert_ok, &expr, 10) == ZC_FARKAS_GEN_OK);

    /* 3d. Mismatched row combination */
    const int64_t p_bad[2] = { 0, 2 };
    const ZcFarkasGenCert cert_bad = { p_bad, 1 };
    assert(zc_farkas_gen_verify_upper(&poly, &cert_bad, &expr, 100) == ZC_FARKAS_GEN_ERR_COMB_MISMATCH);

    /* 3e. Feasible polyhedron masquerading as infeasible + empty & comb mismatch */
    const int64_t A_feas[2 * 2] = { 1, 1, -2, -2 };
    const int64_t b_feas[2] = { 4, -8 };
    const ZcFarkasGenPoly poly_feas = { 2u, 2u, A_feas, b_feas };
    const int64_t p_feas[2] = { 2, 1 };
    assert(zc_farkas_gen_verify_infeasible(&poly_feas, p_feas) == ZC_FARKAS_GEN_ERR_RHS_VIOLATED);
    const int64_t p_feas_bad[2] = { 1, 1 };
    assert(zc_farkas_gen_verify_infeasible(&poly_feas, p_feas_bad) == ZC_FARKAS_GEN_ERR_COMB_MISMATCH);
    const ZcFarkasGenPoly poly_empty0 = { 0u, 0u, NULL, NULL };
    assert(zc_farkas_gen_verify_infeasible(&poly_empty0, NULL) == ZC_FARKAS_GEN_ERR_RHS_VIOLATED);

    /* 3f. 128-bit overflow attack (dot_pb AND affine_le_shifted diff + q*delta overflow) */
    const int64_t A_ov[4 * 1] = { 0, 0, 0, 0 };
    const int64_t b_ov[4] = { INT64_MAX, INT64_MAX, INT64_MAX, INT64_MAX };
    const int64_t p_ov[4] = { INT64_MAX, INT64_MAX, INT64_MAX, INT64_MAX };
    const ZcFarkasGenPoly poly_ov = { 4u, 1u, A_ov, b_ov };
    const int64_t c_z1[1] = { 0 };
    const ZcFarkasGenAffine e_z1 = { c_z1, 0 };
    const ZcFarkasGenCert cert_ov = { p_ov, 1 };
    assert(zc_farkas_gen_verify_upper(&poly_ov, &cert_ov, &e_z1, 0) == ZC_FARKAS_GEN_ERR_OVERFLOW);
    const ZcFarkasGenCert cert_qmax_empty = { NULL, INT64_MAX };
    const ZcFarkasGenAffine e_cmax = { NULL, INT64_MAX };
    const ZcFarkasGenAffine e_cmin = { NULL, INT64_MIN };
    assert(zc_farkas_gen_verify_affine_le_shifted(
        &poly_empty0, &cert_qmax_empty, &e_cmax, &e_cmin, INT64_MAX) == ZC_FARKAS_GEN_ERR_OVERFLOW);

    /* 3g. NULL pointer (including upfront consistency on compound APIs) & size_t m*d overflow guards */
    assert(zc_farkas_gen_verify_upper(NULL, &cert_ok, &expr, 9) == ZC_FARKAS_GEN_ERR_INVALID_ARG);
    assert(zc_farkas_gen_verify_upper(&poly, NULL, &expr, 9) == ZC_FARKAS_GEN_ERR_INVALID_ARG);
    assert(zc_farkas_gen_verify_upper(&poly, &cert_ok, NULL, 9) == ZC_FARKAS_GEN_ERR_INVALID_ARG);
    assert(zc_farkas_gen_verify_bce(&poly, &cert_q0, NULL, &expr, &expr) == ZC_FARKAS_GEN_ERR_INVALID_ARG);
    assert(zc_farkas_gen_verify_bce(&poly, &cert_q0, &cert_ok, &expr, NULL) == ZC_FARKAS_GEN_ERR_INVALID_ARG);
    const ZcFarkasGenRange r_dummy = { expr, expr };
    assert(zc_farkas_gen_verify_disjoint(&poly, NULL, &r_dummy, &r_dummy, true) == ZC_FARKAS_GEN_ERR_INVALID_ARG);
    assert(zc_farkas_gen_verify_2d_stencil(
        &poly, &cert_q0, &cert_ok, NULL, &cert_ok, &expr, &expr, &expr, &expr) == ZC_FARKAS_GEN_ERR_INVALID_ARG);
    const ZcFarkasGenPoly poly_mdov = { SIZE_MAX / 2u + 1u, 4u, A, b };
    assert(zc_farkas_gen_verify_upper(&poly_mdov, &cert_ok, &expr, 9) == ZC_FARKAS_GEN_ERR_OVERFLOW);

    printf("[PASS] Suite 3: Adversarial forged/corrupted certificates (100%% rejected)\n");
}

/* =========================================================================
 * Suite 4: Verbatim Certificates Emitted by `bin/zc --emit-proof-cert`
 *          on `examples/11_zc_beyond_c_breakthroughs.zc`
 * ========================================================================= */

static void suite_4_real_zc_emitted_certificates(void) {
    /* 4a. Cert #0 (`step_bodies_soa`, `bodies[i] (soa-simd)`): const BCE len = 4096 */
    const int64_t A0[2 * 1] = { -1, 1 };
    const int64_t b0[2] = { 0, 4095 };
    const ZcFarkasGenPoly poly0 = { 2u, 1u, A0, b0 };
    const int64_t c0[1] = { 1 };
    const ZcFarkasGenAffine idx0 = { c0, 0 };
    const int64_t p0_lo[2] = { 1, 0 };
    const int64_t p0_hi[2] = { 0, 1 };
    const ZcFarkasGenCert cert0_lo = { p0_lo, 1 };
    const ZcFarkasGenCert cert0_hi = { p0_hi, 1 };
    assert(zc_farkas_gen_verify_bce_const(&poly0, &cert0_lo, &cert0_hi, &idx0, 4096) == ZC_FARKAS_GEN_OK);
    /* Off-by-1 len = 4095 MUST FAIL */
    assert(zc_farkas_gen_verify_bce_const(&poly0, &cert0_lo, &cert0_hi, &idx0, 4095) == ZC_FARKAS_GEN_ERR_RHS_VIOLATED);

    /* 4b. Cert #6 (`stencil_2d_blur`, `img[2d_stencil]`): 2D stencil (y+1)*W + x */
    const int64_t A6[6 * 4] = {
        -1,  0,  0,  0,
         0, -1,  0,  0,
         0,  0,  0, -1,
        -1,  0,  0,  1,
         0,  0, -1,  0,
         0, -1,  1,  0
    };
    const int64_t b6[6] = { -3, -3, -1, -2, -1, -2 };
    const ZcFarkasGenPoly poly6 = { 6u, 4u, A6, b6 };
    const int64_t c6_row[4] = { 0, 0, 0, 1 };
    const int64_t c6_col[4] = { 0, 0, 1, 0 };
    const int64_t c6_H[4]   = { 1, 0, 0, 0 };
    const int64_t c6_W[4]   = { 0, 1, 0, 0 };
    const ZcFarkasGenAffine row6 = { c6_row, 1 };
    const ZcFarkasGenAffine col6 = { c6_col, 0 };
    const ZcFarkasGenAffine h6   = { c6_H,   0 };
    const ZcFarkasGenAffine w6   = { c6_W,   0 };
    const int64_t p6_rlo[6] = { 0, 0, 1, 0, 0, 0 };
    const int64_t p6_rhi[6] = { 0, 0, 0, 1, 0, 0 };
    const int64_t p6_clo[6] = { 0, 0, 0, 0, 1, 0 };
    const int64_t p6_chi[6] = { 0, 0, 0, 0, 0, 1 };
    const ZcFarkasGenCert cr6_lo = { p6_rlo, 1 };
    const ZcFarkasGenCert cr6_hi = { p6_rhi, 1 };
    const ZcFarkasGenCert cc6_lo = { p6_clo, 1 };
    const ZcFarkasGenCert cc6_hi = { p6_chi, 1 };
    assert(zc_farkas_gen_verify_2d_stencil(
        &poly6, &cr6_lo, &cr6_hi, &cc6_lo, &cc6_hi, &row6, &col6, &h6, &w6) == ZC_FARKAS_GEN_OK);
    /* Off-by-1 row+2 MUST FAIL */
    const ZcFarkasGenAffine row6_oob = { c6_row, 2 };
    assert(zc_farkas_gen_verify_2d_stencil(
        &poly6, &cr6_lo, &cr6_hi, &cc6_lo, &cc6_hi, &row6_oob, &col6, &h6, &w6) == ZC_FARKAS_GEN_ERR_RHS_VIOLATED);

    /* 4c. Cert #10 (`affine_strided_sum`, `arr[affine]`): parametric BCE 0 <= 2*i + 1 < len(arr) */
    const int64_t A10[5 * 3] = {
         0,  0, -1,
        -1,  0,  2,
         0, -1,  0,
         0,  1, -1,
        -1,  0,  0
    };
    const int64_t b10[5] = { -1, 0, 0, -1, 0 };
    const ZcFarkasGenPoly poly10 = { 5u, 3u, A10, b10 };
    const int64_t c10_idx[3] = { 0, 2, 0 };
    const int64_t c10_len[3] = { 1, 0, 0 };
    const ZcFarkasGenAffine idx10 = { c10_idx, 1 };
    const ZcFarkasGenAffine len10 = { c10_len, 0 };
    const int64_t p10_lo[5] = { 0, 0, 2, 0, 0 };
    const int64_t p10_hi[5] = { 0, 1, 0, 2, 0 };
    const ZcFarkasGenCert c10_lo = { p10_lo, 1 };
    const ZcFarkasGenCert c10_hi = { p10_hi, 1 };
    assert(zc_farkas_gen_verify_bce(&poly10, &c10_lo, &c10_hi, &idx10, &len10) == ZC_FARKAS_GEN_OK);
    /* Off-by-1 index 2*i + 2 MUST FAIL */
    const ZcFarkasGenAffine idx10_oob = { c10_idx, 2 };
    assert(zc_farkas_gen_verify_bce(&poly10, &c10_lo, &c10_hi, &idx10_oob, &len10) == ZC_FARKAS_GEN_ERR_RHS_VIOLATED);

    /* 4d. Cert #11 (`split_slice_accumulate`, `subslice(buf)`): upper bound mid - len(buf) <= 0 */
    const int64_t A11[5 * 3] = {
         0, -1,  0,
         0,  1, -1,
        -1,  0,  1,
        -1,  0,  0,
         0,  0,  1
    };
    const int64_t b11[5] = { 0, 0, 0, 0, 4294967295LL };
    const ZcFarkasGenPoly poly11 = { 5u, 3u, A11, b11 };
    const int64_t c11[3] = { -1, 1, 0 };
    const ZcFarkasGenAffine e11 = { c11, 0 };
    const int64_t p11[5] = { 0, 1, 1, 0, 0 };
    const ZcFarkasGenCert cert11 = { p11, 1 };
    assert(zc_farkas_gen_verify_upper(&poly11, &cert11, &e11, 0) == ZC_FARKAS_GEN_OK);

    /* 4e. Cert #12 (`split_slice_accumulate`, `disjoint(zv_left, zv_right)`): [0, mid) vs [mid, n) */
    const int64_t A12[12 * 5] = {
         0,  0,  0, -1,  0,
         0,  0,  0,  1, -1,
        -1,  0,  0,  0,  1,
         0, -1,  0,  1,  0,
         0,  1,  0, -1,  0,
        -1,  0,  0,  1,  0,
         0,  0, -1, -1,  1,
         0,  0,  1,  1, -1,
         0, -1,  0,  0,  0,
        -1,  0,  0,  0,  0,
         0,  0,  0,  0,  1,
         0,  0, -1,  0,  0
    };
    const int64_t b12[12] = { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4294967295LL, 0 };
    const ZcFarkasGenPoly poly12 = { 12u, 5u, A12, b12 };
    const int64_t c12_0[5]   = { 0, 0, 0, 0, 0 };
    const int64_t c12_mid[5] = { 0, 0, 0, 1, 0 };
    const int64_t c12_n[5]   = { 0, 0, 0, 0, 1 };
    const ZcFarkasGenRange r12_left  = { { c12_0, 0 },   { c12_mid, 0 } };
    const ZcFarkasGenRange r12_right = { { c12_mid, 0 }, { c12_n, 0 } };
    const int64_t p12[12] = { 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 };
    const ZcFarkasGenCert cert12 = { p12, 1 };
    assert(zc_farkas_gen_verify_disjoint(&poly12, &cert12, &r12_left, &r12_right, true) == ZC_FARKAS_GEN_OK);
    /* Overlapping [0, mid + 1) vs [mid, n) MUST FAIL */
    const ZcFarkasGenRange r12_ov = { { c12_0, 0 }, { c12_mid, 1 } };
    assert(zc_farkas_gen_verify_disjoint(&poly12, &cert12, &r12_ov, &r12_right, true) == ZC_FARKAS_GEN_ERR_RHS_VIOLATED);

    printf("[PASS] Suite 4: Real bin/zc --emit-proof-cert certificates verified (positive + tampered)\n");
}

int main(void) {
    suite_1_i128_arithmetic();
    suite_2_positive_certificates();
    suite_3_adversarial_rejections();
    suite_4_real_zc_emitted_certificates();
    printf("ALL LEAN-4-GENERATED C11 FARKAS VERIFIER TESTS PASSED!\n");
    return 0;
}
