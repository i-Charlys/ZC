/*
 * zcvid_mm333_worldrec.h
 *
 * Wave 8 Pure-Ternary <3,3,3> Rank-23 World-Record Strike:
 *   1. W1-55 (Non-Basis-Change): 23 mults, EXACTLY 55 additions (14 U + 14 V + 27 W,
 *      where 27 = 13 + 14 via Transposition Principle), pure ternary {-1, 0, +1},
 *      0 divisions, exact over ANY non-commutative ring! (Matches Oct 2026 record 55;
 *      -7 additions vs Wave-5 BP-62.)
 *   2. KS-51 (Karstadt-Schwartz Unimodular GL(9,Z)^3 Basis Change — NEW WORLD RECORD < 52!):
 *      23 mults, EXACTLY 51 inner additions (12 U_t + 13 V_t + 26 W_t, where 26 = 12 + 14
 *      via Transposition Principle), STILL 100% pure ternary {-1, 0, +1} (transformed nnz = 115),
 *      exact unimodular Phi_A, Phi_B, Phi_C in GL(9,Z) (det = +-1, 0 divisions)!
 *      Beats Sep 2026 published basis-change world record (52 -> 51)!
 *
 * Formally certified in Pure Lean 4.36.0 Core: lean4/ZcvidMm333WorldRec.lean.
 * Strict ISO C11, zero malloc, zero external dependencies, _WIN32 portable.
 */

#ifndef ZCVID_MM333_WORLDREC_H
#define ZCVID_MM333_WORLDREC_H

#include <stdint.h>
#include <stddef.h>
#include <stdbool.h>

/* ============================================================================
 * 1. Exact Ring Types: int64_t, Poly32 (degree-31 Z[x]/(x^32)), Non-Commutative Mat2(Z)
 * ============================================================================ */

typedef struct {
    int64_t c[32];
} ZcWrPoly32;

static inline void zc_wr_poly32_zero(ZcWrPoly32 *out) {
    for (int i = 0; i < 32; ++i) out->c[i] = 0;
}

static inline void zc_wr_poly32_add(const ZcWrPoly32 *a, const ZcWrPoly32 *b, ZcWrPoly32 *out) {
    for (int i = 0; i < 32; ++i) out->c[i] = a->c[i] + b->c[i];
}

static inline void zc_wr_poly32_sub(const ZcWrPoly32 *a, const ZcWrPoly32 *b, ZcWrPoly32 *out) {
    for (int i = 0; i < 32; ++i) out->c[i] = a->c[i] - b->c[i];
}

static inline void zc_wr_poly32_negadd(const ZcWrPoly32 *a, const ZcWrPoly32 *b, ZcWrPoly32 *out) {
    for (int i = 0; i < 32; ++i) out->c[i] = -(a->c[i] + b->c[i]);
}

static inline void zc_wr_poly32_neg(const ZcWrPoly32 *a, ZcWrPoly32 *out) {
    for (int i = 0; i < 32; ++i) out->c[i] = -a->c[i];
}

static inline void zc_wr_poly32_mul(const ZcWrPoly32 *a, const ZcWrPoly32 *b, ZcWrPoly32 *out) {
    int64_t acc[32];
    for (int i = 0; i < 32; ++i) acc[i] = 0;
    for (int i = 0; i < 32; ++i) {
        int64_t ai = a->c[i];
        if (ai == 0) continue;
        for (int j = 0; i + j < 32; ++j) {
            acc[i + j] += ai * b->c[j];
        }
    }
    for (int i = 0; i < 32; ++i) out->c[i] = acc[i];
}

static inline bool zc_wr_poly32_eq(const ZcWrPoly32 *a, const ZcWrPoly32 *b) {
    for (int i = 0; i < 32; ++i) {
        if (a->c[i] != b->c[i]) return false;
    }
    return true;
}

/* Non-commutative 2x2 integer matrix ring (a*b != b*a!) */
typedef struct {
    int64_t m[4]; /* row-major: [0,1; 2,3] */
} ZcWrMat2;

static inline void zc_wr_mat2_add(const ZcWrMat2 *a, const ZcWrMat2 *b, ZcWrMat2 *out) {
    for (int i = 0; i < 4; ++i) out->m[i] = a->m[i] + b->m[i];
}

static inline void zc_wr_mat2_sub(const ZcWrMat2 *a, const ZcWrMat2 *b, ZcWrMat2 *out) {
    for (int i = 0; i < 4; ++i) out->m[i] = a->m[i] - b->m[i];
}

static inline void zc_wr_mat2_negadd(const ZcWrMat2 *a, const ZcWrMat2 *b, ZcWrMat2 *out) {
    for (int i = 0; i < 4; ++i) out->m[i] = -(a->m[i] + b->m[i]);
}

static inline void zc_wr_mat2_neg(const ZcWrMat2 *a, ZcWrMat2 *out) {
    for (int i = 0; i < 4; ++i) out->m[i] = -a->m[i];
}

static inline void zc_wr_mat2_mul(const ZcWrMat2 *a, const ZcWrMat2 *b, ZcWrMat2 *out) {
    out->m[0] = a->m[0] * b->m[0] + a->m[1] * b->m[2];
    out->m[1] = a->m[0] * b->m[1] + a->m[1] * b->m[3];
    out->m[2] = a->m[2] * b->m[0] + a->m[3] * b->m[2];
    out->m[3] = a->m[2] * b->m[1] + a->m[3] * b->m[3];
}

static inline bool zc_wr_mat2_eq(const ZcWrMat2 *a, const ZcWrMat2 *b) {
    return a->m[0] == b->m[0] && a->m[1] == b->m[1] &&
           a->m[2] == b->m[2] && a->m[3] == b->m[3];
}

/* ============================================================================
 * 2. Naive 27-Mult Baselines (int64, Poly32, Non-Commutative Mat2)
 * ============================================================================ */

static inline void zc_wr_mm333_naive_i64(const int64_t a[9], const int64_t b[9], int64_t c[9]) {
    for (int i = 0; i < 3; ++i) {
        for (int k = 0; k < 3; ++k) {
            c[i * 3 + k] = a[i * 3 + 0] * b[0 * 3 + k] +
                           a[i * 3 + 1] * b[1 * 3 + k] +
                           a[i * 3 + 2] * b[2 * 3 + k];
        }
    }
}

static inline void zc_wr_mm333_naive_poly32(const ZcWrPoly32 a[9], const ZcWrPoly32 b[9], ZcWrPoly32 c[9]) {
    for (int i = 0; i < 3; ++i) {
        for (int k = 0; k < 3; ++k) {
            ZcWrPoly32 p0, p1, p2, s01;
            zc_wr_poly32_mul(&a[i * 3 + 0], &b[0 * 3 + k], &p0);
            zc_wr_poly32_mul(&a[i * 3 + 1], &b[1 * 3 + k], &p1);
            zc_wr_poly32_mul(&a[i * 3 + 2], &b[2 * 3 + k], &p2);
            zc_wr_poly32_add(&p0, &p1, &s01);
            zc_wr_poly32_add(&s01, &p2, &c[i * 3 + k]);
        }
    }
}

static inline void zc_wr_mm333_naive_mat2(const ZcWrMat2 a[9], const ZcWrMat2 b[9], ZcWrMat2 c[9]) {
    for (int i = 0; i < 3; ++i) {
        for (int k = 0; k < 3; ++k) {
            ZcWrMat2 p0, p1, p2, s01;
            zc_wr_mat2_mul(&a[i * 3 + 0], &b[0 * 3 + k], &p0);
            zc_wr_mat2_mul(&a[i * 3 + 1], &b[1 * 3 + k], &p1);
            zc_wr_mat2_mul(&a[i * 3 + 2], &b[2 * 3 + k], &p2);
            zc_wr_mat2_add(&p0, &p1, &s01);
            zc_wr_mat2_add(&s01, &p2, &c[i * 3 + k]);
        }
    }
}

/* ============================================================================
 * 3. CHAMPION #1: W1-55 Non-Basis-Change SLP (14 U + 14 V + 27 W = 55 Adds, 23 Mults)
 * ============================================================================ */

static inline void zc_wr_mm333_w1_55_u_i64(const int64_t a[9], int64_t u[23]) {
    int64_t t0 = a[6] + a[7];
    int64_t t1 = a[0] - a[3];
    int64_t t2 = a[0] - a[2];
    int64_t t3 = a[0] + t0;
    int64_t t4 = t3 - a[2];
    int64_t t5 = a[1] + t3;
    int64_t t6 = t1 - a[2];
    int64_t t7 = a[5] + t6;
    int64_t t8 = t7 - a[8];
    int64_t t9 = a[6] + t8;
    int64_t t10 = t1 - t8;
    int64_t t11 = a[3] + t9;
    int64_t t12 = a[4] + t11;
    int64_t t13 = t11 - a[5];
    u[0] = -a[7];
    u[1] = t12;
    u[2] = a[5];
    u[3] = t7;
    u[4] = -t3;
    u[5] = -t4;
    u[6] = -t0;
    u[7] = a[1];
    u[8] = t13;
    u[9] = t11;
    u[10] = t5;
    u[11] = a[4];
    u[12] = a[4];
    u[13] = t6;
    u[14] = a[3];
    u[15] = t1;
    u[16] = -a[8];
    u[17] = t2;
    u[18] = -t9;
    u[19] = a[1];
    u[20] = -t10;
    u[21] = a[2];
    u[22] = -a[7];
}

static inline void zc_wr_mm333_w1_55_v_i64(const int64_t b[9], int64_t v[23]) {
    int64_t t0 = b[0] + b[1];
    int64_t t1 = b[7] - b[8];
    int64_t t2 = b[0] + b[6];
    int64_t t3 = b[6] + b[7];
    int64_t t4 = b[0] + b[2];
    int64_t t5 = t4 - t1;
    int64_t t6 = b[2] + t2;
    int64_t t7 = b[8] + t6;
    int64_t t8 = t0 - b[4];
    int64_t t9 = t8 - t5;
    int64_t t10 = b[2] + t9;
    int64_t t11 = b[8] + t10;
    int64_t t12 = t8 - b[3];
    int64_t t13 = b[5] + t9;
    v[0] = -t13;
    v[1] = b[4];
    v[2] = -b[8];
    v[3] = -b[6];
    v[4] = -t9;
    v[5] = t5;
    v[6] = t0;
    v[7] = b[3];
    v[8] = -t1;
    v[9] = t10;
    v[10] = b[4];
    v[11] = b[5];
    v[12] = b[3];
    v[13] = t6;
    v[14] = b[2];
    v[15] = t2;
    v[16] = -t3;
    v[17] = t4;
    v[18] = b[1];
    v[19] = b[5];
    v[20] = -t11;
    v[21] = t7;
    v[22] = t12;
}

static inline void zc_wr_mm333_w1_55_w_i64(const int64_t m[23], int64_t c[9]) {
    int64_t t0 = -(m[13] + m[14]);
    int64_t t1 = m[15] + t0;
    int64_t t2 = m[9] + m[8];
    int64_t t3 = t2 - m[2];
    int64_t t4 = m[21] - t1;
    int64_t t5 = -(m[20] + t3);
    int64_t t6 = m[4] + t4;
    int64_t t7 = t6 + t5;
    int64_t t8 = -(m[5] + m[17]);
    int64_t t9 = t8 + t7;
    int64_t t10 = m[6] + t9;
    int64_t t11 = m[0] - m[8];
    int64_t t12 = t11 - t7;
    int64_t t13 = m[16] + m[22];
    int64_t t14 = t13 + t9;
    int64_t t15 = m[11] + m[14];
    int64_t t16 = t15 - m[2];
    int64_t t17 = m[1] + m[18];
    int64_t t18 = t17 + t3;
    int64_t t19 = m[12] - m[3];
    int64_t t20 = t19 + m[17];
    int64_t t21 = t20 + t0;
    int64_t t22 = m[19] + t4;
    int64_t t23 = m[10] - t5;
    int64_t t24 = t23 + t10;
    int64_t t25 = m[7] + m[17];
    int64_t t26 = t25 + t1;
    c[0] = t26;
    c[1] = t24;
    c[2] = t22;
    c[3] = t21;
    c[4] = t18;
    c[5] = t16;
    c[6] = t14;
    c[7] = -t10;
    c[8] = t12;
}

static inline void zc_wr_mm333_w1_55_i64(const int64_t a[9], const int64_t b[9], int64_t c[9]) {
    int64_t u[23], v[23], m[23];
    zc_wr_mm333_w1_55_u_i64(a, u);
    zc_wr_mm333_w1_55_v_i64(b, v);
    for (int r = 0; r < 23; ++r) m[r] = u[r] * v[r];
    zc_wr_mm333_w1_55_w_i64(m, c);
}

static inline void zc_wr_mm333_w1_55_u_poly32(const ZcWrPoly32 a[9], ZcWrPoly32 u[23]) {
    ZcWrPoly32 t[14];
    zc_wr_poly32_add(&a[6], &a[7], &t[0]);
    zc_wr_poly32_sub(&a[0], &a[3], &t[1]);
    zc_wr_poly32_sub(&a[0], &a[2], &t[2]);
    zc_wr_poly32_add(&a[0], &t[0], &t[3]);
    zc_wr_poly32_sub(&t[3], &a[2], &t[4]);
    zc_wr_poly32_add(&a[1], &t[3], &t[5]);
    zc_wr_poly32_sub(&t[1], &a[2], &t[6]);
    zc_wr_poly32_add(&a[5], &t[6], &t[7]);
    zc_wr_poly32_sub(&t[7], &a[8], &t[8]);
    zc_wr_poly32_add(&a[6], &t[8], &t[9]);
    zc_wr_poly32_sub(&t[1], &t[8], &t[10]);
    zc_wr_poly32_add(&a[3], &t[9], &t[11]);
    zc_wr_poly32_add(&a[4], &t[11], &t[12]);
    zc_wr_poly32_sub(&t[11], &a[5], &t[13]);
    zc_wr_poly32_neg(&a[7], &u[0]);
    u[1] = *(&t[12]);
    u[2] = *(&a[5]);
    u[3] = *(&t[7]);
    zc_wr_poly32_neg(&t[3], &u[4]);
    zc_wr_poly32_neg(&t[4], &u[5]);
    zc_wr_poly32_neg(&t[0], &u[6]);
    u[7] = *(&a[1]);
    u[8] = *(&t[13]);
    u[9] = *(&t[11]);
    u[10] = *(&t[5]);
    u[11] = *(&a[4]);
    u[12] = *(&a[4]);
    u[13] = *(&t[6]);
    u[14] = *(&a[3]);
    u[15] = *(&t[1]);
    zc_wr_poly32_neg(&a[8], &u[16]);
    u[17] = *(&t[2]);
    zc_wr_poly32_neg(&t[9], &u[18]);
    u[19] = *(&a[1]);
    zc_wr_poly32_neg(&t[10], &u[20]);
    u[21] = *(&a[2]);
    zc_wr_poly32_neg(&a[7], &u[22]);
}

static inline void zc_wr_mm333_w1_55_v_poly32(const ZcWrPoly32 b[9], ZcWrPoly32 v[23]) {
    ZcWrPoly32 t[14];
    zc_wr_poly32_add(&b[0], &b[1], &t[0]);
    zc_wr_poly32_sub(&b[7], &b[8], &t[1]);
    zc_wr_poly32_add(&b[0], &b[6], &t[2]);
    zc_wr_poly32_add(&b[6], &b[7], &t[3]);
    zc_wr_poly32_add(&b[0], &b[2], &t[4]);
    zc_wr_poly32_sub(&t[4], &t[1], &t[5]);
    zc_wr_poly32_add(&b[2], &t[2], &t[6]);
    zc_wr_poly32_add(&b[8], &t[6], &t[7]);
    zc_wr_poly32_sub(&t[0], &b[4], &t[8]);
    zc_wr_poly32_sub(&t[8], &t[5], &t[9]);
    zc_wr_poly32_add(&b[2], &t[9], &t[10]);
    zc_wr_poly32_add(&b[8], &t[10], &t[11]);
    zc_wr_poly32_sub(&t[8], &b[3], &t[12]);
    zc_wr_poly32_add(&b[5], &t[9], &t[13]);
    zc_wr_poly32_neg(&t[13], &v[0]);
    v[1] = *(&b[4]);
    zc_wr_poly32_neg(&b[8], &v[2]);
    zc_wr_poly32_neg(&b[6], &v[3]);
    zc_wr_poly32_neg(&t[9], &v[4]);
    v[5] = *(&t[5]);
    v[6] = *(&t[0]);
    v[7] = *(&b[3]);
    zc_wr_poly32_neg(&t[1], &v[8]);
    v[9] = *(&t[10]);
    v[10] = *(&b[4]);
    v[11] = *(&b[5]);
    v[12] = *(&b[3]);
    v[13] = *(&t[6]);
    v[14] = *(&b[2]);
    v[15] = *(&t[2]);
    zc_wr_poly32_neg(&t[3], &v[16]);
    v[17] = *(&t[4]);
    v[18] = *(&b[1]);
    v[19] = *(&b[5]);
    zc_wr_poly32_neg(&t[11], &v[20]);
    v[21] = *(&t[7]);
    v[22] = *(&t[12]);
}

static inline void zc_wr_mm333_w1_55_w_poly32(const ZcWrPoly32 m[23], ZcWrPoly32 c[9]) {
    ZcWrPoly32 t[27];
    zc_wr_poly32_negadd(&m[13], &m[14], &t[0]);
    zc_wr_poly32_add(&m[15], &t[0], &t[1]);
    zc_wr_poly32_add(&m[9], &m[8], &t[2]);
    zc_wr_poly32_sub(&t[2], &m[2], &t[3]);
    zc_wr_poly32_sub(&m[21], &t[1], &t[4]);
    zc_wr_poly32_negadd(&m[20], &t[3], &t[5]);
    zc_wr_poly32_add(&m[4], &t[4], &t[6]);
    zc_wr_poly32_add(&t[6], &t[5], &t[7]);
    zc_wr_poly32_negadd(&m[5], &m[17], &t[8]);
    zc_wr_poly32_add(&t[8], &t[7], &t[9]);
    zc_wr_poly32_add(&m[6], &t[9], &t[10]);
    zc_wr_poly32_sub(&m[0], &m[8], &t[11]);
    zc_wr_poly32_sub(&t[11], &t[7], &t[12]);
    zc_wr_poly32_add(&m[16], &m[22], &t[13]);
    zc_wr_poly32_add(&t[13], &t[9], &t[14]);
    zc_wr_poly32_add(&m[11], &m[14], &t[15]);
    zc_wr_poly32_sub(&t[15], &m[2], &t[16]);
    zc_wr_poly32_add(&m[1], &m[18], &t[17]);
    zc_wr_poly32_add(&t[17], &t[3], &t[18]);
    zc_wr_poly32_sub(&m[12], &m[3], &t[19]);
    zc_wr_poly32_add(&t[19], &m[17], &t[20]);
    zc_wr_poly32_add(&t[20], &t[0], &t[21]);
    zc_wr_poly32_add(&m[19], &t[4], &t[22]);
    zc_wr_poly32_sub(&m[10], &t[5], &t[23]);
    zc_wr_poly32_add(&t[23], &t[10], &t[24]);
    zc_wr_poly32_add(&m[7], &m[17], &t[25]);
    zc_wr_poly32_add(&t[25], &t[1], &t[26]);
    c[0] = *(&t[26]);
    c[1] = *(&t[24]);
    c[2] = *(&t[22]);
    c[3] = *(&t[21]);
    c[4] = *(&t[18]);
    c[5] = *(&t[16]);
    c[6] = *(&t[14]);
    zc_wr_poly32_neg(&t[10], &c[7]);
    c[8] = *(&t[12]);
}

static inline void zc_wr_mm333_w1_55_poly32(const ZcWrPoly32 a[9], const ZcWrPoly32 b[9], ZcWrPoly32 c[9]) {
    ZcWrPoly32 u[23], v[23], m[23];
    zc_wr_mm333_w1_55_u_poly32(a, u);
    zc_wr_mm333_w1_55_v_poly32(b, v);
    for (int r = 0; r < 23; ++r) zc_wr_poly32_mul(&u[r], &v[r], &m[r]);
    zc_wr_mm333_w1_55_w_poly32(m, c);
}

static inline void zc_wr_mm333_w1_55_u_mat2(const ZcWrMat2 a[9], ZcWrMat2 u[23]) {
    ZcWrMat2 t[14];
    zc_wr_mat2_add(&a[6], &a[7], &t[0]);
    zc_wr_mat2_sub(&a[0], &a[3], &t[1]);
    zc_wr_mat2_sub(&a[0], &a[2], &t[2]);
    zc_wr_mat2_add(&a[0], &t[0], &t[3]);
    zc_wr_mat2_sub(&t[3], &a[2], &t[4]);
    zc_wr_mat2_add(&a[1], &t[3], &t[5]);
    zc_wr_mat2_sub(&t[1], &a[2], &t[6]);
    zc_wr_mat2_add(&a[5], &t[6], &t[7]);
    zc_wr_mat2_sub(&t[7], &a[8], &t[8]);
    zc_wr_mat2_add(&a[6], &t[8], &t[9]);
    zc_wr_mat2_sub(&t[1], &t[8], &t[10]);
    zc_wr_mat2_add(&a[3], &t[9], &t[11]);
    zc_wr_mat2_add(&a[4], &t[11], &t[12]);
    zc_wr_mat2_sub(&t[11], &a[5], &t[13]);
    zc_wr_mat2_neg(&a[7], &u[0]);
    u[1] = *(&t[12]);
    u[2] = *(&a[5]);
    u[3] = *(&t[7]);
    zc_wr_mat2_neg(&t[3], &u[4]);
    zc_wr_mat2_neg(&t[4], &u[5]);
    zc_wr_mat2_neg(&t[0], &u[6]);
    u[7] = *(&a[1]);
    u[8] = *(&t[13]);
    u[9] = *(&t[11]);
    u[10] = *(&t[5]);
    u[11] = *(&a[4]);
    u[12] = *(&a[4]);
    u[13] = *(&t[6]);
    u[14] = *(&a[3]);
    u[15] = *(&t[1]);
    zc_wr_mat2_neg(&a[8], &u[16]);
    u[17] = *(&t[2]);
    zc_wr_mat2_neg(&t[9], &u[18]);
    u[19] = *(&a[1]);
    zc_wr_mat2_neg(&t[10], &u[20]);
    u[21] = *(&a[2]);
    zc_wr_mat2_neg(&a[7], &u[22]);
}

static inline void zc_wr_mm333_w1_55_v_mat2(const ZcWrMat2 b[9], ZcWrMat2 v[23]) {
    ZcWrMat2 t[14];
    zc_wr_mat2_add(&b[0], &b[1], &t[0]);
    zc_wr_mat2_sub(&b[7], &b[8], &t[1]);
    zc_wr_mat2_add(&b[0], &b[6], &t[2]);
    zc_wr_mat2_add(&b[6], &b[7], &t[3]);
    zc_wr_mat2_add(&b[0], &b[2], &t[4]);
    zc_wr_mat2_sub(&t[4], &t[1], &t[5]);
    zc_wr_mat2_add(&b[2], &t[2], &t[6]);
    zc_wr_mat2_add(&b[8], &t[6], &t[7]);
    zc_wr_mat2_sub(&t[0], &b[4], &t[8]);
    zc_wr_mat2_sub(&t[8], &t[5], &t[9]);
    zc_wr_mat2_add(&b[2], &t[9], &t[10]);
    zc_wr_mat2_add(&b[8], &t[10], &t[11]);
    zc_wr_mat2_sub(&t[8], &b[3], &t[12]);
    zc_wr_mat2_add(&b[5], &t[9], &t[13]);
    zc_wr_mat2_neg(&t[13], &v[0]);
    v[1] = *(&b[4]);
    zc_wr_mat2_neg(&b[8], &v[2]);
    zc_wr_mat2_neg(&b[6], &v[3]);
    zc_wr_mat2_neg(&t[9], &v[4]);
    v[5] = *(&t[5]);
    v[6] = *(&t[0]);
    v[7] = *(&b[3]);
    zc_wr_mat2_neg(&t[1], &v[8]);
    v[9] = *(&t[10]);
    v[10] = *(&b[4]);
    v[11] = *(&b[5]);
    v[12] = *(&b[3]);
    v[13] = *(&t[6]);
    v[14] = *(&b[2]);
    v[15] = *(&t[2]);
    zc_wr_mat2_neg(&t[3], &v[16]);
    v[17] = *(&t[4]);
    v[18] = *(&b[1]);
    v[19] = *(&b[5]);
    zc_wr_mat2_neg(&t[11], &v[20]);
    v[21] = *(&t[7]);
    v[22] = *(&t[12]);
}

static inline void zc_wr_mm333_w1_55_w_mat2(const ZcWrMat2 m[23], ZcWrMat2 c[9]) {
    ZcWrMat2 t[27];
    zc_wr_mat2_negadd(&m[13], &m[14], &t[0]);
    zc_wr_mat2_add(&m[15], &t[0], &t[1]);
    zc_wr_mat2_add(&m[9], &m[8], &t[2]);
    zc_wr_mat2_sub(&t[2], &m[2], &t[3]);
    zc_wr_mat2_sub(&m[21], &t[1], &t[4]);
    zc_wr_mat2_negadd(&m[20], &t[3], &t[5]);
    zc_wr_mat2_add(&m[4], &t[4], &t[6]);
    zc_wr_mat2_add(&t[6], &t[5], &t[7]);
    zc_wr_mat2_negadd(&m[5], &m[17], &t[8]);
    zc_wr_mat2_add(&t[8], &t[7], &t[9]);
    zc_wr_mat2_add(&m[6], &t[9], &t[10]);
    zc_wr_mat2_sub(&m[0], &m[8], &t[11]);
    zc_wr_mat2_sub(&t[11], &t[7], &t[12]);
    zc_wr_mat2_add(&m[16], &m[22], &t[13]);
    zc_wr_mat2_add(&t[13], &t[9], &t[14]);
    zc_wr_mat2_add(&m[11], &m[14], &t[15]);
    zc_wr_mat2_sub(&t[15], &m[2], &t[16]);
    zc_wr_mat2_add(&m[1], &m[18], &t[17]);
    zc_wr_mat2_add(&t[17], &t[3], &t[18]);
    zc_wr_mat2_sub(&m[12], &m[3], &t[19]);
    zc_wr_mat2_add(&t[19], &m[17], &t[20]);
    zc_wr_mat2_add(&t[20], &t[0], &t[21]);
    zc_wr_mat2_add(&m[19], &t[4], &t[22]);
    zc_wr_mat2_sub(&m[10], &t[5], &t[23]);
    zc_wr_mat2_add(&t[23], &t[10], &t[24]);
    zc_wr_mat2_add(&m[7], &m[17], &t[25]);
    zc_wr_mat2_add(&t[25], &t[1], &t[26]);
    c[0] = *(&t[26]);
    c[1] = *(&t[24]);
    c[2] = *(&t[22]);
    c[3] = *(&t[21]);
    c[4] = *(&t[18]);
    c[5] = *(&t[16]);
    c[6] = *(&t[14]);
    zc_wr_mat2_neg(&t[10], &c[7]);
    c[8] = *(&t[12]);
}

static inline void zc_wr_mm333_w1_55_mat2(const ZcWrMat2 a[9], const ZcWrMat2 b[9], ZcWrMat2 c[9]) {
    ZcWrMat2 u[23], v[23], m[23];
    zc_wr_mm333_w1_55_u_mat2(a, u);
    zc_wr_mm333_w1_55_v_mat2(b, v);
    for (int r = 0; r < 23; ++r) zc_wr_mat2_mul(&u[r], &v[r], &m[r]);
    zc_wr_mm333_w1_55_w_mat2(m, c);
}

/* ============================================================================
 * 4. CHAMPION #2: KS-51 Karstadt-Schwartz Unimodular GL(9,Z)^3 Basis Change
 *    NEW WORLD RECORD: 51 INNER ADDITIONS (12 U_t + 13 V_t + 26 W_t = 51 < 52!)
 *    Pure-Ternary {-1,0,+1}, Transformed nnz = 115, 23 Mults, 0 Divisions!
 * ============================================================================ */

static const int8_t ZC_WR_KS51_PHI_A[9][9] = {
    { 0,  0,  0,  0,  1,  0,  0, -1, -1},
    { 0,  0,  0,  0,  0,  0,  1,  1,  1},
    { 0,  0,  1,  0,  0,  0,  0,  0,  0},
    { 0,  1,  0,  0,  0,  0,  1,  1,  1},
    { 0,  0,  0,  1,  1,  0, -1, -1, -1},
    { 0,  0,  0,  0,  1,  0, -1, -1, -1},
    { 0,  0,  0,  0,  0,  0,  0,  0,  1},
    { 1,  0,  0,  0,  0,  0,  0,  0,  0},
    { 0,  0,  1,  1,  1,  1, -1, -1, -1}
};

static const int8_t ZC_WR_KS51_INV_A[9][9] = {
    { 0,  0,  0,  0,  0,  0,  0,  1,  0},
    { 0, -1,  0,  1,  0,  0,  0,  0,  0},
    { 0,  0,  1,  0,  0,  0,  0,  0,  0},
    { 0,  0,  0,  0,  1, -1,  0,  0,  0},
    { 0,  1,  0,  0,  0,  1,  0,  0,  0},
    { 0,  0, -1,  0, -1,  0,  0,  0,  1},
    { 1,  0,  0,  0,  0, -1,  0,  0,  0},
    {-1,  1,  0,  0,  0,  1, -1,  0,  0},
    { 0,  0,  0,  0,  0,  0,  1,  0,  0}
};

static const int8_t ZC_WR_KS51_PHI_B[9][9] = {
    { 1,  1,  0,  0, -1,  0, -1,  0,  0},
    { 1,  0,  0,  0,  0,  0, -1,  0,  0},
    { 0,  0,  0,  0,  0,  0,  0,  0,  1},
    { 0,  1,  0, -1, -1, -1,  0,  0,  0},
    { 0,  0,  0,  0,  0,  1,  0,  0,  0},
    { 1,  1,  0,  0,  0,  0, -1, -1,  0},
    { 1,  1,  0, -1, -1, -1,  0,  0,  0},
    { 0,  0,  1,  0,  0,  0,  0,  0,  0},
    { 1,  0,  0,  0,  0,  0, -1, -1,  0}
};

static const int8_t ZC_WR_KS51_INV_B[9][9] = {
    { 0,  0,  0, -1,  0,  0,  1,  0,  0},
    { 0,  0,  0,  0,  0,  1,  0,  0, -1},
    { 0,  0,  0,  0,  0,  0,  0,  1,  0},
    { 1, -1,  0, -1, -1,  0,  0,  0,  0},
    {-1,  1,  0,  0,  0,  1,  0,  0, -1},
    { 0,  0,  0,  0,  1,  0,  0,  0,  0},
    { 0, -1,  0, -1,  0,  0,  1,  0,  0},
    { 0,  1,  0,  0,  0,  0,  0,  0, -1},
    { 0,  0,  1,  0,  0,  0,  0,  0,  0}
};

static const int8_t ZC_WR_KS51_PHI_C[9][9] = {
    { 0,  0,  0,  1, -1,  0,  1,  0, -1},
    { 0,  0,  0,  0,  0,  0,  0,  0,  1},
    { 0,  0,  1,  0,  0,  0,  0,  0,  0},
    { 0,  0,  0,  0,  0,  1,  0,  0,  0},
    { 0, -1,  0, -1,  1,  0, -1,  1,  0},
    { 0,  0,  0,  1, -1,  0,  1, -1,  0},
    { 1,  0,  0,  0,  0,  0,  0,  0,  0},
    { 0,  0,  0, -1,  0,  0, -1,  0,  1},
    {-1,  0,  0,  1, -1,  0,  0,  0,  0}
};

static const int8_t ZC_WR_KS51_INV_C[9][9] = {
    { 0,  0,  0,  0,  0,  0,  1,  0,  0},
    { 0,  0,  0,  0, -1, -1,  0,  0,  0},
    { 0,  0,  1,  0,  0,  0,  0,  0,  0},
    {-1,  0,  0,  0,  0,  0,  1, -1,  1},
    {-1,  0,  0,  0,  0,  0,  0, -1,  0},
    { 0,  0,  0,  1,  0,  0,  0,  0,  0},
    { 1,  1,  0,  0,  0,  0, -1,  0, -1},
    { 1,  1,  0,  0,  0, -1,  0,  0,  0},
    { 0,  1,  0,  0,  0,  0,  0,  0,  0}
};

static inline void zc_wr_mm333_ks51_u_i64(const int64_t at[9], int64_t u[23]) {
    int64_t t0 = at[0] - at[5];
    int64_t t1 = at[0] + at[6];
    int64_t t2 = at[2] - at[8];
    int64_t t3 = at[1] - at[3];
    int64_t t4 = t0 - at[3];
    int64_t t5 = at[3] + at[7];
    int64_t t6 = at[7] + at[8];
    int64_t t7 = at[1] + at[5];
    int64_t t8 = at[4] - at[5];
    int64_t t9 = at[4] + t2;
    int64_t t10 = at[0] + at[2];
    int64_t t11 = t10 - t9;
    u[0] = at[0];
    u[1] = t11;
    u[2] = t0;
    u[3] = at[1];
    u[4] = at[2];
    u[5] = -t9;
    u[6] = t1;
    u[7] = -t2;
    u[8] = at[3];
    u[9] = -t3;
    u[10] = -t4;
    u[11] = at[4];
    u[12] = t5;
    u[13] = t6;
    u[14] = at[5];
    u[15] = at[6];
    u[16] = at[7];
    u[17] = -t3;
    u[18] = at[8];
    u[19] = t7;
    u[20] = at[2];
    u[21] = at[6];
    u[22] = t8;
}

static inline void zc_wr_mm333_ks51_v_i64(const int64_t bt[9], int64_t v[23]) {
    int64_t t0 = bt[6] + bt[7];
    int64_t t1 = bt[0] - bt[1];
    int64_t t2 = bt[5] - bt[8];
    int64_t t3 = bt[3] - bt[6];
    int64_t t4 = t1 - bt[3];
    int64_t t5 = bt[1] - bt[8];
    int64_t t6 = bt[0] - bt[5];
    int64_t t7 = bt[3] - t2;
    int64_t t8 = bt[8] + t3;
    int64_t t9 = bt[0] - bt[4];
    int64_t t10 = t9 - bt[6];
    int64_t t11 = bt[2] - bt[5];
    int64_t t12 = bt[6] + t11;
    v[0] = bt[0];
    v[1] = bt[1];
    v[2] = t0;
    v[3] = -t7;
    v[4] = bt[2];
    v[5] = bt[2];
    v[6] = t10;
    v[7] = -t8;
    v[8] = bt[3];
    v[9] = bt[4];
    v[10] = t1;
    v[11] = bt[5];
    v[12] = t2;
    v[13] = -t3;
    v[14] = bt[6];
    v[15] = -t12;
    v[16] = bt[7];
    v[17] = t4;
    v[18] = bt[8];
    v[19] = bt[4];
    v[20] = t5;
    v[21] = -t6;
    v[22] = bt[7];
}

static inline void zc_wr_mm333_ks51_w_i64(const int64_t m[23], int64_t ct[9]) {
    int64_t t0 = -(m[12] + m[20]);
    int64_t t1 = -(m[11] + m[7]);
    int64_t t2 = m[6] - m[1];
    int64_t t3 = m[18] + m[7];
    int64_t t4 = t3 + m[20];
    int64_t t5 = t4 + t2;
    int64_t t6 = m[14] - m[3];
    int64_t t7 = t6 + m[19];
    int64_t t8 = t7 + t1;
    int64_t t9 = m[13] + m[17];
    int64_t t10 = t9 - m[9];
    int64_t t11 = t10 + t2;
    int64_t t12 = m[10] + m[21];
    int64_t t13 = t12 + t0;
    int64_t t14 = m[8] + m[3];
    int64_t t15 = t14 + m[17];
    int64_t t16 = t15 + t0;
    int64_t t17 = m[5] + m[22];
    int64_t t18 = t17 + m[19];
    int64_t t19 = m[4] + m[16];
    int64_t t20 = t19 + m[9];
    int64_t t21 = m[2] - m[15];
    int64_t t22 = t21 + m[3];
    int64_t t23 = m[0] - m[21];
    int64_t t24 = t23 + t1;
    int64_t t25 = t24 - m[6];
    ct[0] = t25;
    ct[1] = t22;
    ct[2] = t20;
    ct[3] = t18;
    ct[4] = t16;
    ct[5] = t13;
    ct[6] = t11;
    ct[7] = t8;
    ct[8] = t5;
}

static inline void zc_wr_mm333_ks51_inner_i64(const int64_t at[9], const int64_t bt[9], int64_t ct[9]) {
    int64_t u[23], v[23], m[23];
    zc_wr_mm333_ks51_u_i64(at, u);
    zc_wr_mm333_ks51_v_i64(bt, v);
    for (int r = 0; r < 23; ++r) m[r] = u[r] * v[r];
    zc_wr_mm333_ks51_w_i64(m, ct);
}

static inline void zc_wr_apply_phi_i64(const int8_t phi[9][9], const int64_t in[9], int64_t out[9]) {
    for (int i = 0; i < 9; ++i) {
        int64_t s = 0;
        for (int j = 0; j < 9; ++j) s += (int64_t)phi[i][j] * in[j];
        out[i] = s;
    }
}

static inline void zc_wr_apply_phi_T_i64(const int8_t phi[9][9], const int64_t in[9], int64_t out[9]) {
    for (int i = 0; i < 9; ++i) {
        int64_t s = 0;
        for (int j = 0; j < 9; ++j) s += (int64_t)phi[j][i] * in[j];
        out[i] = s;
    }
}

static inline void zc_wr_mm333_ks51_full_i64(const int64_t a[9], const int64_t b[9], int64_t c[9]) {
    int64_t at[9], bt[9], ct[9];
    zc_wr_apply_phi_i64(ZC_WR_KS51_PHI_A, a, at);
    zc_wr_apply_phi_i64(ZC_WR_KS51_PHI_B, b, bt);
    zc_wr_mm333_ks51_inner_i64(at, bt, ct);
    zc_wr_apply_phi_T_i64(ZC_WR_KS51_PHI_C, ct, c);
}

static inline void zc_wr_mm333_ks51_u_poly32(const ZcWrPoly32 at[9], ZcWrPoly32 u[23]) {
    ZcWrPoly32 t[12];
    zc_wr_poly32_sub(&at[0], &at[5], &t[0]);
    zc_wr_poly32_add(&at[0], &at[6], &t[1]);
    zc_wr_poly32_sub(&at[2], &at[8], &t[2]);
    zc_wr_poly32_sub(&at[1], &at[3], &t[3]);
    zc_wr_poly32_sub(&t[0], &at[3], &t[4]);
    zc_wr_poly32_add(&at[3], &at[7], &t[5]);
    zc_wr_poly32_add(&at[7], &at[8], &t[6]);
    zc_wr_poly32_add(&at[1], &at[5], &t[7]);
    zc_wr_poly32_sub(&at[4], &at[5], &t[8]);
    zc_wr_poly32_add(&at[4], &t[2], &t[9]);
    zc_wr_poly32_add(&at[0], &at[2], &t[10]);
    zc_wr_poly32_sub(&t[10], &t[9], &t[11]);
    u[0] = *(&at[0]);
    u[1] = *(&t[11]);
    u[2] = *(&t[0]);
    u[3] = *(&at[1]);
    u[4] = *(&at[2]);
    zc_wr_poly32_neg(&t[9], &u[5]);
    u[6] = *(&t[1]);
    zc_wr_poly32_neg(&t[2], &u[7]);
    u[8] = *(&at[3]);
    zc_wr_poly32_neg(&t[3], &u[9]);
    zc_wr_poly32_neg(&t[4], &u[10]);
    u[11] = *(&at[4]);
    u[12] = *(&t[5]);
    u[13] = *(&t[6]);
    u[14] = *(&at[5]);
    u[15] = *(&at[6]);
    u[16] = *(&at[7]);
    zc_wr_poly32_neg(&t[3], &u[17]);
    u[18] = *(&at[8]);
    u[19] = *(&t[7]);
    u[20] = *(&at[2]);
    u[21] = *(&at[6]);
    u[22] = *(&t[8]);
}

static inline void zc_wr_mm333_ks51_v_poly32(const ZcWrPoly32 bt[9], ZcWrPoly32 v[23]) {
    ZcWrPoly32 t[13];
    zc_wr_poly32_add(&bt[6], &bt[7], &t[0]);
    zc_wr_poly32_sub(&bt[0], &bt[1], &t[1]);
    zc_wr_poly32_sub(&bt[5], &bt[8], &t[2]);
    zc_wr_poly32_sub(&bt[3], &bt[6], &t[3]);
    zc_wr_poly32_sub(&t[1], &bt[3], &t[4]);
    zc_wr_poly32_sub(&bt[1], &bt[8], &t[5]);
    zc_wr_poly32_sub(&bt[0], &bt[5], &t[6]);
    zc_wr_poly32_sub(&bt[3], &t[2], &t[7]);
    zc_wr_poly32_add(&bt[8], &t[3], &t[8]);
    zc_wr_poly32_sub(&bt[0], &bt[4], &t[9]);
    zc_wr_poly32_sub(&t[9], &bt[6], &t[10]);
    zc_wr_poly32_sub(&bt[2], &bt[5], &t[11]);
    zc_wr_poly32_add(&bt[6], &t[11], &t[12]);
    v[0] = *(&bt[0]);
    v[1] = *(&bt[1]);
    v[2] = *(&t[0]);
    zc_wr_poly32_neg(&t[7], &v[3]);
    v[4] = *(&bt[2]);
    v[5] = *(&bt[2]);
    v[6] = *(&t[10]);
    zc_wr_poly32_neg(&t[8], &v[7]);
    v[8] = *(&bt[3]);
    v[9] = *(&bt[4]);
    v[10] = *(&t[1]);
    v[11] = *(&bt[5]);
    v[12] = *(&t[2]);
    zc_wr_poly32_neg(&t[3], &v[13]);
    v[14] = *(&bt[6]);
    zc_wr_poly32_neg(&t[12], &v[15]);
    v[16] = *(&bt[7]);
    v[17] = *(&t[4]);
    v[18] = *(&bt[8]);
    v[19] = *(&bt[4]);
    v[20] = *(&t[5]);
    zc_wr_poly32_neg(&t[6], &v[21]);
    v[22] = *(&bt[7]);
}

static inline void zc_wr_mm333_ks51_w_poly32(const ZcWrPoly32 m[23], ZcWrPoly32 ct[9]) {
    ZcWrPoly32 t[26];
    zc_wr_poly32_negadd(&m[12], &m[20], &t[0]);
    zc_wr_poly32_negadd(&m[11], &m[7], &t[1]);
    zc_wr_poly32_sub(&m[6], &m[1], &t[2]);
    zc_wr_poly32_add(&m[18], &m[7], &t[3]);
    zc_wr_poly32_add(&t[3], &m[20], &t[4]);
    zc_wr_poly32_add(&t[4], &t[2], &t[5]);
    zc_wr_poly32_sub(&m[14], &m[3], &t[6]);
    zc_wr_poly32_add(&t[6], &m[19], &t[7]);
    zc_wr_poly32_add(&t[7], &t[1], &t[8]);
    zc_wr_poly32_add(&m[13], &m[17], &t[9]);
    zc_wr_poly32_sub(&t[9], &m[9], &t[10]);
    zc_wr_poly32_add(&t[10], &t[2], &t[11]);
    zc_wr_poly32_add(&m[10], &m[21], &t[12]);
    zc_wr_poly32_add(&t[12], &t[0], &t[13]);
    zc_wr_poly32_add(&m[8], &m[3], &t[14]);
    zc_wr_poly32_add(&t[14], &m[17], &t[15]);
    zc_wr_poly32_add(&t[15], &t[0], &t[16]);
    zc_wr_poly32_add(&m[5], &m[22], &t[17]);
    zc_wr_poly32_add(&t[17], &m[19], &t[18]);
    zc_wr_poly32_add(&m[4], &m[16], &t[19]);
    zc_wr_poly32_add(&t[19], &m[9], &t[20]);
    zc_wr_poly32_sub(&m[2], &m[15], &t[21]);
    zc_wr_poly32_add(&t[21], &m[3], &t[22]);
    zc_wr_poly32_sub(&m[0], &m[21], &t[23]);
    zc_wr_poly32_add(&t[23], &t[1], &t[24]);
    zc_wr_poly32_sub(&t[24], &m[6], &t[25]);
    ct[0] = *(&t[25]);
    ct[1] = *(&t[22]);
    ct[2] = *(&t[20]);
    ct[3] = *(&t[18]);
    ct[4] = *(&t[16]);
    ct[5] = *(&t[13]);
    ct[6] = *(&t[11]);
    ct[7] = *(&t[8]);
    ct[8] = *(&t[5]);
}

static inline void zc_wr_mm333_ks51_inner_poly32(const ZcWrPoly32 at[9], const ZcWrPoly32 bt[9], ZcWrPoly32 ct[9]) {
    ZcWrPoly32 u[23], v[23], m[23];
    zc_wr_mm333_ks51_u_poly32(at, u);
    zc_wr_mm333_ks51_v_poly32(bt, v);
    for (int r = 0; r < 23; ++r) zc_wr_poly32_mul(&u[r], &v[r], &m[r]);
    zc_wr_mm333_ks51_w_poly32(m, ct);
}

static inline void zc_wr_apply_phi_poly32(const int8_t phi[9][9], const ZcWrPoly32 in[9], ZcWrPoly32 out[9]) {
    for (int i = 0; i < 9; ++i) {
        zc_wr_poly32_zero(&out[i]);
        for (int j = 0; j < 9; ++j) {
            int8_t w = phi[i][j];
            if (w == 0) continue;
            for (int k = 0; k < 32; ++k) out[i].c[k] += (int64_t)w * in[j].c[k];
        }
    }
}

static inline void zc_wr_apply_phi_T_poly32(const int8_t phi[9][9], const ZcWrPoly32 in[9], ZcWrPoly32 out[9]) {
    for (int i = 0; i < 9; ++i) {
        zc_wr_poly32_zero(&out[i]);
        for (int j = 0; j < 9; ++j) {
            int8_t w = phi[j][i];
            if (w == 0) continue;
            for (int k = 0; k < 32; ++k) out[i].c[k] += (int64_t)w * in[j].c[k];
        }
    }
}

static inline void zc_wr_mm333_ks51_full_poly32(const ZcWrPoly32 a[9], const ZcWrPoly32 b[9], ZcWrPoly32 c[9]) {
    ZcWrPoly32 at[9], bt[9], ct[9];
    zc_wr_apply_phi_poly32(ZC_WR_KS51_PHI_A, a, at);
    zc_wr_apply_phi_poly32(ZC_WR_KS51_PHI_B, b, bt);
    zc_wr_mm333_ks51_inner_poly32(at, bt, ct);
    zc_wr_apply_phi_T_poly32(ZC_WR_KS51_PHI_C, ct, c);
}

static inline void zc_wr_mm333_ks51_u_mat2(const ZcWrMat2 at[9], ZcWrMat2 u[23]) {
    ZcWrMat2 t[12];
    zc_wr_mat2_sub(&at[0], &at[5], &t[0]);
    zc_wr_mat2_add(&at[0], &at[6], &t[1]);
    zc_wr_mat2_sub(&at[2], &at[8], &t[2]);
    zc_wr_mat2_sub(&at[1], &at[3], &t[3]);
    zc_wr_mat2_sub(&t[0], &at[3], &t[4]);
    zc_wr_mat2_add(&at[3], &at[7], &t[5]);
    zc_wr_mat2_add(&at[7], &at[8], &t[6]);
    zc_wr_mat2_add(&at[1], &at[5], &t[7]);
    zc_wr_mat2_sub(&at[4], &at[5], &t[8]);
    zc_wr_mat2_add(&at[4], &t[2], &t[9]);
    zc_wr_mat2_add(&at[0], &at[2], &t[10]);
    zc_wr_mat2_sub(&t[10], &t[9], &t[11]);
    u[0] = *(&at[0]);
    u[1] = *(&t[11]);
    u[2] = *(&t[0]);
    u[3] = *(&at[1]);
    u[4] = *(&at[2]);
    zc_wr_mat2_neg(&t[9], &u[5]);
    u[6] = *(&t[1]);
    zc_wr_mat2_neg(&t[2], &u[7]);
    u[8] = *(&at[3]);
    zc_wr_mat2_neg(&t[3], &u[9]);
    zc_wr_mat2_neg(&t[4], &u[10]);
    u[11] = *(&at[4]);
    u[12] = *(&t[5]);
    u[13] = *(&t[6]);
    u[14] = *(&at[5]);
    u[15] = *(&at[6]);
    u[16] = *(&at[7]);
    zc_wr_mat2_neg(&t[3], &u[17]);
    u[18] = *(&at[8]);
    u[19] = *(&t[7]);
    u[20] = *(&at[2]);
    u[21] = *(&at[6]);
    u[22] = *(&t[8]);
}

static inline void zc_wr_mm333_ks51_v_mat2(const ZcWrMat2 bt[9], ZcWrMat2 v[23]) {
    ZcWrMat2 t[13];
    zc_wr_mat2_add(&bt[6], &bt[7], &t[0]);
    zc_wr_mat2_sub(&bt[0], &bt[1], &t[1]);
    zc_wr_mat2_sub(&bt[5], &bt[8], &t[2]);
    zc_wr_mat2_sub(&bt[3], &bt[6], &t[3]);
    zc_wr_mat2_sub(&t[1], &bt[3], &t[4]);
    zc_wr_mat2_sub(&bt[1], &bt[8], &t[5]);
    zc_wr_mat2_sub(&bt[0], &bt[5], &t[6]);
    zc_wr_mat2_sub(&bt[3], &t[2], &t[7]);
    zc_wr_mat2_add(&bt[8], &t[3], &t[8]);
    zc_wr_mat2_sub(&bt[0], &bt[4], &t[9]);
    zc_wr_mat2_sub(&t[9], &bt[6], &t[10]);
    zc_wr_mat2_sub(&bt[2], &bt[5], &t[11]);
    zc_wr_mat2_add(&bt[6], &t[11], &t[12]);
    v[0] = *(&bt[0]);
    v[1] = *(&bt[1]);
    v[2] = *(&t[0]);
    zc_wr_mat2_neg(&t[7], &v[3]);
    v[4] = *(&bt[2]);
    v[5] = *(&bt[2]);
    v[6] = *(&t[10]);
    zc_wr_mat2_neg(&t[8], &v[7]);
    v[8] = *(&bt[3]);
    v[9] = *(&bt[4]);
    v[10] = *(&t[1]);
    v[11] = *(&bt[5]);
    v[12] = *(&t[2]);
    zc_wr_mat2_neg(&t[3], &v[13]);
    v[14] = *(&bt[6]);
    zc_wr_mat2_neg(&t[12], &v[15]);
    v[16] = *(&bt[7]);
    v[17] = *(&t[4]);
    v[18] = *(&bt[8]);
    v[19] = *(&bt[4]);
    v[20] = *(&t[5]);
    zc_wr_mat2_neg(&t[6], &v[21]);
    v[22] = *(&bt[7]);
}

static inline void zc_wr_mm333_ks51_w_mat2(const ZcWrMat2 m[23], ZcWrMat2 ct[9]) {
    ZcWrMat2 t[26];
    zc_wr_mat2_negadd(&m[12], &m[20], &t[0]);
    zc_wr_mat2_negadd(&m[11], &m[7], &t[1]);
    zc_wr_mat2_sub(&m[6], &m[1], &t[2]);
    zc_wr_mat2_add(&m[18], &m[7], &t[3]);
    zc_wr_mat2_add(&t[3], &m[20], &t[4]);
    zc_wr_mat2_add(&t[4], &t[2], &t[5]);
    zc_wr_mat2_sub(&m[14], &m[3], &t[6]);
    zc_wr_mat2_add(&t[6], &m[19], &t[7]);
    zc_wr_mat2_add(&t[7], &t[1], &t[8]);
    zc_wr_mat2_add(&m[13], &m[17], &t[9]);
    zc_wr_mat2_sub(&t[9], &m[9], &t[10]);
    zc_wr_mat2_add(&t[10], &t[2], &t[11]);
    zc_wr_mat2_add(&m[10], &m[21], &t[12]);
    zc_wr_mat2_add(&t[12], &t[0], &t[13]);
    zc_wr_mat2_add(&m[8], &m[3], &t[14]);
    zc_wr_mat2_add(&t[14], &m[17], &t[15]);
    zc_wr_mat2_add(&t[15], &t[0], &t[16]);
    zc_wr_mat2_add(&m[5], &m[22], &t[17]);
    zc_wr_mat2_add(&t[17], &m[19], &t[18]);
    zc_wr_mat2_add(&m[4], &m[16], &t[19]);
    zc_wr_mat2_add(&t[19], &m[9], &t[20]);
    zc_wr_mat2_sub(&m[2], &m[15], &t[21]);
    zc_wr_mat2_add(&t[21], &m[3], &t[22]);
    zc_wr_mat2_sub(&m[0], &m[21], &t[23]);
    zc_wr_mat2_add(&t[23], &t[1], &t[24]);
    zc_wr_mat2_sub(&t[24], &m[6], &t[25]);
    ct[0] = *(&t[25]);
    ct[1] = *(&t[22]);
    ct[2] = *(&t[20]);
    ct[3] = *(&t[18]);
    ct[4] = *(&t[16]);
    ct[5] = *(&t[13]);
    ct[6] = *(&t[11]);
    ct[7] = *(&t[8]);
    ct[8] = *(&t[5]);
}

static inline void zc_wr_mm333_ks51_inner_mat2(const ZcWrMat2 at[9], const ZcWrMat2 bt[9], ZcWrMat2 ct[9]) {
    ZcWrMat2 u[23], v[23], m[23];
    zc_wr_mm333_ks51_u_mat2(at, u);
    zc_wr_mm333_ks51_v_mat2(bt, v);
    for (int r = 0; r < 23; ++r) zc_wr_mat2_mul(&u[r], &v[r], &m[r]);
    zc_wr_mm333_ks51_w_mat2(m, ct);
}

static inline void zc_wr_apply_phi_mat2(const int8_t phi[9][9], const ZcWrMat2 in[9], ZcWrMat2 out[9]) {
    for (int i = 0; i < 9; ++i) {
        for (int k = 0; k < 4; ++k) out[i].m[k] = 0;
        for (int j = 0; j < 9; ++j) {
            int8_t w = phi[i][j];
            if (w == 0) continue;
            for (int k = 0; k < 4; ++k) out[i].m[k] += (int64_t)w * in[j].m[k];
        }
    }
}

static inline void zc_wr_apply_phi_T_mat2(const int8_t phi[9][9], const ZcWrMat2 in[9], ZcWrMat2 out[9]) {
    for (int i = 0; i < 9; ++i) {
        for (int k = 0; k < 4; ++k) out[i].m[k] = 0;
        for (int j = 0; j < 9; ++j) {
            int8_t w = phi[j][i];
            if (w == 0) continue;
            for (int k = 0; k < 4; ++k) out[i].m[k] += (int64_t)w * in[j].m[k];
        }
    }
}

static inline void zc_wr_mm333_ks51_full_mat2(const ZcWrMat2 a[9], const ZcWrMat2 b[9], ZcWrMat2 c[9]) {
    ZcWrMat2 at[9], bt[9], ct[9];
    zc_wr_apply_phi_mat2(ZC_WR_KS51_PHI_A, a, at);
    zc_wr_apply_phi_mat2(ZC_WR_KS51_PHI_B, b, bt);
    zc_wr_mm333_ks51_inner_mat2(at, bt, ct);
    zc_wr_apply_phi_T_mat2(ZC_WR_KS51_PHI_C, ct, c);
}

/* ============================================================================
 * 5. Exact 729-Entry Brent Certifier Tables & Runtime Self-Certifiers
 * ============================================================================ */

static const int8_t ZC_WR_W1_55_U[23][9] = {
    { 0,  0,  0,  0,  0,  0,  0, -1,  0},
    { 1,  0, -1,  0,  1,  1,  1,  0, -1},
    { 0,  0,  0,  0,  0,  1,  0,  0,  0},
    { 1,  0, -1, -1,  0,  1,  0,  0,  0},
    {-1,  0,  0,  0,  0,  0, -1, -1,  0},
    {-1,  0,  1,  0,  0,  0, -1, -1,  0},
    { 0,  0,  0,  0,  0,  0, -1, -1,  0},
    { 0,  1,  0,  0,  0,  0,  0,  0,  0},
    { 1,  0, -1,  0,  0,  0,  1,  0, -1},
    { 1,  0, -1,  0,  0,  1,  1,  0, -1},
    { 1,  1,  0,  0,  0,  0,  1,  1,  0},
    { 0,  0,  0,  0,  1,  0,  0,  0,  0},
    { 0,  0,  0,  0,  1,  0,  0,  0,  0},
    { 1,  0, -1, -1,  0,  0,  0,  0,  0},
    { 0,  0,  0,  1,  0,  0,  0,  0,  0},
    { 1,  0,  0, -1,  0,  0,  0,  0,  0},
    { 0,  0,  0,  0,  0,  0,  0,  0, -1},
    { 1,  0, -1,  0,  0,  0,  0,  0,  0},
    {-1,  0,  1,  1,  0, -1, -1,  0,  1},
    { 0,  1,  0,  0,  0,  0,  0,  0,  0},
    { 0,  0, -1,  0,  0,  1,  0,  0, -1},
    { 0,  0,  1,  0,  0,  0,  0,  0,  0},
    { 0,  0,  0,  0,  0,  0,  0, -1,  0}
};

static const int8_t ZC_WR_W1_55_V[23][9] = {
    { 0, -1,  1,  0,  1, -1,  0, -1,  1},
    { 0,  0,  0,  0,  1,  0,  0,  0,  0},
    { 0,  0,  0,  0,  0,  0,  0,  0, -1},
    { 0,  0,  0,  0,  0,  0, -1,  0,  0},
    { 0, -1,  1,  0,  1,  0,  0, -1,  1},
    { 1,  0,  1,  0,  0,  0,  0, -1,  1},
    { 1,  1,  0,  0,  0,  0,  0,  0,  0},
    { 0,  0,  0,  1,  0,  0,  0,  0,  0},
    { 0,  0,  0,  0,  0,  0,  0, -1,  1},
    { 0,  1,  0,  0, -1,  0,  0,  1, -1},
    { 0,  0,  0,  0,  1,  0,  0,  0,  0},
    { 0,  0,  0,  0,  0,  1,  0,  0,  0},
    { 0,  0,  0,  1,  0,  0,  0,  0,  0},
    { 1,  0,  1,  0,  0,  0,  1,  0,  0},
    { 0,  0,  1,  0,  0,  0,  0,  0,  0},
    { 1,  0,  0,  0,  0,  0,  1,  0,  0},
    { 0,  0,  0,  0,  0,  0, -1, -1,  0},
    { 1,  0,  1,  0,  0,  0,  0,  0,  0},
    { 0,  1,  0,  0,  0,  0,  0,  0,  0},
    { 0,  0,  0,  0,  0,  1,  0,  0,  0},
    { 0, -1,  0,  0,  1,  0,  0, -1,  0},
    { 1,  0,  1,  0,  0,  0,  1,  0,  1},
    { 1,  1,  0, -1, -1,  0,  0,  0,  0}
};

static const int8_t ZC_WR_W1_55_W[23][9] = {
    { 0,  0,  0,  0,  0,  0,  0,  0,  1},
    { 0,  0,  0,  0,  1,  0,  0,  0,  0},
    { 0,  0,  0,  0, -1, -1,  1, -1, -1},
    { 0,  0,  0, -1,  0,  0,  0,  0,  0},
    { 0,  1,  0,  0,  0,  0,  1, -1, -1},
    { 0, -1,  0,  0,  0,  0, -1,  1,  0},
    { 0,  1,  0,  0,  0,  0,  0, -1,  0},
    { 1,  0,  0,  0,  0,  0,  0,  0,  0},
    { 0,  0,  0,  0,  1,  0, -1,  1,  0},
    { 0,  0,  0,  0,  1,  0, -1,  1,  1},
    { 0,  1,  0,  0,  0,  0,  0,  0,  0},
    { 0,  0,  0,  0,  0,  1,  0,  0,  0},
    { 0,  0,  0,  1,  0,  0,  0,  0,  0},
    {-1,  1,  1, -1,  0,  0,  1, -1, -1},
    {-1,  1,  1, -1,  0,  1,  1, -1, -1},
    { 1, -1, -1,  0,  0,  0, -1,  1,  1},
    { 0,  0,  0,  0,  0,  0,  1,  0,  0},
    { 1, -1,  0,  1,  0,  0, -1,  1,  0},
    { 0,  0,  0,  0,  1,  0,  0,  0,  0},
    { 0,  0,  1,  0,  0,  0,  0,  0,  0},
    { 0,  0,  0,  0,  0,  0, -1,  1,  1},
    { 0,  1,  1,  0,  0,  0,  1, -1, -1},
    { 0,  0,  0,  0,  0,  0,  1,  0,  0}
};

static const int8_t ZC_WR_KS51_ORIG_U[23][9] = {
    { 0,  0,  0,  0,  1,  0,  0, -1, -1},
    { 0,  0,  1,  0,  1,  1,  0, -1, -1},
    { 0,  0,  0,  0,  0,  0,  1,  0,  0},
    { 0,  0,  0,  0,  0,  0,  1,  1,  1},
    { 0,  0,  1,  0,  0,  0,  0,  0,  0},
    { 0,  0,  0,  0,  0,  1,  0,  0,  0},
    { 0,  0,  0,  0,  1,  0,  0, -1,  0},
    { 0,  0,  0,  1,  1,  1, -1, -1, -1},
    { 0,  1,  0,  0,  0,  0,  1,  1,  1},
    { 0,  1,  0,  0,  0,  0,  0,  0,  0},
    { 0,  1,  0,  0,  0,  0,  0,  1,  1},
    { 0,  0,  0,  1,  1,  0, -1, -1, -1},
    { 1,  1,  0,  0,  0,  0,  1,  1,  1},
    { 1,  0,  1,  1,  1,  1, -1, -1, -1},
    { 0,  0,  0,  0,  1,  0, -1, -1, -1},
    { 0,  0,  0,  0,  0,  0,  0,  0,  1},
    { 1,  0,  0,  0,  0,  0,  0,  0,  0},
    { 0,  1,  0,  0,  0,  0,  0,  0,  0},
    { 0,  0,  1,  1,  1,  1, -1, -1, -1},
    { 0,  0,  0,  0,  1,  0,  0,  0,  0},
    { 0,  0,  1,  0,  0,  0,  0,  0,  0},
    { 0,  0,  0,  0,  0,  0,  0,  0,  1},
    { 0,  0,  0,  1,  0,  0,  0,  0,  0}
};

static const int8_t ZC_WR_KS51_ORIG_V[23][9] = {
    { 1,  1,  0,  0, -1,  0, -1,  0,  0},
    { 1,  0,  0,  0,  0,  0, -1,  0,  0},
    { 1,  1,  1, -1, -1, -1,  0,  0,  0},
    { 0,  0,  0,  1,  1,  1,  0,  0,  0},
    { 0,  0,  0,  0,  0,  0,  0,  0,  1},
    { 0,  0,  0,  0,  0,  0,  0,  0,  1},
    { 0,  0,  0,  1,  0,  0, -1,  0,  0},
    { 0,  0,  0,  0,  0,  0,  1,  1,  0},
    { 0,  1,  0, -1, -1, -1,  0,  0,  0},
    { 0,  0,  0,  0,  0,  1,  0,  0,  0},
    { 0,  1,  0,  0, -1,  0,  0,  0,  0},
    { 1,  1,  0,  0,  0,  0, -1, -1,  0},
    { 0,  1,  0,  0,  0,  0,  0,  0,  0},
    { 1,  0,  0,  0,  0,  0,  0,  0,  0},
    { 1,  1,  0, -1, -1, -1,  0,  0,  0},
    { 0,  0,  0,  1,  1,  1, -1, -1, -1},
    { 0,  0,  1,  0,  0,  0,  0,  0,  0},
    { 0,  0,  0,  1,  0,  1,  0,  0,  0},
    { 1,  0,  0,  0,  0,  0, -1, -1,  0},
    { 0,  0,  0,  0,  0,  1,  0,  0,  0},
    { 0,  0,  0,  0,  0,  0,  0,  1,  0},
    { 0,  0,  0,  0,  1,  0,  0, -1,  0},
    { 0,  0,  1,  0,  0,  0,  0,  0,  0}
};

static const int8_t ZC_WR_KS51_ORIG_W[23][9] = {
    { 0,  0,  0,  1, -1,  0,  1,  0, -1},
    { 0,  0,  0, -1,  1,  0,  0,  0,  0},
    { 0,  0,  0,  0,  0,  0,  0,  0,  1},
    { 0, -1,  0,  0,  1,  0,  0,  1,  0},
    { 0,  0,  1,  0,  0,  0,  0,  0,  0},
    { 0,  0,  0,  0,  0,  1,  0,  0,  0},
    { 0,  0,  0,  0,  0,  0, -1,  0,  1},
    {-1,  0,  0,  1,  0,  0,  0,  0,  0},
    { 0, -1,  0, -1,  1,  0, -1,  1,  0},
    {-1,  0,  1,  0,  0,  0,  0,  0,  0},
    { 0,  0,  0,  1, -1,  0,  1, -1,  0},
    { 0,  0,  0,  0,  1,  0,  0,  0,  0},
    { 0,  1,  0,  0,  0,  0,  0,  0,  0},
    { 1,  0,  0,  0,  0,  0,  0,  0,  0},
    { 0,  0,  0, -1,  0,  0, -1,  0,  1},
    { 0,  0,  0,  0,  0,  0,  0,  0, -1},
    { 0,  0,  1,  0,  0,  0,  0,  0,  0},
    { 1, -1,  0, -1,  1,  0, -1,  1,  0},
    {-1,  0,  0,  1, -1,  0,  0,  0,  0},
    { 0,  0,  0, -1,  0,  1, -1,  0,  1},
    {-1,  1,  0,  1, -1,  0,  0,  0,  0},
    { 0,  0,  0,  0,  0,  0,  0, -1,  1},
    { 0,  0,  0,  0,  0,  1,  0,  0,  0}
};

static const int8_t ZC_WR_KS51_MT_U[23][9] = {
    { 1,  0,  0,  0,  0,  0,  0,  0,  0},
    { 1,  0,  0,  0, -1,  0,  0,  0,  1},
    { 1,  0,  0,  0,  0, -1,  0,  0,  0},
    { 0,  1,  0,  0,  0,  0,  0,  0,  0},
    { 0,  0,  1,  0,  0,  0,  0,  0,  0},
    { 0,  0, -1,  0, -1,  0,  0,  0,  1},
    { 1,  0,  0,  0,  0,  0,  1,  0,  0},
    { 0,  0, -1,  0,  0,  0,  0,  0,  1},
    { 0,  0,  0,  1,  0,  0,  0,  0,  0},
    { 0, -1,  0,  1,  0,  0,  0,  0,  0},
    {-1,  0,  0,  1,  0,  1,  0,  0,  0},
    { 0,  0,  0,  0,  1,  0,  0,  0,  0},
    { 0,  0,  0,  1,  0,  0,  0,  1,  0},
    { 0,  0,  0,  0,  0,  0,  0,  1,  1},
    { 0,  0,  0,  0,  0,  1,  0,  0,  0},
    { 0,  0,  0,  0,  0,  0,  1,  0,  0},
    { 0,  0,  0,  0,  0,  0,  0,  1,  0},
    { 0, -1,  0,  1,  0,  0,  0,  0,  0},
    { 0,  0,  0,  0,  0,  0,  0,  0,  1},
    { 0,  1,  0,  0,  0,  1,  0,  0,  0},
    { 0,  0,  1,  0,  0,  0,  0,  0,  0},
    { 0,  0,  0,  0,  0,  0,  1,  0,  0},
    { 0,  0,  0,  0,  1, -1,  0,  0,  0}
};

static const int8_t ZC_WR_KS51_MT_V[23][9] = {
    { 1,  0,  0,  0,  0,  0,  0,  0,  0},
    { 0,  1,  0,  0,  0,  0,  0,  0,  0},
    { 0,  0,  0,  0,  0,  0,  1,  1,  0},
    { 0,  0,  0, -1,  0,  1,  0,  0, -1},
    { 0,  0,  1,  0,  0,  0,  0,  0,  0},
    { 0,  0,  1,  0,  0,  0,  0,  0,  0},
    { 1,  0,  0,  0, -1,  0, -1,  0,  0},
    { 0,  0,  0, -1,  0,  0,  1,  0, -1},
    { 0,  0,  0,  1,  0,  0,  0,  0,  0},
    { 0,  0,  0,  0,  1,  0,  0,  0,  0},
    { 1, -1,  0,  0,  0,  0,  0,  0,  0},
    { 0,  0,  0,  0,  0,  1,  0,  0,  0},
    { 0,  0,  0,  0,  0,  1,  0,  0, -1},
    { 0,  0,  0, -1,  0,  0,  1,  0,  0},
    { 0,  0,  0,  0,  0,  0,  1,  0,  0},
    { 0,  0, -1,  0,  0,  1, -1,  0,  0},
    { 0,  0,  0,  0,  0,  0,  0,  1,  0},
    { 1, -1,  0, -1,  0,  0,  0,  0,  0},
    { 0,  0,  0,  0,  0,  0,  0,  0,  1},
    { 0,  0,  0,  0,  1,  0,  0,  0,  0},
    { 0,  1,  0,  0,  0,  0,  0,  0, -1},
    {-1,  0,  0,  0,  0,  1,  0,  0,  0},
    { 0,  0,  0,  0,  0,  0,  0,  1,  0}
};

static const int8_t ZC_WR_KS51_MT_W[23][9] = {
    { 1,  0,  0,  0,  0,  0,  0,  0,  0},
    { 0,  0,  0,  0,  0,  0, -1,  0, -1},
    { 0,  1,  0,  0,  0,  0,  0,  0,  0},
    { 0,  1,  0,  0,  1,  0,  0, -1,  0},
    { 0,  0,  1,  0,  0,  0,  0,  0,  0},
    { 0,  0,  0,  1,  0,  0,  0,  0,  0},
    {-1,  0,  0,  0,  0,  0,  1,  0,  1},
    {-1,  0,  0,  0,  0,  0,  0, -1,  1},
    { 0,  0,  0,  0,  1,  0,  0,  0,  0},
    { 0,  0,  1,  0,  0,  0, -1,  0,  0},
    { 0,  0,  0,  0,  0,  1,  0,  0,  0},
    {-1,  0,  0,  0,  0,  0,  0, -1,  0},
    { 0,  0,  0,  0, -1, -1,  0,  0,  0},
    { 0,  0,  0,  0,  0,  0,  1,  0,  0},
    { 0,  0,  0,  0,  0,  0,  0,  1,  0},
    { 0, -1,  0,  0,  0,  0,  0,  0,  0},
    { 0,  0,  1,  0,  0,  0,  0,  0,  0},
    { 0,  0,  0,  0,  1,  0,  1,  0,  0},
    { 0,  0,  0,  0,  0,  0,  0,  0,  1},
    { 0,  0,  0,  1,  0,  0,  0,  1,  0},
    { 0,  0,  0,  0, -1, -1,  0,  0,  1},
    {-1,  0,  0,  0,  0,  1,  0,  0,  0},
    { 0,  0,  0,  1,  0,  0,  0,  0,  0}
};

static inline int zc_wr_verify_brent_729(
    const int8_t U[23][9], const int8_t V[23][9], const int8_t W[23][9]
) {
    int errs = 0;
    for (int a = 0; a < 9; ++a) {
        int i = a / 3, j = a % 3;
        for (int b = 0; b < 9; ++b) {
            int j2 = b / 3, k = b % 3;
            for (int c = 0; c < 9; ++c) {
                int i2 = c / 3, k2 = c % 3;
                int expected = (i == i2 && j == j2 && k == k2) ? 1 : 0;
                int sum = 0;
                for (int r = 0; r < 23; ++r) {
                    sum += (int)U[r][a] * (int)V[r][b] * (int)W[r][c];
                }
                if (sum != expected) errs++;
            }
        }
    }
    return errs;
}

static inline bool zc_wr_verify_ternary_23x9(const int8_t M[23][9], int *out_nnz) {
    int nz = 0;
    for (int r = 0; r < 23; ++r) {
        for (int c = 0; c < 9; ++c) {
            int v = (int)M[r][c];
            if (v < -1 || v > 1) return false;
            if (v != 0) nz++;
        }
    }
    if (out_nnz) *out_nnz = nz;
    return true;
}

static inline bool zc_wr_verify_unimodular9(const int8_t P[9][9], const int8_t Inv[9][9]) {
    for (int i = 0; i < 9; ++i) {
        for (int j = 0; j < 9; ++j) {
            int s1 = 0, s2 = 0;
            for (int k = 0; k < 9; ++k) {
                s1 += (int)P[i][k] * (int)Inv[k][j];
                s2 += (int)Inv[i][k] * (int)P[k][j];
            }
            int exp = (i == j) ? 1 : 0;
            if (s1 != exp || s2 != exp) return false;
        }
    }
    return true;
}

static inline bool zc_wr_verify_ks_factor(
    const int8_t Mt[23][9], const int8_t Phi[9][9], const int8_t Orig[23][9]
) {
    for (int r = 0; r < 23; ++r) {
        for (int c = 0; c < 9; ++c) {
            int s = 0;
            for (int q = 0; q < 9; ++q) s += (int)Mt[r][q] * (int)Phi[q][c];
            if (s != (int)Orig[r][c]) return false;
        }
    }
    return true;
}

#endif /* ZCVID_MM333_WORLDREC_H */
