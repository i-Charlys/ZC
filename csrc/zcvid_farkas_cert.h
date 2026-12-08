/*
 * zcvid_farkas_cert.h - Brique 9: Farkas-Certified Polyhedral Proof-Carrying
 *                       BCE, Overflow-Freedom, Range-Disjointness & 2D Stencil
 *                       (Pure Header-Only ISO C11, Zero Heap, O(1) Stack)
 *
 * Exact O(m * d) mirror of `lean4/ZcvidFarkasCertBce.lean`:
 *   - Pure ISO C11 (`-std=c11 -Wall -Wextra -Werror -Wpedantic`, zero `__int128`
 *     compiler extensions, zero floats, zero `malloc`/`calloc`/`realloc`/`free`).
 *   - Exact overflow-checked portable 128-bit signed integer arithmetic (`ZcFarkasI128`)
 *     so every `int64_t * int64_t` product is exact (including `INT64_MIN * INT64_MIN`)
 *     and every accumulation/addition/subtraction checks 128-bit signed overflow.
 *   - Arbitrary constraint count `m` and arbitrary dimension `d` in O(1) stack space.
 *   - Verifiers:
 *       * `zc_farkas_verify_upper`        : `dot(c, x) + c0 <= U`
 *       * `zc_farkas_verify_lower`        : `L <= dot(c, x) + c0`
 *       * `zc_farkas_verify_affine_upper` : `e1(x) <= e2(x)`
 *       * `zc_farkas_verify_affine_lt`    : `e1(x) < e2(x)`
 *       * `zc_farkas_verify_bce_const`    : `0 <= dot(c, x) + c0 < len` (constant `len`)
 *       * `zc_farkas_verify_bce`          : `0 <= idx(x) < len(x)` (parametric affine `len`)
 *       * `zc_farkas_verify_no_overflow`  : `lo <= dot(c, x) + c0 <= hi`
 *       * `zc_farkas_verify_disjoint`     : `[a1(x), b1(x)) ∩ [a2(x), b2(x)) = ∅`
 *       * `zc_farkas_verify_2d_stencil`   : `0 <= row(x) * W(x) + col(x) < H(x) * W(x)`
 *       * `zc_farkas_verify_infeasible`   : `A x <= b` has no solution (dead branch)
 */

#ifndef ZCVID_FARKAS_CERT_H
#define ZCVID_FARKAS_CERT_H

#include <limits.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

/* =========================================================================
 * 0. Status Codes
 * ========================================================================= */

typedef enum {
    ZC_FARKAS_OK = 0,
    ZC_FARKAS_ERR_INVALID_ARG      = 1,
    ZC_FARKAS_ERR_BAD_DENOM        = 2, /* q <= 0 */
    ZC_FARKAS_ERR_NEG_MULTIPLIER   = 3, /* p[i] < 0 */
    ZC_FARKAS_ERR_COMB_MISMATCH    = 4, /* sum p_i A_ij != q * target_j */
    ZC_FARKAS_ERR_RHS_VIOLATED     = 5, /* dot(p, b) + q * c0 > q * U (or >= 0) */
    ZC_FARKAS_ERR_BOUND_INVALID    = 6, /* e.g., L < 0 or U >= len or lo > hi */
    ZC_FARKAS_ERR_OVERFLOW         = 7  /* exact 128-bit signed arithmetic overflow */
} ZcFarkasStatus;

/* =========================================================================
 * 1. Portable Pure ISO C11 Exact Signed 128-bit Arithmetic (Zero Extensions)
 *    Value represented = hi * 2^64 + lo  (hi in [-2^63, 2^63-1], lo in [0, 2^64-1])
 * ========================================================================= */

typedef struct {
    int64_t  hi;
    uint64_t lo;
} ZcFarkasI128;

static inline ZcFarkasI128 zc_farkas_i128_zero(void) {
    ZcFarkasI128 z;
    z.hi = 0;
    z.lo = 0u;
    return z;
}

static inline ZcFarkasI128 zc_farkas_i128_from_i64(int64_t x) {
    ZcFarkasI128 r;
    r.hi = (x < 0) ? -1 : 0;
    r.lo = (uint64_t)x;
    return r;
}

static inline int zc_farkas_i128_cmp(ZcFarkasI128 a, ZcFarkasI128 b) {
    if (a.hi < b.hi) return -1;
    if (a.hi > b.hi) return 1;
    if (a.lo < b.lo) return -1;
    if (a.lo > b.lo) return 1;
    return 0;
}

static inline bool zc_farkas_i128_eq(ZcFarkasI128 a, ZcFarkasI128 b) {
    return a.hi == b.hi && a.lo == b.lo;
}

static inline bool zc_farkas_add_i64_carry(int64_t a, int64_t b, uint64_t carry, int64_t *out) {
    if (carry != 0u) {
        if (b < INT64_MAX) {
            b += 1;
        } else if (a < INT64_MAX) {
            a += 1;
        } else {
            return false;
        }
    }
    if ((b > 0 && a > INT64_MAX - b) || (b < 0 && a < INT64_MIN - b)) {
        return false;
    }
    *out = a + b;
    return true;
}

static inline bool zc_farkas_sub_i64_borrow(int64_t a, int64_t b, uint64_t borrow, int64_t *out) {
    if (b == INT64_MIN) {
        /* Want a - (-2^63) - borrow = a + 2^63 - borrow */
        if (borrow != 0u) {
            if (a > 0) return false;
            *out = a + INT64_MAX;
            return true;
        } else {
            if (a >= 0) return false;
            *out = (a + 1) + INT64_MAX;
            return true;
        }
    } else {
        int64_t nb = -b; /* safe because b > INT64_MIN; nb >= INT64_MIN + 1 */
        if (borrow != 0u) {
            nb -= 1; /* safe because nb >= INT64_MIN + 1 */
        }
        return zc_farkas_add_i64_carry(a, nb, 0u, out);
    }
}

static inline bool zc_farkas_i128_add(ZcFarkasI128 a, ZcFarkasI128 b, ZcFarkasI128 *out) {
    uint64_t lo = a.lo + b.lo;
    uint64_t carry = (lo < a.lo) ? 1u : 0u;
    int64_t hi = 0;
    if (!zc_farkas_add_i64_carry(a.hi, b.hi, carry, &hi)) {
        return false;
    }
    out->hi = hi;
    out->lo = lo;
    return true;
}

static inline bool zc_farkas_i128_sub(ZcFarkasI128 a, ZcFarkasI128 b, ZcFarkasI128 *out) {
    uint64_t lo = a.lo - b.lo;
    uint64_t borrow = (a.lo < b.lo) ? 1u : 0u;
    int64_t hi = 0;
    if (!zc_farkas_sub_i64_borrow(a.hi, b.hi, borrow, &hi)) {
        return false;
    }
    out->hi = hi;
    out->lo = lo;
    return true;
}

static inline bool zc_farkas_i128_neg(ZcFarkasI128 a, ZcFarkasI128 *out) {
    if (a.hi == INT64_MIN && a.lo == 0u) {
        return false; /* -INT128_MIN overflows */
    }
    if (a.lo == 0u) {
        out->hi = -a.hi;
        out->lo = 0u;
    } else {
        out->lo = (uint64_t)0u - a.lo;
        out->hi = (a.hi == INT64_MIN) ? INT64_MAX : (-a.hi - 1);
    }
    return true;
}

/* Exact product of two `int64_t` values. Never overflows 128-bit signed (|a*b| <= 2^126 < 2^127). */
static inline ZcFarkasI128 zc_farkas_i128_mul_i64(int64_t a, int64_t b) {
    if (a == 0 || b == 0) {
        return zc_farkas_i128_zero();
    }
    bool neg = (a < 0) != (b < 0);
    uint64_t ua = (a < 0) ? ((uint64_t)0u - (uint64_t)a) : (uint64_t)a;
    uint64_t ub = (b < 0) ? ((uint64_t)0u - (uint64_t)b) : (uint64_t)b;

    uint64_t a0 = ua & 0xFFFFFFFFULL;
    uint64_t a1 = ua >> 32u;
    uint64_t b0 = ub & 0xFFFFFFFFULL;
    uint64_t b1 = ub >> 32u;

    uint64_t p00 = a0 * b0;
    uint64_t p01 = a0 * b1;
    uint64_t p10 = a1 * b0;
    uint64_t p11 = a1 * b1;

    uint64_t mid = (p00 >> 32u) + (p01 & 0xFFFFFFFFULL) + (p10 & 0xFFFFFFFFULL);
    uint64_t uhi = p11 + (p01 >> 32u) + (p10 >> 32u) + (mid >> 32u);
    uint64_t ulo = (p00 & 0xFFFFFFFFULL) | (mid << 32u);

    ZcFarkasI128 mag;
    mag.hi = (int64_t)uhi; /* uhi <= 2^62 <= INT64_MAX */
    mag.lo = ulo;

    if (!neg) {
        return mag;
    }
    ZcFarkasI128 res;
    (void)zc_farkas_i128_neg(mag, &res); /* |a*b| <= 2^126, cannot fail */
    return res;
}

/* =========================================================================
 * 2. Polyhedron, Affine Expression & Certificate Structs (Zero-Copy Views)
 * ========================================================================= */

/* Polyhedron P = { x in Z^d | A x <= b }, A stored row-major as m * d int64_t. */
typedef struct {
    size_t         m; /* number of constraints */
    size_t         d; /* dimension (number of variables) */
    const int64_t *A; /* m * d row-major matrix (may be NULL iff m == 0 || d == 0) */
    const int64_t *b; /* length m vector (may be NULL iff m == 0) */
} ZcFarkasPoly;

/* Affine expression <c, x> + c0 */
typedef struct {
    const int64_t *c;  /* length d vector (may be NULL iff d == 0) */
    int64_t        c0; /* constant offset */
} ZcFarkasAffine;

/* Half-open affine slice range [lo(x), hi(x)) */
typedef struct {
    ZcFarkasAffine lo;
    ZcFarkasAffine hi;
} ZcFarkasRange;

/* Single cleared-denominator Farkas dual certificate (p, q), y_i = p_i / q */
typedef struct {
    const int64_t *p; /* length m non-negative multipliers (may be NULL iff m == 0) */
    int64_t        q; /* positive common denominator (q > 0) */
} ZcFarkasCert;

/* =========================================================================
 * 3. Internal Validation Helpers
 * ========================================================================= */

static inline ZcFarkasStatus zc_farkas_validate_poly_and_p(
    const ZcFarkasPoly *poly,
    const int64_t *p
) {
    if (poly == NULL) {
        return ZC_FARKAS_ERR_INVALID_ARG;
    }
    if (poly->m > 0u) {
        if (poly->b == NULL || p == NULL) {
            return ZC_FARKAS_ERR_INVALID_ARG;
        }
        if (poly->d > 0u) {
            if (poly->A == NULL) {
                return ZC_FARKAS_ERR_INVALID_ARG;
            }
            if (poly->d > SIZE_MAX / poly->m) {
                return ZC_FARKAS_ERR_OVERFLOW;
            }
        }
    }
    for (size_t i = 0u; i < poly->m; ++i) {
        if (p[i] < 0) {
            return ZC_FARKAS_ERR_NEG_MULTIPLIER;
        }
    }
    return ZC_FARKAS_OK;
}

static inline ZcFarkasStatus zc_farkas_dot_pb(
    const ZcFarkasPoly *poly,
    const int64_t *p,
    ZcFarkasI128 *out_pb
) {
    ZcFarkasI128 acc = zc_farkas_i128_zero();
    for (size_t i = 0u; i < poly->m; ++i) {
        ZcFarkasI128 term = zc_farkas_i128_mul_i64(p[i], poly->b[i]);
        if (!zc_farkas_i128_add(acc, term, &acc)) {
            return ZC_FARKAS_ERR_OVERFLOW;
        }
    }
    *out_pb = acc;
    return ZC_FARKAS_OK;
}

static inline ZcFarkasStatus zc_farkas_col_combine(
    const ZcFarkasPoly *poly,
    const int64_t *p,
    size_t col,
    ZcFarkasI128 *out_val
) {
    ZcFarkasI128 acc = zc_farkas_i128_zero();
    for (size_t i = 0u; i < poly->m; ++i) {
        int64_t aij = poly->A[i * poly->d + col];
        ZcFarkasI128 term = zc_farkas_i128_mul_i64(p[i], aij);
        if (!zc_farkas_i128_add(acc, term, &acc)) {
            return ZC_FARKAS_ERR_OVERFLOW;
        }
    }
    *out_val = acc;
    return ZC_FARKAS_OK;
}

/* =========================================================================
 * 4. Public Trusted Verifiers (Exact O(m * d) Mirror of Lean 4 Checkers)
 * ========================================================================= */

/*
 * Verify constant upper bound: dot(c, x) + c0 <= U for all x in poly.
 * Checks:
 *   1. q > 0 and p[i] >= 0 for all i < m
 *   2. For each j < d: sum_i p[i] * A[i, j] == q * c[j]
 *   3. dot(p, b) + q * c0 <= q * U
 */
static inline ZcFarkasStatus zc_farkas_verify_upper(
    const ZcFarkasPoly *poly,
    const ZcFarkasCert *cert,
    const ZcFarkasAffine *expr,
    int64_t U
) {
    if (poly == NULL || cert == NULL || expr == NULL) {
        return ZC_FARKAS_ERR_INVALID_ARG;
    }
    if (poly->d > 0u && expr->c == NULL) {
        return ZC_FARKAS_ERR_INVALID_ARG;
    }
    if (cert->q <= 0) {
        return ZC_FARKAS_ERR_BAD_DENOM;
    }
    ZcFarkasStatus st = zc_farkas_validate_poly_and_p(poly, cert->p);
    if (st != ZC_FARKAS_OK) {
        return st;
    }

    for (size_t j = 0u; j < poly->d; ++j) {
        ZcFarkasI128 lhs;
        st = zc_farkas_col_combine(poly, cert->p, j, &lhs);
        if (st != ZC_FARKAS_OK) {
            return st;
        }
        ZcFarkasI128 rhs = zc_farkas_i128_mul_i64(cert->q, expr->c[j]);
        if (!zc_farkas_i128_eq(lhs, rhs)) {
            return ZC_FARKAS_ERR_COMB_MISMATCH;
        }
    }

    ZcFarkasI128 pb;
    st = zc_farkas_dot_pb(poly, cert->p, &pb);
    if (st != ZC_FARKAS_OK) {
        return st;
    }
    ZcFarkasI128 qc0 = zc_farkas_i128_mul_i64(cert->q, expr->c0);
    ZcFarkasI128 qU  = zc_farkas_i128_mul_i64(cert->q, U);
    ZcFarkasI128 diff;
    if (!zc_farkas_i128_sub(qc0, qU, &diff)) {
        return ZC_FARKAS_ERR_OVERFLOW;
    }
    ZcFarkasI128 sum;
    if (!zc_farkas_i128_add(pb, diff, &sum)) {
        return ZC_FARKAS_ERR_OVERFLOW;
    }
    if (zc_farkas_i128_cmp(sum, zc_farkas_i128_zero()) > 0) {
        return ZC_FARKAS_ERR_RHS_VIOLATED;
    }
    return ZC_FARKAS_OK;
}

/*
 * Verify constant lower bound: L <= dot(c, x) + c0 for all x in poly.
 * Works directly in 128-bit for negation so even c[j] == INT64_MIN or L == INT64_MIN
 * never causes signed int64_t negation UB.
 * Checks:
 *   1. q > 0 and p[i] >= 0 for all i < m
 *   2. For each j < d: sum_i p[i] * A[i, j] == -(q * c[j])
 *   3. dot(p, b) - q * c0 <= -(q * L)
 */
static inline ZcFarkasStatus zc_farkas_verify_lower(
    const ZcFarkasPoly *poly,
    const ZcFarkasCert *cert,
    const ZcFarkasAffine *expr,
    int64_t L
) {
    if (poly == NULL || cert == NULL || expr == NULL) {
        return ZC_FARKAS_ERR_INVALID_ARG;
    }
    if (poly->d > 0u && expr->c == NULL) {
        return ZC_FARKAS_ERR_INVALID_ARG;
    }
    if (cert->q <= 0) {
        return ZC_FARKAS_ERR_BAD_DENOM;
    }
    ZcFarkasStatus st = zc_farkas_validate_poly_and_p(poly, cert->p);
    if (st != ZC_FARKAS_OK) {
        return st;
    }

    for (size_t j = 0u; j < poly->d; ++j) {
        ZcFarkasI128 lhs;
        st = zc_farkas_col_combine(poly, cert->p, j, &lhs);
        if (st != ZC_FARKAS_OK) {
            return st;
        }
        ZcFarkasI128 qcj = zc_farkas_i128_mul_i64(cert->q, expr->c[j]);
        ZcFarkasI128 neg_qcj;
        if (!zc_farkas_i128_neg(qcj, &neg_qcj)) {
            return ZC_FARKAS_ERR_OVERFLOW;
        }
        if (!zc_farkas_i128_eq(lhs, neg_qcj)) {
            return ZC_FARKAS_ERR_COMB_MISMATCH;
        }
    }

    ZcFarkasI128 pb;
    st = zc_farkas_dot_pb(poly, cert->p, &pb);
    if (st != ZC_FARKAS_OK) {
        return st;
    }
    ZcFarkasI128 qc0 = zc_farkas_i128_mul_i64(cert->q, expr->c0);
    ZcFarkasI128 qL  = zc_farkas_i128_mul_i64(cert->q, L);
    ZcFarkasI128 diff;
    if (!zc_farkas_i128_sub(qL, qc0, &diff)) {
        return ZC_FARKAS_ERR_OVERFLOW;
    }
    ZcFarkasI128 sum;
    if (!zc_farkas_i128_add(pb, diff, &sum)) {
        return ZC_FARKAS_ERR_OVERFLOW;
    }
    if (zc_farkas_i128_cmp(sum, zc_farkas_i128_zero()) > 0) {
        return ZC_FARKAS_ERR_RHS_VIOLATED;
    }
    return ZC_FARKAS_OK;
}

/*
 * Verify parametric affine upper bound with optional strict offset `delta`:
 *   dot(e1.c, x) + e1.c0 + delta <= dot(e2.c, x) + e2.c0
 * (Use delta = 0 for `e1(x) <= e2(x)`, delta = 1 for `e1(x) < e2(x)`.)
 */
static inline ZcFarkasStatus zc_farkas_verify_affine_le_shifted(
    const ZcFarkasPoly *poly,
    const ZcFarkasCert *cert,
    const ZcFarkasAffine *e1,
    const ZcFarkasAffine *e2,
    int64_t delta
) {
    if (poly == NULL || cert == NULL || e1 == NULL || e2 == NULL) {
        return ZC_FARKAS_ERR_INVALID_ARG;
    }
    if (poly->d > 0u && (e1->c == NULL || e2->c == NULL)) {
        return ZC_FARKAS_ERR_INVALID_ARG;
    }
    if (cert->q <= 0) {
        return ZC_FARKAS_ERR_BAD_DENOM;
    }
    ZcFarkasStatus st = zc_farkas_validate_poly_and_p(poly, cert->p);
    if (st != ZC_FARKAS_OK) {
        return st;
    }

    for (size_t j = 0u; j < poly->d; ++j) {
        ZcFarkasI128 lhs;
        st = zc_farkas_col_combine(poly, cert->p, j, &lhs);
        if (st != ZC_FARKAS_OK) {
            return st;
        }
        ZcFarkasI128 q1 = zc_farkas_i128_mul_i64(cert->q, e1->c[j]);
        ZcFarkasI128 q2 = zc_farkas_i128_mul_i64(cert->q, e2->c[j]);
        ZcFarkasI128 rhs;
        if (!zc_farkas_i128_sub(q1, q2, &rhs)) {
            return ZC_FARKAS_ERR_OVERFLOW;
        }
        if (!zc_farkas_i128_eq(lhs, rhs)) {
            return ZC_FARKAS_ERR_COMB_MISMATCH;
        }
    }

    ZcFarkasI128 pb;
    st = zc_farkas_dot_pb(poly, cert->p, &pb);
    if (st != ZC_FARKAS_OK) {
        return st;
    }
    ZcFarkasI128 qc1 = zc_farkas_i128_mul_i64(cert->q, e1->c0);
    ZcFarkasI128 qc2 = zc_farkas_i128_mul_i64(cert->q, e2->c0);
    ZcFarkasI128 qd  = zc_farkas_i128_mul_i64(cert->q, delta);

    ZcFarkasI128 diff;
    if (!zc_farkas_i128_sub(qc1, qc2, &diff)) {
        return ZC_FARKAS_ERR_OVERFLOW;
    }
    if (!zc_farkas_i128_add(diff, qd, &diff)) {
        return ZC_FARKAS_ERR_OVERFLOW;
    }
    ZcFarkasI128 sum;
    if (!zc_farkas_i128_add(pb, diff, &sum)) {
        return ZC_FARKAS_ERR_OVERFLOW;
    }
    if (zc_farkas_i128_cmp(sum, zc_farkas_i128_zero()) > 0) {
        return ZC_FARKAS_ERR_RHS_VIOLATED;
    }
    return ZC_FARKAS_OK;
}

static inline ZcFarkasStatus zc_farkas_verify_affine_upper(
    const ZcFarkasPoly *poly,
    const ZcFarkasCert *cert,
    const ZcFarkasAffine *e1,
    const ZcFarkasAffine *e2
) {
    return zc_farkas_verify_affine_le_shifted(poly, cert, e1, e2, 0);
}

static inline ZcFarkasStatus zc_farkas_verify_affine_lt(
    const ZcFarkasPoly *poly,
    const ZcFarkasCert *cert,
    const ZcFarkasAffine *e1,
    const ZcFarkasAffine *e2
) {
    return zc_farkas_verify_affine_le_shifted(poly, cert, e1, e2, 1);
}

/*
 * Verify constant-length Polyhedral BCE: 0 <= idx(x) < len.
 * Given lower witness for L >= 0 and upper witness for U < len.
 */
static inline ZcFarkasStatus zc_farkas_verify_bce_const(
    const ZcFarkasPoly *poly,
    const ZcFarkasCert *cert_lo,
    const ZcFarkasCert *cert_hi,
    const ZcFarkasAffine *idx,
    int64_t L,
    int64_t U,
    int64_t len
) {
    if (L < 0 || U >= len) {
        return ZC_FARKAS_ERR_BOUND_INVALID;
    }
    ZcFarkasStatus st = zc_farkas_verify_lower(poly, cert_lo, idx, L);
    if (st != ZC_FARKAS_OK) {
        return st;
    }
    return zc_farkas_verify_upper(poly, cert_hi, idx, U);
}

/*
 * Verify parametric Polyhedral BCE: 0 <= idx(x) < len(x).
 */
static inline ZcFarkasStatus zc_farkas_verify_bce(
    const ZcFarkasPoly *poly,
    const ZcFarkasCert *cert_lo,
    const ZcFarkasCert *cert_hi,
    const ZcFarkasAffine *idx,
    const ZcFarkasAffine *len_expr
) {
    ZcFarkasStatus st = zc_farkas_verify_lower(poly, cert_lo, idx, 0);
    if (st != ZC_FARKAS_OK) {
        return st;
    }
    return zc_farkas_verify_affine_lt(poly, cert_hi, idx, len_expr);
}

/*
 * Verify Overflow-Freedom: lo <= expr(x) <= hi (e.g., INT32_MIN..INT32_MAX or INT64_MIN..INT64_MAX).
 */
static inline ZcFarkasStatus zc_farkas_verify_no_overflow(
    const ZcFarkasPoly *poly,
    const ZcFarkasCert *cert_lo,
    const ZcFarkasCert *cert_hi,
    const ZcFarkasAffine *expr,
    int64_t lo,
    int64_t hi
) {
    if (lo > hi) {
        return ZC_FARKAS_ERR_BOUND_INVALID;
    }
    ZcFarkasStatus st = zc_farkas_verify_lower(poly, cert_lo, expr, lo);
    if (st != ZC_FARKAS_OK) {
        return st;
    }
    return zc_farkas_verify_upper(poly, cert_hi, expr, hi);
}

/*
 * Verify half-open slice range disjointness: [r1.lo(x), r1.hi(x)) ∩ [r2.lo(x), r2.hi(x)) = ∅.
 * If `r1_before_r2` is true, certifies r1.hi(x) <= r2.lo(x).
 * Otherwise, certifies r2.hi(x) <= r1.lo(x).
 */
static inline ZcFarkasStatus zc_farkas_verify_disjoint(
    const ZcFarkasPoly *poly,
    const ZcFarkasCert *cert,
    const ZcFarkasRange *r1,
    const ZcFarkasRange *r2,
    bool r1_before_r2
) {
    if (poly == NULL || r1 == NULL || r2 == NULL) {
        return ZC_FARKAS_ERR_INVALID_ARG;
    }
    if (poly->d > 0u &&
        (r1->lo.c == NULL || r1->hi.c == NULL || r2->lo.c == NULL || r2->hi.c == NULL)) {
        return ZC_FARKAS_ERR_INVALID_ARG;
    }
    if (r1_before_r2) {
        return zc_farkas_verify_affine_upper(poly, cert, &r1->hi, &r2->lo);
    } else {
        return zc_farkas_verify_affine_upper(poly, cert, &r2->hi, &r1->lo);
    }
}

/*
 * Verify 2D Bilinear Stencil Lifting:
 * Certifies 0 <= row(x) < H(x) and 0 <= col(x) < W(x), which by Lean 4 theorem
 * `farkas_2d_stencil_sound` implies 0 <= row(x) * W(x) + col(x) < H(x) * W(x).
 */
static inline ZcFarkasStatus zc_farkas_verify_2d_stencil(
    const ZcFarkasPoly *poly,
    const ZcFarkasCert *row_lo,
    const ZcFarkasCert *row_hi,
    const ZcFarkasCert *col_lo,
    const ZcFarkasCert *col_hi,
    const ZcFarkasAffine *row_expr,
    const ZcFarkasAffine *col_expr,
    const ZcFarkasAffine *h_expr,
    const ZcFarkasAffine *w_expr
) {
    ZcFarkasStatus st = zc_farkas_verify_bce(poly, row_lo, row_hi, row_expr, h_expr);
    if (st != ZC_FARKAS_OK) {
        return st;
    }
    return zc_farkas_verify_bce(poly, col_lo, col_hi, col_expr, w_expr);
}

/*
 * Verify Polyhedron Infeasibility Witness (Dead-Branch Elimination):
 * Checks:
 *   1. p[i] >= 0 for all i < m
 *   2. For each j < d: sum_i p[i] * A[i, j] == 0
 *   3. dot(p, b) < 0
 */
static inline ZcFarkasStatus zc_farkas_verify_infeasible(
    const ZcFarkasPoly *poly,
    const int64_t *p
) {
    ZcFarkasStatus st = zc_farkas_validate_poly_and_p(poly, p);
    if (st != ZC_FARKAS_OK) {
        return st;
    }

    ZcFarkasI128 zero = zc_farkas_i128_zero();
    for (size_t j = 0u; j < poly->d; ++j) {
        ZcFarkasI128 col_sum;
        st = zc_farkas_col_combine(poly, p, j, &col_sum);
        if (st != ZC_FARKAS_OK) {
            return st;
        }
        if (!zc_farkas_i128_eq(col_sum, zero)) {
            return ZC_FARKAS_ERR_COMB_MISMATCH;
        }
    }

    ZcFarkasI128 pb;
    st = zc_farkas_dot_pb(poly, p, &pb);
    if (st != ZC_FARKAS_OK) {
        return st;
    }
    if (zc_farkas_i128_cmp(pb, zero) >= 0) {
        return ZC_FARKAS_ERR_RHS_VIOLATED;
    }
    return ZC_FARKAS_OK;
}

#ifdef __cplusplus
}
#endif

#endif /* ZCVID_FARKAS_CERT_H */
