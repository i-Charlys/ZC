/*
 * zcvid_aara_stack.h - Brique 2: Static Stack High-Water-Mark Bounds via
 *                      Polynomial AARA, Sized Types & Farkas Certificates
 *                      (Strict Header-Only ISO C11, Zero Heap)
 *
 * Mirrors `lean4/ZcvidAaraSizedStack.lean` and integrates directly with
 * Brique 1 (`csrc/zcvid_region_dps.h`) to statically compute exact stack
 * and DPS cursor byte reservations BEFORE function entry (eliminating OOM):
 *   1. Overflow-checked exact `int64_t`/`uint64_t` arithmetic (zero floats,
 *      zero UB, zero heap, `-Wpedantic -Wall -Wextra -Werror` clean).
 *   2. Cleared-denominator rational LP Primal, Farkas Infeasibility, and
 *      Primal-Dual Optimality Certificate Verifiers (arbitrary `Dp, Dd >= 1`).
 *   3. Binomial-basis polynomial potentials `Phi_p(n) = (q0 + sum p_k C(n, k+1)) / D`,
 *      exact linear Pascal shift operator, and bivariate graph potentials
 *      `Phi(V, E)`.
 *   4. Non-monotone stack trace monoid `(hwm, net)` with LIFO scoped frame
 *      reclamation (`scoped k body`), proof-carrying `ZcAaraAnnotProg`
 *      verifier with cycle/depth guards, and operational trace evaluator.
 *   5. Sized-Type static stack budget calculators (balanced trees `O(log n)`
 *      call stack + `O(n)` DPS, dynamic list/graph filters, quadratic pairs,
 *      cubic triples) ready to size Brique 1 `ZcRegionStack` frames.
 */

#ifndef ZCVID_AARA_STACK_H
#define ZCVID_AARA_STACK_H

#include <limits.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <string.h>

#ifdef __cplusplus
extern "C" {
#endif

/* =========================================================================
 * 0. Limits, Status Codes & Portable Overflow-Checked Arithmetic
 * ========================================================================= */

#define ZC_AARA_MAX_DEG    8u
#define ZC_AARA_MAX_ROWS   32u
#define ZC_AARA_MAX_COLS   32u
#define ZC_AARA_MAX_NODES  128u
#define ZC_AARA_NONE       UINT32_MAX

typedef enum {
    ZC_AARA_OK = 0,
    ZC_AARA_ERR_INVALID_ARG       = 1,
    ZC_AARA_ERR_OVERFLOW          = 2,
    ZC_AARA_ERR_PRIMAL_INFEASIBLE = 3,
    ZC_AARA_ERR_FARKAS_INVALID    = 4,
    ZC_AARA_ERR_DUAL_INFEASIBLE   = 5,
    ZC_AARA_ERR_DUALITY_GAP       = 6,
    ZC_AARA_ERR_ANNOT_INVALID     = 7,
    ZC_AARA_ERR_CYCLE_DETECTED    = 8,
    ZC_AARA_ERR_BUDGET_EXCEEDED   = 9
} ZcAaraStatus;

static inline bool zc_aara_add_i64(int64_t a, int64_t b, int64_t *out) {
    if ((b > 0 && a > INT64_MAX - b) || (b < 0 && a < INT64_MIN - b)) {
        return false;
    }
    *out = a + b;
    return true;
}

static inline bool zc_aara_sub_i64(int64_t a, int64_t b, int64_t *out) {
    if ((b < 0 && a > INT64_MAX + b) || (b > 0 && a < INT64_MIN + b)) {
        return false;
    }
    *out = a - b;
    return true;
}

static inline bool zc_aara_mul_i64(int64_t a, int64_t b, int64_t *out) {
    if (a == 0 || b == 0) {
        *out = 0;
        return true;
    }
    if (a == -1 && b == INT64_MIN) return false;
    if (b == -1 && a == INT64_MIN) return false;
    if (a > 0) {
        if (b > 0) {
            if (a > INT64_MAX / b) return false;
        } else {
            if (b < INT64_MIN / a) return false;
        }
    } else {
        if (b > 0) {
            if (a < INT64_MIN / b) return false;
        } else {
            if (a < INT64_MAX / b) return false;
        }
    }
    *out = a * b;
    return true;
}

static inline bool zc_aara_add_u64(uint64_t a, uint64_t b, uint64_t *out) {
    if (a > UINT64_MAX - b) return false;
    *out = a + b;
    return true;
}

static inline bool zc_aara_mul_u64(uint64_t a, uint64_t b, uint64_t *out) {
    if (a == 0u || b == 0u) {
        *out = 0u;
        return true;
    }
    if (a > UINT64_MAX / b) return false;
    *out = a * b;
    return true;
}

static inline uint64_t zc_aara_gcd_u64(uint64_t a, uint64_t b) {
    while (b != 0u) {
        uint64_t t = a % b;
        a = b;
        b = t;
    }
    return a;
}

/* Exact portable unsigned 64x64 -> 128-bit product (zero __int128, zero UB). */
static inline void zc_aara_mul_u64_to_u128(uint64_t a, uint64_t b, uint64_t *hi, uint64_t *lo) {
    uint64_t a_lo = a & 0xFFFFFFFFULL;
    uint64_t a_hi = a >> 32u;
    uint64_t b_lo = b & 0xFFFFFFFFULL;
    uint64_t b_hi = b >> 32u;

    uint64_t p0 = a_lo * b_lo;
    uint64_t p1 = a_lo * b_hi;
    uint64_t p2 = a_hi * b_lo;
    uint64_t p3 = a_hi * b_hi;

    uint64_t mid = (p0 >> 32u) + (p1 & 0xFFFFFFFFULL) + (p2 & 0xFFFFFFFFULL);
    *lo = (p0 & 0xFFFFFFFFULL) | (mid << 32u);
    *hi = p3 + (p1 >> 32u) + (p2 >> 32u) + (mid >> 32u);
}

/* Exact portable signed 128-bit product equality: a * b == c * d (never overflows!). */
static inline bool zc_aara_mul_eq_i128(int64_t a, int64_t b, int64_t c, int64_t d) {
    bool neg_l = (a < 0) != (b < 0);
    bool neg_r = (c < 0) != (d < 0);
    uint64_t ua = (a < 0) ? (0ULL - (uint64_t)a) : (uint64_t)a;
    uint64_t ub = (b < 0) ? (0ULL - (uint64_t)b) : (uint64_t)b;
    uint64_t uc = (c < 0) ? (0ULL - (uint64_t)c) : (uint64_t)c;
    uint64_t ud = (d < 0) ? (0ULL - (uint64_t)d) : (uint64_t)d;

    uint64_t l_hi = 0u, l_lo = 0u, r_hi = 0u, r_lo = 0u;
    zc_aara_mul_u64_to_u128(ua, ub, &l_hi, &l_lo);
    zc_aara_mul_u64_to_u128(uc, ud, &r_hi, &r_lo);

    if (l_hi == 0u && l_lo == 0u && r_hi == 0u && r_lo == 0u) return true;
    return (neg_l == neg_r) && (l_hi == r_hi) && (l_lo == r_lo);
}

/* Exact overflow-checked binomial coefficient C(n, k). */
static inline bool zc_aara_choose_u64(uint64_t n, uint32_t k, uint64_t *out) {
    if (out == NULL) return false;
    if (k == 0u) {
        *out = 1u;
        return true;
    }
    if ((uint64_t)k > n) {
        *out = 0u;
        return true;
    }
    uint64_t kk = (uint64_t)k;
    if (kk > n - kk) kk = n - kk;
    uint64_t res = 1u;
    for (uint64_t i = 1u; i <= kk; ++i) {
        uint64_t num = n - kk + i;
        uint64_t den = i;
        uint64_t g1 = zc_aara_gcd_u64(num, den);
        num /= g1;
        den /= g1;
        uint64_t g2 = zc_aara_gcd_u64(res, den);
        res /= g2;
        den /= g2;
        /* Now den == 1 mathematically; verify defensively. */
        if (den != 1u) return false;
        if (!zc_aara_mul_u64(res, num, &res)) return false;
    }
    *out = res;
    return true;
}

/* Exact ceiling division ceil(num / den) for num >= 0, den > 0. */
static inline bool zc_aara_ceil_div_nonneg(int64_t num, int64_t den, uint64_t *out) {
    if (out == NULL || num < 0 || den <= 0) return false;
    uint64_t u_num = (uint64_t)num;
    uint64_t u_den = (uint64_t)den;
    uint64_t q = u_num / u_den;
    uint64_t r = u_num % u_den;
    if (r != 0u) {
        if (q == UINT64_MAX) return false;
        q += 1u;
    }
    *out = q;
    return true;
}

static inline uint32_t zc_aara_log2_floor(uint64_t n) {
    uint32_t r = 0u;
    while (n >= 2u) {
        n >>= 1u;
        r += 1u;
    }
    return r;
}

/* =========================================================================
 * 1. Exact Cleared-Denominator Rational LP & Farkas Certificate Verifiers
 * ========================================================================= */

typedef struct {
    uint32_t rows; /* m */
    uint32_t cols; /* k */
    int64_t  A[ZC_AARA_MAX_ROWS][ZC_AARA_MAX_COLS];
    int64_t  b[ZC_AARA_MAX_ROWS];
    int64_t  c[ZC_AARA_MAX_COLS];
} ZcAaraLp;

static inline bool zc_aara_lp_dims_valid(const ZcAaraLp *lp) {
    return lp != NULL &&
           lp->rows <= ZC_AARA_MAX_ROWS &&
           lp->cols <= ZC_AARA_MAX_COLS;
}

/* Verify PrimalFeasible(A, b, D, x): D > 0, x >= 0, A x >= D b. */
static inline ZcAaraStatus zc_aara_check_primal(
    const ZcAaraLp *lp, int64_t D, const int64_t *x
) {
    if (!zc_aara_lp_dims_valid(lp) || (lp->cols > 0u && x == NULL) || D <= 0) {
        return ZC_AARA_ERR_INVALID_ARG;
    }
    for (uint32_t j = 0u; j < lp->cols; ++j) {
        if (x[j] < 0) return ZC_AARA_ERR_PRIMAL_INFEASIBLE;
    }
    for (uint32_t i = 0u; i < lp->rows; ++i) {
        int64_t lhs = 0;
        for (uint32_t j = 0u; j < lp->cols; ++j) {
            int64_t prod = 0;
            if (!zc_aara_mul_i64(lp->A[i][j], x[j], &prod)) return ZC_AARA_ERR_OVERFLOW;
            if (!zc_aara_add_i64(lhs, prod, &lhs)) return ZC_AARA_ERR_OVERFLOW;
        }
        int64_t rhs = 0;
        if (!zc_aara_mul_i64(D, lp->b[i], &rhs)) return ZC_AARA_ERR_OVERFLOW;
        if (lhs < rhs) return ZC_AARA_ERR_PRIMAL_INFEASIBLE;
    }
    return ZC_AARA_OK;
}

/* Verify FarkasWitness(A, b, y): y >= 0, y^T A <= 0, y^T b > 0.
 * Proves NO rational solution (D > 0, x >= 0, A x >= D b) exists. */
static inline ZcAaraStatus zc_aara_check_farkas(
    const ZcAaraLp *lp, const int64_t *y
) {
    if (!zc_aara_lp_dims_valid(lp) || (lp->rows > 0u && y == NULL)) {
        return ZC_AARA_ERR_INVALID_ARG;
    }
    for (uint32_t i = 0u; i < lp->rows; ++i) {
        if (y[i] < 0) return ZC_AARA_ERR_FARKAS_INVALID;
    }
    for (uint32_t j = 0u; j < lp->cols; ++j) {
        int64_t col_sum = 0;
        for (uint32_t i = 0u; i < lp->rows; ++i) {
            int64_t prod = 0;
            if (!zc_aara_mul_i64(y[i], lp->A[i][j], &prod)) return ZC_AARA_ERR_OVERFLOW;
            if (!zc_aara_add_i64(col_sum, prod, &col_sum)) return ZC_AARA_ERR_OVERFLOW;
        }
        if (col_sum > 0) return ZC_AARA_ERR_FARKAS_INVALID;
    }
    int64_t yb = 0;
    for (uint32_t i = 0u; i < lp->rows; ++i) {
        int64_t prod = 0;
        if (!zc_aara_mul_i64(y[i], lp->b[i], &prod)) return ZC_AARA_ERR_OVERFLOW;
        if (!zc_aara_add_i64(yb, prod, &yb)) return ZC_AARA_ERR_OVERFLOW;
    }
    if (yb <= 0) return ZC_AARA_ERR_FARKAS_INVALID;
    return ZC_AARA_OK;
}

/* Verify Strong-Duality Global Optimality Certificate:
 *   1. PrimalFeasible(A, b, Dp, x)
 *   2. DualFeasible(A, c, Dd, y): Dd > 0, y >= 0, y^T A <= Dd * c
 *   3. Zero duality gap: Dp * (y^T b) == Dd * (c^T x) */
static inline ZcAaraStatus zc_aara_check_dual_opt(
    const ZcAaraLp *lp,
    int64_t Dp, const int64_t *x,
    int64_t Dd, const int64_t *y
) {
    ZcAaraStatus st = zc_aara_check_primal(lp, Dp, x);
    if (st != ZC_AARA_OK) return st;
    if ((lp->rows > 0u && y == NULL) || Dd <= 0) return ZC_AARA_ERR_INVALID_ARG;

    for (uint32_t i = 0u; i < lp->rows; ++i) {
        if (y[i] < 0) return ZC_AARA_ERR_DUAL_INFEASIBLE;
    }
    for (uint32_t j = 0u; j < lp->cols; ++j) {
        int64_t yAj = 0;
        for (uint32_t i = 0u; i < lp->rows; ++i) {
            int64_t prod = 0;
            if (!zc_aara_mul_i64(y[i], lp->A[i][j], &prod)) return ZC_AARA_ERR_OVERFLOW;
            if (!zc_aara_add_i64(yAj, prod, &yAj)) return ZC_AARA_ERR_OVERFLOW;
        }
        int64_t rhs = 0;
        if (!zc_aara_mul_i64(Dd, lp->c[j], &rhs)) return ZC_AARA_ERR_OVERFLOW;
        if (yAj > rhs) return ZC_AARA_ERR_DUAL_INFEASIBLE;
    }

    int64_t yb = 0;
    for (uint32_t i = 0u; i < lp->rows; ++i) {
        int64_t prod = 0;
        if (!zc_aara_mul_i64(y[i], lp->b[i], &prod)) return ZC_AARA_ERR_OVERFLOW;
        if (!zc_aara_add_i64(yb, prod, &yb)) return ZC_AARA_ERR_OVERFLOW;
    }
    int64_t cx = 0;
    for (uint32_t j = 0u; j < lp->cols; ++j) {
        int64_t prod = 0;
        if (!zc_aara_mul_i64(lp->c[j], x[j], &prod)) return ZC_AARA_ERR_OVERFLOW;
        if (!zc_aara_add_i64(cx, prod, &cx)) return ZC_AARA_ERR_OVERFLOW;
    }
    /* Exact portable 128-bit equality Dp * yb == Dd * cx (zero spurious 64-bit overflow). */
    if (!zc_aara_mul_eq_i128(Dp, yb, Dd, cx)) return ZC_AARA_ERR_DUALITY_GAP;
    return ZC_AARA_OK;
}

/* =========================================================================
 * 2. Polynomial Potentials in Binomial Basis & Bivariate Graph Potentials
 * ========================================================================= */

typedef struct {
    uint32_t degree; /* 1..ZC_AARA_MAX_DEG: uses coeff[0..degree-1] for C(n,1)..C(n,degree) */
    int64_t  D;      /* cleared common denominator > 0 */
    int64_t  q0;     /* constant potential numerator */
    int64_t  p[ZC_AARA_MAX_DEG];
} ZcAaraPoly;

/* Linear Pascal shift on vector p: (shift p)[k] = p[k] + p[k+1]. */
static inline ZcAaraStatus zc_aara_poly_shift_vec(
    uint32_t degree, const int64_t *in_p, int64_t *out_p
) {
    if (degree == 0u || degree > ZC_AARA_MAX_DEG || in_p == NULL || out_p == NULL) {
        return ZC_AARA_ERR_INVALID_ARG;
    }
    for (uint32_t k = 0u; k < degree; ++k) {
        if (k + 1u < degree) {
            if (!zc_aara_add_i64(in_p[k], in_p[k + 1u], &out_p[k])) {
                return ZC_AARA_ERR_OVERFLOW;
            }
        } else {
            out_p[k] = in_p[k];
        }
    }
    return ZC_AARA_OK;
}

/* Exact numerator evaluation: q0 + sum_{k=0}^{degree-1} p[k] * C(n, k+1). */
static inline ZcAaraStatus zc_aara_poly_eval_num(
    const ZcAaraPoly *poly, uint64_t n, int64_t *out_num
) {
    if (poly == NULL || out_num == NULL ||
        poly->degree == 0u || poly->degree > ZC_AARA_MAX_DEG || poly->D <= 0) {
        return ZC_AARA_ERR_INVALID_ARG;
    }
    int64_t acc = poly->q0;
    for (uint32_t k = 0u; k < poly->degree; ++k) {
        if (poly->p[k] == 0) continue;
        uint64_t binom = 0u;
        if (!zc_aara_choose_u64(n, k + 1u, &binom)) return ZC_AARA_ERR_OVERFLOW;
        if (binom > (uint64_t)INT64_MAX) return ZC_AARA_ERR_OVERFLOW;
        int64_t term = 0;
        if (!zc_aara_mul_i64(poly->p[k], (int64_t)binom, &term)) return ZC_AARA_ERR_OVERFLOW;
        if (!zc_aara_add_i64(acc, term, &acc)) return ZC_AARA_ERR_OVERFLOW;
    }
    *out_num = acc;
    return ZC_AARA_OK;
}

/* Exact integer byte reservation: ceil(Phi(n) / D). */
static inline ZcAaraStatus zc_aara_poly_reserve_bytes(
    const ZcAaraPoly *poly, uint64_t n, uint64_t *out_bytes
) {
    if (out_bytes == NULL) return ZC_AARA_ERR_INVALID_ARG;
    int64_t num = 0;
    ZcAaraStatus st = zc_aara_poly_eval_num(poly, n, &num);
    if (st != ZC_AARA_OK) return st;
    if (!zc_aara_ceil_div_nonneg(num, poly->D, out_bytes)) {
        return ZC_AARA_ERR_INVALID_ARG;
    }
    return ZC_AARA_OK;
}

/* Bivariate graph potential: (q0 + pV*V + pV2*C(V,2) + pE*E + pVE*V*E) / D. */
typedef struct {
    int64_t D;
    int64_t q0;
    int64_t pV;
    int64_t pV2;
    int64_t pE;
    int64_t pVE;
} ZcAaraGraphPoly;

static inline ZcAaraStatus zc_aara_graph_reserve_bytes(
    const ZcAaraGraphPoly *gp, uint64_t V, uint64_t E, uint64_t *out_bytes
) {
    if (gp == NULL || out_bytes == NULL || gp->D <= 0) return ZC_AARA_ERR_INVALID_ARG;
    int64_t acc = gp->q0, t = 0;
    if (gp->pV != 0) {
        if (V > (uint64_t)INT64_MAX) return ZC_AARA_ERR_OVERFLOW;
        if (!zc_aara_mul_i64(gp->pV, (int64_t)V, &t) || !zc_aara_add_i64(acc, t, &acc)) {
            return ZC_AARA_ERR_OVERFLOW;
        }
    }
    if (gp->pV2 != 0) {
        uint64_t cV2 = 0u;
        if (!zc_aara_choose_u64(V, 2u, &cV2) || cV2 > (uint64_t)INT64_MAX) return ZC_AARA_ERR_OVERFLOW;
        if (!zc_aara_mul_i64(gp->pV2, (int64_t)cV2, &t) || !zc_aara_add_i64(acc, t, &acc)) {
            return ZC_AARA_ERR_OVERFLOW;
        }
    }
    if (gp->pE != 0) {
        if (E > (uint64_t)INT64_MAX) return ZC_AARA_ERR_OVERFLOW;
        if (!zc_aara_mul_i64(gp->pE, (int64_t)E, &t) || !zc_aara_add_i64(acc, t, &acc)) {
            return ZC_AARA_ERR_OVERFLOW;
        }
    }
    if (gp->pVE != 0) {
        uint64_t ve_u = 0u;
        if (!zc_aara_mul_u64(V, E, &ve_u) || ve_u > (uint64_t)INT64_MAX) return ZC_AARA_ERR_OVERFLOW;
        if (!zc_aara_mul_i64(gp->pVE, (int64_t)ve_u, &t) || !zc_aara_add_i64(acc, t, &acc)) {
            return ZC_AARA_ERR_OVERFLOW;
        }
    }
    if (!zc_aara_ceil_div_nonneg(acc, gp->D, out_bytes)) return ZC_AARA_ERR_INVALID_ARG;
    return ZC_AARA_OK;
}

/* =========================================================================
 * 3. Non-Monotone Stack Trace Monoid & Proof-Carrying AARA AST Verifier
 * ========================================================================= */

typedef struct {
    int64_t hwm;
    int64_t net;
} ZcAaraTrace;

static inline bool zc_aara_trace_seq(ZcAaraTrace t1, ZcAaraTrace t2, ZcAaraTrace *out) {
    if (out == NULL) return false;
    int64_t cand = 0, net = 0;
    if (!zc_aara_add_i64(t1.net, t2.hwm, &cand)) return false;
    if (!zc_aara_add_i64(t1.net, t2.net, &net))  return false;
    out->hwm = (t1.hwm >= cand) ? t1.hwm : cand;
    out->net = net;
    return true;
}

static inline bool zc_aara_trace_scoped(uint64_t k, ZcAaraTrace body, ZcAaraTrace *out) {
    if (out == NULL || k > (uint64_t)INT64_MAX) return false;
    int64_t h = 0;
    if (!zc_aara_add_i64((int64_t)k, body.hwm, &h)) return false;
    out->hwm = h;
    out->net = body.net;
    return true;
}

typedef enum {
    ZC_AARA_NODE_NOP = 0,
    ZC_AARA_NODE_DPS_EMIT,
    ZC_AARA_NODE_SCOPED,
    ZC_AARA_NODE_SEQ,
    ZC_AARA_NODE_DYN_BRANCH,
    ZC_AARA_NODE_WEAKEN,
    ZC_AARA_NODE_FRAME,
    ZC_AARA_NODE_FOLD_LIST
} ZcAaraNodeKind;

typedef struct {
    ZcAaraNodeKind kind;
    uint32_t       child_a;
    uint32_t       child_b;
    uint32_t       branch_id;
    uint64_t       bytes;          /* k for DPS_EMIT, SCOPED, FOLD_LIST frame */
    int64_t        q_in;
    int64_t        q_out;
    int64_t        fold_slack;     /* s >= 0 for FOLD_LIST */
    int64_t        p_in[ZC_AARA_MAX_DEG];
    int64_t        p_out[ZC_AARA_MAX_DEG];
    int64_t        frame_r[ZC_AARA_MAX_DEG]; /* r >= 0 for FRAME */
} ZcAaraAnnotNode;

typedef struct {
    uint32_t        degree; /* 1..ZC_AARA_MAX_DEG */
    int64_t         D;      /* cleared denominator > 0 */
    uint32_t        node_count;
    ZcAaraAnnotNode nodes[ZC_AARA_MAX_NODES];
} ZcAaraAnnotProg;

/* Internal computed summary of a verified node's exact (inQ, inP, outQ, outP). */
typedef struct {
    int64_t in_q;
    int64_t out_q;
    int64_t in_p[ZC_AARA_MAX_DEG];
    int64_t out_p[ZC_AARA_MAX_DEG];
} ZcAaraNodeSig;

/* Compute and verify one node's signature assuming all child signatures are already verified. */
static inline ZcAaraStatus zc_aara_verify_node_local(
    const ZcAaraAnnotProg *prog,
    uint32_t id,
    const ZcAaraNodeSig *sigs,
    ZcAaraNodeSig *out_sig
) {
    const ZcAaraAnnotNode *nd = &prog->nodes[id];
    uint32_t deg = prog->degree;
    int64_t D = prog->D;
    ZcAaraNodeSig sig;
    memset(&sig, 0, sizeof(sig));
    ZcAaraStatus st = ZC_AARA_OK;

    switch (nd->kind) {
        case ZC_AARA_NODE_NOP: {
            if (nd->q_in < 0) return ZC_AARA_ERR_ANNOT_INVALID;
            for (uint32_t k = 0u; k < deg; ++k) {
                if (nd->p_in[k] < 0) return ZC_AARA_ERR_ANNOT_INVALID;
                sig.in_p[k] = nd->p_in[k];
                sig.out_p[k] = nd->p_in[k];
            }
            sig.in_q = nd->q_in;
            sig.out_q = nd->q_in;
            break;
        }
        case ZC_AARA_NODE_DPS_EMIT: {
            if (nd->bytes > (uint64_t)INT64_MAX) return ZC_AARA_ERR_OVERFLOW;
            int64_t dk = 0, q_rem = 0;
            if (!zc_aara_mul_i64(D, (int64_t)nd->bytes, &dk)) return ZC_AARA_ERR_OVERFLOW;
            if (nd->q_in < dk) return ZC_AARA_ERR_ANNOT_INVALID;
            if (!zc_aara_sub_i64(nd->q_in, dk, &q_rem)) return ZC_AARA_ERR_OVERFLOW;
            for (uint32_t k = 0u; k < deg; ++k) {
                if (nd->p_in[k] < 0) return ZC_AARA_ERR_ANNOT_INVALID;
                sig.in_p[k] = nd->p_in[k];
                sig.out_p[k] = nd->p_in[k];
            }
            sig.in_q = nd->q_in;
            sig.out_q = q_rem;
            break;
        }
        case ZC_AARA_NODE_SCOPED: {
            if (nd->bytes > (uint64_t)INT64_MAX) return ZC_AARA_ERR_OVERFLOW;
            const ZcAaraNodeSig *bs = &sigs[nd->child_a];
            int64_t dk = 0;
            if (!zc_aara_mul_i64(D, (int64_t)nd->bytes, &dk)) return ZC_AARA_ERR_OVERFLOW;
            if (!zc_aara_add_i64(dk, bs->in_q, &sig.in_q)) return ZC_AARA_ERR_OVERFLOW;
            if (!zc_aara_add_i64(dk, bs->out_q, &sig.out_q)) return ZC_AARA_ERR_OVERFLOW;
            for (uint32_t k = 0u; k < deg; ++k) {
                sig.in_p[k] = bs->in_p[k];
                sig.out_p[k] = bs->out_p[k];
            }
            break;
        }
        case ZC_AARA_NODE_SEQ: {
            const ZcAaraNodeSig *s1 = &sigs[nd->child_a];
            const ZcAaraNodeSig *s2 = &sigs[nd->child_b];
            if (s1->out_q != s2->in_q) return ZC_AARA_ERR_ANNOT_INVALID;
            for (uint32_t k = 0u; k < deg; ++k) {
                if (s1->out_p[k] != s2->in_p[k]) return ZC_AARA_ERR_ANNOT_INVALID;
                sig.in_p[k] = s1->in_p[k];
                sig.out_p[k] = s2->out_p[k];
            }
            sig.in_q = s1->in_q;
            sig.out_q = s2->out_q;
            break;
        }
        case ZC_AARA_NODE_DYN_BRANCH: {
            const ZcAaraNodeSig *s1 = &sigs[nd->child_a];
            const ZcAaraNodeSig *s2 = &sigs[nd->child_b];
            if (s1->in_q != s2->in_q || s1->out_q != s2->out_q) return ZC_AARA_ERR_ANNOT_INVALID;
            for (uint32_t k = 0u; k < deg; ++k) {
                if (s1->in_p[k] != s2->in_p[k] || s1->out_p[k] != s2->out_p[k]) {
                    return ZC_AARA_ERR_ANNOT_INVALID;
                }
                sig.in_p[k] = s1->in_p[k];
                sig.out_p[k] = s1->out_p[k];
            }
            sig.in_q = s1->in_q;
            sig.out_q = s1->out_q;
            break;
        }
        case ZC_AARA_NODE_WEAKEN: {
            const ZcAaraNodeSig *cs = &sigs[nd->child_a];
            if (cs->in_q > nd->q_in || nd->q_out < 0 || nd->q_out > cs->out_q) {
                return ZC_AARA_ERR_ANNOT_INVALID;
            }
            for (uint32_t k = 0u; k < deg; ++k) {
                if (cs->in_p[k] > nd->p_in[k] || nd->p_out[k] < 0 || nd->p_out[k] > cs->out_p[k]) {
                    return ZC_AARA_ERR_ANNOT_INVALID;
                }
                sig.in_p[k] = nd->p_in[k];
                sig.out_p[k] = nd->p_out[k];
            }
            sig.in_q = nd->q_in;
            sig.out_q = nd->q_out;
            break;
        }
        case ZC_AARA_NODE_FRAME: {
            const ZcAaraNodeSig *cs = &sigs[nd->child_a];
            sig.in_q = cs->in_q;
            sig.out_q = cs->out_q;
            for (uint32_t k = 0u; k < deg; ++k) {
                if (nd->frame_r[k] < 0) return ZC_AARA_ERR_ANNOT_INVALID;
                if (!zc_aara_add_i64(cs->in_p[k], nd->frame_r[k], &sig.in_p[k])) {
                    return ZC_AARA_ERR_OVERFLOW;
                }
                if (!zc_aara_add_i64(cs->out_p[k], nd->frame_r[k], &sig.out_p[k])) {
                    return ZC_AARA_ERR_OVERFLOW;
                }
            }
            break;
        }
        case ZC_AARA_NODE_FOLD_LIST: {
            if (nd->bytes > (uint64_t)INT64_MAX) return ZC_AARA_ERR_OVERFLOW;
            const ZcAaraNodeSig *ss = &sigs[nd->child_a];

            if (nd->q_in < 0 || nd->q_out < 0 || nd->q_out > nd->q_in || nd->fold_slack < 0) {
                return ZC_AARA_ERR_ANNOT_INVALID;
            }
            for (uint32_t k = 0u; k < deg; ++k) {
                if (nd->p_in[k] < 0 || nd->p_out[k] < 0) return ZC_AARA_ERR_ANNOT_INVALID;
            }
            int64_t dframe = 0, q_plus_p0 = 0, step_in_q = 0, step_out_q = 0, out0_cap = 0;
            if (!zc_aara_mul_i64(D, (int64_t)nd->bytes, &dframe)) return ZC_AARA_ERR_OVERFLOW;
            if (!zc_aara_add_i64(nd->q_in, nd->p_in[0], &q_plus_p0)) return ZC_AARA_ERR_OVERFLOW;
            if (dframe > q_plus_p0) return ZC_AARA_ERR_ANNOT_INVALID;
            if (!zc_aara_sub_i64(q_plus_p0, dframe, &step_in_q)) return ZC_AARA_ERR_OVERFLOW;
            if (!zc_aara_add_i64(nd->q_in, nd->fold_slack, &step_out_q)) return ZC_AARA_ERR_OVERFLOW;
            if (!zc_aara_add_i64(dframe, nd->fold_slack, &out0_cap)) return ZC_AARA_ERR_OVERFLOW;

            int64_t shifted_p[ZC_AARA_MAX_DEG];
            int64_t shifted_pout[ZC_AARA_MAX_DEG];
            st = zc_aara_poly_shift_vec(deg, nd->p_in, shifted_p);
            if (st != ZC_AARA_OK) return st;
            st = zc_aara_poly_shift_vec(deg, nd->p_out, shifted_pout);
            if (st != ZC_AARA_OK) return st;

            if (ss->in_q != step_in_q || ss->out_q != step_out_q) {
                return ZC_AARA_ERR_ANNOT_INVALID;
            }
            if (nd->p_out[0] > out0_cap) return ZC_AARA_ERR_ANNOT_INVALID;
            for (uint32_t k = 0u; k < deg; ++k) {
                if (ss->in_p[k] != shifted_p[k] || ss->out_p[k] != nd->p_in[k]) {
                    return ZC_AARA_ERR_ANNOT_INVALID;
                }
                if (shifted_pout[k] > nd->p_out[k]) return ZC_AARA_ERR_ANNOT_INVALID;
                sig.in_p[k] = nd->p_in[k];
                sig.out_p[k] = nd->p_out[k];
            }
            sig.in_q = nd->q_in;
            sig.out_q = nd->q_out;
            break;
        }
        default:
            return ZC_AARA_ERR_INVALID_ARG;
    }

    *out_sig = sig;
    return ZC_AARA_OK;
}

/* Verify a proof-carrying AARA program in strict O(1) C call stack (zero recursion,
 * iterative 3-color cycle-detecting DFS with full DAG memoization) and extract its
 * certified nonnegative input/output polynomials. */
static inline ZcAaraStatus zc_aara_verify_annot(
    const ZcAaraAnnotProg *prog,
    uint32_t root_id,
    ZcAaraPoly *out_in_poly,
    ZcAaraPoly *out_out_poly
) {
    if (prog == NULL || prog->degree == 0u || prog->degree > ZC_AARA_MAX_DEG ||
        prog->D <= 0 || prog->node_count == 0u || prog->node_count > ZC_AARA_MAX_NODES ||
        root_id >= prog->node_count) {
        return ZC_AARA_ERR_INVALID_ARG;
    }
    uint8_t visit_state[ZC_AARA_MAX_NODES]; /* 0 = unvisited, 1 = visiting, 2 = verified */
    ZcAaraNodeSig sigs[ZC_AARA_MAX_NODES];
    uint32_t stk_id[ZC_AARA_MAX_NODES];
    uint8_t stk_stage[ZC_AARA_MAX_NODES];
    memset(visit_state, 0, sizeof(visit_state));
    memset(sigs, 0, sizeof(sigs));

    uint32_t sp = 0u;
    stk_id[sp] = root_id;
    stk_stage[sp] = 0u;
    sp += 1u;

    while (sp > 0u) {
        uint32_t top = sp - 1u;
        uint32_t id = stk_id[top];
        uint8_t stage = stk_stage[top];
        const ZcAaraAnnotNode *nd = &prog->nodes[id];

        if (stage == 0u) {
            visit_state[id] = 1u;
            bool has_a = (nd->kind == ZC_AARA_NODE_SCOPED ||
                          nd->kind == ZC_AARA_NODE_SEQ ||
                          nd->kind == ZC_AARA_NODE_DYN_BRANCH ||
                          nd->kind == ZC_AARA_NODE_WEAKEN ||
                          nd->kind == ZC_AARA_NODE_FRAME ||
                          nd->kind == ZC_AARA_NODE_FOLD_LIST);
            bool has_b = (nd->kind == ZC_AARA_NODE_SEQ ||
                          nd->kind == ZC_AARA_NODE_DYN_BRANCH);
            if (!has_a) {
                if (nd->kind != ZC_AARA_NODE_NOP && nd->kind != ZC_AARA_NODE_DPS_EMIT) {
                    return ZC_AARA_ERR_INVALID_ARG;
                }
                stk_stage[top] = 2u;
                continue;
            }
            if (nd->child_a >= prog->node_count) return ZC_AARA_ERR_INVALID_ARG;
            if (visit_state[nd->child_a] == 1u) return ZC_AARA_ERR_CYCLE_DETECTED;
            stk_stage[top] = has_b ? 1u : 2u;
            if (visit_state[nd->child_a] == 0u) {
                if (sp >= ZC_AARA_MAX_NODES) return ZC_AARA_ERR_CYCLE_DETECTED;
                stk_id[sp] = nd->child_a;
                stk_stage[sp] = 0u;
                sp += 1u;
            }
        } else if (stage == 1u) {
            if (nd->child_b >= prog->node_count) return ZC_AARA_ERR_INVALID_ARG;
            if (visit_state[nd->child_b] == 1u) return ZC_AARA_ERR_CYCLE_DETECTED;
            stk_stage[top] = 2u;
            if (visit_state[nd->child_b] == 0u) {
                if (sp >= ZC_AARA_MAX_NODES) return ZC_AARA_ERR_CYCLE_DETECTED;
                stk_id[sp] = nd->child_b;
                stk_stage[sp] = 0u;
                sp += 1u;
            }
        } else {
            ZcAaraStatus st = zc_aara_verify_node_local(prog, id, sigs, &sigs[id]);
            if (st != ZC_AARA_OK) return st;
            visit_state[id] = 2u;
            sp -= 1u;
        }
    }

    if (out_in_poly != NULL) {
        memset(out_in_poly, 0, sizeof(*out_in_poly));
        out_in_poly->degree = prog->degree;
        out_in_poly->D = prog->D;
        out_in_poly->q0 = sigs[root_id].in_q;
        for (uint32_t k = 0u; k < prog->degree; ++k) {
            out_in_poly->p[k] = sigs[root_id].in_p[k];
        }
    }
    if (out_out_poly != NULL) {
        memset(out_out_poly, 0, sizeof(*out_out_poly));
        out_out_poly->degree = prog->degree;
        out_out_poly->D = prog->D;
        out_out_poly->q0 = sigs[root_id].out_q;
        for (uint32_t k = 0u; k < prog->degree; ++k) {
            out_out_poly->p[k] = sigs[root_id].out_p[k];
        }
    }
    return ZC_AARA_OK;
}

/* Operational big-step trace evaluator (mirrors Lean `evalCmd`) for dynamic testing. */
typedef bool (*ZcAaraOracleFn)(uint32_t branch_id, uint64_t n, void *ctx);

static inline ZcAaraStatus zc_aara_eval_trace_rec(
    const ZcAaraAnnotProg *prog,
    uint32_t id,
    uint64_t n,
    uint32_t depth,
    ZcAaraOracleFn oracle,
    void *ctx,
    ZcAaraTrace *out
) {
    if (prog == NULL || out == NULL || prog->node_count == 0u ||
        prog->node_count > ZC_AARA_MAX_NODES || id >= prog->node_count) {
        return ZC_AARA_ERR_INVALID_ARG;
    }
    if (depth > ZC_AARA_MAX_NODES) {
        return ZC_AARA_ERR_CYCLE_DETECTED;
    }
    const ZcAaraAnnotNode *nd = &prog->nodes[id];
    switch (nd->kind) {
        case ZC_AARA_NODE_NOP:
            out->hwm = 0;
            out->net = 0;
            return ZC_AARA_OK;
        case ZC_AARA_NODE_DPS_EMIT:
            if (nd->bytes > (uint64_t)INT64_MAX) return ZC_AARA_ERR_OVERFLOW;
            out->hwm = (int64_t)nd->bytes;
            out->net = (int64_t)nd->bytes;
            return ZC_AARA_OK;
        case ZC_AARA_NODE_SCOPED: {
            ZcAaraTrace body;
            ZcAaraStatus st = zc_aara_eval_trace_rec(prog, nd->child_a, n, depth + 1u, oracle, ctx, &body);
            if (st != ZC_AARA_OK) return st;
            return zc_aara_trace_scoped(nd->bytes, body, out) ? ZC_AARA_OK : ZC_AARA_ERR_OVERFLOW;
        }
        case ZC_AARA_NODE_SEQ: {
            ZcAaraTrace t1, t2;
            ZcAaraStatus st = zc_aara_eval_trace_rec(prog, nd->child_a, n, depth + 1u, oracle, ctx, &t1);
            if (st != ZC_AARA_OK) return st;
            st = zc_aara_eval_trace_rec(prog, nd->child_b, n, depth + 1u, oracle, ctx, &t2);
            if (st != ZC_AARA_OK) return st;
            return zc_aara_trace_seq(t1, t2, out) ? ZC_AARA_OK : ZC_AARA_ERR_OVERFLOW;
        }
        case ZC_AARA_NODE_DYN_BRANCH: {
            bool take_a = (oracle != NULL) ? oracle(nd->branch_id, n, ctx) : true;
            uint32_t target = take_a ? nd->child_a : nd->child_b;
            return zc_aara_eval_trace_rec(prog, target, n, depth + 1u, oracle, ctx, out);
        }
        case ZC_AARA_NODE_WEAKEN:
        case ZC_AARA_NODE_FRAME:
            return zc_aara_eval_trace_rec(prog, nd->child_a, n, depth + 1u, oracle, ctx, out);
        case ZC_AARA_NODE_FOLD_LIST: {
            /* Bottom-up iterative evaluation of `evalFold` in O(1) C call stack! */
            ZcAaraTrace acc = { 0, 0 };
            for (uint64_t m = 0u; m < n; ++m) {
                ZcAaraTrace step_tr, seq_tr, scoped_tr;
                ZcAaraStatus st = zc_aara_eval_trace_rec(prog, nd->child_a, m, depth + 1u, oracle, ctx, &step_tr);
                if (st != ZC_AARA_OK) return st;
                if (!zc_aara_trace_seq(step_tr, acc, &seq_tr)) return ZC_AARA_ERR_OVERFLOW;
                if (!zc_aara_trace_scoped(nd->bytes, seq_tr, &scoped_tr)) return ZC_AARA_ERR_OVERFLOW;
                acc = scoped_tr;
            }
            *out = acc;
            return ZC_AARA_OK;
        }
        default:
            return ZC_AARA_ERR_INVALID_ARG;
    }
}

/* =========================================================================
 * 4. Sized-Type Static Stack Budgets for Brique 1 DPS Pre-Reservation
 * ========================================================================= */

/* Balanced tree static reservation (`Tree^{N, H}` with H <= floor(log2 N) + 1):
 *   out_dps_bytes = node_bytes * N
 *   out_hwm_bytes = frame_bytes * (N == 0 ? 0 : floor(log2 N) + 1) + node_bytes * N */
static inline ZcAaraStatus zc_aara_balanced_tree_budget(
    uint64_t n,
    uint64_t frame_bytes,
    uint64_t node_bytes,
    uint64_t *out_hwm_bytes,
    uint64_t *out_dps_bytes
) {
    if (out_hwm_bytes == NULL || out_dps_bytes == NULL) return ZC_AARA_ERR_INVALID_ARG;
    uint64_t h_bound = (n == 0u) ? 0u : (uint64_t)zc_aara_log2_floor(n) + 1u;
    uint64_t dps = 0u, call_stack = 0u, hwm = 0u;
    if (!zc_aara_mul_u64(node_bytes, n, &dps)) return ZC_AARA_ERR_OVERFLOW;
    if (!zc_aara_mul_u64(frame_bytes, h_bound, &call_stack)) return ZC_AARA_ERR_OVERFLOW;
    if (!zc_aara_add_u64(call_stack, dps, &hwm)) return ZC_AARA_ERR_OVERFLOW;
    *out_dps_bytes = dps;
    *out_hwm_bytes = hwm;
    return ZC_AARA_OK;
}

/* Dynamic two-pass packed graph filter (`Graph^{V, E} -> Graph^{V, E}`):
 *   out_dps_bytes = hdr_bytes + v_bytes * V + e_bytes * E
 *   out_hwm_bytes = hdr_bytes + max(v_scratch, e_scratch) + v_bytes * V + e_bytes * E */
static inline ZcAaraStatus zc_aara_filter_graph_budget(
    uint64_t V, uint64_t E,
    uint64_t hdr_bytes,
    uint64_t v_scratch, uint64_t e_scratch,
    uint64_t v_bytes, uint64_t e_bytes,
    uint64_t *out_hwm_bytes,
    uint64_t *out_dps_bytes
) {
    if (out_hwm_bytes == NULL || out_dps_bytes == NULL) return ZC_AARA_ERR_INVALID_ARG;
    uint64_t vb = 0u, eb = 0u, dps = 0u, hwm = 0u;
    uint64_t max_scr = (v_scratch >= e_scratch) ? v_scratch : e_scratch;
    if (!zc_aara_mul_u64(v_bytes, V, &vb)) return ZC_AARA_ERR_OVERFLOW;
    if (!zc_aara_mul_u64(e_bytes, E, &eb)) return ZC_AARA_ERR_OVERFLOW;
    if (!zc_aara_add_u64(hdr_bytes, vb, &dps)) return ZC_AARA_ERR_OVERFLOW;
    if (!zc_aara_add_u64(dps, eb, &dps)) return ZC_AARA_ERR_OVERFLOW;
    if (!zc_aara_add_u64(dps, max_scr, &hwm)) return ZC_AARA_ERR_OVERFLOW;
    *out_dps_bytes = dps;
    *out_hwm_bytes = hwm;
    return ZC_AARA_OK;
}

#ifdef __cplusplus
}
#endif

#endif /* ZCVID_AARA_STACK_H */
