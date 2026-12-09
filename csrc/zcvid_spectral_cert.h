/*
 * zcvid_spectral_cert.h — Exact Integer-Interval Krawczyk-Newton Verifier,
 *                         Weighted Automaton Transfer & 2x2 Collatz-Wielandt
 *                         Spectral WCET/Growth Certifier, and 3-Sunflower-Free
 *                         Hemi-Icosahedral Hub U_8 Anti-Collusion Table.
 *
 * Strict ISO C11 header-only library:
 *   - 0 heap allocations, 0 <stdlib.h>, 0 <math.h>, 0 POSIX headers
 *   - 0 __int128 (emulated portable 128-bit arithmetic for GCC/Clang/MSVC/MinGW)
 *   - 0 floating-point types or operations (100% exact integer arithmetic)
 *   - 0 VLAs, 0 GNU extensions, 0 strict-aliasing pointer casts
 *
 * Formal Lean 4.36.0 backing: `lean4/ZcvidZcmathTransferCert.lean`.
 */

#ifndef ZCVID_SPECTRAL_CERT_H
#define ZCVID_SPECTRAL_CERT_H

#include <limits.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

/* ============================================================================
 * Error Codes & Limits
 * ============================================================================ */

enum ZcScErrCode {
    ZC_SC_OK = 0,
    ZC_SC_ERR_INVALID_ARG = 1,
    ZC_SC_ERR_OVERFLOW = 2,
    ZC_SC_ERR_DIV_BY_ZERO = 3,
    ZC_SC_ERR_NOT_CONTRACTIVE = 4,
    ZC_SC_ERR_NOT_CONTAINED = 5,
    ZC_SC_ERR_NON_POSITIVE = 6,
    ZC_SC_ERR_INEQUALITY_VIOLATED = 7,
    ZC_SC_ERR_BAD_EDGE = 8,
    ZC_SC_ERR_NOT_IN_U8 = 9,
    ZC_SC_ERR_ALL_IDENTICAL = 10
};

#define ZC_SC_DEFAULT_SCALE      ((int64_t)1000000000LL)
#define ZC_SC_KRAWCZYK_MAX_DIM   4u
#define ZC_SC_AUTOMATON_MAX_STATES 1024u
#define ZC_SC_U8_COUNT           27u
#define ZC_SC_U8_BITS            8u

/* ============================================================================
 * 0. Portable Emulated 128-bit Unsigned & Checked 64-bit Arithmetic
 * ============================================================================ */

typedef struct ZcScU128 {
    uint64_t hi;
    uint64_t lo;
} ZcScU128;

static inline ZcScU128 zc_sc_u128_from_u64(uint64_t x) {
    ZcScU128 r;
    r.hi = 0ULL;
    r.lo = x;
    return r;
}

static inline bool zc_sc_u128_is_zero(ZcScU128 a) {
    return (a.hi == 0ULL) && (a.lo == 0ULL);
}

static inline int zc_sc_u128_cmp(ZcScU128 a, ZcScU128 b) {
    if (a.hi < b.hi) {
        return -1;
    }
    if (a.hi > b.hi) {
        return 1;
    }
    if (a.lo < b.lo) {
        return -1;
    }
    if (a.lo > b.lo) {
        return 1;
    }
    return 0;
}

static inline ZcScU128 zc_sc_u128_add(ZcScU128 a, ZcScU128 b, bool *overflow) {
    ZcScU128 r;
    uint64_t lo = a.lo + b.lo;
    uint64_t carry = (lo < a.lo) ? 1ULL : 0ULL;
    uint64_t hi_sum = a.hi + b.hi;
    bool ov = (hi_sum < a.hi);
    uint64_t hi_fin = hi_sum + carry;
    if (hi_fin < hi_sum) {
        ov = true;
    }
    if (overflow != NULL && ov) {
        *overflow = true;
    }
    r.hi = hi_fin;
    r.lo = lo;
    return r;
}

static inline ZcScU128 zc_sc_u128_sub(ZcScU128 a, ZcScU128 b) {
    ZcScU128 r;
    uint64_t borrow = (a.lo < b.lo) ? 1ULL : 0ULL;
    r.lo = a.lo - b.lo;
    r.hi = a.hi - b.hi - borrow;
    return r;
}

static inline ZcScU128 zc_sc_u64_mul_u128(uint64_t a, uint64_t b) {
    uint64_t a_lo = a & 0xFFFFFFFFULL;
    uint64_t a_hi = a >> 32;
    uint64_t b_lo = b & 0xFFFFFFFFULL;
    uint64_t b_hi = b >> 32;

    uint64_t p0 = a_lo * b_lo;
    uint64_t p1 = a_lo * b_hi;
    uint64_t p2 = a_hi * b_lo;
    uint64_t p3 = a_hi * b_hi;

    uint64_t mid = (p0 >> 32) + (p1 & 0xFFFFFFFFULL) + (p2 & 0xFFFFFFFFULL);
    uint64_t lo = (p0 & 0xFFFFFFFFULL) | (mid << 32);
    uint64_t hi = p3 + (p1 >> 32) + (p2 >> 32) + (mid >> 32);

    ZcScU128 r;
    r.hi = hi;
    r.lo = lo;
    return r;
}

static inline ZcScU128 zc_sc_u128_mul_u64(ZcScU128 a, uint64_t b, bool *overflow) {
    ZcScU128 lo_prod = zc_sc_u64_mul_u128(a.lo, b);
    ZcScU128 hi_prod = zc_sc_u64_mul_u128(a.hi, b);
    if (overflow != NULL && hi_prod.hi != 0ULL) {
        *overflow = true;
    }
    ZcScU128 r;
    r.lo = lo_prod.lo;
    r.hi = lo_prod.hi + hi_prod.lo;
    if (overflow != NULL && r.hi < lo_prod.hi) {
        *overflow = true;
    }
    return r;
}

/* Exact 128-by-64 unsigned division (den > 0). Safe for all den up to UINT64_MAX. */
static inline ZcScU128 zc_sc_u128_divmod_u64(
    ZcScU128 num,
    uint64_t den,
    uint64_t *rem_out
) {
    ZcScU128 q;
    q.hi = 0ULL;
    q.lo = 0ULL;

    if (num.hi == 0ULL) {
        q.lo = num.lo / den;
        if (rem_out != NULL) {
            *rem_out = num.lo % den;
        }
        return q;
    }

    uint64_t rem = 0ULL;
    unsigned int bit_idx;

    /* High 64 bits */
    for (bit_idx = 64u; bit_idx > 0u; --bit_idx) {
        uint64_t bit = (num.hi >> (bit_idx - 1u)) & 1ULL;
        uint64_t carry = rem >> 63;
        rem = (rem << 1) | bit;
        if (carry != 0ULL || rem >= den) {
            rem -= den;
            q.hi |= (1ULL << (bit_idx - 1u));
        }
    }

    /* Low 64 bits */
    for (bit_idx = 64u; bit_idx > 0u; --bit_idx) {
        uint64_t bit = (num.lo >> (bit_idx - 1u)) & 1ULL;
        uint64_t carry = rem >> 63;
        rem = (rem << 1) | bit;
        if (carry != 0ULL || rem >= den) {
            rem -= den;
            q.lo |= (1ULL << (bit_idx - 1u));
        }
    }

    if (rem_out != NULL) {
        *rem_out = rem;
    }
    return q;
}

static inline uint64_t zc_sc_i64_abs_u64(int64_t x) {
    if (x < 0) {
        return (uint64_t)0ULL - (uint64_t)x;
    }
    return (uint64_t)x;
}

static inline bool zc_sc_u128_to_signed_i64(
    ZcScU128 mag,
    bool neg,
    int64_t *out
) {
    const uint64_t max_pos = (uint64_t)INT64_MAX;
    const uint64_t max_neg = max_pos + 1ULL;
    if (mag.hi != 0ULL) {
        return false;
    }
    if (!neg) {
        if (mag.lo > max_pos) {
            return false;
        }
        *out = (int64_t)mag.lo;
        return true;
    }
    if (mag.lo > max_neg) {
        return false;
    }
    if (mag.lo == max_neg) {
        *out = INT64_MIN;
        return true;
    }
    *out = -(int64_t)mag.lo;
    return true;
}

static inline bool zc_sc_i64_add_checked(int64_t a, int64_t b, int64_t *out) {
    if (b > 0 && a > INT64_MAX - b) {
        return false;
    }
    if (b < 0 && a < INT64_MIN - b) {
        return false;
    }
    *out = a + b;
    return true;
}

static inline bool zc_sc_i64_sub_checked(int64_t a, int64_t b, int64_t *out) {
    if (b < 0 && a > INT64_MAX + b) {
        return false;
    }
    if (b > 0 && a < INT64_MIN + b) {
        return false;
    }
    *out = a - b;
    return true;
}

static inline bool zc_sc_i64_neg_checked(int64_t a, int64_t *out) {
    if (a == INT64_MIN) {
        return false;
    }
    *out = -a;
    return true;
}

/* Exact floor((a * b) / den) for den > 0, via 128-bit intermediate. */
static inline bool zc_sc_i64_mul_fdiv(
    int64_t a,
    int64_t b,
    uint64_t den,
    int64_t *out
) {
    if (den == 0ULL) {
        return false;
    }
    bool neg = ((a < 0) != (b < 0));
    ZcScU128 prod = zc_sc_u64_mul_u128(zc_sc_i64_abs_u64(a), zc_sc_i64_abs_u64(b));
    if (zc_sc_u128_is_zero(prod)) {
        *out = 0;
        return true;
    }
    uint64_t rem = 0ULL;
    ZcScU128 q = zc_sc_u128_divmod_u64(prod, den, &rem);
    if (neg && rem != 0ULL) {
        bool ov = false;
        q = zc_sc_u128_add(q, zc_sc_u128_from_u64(1ULL), &ov);
        if (ov) {
            return false;
        }
    }
    return zc_sc_u128_to_signed_i64(q, neg, out);
}

/* Exact ceil((a * b) / den) for den > 0, via 128-bit intermediate. */
static inline bool zc_sc_i64_mul_cdiv(
    int64_t a,
    int64_t b,
    uint64_t den,
    int64_t *out
) {
    if (den == 0ULL) {
        return false;
    }
    bool neg = ((a < 0) != (b < 0));
    ZcScU128 prod = zc_sc_u64_mul_u128(zc_sc_i64_abs_u64(a), zc_sc_i64_abs_u64(b));
    if (zc_sc_u128_is_zero(prod)) {
        *out = 0;
        return true;
    }
    uint64_t rem = 0ULL;
    ZcScU128 q = zc_sc_u128_divmod_u64(prod, den, &rem);
    if (!neg && rem != 0ULL) {
        bool ov = false;
        q = zc_sc_u128_add(q, zc_sc_u128_from_u64(1ULL), &ov);
        if (ov) {
            return false;
        }
    }
    return zc_sc_u128_to_signed_i64(q, neg, out);
}

static inline uint64_t zc_sc_gcd_u64(uint64_t a, uint64_t b) {
    while (b != 0ULL) {
        uint64_t t = a % b;
        a = b;
        b = t;
    }
    return a;
}

/* ============================================================================
 * 1. Exact Outward-Rounded Integer-Interval Arithmetic & Krawczyk-Newton
 * ============================================================================ */

typedef struct ZcScIiv {
    int64_t lo;
    int64_t hi;
    bool valid;
} ZcScIiv;

static inline ZcScIiv zc_sc_iiv_invalid(void) {
    ZcScIiv r;
    r.lo = 0;
    r.hi = 0;
    r.valid = false;
    return r;
}

static inline ZcScIiv zc_sc_iiv_pt(int64_t x) {
    ZcScIiv r;
    r.lo = x;
    r.hi = x;
    r.valid = true;
    return r;
}

static inline ZcScIiv zc_sc_iiv_make(int64_t lo, int64_t hi) {
    ZcScIiv r;
    if (lo > hi) {
        return zc_sc_iiv_invalid();
    }
    r.lo = lo;
    r.hi = hi;
    r.valid = true;
    return r;
}

static inline ZcScIiv zc_sc_iiv_add(ZcScIiv a, ZcScIiv b) {
    ZcScIiv r;
    if (!a.valid || !b.valid) {
        return zc_sc_iiv_invalid();
    }
    if (!zc_sc_i64_add_checked(a.lo, b.lo, &r.lo) ||
        !zc_sc_i64_add_checked(a.hi, b.hi, &r.hi)) {
        return zc_sc_iiv_invalid();
    }
    r.valid = (r.lo <= r.hi);
    return r;
}

static inline ZcScIiv zc_sc_iiv_sub(ZcScIiv a, ZcScIiv b) {
    ZcScIiv r;
    if (!a.valid || !b.valid) {
        return zc_sc_iiv_invalid();
    }
    if (!zc_sc_i64_sub_checked(a.lo, b.hi, &r.lo) ||
        !zc_sc_i64_sub_checked(a.hi, b.lo, &r.hi)) {
        return zc_sc_iiv_invalid();
    }
    r.valid = (r.lo <= r.hi);
    return r;
}

static inline ZcScIiv zc_sc_iiv_neg(ZcScIiv a) {
    ZcScIiv r;
    if (!a.valid) {
        return zc_sc_iiv_invalid();
    }
    if (!zc_sc_i64_neg_checked(a.hi, &r.lo) ||
        !zc_sc_i64_neg_checked(a.lo, &r.hi)) {
        return zc_sc_iiv_invalid();
    }
    r.valid = (r.lo <= r.hi);
    return r;
}

/* Outward-rounded multiplication: [lo/scale, hi/scale] * [lo/scale, hi/scale]. */
static inline ZcScIiv zc_sc_iiv_mul(ZcScIiv a, ZcScIiv b, int64_t scale) {
    if (!a.valid || !b.valid || scale <= 0) {
        return zc_sc_iiv_invalid();
    }
    uint64_t u_scale = (uint64_t)scale;
    int64_t f0, f1, f2, f3;
    int64_t c0, c1, c2, c3;

    if (!zc_sc_i64_mul_fdiv(a.lo, b.lo, u_scale, &f0) ||
        !zc_sc_i64_mul_fdiv(a.lo, b.hi, u_scale, &f1) ||
        !zc_sc_i64_mul_fdiv(a.hi, b.lo, u_scale, &f2) ||
        !zc_sc_i64_mul_fdiv(a.hi, b.hi, u_scale, &f3)) {
        return zc_sc_iiv_invalid();
    }
    if (!zc_sc_i64_mul_cdiv(a.lo, b.lo, u_scale, &c0) ||
        !zc_sc_i64_mul_cdiv(a.lo, b.hi, u_scale, &c1) ||
        !zc_sc_i64_mul_cdiv(a.hi, b.lo, u_scale, &c2) ||
        !zc_sc_i64_mul_cdiv(a.hi, b.hi, u_scale, &c3)) {
        return zc_sc_iiv_invalid();
    }

    int64_t lo = f0;
    if (f1 < lo) { lo = f1; }
    if (f2 < lo) { lo = f2; }
    if (f3 < lo) { lo = f3; }

    int64_t hi = c0;
    if (c1 > hi) { hi = c1; }
    if (c2 > hi) { hi = c2; }
    if (c3 > hi) { hi = c3; }

    return zc_sc_iiv_make(lo, hi);
}

/* Tight outward-rounded squaring: avoids spurious negative lower bound across 0. */
static inline ZcScIiv zc_sc_iiv_sq(ZcScIiv a, int64_t scale) {
    if (!a.valid || scale <= 0) {
        return zc_sc_iiv_invalid();
    }
    uint64_t u_scale = (uint64_t)scale;
    int64_t lo = 0;
    int64_t hi = 0;

    if (a.lo >= 0) {
        if (!zc_sc_i64_mul_fdiv(a.lo, a.lo, u_scale, &lo) ||
            !zc_sc_i64_mul_cdiv(a.hi, a.hi, u_scale, &hi)) {
            return zc_sc_iiv_invalid();
        }
        return zc_sc_iiv_make(lo, hi);
    }
    if (a.hi <= 0) {
        if (!zc_sc_i64_mul_fdiv(a.hi, a.hi, u_scale, &lo) ||
            !zc_sc_i64_mul_cdiv(a.lo, a.lo, u_scale, &hi)) {
            return zc_sc_iiv_invalid();
        }
        return zc_sc_iiv_make(lo, hi);
    }
    uint64_t abs_lo = zc_sc_i64_abs_u64(a.lo);
    uint64_t abs_hi = zc_sc_i64_abs_u64(a.hi);
    int64_t dom = (abs_lo >= abs_hi) ? a.lo : a.hi;
    if (!zc_sc_i64_mul_cdiv(dom, dom, u_scale, &hi)) {
        return zc_sc_iiv_invalid();
    }
    return zc_sc_iiv_make(0, hi);
}

/* Outward-rounded reciprocal 1 / a for intervals strictly bounded away from 0. */
static inline ZcScIiv zc_sc_iiv_inv(ZcScIiv a, int64_t scale) {
    if (!a.valid || scale <= 0) {
        return zc_sc_iiv_invalid();
    }
    if (a.lo <= 0 && a.hi >= 0) {
        return zc_sc_iiv_invalid();
    }
    int64_t lo = 0;
    int64_t hi = 0;
    if (a.lo > 0) {
        if (!zc_sc_i64_mul_fdiv(scale, scale, (uint64_t)a.hi, &lo) ||
            !zc_sc_i64_mul_cdiv(scale, scale, (uint64_t)a.lo, &hi)) {
            return zc_sc_iiv_invalid();
        }
        return zc_sc_iiv_make(lo, hi);
    }
    /* Strictly negative interval: a.lo <= a.hi < 0.
     * 1 / a.hi <= 1 / x <= 1 / a.lo; negate numerator and denominator. */
    uint64_t den_lo = zc_sc_i64_abs_u64(a.hi); /* smaller magnitude -> more negative */
    uint64_t den_hi = zc_sc_i64_abs_u64(a.lo); /* larger magnitude -> less negative */
    if (!zc_sc_i64_mul_fdiv(-scale, scale, den_lo, &lo) ||
        !zc_sc_i64_mul_cdiv(-scale, scale, den_hi, &hi)) {
        return zc_sc_iiv_invalid();
    }
    return zc_sc_iiv_make(lo, hi);
}

/* Outward-rounded division a / b for 0 not in b. */
static inline ZcScIiv zc_sc_iiv_div(ZcScIiv a, ZcScIiv b, int64_t scale) {
    if (!a.valid || !b.valid || scale <= 0) {
        return zc_sc_iiv_invalid();
    }
    if (b.lo <= 0 && b.hi >= 0) {
        return zc_sc_iiv_invalid();
    }
    /* Direct 4-corner outward-rounded division (tighter than a * inv(b)). */
    int64_t nums[2];
    int64_t dens[2];
    nums[0] = a.lo;
    nums[1] = a.hi;
    dens[0] = b.lo;
    dens[1] = b.hi;

    int64_t lo = INT64_MAX;
    int64_t hi = INT64_MIN;
    size_t i, j;
    for (i = 0u; i < 2u; ++i) {
        for (j = 0u; j < 2u; ++j) {
            int64_t num = nums[i];
            int64_t den = dens[j];
            int64_t s_num = (den < 0) ? -scale : scale;
            uint64_t u_den = zc_sc_i64_abs_u64(den);
            int64_t fl = 0;
            int64_t cl = 0;
            if (!zc_sc_i64_mul_fdiv(num, s_num, u_den, &fl) ||
                !zc_sc_i64_mul_cdiv(num, s_num, u_den, &cl)) {
                return zc_sc_iiv_invalid();
            }
            if (fl < lo) { lo = fl; }
            if (cl > hi) { hi = cl; }
        }
    }
    return zc_sc_iiv_make(lo, hi);
}

static inline bool zc_sc_iiv_abs_max(ZcScIiv a, uint64_t *out) {
    if (!a.valid || out == NULL) {
        return false;
    }
    uint64_t al = zc_sc_i64_abs_u64(a.lo);
    uint64_t ah = zc_sc_i64_abs_u64(a.hi);
    *out = (al >= ah) ? al : ah;
    return true;
}

static inline bool zc_sc_iiv_subset_strict(ZcScIiv inner, ZcScIiv outer) {
    if (!inner.valid || !outer.valid) {
        return false;
    }
    return (outer.lo < inner.lo) && (inner.hi < outer.hi);
}

static inline bool zc_sc_iiv_contains_pt(ZcScIiv box, int64_t x) {
    if (!box.valid) {
        return false;
    }
    return (box.lo <= x) && (x <= box.hi);
}

/* Exact Horner evaluation of scaled polynomial sum_{k=0..deg} coeffs[k] * x^k.
 * Coefficients are scaled by `scale` (i.e. coeffs[k] represents coeffs[k]/scale). */
static inline ZcScIiv zc_sc_iiv_poly_eval(
    const int64_t *coeffs,
    size_t degree,
    ZcScIiv x,
    int64_t scale
) {
    if (coeffs == NULL || !x.valid || scale <= 0) {
        return zc_sc_iiv_invalid();
    }
    ZcScIiv acc = zc_sc_iiv_pt(coeffs[degree]);
    size_t k = degree;
    while (k > 0u) {
        --k;
        acc = zc_sc_iiv_add(zc_sc_iiv_mul(acc, x, scale), zc_sc_iiv_pt(coeffs[k]));
        if (!acc.valid) {
            return acc;
        }
    }
    return acc;
}

/* Exact Horner evaluation of derivative p'(x) = sum_{k=1..deg} k * coeffs[k] * x^(k-1). */
static inline ZcScIiv zc_sc_iiv_poly_deriv_eval(
    const int64_t *coeffs,
    size_t degree,
    ZcScIiv x,
    int64_t scale
) {
    if (coeffs == NULL || !x.valid || scale <= 0) {
        return zc_sc_iiv_invalid();
    }
    if (degree == 0u) {
        return zc_sc_iiv_pt(0);
    }
    int64_t top = 0;
    if (!zc_sc_i64_mul_fdiv((int64_t)degree, coeffs[degree], 1ULL, &top)) {
        return zc_sc_iiv_invalid();
    }
    ZcScIiv acc = zc_sc_iiv_pt(top);
    size_t k = degree;
    while (k > 1u) {
        --k;
        int64_t ck = 0;
        if (!zc_sc_i64_mul_fdiv((int64_t)k, coeffs[k], 1ULL, &ck)) {
            return zc_sc_iiv_invalid();
        }
        acc = zc_sc_iiv_add(zc_sc_iiv_mul(acc, x, scale), zc_sc_iiv_pt(ck));
        if (!acc.valid) {
            return acc;
        }
    }
    return acc;
}

typedef struct ZcScKrawczyk1DResult {
    bool certified;
    ZcScIiv k_box;
    uint64_t contraction_num;
    int64_t scale;
    int err_code;
} ZcScKrawczyk1DResult;

/*
 * 1D Krawczyk-Newton root/fixed-point certifier:
 *   K(X) = (mid - Y * f(mid)) + (1 - Y * F'(X)) * [-radius, +radius]
 * Certifies existence AND uniqueness of a root in [mid - radius, mid + radius]
 * iff contraction |1 - Y * F'(X)| < 1 (contraction_num < scale) AND K(X) subset_strict X.
 */
static inline ZcScKrawczyk1DResult zc_sc_krawczyk_1d_verify(
    int64_t mid,
    int64_t radius,
    int64_t inv_deriv_y,
    ZcScIiv f_mid,
    ZcScIiv df_box,
    int64_t scale
) {
    ZcScKrawczyk1DResult res;
    res.certified = false;
    res.k_box = zc_sc_iiv_invalid();
    res.contraction_num = 0ULL;
    res.scale = scale;
    res.err_code = ZC_SC_OK;

    if (scale <= 0 || radius <= 0 || !f_mid.valid || !df_box.valid) {
        res.err_code = ZC_SC_ERR_INVALID_ARG;
        return res;
    }

    int64_t x_lo = 0;
    int64_t x_hi = 0;
    int64_t neg_r = 0;
    if (!zc_sc_i64_sub_checked(mid, radius, &x_lo) ||
        !zc_sc_i64_add_checked(mid, radius, &x_hi) ||
        !zc_sc_i64_neg_checked(radius, &neg_r)) {
        res.err_code = ZC_SC_ERR_OVERFLOW;
        return res;
    }
    ZcScIiv x_box = zc_sc_iiv_make(x_lo, x_hi);
    ZcScIiv rad_box = zc_sc_iiv_make(neg_r, radius);

    ZcScIiv y_pt = zc_sc_iiv_pt(inv_deriv_y);
    ZcScIiv step = zc_sc_iiv_mul(y_pt, f_mid, scale);
    ZcScIiv y_df = zc_sc_iiv_mul(y_pt, df_box, scale);
    ZcScIiv e_box = zc_sc_iiv_sub(zc_sc_iiv_pt(scale), y_df);
    ZcScIiv lin = zc_sc_iiv_mul(e_box, rad_box, scale);
    ZcScIiv k_box = zc_sc_iiv_add(zc_sc_iiv_sub(zc_sc_iiv_pt(mid), step), lin);

    if (!step.valid || !y_df.valid || !e_box.valid || !lin.valid || !k_box.valid) {
        res.err_code = ZC_SC_ERR_OVERFLOW;
        return res;
    }

    uint64_t norm_e = 0ULL;
    if (!zc_sc_iiv_abs_max(e_box, &norm_e)) {
        res.err_code = ZC_SC_ERR_OVERFLOW;
        return res;
    }

    res.k_box = k_box;
    res.contraction_num = norm_e;

    if (norm_e >= (uint64_t)scale) {
        res.err_code = ZC_SC_ERR_NOT_CONTRACTIVE;
        return res;
    }
    if (!zc_sc_iiv_subset_strict(k_box, x_box)) {
        res.err_code = ZC_SC_ERR_NOT_CONTAINED;
        return res;
    }

    res.certified = true;
    res.err_code = ZC_SC_OK;
    return res;
}

/* Convenience 1D polynomial Krawczyk-Newton certifier. */
static inline ZcScKrawczyk1DResult zc_sc_krawczyk_1d_poly_verify(
    const int64_t *coeffs,
    size_t degree,
    int64_t mid,
    int64_t radius,
    int64_t inv_deriv_y,
    int64_t scale
) {
    ZcScKrawczyk1DResult res;
    res.certified = false;
    res.k_box = zc_sc_iiv_invalid();
    res.contraction_num = 0ULL;
    res.scale = scale;
    res.err_code = ZC_SC_OK;

    if (coeffs == NULL || scale <= 0 || radius <= 0) {
        res.err_code = ZC_SC_ERR_INVALID_ARG;
        return res;
    }
    int64_t x_lo = 0;
    int64_t x_hi = 0;
    if (!zc_sc_i64_sub_checked(mid, radius, &x_lo) ||
        !zc_sc_i64_add_checked(mid, radius, &x_hi)) {
        res.err_code = ZC_SC_ERR_OVERFLOW;
        return res;
    }
    ZcScIiv x_box = zc_sc_iiv_make(x_lo, x_hi);
    ZcScIiv f_mid = zc_sc_iiv_poly_eval(coeffs, degree, zc_sc_iiv_pt(mid), scale);
    ZcScIiv df_box = zc_sc_iiv_poly_deriv_eval(coeffs, degree, x_box, scale);
    if (!f_mid.valid || !df_box.valid) {
        res.err_code = ZC_SC_ERR_OVERFLOW;
        return res;
    }
    return zc_sc_krawczyk_1d_verify(mid, radius, inv_deriv_y, f_mid, df_box, scale);
}

typedef struct ZcScKrawczykNDResult {
    bool certified;
    size_t dim;
    ZcScIiv k_box[ZC_SC_KRAWCZYK_MAX_DIM];
    uint64_t max_row_norm;
    int64_t scale;
    int err_code;
} ZcScKrawczykNDResult;

/*
 * N-Dimensional (1 <= dim <= 4) Krawczyk-Newton nonlinear system certifier:
 *   Y_mat: row-major dim x dim integer-scaled approximate inverse Jacobian
 *   f_mid: dim-vector of interval enclosures of F(mid)
 *   J_box: row-major dim x dim interval enclosure of Jacobian F'(X) on mid +/- radius
 * Certifies existence & uniqueness of F(x*) = 0 in X iff
 *   ||I - Y * F'(X)||_inf < 1  AND  K(X) subset_strict X componentwise.
 */
static inline ZcScKrawczykNDResult zc_sc_krawczyk_nd_verify(
    size_t dim,
    const int64_t *mid,
    const int64_t *radius,
    const int64_t *Y_mat,
    const ZcScIiv *f_mid,
    const ZcScIiv *J_box,
    int64_t scale
) {
    ZcScKrawczykNDResult res;
    size_t i, j, k;

    res.certified = false;
    res.dim = dim;
    res.max_row_norm = 0ULL;
    res.scale = scale;
    res.err_code = ZC_SC_OK;
    for (i = 0u; i < (size_t)ZC_SC_KRAWCZYK_MAX_DIM; ++i) {
        res.k_box[i] = zc_sc_iiv_invalid();
    }

    if (dim == 0u || dim > (size_t)ZC_SC_KRAWCZYK_MAX_DIM ||
        mid == NULL || radius == NULL || Y_mat == NULL ||
        f_mid == NULL || J_box == NULL || scale <= 0) {
        res.err_code = ZC_SC_ERR_INVALID_ARG;
        return res;
    }

    ZcScIiv x_box[ZC_SC_KRAWCZYK_MAX_DIM];
    ZcScIiv rad_box[ZC_SC_KRAWCZYK_MAX_DIM];
    for (i = 0u; i < dim; ++i) {
        if (radius[i] <= 0 || !f_mid[i].valid) {
            res.err_code = ZC_SC_ERR_INVALID_ARG;
            return res;
        }
        int64_t x_lo = 0, x_hi = 0, neg_r = 0;
        if (!zc_sc_i64_sub_checked(mid[i], radius[i], &x_lo) ||
            !zc_sc_i64_add_checked(mid[i], radius[i], &x_hi) ||
            !zc_sc_i64_neg_checked(radius[i], &neg_r)) {
            res.err_code = ZC_SC_ERR_OVERFLOW;
            return res;
        }
        x_box[i] = zc_sc_iiv_make(x_lo, x_hi);
        rad_box[i] = zc_sc_iiv_make(neg_r, radius[i]);
    }
    for (i = 0u; i < dim * dim; ++i) {
        if (!J_box[i].valid) {
            res.err_code = ZC_SC_ERR_INVALID_ARG;
            return res;
        }
    }

    bool all_contained = true;
    for (i = 0u; i < dim; ++i) {
        /* step_i = sum_j Y[i,j] * f_mid[j] */
        ZcScIiv step_i = zc_sc_iiv_pt(0);
        for (j = 0u; j < dim; ++j) {
            ZcScIiv prod = zc_sc_iiv_mul(
                zc_sc_iiv_pt(Y_mat[i * dim + j]), f_mid[j], scale
            );
            step_i = zc_sc_iiv_add(step_i, prod);
            if (!step_i.valid) {
                res.err_code = ZC_SC_ERR_OVERFLOW;
                return res;
            }
        }

        /* E[i,k] = delta_{i,k} - sum_j Y[i,j] * J_box[j,k] */
        uint64_t row_norm = 0ULL;
        ZcScIiv lin_i = zc_sc_iiv_pt(0);
        for (k = 0u; k < dim; ++k) {
            ZcScIiv yj = zc_sc_iiv_pt(0);
            for (j = 0u; j < dim; ++j) {
                ZcScIiv prod = zc_sc_iiv_mul(
                    zc_sc_iiv_pt(Y_mat[i * dim + j]), J_box[j * dim + k], scale
                );
                yj = zc_sc_iiv_add(yj, prod);
                if (!yj.valid) {
                    res.err_code = ZC_SC_ERR_OVERFLOW;
                    return res;
                }
            }
            ZcScIiv eye = zc_sc_iiv_pt((i == k) ? scale : 0);
            ZcScIiv e_ik = zc_sc_iiv_sub(eye, yj);
            if (!e_ik.valid) {
                res.err_code = ZC_SC_ERR_OVERFLOW;
                return res;
            }
            uint64_t am = 0ULL;
            if (!zc_sc_iiv_abs_max(e_ik, &am)) {
                res.err_code = ZC_SC_ERR_OVERFLOW;
                return res;
            }
            if (row_norm > UINT64_MAX - am) {
                res.err_code = ZC_SC_ERR_OVERFLOW;
                return res;
            }
            row_norm += am;

            ZcScIiv term = zc_sc_iiv_mul(e_ik, rad_box[k], scale);
            lin_i = zc_sc_iiv_add(lin_i, term);
            if (!lin_i.valid) {
                res.err_code = ZC_SC_ERR_OVERFLOW;
                return res;
            }
        }

        if (row_norm > res.max_row_norm) {
            res.max_row_norm = row_norm;
        }

        ZcScIiv k_i = zc_sc_iiv_add(
            zc_sc_iiv_sub(zc_sc_iiv_pt(mid[i]), step_i), lin_i
        );
        if (!k_i.valid) {
            res.err_code = ZC_SC_ERR_OVERFLOW;
            return res;
        }
        res.k_box[i] = k_i;
        if (!zc_sc_iiv_subset_strict(k_i, x_box[i])) {
            all_contained = false;
        }
    }

    if (res.max_row_norm >= (uint64_t)scale) {
        res.err_code = ZC_SC_ERR_NOT_CONTRACTIVE;
        return res;
    }
    if (!all_contained) {
        res.err_code = ZC_SC_ERR_NOT_CONTAINED;
        return res;
    }

    res.certified = true;
    res.err_code = ZC_SC_OK;
    return res;
}

/* ============================================================================
 * 2. Weighted Automaton Transfer Induction & 2x2 Collatz-Wielandt Spectral Cert
 * ============================================================================ */

typedef struct ZcScEdge {
    uint32_t src;
    uint32_t dst;
    uint64_t weight;
} ZcScEdge;

typedef struct ZcScAutomatonCert {
    bool certified;
    size_t num_states;
    size_t num_edges;
    size_t failing_state;
    uint64_t lambda_num;
    uint64_t lambda_den;
    int err_code;
} ZcScAutomatonCert;

/*
 * O(|V| + |E|) exact integer super-eigenvector verifier for weighted automata:
 *   Checks kappa[q] > 0 for all q in 0..num_states-1, and
 *   (sum_{q -> q'} w(q, q') * kappa[q']) * lambda_den <= lambda_num * kappa[q]
 *   using exact 128-bit accumulation (0 float, 0 heap, 0 overflow).
 *
 * When certified == true, Transfer Induction proves that for every start state q0
 * and every step count n >= 0:
 *   runSum(n, q0) <= (lambda_num / lambda_den)^n * kappa[q0].
 */
static inline ZcScAutomatonCert zc_sc_automaton_verify_super_eigenvector(
    size_t num_states,
    const ZcScEdge *edges,
    size_t num_edges,
    const uint64_t *kappa,
    uint64_t lambda_num,
    uint64_t lambda_den
) {
    ZcScAutomatonCert cert;
    cert.certified = false;
    cert.num_states = num_states;
    cert.num_edges = num_edges;
    cert.failing_state = 0u;
    cert.lambda_num = lambda_num;
    cert.lambda_den = lambda_den;
    cert.err_code = ZC_SC_OK;

    if (num_states == 0u || num_states > (size_t)ZC_SC_AUTOMATON_MAX_STATES ||
        kappa == NULL || lambda_den == 0ULL || (num_edges > 0u && edges == NULL)) {
        cert.err_code = ZC_SC_ERR_INVALID_ARG;
        return cert;
    }

    ZcScU128 row_sum[ZC_SC_AUTOMATON_MAX_STATES];
    size_t q, e;

    for (q = 0u; q < num_states; ++q) {
        if (kappa[q] == 0ULL) {
            cert.failing_state = q;
            cert.err_code = ZC_SC_ERR_NON_POSITIVE;
            return cert;
        }
        row_sum[q] = zc_sc_u128_from_u64(0ULL);
    }

    for (e = 0u; e < num_edges; ++e) {
        uint32_t s = edges[e].src;
        uint32_t d = edges[e].dst;
        if ((size_t)s >= num_states || (size_t)d >= num_states) {
            cert.failing_state = (size_t)s;
            cert.err_code = ZC_SC_ERR_BAD_EDGE;
            return cert;
        }
        ZcScU128 term = zc_sc_u64_mul_u128(edges[e].weight, kappa[d]);
        bool ov = false;
        row_sum[s] = zc_sc_u128_add(row_sum[s], term, &ov);
        if (ov) {
            cert.failing_state = (size_t)s;
            cert.err_code = ZC_SC_ERR_OVERFLOW;
            return cert;
        }
    }

    for (q = 0u; q < num_states; ++q) {
        bool ov = false;
        ZcScU128 lhs = zc_sc_u128_mul_u64(row_sum[q], lambda_den, &ov);
        if (ov) {
            cert.failing_state = q;
            cert.err_code = ZC_SC_ERR_OVERFLOW;
            return cert;
        }
        ZcScU128 rhs = zc_sc_u64_mul_u128(lambda_num, kappa[q]);
        if (zc_sc_u128_cmp(lhs, rhs) > 0) {
            cert.failing_state = q;
            cert.err_code = ZC_SC_ERR_INEQUALITY_VIOLATED;
            return cert;
        }
    }

    cert.certified = true;
    cert.err_code = ZC_SC_OK;
    return cert;
}

/*
 * O(|V| + |E|) CSR super-eigenvector verifier with O(1) stack space (arbitrary num_states).
 */
static inline ZcScAutomatonCert zc_sc_automaton_verify_csr_super_eigenvector(
    size_t num_states,
    const size_t *row_ptr,
    const uint32_t *dst_col,
    const uint64_t *weights,
    const uint64_t *kappa,
    uint64_t lambda_num,
    uint64_t lambda_den
) {
    ZcScAutomatonCert cert;
    cert.certified = false;
    cert.num_states = num_states;
    cert.num_edges = 0u;
    cert.failing_state = 0u;
    cert.lambda_num = lambda_num;
    cert.lambda_den = lambda_den;
    cert.err_code = ZC_SC_OK;

    if (num_states == 0u || row_ptr == NULL || kappa == NULL || lambda_den == 0ULL) {
        cert.err_code = ZC_SC_ERR_INVALID_ARG;
        return cert;
    }

    size_t total_edges = row_ptr[num_states];
    cert.num_edges = total_edges;
    if (total_edges > 0u && (dst_col == NULL || weights == NULL)) {
        cert.err_code = ZC_SC_ERR_INVALID_ARG;
        return cert;
    }

    size_t q;
    for (q = 0u; q < num_states; ++q) {
        if (kappa[q] == 0ULL) {
            cert.failing_state = q;
            cert.err_code = ZC_SC_ERR_NON_POSITIVE;
            return cert;
        }
    }

    for (q = 0u; q < num_states; ++q) {
        size_t begin = row_ptr[q];
        size_t end = row_ptr[q + 1u];
        if (begin > end || end > total_edges) {
            cert.failing_state = q;
            cert.err_code = ZC_SC_ERR_BAD_EDGE;
            return cert;
        }
        ZcScU128 acc = zc_sc_u128_from_u64(0ULL);
        size_t idx;
        for (idx = begin; idx < end; ++idx) {
            uint32_t d = dst_col[idx];
            if ((size_t)d >= num_states) {
                cert.failing_state = q;
                cert.err_code = ZC_SC_ERR_BAD_EDGE;
                return cert;
            }
            bool ov = false;
            ZcScU128 term = zc_sc_u64_mul_u128(weights[idx], kappa[d]);
            acc = zc_sc_u128_add(acc, term, &ov);
            if (ov) {
                cert.failing_state = q;
                cert.err_code = ZC_SC_ERR_OVERFLOW;
                return cert;
            }
        }
        bool ov_lhs = false;
        ZcScU128 lhs = zc_sc_u128_mul_u64(acc, lambda_den, &ov_lhs);
        if (ov_lhs) {
            cert.failing_state = q;
            cert.err_code = ZC_SC_ERR_OVERFLOW;
            return cert;
        }
        ZcScU128 rhs = zc_sc_u64_mul_u128(lambda_num, kappa[q]);
        if (zc_sc_u128_cmp(lhs, rhs) > 0) {
            cert.failing_state = q;
            cert.err_code = ZC_SC_ERR_INEQUALITY_VIOLATED;
            return cert;
        }
    }

    cert.certified = true;
    cert.err_code = ZC_SC_OK;
    return cert;
}

/*
 * Computes an exact ceiling upper bound on ceil((lambda_num / lambda_den)^steps * kappa_q0)
 * in uint64_t via exact 128-bit repeated multiplication (returns false on overflow).
 */
static inline bool zc_sc_automaton_nstep_bound_ceil(
    uint64_t kappa_q0,
    uint64_t lambda_num,
    uint64_t lambda_den,
    uint32_t steps,
    uint64_t *bound_out
) {
    if (bound_out == NULL || lambda_den == 0ULL) {
        return false;
    }
    ZcScU128 num = zc_sc_u128_from_u64(kappa_q0);
    ZcScU128 den = zc_sc_u128_from_u64(1ULL);
    uint32_t s;
    for (s = 0u; s < steps; ++s) {
        bool ov = false;
        num = zc_sc_u128_mul_u64(num, lambda_num, &ov);
        den = zc_sc_u128_mul_u64(den, lambda_den, &ov);
        if (ov) {
            return false;
        }
    }
    if (den.hi != 0ULL) {
        return false;
    }
    uint64_t rem = 0ULL;
    ZcScU128 q = zc_sc_u128_divmod_u64(num, den.lo, &rem);
    if (rem != 0ULL) {
        bool ov = false;
        q = zc_sc_u128_add(q, zc_sc_u128_from_u64(1ULL), &ov);
        if (ov) {
            return false;
        }
    }
    if (q.hi != 0ULL) {
        return false;
    }
    *bound_out = q.lo;
    return true;
}

/* Exact 2x2 Collatz-Wielandt Perron-root certificate with explicit witness vector. */
typedef struct ZcScPerron2x2Cert {
    bool certified;
    int64_t v0;
    int64_t v1;
    int err_code;
} ZcScPerron2x2Cert;

/* Independent exact 128-bit verification of P * y >= (J_num / J_den) * y. */
static inline bool zc_sc_perron2x2_verify_witness_lower(
    int64_t a, int64_t b, int64_t c, int64_t d,
    int64_t J_num, int64_t J_den,
    int64_t y0, int64_t y1
) {
    if (a < 0 || b < 0 || c < 0 || d < 0 ||
        J_num <= 0 || J_den <= 0 || y0 <= 0 || y1 <= 0) {
        return false;
    }
    bool ov = false;
    ZcScU128 r0 = zc_sc_u128_add(
        zc_sc_u64_mul_u128((uint64_t)a, (uint64_t)y0),
        zc_sc_u64_mul_u128((uint64_t)b, (uint64_t)y1),
        &ov
    );
    ZcScU128 r1 = zc_sc_u128_add(
        zc_sc_u64_mul_u128((uint64_t)c, (uint64_t)y0),
        zc_sc_u64_mul_u128((uint64_t)d, (uint64_t)y1),
        &ov
    );
    ZcScU128 lhs0 = zc_sc_u128_mul_u64(r0, (uint64_t)J_den, &ov);
    ZcScU128 lhs1 = zc_sc_u128_mul_u64(r1, (uint64_t)J_den, &ov);
    if (ov) {
        return false;
    }
    ZcScU128 rhs0 = zc_sc_u64_mul_u128((uint64_t)J_num, (uint64_t)y0);
    ZcScU128 rhs1 = zc_sc_u64_mul_u128((uint64_t)J_num, (uint64_t)y1);
    return (zc_sc_u128_cmp(lhs0, rhs0) >= 0) && (zc_sc_u128_cmp(lhs1, rhs1) >= 0);
}

/* Independent exact 128-bit verification of Q * z < (J_num / J_den) * z. */
static inline bool zc_sc_perron2x2_verify_witness_upper(
    int64_t u, int64_t v, int64_t w, int64_t x,
    int64_t J_num, int64_t J_den,
    int64_t z0, int64_t z1
) {
    if (u < 0 || v < 0 || w < 0 || x < 0 ||
        J_num <= 0 || J_den <= 0 || z0 <= 0 || z1 <= 0) {
        return false;
    }
    bool ov = false;
    ZcScU128 r0 = zc_sc_u128_add(
        zc_sc_u64_mul_u128((uint64_t)u, (uint64_t)z0),
        zc_sc_u64_mul_u128((uint64_t)v, (uint64_t)z1),
        &ov
    );
    ZcScU128 r1 = zc_sc_u128_add(
        zc_sc_u64_mul_u128((uint64_t)w, (uint64_t)z0),
        zc_sc_u64_mul_u128((uint64_t)x, (uint64_t)z1),
        &ov
    );
    ZcScU128 lhs0 = zc_sc_u128_mul_u64(r0, (uint64_t)J_den, &ov);
    ZcScU128 lhs1 = zc_sc_u128_mul_u64(r1, (uint64_t)J_den, &ov);
    if (ov) {
        return false;
    }
    ZcScU128 rhs0 = zc_sc_u64_mul_u128((uint64_t)J_num, (uint64_t)z0);
    ZcScU128 rhs1 = zc_sc_u64_mul_u128((uint64_t)J_num, (uint64_t)z1);
    return (zc_sc_u128_cmp(lhs0, rhs0) < 0) && (zc_sc_u128_cmp(lhs1, rhs1) < 0);
}

/*
 * Constructive 2x2 Collatz-Wielandt lower bound certifier:
 *   Certifies rho([[a, b], [c, d]]) >= J_num / J_den by building an explicit
 *   positive integer sub-eigenvector (y0, y1) and verifying P*y >= (J_num/J_den)*y.
 */
static inline ZcScPerron2x2Cert zc_sc_perron2x2_certify_lower(
    int64_t a, int64_t b, int64_t c, int64_t d,
    int64_t J_num, int64_t J_den
) {
    ZcScPerron2x2Cert cert;
    cert.certified = false;
    cert.v0 = 0;
    cert.v1 = 0;
    cert.err_code = ZC_SC_OK;

    if (a <= 0 || b <= 0 || c <= 0 || d <= 0 || J_num <= 0 || J_den <= 0) {
        cert.err_code = ZC_SC_ERR_NON_POSITIVE;
        return cert;
    }

    int64_t A = 0, B = 0, C = 0, D = 0;
    if (!zc_sc_i64_mul_fdiv(a, J_den, 1ULL, &A) ||
        !zc_sc_i64_mul_fdiv(b, J_den, 1ULL, &B) ||
        !zc_sc_i64_mul_fdiv(c, J_den, 1ULL, &C) ||
        !zc_sc_i64_mul_fdiv(d, J_den, 1ULL, &D)) {
        cert.err_code = ZC_SC_ERR_OVERFLOW;
        return cert;
    }

    int64_t y0 = 0;
    int64_t y1 = 0;
    if (J_num <= A) {
        y0 = J_num;
        y1 = 1;
    } else if (J_num <= D) {
        y0 = 1;
        y1 = J_num;
    } else {
        uint64_t ja = (uint64_t)(J_num - A);
        uint64_t jd = (uint64_t)(J_num - D);
        ZcScU128 lhs = zc_sc_u64_mul_u128(ja, jd);
        ZcScU128 rhs = zc_sc_u64_mul_u128((uint64_t)B, (uint64_t)C);
        if (zc_sc_u128_cmp(lhs, rhs) > 0) {
            cert.err_code = ZC_SC_ERR_INEQUALITY_VIOLATED;
            return cert;
        }
        uint64_t g = zc_sc_gcd_u64((uint64_t)B, ja);
        y0 = (int64_t)((uint64_t)B / g);
        y1 = (int64_t)(ja / g);
    }

    if (!zc_sc_perron2x2_verify_witness_lower(a, b, c, d, J_num, J_den, y0, y1)) {
        cert.err_code = ZC_SC_ERR_INEQUALITY_VIOLATED;
        return cert;
    }

    cert.certified = true;
    cert.v0 = y0;
    cert.v1 = y1;
    cert.err_code = ZC_SC_OK;
    return cert;
}

/*
 * Constructive 2x2 Collatz-Wielandt upper bound certifier:
 *   Certifies rho([[u, v], [w, x]]) < J_num / J_den by building an explicit
 *   positive integer super-eigenvector (z0, z1) and verifying Q*z < (J_num/J_den)*z.
 */
static inline ZcScPerron2x2Cert zc_sc_perron2x2_certify_upper(
    int64_t u, int64_t v, int64_t w, int64_t x,
    int64_t J_num, int64_t J_den
) {
    ZcScPerron2x2Cert cert;
    cert.certified = false;
    cert.v0 = 0;
    cert.v1 = 0;
    cert.err_code = ZC_SC_OK;

    if (u < 0 || v <= 0 || w <= 0 || x < 0 || J_num <= 0 || J_den <= 0) {
        cert.err_code = ZC_SC_ERR_NON_POSITIVE;
        return cert;
    }

    int64_t U = 0, V = 0, W = 0, X = 0;
    if (!zc_sc_i64_mul_fdiv(u, J_den, 1ULL, &U) ||
        !zc_sc_i64_mul_fdiv(v, J_den, 1ULL, &V) ||
        !zc_sc_i64_mul_fdiv(w, J_den, 1ULL, &W) ||
        !zc_sc_i64_mul_fdiv(x, J_den, 1ULL, &X)) {
        cert.err_code = ZC_SC_ERR_OVERFLOW;
        return cert;
    }

    if (J_num <= U || J_num <= X) {
        cert.err_code = ZC_SC_ERR_INEQUALITY_VIOLATED;
        return cert;
    }

    uint64_t ju = (uint64_t)(J_num - U);
    uint64_t jx = (uint64_t)(J_num - X);
    ZcScU128 det_lhs = zc_sc_u64_mul_u128(ju, jx);
    ZcScU128 vw = zc_sc_u64_mul_u128((uint64_t)V, (uint64_t)W);
    if (zc_sc_u128_cmp(det_lhs, vw) <= 0) {
        cert.err_code = ZC_SC_ERR_INEQUALITY_VIOLATED;
        return cert;
    }

    ZcScU128 delta = zc_sc_u128_sub(det_lhs, vw);
    bool ov = false;
    ZcScU128 two_vw = zc_sc_u128_mul_u64(vw, 2ULL, &ov);
    ZcScU128 z0_u = zc_sc_u128_add(two_vw, delta, &ov);
    ZcScU128 w_ju = zc_sc_u64_mul_u128((uint64_t)W, ju);
    ZcScU128 z1_u = zc_sc_u128_mul_u64(w_ju, 2ULL, &ov);
    if (ov) {
        cert.err_code = ZC_SC_ERR_OVERFLOW;
        return cert;
    }

    /* Reduce common factors of J_den if possible, then gcd when fitting u64. */
    if (z0_u.hi == 0ULL && z1_u.hi == 0ULL) {
        uint64_t g = zc_sc_gcd_u64(z0_u.lo, z1_u.lo);
        if (g > 1ULL) {
            z0_u.lo /= g;
            z1_u.lo /= g;
        }
    }

    int64_t z0 = 0;
    int64_t z1 = 0;
    if (!zc_sc_u128_to_signed_i64(z0_u, false, &z0) ||
        !zc_sc_u128_to_signed_i64(z1_u, false, &z1)) {
        cert.err_code = ZC_SC_ERR_OVERFLOW;
        return cert;
    }

    if (!zc_sc_perron2x2_verify_witness_upper(u, v, w, x, J_num, J_den, z0, z1)) {
        cert.err_code = ZC_SC_ERR_INEQUALITY_VIOLATED;
        return cert;
    }

    cert.certified = true;
    cert.v0 = z0;
    cert.v1 = z1;
    cert.err_code = ZC_SC_OK;
    return cert;
}

/* Simultaneous lower/upper Perron-root bracket: lo_num/den <= rho(P) < hi_num/den. */
static inline bool zc_sc_perron2x2_bracket(
    int64_t a, int64_t b, int64_t c, int64_t d,
    int64_t lo_num, int64_t hi_num, int64_t den,
    ZcScPerron2x2Cert *lo_cert_out,
    ZcScPerron2x2Cert *hi_cert_out
) {
    ZcScPerron2x2Cert lo_c = zc_sc_perron2x2_certify_lower(a, b, c, d, lo_num, den);
    ZcScPerron2x2Cert hi_c = zc_sc_perron2x2_certify_upper(a, b, c, d, hi_num, den);
    if (lo_cert_out != NULL) {
        *lo_cert_out = lo_c;
    }
    if (hi_cert_out != NULL) {
        *hi_cert_out = hi_c;
    }
    return lo_c.certified && hi_c.certified;
}

/* ============================================================================
 * 3. 3-Sunflower-Free Hemi-Icosahedral Hub U_8 & Ternary Bit-Witness Table
 * ============================================================================ */

/* Exact 27 Sperner, 3-sunflower-free 8-bit masks of U_8 (from C49a). */
static const uint8_t ZC_SC_U8_MASKS[ZC_SC_U8_COUNT] = {
     31u,  47u,  55u,  59u,  61u,  62u,  77u,  78u,  83u,
     85u,  90u,  99u, 102u, 105u, 116u, 120u, 135u, 139u,
    150u, 153u, 156u, 165u, 170u, 172u, 177u, 178u, 192u
};

/* O(1) 256-byte LUT: maps 8-bit mask -> index 0..26 in U_8, or 0xFF if absent. */
static const uint8_t ZC_SC_U8_INDEX_LUT[256] = {
    255u, 255u, 255u, 255u, 255u, 255u, 255u, 255u, 255u, 255u, 255u, 255u, 255u, 255u, 255u, 255u,
    255u, 255u, 255u, 255u, 255u, 255u, 255u, 255u, 255u, 255u, 255u, 255u, 255u, 255u, 255u,   0u,
    255u, 255u, 255u, 255u, 255u, 255u, 255u, 255u, 255u, 255u, 255u, 255u, 255u, 255u, 255u,   1u,
    255u, 255u, 255u, 255u, 255u, 255u, 255u,   2u, 255u, 255u, 255u,   3u, 255u,   4u,   5u, 255u,
    255u, 255u, 255u, 255u, 255u, 255u, 255u, 255u, 255u, 255u, 255u, 255u, 255u,   6u,   7u, 255u,
    255u, 255u, 255u,   8u, 255u,   9u, 255u, 255u, 255u, 255u,  10u, 255u, 255u, 255u, 255u, 255u,
    255u, 255u, 255u,  11u, 255u, 255u,  12u, 255u, 255u,  13u, 255u, 255u, 255u, 255u, 255u, 255u,
    255u, 255u, 255u, 255u,  14u, 255u, 255u, 255u,  15u, 255u, 255u, 255u, 255u, 255u, 255u, 255u,
    255u, 255u, 255u, 255u, 255u, 255u, 255u,  16u, 255u, 255u, 255u,  17u, 255u, 255u, 255u, 255u,
    255u, 255u, 255u, 255u, 255u, 255u,  18u, 255u, 255u,  19u, 255u, 255u,  20u, 255u, 255u, 255u,
    255u, 255u, 255u, 255u, 255u,  21u, 255u, 255u, 255u, 255u,  22u, 255u,  23u, 255u, 255u, 255u,
    255u,  24u,  25u, 255u, 255u, 255u, 255u, 255u, 255u, 255u, 255u, 255u, 255u, 255u, 255u, 255u,
     26u, 255u, 255u, 255u, 255u, 255u, 255u, 255u, 255u, 255u, 255u, 255u, 255u, 255u, 255u, 255u,
    255u, 255u, 255u, 255u, 255u, 255u, 255u, 255u, 255u, 255u, 255u, 255u, 255u, 255u, 255u, 255u,
    255u, 255u, 255u, 255u, 255u, 255u, 255u, 255u, 255u, 255u, 255u, 255u, 255u, 255u, 255u, 255u,
    255u, 255u, 255u, 255u, 255u, 255u, 255u, 255u, 255u, 255u, 255u, 255u, 255u, 255u, 255u, 255u
};

static inline bool zc_sc_u8_contains(uint8_t mask) {
    return ZC_SC_U8_INDEX_LUT[mask] != 255u;
}

static inline int zc_sc_u8_index_of(uint8_t mask) {
    uint8_t idx = ZC_SC_U8_INDEX_LUT[mask];
    return (idx == 255u) ? -1 : (int)idx;
}

static inline uint8_t zc_sc_u8_get(size_t idx) {
    if (idx >= (size_t)ZC_SC_U8_COUNT) {
        return 0u;
    }
    return ZC_SC_U8_MASKS[idx];
}

/* Bitmask of coordinates k in 0..7 where bit(a,k) + bit(b,k) + bit(c,k) == 2. */
static inline uint8_t zc_sc_two_ones_mask_u8(uint8_t a, uint8_t b, uint8_t c) {
    uint8_t na = (uint8_t)(~a);
    uint8_t nb = (uint8_t)(~b);
    uint8_t nc = (uint8_t)(~c);
    return (uint8_t)((a & b & nc) | (a & nb & c) | (na & b & c));
}

static inline bool zc_sc_find_ternary_witness_u8(
    uint8_t a,
    uint8_t b,
    uint8_t c,
    uint8_t *bit_k_out
) {
    uint8_t m = zc_sc_two_ones_mask_u8(a, b, c);
    if (m == 0u) {
        return false;
    }
    uint8_t k;
    for (k = 0u; k < (uint8_t)ZC_SC_U8_BITS; ++k) {
        if (((m >> k) & 1u) != 0u) {
            if (bit_k_out != NULL) {
                *bit_k_out = k;
            }
            return true;
        }
    }
    return false;
}

/* Verify that `masks[0..count-1]` has no duplicates and is Sperner (antichain). */
static inline bool zc_sc_verify_sperner_u8(
    const uint8_t *masks,
    size_t count,
    size_t *fail_i,
    size_t *fail_j
) {
    if (count > 0u && masks == NULL) {
        return false;
    }
    size_t i, j;
    for (i = 0u; i < count; ++i) {
        for (j = 0u; j < count; ++j) {
            if (i == j) {
                continue;
            }
            if ((uint8_t)(masks[i] & masks[j]) == masks[i]) {
                if (fail_i != NULL) { *fail_i = i; }
                if (fail_j != NULL) { *fail_j = j; }
                return false;
            }
        }
    }
    return true;
}

/* Verify that `masks[0..count-1]` contains zero 3-sunflowers across all distinct triples. */
static inline bool zc_sc_verify_sunflower3_free_u8(
    const uint8_t *masks,
    size_t count,
    size_t *fail_i,
    size_t *fail_j,
    size_t *fail_k
) {
    if (count > 0u && masks == NULL) {
        return false;
    }
    size_t i, j, k;
    for (i = 0u; i < count; ++i) {
        for (j = i + 1u; j < count; ++j) {
            uint8_t ab = (uint8_t)(masks[i] & masks[j]);
            for (k = j + 1u; k < count; ++k) {
                if (masks[i] == masks[j] || masks[i] == masks[k] || masks[j] == masks[k]) {
                    continue;
                }
                uint8_t ac = (uint8_t)(masks[i] & masks[k]);
                uint8_t bc = (uint8_t)(masks[j] & masks[k]);
                if (ab == ac && ab == bc) {
                    if (fail_i != NULL) { *fail_i = i; }
                    if (fail_j != NULL) { *fail_j = j; }
                    if (fail_k != NULL) { *fail_k = k; }
                    return false;
                }
            }
        }
    }
    return true;
}

/* Verify that every non-identical triple has a bit k with bit(a,k)+bit(b,k)+bit(c,k) == 2. */
static inline bool zc_sc_verify_ternary_witness_family_u8(
    const uint8_t *masks,
    size_t count,
    size_t *fail_i,
    size_t *fail_j,
    size_t *fail_k
) {
    if (count > 0u && masks == NULL) {
        return false;
    }
    size_t i, j, k;
    for (i = 0u; i < count; ++i) {
        for (j = 0u; j < count; ++j) {
            for (k = 0u; k < count; ++k) {
                uint8_t a = masks[i];
                uint8_t b = masks[j];
                uint8_t c = masks[k];
                if (a == b && b == c) {
                    continue;
                }
                if (zc_sc_two_ones_mask_u8(a, b, c) == 0u) {
                    if (fail_i != NULL) { *fail_i = i; }
                    if (fail_j != NULL) { *fail_j = j; }
                    if (fail_k != NULL) { *fail_k = k; }
                    return false;
                }
            }
        }
    }
    return true;
}

/* Anti-collusion HomMac key-subset assignment (strict: returns 0 if agent_id >= 27). */
static inline uint8_t zc_sc_hommac_assign_keymask(uint32_t agent_id) {
    if (agent_id >= (uint32_t)ZC_SC_U8_COUNT) {
        return 0u;
    }
    return ZC_SC_U8_MASKS[agent_id];
}

/*
 * Verify 3-way HomMac anti-collusion for masks (a, b, c) in U_8:
 *   Returns ZC_SC_OK and writes the separating key/slot bit `k in 0..7` where
 *   bit(a,k) + bit(b,k) + bit(c,k) == 2 (so exactly 2 share key k and 1 lacks it,
 *   precluding symmetric 3-way collusion / 3-sunflower equivalence).
 */
static inline int zc_sc_hommac_verify_triple_anticollusion(
    uint8_t mask_a,
    uint8_t mask_b,
    uint8_t mask_c,
    uint8_t *witness_slot_out
) {
    if (!zc_sc_u8_contains(mask_a) ||
        !zc_sc_u8_contains(mask_b) ||
        !zc_sc_u8_contains(mask_c)) {
        return ZC_SC_ERR_NOT_IN_U8;
    }
    if (mask_a == mask_b && mask_b == mask_c) {
        return ZC_SC_ERR_ALL_IDENTICAL;
    }
    uint8_t k = 0u;
    if (!zc_sc_find_ternary_witness_u8(mask_a, mask_b, mask_c, &k)) {
        return ZC_SC_ERR_INEQUALITY_VIOLATED;
    }
    if (witness_slot_out != NULL) {
        *witness_slot_out = k;
    }
    return ZC_SC_OK;
}

/* O(1) 3-way conflict-free slot scheduler for actors in 0..26 (not all identical). */
static inline int zc_sc_schedule_3way_slot(
    uint32_t actor_a,
    uint32_t actor_b,
    uint32_t actor_c,
    uint8_t *slot_out
) {
    if (actor_a >= (uint32_t)ZC_SC_U8_COUNT ||
        actor_b >= (uint32_t)ZC_SC_U8_COUNT ||
        actor_c >= (uint32_t)ZC_SC_U8_COUNT) {
        return ZC_SC_ERR_INVALID_ARG;
    }
    return zc_sc_hommac_verify_triple_anticollusion(
        ZC_SC_U8_MASKS[actor_a],
        ZC_SC_U8_MASKS[actor_b],
        ZC_SC_U8_MASKS[actor_c],
        slot_out
    );
}

#ifdef __cplusplus
}
#endif

#endif /* ZCVID_SPECTRAL_CERT_H */
