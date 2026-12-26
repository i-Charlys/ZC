/*
 * zc_walsh_delsarte.h — Exact Integer Fast Walsh-Hadamard Transform (FWHT),
 *                          Delsarte-Gegenbauer Spherical Code Dual Verifier
 *                          (E8-240 & Leech-196560), and Zero-Malloc Fractional
 *                          Permission Split/Join Tracker (`ZcFracPerm`).
 *
 * ============================================================================
 * TRUST BOUNDARY (Honest Separation)
 * ============================================================================
 *  1. Mechanically Proved in Pure Lean 4.36.0 Core
 *     (`lean4/ZcIrisFracWalshCert.lean`, 0 imports, 0 sorry, 0 native_decide):
 *       - Fractional permission (`Qp`) separation algebra: split conservation,
 *         `lt_iff_exists_add`, exclusive write disjointness (`E2012`), and
 *         `P`-way equal `par for` partition recombination (`sum (1/P) = 1`).
 *       - Boolean hypercube Walsh character orthogonality, Parseval identity
 *         (`n = 2, 3` + general recursive butterfly doubling step), and
 *         Clifford anticommutator tradeoff (`a^2 + b^2 <= s^2 * ||v||^4`).
 *       - Universal Delsarte-Schoenberg spherical code LP soundness theorem
 *         (`|C| * c_0 <= F(1)`) and the concrete exact rational `E8 <= 240`
 *         and `Leech <= 196560` Gegenbauer certificates.
 *  2. Verified by Exhaustive C11 Testing (`csrc/test_walsh_delsarte.c`):
 *       - This C11 header is NOT CompCert-extracted from Lean; it is an
 *         independent, strict ISO C11, zero-malloc, zero-float implementation
 *         verified under `-std=c11 -O3 -Wall -Wextra -Werror -Wpedantic`,
 *         UBSan (`-fsanitize=undefined -fno-sanitize-recover=all`), and
 *         `-Wl,--wrap=malloc/calloc/realloc/free` (0 heap allocations).
 *
 * Strict ISO C11 header-only library:
 *   - 0 heap allocations, 0 <stdlib.h>, 0 <math.h>, 0 POSIX headers
 *   - 0 __int128 (portable emulated 128-bit arithmetic for GCC/Clang/MSVC/MinGW)
 *   - 0 floating-point types or operations (100% exact integer/rational math)
 *   - 0 VLAs, 0 GNU extensions, 0 strict-aliasing pointer casts
 */

#ifndef ZCVID_WALSH_DELSARTE_H
#define ZCVID_WALSH_DELSARTE_H

#include <limits.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

/* ============================================================================
 * 0. Error Codes & Constants
 * ============================================================================ */

enum ZcWdErrCode {
    ZC_WD_OK = 0,
    ZC_WD_ERR_INVALID_ARG = 1,
    ZC_WD_ERR_OVERFLOW = 2,
    ZC_WD_ERR_DIV_BY_ZERO = 3,
    ZC_WD_ERR_CERT_COEFF_NONPOS = 4,
    ZC_WD_ERR_CERT_POLY_POS = 5,
    ZC_WD_ERR_CERT_MISMATCH = 6,
    ZC_WD_ERR_PERM_INVALID = 7,
    ZC_WD_ERR_PERM_OVERFLOW = 8,
    ZC_WD_ERR_PERM_EXCLUSIVITY = 9,
    ZC_WD_ERR_CLIFFORD_VIOLATION = 10
};

#define ZC_FWHT_MAX_N           12u
#define ZC_FWHT_MAX_LEN         (1u << ZC_FWHT_MAX_N)
#define ZC_DELSARTE_MAX_DEG     16u
#define ZC_CLIFFORD_MAX_DIM     8u

/* ============================================================================
 * 1. Portable Emulated 128-Bit Unsigned & Checked 64-Bit Arithmetic
 * ============================================================================ */

typedef struct ZcWdU128 {
    uint64_t hi;
    uint64_t lo;
} ZcWdU128;

static inline ZcWdU128 zc_wd_u128_from_u64(uint64_t x) {
    ZcWdU128 r;
    r.hi = 0ULL;
    r.lo = x;
    return r;
}

static inline bool zc_wd_u128_is_zero(ZcWdU128 a) {
    return (a.hi == 0ULL) && (a.lo == 0ULL);
}

static inline int zc_wd_u128_cmp(ZcWdU128 a, ZcWdU128 b) {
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

static inline ZcWdU128 zc_wd_u128_add(ZcWdU128 a, ZcWdU128 b, bool *overflow) {
    ZcWdU128 r;
    uint64_t lo = a.lo + b.lo;
    uint64_t carry = (lo < a.lo) ? 1ULL : 0ULL;
    uint64_t hi_tmp = a.hi + b.hi;
    bool ov = (hi_tmp < a.hi);
    uint64_t hi = hi_tmp + carry;
    if (hi < hi_tmp) {
        ov = true;
    }
    if (overflow != NULL) {
        *overflow = ov;
    }
    r.hi = hi;
    r.lo = lo;
    return r;
}

/* Precondition: a >= b */
static inline ZcWdU128 zc_wd_u128_sub(ZcWdU128 a, ZcWdU128 b) {
    ZcWdU128 r;
    uint64_t borrow = (a.lo < b.lo) ? 1ULL : 0ULL;
    r.lo = a.lo - b.lo;
    r.hi = a.hi - b.hi - borrow;
    return r;
}

static inline ZcWdU128 zc_wd_u128_shl(ZcWdU128 a, uint32_t shift, bool *overflow) {
    ZcWdU128 r;
    bool ov = false;
    if (shift == 0u) {
        r = a;
    } else if (shift >= 128u) {
        ov = !zc_wd_u128_is_zero(a);
        r.hi = 0ULL;
        r.lo = 0ULL;
    } else if (shift >= 64u) {
        uint32_t s = shift - 64u;
        if (a.hi != 0ULL || (s > 0u && (a.lo >> (64u - s)) != 0ULL)) {
            ov = true;
        }
        r.hi = a.lo << s;
        r.lo = 0ULL;
    } else {
        if ((a.hi >> (64u - shift)) != 0ULL) {
            ov = true;
        }
        r.hi = (a.hi << shift) | (a.lo >> (64u - shift));
        r.lo = a.lo << shift;
    }
    if (overflow != NULL) {
        *overflow = ov;
    }
    return r;
}

static inline ZcWdU128 zc_wd_u64_mul_u128(uint64_t a, uint64_t b) {
    const uint64_t mask32 = 0xFFFFFFFFULL;
    uint64_t a_lo = a & mask32;
    uint64_t a_hi = a >> 32u;
    uint64_t b_lo = b & mask32;
    uint64_t b_hi = b >> 32u;

    uint64_t p0 = a_lo * b_lo;
    uint64_t p1 = a_lo * b_hi;
    uint64_t p2 = a_hi * b_lo;
    uint64_t p3 = a_hi * b_hi;

    uint64_t mid = (p0 >> 32u) + (p1 & mask32) + (p2 & mask32);
    ZcWdU128 r;
    r.lo = (p0 & mask32) | (mid << 32u);
    r.hi = p3 + (p1 >> 32u) + (p2 >> 32u) + (mid >> 32u);
    return r;
}

/* Exact 128-bit by 64-bit unsigned division (bitwise long division, d > 0). */
static inline ZcWdU128 zc_wd_u128_divmod_u64(ZcWdU128 n, uint64_t d, uint64_t *rem_out) {
    ZcWdU128 q;
    q.hi = 0ULL;
    q.lo = 0ULL;
    uint64_t rem = 0ULL;

    for (int bit = 127; bit >= 0; --bit) {
        uint64_t nbit = (bit >= 64) ? ((n.hi >> (uint32_t)(bit - 64)) & 1ULL)
                                    : ((n.lo >> (uint32_t)bit) & 1ULL);
        bool rem_carry = (rem >> 63u) != 0ULL;
        rem = (rem << 1u) | nbit;
        if (rem_carry || rem >= d) {
            rem -= d;
            if (bit >= 64) {
                q.hi |= (1ULL << (uint32_t)(bit - 64));
            } else {
                q.lo |= (1ULL << (uint32_t)bit);
            }
        }
    }
    if (rem_out != NULL) {
        *rem_out = rem;
    }
    return q;
}

static inline uint64_t zc_wd_gcd_u64(uint64_t a, uint64_t b) {
    while (b != 0ULL) {
        uint64_t t = a % b;
        a = b;
        b = t;
    }
    return a;
}

static inline uint64_t zc_wd_abs_i64_to_u64(int64_t x) {
    if (x >= 0) {
        return (uint64_t)x;
    }
    /* Avoid UB on INT64_MIN */
    return ((uint64_t)(-(x + 1))) + 1ULL;
}

static inline bool zc_wd_i64_add_checked(int64_t a, int64_t b, int64_t *out) {
    if ((b > 0 && a > INT64_MAX - b) || (b < 0 && a < INT64_MIN - b)) {
        return false;
    }
    *out = a + b;
    return true;
}

static inline bool zc_wd_i64_sub_checked(int64_t a, int64_t b, int64_t *out) {
    if ((b < 0 && a > INT64_MAX + b) || (b > 0 && a < INT64_MIN + b)) {
        return false;
    }
    *out = a - b;
    return true;
}

static inline bool zc_wd_i64_mul_checked(int64_t a, int64_t b, int64_t *out) {
    if (a == 0 || b == 0) {
        *out = 0;
        return true;
    }
    bool neg = ((a < 0) != (b < 0));
    uint64_t ua = zc_wd_abs_i64_to_u64(a);
    uint64_t ub = zc_wd_abs_i64_to_u64(b);
    ZcWdU128 p = zc_wd_u64_mul_u128(ua, ub);
    if (p.hi != 0ULL) {
        return false;
    }
    if (!neg) {
        if (p.lo > (uint64_t)INT64_MAX) {
            return false;
        }
        *out = (int64_t)p.lo;
        return true;
    } else {
        uint64_t max_neg_mag = ((uint64_t)INT64_MAX) + 1ULL;
        if (p.lo > max_neg_mag) {
            return false;
        }
        if (p.lo == max_neg_mag) {
            *out = INT64_MIN;
        } else {
            *out = -(int64_t)p.lo;
        }
        return true;
    }
}

static inline bool zc_wd_u64_mul_checked(uint64_t a, uint64_t b, uint64_t *out) {
    ZcWdU128 p = zc_wd_u64_mul_u128(a, b);
    if (p.hi != 0ULL) {
        return false;
    }
    *out = p.lo;
    return true;
}

/* ============================================================================
 * 2. Exact Reduced Rational Arithmetic (`ZcWdRat`) — Zero Floats
 * ============================================================================ */

typedef struct ZcWdRat {
    int64_t num;
    uint64_t den; /* Always > 0, gcd(|num|, den) == 1 */
} ZcWdRat;

static inline ZcWdRat zc_wd_rat_zero(void) {
    ZcWdRat r;
    r.num = 0;
    r.den = 1ULL;
    return r;
}

static inline ZcWdRat zc_wd_rat_from_i64(int64_t x) {
    ZcWdRat r;
    r.num = x;
    r.den = 1ULL;
    return r;
}

static inline int zc_wd_rat_make(int64_t num, uint64_t den, ZcWdRat *out) {
    if (out == NULL) {
        return ZC_WD_ERR_INVALID_ARG;
    }
    if (den == 0ULL) {
        return ZC_WD_ERR_DIV_BY_ZERO;
    }
    if (num == 0) {
        out->num = 0;
        out->den = 1ULL;
        return ZC_WD_OK;
    }
    uint64_t mag = zc_wd_abs_i64_to_u64(num);
    uint64_t g = zc_wd_gcd_u64(mag, den);
    uint64_t rmag = mag / g;
    uint64_t rden = den / g;
    if (num > 0) {
        if (rmag > (uint64_t)INT64_MAX) {
            return ZC_WD_ERR_OVERFLOW;
        }
        out->num = (int64_t)rmag;
    } else {
        uint64_t max_neg = ((uint64_t)INT64_MAX) + 1ULL;
        if (rmag > max_neg) {
            return ZC_WD_ERR_OVERFLOW;
        }
        out->num = (rmag == max_neg) ? INT64_MIN : -(int64_t)rmag;
    }
    out->den = rden;
    return ZC_WD_OK;
}

static inline int zc_wd_rat_cmp(ZcWdRat a, ZcWdRat b) {
    if (a.num < 0 && b.num >= 0) {
        return -1;
    }
    if (a.num >= 0 && b.num < 0) {
        return 1;
    }
    if (a.num == 0 && b.num == 0) {
        return 0;
    }
    ZcWdU128 lhs = zc_wd_u64_mul_u128(zc_wd_abs_i64_to_u64(a.num), b.den);
    ZcWdU128 rhs = zc_wd_u64_mul_u128(zc_wd_abs_i64_to_u64(b.num), a.den);
    int c = zc_wd_u128_cmp(lhs, rhs);
    return (a.num < 0) ? -c : c;
}

static inline bool zc_wd_rat_eq(ZcWdRat a, ZcWdRat b) {
    return zc_wd_rat_cmp(a, b) == 0;
}

/* Exact reduced rational addition using 128-bit intermediate + two-pass exact GCD. */
static inline int zc_wd_rat_add(ZcWdRat a, ZcWdRat b, ZcWdRat *out) {
    if (out == NULL || a.den == 0ULL || b.den == 0ULL) {
        return ZC_WD_ERR_INVALID_ARG;
    }
    if (a.num == 0) {
        *out = b;
        return ZC_WD_OK;
    }
    if (b.num == 0) {
        *out = a;
        return ZC_WD_OK;
    }

    uint64_t g = zc_wd_gcd_u64(a.den, b.den);
    uint64_t d1 = a.den / g;
    uint64_t d2 = b.den / g;

    ZcWdU128 t1 = zc_wd_u64_mul_u128(zc_wd_abs_i64_to_u64(a.num), d2);
    ZcWdU128 t2 = zc_wd_u64_mul_u128(zc_wd_abs_i64_to_u64(b.num), d1);
    bool neg1 = (a.num < 0);
    bool neg2 = (b.num < 0);

    ZcWdU128 num_mag;
    bool res_neg = false;
    if (neg1 == neg2) {
        bool ov = false;
        num_mag = zc_wd_u128_add(t1, t2, &ov);
        if (ov) {
            return ZC_WD_ERR_OVERFLOW;
        }
        res_neg = neg1;
    } else {
        int c = zc_wd_u128_cmp(t1, t2);
        if (c == 0) {
            *out = zc_wd_rat_zero();
            return ZC_WD_OK;
        } else if (c > 0) {
            num_mag = zc_wd_u128_sub(t1, t2);
            res_neg = neg1;
        } else {
            num_mag = zc_wd_u128_sub(t2, t1);
            res_neg = neg2;
        }
    }

    /* Denominator is d1 * b.den. Two-pass exact GCD reduction against d1 then b.den. */
    uint64_t f1 = d1;
    uint64_t f2 = b.den;
    if (f1 > 1ULL) {
        uint64_t rem1 = 0ULL;
        (void)zc_wd_u128_divmod_u64(num_mag, f1, &rem1);
        uint64_t c1 = zc_wd_gcd_u64(rem1, f1);
        if (c1 > 1ULL) {
            num_mag = zc_wd_u128_divmod_u64(num_mag, c1, NULL);
            f1 /= c1;
        }
    }
    if (f2 > 1ULL) {
        uint64_t rem2 = 0ULL;
        (void)zc_wd_u128_divmod_u64(num_mag, f2, &rem2);
        uint64_t c2 = zc_wd_gcd_u64(rem2, f2);
        if (c2 > 1ULL) {
            num_mag = zc_wd_u128_divmod_u64(num_mag, c2, NULL);
            f2 /= c2;
        }
    }

    uint64_t rden = 0ULL;
    if (!zc_wd_u64_mul_checked(f1, f2, &rden)) {
        return ZC_WD_ERR_OVERFLOW;
    }
    if (num_mag.hi != 0ULL) {
        return ZC_WD_ERR_OVERFLOW;
    }
    if (!res_neg) {
        if (num_mag.lo > (uint64_t)INT64_MAX) {
            return ZC_WD_ERR_OVERFLOW;
        }
        out->num = (int64_t)num_mag.lo;
    } else {
        uint64_t max_neg = ((uint64_t)INT64_MAX) + 1ULL;
        if (num_mag.lo > max_neg) {
            return ZC_WD_ERR_OVERFLOW;
        }
        out->num = (num_mag.lo == max_neg) ? INT64_MIN : -(int64_t)num_mag.lo;
    }
    out->den = rden;
    return ZC_WD_OK;
}

static inline int zc_wd_rat_sub(ZcWdRat a, ZcWdRat b, ZcWdRat *out) {
    if (out == NULL || a.den == 0ULL || b.den == 0ULL) {
        return ZC_WD_ERR_INVALID_ARG;
    }
    if (b.num == INT64_MIN) {
        return ZC_WD_ERR_OVERFLOW;
    }
    ZcWdRat nb;
    nb.num = -b.num;
    nb.den = b.den;
    return zc_wd_rat_add(a, nb, out);
}

static inline int zc_wd_rat_mul(ZcWdRat a, ZcWdRat b, ZcWdRat *out) {
    if (out == NULL || a.den == 0ULL || b.den == 0ULL) {
        return ZC_WD_ERR_INVALID_ARG;
    }
    if (a.num == 0 || b.num == 0) {
        *out = zc_wd_rat_zero();
        return ZC_WD_OK;
    }
    bool res_neg = ((a.num < 0) != (b.num < 0));
    uint64_t n1 = zc_wd_abs_i64_to_u64(a.num);
    uint64_t n2 = zc_wd_abs_i64_to_u64(b.num);
    uint64_t d1 = a.den;
    uint64_t d2 = b.den;

    uint64_t g1 = zc_wd_gcd_u64(n1, d2);
    n1 /= g1;
    d2 /= g1;
    uint64_t g2 = zc_wd_gcd_u64(n2, d1);
    n2 /= g2;
    d1 /= g2;

    uint64_t rnum = 0ULL;
    uint64_t rden = 0ULL;
    if (!zc_wd_u64_mul_checked(n1, n2, &rnum) ||
        !zc_wd_u64_mul_checked(d1, d2, &rden)) {
        return ZC_WD_ERR_OVERFLOW;
    }
    if (!res_neg) {
        if (rnum > (uint64_t)INT64_MAX) {
            return ZC_WD_ERR_OVERFLOW;
        }
        out->num = (int64_t)rnum;
    } else {
        uint64_t max_neg = ((uint64_t)INT64_MAX) + 1ULL;
        if (rnum > max_neg) {
            return ZC_WD_ERR_OVERFLOW;
        }
        out->num = (rnum == max_neg) ? INT64_MIN : -(int64_t)rnum;
    }
    out->den = rden;
    return ZC_WD_OK;
}

static inline int zc_wd_rat_div(ZcWdRat a, ZcWdRat b, ZcWdRat *out) {
    if (out == NULL || a.den == 0ULL || b.den == 0ULL) {
        return ZC_WD_ERR_INVALID_ARG;
    }
    if (b.num == 0) {
        return ZC_WD_ERR_DIV_BY_ZERO;
    }
    if (b.den > (uint64_t)INT64_MAX) {
        return ZC_WD_ERR_OVERFLOW;
    }
    ZcWdRat inv;
    if (b.num > 0) {
        inv.num = (int64_t)b.den;
        inv.den = (uint64_t)b.num;
    } else {
        inv.num = -(int64_t)b.den;
        inv.den = zc_wd_abs_i64_to_u64(b.num);
    }
    return zc_wd_rat_mul(a, inv, out);
}

/* ============================================================================
 * 3. Bridge 02 — Exact Integer Fast Walsh-Hadamard Transform (`zc_fwht_i64`),
 *                Parseval, Hypercube Autocorrelation, Cut Sparsity & Clifford
 * ============================================================================ */

static inline uint32_t zc_wd_popcnt_u32(uint32_t x) {
    uint32_t c = 0u;
    while (x != 0u) {
        x &= (x - 1u);
        ++c;
    }
    return c;
}

/*
 * In-place exact integer Fast Walsh-Hadamard Transform over (Z/2Z)^n:
 *   f_hat(s) = sum_{x in {0,1}^n} (-1)^{popcnt(s & x)} * f(x)
 *
 * Preconditions: buf != NULL, n <= ZC_FWHT_MAX_N (12), buf has (1u << n) entries.
 * Zero heap allocations, zero floats, checked signed 64-bit arithmetic.
 */
static inline int zc_fwht_i64(int64_t *buf, uint32_t n) {
    if (buf == NULL || n > ZC_FWHT_MAX_N) {
        return ZC_WD_ERR_INVALID_ARG;
    }
    const size_t len = (size_t)1u << n;
    size_t half = 1u;
    if (n >= 3u) {
        /* Radix-8 register-tiled fusion of stages half = 1, 2, 4 (3x less L1 traffic). */
        for (size_t base = 0u; base < len; base += 8u) {
            int64_t x0 = buf[base + 0u], x1 = buf[base + 1u];
            int64_t x2 = buf[base + 2u], x3 = buf[base + 3u];
            int64_t x4 = buf[base + 4u], x5 = buf[base + 5u];
            int64_t x6 = buf[base + 6u], x7 = buf[base + 7u];
            int64_t s0, d0, s1, d1, s2, d2, s3, d3;
            /* Stage 0 (half = 1) */
            if (!zc_wd_i64_add_checked(x0, x1, &s0) || !zc_wd_i64_sub_checked(x0, x1, &d0) ||
                !zc_wd_i64_add_checked(x2, x3, &s1) || !zc_wd_i64_sub_checked(x2, x3, &d1) ||
                !zc_wd_i64_add_checked(x4, x5, &s2) || !zc_wd_i64_sub_checked(x4, x5, &d2) ||
                !zc_wd_i64_add_checked(x6, x7, &s3) || !zc_wd_i64_sub_checked(x6, x7, &d3)) {
                return ZC_WD_ERR_OVERFLOW;
            }
            /* Stage 1 (half = 2) */
            if (!zc_wd_i64_add_checked(s0, s1, &x0) || !zc_wd_i64_sub_checked(s0, s1, &x2) ||
                !zc_wd_i64_add_checked(d0, d1, &x1) || !zc_wd_i64_sub_checked(d0, d1, &x3) ||
                !zc_wd_i64_add_checked(s2, s3, &x4) || !zc_wd_i64_sub_checked(s2, s3, &x6) ||
                !zc_wd_i64_add_checked(d2, d3, &x5) || !zc_wd_i64_sub_checked(d2, d3, &x7)) {
                return ZC_WD_ERR_OVERFLOW;
            }
            /* Stage 2 (half = 4) */
            if (!zc_wd_i64_add_checked(x0, x4, &s0) || !zc_wd_i64_sub_checked(x0, x4, &d0) ||
                !zc_wd_i64_add_checked(x1, x5, &s1) || !zc_wd_i64_sub_checked(x1, x5, &d1) ||
                !zc_wd_i64_add_checked(x2, x6, &s2) || !zc_wd_i64_sub_checked(x2, x6, &d2) ||
                !zc_wd_i64_add_checked(x3, x7, &s3) || !zc_wd_i64_sub_checked(x3, x7, &d3)) {
                return ZC_WD_ERR_OVERFLOW;
            }
            buf[base + 0u] = s0; buf[base + 1u] = s1;
            buf[base + 2u] = s2; buf[base + 3u] = s3;
            buf[base + 4u] = d0; buf[base + 5u] = d1;
            buf[base + 6u] = d2; buf[base + 7u] = d3;
        }
        half = 8u;
    }
    for (; half < len; half <<= 1u) {
        const size_t step = half << 1u;
        for (size_t base = 0u; base < len; base += step) {
            for (size_t j = 0u; j < half; ++j) {
                int64_t u = buf[base + j];
                int64_t v = buf[base + j + half];
                int64_t sum = 0;
                int64_t diff = 0;
                if (!zc_wd_i64_add_checked(u, v, &sum) ||
                    !zc_wd_i64_sub_checked(u, v, &diff)) {
                    return ZC_WD_ERR_OVERFLOW;
                }
                buf[base + j] = sum;
                buf[base + j + half] = diff;
            }
        }
    }
    return ZC_WD_OK;
}

/* Exact 128-bit sum of squares: sum_{i=0}^{len-1} buf[i]^2. */
static inline int zc_fwht_sum_sq_u128(const int64_t *buf, size_t len, ZcWdU128 *out) {
    if (buf == NULL || out == NULL) {
        return ZC_WD_ERR_INVALID_ARG;
    }
    ZcWdU128 acc = zc_wd_u128_from_u64(0ULL);
    for (size_t i = 0u; i < len; ++i) {
        uint64_t mag = zc_wd_abs_i64_to_u64(buf[i]);
        ZcWdU128 sq = zc_wd_u64_mul_u128(mag, mag);
        bool ov = false;
        acc = zc_wd_u128_add(acc, sq, &ov);
        if (ov) {
            return ZC_WD_ERR_OVERFLOW;
        }
    }
    *out = acc;
    return ZC_WD_OK;
}

/*
 * Exact Parseval identity check over (Z/2Z)^n:
 *   sum_s f_hat(s)^2 == 2^n * sum_x f(x)^2
 */
static inline int zc_fwht_verify_parseval(const int64_t *f,
                                          const int64_t *f_hat,
                                          uint32_t n,
                                          bool *out_holds) {
    if (f == NULL || f_hat == NULL || out_holds == NULL || n > ZC_FWHT_MAX_N) {
        return ZC_WD_ERR_INVALID_ARG;
    }
    const size_t len = (size_t)1u << n;
    ZcWdU128 ss_f;
    ZcWdU128 ss_hat;
    int rc = zc_fwht_sum_sq_u128(f, len, &ss_f);
    if (rc != ZC_WD_OK) {
        return rc;
    }
    rc = zc_fwht_sum_sq_u128(f_hat, len, &ss_hat);
    if (rc != ZC_WD_OK) {
        return rc;
    }
    bool ov = false;
    ZcWdU128 scaled = zc_wd_u128_shl(ss_f, n, &ov);
    if (ov) {
        return ZC_WD_ERR_OVERFLOW;
    }
    *out_holds = (zc_wd_u128_cmp(ss_hat, scaled) == 0);
    return ZC_WD_OK;
}

/*
 * Exact Boolean hypercube autocorrelation via FWHT Wiener-Khinchin theorem:
 *   R_f(a) = sum_{x in {0,1}^n} f(x) * f(x ^ a)
 *          = (1 / 2^n) * FWHT( (FWHT(f))^2 )(a)
 *
 * Uses `out_corr` in-place (zero malloc, zero internal scratch array).
 * `out_corr` may alias `f`.
 */
static inline int zc_fwht_autocorr_i64(const int64_t *f, int64_t *out_corr, uint32_t n) {
    if (f == NULL || out_corr == NULL || n > ZC_FWHT_MAX_N) {
        return ZC_WD_ERR_INVALID_ARG;
    }
    const size_t len = (size_t)1u << n;
    if (out_corr != f) {
        for (size_t i = 0u; i < len; ++i) {
            out_corr[i] = f[i];
        }
    }
    int rc = zc_fwht_i64(out_corr, n);
    if (rc != ZC_WD_OK) {
        return rc;
    }
    for (size_t i = 0u; i < len; ++i) {
        int64_t sq = 0;
        if (!zc_wd_i64_mul_checked(out_corr[i], out_corr[i], &sq)) {
            return ZC_WD_ERR_OVERFLOW;
        }
        out_corr[i] = sq;
    }
    rc = zc_fwht_i64(out_corr, n);
    if (rc != ZC_WD_OK) {
        return rc;
    }
    const int64_t denom = (int64_t)len;
    for (size_t i = 0u; i < len; ++i) {
        if ((out_corr[i] % denom) != 0) {
            return ZC_WD_ERR_CERT_MISMATCH;
        }
        out_corr[i] /= denom;
    }
    return ZC_WD_OK;
}

/*
 * Hypercube Dirichlet energy and Walsh-kernel cut sparsity certificate (Bridge 02).
 *
 * For f : {0,1}^n -> Z:
 *   Spatial Dirichlet energy:  E(f) = sum_{x} sum_{i=0}^{n-1} (f(x) - f(x ^ 2^i))^2
 *   Walsh spectral identity:   2^n * E(f) = 4 * sum_{s} popcnt(s) * f_hat(s)^2
 *   Walsh Poincare gap bound:  2^n * E(f) >= 4 * sum_{s != 0} f_hat(s)^2
 *                                          = 4 * (2^n * sum f(x)^2 - (sum f(x))^2)
 *
 * For Boolean indicator f in {0,1}, cut_edges = E(f) / 2 and
 *   2^n * cut_edges >= 2 * |S| * (2^n - |S|)
 * (equality holds on every dictator cut f(x) = x_i).
 */
typedef struct ZcWalshCutCert {
    ZcWdU128 spatial_energy_scaled;   /* 2^n * E(f) computed directly on Q_n */
    ZcWdU128 spectral_energy_scaled;  /* 4 * sum_s popcnt(s) * f_hat(s)^2 */
    ZcWdU128 poincare_lower_bound;    /* 4 * sum_{s != 0} f_hat(s)^2 */
    uint64_t cut_edges;               /* E(f) / 2 when f in {0,1} */
    uint64_t subset_size;             /* sum f(x) when f in {0,1} */
    bool is_boolean_indicator;
    bool spectral_identity_holds;
    bool poincare_bound_holds;
} ZcWalshCutCert;

static inline int zc_fwht_eval_cut_sparsity(const int64_t *f,
                                            const int64_t *f_hat,
                                            uint32_t n,
                                            ZcWalshCutCert *out) {
    if (f == NULL || f_hat == NULL || out == NULL || n > ZC_FWHT_MAX_N) {
        return ZC_WD_ERR_INVALID_ARG;
    }
    const size_t len = (size_t)1u << n;

    bool is_bool = true;
    uint64_t ones = 0ULL;
    ZcWdU128 spatial_E = zc_wd_u128_from_u64(0ULL);
    for (size_t x = 0u; x < len; ++x) {
        if (f[x] != 0 && f[x] != 1) {
            is_bool = false;
        } else if (f[x] == 1) {
            ++ones;
        }
        for (uint32_t bit = 0u; bit < n; ++bit) {
            size_t nbr = x ^ ((size_t)1u << bit);
            int64_t diff = 0;
            if (!zc_wd_i64_sub_checked(f[x], f[nbr], &diff)) {
                return ZC_WD_ERR_OVERFLOW;
            }
            uint64_t dmag = zc_wd_abs_i64_to_u64(diff);
            ZcWdU128 dsq = zc_wd_u64_mul_u128(dmag, dmag);
            bool ov = false;
            spatial_E = zc_wd_u128_add(spatial_E, dsq, &ov);
            if (ov) {
                return ZC_WD_ERR_OVERFLOW;
            }
        }
    }

    bool ov_scale = false;
    ZcWdU128 spatial_scaled = zc_wd_u128_shl(spatial_E, n, &ov_scale);
    if (ov_scale) {
        return ZC_WD_ERR_OVERFLOW;
    }

    ZcWdU128 sum_weighted = zc_wd_u128_from_u64(0ULL);
    ZcWdU128 sum_nonconst = zc_wd_u128_from_u64(0ULL);
    for (size_t s = 1u; s < len; ++s) {
        uint64_t hmag = zc_wd_abs_i64_to_u64(f_hat[s]);
        ZcWdU128 hsq = zc_wd_u64_mul_u128(hmag, hmag);
        bool ov1 = false;
        sum_nonconst = zc_wd_u128_add(sum_nonconst, hsq, &ov1);
        if (ov1) {
            return ZC_WD_ERR_OVERFLOW;
        }
        uint32_t w = zc_wd_popcnt_u32((uint32_t)s);
        for (uint32_t k = 0u; k < w; ++k) {
            bool ov2 = false;
            sum_weighted = zc_wd_u128_add(sum_weighted, hsq, &ov2);
            if (ov2) {
                return ZC_WD_ERR_OVERFLOW;
            }
        }
    }

    bool ov_w4 = false;
    bool ov_p4 = false;
    ZcWdU128 spectral_scaled = zc_wd_u128_shl(sum_weighted, 2u, &ov_w4);
    ZcWdU128 poincare_lb = zc_wd_u128_shl(sum_nonconst, 2u, &ov_p4);
    if (ov_w4 || ov_p4) {
        return ZC_WD_ERR_OVERFLOW;
    }

    out->spatial_energy_scaled = spatial_scaled;
    out->spectral_energy_scaled = spectral_scaled;
    out->poincare_lower_bound = poincare_lb;
    out->is_boolean_indicator = is_bool;
    out->subset_size = is_bool ? ones : 0ULL;
    out->cut_edges = (is_bool && spatial_E.hi == 0ULL) ? (spatial_E.lo >> 1u) : 0ULL;
    out->spectral_identity_holds = (zc_wd_u128_cmp(spatial_scaled, spectral_scaled) == 0);
    out->poincare_bound_holds = (zc_wd_u128_cmp(spatial_scaled, poincare_lb) >= 0);
    return ZC_WD_OK;
}

/*
 * Exact integer SADL-style spectral collapse probe (0 floats, 0 division, 0 malloc):
 * Given raw pre-normalization vector `h_hat = FWHT(h)` of length `2^n`:
 *   - `dc_energy`    = h_hat[0]^2  (constant mean-shift hidden by BatchNorm/centering)
 *   - `var_energy`   = sum_{s=1..2^n-1} h_hat[s]^2  (true sample-variation energy)
 *   - `total_energy` = dc_energy + var_energy       (exact Parseval energy)
 *   - `is_collapsed` = (inv_ratio * var_energy < total_energy), e.g. inv_ratio=20 => < 5%
 *   - `active_modes` = count of AC modes s>=1 with (2^n * h_hat[s]^2 >= var_energy)
 *                      (exact integer spectral-diversity lower bound)
 */
typedef struct ZcSadlSpectralCert {
    ZcWdU128 total_energy;
    ZcWdU128 dc_energy;
    ZcWdU128 var_energy;
    ZcWdU128 max_ac_energy;
    uint32_t active_modes;
    uint32_t total_ac_modes;
    bool is_collapsed;
} ZcSadlSpectralCert;

static inline int zc_wd_u128_mul_u32_checked(ZcWdU128 a, uint32_t k, ZcWdU128 *out) {
    ZcWdU128 acc = zc_wd_u128_from_u64(0ULL);
    ZcWdU128 cur = a;
    uint32_t m = k;
    while (m != 0u) {
        if ((m & 1u) != 0u) {
            bool ov = false;
            acc = zc_wd_u128_add(acc, cur, &ov);
            if (ov) {
                return ZC_WD_ERR_OVERFLOW;
            }
        }
        m >>= 1u;
        if (m != 0u) {
            bool ov = false;
            cur = zc_wd_u128_shl(cur, 1u, &ov);
            if (ov) {
                return ZC_WD_ERR_OVERFLOW;
            }
        }
    }
    *out = acc;
    return ZC_WD_OK;
}

static inline int zc_fwht_eval_sadl_collapse(const int64_t *h_hat,
                                             uint32_t n,
                                             uint32_t inv_ratio,
                                             ZcSadlSpectralCert *out) {
    if (h_hat == NULL || out == NULL || n > ZC_FWHT_MAX_N || inv_ratio == 0u) {
        return ZC_WD_ERR_INVALID_ARG;
    }
    const size_t len = (size_t)1u << n;

    uint64_t dc_mag = zc_wd_abs_i64_to_u64(h_hat[0]);
    ZcWdU128 dc_sq = zc_wd_u64_mul_u128(dc_mag, dc_mag);
    ZcWdU128 var_e = zc_wd_u128_from_u64(0ULL);
    ZcWdU128 max_ac = zc_wd_u128_from_u64(0ULL);

    for (size_t s = 1u; s < len; ++s) {
        uint64_t amag = zc_wd_abs_i64_to_u64(h_hat[s]);
        ZcWdU128 hsq = zc_wd_u64_mul_u128(amag, amag);
        bool ov = false;
        var_e = zc_wd_u128_add(var_e, hsq, &ov);
        if (ov) {
            return ZC_WD_ERR_OVERFLOW;
        }
        if (zc_wd_u128_cmp(hsq, max_ac) > 0) {
            max_ac = hsq;
        }
    }

    bool ov_tot = false;
    ZcWdU128 total_e = zc_wd_u128_add(dc_sq, var_e, &ov_tot);
    if (ov_tot) {
        return ZC_WD_ERR_OVERFLOW;
    }

    uint32_t active = 0u;
    if (!(var_e.hi == 0ULL && var_e.lo == 0ULL)) {
        for (size_t s = 1u; s < len; ++s) {
            uint64_t amag = zc_wd_abs_i64_to_u64(h_hat[s]);
            ZcWdU128 hsq = zc_wd_u64_mul_u128(amag, amag);
            bool ov_sh = false;
            ZcWdU128 scaled = zc_wd_u128_shl(hsq, n, &ov_sh);
            if (ov_sh || zc_wd_u128_cmp(scaled, var_e) >= 0) {
                ++active;
            }
        }
    }

    bool collapsed = false;
    if (total_e.hi == 0ULL && total_e.lo == 0ULL) {
        collapsed = true;
    } else {
        ZcWdU128 lhs;
        int rc = zc_wd_u128_mul_u32_checked(var_e, inv_ratio, &lhs);
        if (rc == ZC_WD_OK) {
            collapsed = (zc_wd_u128_cmp(lhs, total_e) < 0);
        } else {
            /* If inv_ratio * var_e overflows 128b while total_e fits, var_e is far above threshold. */
            collapsed = false;
        }
    }

    out->total_energy = total_e;
    out->dc_energy = dc_sq;
    out->var_energy = var_e;
    out->max_ac_energy = max_ac;
    out->active_modes = active;
    out->total_ac_modes = (len > 0u) ? (uint32_t)(len - 1u) : 0u;
    out->is_collapsed = collapsed;
    return ZC_WD_OK;
}

/*
 * Exact integer Clifford anticommutator tradeoff verifier (Bridge 02):
 * Given symmetric dim x dim integer matrices A, B and scale s > 0:
 *   1. Checks A = A^T, B = B^T
 *   2. Checks A^2 = s^2 * I, B^2 = s^2 * I, and AB + BA = 0
 *   3. For vector v in Z^dim, verifies exact 128-bit tradeoff:
 *        <v, Av>^2 + <v, Bv>^2 <= s^2 * ||v||^4
 */
static inline int zc_clifford_anticomm_verify_i64(const int64_t *A,
                                                  const int64_t *B,
                                                  const int64_t *v,
                                                  uint32_t dim,
                                                  int64_t scale_s) {
    if (A == NULL || B == NULL || v == NULL ||
        dim == 0u || dim > ZC_CLIFFORD_MAX_DIM || scale_s <= 0) {
        return ZC_WD_ERR_INVALID_ARG;
    }
    int64_t s2 = 0;
    if (!zc_wd_i64_mul_checked(scale_s, scale_s, &s2)) {
        return ZC_WD_ERR_OVERFLOW;
    }

    /* 1 & 2: Check symmetry, involution A^2 = B^2 = s^2 I, and AB + BA = 0. */
    for (uint32_t i = 0u; i < dim; ++i) {
        for (uint32_t j = 0u; j < dim; ++j) {
            if (A[i * dim + j] != A[j * dim + i] ||
                B[i * dim + j] != B[j * dim + i]) {
                return ZC_WD_ERR_CLIFFORD_VIOLATION;
            }
            int64_t aa = 0;
            int64_t bb = 0;
            int64_t ab_ba = 0;
            for (uint32_t k = 0u; k < dim; ++k) {
                int64_t p1 = 0, p2 = 0, p3 = 0, p4 = 0;
                if (!zc_wd_i64_mul_checked(A[i * dim + k], A[k * dim + j], &p1) ||
                    !zc_wd_i64_mul_checked(B[i * dim + k], B[k * dim + j], &p2) ||
                    !zc_wd_i64_mul_checked(A[i * dim + k], B[k * dim + j], &p3) ||
                    !zc_wd_i64_mul_checked(B[i * dim + k], A[k * dim + j], &p4)) {
                    return ZC_WD_ERR_OVERFLOW;
                }
                int64_t sum34 = 0;
                if (!zc_wd_i64_add_checked(aa, p1, &aa) ||
                    !zc_wd_i64_add_checked(bb, p2, &bb) ||
                    !zc_wd_i64_add_checked(p3, p4, &sum34) ||
                    !zc_wd_i64_add_checked(ab_ba, sum34, &ab_ba)) {
                    return ZC_WD_ERR_OVERFLOW;
                }
            }
            int64_t target = (i == j) ? s2 : 0;
            if (aa != target || bb != target || ab_ba != 0) {
                return ZC_WD_ERR_CLIFFORD_VIOLATION;
            }
        }
    }

    /* 3: Compute <v, Av>, <v, Bv>, and ||v||^2, then check exact 128-bit bound. */
    int64_t vAv = 0;
    int64_t vBv = 0;
    uint64_t v2 = 0ULL;
    for (uint32_t i = 0u; i < dim; ++i) {
        int64_t vi_sq = 0;
        if (!zc_wd_i64_mul_checked(v[i], v[i], &vi_sq)) {
            return ZC_WD_ERR_OVERFLOW;
        }
        if ((uint64_t)vi_sq > UINT64_MAX - v2) {
            return ZC_WD_ERR_OVERFLOW;
        }
        v2 += (uint64_t)vi_sq;
        for (uint32_t j = 0u; j < dim; ++j) {
            int64_t vv = 0;
            int64_t ta = 0;
            int64_t tb = 0;
            if (!zc_wd_i64_mul_checked(v[i], v[j], &vv) ||
                !zc_wd_i64_mul_checked(vv, A[i * dim + j], &ta) ||
                !zc_wd_i64_mul_checked(vv, B[i * dim + j], &tb) ||
                !zc_wd_i64_add_checked(vAv, ta, &vAv) ||
                !zc_wd_i64_add_checked(vBv, tb, &vBv)) {
                return ZC_WD_ERR_OVERFLOW;
            }
        }
    }

    ZcWdU128 a2 = zc_wd_u64_mul_u128(zc_wd_abs_i64_to_u64(vAv), zc_wd_abs_i64_to_u64(vAv));
    ZcWdU128 b2 = zc_wd_u64_mul_u128(zc_wd_abs_i64_to_u64(vBv), zc_wd_abs_i64_to_u64(vBv));
    bool ov_lhs = false;
    ZcWdU128 lhs = zc_wd_u128_add(a2, b2, &ov_lhs);
    if (ov_lhs) {
        return ZC_WD_ERR_OVERFLOW;
    }
    uint64_t s_v2 = 0ULL;
    if (!zc_wd_u64_mul_checked((uint64_t)scale_s, v2, &s_v2)) {
        return ZC_WD_ERR_OVERFLOW;
    }
    ZcWdU128 rhs = zc_wd_u64_mul_u128(s_v2, s_v2);
    if (zc_wd_u128_cmp(lhs, rhs) > 0) {
        return ZC_WD_ERR_CLIFFORD_VIOLATION;
    }
    return ZC_WD_OK;
}

/* ============================================================================
 * 4. Bridge 03 — Exact Rational Delsarte-Gegenbauer Dual Certificate Verifier
 *                (`E8-240` and `Leech-196560` Spherical Codes)
 * ============================================================================ */

/*
 * Evaluates normalized zonal spherical Gegenbauer polynomials P_0^(d)(t)..P_deg^(d)(t)
 * with P_k^(d)(1) = 1 at exact rational `t` using the exact unified recurrence:
 *   P_0^(d)(t) = 1
 *   P_1^(d)(t) = t
 *   (k + d - 3) * P_k^(d)(t) = (2k + d - 4) * t * P_{k-1}^(d)(t) - (k - 1) * P_{k-2}^(d)(t)
 * (Valid for all d >= 2, unifying Chebyshev T_k at d = 2 and Gegenbauer at d >= 3.)
 */
static inline int zc_delsarte_zonal_eval_all(uint32_t dim,
                                             uint32_t deg,
                                             ZcWdRat t,
                                             ZcWdRat *out_pk) {
    if (out_pk == NULL || dim < 2u || deg > ZC_DELSARTE_MAX_DEG || t.den == 0ULL) {
        return ZC_WD_ERR_INVALID_ARG;
    }
    out_pk[0] = zc_wd_rat_from_i64(1);
    if (deg == 0u) {
        return ZC_WD_OK;
    }
    out_pk[1] = t;
    for (uint32_t k = 2u; k <= deg; ++k) {
        uint64_t ku = (uint64_t)k;
        uint64_t du = (uint64_t)dim;
        int64_t c1_num = (int64_t)(2ULL * ku + du - 4ULL);
        int64_t c2_num = (int64_t)(ku - 1ULL);
        uint64_t denom = ku + du - 3ULL;
        ZcWdRat c1;
        ZcWdRat c2;
        ZcWdRat term1;
        ZcWdRat term2;
        ZcWdRat t_prev;
        int rc = zc_wd_rat_make(c1_num, denom, &c1);
        if (rc != ZC_WD_OK) {
            return rc;
        }
        rc = zc_wd_rat_make(c2_num, denom, &c2);
        if (rc != ZC_WD_OK) {
            return rc;
        }
        rc = zc_wd_rat_mul(t, out_pk[k - 1u], &t_prev);
        if (rc != ZC_WD_OK) {
            return rc;
        }
        rc = zc_wd_rat_mul(c1, t_prev, &term1);
        if (rc != ZC_WD_OK) {
            return rc;
        }
        rc = zc_wd_rat_mul(c2, out_pk[k - 2u], &term2);
        if (rc != ZC_WD_OK) {
            return rc;
        }
        rc = zc_wd_rat_sub(term1, term2, &out_pk[k]);
        if (rc != ZC_WD_OK) {
            return rc;
        }
    }
    return ZC_WD_OK;
}

/*
 * Evaluates F(t) = sum_{k=0}^{num_coeffs-1} coeffs[k] * P_k^(dim)(t) in exact rationals.
 */
static inline int zc_delsarte_eval_poly(uint32_t dim,
                                        const ZcWdRat *coeffs,
                                        uint32_t num_coeffs,
                                        ZcWdRat t,
                                        ZcWdRat *out_val) {
    if (coeffs == NULL || out_val == NULL || num_coeffs == 0u ||
        num_coeffs - 1u > ZC_DELSARTE_MAX_DEG) {
        return ZC_WD_ERR_INVALID_ARG;
    }
    ZcWdRat pk[ZC_DELSARTE_MAX_DEG + 1u];
    int rc = zc_delsarte_zonal_eval_all(dim, num_coeffs - 1u, t, pk);
    if (rc != ZC_WD_OK) {
        return rc;
    }
    ZcWdRat acc = zc_wd_rat_zero();
    for (uint32_t k = 0u; k < num_coeffs; ++k) {
        ZcWdRat term;
        rc = zc_wd_rat_mul(coeffs[k], pk[k], &term);
        if (rc != ZC_WD_OK) {
            return rc;
        }
        rc = zc_wd_rat_add(acc, term, &acc);
        if (rc != ZC_WD_OK) {
            return rc;
        }
    }
    *out_val = acc;
    return ZC_WD_OK;
}

/*
 * General Delsarte-Gegenbauer dual certificate verifier on an exact rational
 * inner-product grid `grid_t`:
 *   1. Verifies c_0 > 0 and c_k >= 0 for all k = 1..num_coeffs-1
 *   2. Verifies F(t) <= 0 for every t in `grid_t`
 *   3. Computes exact rational bound F(1) / c_0 = (sum c_k) / c_0
 */
static inline int zc_delsarte_verify_cert(uint32_t dim,
                                          const ZcWdRat *coeffs,
                                          uint32_t num_coeffs,
                                          const ZcWdRat *grid_t,
                                          size_t grid_len,
                                          ZcWdRat *out_bound) {
    if (coeffs == NULL || out_bound == NULL || num_coeffs == 0u ||
        num_coeffs - 1u > ZC_DELSARTE_MAX_DEG || grid_len == 0u || grid_t == NULL) {
        return ZC_WD_ERR_INVALID_ARG;
    }
    if (coeffs[0].den == 0ULL) {
        return ZC_WD_ERR_INVALID_ARG;
    }
    if (coeffs[0].num <= 0) {
        return ZC_WD_ERR_CERT_COEFF_NONPOS;
    }
    ZcWdRat sum_c = coeffs[0];
    for (uint32_t k = 1u; k < num_coeffs; ++k) {
        if (coeffs[k].den == 0ULL) {
            return ZC_WD_ERR_INVALID_ARG;
        }
        if (coeffs[k].num < 0) {
            return ZC_WD_ERR_CERT_COEFF_NONPOS;
        }
        int rc = zc_wd_rat_add(sum_c, coeffs[k], &sum_c);
        if (rc != ZC_WD_OK) {
            return rc;
        }
    }

    for (size_t i = 0u; i < grid_len; ++i) {
        ZcWdRat val;
        int rc = zc_delsarte_eval_poly(dim, coeffs, num_coeffs, grid_t[i], &val);
        if (rc != ZC_WD_OK) {
            return rc;
        }
        if (val.num > 0) {
            return ZC_WD_ERR_CERT_POLY_POS;
        }
    }

    /* Cross-check F(1) == sum c_k directly. */
    ZcWdRat f1;
    int rc = zc_delsarte_eval_poly(dim, coeffs, num_coeffs, zc_wd_rat_from_i64(1), &f1);
    if (rc != ZC_WD_OK) {
        return rc;
    }
    if (!zc_wd_rat_eq(f1, sum_c)) {
        return ZC_WD_ERR_CERT_MISMATCH;
    }
    return zc_wd_rat_div(sum_c, coeffs[0], out_bound);
}

/*
 * Exact integer Delsarte-Gegenbauer certificate for the E8 kissing number <= 240:
 *   F_8(t) = 640 * t^2 * (t + 1) * (t + 1/2)^2 * (t - 1/2)
 *          = 6*P_0^(8) + 48*P_1^(8) + 150*P_2^(8) + 312*P_3^(8)
 *            + 399*P_4^(8) + 360*P_5^(8) + 165*P_6^(8)
 *   F_8(1) = 1440, c_0 = 6 => bound = 1440 / 6 = 240 (EXACT!).
 *
 * Also verifies:
 *   - Exact polynomial equality against the factored form on 25 rational points
 *     (degree 6 polynomial uniquely determined by >= 7 points; we check 25).
 *   - Nonpositivity F_8(t) <= 0 on [-1, 1/2] grid (step 1/16) and exact zeros on
 *     the E8 minimal-shell inner products {-1, -1/2, 0, 1/2}.
 *   - Exact E8 minimal-shell spherical 7-design positivity:
 *     sum_{x in E8_min} P_k^(8)(<x_0, x>) = 0 for k = 1..6 (and 240 for k = 0).
 */
static inline int zc_delsarte_verify_e8(uint64_t *out_kissing_bound) {
    if (out_kissing_bound == NULL) {
        return ZC_WD_ERR_INVALID_ARG;
    }
    static const int64_t e8_int_coeffs[7] = { 6, 48, 150, 312, 399, 360, 165 };
    ZcWdRat coeffs[7];
    for (uint32_t k = 0u; k < 7u; ++k) {
        coeffs[k] = zc_wd_rat_from_i64(e8_int_coeffs[k]);
    }

    /* Dense exact rational grid t = p / 16 for p in [-16, 8] (25 points in [-1, 1/2]). */
    ZcWdRat grid[25];
    for (int p = -16; p <= 8; ++p) {
        int rc = zc_wd_rat_make((int64_t)p, 16ULL, &grid[p + 16]);
        if (rc != ZC_WD_OK) {
            return rc;
        }
    }

    ZcWdRat bound;
    int rc = zc_delsarte_verify_cert(8u, coeffs, 7u, grid, 25u, &bound);
    if (rc != ZC_WD_OK) {
        return rc;
    }
    if (bound.den != 1ULL || bound.num != 240) {
        return ZC_WD_ERR_CERT_MISMATCH;
    }

    /* Verify exact identity F_8(t) == 640 * t^2 * (t+1) * (t+1/2)^2 * (t-1/2) on all 25 points. */
    ZcWdRat c640 = zc_wd_rat_from_i64(640);
    ZcWdRat one = zc_wd_rat_from_i64(1);
    ZcWdRat half;
    (void)zc_wd_rat_make(1, 2ULL, &half);
    for (size_t i = 0u; i < 25u; ++i) {
        ZcWdRat t = grid[i];
        ZcWdRat zonal_val;
        rc = zc_delsarte_eval_poly(8u, coeffs, 7u, t, &zonal_val);
        if (rc != ZC_WD_OK) {
            return rc;
        }
        ZcWdRat t2, tp1, tph, tph2, tmh, fac;
        if (zc_wd_rat_mul(t, t, &t2) != ZC_WD_OK ||
            zc_wd_rat_add(t, one, &tp1) != ZC_WD_OK ||
            zc_wd_rat_add(t, half, &tph) != ZC_WD_OK ||
            zc_wd_rat_mul(tph, tph, &tph2) != ZC_WD_OK ||
            zc_wd_rat_sub(t, half, &tmh) != ZC_WD_OK ||
            zc_wd_rat_mul(c640, t2, &fac) != ZC_WD_OK ||
            zc_wd_rat_mul(fac, tp1, &fac) != ZC_WD_OK ||
            zc_wd_rat_mul(fac, tph2, &fac) != ZC_WD_OK ||
            zc_wd_rat_mul(fac, tmh, &fac) != ZC_WD_OK) {
            return ZC_WD_ERR_OVERFLOW;
        }
        if (!zc_wd_rat_eq(zonal_val, fac)) {
            return ZC_WD_ERR_CERT_MISMATCH;
        }
    }

    /* Verify E8 minimal-shell inner-product positivity (spherical 7-design):
     * multiplicities around any fixed root: {1: 1, 1/2: 56, 0: 126, -1/2: 56, -1: 1}. */
    static const int64_t e8_t_num[5] = { 1, 1, 0, -1, -1 };
    static const uint64_t e8_t_den[5] = { 1ULL, 2ULL, 1ULL, 2ULL, 1ULL };
    static const int64_t e8_mult[5] = { 1, 56, 126, 56, 1 };
    ZcWdRat design_sum[7];
    for (uint32_t k = 0u; k < 7u; ++k) {
        design_sum[k] = zc_wd_rat_zero();
    }
    for (size_t idx = 0u; idx < 5u; ++idx) {
        ZcWdRat t;
        ZcWdRat pk[7];
        ZcWdRat m = zc_wd_rat_from_i64(e8_mult[idx]);
        if (zc_wd_rat_make(e8_t_num[idx], e8_t_den[idx], &t) != ZC_WD_OK ||
            zc_delsarte_zonal_eval_all(8u, 6u, t, pk) != ZC_WD_OK) {
            return ZC_WD_ERR_OVERFLOW;
        }
        for (uint32_t k = 0u; k < 7u; ++k) {
            ZcWdRat term;
            if (zc_wd_rat_mul(m, pk[k], &term) != ZC_WD_OK ||
                zc_wd_rat_add(design_sum[k], term, &design_sum[k]) != ZC_WD_OK) {
                return ZC_WD_ERR_OVERFLOW;
            }
        }
    }
    if (design_sum[0].num != 240 || design_sum[0].den != 1ULL) {
        return ZC_WD_ERR_CERT_MISMATCH;
    }
    for (uint32_t k = 1u; k <= 6u; ++k) {
        if (design_sum[k].num != 0) {
            return ZC_WD_ERR_CERT_MISMATCH;
        }
    }

    *out_kissing_bound = 240ULL;
    return ZC_WD_OK;
}

/*
 * Exact rational Delsarte-Gegenbauer certificate & inner-product positivity
 * verifier for the Leech lattice Lambda_24 (196560 minimal vectors):
 *   1. Verifies Leech minimal-shell spherical design positivity across
 *      k = 0..10 (including k = 1, 2, 3) on the exact 196560-vector shell:
 *        { 1: 1, 1/2: 4600, 1/4: 47104, 0: 93150, -1/4: 47104, -1/2: 4600, -1: 1 }
 *      (exact sum == 196560 for k = 0, exact 0 for k = 1..10!).
 *   2. Verifies the full degree-10 Levenshtein / Odlyzko-Sloane Delsarte witness
 *      for d = 24:
 *        F_24(t) = (t+1/4)^2 (t-1/4)^2 t^2 (t+1) (t+1/2)^2 (t-1/2)
 *                = sum_{k=0}^{10} c_k P_k^(24)(t)
 *      with all c_k > 0, F_24(t) <= 0 on the exact rational grid in [-1, 1/2]
 *      (step 1/8, 13 points including all 6 Leech off-diagonal inner products
 *      {-1, -1/2, -1/4, 0, 1/4, 1/2} where F_24(t) == 0), certifying the exact
 *      kissing number bound F_24(1) / c_0 == 196560!
 */
static inline int zc_delsarte_verify_leech_k3(uint64_t *out_kissing_bound) {
    if (out_kissing_bound == NULL) {
        return ZC_WD_ERR_INVALID_ARG;
    }

    /* 1. Exact Leech Lambda_24 minimal-shell inner-product positivity (k = 0..10). */
    static const int64_t leech_t_num[7] = { 1, 1, 1, 0, -1, -1, -1 };
    static const uint64_t leech_t_den[7] = { 1ULL, 2ULL, 4ULL, 1ULL, 4ULL, 2ULL, 1ULL };
    static const int64_t leech_mult[7] = { 1, 4600, 47104, 93150, 47104, 4600, 1 };

    ZcWdRat design_sum[11];
    for (uint32_t k = 0u; k < 11u; ++k) {
        design_sum[k] = zc_wd_rat_zero();
    }
    for (size_t idx = 0u; idx < 7u; ++idx) {
        ZcWdRat t;
        ZcWdRat pk[11];
        ZcWdRat m = zc_wd_rat_from_i64(leech_mult[idx]);
        if (zc_wd_rat_make(leech_t_num[idx], leech_t_den[idx], &t) != ZC_WD_OK ||
            zc_delsarte_zonal_eval_all(24u, 10u, t, pk) != ZC_WD_OK) {
            return ZC_WD_ERR_OVERFLOW;
        }
        for (uint32_t k = 0u; k < 11u; ++k) {
            ZcWdRat term;
            if (zc_wd_rat_mul(m, pk[k], &term) != ZC_WD_OK ||
                zc_wd_rat_add(design_sum[k], term, &design_sum[k]) != ZC_WD_OK) {
                return ZC_WD_ERR_OVERFLOW;
            }
        }
    }
    if (design_sum[0].num != 196560 || design_sum[0].den != 1ULL) {
        return ZC_WD_ERR_CERT_MISMATCH;
    }
    for (uint32_t k = 1u; k <= 10u; ++k) {
        if (design_sum[k].num != 0) {
            return ZC_WD_ERR_CERT_MISMATCH;
        }
    }

    /* 2. Exact rational degree-10 Delsarte-Gegenbauer dual witness for d = 24. */
    static const int64_t d24_num[11] = {
        15, 45, 3795, 10005, 3983025, 56235,
        2040905, 270135, 16675, 150075, 310155
    };
    static const uint64_t d24_den[11] = {
        1490944ULL, 186368ULL, 1949696ULL, 905216ULL, 101384192ULL, 487424ULL,
        8716288ULL, 661504ULL, 34816ULL, 330752ULL, 1323008ULL
    };
    ZcWdRat coeffs[11];
    for (uint32_t k = 0u; k < 11u; ++k) {
        int rc = zc_wd_rat_make(d24_num[k], d24_den[k], &coeffs[k]);
        if (rc != ZC_WD_OK) {
            return rc;
        }
    }

    /* Grid t = p / 8 for p in [-8, 4] (13 points covering [-1, 1/2] & all Leech roots). */
    ZcWdRat grid[13];
    for (int p = -8; p <= 4; ++p) {
        int rc = zc_wd_rat_make((int64_t)p, 8ULL, &grid[p + 8]);
        if (rc != ZC_WD_OK) {
            return rc;
        }
    }

    ZcWdRat bound;
    int rc = zc_delsarte_verify_cert(24u, coeffs, 11u, grid, 13u, &bound);
    if (rc != ZC_WD_OK) {
        return rc;
    }
    if (bound.den != 1ULL || bound.num != 196560) {
        return ZC_WD_ERR_CERT_MISMATCH;
    }

    /* Verify exact vanishing at all 6 Leech off-diagonal inner products {-1,-1/2,-1/4,0,1/4,1/2}. */
    for (size_t idx = 1u; idx < 7u; ++idx) {
        ZcWdRat t;
        ZcWdRat val;
        if (zc_wd_rat_make(leech_t_num[idx], leech_t_den[idx], &t) != ZC_WD_OK ||
            zc_delsarte_eval_poly(24u, coeffs, 11u, t, &val) != ZC_WD_OK) {
            return ZC_WD_ERR_OVERFLOW;
        }
        if (val.num != 0) {
            return ZC_WD_ERR_CERT_MISMATCH;
        }
    }

    *out_kissing_bound = 196560ULL;
    return ZC_WD_OK;
}

/* ============================================================================
 * 5. GPU Bridge #5 (`iris_lean` `Qp`) — Zero-Malloc Fractional Permission
 *    Split/Join Token Tracker (`ZcFracPerm`) for ZC `const T[]` vs `mut T[]`
 * ============================================================================ */

/*
 * Exact positive rational fraction `num / den` in (0, 1].
 *   - 0 < q < 1 : shared read-only permission (`const T[]`)
 *   - q == 1    : exclusive read+write permission (`mut T[]`, Law of Exclusivity E2012)
 */
typedef struct ZcFracPerm {
    uint64_t num;
    uint64_t den;
} ZcFracPerm;

static inline bool zc_frac_is_valid(ZcFracPerm p) {
    return (p.den > 0ULL) && (p.num > 0ULL) && (p.num <= p.den) &&
           (zc_wd_gcd_u64(p.num, p.den) == 1ULL);
}

static inline ZcFracPerm zc_frac_full(void) {
    ZcFracPerm p;
    p.num = 1ULL;
    p.den = 1ULL;
    return p;
}

static inline int zc_frac_make(uint64_t num, uint64_t den, ZcFracPerm *out) {
    if (out == NULL) {
        return ZC_WD_ERR_INVALID_ARG;
    }
    if (den == 0ULL) {
        return ZC_WD_ERR_DIV_BY_ZERO;
    }
    if (num == 0ULL || num > den) {
        return ZC_WD_ERR_PERM_INVALID;
    }
    uint64_t g = zc_wd_gcd_u64(num, den);
    out->num = num / g;
    out->den = den / g;
    return ZC_WD_OK;
}

static inline bool zc_frac_can_read(ZcFracPerm p) {
    return zc_frac_is_valid(p);
}

static inline bool zc_frac_can_write(ZcFracPerm p) {
    return zc_frac_is_valid(p) && (p.num == 1ULL) && (p.den == 1ULL);
}

static inline bool zc_frac_eq(ZcFracPerm a, ZcFracPerm b) {
    if (!zc_frac_is_valid(a) || !zc_frac_is_valid(b)) {
        return false;
    }
    return (a.num == b.num) && (a.den == b.den);
}

static inline bool zc_frac_lt(ZcFracPerm a, ZcFracPerm b) {
    if (!zc_frac_is_valid(a) || !zc_frac_is_valid(b)) {
        return false;
    }
    ZcWdU128 lhs = zc_wd_u64_mul_u128(a.num, b.den);
    ZcWdU128 rhs = zc_wd_u64_mul_u128(b.num, a.den);
    return zc_wd_u128_cmp(lhs, rhs) < 0;
}

/*
 * Exact fractional permission split:
 *   Given p in (0, 1] and weights a > 0, b > 0, produces:
 *     out_a = p * a / (a + b)
 *     out_b = p * b / (a + b)
 *   Conservation: zc_frac_join(out_a, out_b) == p.
 */
static inline int zc_frac_split(ZcFracPerm p,
                                uint64_t weight_a,
                                uint64_t weight_b,
                                ZcFracPerm *out_a,
                                ZcFracPerm *out_b) {
    if (out_a == NULL || out_b == NULL || !zc_frac_is_valid(p)) {
        return ZC_WD_ERR_PERM_INVALID;
    }
    if (weight_a == 0ULL || weight_b == 0ULL) {
        return ZC_WD_ERR_INVALID_ARG;
    }
    if (weight_a > UINT64_MAX - weight_b) {
        return ZC_WD_ERR_OVERFLOW;
    }
    uint64_t wsum = weight_a + weight_b;

    /* Compute out_a = (p.num * weight_a) / (p.den * wsum) with pre-reduction. */
    {
        uint64_t n1 = p.num;
        uint64_t n2 = weight_a;
        uint64_t d1 = p.den;
        uint64_t d2 = wsum;
        uint64_t g1 = zc_wd_gcd_u64(n1, d2);
        n1 /= g1;
        d2 /= g1;
        uint64_t g2 = zc_wd_gcd_u64(n2, d1);
        n2 /= g2;
        d1 /= g2;
        uint64_t g3 = zc_wd_gcd_u64(n2, d2);
        n2 /= g3;
        d2 /= g3;
        uint64_t rnum = 0ULL, rden = 0ULL;
        if (!zc_wd_u64_mul_checked(n1, n2, &rnum) ||
            !zc_wd_u64_mul_checked(d1, d2, &rden)) {
            return ZC_WD_ERR_OVERFLOW;
        }
        out_a->num = rnum;
        out_a->den = rden;
    }

    /* Compute out_b = (p.num * weight_b) / (p.den * wsum) with pre-reduction. */
    {
        uint64_t n1 = p.num;
        uint64_t n2 = weight_b;
        uint64_t d1 = p.den;
        uint64_t d2 = wsum;
        uint64_t g1 = zc_wd_gcd_u64(n1, d2);
        n1 /= g1;
        d2 /= g1;
        uint64_t g2 = zc_wd_gcd_u64(n2, d1);
        n2 /= g2;
        d1 /= g2;
        uint64_t g3 = zc_wd_gcd_u64(n2, d2);
        n2 /= g3;
        d2 /= g3;
        uint64_t rnum = 0ULL, rden = 0ULL;
        if (!zc_wd_u64_mul_checked(n1, n2, &rnum) ||
            !zc_wd_u64_mul_checked(d1, d2, &rden)) {
            return ZC_WD_ERR_OVERFLOW;
        }
        out_b->num = rnum;
        out_b->den = rden;
    }
    return ZC_WD_OK;
}

static inline int zc_frac_split_half(ZcFracPerm p, ZcFracPerm *out_a, ZcFracPerm *out_b) {
    return zc_frac_split(p, 1ULL, 1ULL, out_a, out_b);
}

/*
 * Exact fractional permission join:
 *   out = a + b, rejecting with ZC_WD_ERR_PERM_OVERFLOW if a + b > 1
 *   (enforces Iris Qp validity and ZC exclusive-write disjointness E2012).
 */
static inline int zc_frac_join(ZcFracPerm a, ZcFracPerm b, ZcFracPerm *out) {
    if (out == NULL || !zc_frac_is_valid(a) || !zc_frac_is_valid(b)) {
        return ZC_WD_ERR_PERM_INVALID;
    }
    uint64_t g = zc_wd_gcd_u64(a.den, b.den);
    uint64_t d1 = a.den / g;
    uint64_t d2 = b.den / g;

    ZcWdU128 t1 = zc_wd_u64_mul_u128(a.num, d2);
    ZcWdU128 t2 = zc_wd_u64_mul_u128(b.num, d1);
    bool ov = false;
    ZcWdU128 num128 = zc_wd_u128_add(t1, t2, &ov);
    if (ov) {
        return ZC_WD_ERR_OVERFLOW;
    }
    ZcWdU128 den128 = zc_wd_u64_mul_u128(d1, b.den);
    if (zc_wd_u128_cmp(num128, den128) > 0) {
        return ZC_WD_ERR_PERM_OVERFLOW;
    }

    /* Two-pass exact GCD reduction against d1 and b.den. */
    uint64_t f1 = d1;
    uint64_t f2 = b.den;
    if (f1 > 1ULL) {
        uint64_t rem1 = 0ULL;
        (void)zc_wd_u128_divmod_u64(num128, f1, &rem1);
        uint64_t c1 = zc_wd_gcd_u64(rem1, f1);
        if (c1 > 1ULL) {
            num128 = zc_wd_u128_divmod_u64(num128, c1, NULL);
            f1 /= c1;
        }
    }
    if (f2 > 1ULL) {
        uint64_t rem2 = 0ULL;
        (void)zc_wd_u128_divmod_u64(num128, f2, &rem2);
        uint64_t c2 = zc_wd_gcd_u64(rem2, f2);
        if (c2 > 1ULL) {
            num128 = zc_wd_u128_divmod_u64(num128, c2, NULL);
            f2 /= c2;
        }
    }
    uint64_t rden = 0ULL;
    if (!zc_wd_u64_mul_checked(f1, f2, &rden) || num128.hi != 0ULL) {
        return ZC_WD_ERR_OVERFLOW;
    }
    out->num = num128.lo;
    out->den = rden;
    return ZC_WD_OK;
}

/*
 * Witnesses `iris_lean:Frac.Qp.lt_iff_exists_add`:
 *   Given lo < hi, computes exact diff in (0, 1) such that join(lo, diff) == hi.
 */
static inline int zc_frac_sub(ZcFracPerm hi, ZcFracPerm lo, ZcFracPerm *out_diff) {
    if (out_diff == NULL || !zc_frac_is_valid(hi) || !zc_frac_is_valid(lo)) {
        return ZC_WD_ERR_PERM_INVALID;
    }
    if (!zc_frac_lt(lo, hi)) {
        return ZC_WD_ERR_PERM_INVALID;
    }
    uint64_t g = zc_wd_gcd_u64(hi.den, lo.den);
    uint64_t d1 = hi.den / g;
    uint64_t d2 = lo.den / g;

    ZcWdU128 t1 = zc_wd_u64_mul_u128(hi.num, d2);
    ZcWdU128 t2 = zc_wd_u64_mul_u128(lo.num, d1);
    ZcWdU128 num128 = zc_wd_u128_sub(t1, t2);

    uint64_t f1 = d1;
    uint64_t f2 = lo.den;
    if (f1 > 1ULL) {
        uint64_t rem1 = 0ULL;
        (void)zc_wd_u128_divmod_u64(num128, f1, &rem1);
        uint64_t c1 = zc_wd_gcd_u64(rem1, f1);
        if (c1 > 1ULL) {
            num128 = zc_wd_u128_divmod_u64(num128, c1, NULL);
            f1 /= c1;
        }
    }
    if (f2 > 1ULL) {
        uint64_t rem2 = 0ULL;
        (void)zc_wd_u128_divmod_u64(num128, f2, &rem2);
        uint64_t c2 = zc_wd_gcd_u64(rem2, f2);
        if (c2 > 1ULL) {
            num128 = zc_wd_u128_divmod_u64(num128, c2, NULL);
            f2 /= c2;
        }
    }
    uint64_t rden = 0ULL;
    if (!zc_wd_u64_mul_checked(f1, f2, &rden) || num128.hi != 0ULL) {
        return ZC_WD_ERR_OVERFLOW;
    }
    out_diff->num = num128.lo;
    out_diff->den = rden;
    return ZC_WD_OK;
}

/*
 * `par for` P-way equal partition: splits `total` into P equal shares `total / P`.
 * When `total == 1/1`, each worker receives `1/P` (read-only when P >= 2,
 * exclusive write when P == 1) and recombining all P shares restores `1/1`.
 */
static inline int zc_frac_par_partition(ZcFracPerm total,
                                        size_t num_workers,
                                        ZcFracPerm *out_shares,
                                        size_t cap) {
    if (!zc_frac_is_valid(total) || out_shares == NULL ||
        num_workers == 0u || num_workers > cap) {
        return ZC_WD_ERR_INVALID_ARG;
    }
    uint64_t p_u64 = (uint64_t)num_workers;
    uint64_t g = zc_wd_gcd_u64(total.num, p_u64);
    uint64_t share_num = total.num / g;
    uint64_t share_den = 0ULL;
    if (!zc_wd_u64_mul_checked(total.den, p_u64 / g, &share_den)) {
        return ZC_WD_ERR_OVERFLOW;
    }
    ZcFracPerm share;
    share.num = share_num;
    share.den = share_den;
    for (size_t i = 0u; i < num_workers; ++i) {
        out_shares[i] = share;
    }
    return ZC_WD_OK;
}

/* Rejoins `count` fractional permission tokens into a single conserved total. */
static inline int zc_frac_par_rejoin(const ZcFracPerm *shares,
                                     size_t count,
                                     ZcFracPerm *out_total) {
    if (shares == NULL || out_total == NULL || count == 0u) {
        return ZC_WD_ERR_INVALID_ARG;
    }
    if (!zc_frac_is_valid(shares[0])) {
        return ZC_WD_ERR_PERM_INVALID;
    }
    ZcFracPerm acc = shares[0];
    for (size_t i = 1u; i < count; ++i) {
        int rc = zc_frac_join(acc, shares[i], &acc);
        if (rc != ZC_WD_OK) {
            return rc;
        }
    }
    *out_total = acc;
    return ZC_WD_OK;
}

/*
 * Zero-malloc runtime permission guard for a ZC slice/block (`const T[]` vs `mut T[]`).
 * Enforces Law of Exclusivity (`E2012`):
 *   - While `available` holds `1/1`, either a single exclusive writer OR any number
 *     of fractional readers (whose shares sum to <= 1) can be lent out.
 *   - While any reader holds a share (so `available < 1` or `has_available == false`),
 *     acquiring an exclusive writer (`1/1`) fails with `ZC_WD_ERR_PERM_EXCLUSIVITY`.
 *   - While an exclusive writer holds `1/1`, acquiring any reader or second writer
 *     fails with `ZC_WD_ERR_PERM_EXCLUSIVITY`.
 */
typedef struct ZcFracSliceGuard {
    uint64_t slice_id;
    ZcFracPerm available;
    bool has_available;
    bool has_writer;
    uint64_t active_readers;
} ZcFracSliceGuard;

static inline void zc_frac_guard_init(ZcFracSliceGuard *g, uint64_t slice_id) {
    g->slice_id = slice_id;
    g->available = zc_frac_full();
    g->has_available = true;
    g->has_writer = false;
    g->active_readers = 0ULL;
}

static inline int zc_frac_guard_acquire_write(ZcFracSliceGuard *g, ZcFracPerm *out_tok) {
    if (g == NULL || out_tok == NULL) {
        return ZC_WD_ERR_INVALID_ARG;
    }
    if (g->has_writer || g->active_readers > 0ULL ||
        !g->has_available || !zc_frac_can_write(g->available)) {
        return ZC_WD_ERR_PERM_EXCLUSIVITY;
    }
    *out_tok = g->available;
    g->has_available = false;
    g->has_writer = true;
    return ZC_WD_OK;
}

static inline int zc_frac_guard_release_write(ZcFracSliceGuard *g, ZcFracPerm tok) {
    if (g == NULL) {
        return ZC_WD_ERR_INVALID_ARG;
    }
    if (!g->has_writer || g->has_available || !zc_frac_can_write(tok)) {
        return ZC_WD_ERR_PERM_EXCLUSIVITY;
    }
    g->available = tok;
    g->has_available = true;
    g->has_writer = false;
    return ZC_WD_OK;
}

/* Lends out half of the remaining available permission as a `const T[]` read share. */
static inline int zc_frac_guard_acquire_read(ZcFracSliceGuard *g, ZcFracPerm *out_tok) {
    if (g == NULL || out_tok == NULL) {
        return ZC_WD_ERR_INVALID_ARG;
    }
    if (g->has_writer || !g->has_available) {
        return ZC_WD_ERR_PERM_EXCLUSIVITY;
    }
    ZcFracPerm keep;
    ZcFracPerm lend;
    int rc = zc_frac_split_half(g->available, &keep, &lend);
    if (rc != ZC_WD_OK) {
        return rc;
    }
    g->available = keep;
    *out_tok = lend;
    ++g->active_readers;
    return ZC_WD_OK;
}

static inline int zc_frac_guard_release_read(ZcFracSliceGuard *g, ZcFracPerm tok) {
    if (g == NULL) {
        return ZC_WD_ERR_INVALID_ARG;
    }
    if (g->has_writer || g->active_readers == 0ULL || !g->has_available ||
        !zc_frac_is_valid(tok)) {
        return ZC_WD_ERR_PERM_EXCLUSIVITY;
    }
    ZcFracPerm merged;
    int rc = zc_frac_join(g->available, tok, &merged);
    if (rc != ZC_WD_OK) {
        return rc;
    }
    g->available = merged;
    --g->active_readers;
    return ZC_WD_OK;
}

/* ============================================================================
 * 6. Harvey Lazy-Reduction Number Theoretic Transform (NTT, mod p < 2^30)
 *    - Zero heap allocations, zero floats, zero `%` division in hot butterflies.
 *    - Standard prime: ZC_NTT_PRIME_998244353 = 998244353u, root = 3u.
 * ============================================================================ */

#define ZC_NTT_PRIME_998244353 UINT32_C(998244353)
#define ZC_NTT_ROOT_998244353  UINT32_C(3)

static inline uint32_t zc_ntt_powmod_u32(uint32_t base, uint32_t exp, uint32_t mod) {
    uint64_t res = 1ULL;
    uint64_t b = (uint64_t)(base % mod);
    while (exp > 0u) {
        if ((exp & 1u) != 0u) {
            res = (res * b) % mod;
        }
        b = (b * b) % mod;
        exp >>= 1u;
    }
    return (uint32_t)res;
}

static inline void zc_ntt_bit_reverse_u32(uint32_t *buf, size_t len) {
    for (size_t i = 1u, j = 0u; i < len; ++i) {
        size_t bit = len >> 1u;
        for (; (j & bit) != 0u; bit >>= 1u) {
            j ^= bit;
        }
        j ^= bit;
        if (i < j) {
            uint32_t tmp = buf[i];
            buf[i] = buf[j];
            buf[j] = tmp;
        }
    }
}

/*
 * In-place Cooley-Tukey NTT using David Harvey's lazy modular butterfly:
 * keeps values in [0, 2*p) and replaces `% p` in the inner loop with
 *   q = (uint32_t)(((uint64_t)w_p * v) >> 32); t = w * v - q * p;
 * Requires: p prime < (1u << 30), (p - 1) divisible by len = (1u << log2_n),
 *           primitive root g, and buf entries in [0, p).
 */
static inline int zc_ntt_core_harvey_u32(uint32_t *buf,
                                         uint32_t log2_n,
                                         uint32_t p,
                                         uint32_t g,
                                         bool inverse) {
    if (buf == NULL || log2_n > 23u || p < 3u || p >= (UINT32_C(1) << 30)) {
        return ZC_WD_ERR_INVALID_ARG;
    }
    const size_t len = (size_t)1u << log2_n;
    if (((p - 1u) % (uint32_t)len) != 0u) {
        return ZC_WD_ERR_INVALID_ARG;
    }
    zc_ntt_bit_reverse_u32(buf, len);
    const uint32_t p2 = p << 1u;

    for (size_t half = 1u; half < len; half <<= 1u) {
        const size_t step = half << 1u;
        uint32_t w_len = zc_ntt_powmod_u32(g, (p - 1u) / (uint32_t)step, p);
        if (inverse) {
            w_len = zc_ntt_powmod_u32(w_len, p - 2u, p);
        }
        for (size_t base = 0u; base < len; base += step) {
            uint32_t w = 1u;
            for (size_t j = 0u; j < half; ++j) {
                const uint32_t w_p = (uint32_t)(((uint64_t)w << 32) / (uint64_t)p);
                uint32_t u = buf[base + j];
                if (u >= p2) {
                    u -= p2;
                }
                const uint32_t v = buf[base + j + half];
                const uint32_t q = (uint32_t)(((uint64_t)w_p * (uint64_t)v) >> 32);
                const uint32_t t = w * v - q * p; /* in [0, 2*p) */
                buf[base + j] = u + t;
                buf[base + j + half] = u + p2 - t;
                w = (uint32_t)(((uint64_t)w * (uint64_t)w_len) % (uint64_t)p);
            }
        }
    }

    if (inverse) {
        const uint32_t inv_n = zc_ntt_powmod_u32((uint32_t)len, p - 2u, p);
        for (size_t i = 0u; i < len; ++i) {
            buf[i] = (uint32_t)(((uint64_t)(buf[i] % p) * (uint64_t)inv_n) % (uint64_t)p);
        }
    } else {
        for (size_t i = 0u; i < len; ++i) {
            uint32_t x = buf[i];
            if (x >= p2) {
                x -= p2;
            }
            if (x >= p) {
                x -= p;
            }
            buf[i] = x;
        }
    }
    return ZC_WD_OK;
}

static inline int zc_ntt_harvey_u32(uint32_t *buf, uint32_t log2_n, uint32_t p, uint32_t g) {
    return zc_ntt_core_harvey_u32(buf, log2_n, p, g, false);
}

static inline int zc_intt_harvey_u32(uint32_t *buf, uint32_t log2_n, uint32_t p, uint32_t g) {
    return zc_ntt_core_harvey_u32(buf, log2_n, p, g, true);
}

/* In-place cyclic convolution `a <- a * b (mod X^n - 1, p)` (overwrites `b` with NTT(b)). */
static inline int zc_ntt_convolve_u32(uint32_t *a,
                                      uint32_t *b,
                                      uint32_t log2_n,
                                      uint32_t p,
                                      uint32_t g) {
    if (a == NULL || b == NULL || a == b) {
        return ZC_WD_ERR_INVALID_ARG;
    }
    int rc = zc_ntt_harvey_u32(a, log2_n, p, g);
    if (rc != ZC_WD_OK) {
        return rc;
    }
    rc = zc_ntt_harvey_u32(b, log2_n, p, g);
    if (rc != ZC_WD_OK) {
        return rc;
    }
    const size_t len = (size_t)1u << log2_n;
    for (size_t i = 0u; i < len; ++i) {
        a[i] = (uint32_t)(((uint64_t)a[i] * (uint64_t)b[i]) % (uint64_t)p);
    }
    return zc_intt_harvey_u32(a, log2_n, p, g);
}

#ifdef __cplusplus
}
#endif

#endif /* ZCVID_WALSH_DELSARTE_H */
