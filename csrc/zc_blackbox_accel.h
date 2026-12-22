/*
 * zc_blackbox_accel.h — Exact Black-Box Hankel–Berlekamp–Massey–Kitamasa
 * Complexity Accelerator (Pure ISO C11, zero malloc, zero floats).
 *
 * Given an opaque function pointer `uint64_t (*fn)(uint64_t)` (unknown AST,
 * external library, nested loop, or nonlinear observable of a low-rank
 * recurrence such as fib(n)^2 or fib(n)^3):
 *   1. Probes only `2 * max_rank + holdout_k` evaluations starting at n = 0.
 *   2. Runs exact Berlekamp–Massey over F_p to recover the minimal linear
 *      recurrence of rank r (O(r^2)).
 *   3. Strictly verifies 100% agreement on every point in [r, sample_n - 1]
 *      (holdout check). Rejects non-low-rank / adversarial black-boxes cleanly.
 *   4. Evaluates fn(target_n) for arbitrarily huge target_n (e.g. 10^18) in
 *      O(r^2 log N) via Kitamasa / Fiduccia binary polynomial remainder
 *      z^N mod (z^r - sum c[k] z^{r-1-k}).
 *   5. Optional 3-Prime Garner CRT mode (`zc_bb_discover_and_eval_u64`) for
 *      exact integer reconstruction in [0, 2^64 - 1].
 *
 * Certified vs Empirical note:
 *   - If the true sequence satisfies a linear recurrence of order <= max_rank
 *     (or a Koopman-lifted observable does), the Lean 4 theorem
 *     `ZcvidBlackBoxHankelAccel.kitamasa_fast_eval_exact` guarantees exactness
 *     for all N in Nat.
 *   - Without an external rank bound, the adversary lower bound
 *     (`blackbox_adversary_lower_bound`) applies: holdout verification is
 *     empirical discovery.
 */

#ifndef ZC_BLACKBOX_ACCEL_H
#define ZC_BLACKBOX_ACCEL_H

#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

#define ZC_BB_MAX_RANK 64u
#define ZC_BB_MAX_HOLDOUT 16u
#define ZC_BB_MAX_SAMPLE (2u * ZC_BB_MAX_RANK + ZC_BB_MAX_HOLDOUT)

/* 3 NTT primes, all < 2^30, so (a * b) fits strictly in uint64_t. */
#define ZC_BB_PRIME_1 998244353ULL
#define ZC_BB_PRIME_2 1004535809ULL
#define ZC_BB_PRIME_3 469762049ULL

typedef uint64_t (*zc_bb_fn_t)(uint64_t);

typedef enum zc_bb_status {
    ZC_BB_OK = 0,
    ZC_BB_ERR_NOT_LOW_RANK = 1,
    ZC_BB_ERR_INVALID_ARG = 2
} zc_bb_status_t;

/* -------------------------------------------------------------------------
 * Exact modular arithmetic over F_p (for p < 2^31)
 * ------------------------------------------------------------------------- */

static inline uint64_t zc_bb_add_mod(uint64_t a, uint64_t b, uint64_t mod_p) {
    uint64_t s = a + b;
    return (s >= mod_p) ? (s - mod_p) : s;
}

static inline uint64_t zc_bb_sub_mod(uint64_t a, uint64_t b, uint64_t mod_p) {
    return (a >= b) ? (a - b) : (a + mod_p - b);
}

static inline uint64_t zc_bb_mul_mod(uint64_t a, uint64_t b, uint64_t mod_p) {
    return (a * b) % mod_p;
}

static inline uint64_t zc_bb_pow_mod(uint64_t base, uint64_t exp, uint64_t mod_p) {
    uint64_t res = 1ULL % mod_p;
    uint64_t cur = base % mod_p;
    while (exp > 0ULL) {
        if ((exp & 1ULL) != 0ULL) {
            res = zc_bb_mul_mod(res, cur, mod_p);
        }
        cur = zc_bb_mul_mod(cur, cur, mod_p);
        exp >>= 1u;
    }
    return res;
}

static inline uint64_t zc_bb_inv_mod(uint64_t a, uint64_t mod_p) {
    return zc_bb_pow_mod(a, mod_p - 2ULL, mod_p);
}

/* -------------------------------------------------------------------------
 * Exact Berlekamp–Massey over F_p
 *
 * Recovers the shortest recurrence `out_rec[0..r-1]` such that for i >= r:
 *   seq[i] == sum_{k=0}^{r-1} out_rec[k] * seq[i - 1 - k]   (mod mod_p).
 * Returns the recovered minimal rank `r` (0 <= r <= len).
 * ------------------------------------------------------------------------- */

static inline size_t zc_bb_berlekamp_massey_mod(
    const uint64_t *seq,
    size_t len,
    uint64_t mod_p,
    uint64_t *out_rec
) {
    uint64_t c[ZC_BB_MAX_SAMPLE + 1u];
    uint64_t b[ZC_BB_MAX_SAMPLE + 1u];
    uint64_t t[ZC_BB_MAX_SAMPLE + 1u];
    size_t l_order = 0u;
    size_t m_step = 1u;
    size_t cur_len = 1u;
    size_t prev_len = 1u;
    uint64_t b_val = 1ULL;
    size_t i;
    size_t j;

    if (len == 0u || len > ZC_BB_MAX_SAMPLE) {
        return 0u;
    }

    for (i = 0u; i <= len; ++i) {
        c[i] = 0ULL;
        b[i] = 0ULL;
        t[i] = 0ULL;
    }
    c[0] = 1ULL;
    b[0] = 1ULL;

    for (i = 0u; i < len; ++i) {
        uint64_t d = seq[i] % mod_p;
        for (j = 1u; j <= l_order; ++j) {
            uint64_t term = zc_bb_mul_mod(c[j], seq[i - j] % mod_p, mod_p);
            d = zc_bb_add_mod(d, term, mod_p);
        }

        if (d == 0ULL) {
            ++m_step;
        } else {
            uint64_t coef = zc_bb_mul_mod(d, zc_bb_inv_mod(b_val, mod_p), mod_p);
            size_t old_len = cur_len;
            size_t cand_len = prev_len + m_step;
            for (j = 0u; j < old_len; ++j) {
                t[j] = c[j];
            }
            if (cand_len > cur_len) {
                cur_len = cand_len;
            }
            for (j = 0u; j < prev_len; ++j) {
                uint64_t sub = zc_bb_mul_mod(coef, b[j], mod_p);
                c[j + m_step] = zc_bb_sub_mod(c[j + m_step], sub, mod_p);
            }
            if (2u * l_order <= i) {
                size_t new_order = i + 1u - l_order;
                prev_len = old_len;
                for (j = 0u; j < prev_len; ++j) {
                    b[j] = t[j];
                }
                l_order = new_order;
                b_val = d;
                m_step = 1u;
            } else {
                ++m_step;
            }
        }
    }

    if (out_rec != NULL) {
        for (j = 0u; j < l_order; ++j) {
            out_rec[j] = (c[j + 1u] == 0ULL) ? 0ULL : (mod_p - c[j + 1u]);
        }
    }
    return l_order;
}

/* -------------------------------------------------------------------------
 * Exact O(r^2 log N) Kitamasa / Fiduccia Polynomial Remainder Evaluator
 *
 * Evaluates a sequence satisfying:
 *   a[n] = sum_{k=0}^{r-1} rec[k] * a[n - 1 - k]  (mod mod_p)
 * with initial terms init[0..r-1] at target index `target_n`.
 * ------------------------------------------------------------------------- */

static inline void zc_bb_poly_mul_mod_rec(
    const uint64_t *a,
    const uint64_t *b,
    const uint64_t *rec,
    size_t r,
    uint64_t mod_p,
    uint64_t *out
) {
    uint64_t prod[2u * ZC_BB_MAX_RANK];
    size_t i;
    size_t j;

    for (i = 0u; i < 2u * r; ++i) {
        prod[i] = 0ULL;
    }
    for (i = 0u; i < r; ++i) {
        if (a[i] == 0ULL) {
            continue;
        }
        for (j = 0u; j < r; ++j) {
            uint64_t add = zc_bb_mul_mod(a[i], b[j], mod_p);
            prod[i + j] = zc_bb_add_mod(prod[i + j], add, mod_p);
        }
    }
    for (i = 2u * r - 1u; i >= r; --i) {
        if (prod[i] != 0ULL) {
            uint64_t factor = prod[i];
            for (j = 0u; j < r; ++j) {
                uint64_t add = zc_bb_mul_mod(factor, rec[j], mod_p);
                prod[i - 1u - j] = zc_bb_add_mod(prod[i - 1u - j], add, mod_p);
            }
            prod[i] = 0ULL;
        }
        if (i == r) {
            break;
        }
    }
    for (i = 0u; i < r; ++i) {
        out[i] = prod[i];
    }
}

static inline uint64_t zc_bb_kitamasa_eval_mod(
    const uint64_t *rec,
    const uint64_t *init,
    size_t r,
    uint64_t mod_p,
    uint64_t target_n
) {
    uint64_t res[ZC_BB_MAX_RANK];
    uint64_t base[ZC_BB_MAX_RANK];
    uint64_t tmp[ZC_BB_MAX_RANK];
    size_t i;
    uint64_t acc;

    if (r == 0u) {
        return 0ULL;
    }
    if (target_n < (uint64_t)r) {
        return init[target_n] % mod_p;
    }

    for (i = 0u; i < r; ++i) {
        res[i] = 0ULL;
        base[i] = 0ULL;
    }
    res[0] = 1ULL;
    if (r == 1u) {
        base[0] = rec[0] % mod_p;
    } else {
        base[1] = 1ULL;
    }

    while (target_n > 0ULL) {
        if ((target_n & 1ULL) != 0ULL) {
            zc_bb_poly_mul_mod_rec(res, base, rec, r, mod_p, tmp);
            for (i = 0u; i < r; ++i) {
                res[i] = tmp[i];
            }
        }
        target_n >>= 1u;
        if (target_n > 0ULL) {
            zc_bb_poly_mul_mod_rec(base, base, rec, r, mod_p, tmp);
            for (i = 0u; i < r; ++i) {
                base[i] = tmp[i];
            }
        }
    }

    acc = 0ULL;
    for (i = 0u; i < r; ++i) {
        uint64_t term = zc_bb_mul_mod(res[i], init[i] % mod_p, mod_p);
        acc = zc_bb_add_mod(acc, term, mod_p);
    }
    return acc;
}

/* -------------------------------------------------------------------------
 * Opaque Black-Box Discovery + Holdout Verification + O(r^2 log N) Eval
 * ------------------------------------------------------------------------- */

static inline zc_bb_status_t zc_bb_discover_and_eval_mod(
    zc_bb_fn_t fn,
    uint64_t mod_p,
    size_t max_rank,
    size_t holdout_k,
    uint64_t target_n,
    uint64_t *out_val,
    size_t *out_rank
) {
    uint64_t seq[ZC_BB_MAX_SAMPLE];
    uint64_t rec[ZC_BB_MAX_SAMPLE];
    size_t prefix_n;
    size_t sample_n;
    size_t r;
    size_t i;
    size_t k;

    if (fn == NULL || out_val == NULL || mod_p < 3ULL || mod_p >= (1ULL << 31u)) {
        return ZC_BB_ERR_INVALID_ARG;
    }
    if (max_rank == 0u || max_rank > ZC_BB_MAX_RANK || holdout_k > ZC_BB_MAX_HOLDOUT) {
        return ZC_BB_ERR_INVALID_ARG;
    }

    prefix_n = 2u * max_rank;
    sample_n = prefix_n + holdout_k;
    for (i = 0u; i < sample_n; ++i) {
        seq[i] = fn((uint64_t)i) % mod_p;
    }

    r = zc_bb_berlekamp_massey_mod(seq, prefix_n, mod_p, rec);
    if (r == 0u) {
        for (i = 0u; i < sample_n; ++i) {
            if (seq[i] != 0ULL) {
                return ZC_BB_ERR_NOT_LOW_RANK;
            }
        }
        *out_val = 0ULL;
        if (out_rank != NULL) {
            *out_rank = 0u;
        }
        return ZC_BB_OK;
    }

    if (r > max_rank || (2u * r + holdout_k) > sample_n) {
        return ZC_BB_ERR_NOT_LOW_RANK;
    }

    /* Strict holdout verification across ALL sampled points [r, sample_n - 1]. */
    for (i = r; i < sample_n; ++i) {
        uint64_t pred = 0ULL;
        for (k = 0u; k < r; ++k) {
            uint64_t term = zc_bb_mul_mod(rec[k], seq[i - 1u - k], mod_p);
            pred = zc_bb_add_mod(pred, term, mod_p);
        }
        if (pred != seq[i]) {
            return ZC_BB_ERR_NOT_LOW_RANK;
        }
    }

    *out_val = zc_bb_kitamasa_eval_mod(rec, seq, r, mod_p, target_n);
    if (out_rank != NULL) {
        *out_rank = r;
    }
    return ZC_BB_OK;
}

/* -------------------------------------------------------------------------
 * 3-Prime Garner CRT Exact uint64_t Reconstruction (no __uint128_t needed)
 * ------------------------------------------------------------------------- */

static inline uint64_t zc_bb_garner_u64(uint64_t r1, uint64_t r2, uint64_t r3) {
    const uint64_t p1 = ZC_BB_PRIME_1;
    const uint64_t p2 = ZC_BB_PRIME_2;
    const uint64_t p3 = ZC_BB_PRIME_3;
    const uint64_t inv_p1_mod_p2 = zc_bb_inv_mod(p1 % p2, p2);
    const uint64_t inv_p1p2_mod_p3 = zc_bb_inv_mod(zc_bb_mul_mod(p1 % p3, p2 % p3, p3), p3);

    uint64_t x1 = r1 % p1;
    uint64_t x2 = zc_bb_mul_mod(zc_bb_sub_mod(r2 % p2, x1 % p2, p2), inv_p1_mod_p2, p2);
    uint64_t cur_mod_p3 = zc_bb_add_mod(x1 % p3, zc_bb_mul_mod(x2 % p3, p1 % p3, p3), p3);
    uint64_t x3 = zc_bb_mul_mod(zc_bb_sub_mod(r3 % p3, cur_mod_p3, p3), inv_p1p2_mod_p3, p3);

    /* Unsigned wrap-around modulo 2^64 is exact for any true value in [0, 2^64 - 1]. */
    return x1 + p1 * x2 + (p1 * p2) * x3;
}

static inline zc_bb_status_t zc_bb_discover_and_eval_u64(
    zc_bb_fn_t fn,
    size_t max_rank,
    size_t holdout_k,
    uint64_t target_n,
    uint64_t *out_val,
    size_t *out_rank
) {
    uint64_t v1 = 0ULL, v2 = 0ULL, v3 = 0ULL;
    size_t r1 = 0u, r2 = 0u, r3 = 0u;
    zc_bb_status_t st;

    if (out_val == NULL) {
        return ZC_BB_ERR_INVALID_ARG;
    }

    st = zc_bb_discover_and_eval_mod(fn, ZC_BB_PRIME_1, max_rank, holdout_k, target_n, &v1, &r1);
    if (st != ZC_BB_OK) return st;
    st = zc_bb_discover_and_eval_mod(fn, ZC_BB_PRIME_2, max_rank, holdout_k, target_n, &v2, &r2);
    if (st != ZC_BB_OK) return st;
    st = zc_bb_discover_and_eval_mod(fn, ZC_BB_PRIME_3, max_rank, holdout_k, target_n, &v3, &r3);
    if (st != ZC_BB_OK) return st;

    if (r1 != r2 || r2 != r3) {
        return ZC_BB_ERR_NOT_LOW_RANK;
    }

    *out_val = zc_bb_garner_u64(v1, v2, v3);
    if (out_rank != NULL) {
        *out_rank = r1;
    }
    return ZC_BB_OK;
}

#ifdef __cplusplus
}
#endif

#endif /* ZC_BLACKBOX_ACCEL_H */
