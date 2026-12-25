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

#if !defined(_WIN32)
#  if !defined(_DEFAULT_SOURCE) && !defined(_GNU_SOURCE)
#    define _DEFAULT_SOURCE
#  endif
#endif

#include <stddef.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

#if defined(_WIN32)
#  ifndef WIN32_LEAN_AND_MEAN
#    define WIN32_LEAN_AND_MEAN
#  endif
#  include <windows.h>
#else
#  include <sys/mman.h>
#  if defined(MAP_ANONYMOUS)
#    define ZC_BB_MAP_ANON MAP_ANONYMOUS
#  elif defined(MAP_ANON)
#    define ZC_BB_MAP_ANON MAP_ANON
#  elif defined(__linux__)
#    include <linux/mman.h>
#    define ZC_BB_MAP_ANON MAP_ANONYMOUS
#  else
#    error "zc_blackbox_accel.h: MAP_ANONYMOUS / MAP_ANON unavailable; define _DEFAULT_SOURCE before system headers"
#  endif
#endif

#include "zcvid_blackbox_core_gen.h"

#ifdef __cplusplus
extern "C" {
#endif

static inline void *zc_bb_vmem_alloc(size_t bytes) {
    if (bytes == 0u) return NULL;
#if defined(_WIN32)
    return VirtualAlloc(NULL, bytes, MEM_RESERVE | MEM_COMMIT, PAGE_READWRITE);
#else
    void *p = mmap(NULL, bytes, PROT_READ | PROT_WRITE, MAP_PRIVATE | ZC_BB_MAP_ANON, -1, 0);
    return (p == MAP_FAILED) ? NULL : p;
#endif
}

static inline void zc_bb_vmem_free(void *ptr, size_t bytes) {
    if (!ptr) return;
#if defined(_WIN32)
    (void)bytes;
    VirtualFree(ptr, 0u, MEM_RELEASE);
#else
    if (bytes > 0u) {
        munmap(ptr, bytes);
    }
#endif
}

#define ZC_BB_MAX_RANK 64u
#define ZC_BB_MAX_HOLDOUT 16u
#define ZC_BB_MAX_SAMPLE (2u * ZC_BB_MAX_RANK + ZC_BB_MAX_HOLDOUT)

/* 3 NTT primes, all < 2^30, emitted & proved by Lean 4 (`ZcvidBlackBoxGen.lean`). */
#define ZC_BB_PRIME_1 ZCVID_BB_GEN_PRIME_1
#define ZC_BB_PRIME_2 ZCVID_BB_GEN_PRIME_2
#define ZC_BB_PRIME_3 ZCVID_BB_GEN_PRIME_3
#define ZC_BB_NTT_ROOT_1 ZCVID_BB_GEN_NTT_ROOT

typedef uint64_t (*zc_bb_fn_t)(uint64_t);

typedef enum zc_bb_status {
    ZC_BB_OK = 0,
    ZC_BB_ERR_NOT_LOW_RANK = 1,
    ZC_BB_ERR_INVALID_ARG = 2
} zc_bb_status_t;

typedef enum zc_bb_tier {
    ZC_BB_TIER_NONE = 0,
    ZC_BB_TIER_CFINITE = 1,
    ZC_BB_TIER_MOBIUS = 2,
    ZC_BB_TIER_HOLONOMIC = 3
} zc_bb_tier_t;

/* Explicit epistemic certification flag (safety-critical honesty):
 * - ZC_BB_CERT_EMPIRICAL_ONLY: discovered from finite samples + holdout only.
 *   By `blackbox_adversary_lower_bound`, an unqueried discontinuity (e.g.
 *   n >= 1000) CANNOT be ruled out without an external proof of rank bound.
 * - ZC_BB_CERT_STATIC_AST_PROVED: compiler statically proved exact rank/order
 *   bound from the full `.zc` AST (zero unqueried discontinuities possible). */
typedef enum zc_bb_cert {
    ZC_BB_CERT_EMPIRICAL_ONLY = 0,
    ZC_BB_CERT_STATIC_AST_PROVED = 1
} zc_bb_cert_t;

typedef struct zc_bb_report {
    zc_bb_status_t status;
    zc_bb_tier_t tier;
    zc_bb_cert_t cert;
    uint64_t value;
    size_t rank;
    uint64_t samples_used;
    size_t holdout_checked;
} zc_bb_report_t;

/* -------------------------------------------------------------------------
 * Exact modular arithmetic delegated verbatim to Lean 4-generated header
 * (`csrc/zcvid_blackbox_core_gen.h`, byte-exact parity with Lean 4.36.0 Core).
 * ------------------------------------------------------------------------- */

static inline uint64_t zc_bb_add_mod(uint64_t a, uint64_t b, uint64_t mod_p) {
    return zcvid_bb_gen_add_mod(a, b, mod_p);
}

static inline uint64_t zc_bb_sub_mod(uint64_t a, uint64_t b, uint64_t mod_p) {
    return zcvid_bb_gen_sub_mod(a, b, mod_p);
}

static inline uint64_t zc_bb_mul_mod(uint64_t a, uint64_t b, uint64_t mod_p) {
    return zcvid_bb_gen_mul_mod(a, b, mod_p);
}

static inline uint64_t zc_bb_pow_mod(uint64_t base, uint64_t exp, uint64_t mod_p) {
    return zcvid_bb_gen_pow_mod(base, exp, mod_p);
}

static inline uint64_t zc_bb_inv_mod(uint64_t a, uint64_t mod_p) {
    return zcvid_bb_gen_inv_mod(a, mod_p);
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
    return zcvid_bb_gen_garner_u64(r1, r2, r3);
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

/* -------------------------------------------------------------------------
 * 4×4 Homogeneous Nullspace Solver over F_p
 * Used by both Tier 2 (Möbius–Riccati) and Tier 3 (Holonomic Order-1).
 * Finds a non-zero vector x[0..3] such that A * x == 0 (mod mod_p).
 * Returns 1 if a unique (1D) or non-trivial nullspace vector is found.
 * ------------------------------------------------------------------------- */

static inline int zc_bb_nullspace4_mod(
    uint64_t a_in[5][4],
    size_t rows,
    uint64_t mod_p,
    uint64_t out_x[4]
) {
    uint64_t a[5][4];
    size_t pivot_col[4];
    int is_pivot_col[4] = {0, 0, 0, 0};
    size_t r = 0u;
    size_t c;
    size_t i;
    size_t j;
    int free_col = -1;

    for (i = 0u; i < rows; ++i) {
        for (j = 0u; j < 4u; ++j) {
            a[i][j] = a_in[i][j] % mod_p;
        }
    }

    for (c = 0u; c < 4u && r < rows; ++c) {
        size_t sel = rows;
        uint64_t inv_piv;
        for (i = r; i < rows; ++i) {
            if (a[i][c] != 0ULL) {
                sel = i;
                break;
            }
        }
        if (sel == rows) {
            continue;
        }
        if (sel != r) {
            for (j = c; j < 4u; ++j) {
                uint64_t tmp = a[r][j];
                a[r][j] = a[sel][j];
                a[sel][j] = tmp;
            }
        }
        inv_piv = zc_bb_inv_mod(a[r][c], mod_p);
        for (j = c; j < 4u; ++j) {
            a[r][j] = zc_bb_mul_mod(a[r][j], inv_piv, mod_p);
        }
        for (i = 0u; i < rows; ++i) {
            if (i != r && a[i][c] != 0ULL) {
                uint64_t fac = a[i][c];
                for (j = c; j < 4u; ++j) {
                    uint64_t sub = zc_bb_mul_mod(fac, a[r][j], mod_p);
                    a[i][j] = zc_bb_sub_mod(a[i][j], sub, mod_p);
                }
            }
        }
        pivot_col[r] = c;
        is_pivot_col[c] = 1;
        ++r;
    }

    if (r == 4u) {
        return 0; /* Trivial nullspace only. */
    }
    for (c = 0u; c < 4u; ++c) {
        if (!is_pivot_col[c]) {
            free_col = (int)c;
            break;
        }
    }
    if (free_col < 0) {
        return 0;
    }

    for (j = 0u; j < 4u; ++j) {
        out_x[j] = 0ULL;
    }
    out_x[(size_t)free_col] = 1ULL;
    for (i = 0u; i < r; ++i) {
        uint64_t val = a[i][(size_t)free_col];
        out_x[pivot_col[i]] = (val == 0ULL) ? 0ULL : (mod_p - val);
    }
    return 1;
}

/* -------------------------------------------------------------------------
 * Tier 2 — Nonlinear Projective Möbius–Riccati Discovery & O(log N) Eval
 *
 * Discovers x_{n+1} = (a*x_n + b) / (c*x_n + d) (mod mod_p) from an opaque
 * black-box pointer, verifies 100% holdout agreement, and evaluates x_N in
 * O(log N) via 2x2 matrix binary exponentiation.
 * ------------------------------------------------------------------------- */

static inline void zc_bb_mat2_mul_mod(
    const uint64_t x[4],
    const uint64_t y[4],
    uint64_t mod_p,
    uint64_t out[4]
) {
    uint64_t t0 = zc_bb_add_mod(zc_bb_mul_mod(x[0], y[0], mod_p),
                                zc_bb_mul_mod(x[1], y[2], mod_p), mod_p);
    uint64_t t1 = zc_bb_add_mod(zc_bb_mul_mod(x[0], y[1], mod_p),
                                zc_bb_mul_mod(x[1], y[3], mod_p), mod_p);
    uint64_t t2 = zc_bb_add_mod(zc_bb_mul_mod(x[2], y[0], mod_p),
                                zc_bb_mul_mod(x[3], y[2], mod_p), mod_p);
    uint64_t t3 = zc_bb_add_mod(zc_bb_mul_mod(x[2], y[1], mod_p),
                                zc_bb_mul_mod(x[3], y[3], mod_p), mod_p);
    out[0] = t0;
    out[1] = t1;
    out[2] = t2;
    out[3] = t3;
}

static inline zc_bb_status_t zc_bb_discover_and_eval_mobius_mod(
    zc_bb_fn_t fn,
    uint64_t mod_p,
    size_t holdout_k,
    uint64_t target_n,
    uint64_t *out_val,
    size_t *out_rank
) {
    uint64_t s[4u + ZC_BB_MAX_HOLDOUT + 2u];
    uint64_t sys[5][4];
    uint64_t m[4];
    size_t sample_n;
    size_t i;
    uint64_t det;

    if (fn == NULL || out_val == NULL || mod_p < 3ULL || mod_p >= (1ULL << 31u)) {
        return ZC_BB_ERR_INVALID_ARG;
    }
    if (holdout_k > ZC_BB_MAX_HOLDOUT) {
        return ZC_BB_ERR_INVALID_ARG;
    }

    sample_n = 5u + holdout_k;
    for (i = 0u; i < sample_n; ++i) {
        s[i] = fn((uint64_t)i) % mod_p;
    }

    /* 4 equations from (s[i], s[i+1]): a*x + b - c*x*y - d*y = 0 (mod p). */
    for (i = 0u; i < 4u; ++i) {
        uint64_t x = s[i];
        uint64_t y = s[i + 1u];
        uint64_t xy = zc_bb_mul_mod(x, y, mod_p);
        sys[i][0] = x;
        sys[i][1] = 1ULL;
        sys[i][2] = (xy == 0ULL) ? 0ULL : (mod_p - xy);
        sys[i][3] = (y == 0ULL) ? 0ULL : (mod_p - y);
    }

    if (!zc_bb_nullspace4_mod(sys, 4u, mod_p, m)) {
        return ZC_BB_ERR_NOT_LOW_RANK;
    }

    det = zc_bb_sub_mod(zc_bb_mul_mod(m[0], m[3], mod_p),
                        zc_bb_mul_mod(m[1], m[2], mod_p), mod_p);
    if (det == 0ULL) {
        return ZC_BB_ERR_NOT_LOW_RANK;
    }

    /* Strict holdout verification on all consecutive pairs. */
    for (i = 0u; i + 1u < sample_n; ++i) {
        uint64_t num = zc_bb_add_mod(zc_bb_mul_mod(m[0], s[i], mod_p), m[1], mod_p);
        uint64_t den = zc_bb_add_mod(zc_bb_mul_mod(m[2], s[i], mod_p), m[3], mod_p);
        if (den == 0ULL) {
            return ZC_BB_ERR_NOT_LOW_RANK;
        }
        if (zc_bb_mul_mod(num, zc_bb_inv_mod(den, mod_p), mod_p) != s[i + 1u]) {
            return ZC_BB_ERR_NOT_LOW_RANK;
        }
    }

    if (target_n < (uint64_t)sample_n) {
        *out_val = s[target_n];
    } else {
        uint64_t res[4] = {1ULL, 0ULL, 0ULL, 1ULL};
        uint64_t base[4] = {m[0], m[1], m[2], m[3]};
        uint64_t tmp[4];
        uint64_t exp = target_n;
        uint64_t u;
        uint64_t v;
        while (exp > 0ULL) {
            if ((exp & 1ULL) != 0ULL) {
                zc_bb_mat2_mul_mod(res, base, mod_p, tmp);
                res[0] = tmp[0]; res[1] = tmp[1]; res[2] = tmp[2]; res[3] = tmp[3];
            }
            exp >>= 1u;
            if (exp > 0ULL) {
                zc_bb_mat2_mul_mod(base, base, mod_p, tmp);
                base[0] = tmp[0]; base[1] = tmp[1]; base[2] = tmp[2]; base[3] = tmp[3];
            }
        }
        u = zc_bb_add_mod(zc_bb_mul_mod(res[0], s[0], mod_p), res[1], mod_p);
        v = zc_bb_add_mod(zc_bb_mul_mod(res[2], s[0], mod_p), res[3], mod_p);
        if (v == 0ULL) {
            return ZC_BB_ERR_NOT_LOW_RANK;
        }
        *out_val = zc_bb_mul_mod(u, zc_bb_inv_mod(v, mod_p), mod_p);
    }

    if (out_rank != NULL) {
        *out_rank = 2u;
    }
    return ZC_BB_OK;
}

/* -------------------------------------------------------------------------
 * Tier 3 — General-Prime Iterative Radix-2 NTT (1-Prime Fast Path or
 * 3-Prime NTT + Lean-Verified Garner CRT for ANY Prime 3 <= p < 2^31,
 * including 10^9 + 7) & Bostan–Gaudry–Schost Holonomic Evaluator O(sqrt(N) log N)
 * ------------------------------------------------------------------------- */

static inline void zc_bb_ntt_prime(
    uint64_t *a,
    size_t n,
    int invert,
    uint64_t ntt_p,
    uint64_t root
) {
    size_t i;
    size_t j = 0u;
    size_t len;

    for (i = 1u; i < n; ++i) {
        size_t bit = n >> 1u;
        for (; (j & bit) != 0u; bit >>= 1u) {
            j ^= bit;
        }
        j ^= bit;
        if (i < j) {
            uint64_t tmp = a[i];
            a[i] = a[j];
            a[j] = tmp;
        }
    }

    for (len = 2u; len <= n; len <<= 1u) {
        uint64_t wlen = zc_bb_pow_mod(root, (ntt_p - 1ULL) / (uint64_t)len, ntt_p);
        if (invert) {
            wlen = zc_bb_inv_mod(wlen, ntt_p);
        }
        for (i = 0u; i < n; i += len) {
            uint64_t w = 1ULL;
            size_t half = len >> 1u;
            for (j = 0u; j < half; ++j) {
                uint64_t u = a[i + j];
                uint64_t v = zc_bb_mul_mod(a[i + j + half], w, ntt_p);
                a[i + j] = zc_bb_add_mod(u, v, ntt_p);
                a[i + j + half] = zc_bb_sub_mod(u, v, ntt_p);
                w = zc_bb_mul_mod(w, wlen, ntt_p);
            }
        }
    }

    if (invert) {
        uint64_t inv_n = zc_bb_inv_mod((uint64_t)n, ntt_p);
        for (i = 0u; i < n; ++i) {
            a[i] = zc_bb_mul_mod(a[i], inv_n, ntt_p);
        }
    }
}

static inline void zc_bb_poly_conv_single_ntt_buf(
    const uint64_t *a,
    size_t na,
    const uint64_t *b,
    size_t nb,
    size_t fft_n,
    uint64_t ntt_p,
    uint64_t *out_buf,
    uint64_t *fa,
    uint64_t *fb
) {
    size_t i;
    for (i = 0u; i < na; ++i) fa[i] = a[i] % ntt_p;
    if (fft_n > na) memset(fa + na, 0, (fft_n - na) * sizeof(uint64_t));
    for (i = 0u; i < nb; ++i) fb[i] = b[i] % ntt_p;
    if (fft_n > nb) memset(fb + nb, 0, (fft_n - nb) * sizeof(uint64_t));
    zc_bb_ntt_prime(fa, fft_n, 0, ntt_p, ZC_BB_NTT_ROOT_1);
    zc_bb_ntt_prime(fb, fft_n, 0, ntt_p, ZC_BB_NTT_ROOT_1);
    for (i = 0u; i < fft_n; ++i) fa[i] = zc_bb_mul_mod(fa[i], fb[i], ntt_p);
    zc_bb_ntt_prime(fa, fft_n, 1, ntt_p, ZC_BB_NTT_ROOT_1);
    for (i = 0u; i < na + nb - 1u; ++i) out_buf[i] = fa[i];
}

static inline int zc_bb_poly_conv_single_ntt(
    const uint64_t *a,
    size_t na,
    const uint64_t *b,
    size_t nb,
    size_t fft_n,
    uint64_t ntt_p,
    uint64_t *out_buf
) {
    if (fft_n == 0u || fft_n > SIZE_MAX / (2u * sizeof(uint64_t))) return 0;
    size_t bytes = 2u * fft_n * sizeof(uint64_t);
    uint64_t *scratch = (uint64_t *)zc_bb_vmem_alloc(bytes);
    if (!scratch) return 0;
    zc_bb_poly_conv_single_ntt_buf(a, na, b, nb, fft_n, ntt_p, out_buf, scratch, scratch + fft_n);
    zc_bb_vmem_free(scratch, bytes);
    return 1;
}

static inline int zc_bb_poly_conv_mod_buf(
    const uint64_t *a,
    size_t na,
    const uint64_t *b,
    size_t nb,
    uint64_t mod_p,
    uint64_t *out,
    uint64_t *scratch,
    size_t scratch_u64
) {
    size_t out_len;
    size_t fft_n = 1u;
    size_t i;
    int is_ntt_prime;
    size_t need_u64;
    uint64_t *owned = NULL;
    size_t owned_bytes = 0u;

    if (na == 0u || nb == 0u || na > SIZE_MAX - nb) return 0;
    out_len = na + nb - 1u;
    while (fft_n < out_len) {
        if (fft_n > SIZE_MAX / 2u) return 0;
        fft_n <<= 1u;
    }

    is_ntt_prime = (mod_p == ZC_BB_PRIME_1 || mod_p == ZC_BB_PRIME_2 || mod_p == ZC_BB_PRIME_3);
    if (!is_ntt_prime) {
        /* Soundness guard matching `ZcvidBlackBoxGen.garner_3prime_covers_conv`. */
        if (((na < nb) ? na : nb) > 65536u || mod_p >= (1ULL << 31u)) {
            return 0;
        }
    }

    if (fft_n > SIZE_MAX / 2u) return 0;
    if (is_ntt_prime) {
        need_u64 = 2u * fft_n;
    } else {
        if (out_len > SIZE_MAX / 3u || 2u * fft_n > SIZE_MAX - 3u * out_len) return 0;
        need_u64 = 2u * fft_n + 3u * out_len;
    }
    if (need_u64 > SIZE_MAX / sizeof(uint64_t)) return 0;

    if (scratch == NULL || scratch_u64 < need_u64) {
        owned_bytes = need_u64 * sizeof(uint64_t);
        owned = (uint64_t *)zc_bb_vmem_alloc(owned_bytes);
        if (!owned) return 0;
        scratch = owned;
    }

    if (is_ntt_prime) {
        zc_bb_poly_conv_single_ntt_buf(a, na, b, nb, fft_n, mod_p, out, scratch, scratch + fft_n);
    } else {
        uint64_t *fa = scratch;
        uint64_t *fb = fa + fft_n;
        uint64_t *r1 = fb + fft_n;
        uint64_t *r2 = r1 + out_len;
        uint64_t *r3 = r2 + out_len;
        zc_bb_poly_conv_single_ntt_buf(a, na, b, nb, fft_n, ZC_BB_PRIME_1, r1, fa, fb);
        zc_bb_poly_conv_single_ntt_buf(a, na, b, nb, fft_n, ZC_BB_PRIME_2, r2, fa, fb);
        zc_bb_poly_conv_single_ntt_buf(a, na, b, nb, fft_n, ZC_BB_PRIME_3, r3, fa, fb);
        for (i = 0u; i < out_len; ++i) {
            out[i] = zcvid_bb_gen_garner_mod_p(r1[i], r2[i], r3[i], mod_p);
        }
    }

    if (owned) zc_bb_vmem_free(owned, owned_bytes);
    return 1;
}

/* Exact polynomial convolution modulo ANY prime `mod_p` in [3, 2^31 - 1].
 * Single NTT fast path for the 3 NTT primes; 3-Prime NTT + Lean-verified
 * `zcvid_bb_gen_garner_mod_p` for arbitrary primes such as 10^9 + 7. */
static inline int zc_bb_poly_conv_mod(
    const uint64_t *a,
    size_t na,
    const uint64_t *b,
    size_t nb,
    uint64_t mod_p,
    uint64_t *out
) {
    return zc_bb_poly_conv_mod_buf(a, na, b, nb, mod_p, out, NULL, 0u);
}

static inline size_t zc_bb_shift_evals_scratch_u64(size_t m) {
    if (m > (SIZE_MAX / 32u)) return 0u;
    size_t den_len = 2u * m + 1u;
    size_t conv_len = 3u * m + 1u;
    size_t fft_n = 1u;
    while (fft_n < conv_len) {
        if (fft_n > SIZE_MAX / 2u) return 0u;
        fft_n <<= 1u;
    }
    /* fact(m+1) + invf(m+1) + fa(m+1) + den(den_len) + pref(den_len) + inv_den(den_len)
     * + conv(conv_len) + conv_scratch(2*fft_n + 3*conv_len) */
    size_t head = 3u * (m + 1u) + 3u * den_len + conv_len;
    size_t conv_scratch = 2u * fft_n + 3u * conv_len;
    if (head > SIZE_MAX - conv_scratch) return 0u;
    return head + conv_scratch;
}

static inline int zc_bb_shift_evals_mod_buf(
    const uint64_t *y,
    size_t m,
    uint64_t delta,
    uint64_t mod_p,
    uint64_t *out,
    uint64_t *scratch,
    size_t scratch_u64
) {
    size_t need_u64 = zc_bb_shift_evals_scratch_u64(m);
    if (need_u64 == 0u || need_u64 > SIZE_MAX / sizeof(uint64_t)) return 0;

    size_t den_len = 2u * m + 1u;
    size_t conv_len = (m + 1u) + den_len - 1u;
    size_t head_u64 = 3u * (m + 1u) + 3u * den_len + conv_len;
    uint64_t *owned = NULL;
    size_t owned_bytes = 0u;
    uint64_t *fact;
    uint64_t *invf;
    uint64_t *den;
    uint64_t *pref;
    uint64_t *inv_den;
    uint64_t *fa;
    uint64_t *conv;
    uint64_t *conv_scratch;
    size_t conv_scratch_u64;
    uint64_t inv_all;
    uint64_t cur_prod;
    size_t i;
    int ok = 0;

    if (scratch == NULL || scratch_u64 < need_u64) {
        owned_bytes = need_u64 * sizeof(uint64_t);
        owned = (uint64_t *)zc_bb_vmem_alloc(owned_bytes);
        if (!owned) return 0;
        scratch = owned;
        scratch_u64 = need_u64;
    }

    fact = scratch;
    invf = fact + (m + 1u);
    fa = invf + (m + 1u);
    den = fa + (m + 1u);
    pref = den + den_len;
    inv_den = pref + den_len;
    conv = inv_den + den_len;
    conv_scratch = conv + conv_len;
    conv_scratch_u64 = scratch_u64 - head_u64;

    fact[0] = 1ULL;
    for (i = 1u; i <= m; ++i) {
        fact[i] = zc_bb_mul_mod(fact[i - 1u], (uint64_t)i % mod_p, mod_p);
    }
    invf[m] = zc_bb_inv_mod(fact[m], mod_p);
    for (i = m; i > 0u; --i) {
        invf[i - 1u] = zc_bb_mul_mod(invf[i], (uint64_t)i % mod_p, mod_p);
    }

    /* den[k] = delta - m + k (mod mod_p) for k = 0 .. 2m. */
    for (i = 0u; i < den_len; ++i) {
        uint64_t d = zc_bb_sub_mod(
            zc_bb_add_mod(delta % mod_p, (uint64_t)i % mod_p, mod_p),
            (uint64_t)m % mod_p,
            mod_p
        );
        if (d == 0ULL) {
            goto cleanup;
        }
        den[i] = d;
        pref[i] = (i == 0u) ? d : zc_bb_mul_mod(pref[i - 1u], d, mod_p);
    }
    inv_all = zc_bb_inv_mod(pref[den_len - 1u], mod_p);
    for (i = den_len; i > 0u; --i) {
        size_t idx = i - 1u;
        uint64_t prev = (idx == 0u) ? 1ULL : pref[idx - 1u];
        inv_den[idx] = zc_bb_mul_mod(inv_all, prev, mod_p);
        inv_all = zc_bb_mul_mod(inv_all, den[idx], mod_p);
    }

    for (i = 0u; i <= m; ++i) {
        uint64_t coef = zc_bb_mul_mod(y[i] % mod_p, zc_bb_mul_mod(invf[i], invf[m - i], mod_p), mod_p);
        if (((m - i) & 1u) != 0u && coef != 0ULL) {
            coef = mod_p - coef;
        }
        fa[i] = coef;
    }

    if (!zc_bb_poly_conv_mod_buf(fa, m + 1u, inv_den, den_len, mod_p, conv, conv_scratch, conv_scratch_u64)) {
        goto cleanup;
    }

    cur_prod = pref[m];
    for (i = 0u; i <= m; ++i) {
        out[i] = zc_bb_mul_mod(conv[m + i], cur_prod, mod_p);
        if (i < m) {
            cur_prod = zc_bb_mul_mod(cur_prod, den[m + i + 1u], mod_p);
            cur_prod = zc_bb_mul_mod(cur_prod, inv_den[i], mod_p);
        }
    }
    ok = 1;

cleanup:
    if (owned) zc_bb_vmem_free(owned, owned_bytes);
    return ok;
}

/*
 * Lagrange shift of evaluation points modulo ANY prime 3 <= mod_p < 2^31:
 * Given y[0..m] = G(0), ..., G(m) for deg(G) <= m, computes
 *   out[t] = G(delta + t) for t = 0 .. m
 * in O(m log m) using exact convolution + Montgomery batch inverse.
 */
static inline int zc_bb_shift_evals_mod(
    const uint64_t *y,
    size_t m,
    uint64_t delta,
    uint64_t mod_p,
    uint64_t *out
) {
    return zc_bb_shift_evals_mod_buf(y, m, delta, mod_p, out, NULL, 0u);
}

/*
 * Computes prod_{k=0}^{N-1} (alpha * k + beta) mod `mod_p`
 * for ANY prime 3 <= mod_p < 2^31 (including 998244353 and 10^9 + 7)
 * in O(sqrt(N) log N) via Bostan–Gaudry–Schost Baby-Step Giant-Step.
 */
static inline uint64_t zc_bb_linear_prod_bsgs_mod(
    uint64_t alpha,
    uint64_t beta,
    uint64_t N,
    uint64_t mod_p
) {
    uint64_t a = alpha % mod_p;
    uint64_t b = beta % mod_p;
    uint64_t c;
    uint64_t B = 0ULL;
    uint64_t inv_B;
    uint64_t *scratch = NULL;
    size_t scratch_bytes = 0u;
    uint64_t *y = NULL;
    uint64_t *tmp1 = NULL;
    uint64_t *tmp2 = NULL;
    uint64_t *tmp3 = NULL;
    uint64_t *ny = NULL;
    uint64_t *shift_scratch = NULL;
    size_t shift_scratch_u64 = 0u;
    uint64_t k = 1ULL;
    int msb = 0;
    int bit;
    uint64_t prod = 1ULL;
    uint64_t i;

    if (N == 0ULL) {
        return 1ULL;
    }
    if (a == 0ULL) {
        return zc_bb_pow_mod(b, N, mod_p);
    }

    /* Integer square root B = floor(sqrt(N)). */
    {
        uint64_t x = N;
        uint64_t r = 1ULL;
        while ((r + 1ULL) <= x / (r + 1ULL)) {
            uint64_t step = (x / r + r) >> 1u;
            if (step == r || step == r + 1ULL) {
                if ((r + 1ULL) <= x / (r + 1ULL)) {
                    ++r;
                }
                break;
            }
            r = step;
        }
        B = r;
        while (B * B > N) --B;
        while ((B + 1ULL) * (B + 1ULL) <= N) ++B;
    }

    if (B < 32ULL || B * B >= mod_p) {
        uint64_t direct = 1ULL;
        for (i = 0ULL; i < N; ++i) {
            uint64_t term = zc_bb_add_mod(zc_bb_mul_mod(a, i % mod_p, mod_p), b, mod_p);
            direct = zc_bb_mul_mod(direct, term, mod_p);
            if (direct == 0ULL) return 0ULL;
        }
        return direct;
    }

    c = zc_bb_mul_mod(b, zc_bb_inv_mod(a, mod_p), mod_p);
    inv_B = zc_bb_inv_mod(B % mod_p, mod_p);

    {
        size_t b_stride = (size_t)(B + 1ULL);
        shift_scratch_u64 = zc_bb_shift_evals_scratch_u64((size_t)B);
        if (b_stride > SIZE_MAX / 5u || shift_scratch_u64 == 0u ||
            5u * b_stride > SIZE_MAX - shift_scratch_u64 ||
            (5u * b_stride + shift_scratch_u64) > SIZE_MAX / sizeof(uint64_t)) {
            return 0ULL;
        }
        scratch_bytes = (5u * b_stride + shift_scratch_u64) * sizeof(uint64_t);
        scratch = (uint64_t *)zc_bb_vmem_alloc(scratch_bytes);
        if (!scratch) {
            return 0ULL;
        }
        y = scratch;
        tmp1 = y + b_stride;
        tmp2 = tmp1 + b_stride;
        tmp3 = tmp2 + b_stride;
        ny = tmp3 + b_stride;
        shift_scratch = ny + b_stride;
    }

    y[0] = c;
    y[1] = zc_bb_add_mod(B % mod_p, c, mod_p);

    while ((1ULL << (msb + 1)) <= B) {
        ++msb;
    }

    for (bit = msb - 1; bit >= 0; --bit) {
        uint64_t d1 = (k + 1ULL) % mod_p;
        uint64_t d2 = zc_bb_mul_mod(k % mod_p, inv_B, mod_p);
        uint64_t d3 = zc_bb_add_mod(d2, d1, mod_p);
        size_t ks = (size_t)k;
        size_t t;
        int ok = zc_bb_shift_evals_mod_buf(y, ks, d1, mod_p, tmp1, shift_scratch, shift_scratch_u64) &&
                 zc_bb_shift_evals_mod_buf(y, ks, d2, mod_p, tmp2, shift_scratch, shift_scratch_u64) &&
                 zc_bb_shift_evals_mod_buf(y, ks, d3, mod_p, tmp3, shift_scratch, shift_scratch_u64);
        if (!ok) {
            uint64_t direct = 1ULL;
            zc_bb_vmem_free(scratch, scratch_bytes);
            for (i = 0ULL; i < N; ++i) {
                uint64_t term = zc_bb_add_mod(zc_bb_mul_mod(a, i % mod_p, mod_p), b, mod_p);
                direct = zc_bb_mul_mod(direct, term, mod_p);
                if (direct == 0ULL) return 0ULL;
            }
            return direct;
        }
        for (t = 0u; t <= ks; ++t) {
            ny[t] = zc_bb_mul_mod(y[t], tmp2[t], mod_p);
        }
        for (t = 0u; t < ks; ++t) {
            ny[ks + 1u + t] = zc_bb_mul_mod(tmp1[t], tmp3[t], mod_p);
        }
        k <<= 1u;
        for (t = 0u; t <= (size_t)k; ++t) {
            y[t] = ny[t];
        }
        if (((B >> (unsigned)bit) & 1ULL) != 0ULL) {
            uint64_t last = 1ULL;
            for (t = 0u; t <= (size_t)k; ++t) {
                uint64_t f = zc_bb_add_mod(zc_bb_mul_mod((uint64_t)t, B % mod_p, mod_p),
                                           zc_bb_add_mod(k % mod_p, c, mod_p), mod_p);
                y[t] = zc_bb_mul_mod(y[t], f, mod_p);
            }
            for (t = 0u; t <= (size_t)k; ++t) {
                uint64_t f = zc_bb_add_mod(zc_bb_mul_mod((k + 1ULL) % mod_p, B % mod_p, mod_p),
                                           zc_bb_add_mod((uint64_t)t, c, mod_p), mod_p);
                last = zc_bb_mul_mod(last, f, mod_p);
            }
            ++k;
            y[k] = last;
        }
    }

    for (i = 0ULL; i < B; ++i) {
        prod = zc_bb_mul_mod(prod, y[i], mod_p);
    }
    for (i = B * B; i < N; ++i) {
        uint64_t term = zc_bb_add_mod(i % mod_p, c, mod_p);
        prod = zc_bb_mul_mod(prod, term, mod_p);
    }
    prod = zc_bb_mul_mod(prod, zc_bb_pow_mod(a, N, mod_p), mod_p);

    zc_bb_vmem_free(scratch, scratch_bytes);
    return prod;
}

static inline uint64_t zc_bb_linear_prod_bsgs_998(
    uint64_t alpha,
    uint64_t beta,
    uint64_t N
) {
    return zc_bb_linear_prod_bsgs_mod(alpha, beta, N, ZC_BB_PRIME_1);
}

static inline zc_bb_status_t zc_bb_discover_and_eval_holonomic_mod(
    zc_bb_fn_t fn,
    uint64_t mod_p,
    size_t holdout_k,
    uint64_t target_n,
    uint64_t *out_val,
    size_t *out_rank
) {
    uint64_t s[6u + ZC_BB_MAX_HOLDOUT + 2u];
    uint64_t sys[5][4];
    uint64_t coef[4];
    uint64_t q1, q0, p1, p0;
    size_t sample_n;
    size_t i;

    if (fn == NULL || out_val == NULL || mod_p < 3ULL || mod_p >= (1ULL << 31u)) {
        return ZC_BB_ERR_INVALID_ARG;
    }
    if (holdout_k > ZC_BB_MAX_HOLDOUT) {
        return ZC_BB_ERR_INVALID_ARG;
    }

    sample_n = 6u + holdout_k;
    for (i = 0u; i < sample_n; ++i) {
        s[i] = fn((uint64_t)i) % mod_p;
    }

    /* 5 equations from (q1*n + q0)*s[n+1] - (p1*n + p0)*s[n] = 0 (mod p). */
    for (i = 0u; i < 5u; ++i) {
        uint64_t n = (uint64_t)i;
        uint64_t ns1 = zc_bb_mul_mod(n, s[i + 1u], mod_p);
        uint64_t ns0 = zc_bb_mul_mod(n, s[i], mod_p);
        sys[i][0] = ns1;
        sys[i][1] = s[i + 1u];
        sys[i][2] = (ns0 == 0ULL) ? 0ULL : (mod_p - ns0);
        sys[i][3] = (s[i] == 0ULL) ? 0ULL : (mod_p - s[i]);
    }

    if (!zc_bb_nullspace4_mod(sys, 5u, mod_p, coef)) {
        return ZC_BB_ERR_NOT_LOW_RANK;
    }

    q1 = coef[0];
    q0 = coef[1];
    p1 = coef[2];
    p0 = coef[3];
    if ((q1 == 0ULL && q0 == 0ULL) || (p1 == 0ULL && p0 == 0ULL)) {
        return ZC_BB_ERR_NOT_LOW_RANK;
    }

    /* Strict holdout verification across all sampled transitions. */
    for (i = 0u; i + 1u < sample_n; ++i) {
        uint64_t qv = zc_bb_add_mod(zc_bb_mul_mod(q1, (uint64_t)i, mod_p), q0, mod_p);
        uint64_t pv = zc_bb_add_mod(zc_bb_mul_mod(p1, (uint64_t)i, mod_p), p0, mod_p);
        if (qv == 0ULL) {
            return ZC_BB_ERR_NOT_LOW_RANK;
        }
        if (zc_bb_mul_mod(qv, s[i + 1u], mod_p) != zc_bb_mul_mod(pv, s[i], mod_p)) {
            return ZC_BB_ERR_NOT_LOW_RANK;
        }
    }

    if (target_n < (uint64_t)sample_n) {
        *out_val = s[target_n];
    } else {
        uint64_t num = zc_bb_linear_prod_bsgs_mod(p1, p0, target_n, mod_p);
        uint64_t den = zc_bb_linear_prod_bsgs_mod(q1, q0, target_n, mod_p);
        if (den == 0ULL) {
            return ZC_BB_ERR_NOT_LOW_RANK;
        }
        *out_val = zc_bb_mul_mod(s[0], zc_bb_mul_mod(num, zc_bb_inv_mod(den, mod_p), mod_p), mod_p);
    }

    if (out_rank != NULL) {
        *out_rank = 1u;
    }
    return ZC_BB_OK;
}

/* -------------------------------------------------------------------------
 * Unified 3-Tier Auto-Accelerator Dispatcher
 *   Tier 1: C-finite / Koopman (Berlekamp–Massey + Kitamasa, O(r^2 log N))
 *   Tier 2: Nonlinear Projective Möbius–Riccati (2x2 Matrix Pow, O(log N))
 *   Tier 3: Holonomic / P-Recursive Order-1 (NTT Bostan–Gaudry–Schost, O(sqrt(N) log N))
 * ------------------------------------------------------------------------- */

static inline zc_bb_status_t zc_bb_auto_accelerate_mod(
    zc_bb_fn_t fn,
    uint64_t mod_p,
    size_t max_rank,
    size_t holdout_k,
    uint64_t target_n,
    uint64_t *out_val,
    size_t *out_rank,
    zc_bb_tier_t *out_tier
) {
    zc_bb_status_t st;

    st = zc_bb_discover_and_eval_mod(fn, mod_p, max_rank, holdout_k, target_n, out_val, out_rank);
    if (st == ZC_BB_OK) {
        if (out_tier != NULL) *out_tier = ZC_BB_TIER_CFINITE;
        return ZC_BB_OK;
    }

    st = zc_bb_discover_and_eval_mobius_mod(fn, mod_p, holdout_k, target_n, out_val, out_rank);
    if (st == ZC_BB_OK) {
        if (out_tier != NULL) *out_tier = ZC_BB_TIER_MOBIUS;
        return ZC_BB_OK;
    }

    st = zc_bb_discover_and_eval_holonomic_mod(fn, mod_p, holdout_k, target_n, out_val, out_rank);
    if (st == ZC_BB_OK) {
        if (out_tier != NULL) *out_tier = ZC_BB_TIER_HOLONOMIC;
        return ZC_BB_OK;
    }

    if (out_tier != NULL) *out_tier = ZC_BB_TIER_NONE;
    return ZC_BB_ERR_NOT_LOW_RANK;
}

static inline zc_bb_status_t zc_bb_auto_accelerate_report_mod(
    zc_bb_fn_t fn,
    uint64_t mod_p,
    size_t max_rank,
    size_t holdout_k,
    uint64_t target_n,
    zc_bb_report_t *out_report
) {
    zc_bb_status_t st;
    if (out_report == NULL) {
        return ZC_BB_ERR_INVALID_ARG;
    }
    out_report->status = ZC_BB_ERR_NOT_LOW_RANK;
    out_report->tier = ZC_BB_TIER_NONE;
    out_report->cert = ZC_BB_CERT_EMPIRICAL_ONLY;
    out_report->value = 0ULL;
    out_report->rank = 0u;
    out_report->samples_used = (uint64_t)(2u * max_rank + holdout_k);
    out_report->holdout_checked = holdout_k;

    st = zc_bb_auto_accelerate_mod(
        fn, mod_p, max_rank, holdout_k, target_n,
        &out_report->value, &out_report->rank, &out_report->tier
    );
    out_report->status = st;
    return st;
}

#ifdef __cplusplus
}
#endif

#endif /* ZC_BLACKBOX_ACCEL_H */
