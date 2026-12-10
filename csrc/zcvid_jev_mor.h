/*
 * zcvid_jev_mor.h — ZC Wave 4 Flagship 1:
 *   Jev-Style Calibrated System-1 Decisions + Mixture-of-Recursions (MoR) Zero-Malloc Engine
 *
 * Strictly ISO C11 header-only runtime:
 *   - ZERO dynamic heap allocation (0 malloc/calloc/realloc/free, 0 <stdlib.h>)
 *   - ZERO floating-point arithmetic (0 float/double, 0 <math.h>, 0 <float.h>)
 *   - ZERO POSIX-only headers, ZERO __int128, ZERO 0b binary literals, ZERO GNU extensions
 *   - Strict-aliasing-safe (no raw-pointer type-punning casts)
 *   - 100% bit-deterministic across Linux GCC/Clang, macOS ARM64, Windows MSVC/MinGW
 *   - Mathematical model checked in `lean4/ZcvidJevMorCert.lean` (14 theorems, Lean 4.36.0 Core);
 *     C11 implementation verified by tests & sanitizers.
 *
 * Components:
 *   1. Single-Pass Type-Safe Calibrated Decision Primitives (`ZcJevChoice`, `ZcJevNoul`,
 *      `ZcJevScore`, `ZcJevBox`) on exact Q16 scale (`ZC_JEV_Q16 = 65536`), zero autoregressive
 *      loop, zero JSON parsing.
 *   2. Exact Integer Strictly Proper Brier Score, Expected Calibration Error (`ZcJevEceEval`),
 *      and System-1 / System-2 Escalation Gate (`ZC_JEV_FAST_ACCEPT` / `ZC_JEV_ESCALATE_SYS2`).
 *   3. Zero-Malloc Mixture-of-Recursions (MoR) Engine (`ZcMorSharedBlock`, `ZcMorWorkspace`):
 *      - Shared quantized weights (`BITCOS` ternary sparse & `U4` 4-bit block-quantized) reused
 *        across recursion depths R in {1..4} (3x-4x hot weight reduction for L3/SLC residency).
 *      - Jev-calibrated per-token early-exit router (`NOUL` or `CHOICE` confidence gating).
 *      - 64-bit bitmask + portable popcount/ctz active-token compaction (only active tokens
 *        execute projections, causal attention, FFN, and KV writes at depth r > 1).
 *      - Depth-1 KV-sharing mode (`ZC_MOR_KV_SHARED_DEPTH1`) for exact R-fold KV compression.
 */

#ifndef ZCVID_JEV_MOR_H
#define ZCVID_JEV_MOR_H

#include <limits.h>
#include <stdalign.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <string.h>

#if !defined(ZC_JEV_FORCE_SWAR) && defined(_MSC_VER) && defined(_M_X64)
#  include <intrin.h>
#endif

#ifdef __cplusplus
extern "C" {
#endif

/* ============================================================================
 * Constants & Error Codes
 * ============================================================================ */

#define ZC_JEV_Q16                 65536u
#define ZC_JEV_Q16_HALF            32768u
#define ZC_JEV_MAX_CLASSES         64u
#define ZC_JEV_MAX_ECE_BINS        16u

#define ZC_MOR_MAX_DEPTH           4u
#define ZC_MOR_MAX_TOKENS          256u
#define ZC_MOR_MASK_WORDS          4u      /* 4 * 64 = 256 tokens */
#define ZC_MOR_MAX_DIM             256u
#define ZC_MOR_MAX_HIDDEN          512u
#define ZC_MOR_U4_GROUP_SIZE       32u
#define ZC_MOR_U4_NIBBLE_BYTES     16u     /* 32 nibbles / 2 */
#define ZC_MOR_ACT_CLAMP           524288  /* +/- 8.0 in Q16 -> zero int64 overflow */

#define ZC_JEV_OK                  0
#define ZC_JEV_ERR_ARG             (-1)
#define ZC_JEV_ERR_SUM             (-2)
#define ZC_JEV_ERR_RANGE           (-3)
#define ZC_JEV_ERR_BOUNDS          (-4)
#define ZC_JEV_ERR_CAPACITY        (-5)
#define ZC_JEV_ERR_DEPTH           (-6)

/* ============================================================================
 * Portable 64-bit Bitmask Helpers (Popcount & CTZ with SWAR Fallbacks)
 * ============================================================================ */

/* Branchless portable 64-bit SWAR population count (zero intrinsics). */
static inline uint32_t zc_jev_popcnt64_swar(uint64_t x) {
    x = x - ((x >> 1u) & UINT64_C(0x5555555555555555));
    x = (x & UINT64_C(0x3333333333333333)) + ((x >> 2u) & UINT64_C(0x3333333333333333));
    x = (x + (x >> 4u)) & UINT64_C(0x0F0F0F0F0F0F0F0F);
    return (uint32_t)((x * UINT64_C(0x0101010101010101)) >> 56u);
}

/* Portable hardware-accelerated 64-bit popcount with SWAR fallback. */
static inline uint32_t zc_jev_popcnt64(uint64_t x) {
#if !defined(ZC_JEV_FORCE_SWAR) && defined(_MSC_VER) && defined(_M_X64)
    return (uint32_t)__popcnt64(x);
#elif !defined(ZC_JEV_FORCE_SWAR) && (defined(__GNUC__) || defined(__clang__))
    return (uint32_t)__builtin_popcountll((unsigned long long)x);
#else
    return zc_jev_popcnt64_swar(x);
#endif
}

/* Portable 64-bit count-trailing-zeros for non-zero x (SWAR fallback via popcount). */
static inline uint32_t zc_jev_ctz64_swar(uint64_t x) {
    if (x == 0u) {
        return 64u;
    }
    /* (x & -x) isolates lowest set bit; subtracting 1 turns trailing zeros into 1s. */
    return zc_jev_popcnt64_swar((x & (UINT64_C(0) - x)) - UINT64_C(1));
}

static inline uint32_t zc_jev_ctz64(uint64_t x) {
    if (x == 0u) {
        return 64u;
    }
#if !defined(ZC_JEV_FORCE_SWAR) && defined(_MSC_VER) && defined(_M_X64)
    {
        unsigned long idx = 0ul;
        (void)_BitScanForward64(&idx, x);
        return (uint32_t)idx;
    }
#elif !defined(ZC_JEV_FORCE_SWAR) && (defined(__GNUC__) || defined(__clang__))
    return (uint32_t)__builtin_ctzll((unsigned long long)x);
#else
    return zc_jev_ctz64_swar(x);
#endif
}

/* Exact integer square root floor(sqrt(x)) for uint64_t (zero float). */
static inline uint32_t zc_jev_isqrt64(uint64_t x) {
    uint64_t res = 0u;
    uint64_t bit = UINT64_C(1) << 62u;
    while (bit > x) {
        bit >>= 2u;
    }
    while (bit != 0u) {
        if (x >= res + bit) {
            x -= res + bit;
            res = (res >> 1u) + bit;
        } else {
            res >>= 1u;
        }
        bit >>= 2u;
    }
    return (uint32_t)res;
}

static inline int32_t zc_jev_clamp_i32(int64_t v, int32_t lo, int32_t hi) {
    if (v < (int64_t)lo) {
        return lo;
    }
    if (v > (int64_t)hi) {
        return hi;
    }
    return (int32_t)v;
}

/* Exact Q16 monotone exp(-dx_q16) for dx_q16 >= 0, zero floats.
 * Maps dx -> y = dx / ln(2) ~= dx * 94548 / 65536, computes 2^(-y) via exact 17-entry LUT
 * for 2^(-i/16) with linear interpolation + right shift by integer part floor(y). */
static inline uint32_t zc_jev_exp_neg_q16(uint32_t dx_q16) {
    static const uint32_t k_pow2_neg_lut[17] = {
        65536u, 62757u, 60096u, 57548u,
        55109u, 52772u, 50535u, 48392u,
        46341u, 44376u, 42495u, 40693u,
        38968u, 37315u, 35733u, 34218u,
        32768u
    };
    uint64_t y_q16;
    uint64_t k_int;
    uint32_t frac;
    uint32_t seg;
    uint32_t rem;
    uint32_t v0;
    uint32_t v1;
    uint32_t interp;

    if (dx_q16 == 0u) {
        return ZC_JEV_Q16;
    }
    /* Cap dx at 16.0 (e^-16 < 1.2e-7 < 1/65536) to avoid uint64 overflow */
    if (dx_q16 >= (16u * ZC_JEV_Q16)) {
        return 0u;
    }
    y_q16 = ((uint64_t)dx_q16 * UINT64_C(94548)) >> 16u;
    k_int = y_q16 >> 16u;
    if (k_int >= 17u) {
        return 0u;
    }
    frac = (uint32_t)(y_q16 & UINT64_C(0xFFFF));
    seg = frac >> 12u;          /* 0..15 */
    rem = frac & 0xFFFu;        /* 0..4095 */
    v0 = k_pow2_neg_lut[seg];
    v1 = k_pow2_neg_lut[seg + 1u];
    interp = v0 - (uint32_t)(((uint64_t)(v0 - v1) * (uint64_t)rem) >> 12u);
    return interp >> (uint32_t)k_int;
}

/* Exact Q16 integer logistic sigmoid(logit_q16 / temp_q16) in [0, 65536].
 * Strictly satisfies sigmoid(-x) + sigmoid(x) == 65536 and sigmoid(0) == 32768. */
static inline int32_t zc_jev_sigmoid_q16(int32_t logit_q16, uint32_t temp_q16, uint32_t *out_p_q16) {
    uint64_t abs_logit;
    uint64_t scaled;
    uint32_t dx_q16;
    uint32_t e_neg;
    uint32_t p_pos;

    if (out_p_q16 == NULL || temp_q16 == 0u) {
        return ZC_JEV_ERR_ARG;
    }
    if (logit_q16 == 0) {
        *out_p_q16 = ZC_JEV_Q16_HALF;
        return ZC_JEV_OK;
    }
    abs_logit = (logit_q16 > 0)
        ? (uint64_t)logit_q16
        : (uint64_t)(-(int64_t)logit_q16);
    if (abs_logit > (UINT64_MAX / (uint64_t)ZC_JEV_Q16)) {
        dx_q16 = 16u * ZC_JEV_Q16;
    } else {
        scaled = (abs_logit * (uint64_t)ZC_JEV_Q16) / (uint64_t)temp_q16;
        dx_q16 = (scaled >= (uint64_t)(16u * ZC_JEV_Q16))
            ? (16u * ZC_JEV_Q16)
            : (uint32_t)scaled;
    }
    e_neg = zc_jev_exp_neg_q16(dx_q16);
    p_pos = (uint32_t)(((uint64_t)ZC_JEV_Q16 * (uint64_t)ZC_JEV_Q16) /
                       ((uint64_t)ZC_JEV_Q16 + (uint64_t)e_neg));
    if (p_pos > ZC_JEV_Q16) {
        p_pos = ZC_JEV_Q16;
    }
    *out_p_q16 = (logit_q16 > 0) ? p_pos : (ZC_JEV_Q16 - p_pos);
    return ZC_JEV_OK;
}

/* Single-pass exact integer softmax from signed Q16 logits -> exact Q16 probabilities
 * summing identically to ZC_JEV_Q16 (65536). Zero floats, zero malloc, deterministic. */
static inline int32_t zc_jev_logits_to_probs_q16(
    const int32_t *logits_q16,
    uint32_t       n,
    uint32_t       temp_q16,
    uint32_t      *out_probs_q16
) {
    uint32_t i;
    int32_t  max_logit;
    uint32_t argmax_idx;
    uint64_t sum_w;
    uint32_t sum_p;

    if (logits_q16 == NULL || out_probs_q16 == NULL || n == 0u || temp_q16 == 0u) {
        return ZC_JEV_ERR_ARG;
    }
    max_logit = logits_q16[0];
    argmax_idx = 0u;
    for (i = 1u; i < n; ++i) {
        if (logits_q16[i] > max_logit) {
            max_logit = logits_q16[i];
            argmax_idx = i;
        }
    }

    sum_w = 0u;
    for (i = 0u; i < n; ++i) {
        int64_t  diff = (int64_t)max_logit - (int64_t)logits_q16[i];
        uint64_t udiff = (diff > 0) ? (uint64_t)diff : 0u;
        uint32_t dx_q16;
        uint32_t w;
        if (udiff > (UINT64_MAX / (uint64_t)ZC_JEV_Q16)) {
            dx_q16 = 16u * ZC_JEV_Q16;
        } else {
            uint64_t scaled = (udiff * (uint64_t)ZC_JEV_Q16) / (uint64_t)temp_q16;
            dx_q16 = (scaled >= (uint64_t)(16u * ZC_JEV_Q16))
                ? (16u * ZC_JEV_Q16)
                : (uint32_t)scaled;
        }
        w = zc_jev_exp_neg_q16(dx_q16);
        out_probs_q16[i] = w;
        sum_w += (uint64_t)w;
    }

    if (sum_w == 0u) {
        for (i = 0u; i < n; ++i) {
            out_probs_q16[i] = 0u;
        }
        out_probs_q16[argmax_idx] = ZC_JEV_Q16;
        return ZC_JEV_OK;
    }

    sum_p = 0u;
    for (i = 0u; i < n; ++i) {
        uint32_t p = (uint32_t)(((uint64_t)out_probs_q16[i] * (uint64_t)ZC_JEV_Q16) / sum_w);
        out_probs_q16[i] = p;
        sum_p += p;
    }
    /* Distribute exact integer truncation remainder across eligible classes starting at
     * argmax_idx (+1 per class) so large uniform sets (n > 65536) never dump 100% on class 0. */
    if (sum_p < ZC_JEV_Q16) {
        uint32_t rem = ZC_JEV_Q16 - sum_p;
        for (i = 0u; i < n && rem > 0u; ++i) {
            uint32_t idx = (argmax_idx + i) % n;
            if (sum_p == 0u || out_probs_q16[idx] > 0u) {
                out_probs_q16[idx] += 1u;
                rem -= 1u;
            }
        }
        if (rem > 0u) {
            out_probs_q16[argmax_idx] += rem;
        }
    }
    return ZC_JEV_OK;
}

/* ============================================================================
 * Part 1: Single-Pass Type-Safe Calibrated Decision Primitives (`ZcJev*`)
 * ============================================================================ */

/* 1A. ZcJevChoice: n-way enum decision (n >= 2) with exact normalized confidence
 *     conf_q16 = ((uint64_t)n * p_max - 65536) / (n - 1) in [0, 65536].
 *     Certified by `ZcvidJevMorCert.jev_choice_conf_{bounds,uniform_zero,onehot_max,monotone}`. */
typedef struct ZcJevChoice {
    uint32_t selected;      /* argmax class index in [0, num_classes) */
    uint32_t num_classes;   /* n >= 2 */
    uint32_t p_max_q16;     /* max probability in [ceil(65536 / n), 65536] */
    uint32_t p_second_q16;  /* runner-up probability in [0, p_max_q16] */
    uint32_t margin_q16;    /* p_max_q16 - p_second_q16 in [0, 65536] */
    uint32_t conf_q16;      /* normalized confidence in [0, 65536] */
} ZcJevChoice;

static inline int32_t zc_jev_choice_from_probs(
    const uint32_t *probs_q16,
    uint32_t        n,
    ZcJevChoice    *out
) {
    uint32_t i;
    uint64_t sum_p = 0u;
    uint32_t best_idx = 0u;
    uint32_t p_max = 0u;
    uint32_t p_sec = 0u;
    uint64_t numer;

    if (probs_q16 == NULL || out == NULL || n < 2u || n > ZC_JEV_MAX_CLASSES) {
        return ZC_JEV_ERR_ARG;
    }
    for (i = 0u; i < n; ++i) {
        uint32_t p = probs_q16[i];
        if (p > ZC_JEV_Q16) {
            return ZC_JEV_ERR_RANGE;
        }
        sum_p += (uint64_t)p;
        if (i == 0u) {
            best_idx = 0u;
            p_max = p;
            p_sec = 0u;
        } else if (p > p_max) {
            p_sec = p_max;
            p_max = p;
            best_idx = i;
        } else if (p > p_sec) {
            p_sec = p;
        }
    }
    if (sum_p != (uint64_t)ZC_JEV_Q16) {
        return ZC_JEV_ERR_SUM;
    }
    /* By pigeonhole: n * p_max >= sum(probs) == 65536, so subtraction never underflows. */
    numer = (uint64_t)n * (uint64_t)p_max - (uint64_t)ZC_JEV_Q16;
    out->selected     = best_idx;
    out->num_classes  = n;
    out->p_max_q16    = p_max;
    out->p_second_q16 = p_sec;
    out->margin_q16   = p_max - p_sec;
    out->conf_q16     = (uint32_t)(numer / (uint64_t)(n - 1u));
    return ZC_JEV_OK;
}

static inline int32_t zc_jev_choice_from_logits(
    const int32_t *logits_q16,
    uint32_t       n,
    uint32_t       temp_q16,
    uint32_t      *scratch_probs_q16,
    ZcJevChoice   *out
) {
    int32_t rc;
    if (n < 2u || n > ZC_JEV_MAX_CLASSES || scratch_probs_q16 == NULL || out == NULL) {
        return ZC_JEV_ERR_ARG;
    }
    rc = zc_jev_logits_to_probs_q16(logits_q16, n, temp_q16, scratch_probs_q16);
    if (rc != ZC_JEV_OK) {
        return rc;
    }
    return zc_jev_choice_from_probs(scratch_probs_q16, n, out);
}

/* 1B. ZcJevNoul: calibrated binary probability decision in [0, 65536]
 *     + symmetric confidence |2 * p_q16 - 65536| in [0, 65536].
 *     Certified by `ZcvidJevMorCert.jev_noul_conf_{bounds_and_symmetry,extrema}`. */
typedef struct ZcJevNoul {
    uint32_t p_true_q16;    /* calibrated P(true) in [0, 65536] */
    uint32_t conf_q16;      /* |2 * p_true_q16 - 65536| in [0, 65536] */
    uint8_t  value;         /* 1 if p_true_q16 >= 32768 else 0 */
    uint8_t  reserved[3];
} ZcJevNoul;

static inline int32_t zc_jev_noul_from_prob(uint32_t p_true_q16, ZcJevNoul *out) {
    uint32_t two_p;
    if (out == NULL) {
        return ZC_JEV_ERR_ARG;
    }
    if (p_true_q16 > ZC_JEV_Q16) {
        return ZC_JEV_ERR_RANGE;
    }
    two_p = p_true_q16 * 2u;
    out->p_true_q16  = p_true_q16;
    out->conf_q16    = (two_p >= ZC_JEV_Q16) ? (two_p - ZC_JEV_Q16) : (ZC_JEV_Q16 - two_p);
    out->value       = (p_true_q16 >= ZC_JEV_Q16_HALF) ? 1u : 0u;
    out->reserved[0] = 0u;
    out->reserved[1] = 0u;
    out->reserved[2] = 0u;
    return ZC_JEV_OK;
}

static inline int32_t zc_jev_noul_from_logit(
    int32_t    logit_q16,
    uint32_t   temp_q16,
    ZcJevNoul *out
) {
    uint32_t p_q16 = 0u;
    int32_t  rc;
    if (out == NULL) {
        return ZC_JEV_ERR_ARG;
    }
    rc = zc_jev_sigmoid_q16(logit_q16, temp_q16, &p_q16);
    if (rc != ZC_JEV_OK) {
        return rc;
    }
    return zc_jev_noul_from_prob(p_q16, out);
}

/* 1C. ZcJevScore: ordinal K-level rubric decision (K in [2..64]) with exact integer
 *     Popoviciu ordinal dispersion penalty:
 *       dispersion_q16 = (4 * (Q * sum(k^2 * p_k) - (sum(k * p_k))^2)) / ((K - 1)^2 * Q)
 *       conf_q16       = 65536 - dispersion_q16
 *     Adjacent hesitation {j, j+1} incurs dispersion Q / (K-1)^2 << Q (extreme split {0, K-1}).
 *     Certified by `ZcvidJevMorCert.jev_score_{dispersion_bounds,adjacent_lt_extreme}`. */
typedef struct ZcJevScore {
    uint32_t level;           /* rounded expected ordinal level in [0, num_levels - 1] */
    uint32_t argmax_level;    /* modal level in [0, num_levels - 1] */
    uint32_t num_levels;      /* K in [2, 64] */
    uint32_t expected_q16;    /* E[k] in Q16: sum_k (k * p_k) in [0, (K - 1) * 65536] */
    uint32_t dispersion_q16;  /* normalized ordinal variance in [0, 65536] */
    uint32_t conf_q16;        /* 65536 - dispersion_q16 in [0, 65536] */
} ZcJevScore;

static inline int32_t zc_jev_score_from_probs(
    const uint32_t *probs_q16,
    uint32_t        num_levels,
    ZcJevScore     *out
) {
    uint32_t k;
    uint64_t sum_p = 0u;
    uint64_t sum_lin = 0u;
    uint64_t sum_sq = 0u;
    uint32_t best_k = 0u;
    uint32_t best_p = 0u;
    uint64_t q_sq_term;
    uint64_t lin_sq_term;
    uint64_t var_num;
    uint64_t km1;
    uint64_t denom;
    uint32_t disp;
    uint32_t rounded_lvl;

    if (probs_q16 == NULL || out == NULL || num_levels < 2u || num_levels > ZC_JEV_MAX_CLASSES) {
        return ZC_JEV_ERR_ARG;
    }
    for (k = 0u; k < num_levels; ++k) {
        uint32_t p = probs_q16[k];
        if (p > ZC_JEV_Q16) {
            return ZC_JEV_ERR_RANGE;
        }
        sum_p   += (uint64_t)p;
        sum_lin += (uint64_t)k * (uint64_t)p;
        sum_sq  += (uint64_t)k * (uint64_t)k * (uint64_t)p;
        if (k == 0u || p > best_p) {
            best_p = p;
            best_k = k;
        }
    }
    if (sum_p != (uint64_t)ZC_JEV_Q16) {
        return ZC_JEV_ERR_SUM;
    }

    q_sq_term   = (uint64_t)ZC_JEV_Q16 * sum_sq;
    lin_sq_term = sum_lin * sum_lin;
    /* Cauchy-Schwarz guarantees q_sq_term >= lin_sq_term (proved in ZcvidJevMorCert). */
    var_num = (q_sq_term >= lin_sq_term) ? (q_sq_term - lin_sq_term) : 0u;
    km1     = (uint64_t)(num_levels - 1u);
    denom   = km1 * km1 * (uint64_t)ZC_JEV_Q16;
    disp    = (uint32_t)((UINT64_C(4) * var_num) / denom);
    if (disp > ZC_JEV_Q16) {
        disp = ZC_JEV_Q16;
    }

    rounded_lvl = (uint32_t)((sum_lin + (uint64_t)ZC_JEV_Q16_HALF) / (uint64_t)ZC_JEV_Q16);
    if (rounded_lvl >= num_levels) {
        rounded_lvl = num_levels - 1u;
    }

    out->level          = rounded_lvl;
    out->argmax_level   = best_k;
    out->num_levels     = num_levels;
    out->expected_q16   = (uint32_t)sum_lin;
    out->dispersion_q16 = disp;
    out->conf_q16       = ZC_JEV_Q16 - disp;
    return ZC_JEV_OK;
}

static inline int32_t zc_jev_score_from_logits(
    const int32_t *logits_q16,
    uint32_t       num_levels,
    uint32_t       temp_q16,
    uint32_t      *scratch_probs_q16,
    ZcJevScore    *out
) {
    int32_t rc;
    if (num_levels < 2u || num_levels > ZC_JEV_MAX_CLASSES ||
        scratch_probs_q16 == NULL || out == NULL) {
        return ZC_JEV_ERR_ARG;
    }
    rc = zc_jev_logits_to_probs_q16(logits_q16, num_levels, temp_q16, scratch_probs_q16);
    if (rc != ZC_JEV_OK) {
        return rc;
    }
    return zc_jev_score_from_probs(scratch_probs_q16, num_levels, out);
}

/* 1D. ZcJevBox: calibrated spatial region decision `(x0, y0, x1, y1, conf_q16)`
 *     enforcing valid bounds invariant:
 *       0 <= x0 <= x1 <= 65536, 0 <= y0 <= y1 <= 65536, 0 <= conf_q16 <= 65536. */
typedef struct ZcJevBox {
    uint32_t x0_q16;
    uint32_t y0_q16;
    uint32_t x1_q16;
    uint32_t y1_q16;
    uint32_t conf_q16;
} ZcJevBox;

static inline bool zc_jev_box_is_valid(const ZcJevBox *b) {
    if (b == NULL) {
        return false;
    }
    return (b->x0_q16 <= b->x1_q16) &&
           (b->x1_q16 <= ZC_JEV_Q16) &&
           (b->y0_q16 <= b->y1_q16) &&
           (b->y1_q16 <= ZC_JEV_Q16) &&
           (b->conf_q16 <= ZC_JEV_Q16);
}

static inline int32_t zc_jev_box_init(
    uint32_t  x0_q16,
    uint32_t  y0_q16,
    uint32_t  x1_q16,
    uint32_t  y1_q16,
    uint32_t  conf_q16,
    ZcJevBox *out
) {
    if (out == NULL) {
        return ZC_JEV_ERR_ARG;
    }
    if (x0_q16 > x1_q16 || x1_q16 > ZC_JEV_Q16 ||
        y0_q16 > y1_q16 || y1_q16 > ZC_JEV_Q16 ||
        conf_q16 > ZC_JEV_Q16) {
        return ZC_JEV_ERR_BOUNDS;
    }
    out->x0_q16   = x0_q16;
    out->y0_q16   = y0_q16;
    out->x1_q16   = x1_q16;
    out->y1_q16   = y1_q16;
    out->conf_q16 = conf_q16;
    return ZC_JEV_OK;
}

/* Build calibrated spatial box from 4 marginal ordinal edge decisions (`ZcJevScore`),
 * mapping expected level [0, (K-1)*Q] -> [0, Q] and combining confidence via exact min. */
static inline int32_t zc_jev_box_from_edge_scores(
    const ZcJevScore *sx0,
    const ZcJevScore *sy0,
    const ZcJevScore *sx1,
    const ZcJevScore *sy1,
    ZcJevBox         *out
) {
    uint32_t x0, y0, x1, y1;
    uint32_t conf;
    if (sx0 == NULL || sy0 == NULL || sx1 == NULL || sy1 == NULL || out == NULL) {
        return ZC_JEV_ERR_ARG;
    }
    if (sx0->num_levels < 2u || sy0->num_levels < 2u ||
        sx1->num_levels < 2u || sy1->num_levels < 2u) {
        return ZC_JEV_ERR_ARG;
    }
    x0 = sx0->expected_q16 / (sx0->num_levels - 1u);
    y0 = sy0->expected_q16 / (sy0->num_levels - 1u);
    x1 = sx1->expected_q16 / (sx1->num_levels - 1u);
    y1 = sy1->expected_q16 / (sy1->num_levels - 1u);
    if (x0 > ZC_JEV_Q16) { x0 = ZC_JEV_Q16; }
    if (y0 > ZC_JEV_Q16) { y0 = ZC_JEV_Q16; }
    if (x1 > ZC_JEV_Q16) { x1 = ZC_JEV_Q16; }
    if (y1 > ZC_JEV_Q16) { y1 = ZC_JEV_Q16; }
    conf = sx0->conf_q16;
    if (sy0->conf_q16 < conf) { conf = sy0->conf_q16; }
    if (sx1->conf_q16 < conf) { conf = sx1->conf_q16; }
    if (sy1->conf_q16 < conf) { conf = sy1->conf_q16; }
    return zc_jev_box_init(x0, y0, x1, y1, conf, out);
}

/* Exact integer Intersection-over-Union in Q16 [0, 65536] (zero floats). */
static inline uint32_t zc_jev_box_iou_q16(const ZcJevBox *a, const ZcJevBox *b) {
    uint32_t ix0, iy0, ix1, iy1;
    uint64_t area_a, area_b, area_i, area_u;

    if (!zc_jev_box_is_valid(a) || !zc_jev_box_is_valid(b)) {
        return 0u;
    }
    area_a = (uint64_t)(a->x1_q16 - a->x0_q16) * (uint64_t)(a->y1_q16 - a->y0_q16);
    area_b = (uint64_t)(b->x1_q16 - b->x0_q16) * (uint64_t)(b->y1_q16 - b->y0_q16);
    ix0 = (a->x0_q16 > b->x0_q16) ? a->x0_q16 : b->x0_q16;
    iy0 = (a->y0_q16 > b->y0_q16) ? a->y0_q16 : b->y0_q16;
    ix1 = (a->x1_q16 < b->x1_q16) ? a->x1_q16 : b->x1_q16;
    iy1 = (a->y1_q16 < b->y1_q16) ? a->y1_q16 : b->y1_q16;
    if (ix1 <= ix0 || iy1 <= iy0) {
        return 0u;
    }
    area_i = (uint64_t)(ix1 - ix0) * (uint64_t)(iy1 - iy0);
    area_u = area_a + area_b - area_i;
    if (area_u == 0u) {
        return 0u;
    }
    return (uint32_t)((area_i * (uint64_t)ZC_JEV_Q16) / area_u);
}

/* ============================================================================
 * Part 2: Strictly Proper Brier Score, Exact ECE Evaluator & System-1/System-2 Gate
 * ============================================================================ */

/* Exact unrounded single-sample binary Brier numerator: (q - y*Q)^2 in [0, Q^2]. */
static inline uint64_t zc_jev_brier_binary_sq_err(uint32_t forecast_q16, uint8_t outcome) {
    uint64_t q = (forecast_q16 <= ZC_JEV_Q16) ? (uint64_t)forecast_q16 : (uint64_t)ZC_JEV_Q16;
    uint64_t diff = (outcome != 0u) ? ((uint64_t)ZC_JEV_Q16 - q) : q;
    return diff * diff;
}

/* Exact division-free expected binary Brier numerator (scaled by Q^3):
 *   E[Brier(p, q)] * Q^3 = p * (Q - q)^2 + (Q - p) * q^2.
 * Certified by `ZcvidJevMorCert.jev_brier_strictly_proper`:
 *   expected(p, q) - expected(p, p) == Q * (q - p)^2 > 0 for all q != p. */
static inline uint64_t zc_jev_brier_expected_num(uint32_t true_p_q16, uint32_t forecast_q16) {
    uint64_t p = (true_p_q16 <= ZC_JEV_Q16) ? (uint64_t)true_p_q16 : (uint64_t)ZC_JEV_Q16;
    uint64_t q = (forecast_q16 <= ZC_JEV_Q16) ? (uint64_t)forecast_q16 : (uint64_t)ZC_JEV_Q16;
    uint64_t q_inv = (uint64_t)ZC_JEV_Q16 - q;
    uint64_t p_inv = (uint64_t)ZC_JEV_Q16 - p;
    return p * q_inv * q_inv + p_inv * q * q;
}

/* Exact Q16 binary Brier score in [0, 65536] for one sample. */
static inline uint32_t zc_jev_brier_binary_q16(uint32_t forecast_q16, uint8_t outcome) {
    return (uint32_t)(zc_jev_brier_binary_sq_err(forecast_q16, outcome) / (uint64_t)ZC_JEV_Q16);
}

/* Exact multi-class Brier score in Q16 [0, 2*65536] (sum_i (p_i - 1_{i=target})^2). */
static inline int32_t zc_jev_brier_multiclass_q16(
    const uint32_t *probs_q16,
    uint32_t        n,
    uint32_t        target,
    uint32_t       *out_brier_q16
) {
    uint32_t i;
    uint64_t acc = 0u;
    if (probs_q16 == NULL || out_brier_q16 == NULL || n < 2u || target >= n) {
        return ZC_JEV_ERR_ARG;
    }
    for (i = 0u; i < n; ++i) {
        uint64_t p = (uint64_t)probs_q16[i];
        uint64_t diff;
        uint64_t sq;
        if (p > (uint64_t)ZC_JEV_Q16) {
            return ZC_JEV_ERR_RANGE;
        }
        diff = (i == target) ? ((uint64_t)ZC_JEV_Q16 - p) : p;
        sq = diff * diff;
        if (acc > UINT64_MAX - sq) {
            return ZC_JEV_ERR_RANGE;
        }
        acc += sq;
    }
    if ((acc / (uint64_t)ZC_JEV_Q16) > (uint64_t)UINT32_MAX) {
        return ZC_JEV_ERR_RANGE;
    }
    *out_brier_q16 = (uint32_t)(acc / (uint64_t)ZC_JEV_Q16);
    return ZC_JEV_OK;
}

/* Exact Zero-Malloc Expected Calibration Error (ECE) + Mean Brier Evaluator.
 * Certified by `ZcvidJevMorCert.jev_ece_bounds_and_zero_calibrated`:
 *   ECE_q16 = (1 / N) * sum_{b=0..B-1} |sum_conf_q16[b] - 65536 * sum_correct[b]| in [0, 65536]. */
typedef struct ZcJevEceEval {
    uint32_t num_bins;
    uint32_t total_count;
    uint32_t bin_count[ZC_JEV_MAX_ECE_BINS];
    uint64_t bin_sum_conf_q16[ZC_JEV_MAX_ECE_BINS];
    uint64_t bin_sum_correct[ZC_JEV_MAX_ECE_BINS];
    uint64_t sum_brier_sq_err; /* exact unrounded sum of (p - y*Q)^2 */
} ZcJevEceEval;

static inline int32_t zc_jev_ece_init(ZcJevEceEval *ev, uint32_t num_bins) {
    if (ev == NULL || num_bins == 0u || num_bins > ZC_JEV_MAX_ECE_BINS) {
        return ZC_JEV_ERR_ARG;
    }
    memset(ev, 0, sizeof(*ev));
    ev->num_bins = num_bins;
    return ZC_JEV_OK;
}

static inline int32_t zc_jev_ece_add(ZcJevEceEval *ev, uint32_t conf_q16, uint8_t correct) {
    uint32_t bin;
    uint8_t  y = (correct != 0u) ? 1u : 0u;
    if (ev == NULL || ev->num_bins == 0u || ev->num_bins > ZC_JEV_MAX_ECE_BINS) {
        return ZC_JEV_ERR_ARG;
    }
    if (conf_q16 > ZC_JEV_Q16) {
        return ZC_JEV_ERR_RANGE;
    }
    bin = (uint32_t)(((uint64_t)conf_q16 * (uint64_t)ev->num_bins) / ((uint64_t)ZC_JEV_Q16 + UINT64_C(1)));
    if (bin >= ev->num_bins) {
        bin = ev->num_bins - 1u;
    }
    ev->total_count += 1u;
    ev->bin_count[bin] += 1u;
    ev->bin_sum_conf_q16[bin] += (uint64_t)conf_q16;
    ev->bin_sum_correct[bin] += (uint64_t)y;
    ev->sum_brier_sq_err += zc_jev_brier_binary_sq_err(conf_q16, y);
    return ZC_JEV_OK;
}

static inline uint32_t zc_jev_ece_compute_q16(const ZcJevEceEval *ev) {
    uint32_t b;
    uint64_t gap_sum = 0u;
    if (ev == NULL || ev->total_count == 0u ||
        ev->num_bins == 0u || ev->num_bins > ZC_JEV_MAX_ECE_BINS) {
        return 0u;
    }
    for (b = 0u; b < ev->num_bins; ++b) {
        uint64_t sc = ev->bin_sum_conf_q16[b];
        uint64_t sa = (uint64_t)ZC_JEV_Q16 * ev->bin_sum_correct[b];
        gap_sum += (sc >= sa) ? (sc - sa) : (sa - sc);
    }
    return (uint32_t)(gap_sum / (uint64_t)ev->total_count);
}

static inline uint32_t zc_jev_ece_mean_brier_q16(const ZcJevEceEval *ev) {
    if (ev == NULL || ev->total_count == 0u ||
        ev->num_bins == 0u || ev->num_bins > ZC_JEV_MAX_ECE_BINS) {
        return 0u;
    }
    return (uint32_t)((ev->sum_brier_sq_err / (uint64_t)ZC_JEV_Q16) / (uint64_t)ev->total_count);
}

/* System-1 / System-2 Escalation Gate.
 * Certified by `ZcvidJevMorCert.jev_gate_monotonicity`. */
typedef enum ZcJevGateAction {
    ZC_JEV_FAST_ACCEPT   = 0u,
    ZC_JEV_ESCALATE_SYS2 = 1u
} ZcJevGateAction;

static inline ZcJevGateAction zc_jev_gate_eval(uint32_t conf_q16, uint32_t thresh_q16) {
    return (conf_q16 >= thresh_q16) ? ZC_JEV_FAST_ACCEPT : ZC_JEV_ESCALATE_SYS2;
}

static inline ZcJevGateAction zc_jev_gate_choice(const ZcJevChoice *c, uint32_t thresh_q16) {
    if (c == NULL) {
        return ZC_JEV_ESCALATE_SYS2;
    }
    return zc_jev_gate_eval(c->conf_q16, thresh_q16);
}

static inline ZcJevGateAction zc_jev_gate_noul(const ZcJevNoul *n, uint32_t thresh_q16) {
    if (n == NULL) {
        return ZC_JEV_ESCALATE_SYS2;
    }
    return zc_jev_gate_eval(n->conf_q16, thresh_q16);
}

static inline ZcJevGateAction zc_jev_gate_score(const ZcJevScore *s, uint32_t thresh_q16) {
    if (s == NULL) {
        return ZC_JEV_ESCALATE_SYS2;
    }
    return zc_jev_gate_eval(s->conf_q16, thresh_q16);
}

static inline ZcJevGateAction zc_jev_gate_box(const ZcJevBox *b, uint32_t thresh_q16) {
    if (!zc_jev_box_is_valid(b)) {
        return ZC_JEV_ESCALATE_SYS2;
    }
    return zc_jev_gate_eval(b->conf_q16, thresh_q16);
}

typedef struct ZcJevGateStats {
    uint32_t total;
    uint32_t fast_accept;
    uint32_t fast_accept_correct;
    uint32_t escalate_sys2;
    uint32_t escalate_sys2_would_be_correct;
} ZcJevGateStats;

static inline void zc_jev_gate_stats_init(ZcJevGateStats *st) {
    if (st != NULL) {
        memset(st, 0, sizeof(*st));
    }
}

static inline ZcJevGateAction zc_jev_gate_stats_record(
    ZcJevGateStats *st,
    uint32_t        conf_q16,
    uint32_t        thresh_q16,
    uint8_t         sys1_correct
) {
    ZcJevGateAction act = zc_jev_gate_eval(conf_q16, thresh_q16);
    if (st != NULL) {
        st->total += 1u;
        if (act == ZC_JEV_FAST_ACCEPT) {
            st->fast_accept += 1u;
            if (sys1_correct != 0u) {
                st->fast_accept_correct += 1u;
            }
        } else {
            st->escalate_sys2 += 1u;
            if (sys1_correct != 0u) {
                st->escalate_sys2_would_be_correct += 1u;
            }
        }
    }
    return act;
}

static inline uint32_t zc_jev_gate_selective_acc_q16(const ZcJevGateStats *st) {
    if (st == NULL || st->fast_accept == 0u) {
        return 0u;
    }
    return (uint32_t)(((uint64_t)st->fast_accept_correct * (uint64_t)ZC_JEV_Q16) /
                      (uint64_t)st->fast_accept);
}

/* ============================================================================
 * Part 3: Quantized Shared Weights (`BITCOS` Sparse Ternary & `U4` Block-32)
 *         100% Exact Integer Q16 Arithmetic, Zero Malloc, Zero Floats
 * ============================================================================ */

typedef enum ZcMorWeightMode {
    ZC_MOR_WEIGHT_BITCOS = 0u,
    ZC_MOR_WEIGHT_U4     = 1u
} ZcMorWeightMode;

typedef enum ZcMorRouterMode {
    ZC_MOR_ROUTER_NOUL   = 0u,
    ZC_MOR_ROUTER_CHOICE = 1u
} ZcMorRouterMode;

typedef enum ZcMorKvMode {
    ZC_MOR_KV_PER_DEPTH     = 0u,
    ZC_MOR_KV_SHARED_DEPTH1 = 1u
} ZcMorKvMode;

/* 3A. BITCOS Sparse Ternary Weight Matrix (exact Q16 per-row scale):
 *     For each row r:
 *       - `presence` has ceil(cols / 8) bytes: bit c = 1 iff w[r, c] != 0
 *       - `signs`    has ceil(nnz / 8) bytes:  bit k = 1 iff k-th non-zero is -1, 0 iff +1
 *     Inner dot product uses ZERO integer multiplications (add/sub only)! */
typedef struct ZcMorBitcosMatrix {
    uint32_t        rows;
    uint32_t        cols;
    uint32_t        pres_row_bytes; /* (cols + 7) / 8 */
    uint32_t        total_sign_bytes;
    const uint8_t  *presence;       /* rows * pres_row_bytes */
    const uint8_t  *signs;          /* packed row sign bitstreams */
    const uint32_t *row_sign_off;   /* rows entries: byte offset into `signs` */
    const uint32_t *row_nnz;        /* rows entries */
    const int32_t  *row_scale_q16;  /* rows entries */
} ZcMorBitcosMatrix;

static inline uint32_t zc_mor_bitcos_pres_row_bytes(uint32_t cols) {
    return (cols + 7u) / 8u;
}

static inline size_t zc_mor_bitcos_weight_bytes(const ZcMorBitcosMatrix *m) {
    if (m == NULL) {
        return 0u;
    }
    /* Hot quantized payload: presence bitmaps + sign bitstreams + per-row Q16 scales */
    return (size_t)m->rows * (size_t)m->pres_row_bytes +
           (size_t)m->total_sign_bytes +
           (size_t)m->rows * sizeof(int32_t);
}

/* Pack dense ternary matrix `trits[rows * cols]` with entries in {-1, 0, +1} into BITCOS. */
static inline int32_t zc_mor_bitcos_pack(
    const int8_t      *trits,
    const int32_t     *row_scales_q16,
    uint32_t           rows,
    uint32_t           cols,
    uint8_t           *presence_buf,
    size_t             presence_cap,
    uint8_t           *signs_buf,
    size_t             signs_cap,
    uint32_t          *row_sign_off_buf,
    uint32_t          *row_nnz_buf,
    int32_t           *row_scale_buf,
    ZcMorBitcosMatrix *out
) {
    uint32_t pres_rb;
    size_t   need_pres;
    uint32_t sign_cursor = 0u;
    uint32_t r;

    if (trits == NULL || row_scales_q16 == NULL || presence_buf == NULL ||
        signs_buf == NULL || row_sign_off_buf == NULL || row_nnz_buf == NULL ||
        row_scale_buf == NULL || out == NULL || rows == 0u || cols == 0u) {
        return ZC_JEV_ERR_ARG;
    }
    pres_rb = zc_mor_bitcos_pres_row_bytes(cols);
    need_pres = (size_t)rows * (size_t)pres_rb;
    if (presence_cap < need_pres) {
        return ZC_JEV_ERR_CAPACITY;
    }
    memset(presence_buf, 0, need_pres);

    for (r = 0u; r < rows; ++r) {
        uint32_t c;
        uint32_t nnz = 0u;
        uint8_t *prow = presence_buf + (size_t)r * (size_t)pres_rb;
        uint32_t row_sign_bytes;
        const int8_t *trow = trits + (size_t)r * (size_t)cols;

        for (c = 0u; c < cols; ++c) {
            if (trow[c] != 0) {
                prow[c >> 3u] |= (uint8_t)(1u << (c & 7u));
                nnz += 1u;
            }
        }
        row_sign_bytes = (nnz + 7u) / 8u;
        if ((size_t)sign_cursor + (size_t)row_sign_bytes > signs_cap) {
            return ZC_JEV_ERR_CAPACITY;
        }
        if (row_sign_bytes > 0u) {
            memset(signs_buf + sign_cursor, 0, row_sign_bytes);
        }
        row_sign_off_buf[r] = sign_cursor;
        row_nnz_buf[r]      = nnz;
        row_scale_buf[r]    = row_scales_q16[r];

        {
            uint32_t nz_idx = 0u;
            uint8_t *srow = signs_buf + sign_cursor;
            for (c = 0u; c < cols; ++c) {
                if (trow[c] != 0) {
                    if (trow[c] < 0) {
                        srow[nz_idx >> 3u] |= (uint8_t)(1u << (nz_idx & 7u));
                    }
                    nz_idx += 1u;
                }
            }
        }
        sign_cursor += row_sign_bytes;
    }

    out->rows             = rows;
    out->cols             = cols;
    out->pres_row_bytes   = pres_rb;
    out->total_sign_bytes = sign_cursor;
    out->presence         = presence_buf;
    out->signs            = signs_buf;
    out->row_sign_off     = row_sign_off_buf;
    out->row_nnz          = row_nnz_buf;
    out->row_scale_q16    = row_scale_buf;
    return ZC_JEV_OK;
}

/* Overflow-safe saturating (acc * scale_q16) / 65536 without int64 overflow UB. */
static inline int64_t zc_jev_mul_div_q16_sat(int64_t acc, int32_t scale_q16) {
    if (acc == 0 || scale_q16 == 0) {
        return 0;
    }
    int64_t q = acc / (int64_t)ZC_JEV_Q16;
    int64_t r = acc % (int64_t)ZC_JEV_Q16;
    int64_t sc = (int64_t)scale_q16;
    int64_t hi;
    uint64_t aq = (q < 0) ? (UINT64_C(0) - (uint64_t)q) : (uint64_t)q;
    uint64_t asc = (sc < 0) ? (UINT64_C(0) - (uint64_t)sc) : (uint64_t)sc;
    if (aq != 0u && asc > ((uint64_t)INT64_MAX / 2u) / aq) {
        return ((q < 0) != (sc < 0)) ? -(int64_t)ZC_MOR_ACT_CLAMP : (int64_t)ZC_MOR_ACT_CLAMP;
    }
    hi = q * sc;
    /* |r| < 65536, |sc| <= 2^31 => |r * sc| < 2^47, never overflows int64_t */
    int64_t lo = (r * sc) / (int64_t)ZC_JEV_Q16;
    if ((lo > 0 && hi > INT64_MAX - lo) || (lo < 0 && hi < INT64_MIN - lo)) {
        return (lo > 0) ? INT64_MAX : INT64_MIN;
    }
    return hi + lo;
}

static inline int64_t zc_jev_sat_add_i64(int64_t a, int64_t b) {
    if (b > 0 && a > INT64_MAX - b) {
        return INT64_MAX;
    }
    if (b < 0 && a < INT64_MIN - b) {
        return INT64_MIN;
    }
    return a + b;
}

/* Exact Q16 BITCOS matrix-vector product (add/sub only in inner loop, 0 mul per weight). */
static inline void zc_mor_bitcos_matvec_q16(
    const ZcMorBitcosMatrix *m,
    const int32_t           *x_q16,
    int32_t                 *y_q16
) {
    uint32_t r;
    if (m == NULL || x_q16 == NULL || y_q16 == NULL || m->presence == NULL ||
        m->signs == NULL || m->row_sign_off == NULL || m->row_scale_q16 == NULL) {
        return;
    }
    for (r = 0u; r < m->rows; ++r) {
        const uint8_t *prow = m->presence + (size_t)r * (size_t)m->pres_row_bytes;
        uint32_t sign_base = m->row_sign_off[r];
        uint32_t nz_idx = 0u;
        uint32_t b;
        int64_t  acc = 0;

        for (b = 0u; b < m->pres_row_bytes; ++b) {
            uint32_t pbyte = (uint32_t)prow[b];
            uint32_t base_c = b << 3u;
            while (pbyte != 0u) {
                /* Lowest set bit index within byte */
                uint32_t lsb = pbyte & (0u - pbyte);
                uint32_t bit = zc_jev_ctz64((uint64_t)lsb);
                uint32_t c = base_c + bit;
                if (c < m->cols) {
                    uint32_t sbyte = nz_idx >> 3u;
                    uint32_t neg = 0u;
                    if (sign_base <= m->total_sign_bytes &&
                        sbyte < (m->total_sign_bytes - sign_base)) {
                        neg = ((uint32_t)m->signs[sign_base + sbyte] >> (nz_idx & 7u)) & 1u;
                    }
                    if (neg != 0u) {
                        acc = zc_jev_sat_add_i64(acc, -(int64_t)x_q16[c]);
                    } else {
                        acc = zc_jev_sat_add_i64(acc, (int64_t)x_q16[c]);
                    }
                    nz_idx += 1u;
                }
                pbyte &= (pbyte - 1u);
            }
        }
        acc = zc_jev_mul_div_q16_sat(acc, m->row_scale_q16[r]);
        y_q16[r] = zc_jev_clamp_i32(acc, -ZC_MOR_ACT_CLAMP, ZC_MOR_ACT_CLAMP);
    }
}

/* 3B. U4 4-Bit Block-32 Quantized Weight Matrix (exact Q16 group scales & integer zero):
 *     Each 32-element group stores 16 bytes of packed 4-bit nibbles q in [0..15],
 *     plus `scale_q16` and `zero_q4` (typically 8 for symmetric [-8..+7]).
 *     Dequantized weight = (q - zero_q4) * scale_q16. */
typedef struct ZcMorU4Matrix {
    uint32_t       rows;
    uint32_t       cols;
    uint32_t       groups_per_row; /* (cols + 31) / 32 */
    const uint8_t *nibbles;        /* rows * groups_per_row * 16 */
    const int32_t *scales_q16;     /* rows * groups_per_row */
    const int8_t  *zeros_q4;       /* rows * groups_per_row */
} ZcMorU4Matrix;

static inline uint32_t zc_mor_u4_groups(uint32_t cols) {
    return (cols + ZC_MOR_U4_GROUP_SIZE - 1u) / ZC_MOR_U4_GROUP_SIZE;
}

static inline size_t zc_mor_u4_weight_bytes(const ZcMorU4Matrix *m) {
    size_t total_g;
    if (m == NULL) {
        return 0u;
    }
    total_g = (size_t)m->rows * (size_t)m->groups_per_row;
    /* 16B nibbles + 4B scale_q16 + 1B zero_q4 = 21B per 32 weights (~5.25 b/weight) */
    return total_g * ((size_t)ZC_MOR_U4_NIBBLE_BYTES + sizeof(int32_t) + sizeof(int8_t));
}

/* Pack signed int8 weights in [-8..+7] (centered at zero_q4 = 8) into U4 block-32 matrix. */
static inline int32_t zc_mor_u4_pack_sym(
    const int8_t  *w_i8,
    const int32_t *group_scales_q16,
    uint32_t       rows,
    uint32_t       cols,
    uint8_t       *nibbles_buf,
    size_t         nibbles_cap,
    int32_t       *scales_buf,
    size_t         scales_cap,
    int8_t        *zeros_buf,
    size_t         zeros_cap,
    ZcMorU4Matrix *out
) {
    uint32_t gpr;
    size_t   total_g;
    uint32_t r;

    if (w_i8 == NULL || group_scales_q16 == NULL || nibbles_buf == NULL ||
        scales_buf == NULL || zeros_buf == NULL || out == NULL ||
        rows == 0u || cols == 0u) {
        return ZC_JEV_ERR_ARG;
    }
    gpr = zc_mor_u4_groups(cols);
    total_g = (size_t)rows * (size_t)gpr;
    if (nibbles_cap < total_g * (size_t)ZC_MOR_U4_NIBBLE_BYTES ||
        scales_cap < total_g || zeros_cap < total_g) {
        return ZC_JEV_ERR_CAPACITY;
    }
    memset(nibbles_buf, 0, total_g * (size_t)ZC_MOR_U4_NIBBLE_BYTES);

    for (r = 0u; r < rows; ++r) {
        uint32_t g;
        for (g = 0u; g < gpr; ++g) {
            size_t   gidx = (size_t)r * (size_t)gpr + (size_t)g;
            uint8_t *nb = nibbles_buf + gidx * (size_t)ZC_MOR_U4_NIBBLE_BYTES;
            uint32_t k;
            scales_buf[gidx] = group_scales_q16[gidx];
            zeros_buf[gidx]  = 8;
            for (k = 0u; k < ZC_MOR_U4_GROUP_SIZE; ++k) {
                uint32_t c = g * ZC_MOR_U4_GROUP_SIZE + k;
                int32_t  wv = (c < cols) ? (int32_t)w_i8[(size_t)r * (size_t)cols + (size_t)c] : 0;
                uint32_t q4;
                if (wv < -8) { wv = -8; }
                if (wv > 7)  { wv = 7; }
                q4 = (uint32_t)(wv + 8);
                if ((k & 1u) == 0u) {
                    nb[k >> 1u] = (uint8_t)(q4 & 0x0Fu);
                } else {
                    nb[k >> 1u] |= (uint8_t)((q4 & 0x0Fu) << 4u);
                }
            }
        }
    }

    out->rows           = rows;
    out->cols           = cols;
    out->groups_per_row = gpr;
    out->nibbles        = nibbles_buf;
    out->scales_q16     = scales_buf;
    out->zeros_q4       = zeros_buf;
    return ZC_JEV_OK;
}

static inline void zc_mor_u4_matvec_q16(
    const ZcMorU4Matrix *m,
    const int32_t       *x_q16,
    int32_t             *y_q16
) {
    uint32_t r;
    if (m == NULL || x_q16 == NULL || y_q16 == NULL ||
        m->nibbles == NULL || m->scales_q16 == NULL || m->zeros_q4 == NULL) {
        return;
    }
    for (r = 0u; r < m->rows; ++r) {
        uint32_t g;
        int64_t  row_acc = 0;
        for (g = 0u; g < m->groups_per_row; ++g) {
            size_t         gidx = (size_t)r * (size_t)m->groups_per_row + (size_t)g;
            const uint8_t *nb = m->nibbles + gidx * (size_t)ZC_MOR_U4_NIBBLE_BYTES;
            int32_t        z4 = (int32_t)m->zeros_q4[gidx];
            int32_t        sc = m->scales_q16[gidx];
            uint32_t       base_c = g * ZC_MOR_U4_GROUP_SIZE;
            uint32_t       pair;
            int64_t        grp_acc = 0;

            for (pair = 0u; pair < ZC_MOR_U4_NIBBLE_BYTES; ++pair) {
                uint32_t packed = (uint32_t)nb[pair];
                uint32_t c0 = base_c + (pair << 1u);
                uint32_t c1 = c0 + 1u;
                int32_t  q0 = (int32_t)(packed & 0x0Fu) - z4;
                int32_t  q1 = (int32_t)((packed >> 4u) & 0x0Fu) - z4;
                if (c0 < m->cols) {
                    grp_acc = zc_jev_sat_add_i64(grp_acc, (int64_t)q0 * (int64_t)x_q16[c0]);
                }
                if (c1 < m->cols) {
                    grp_acc = zc_jev_sat_add_i64(grp_acc, (int64_t)q1 * (int64_t)x_q16[c1]);
                }
            }
            row_acc = zc_jev_sat_add_i64(row_acc, zc_jev_mul_div_q16_sat(grp_acc, sc));
        }
        y_q16[r] = zc_jev_clamp_i32(row_acc, -ZC_MOR_ACT_CLAMP, ZC_MOR_ACT_CLAMP);
    }
}

typedef struct ZcMorLinear {
    ZcMorWeightMode   mode;
    ZcMorBitcosMatrix bitcos;
    ZcMorU4Matrix     u4;
} ZcMorLinear;

static inline size_t zc_mor_linear_weight_bytes(const ZcMorLinear *lin) {
    if (lin == NULL) {
        return 0u;
    }
    return (lin->mode == ZC_MOR_WEIGHT_BITCOS)
        ? zc_mor_bitcos_weight_bytes(&lin->bitcos)
        : zc_mor_u4_weight_bytes(&lin->u4);
}

static inline uint32_t zc_mor_linear_rows(const ZcMorLinear *lin) {
    return (lin->mode == ZC_MOR_WEIGHT_BITCOS) ? lin->bitcos.rows : lin->u4.rows;
}

static inline uint32_t zc_mor_linear_cols(const ZcMorLinear *lin) {
    return (lin->mode == ZC_MOR_WEIGHT_BITCOS) ? lin->bitcos.cols : lin->u4.cols;
}

static inline void zc_mor_linear_matvec_q16(
    const ZcMorLinear *lin,
    const int32_t     *x_q16,
    int32_t           *y_q16
) {
    if (lin->mode == ZC_MOR_WEIGHT_BITCOS) {
        zc_mor_bitcos_matvec_q16(&lin->bitcos, x_q16, y_q16);
    } else {
        zc_mor_u4_matvec_q16(&lin->u4, x_q16, y_q16);
    }
}

/* ============================================================================
 * Part 4: Zero-Malloc Active-Token Bitmask Compaction & MoR Engine
 * ============================================================================ */

/* Initialize bitmask with bits [0 .. seq_len - 1] set to 1. */
static inline void zc_mor_mask_init_all(uint64_t mask[ZC_MOR_MASK_WORDS], uint32_t seq_len) {
    uint32_t w;
    for (w = 0u; w < ZC_MOR_MASK_WORDS; ++w) {
        uint32_t base = w * 64u;
        if (base >= seq_len) {
            mask[w] = UINT64_C(0);
        } else if (seq_len - base >= 64u) {
            mask[w] = ~UINT64_C(0);
        } else {
            mask[w] = (UINT64_C(1) << (seq_len - base)) - UINT64_C(1);
        }
    }
}

static inline void zc_mor_mask_clear_bit(uint64_t mask[ZC_MOR_MASK_WORDS], uint32_t idx) {
    uint32_t w = idx >> 6u;
    if (mask == NULL || w >= ZC_MOR_MASK_WORDS) {
        return;
    }
    mask[w] &= ~(UINT64_C(1) << (idx & 63u));
}

static inline bool zc_mor_mask_test_bit(const uint64_t mask[ZC_MOR_MASK_WORDS], uint32_t idx) {
    uint32_t w = idx >> 6u;
    if (mask == NULL || w >= ZC_MOR_MASK_WORDS) {
        return false;
    }
    return ((mask[w] >> (idx & 63u)) & UINT64_C(1)) != UINT64_C(0);
}

static inline uint32_t zc_mor_mask_popcnt(const uint64_t mask[ZC_MOR_MASK_WORDS]) {
    uint32_t total = 0u;
    uint32_t w;
    for (w = 0u; w < ZC_MOR_MASK_WORDS; ++w) {
        total += zc_jev_popcnt64(mask[w]);
    }
    return total;
}

/* Zero-malloc bitmask compaction: extracts set token indices in ascending order in O(active). */
static inline uint32_t zc_mor_compact_active_indices(
    const uint64_t mask[ZC_MOR_MASK_WORDS],
    uint32_t       seq_len,
    uint32_t      *out_indices
) {
    uint32_t count = 0u;
    uint32_t w;
    for (w = 0u; w < ZC_MOR_MASK_WORDS; ++w) {
        uint64_t bits = mask[w];
        uint32_t base = w * 64u;
        while (bits != UINT64_C(0)) {
            uint32_t bit = zc_jev_ctz64(bits);
            uint32_t tok = base + bit;
            if (tok < seq_len) {
                out_indices[count] = tok;
                count += 1u;
            }
            bits &= (bits - UINT64_C(1));
        }
    }
    return count;
}

/* Shared-weight Mixture-of-Recursions block reused across depths r = 1 .. max_depth (1..4). */
typedef struct ZcMorSharedBlock {
    uint32_t        dim;
    uint32_t        hidden_dim;
    uint32_t        max_depth;          /* R in {1, 2, 3, 4} */
    ZcMorWeightMode weight_mode;
    ZcMorRouterMode router_mode;
    uint32_t        router_num_classes; /* used when router_mode == ZC_MOR_ROUTER_CHOICE (2..64) */
    uint32_t        router_temp_q16;    /* temperature for Jev router calibration (default 65536) */
    uint32_t        exit_thresh_q16;    /* early-exit confidence threshold in [0..65536]; >65536 disables exit */

    /* ONE shared set of quantized Transformer weights reused across all R recursion depths */
    ZcMorLinear     w_q;                /* dim x dim */
    ZcMorLinear     w_k;                /* dim x dim */
    ZcMorLinear     w_v;                /* dim x dim */
    ZcMorLinear     w_o;                /* dim x dim */
    ZcMorLinear     w_ffn_up;           /* hidden_dim x dim */
    ZcMorLinear     w_ffn_down;         /* dim x hidden_dim */

    /* Lightweight per-depth residual bias `depth_emb_q16[r * dim + d]` (optional, may be NULL) */
    const int32_t  *depth_emb_q16;

    /* Lightweight Jev early-exit router head:
     *   - NOUL mode:   `router_w_q16[dim]`, `router_b_q16[1]`
     *   - CHOICE mode: `router_w_q16[router_num_classes * dim]`, `router_b_q16[router_num_classes]` */
    const int32_t  *router_w_q16;
    const int32_t  *router_b_q16;
} ZcMorSharedBlock;

static inline size_t zc_mor_block_weight_bytes(const ZcMorSharedBlock *blk) {
    if (blk == NULL) {
        return 0u;
    }
    return zc_mor_linear_weight_bytes(&blk->w_q) +
           zc_mor_linear_weight_bytes(&blk->w_k) +
           zc_mor_linear_weight_bytes(&blk->w_v) +
           zc_mor_linear_weight_bytes(&blk->w_o) +
           zc_mor_linear_weight_bytes(&blk->w_ffn_up) +
           zc_mor_linear_weight_bytes(&blk->w_ffn_down);
}

/* Caller-owned zero-malloc arena workspace for MoR execution. */
typedef struct ZcMorWorkspace {
    int32_t  *hidden_q16;      /* [seq_len * dim] input & in-place output hidden states */
    int32_t  *kv_k_q16;        /* [kv_depths * seq_len * dim] */
    int32_t  *kv_v_q16;        /* [kv_depths * seq_len * dim] */
    uint32_t  kv_depths_cap;   /* >= 1 for SHARED_DEPTH1, >= max_depth for PER_DEPTH */
    uint8_t  *kv_last_depth;   /* [seq_len] latest depth written per token (0-based) */
    uint32_t *exit_depth;      /* [seq_len] exit depth in [1..R] */
    uint32_t *exit_conf_q16;   /* [seq_len] Jev calibrated confidence at exit */
    uint32_t *exit_decision;   /* [seq_len] selected class or noul value */

    /* Fixed scratch vectors (caller-owned stack/static buffers) */
    int32_t  *scratch_q;       /* [dim] */
    int32_t  *scratch_attn;    /* [dim] */
    int32_t  *scratch_ffn;     /* [hidden_dim] */
    int32_t  *scratch_out;     /* [dim] */
    int32_t  *scratch_scores;  /* [max(seq_len, router_num_classes)] */
    uint32_t *scratch_probs;   /* [max(seq_len, router_num_classes)] */
} ZcMorWorkspace;

typedef struct ZcMorRunStats {
    uint32_t seq_len;
    uint32_t max_depth;
    uint32_t dim;
    uint32_t hidden_dim;
    uint32_t active_per_depth[ZC_MOR_MAX_DEPTH];
    uint32_t exits_per_depth[ZC_MOR_MAX_DEPTH];
    uint32_t total_token_steps;
    uint32_t dense_token_steps;
    uint64_t macs_executed;
    uint64_t dense_macs;
    uint64_t kv_bytes_written;
    uint64_t dense_kv_bytes;
    size_t   shared_weight_bytes;
    size_t   unshared_weight_bytes;
    uint32_t fast_accept_count;
    uint32_t escalate_count;
    uint64_t output_checksum;
} ZcMorRunStats;

static inline uint64_t zc_mor_fnv1a_u32(uint64_t h, uint32_t v) {
    h ^= (uint64_t)(v & 0xFFu);
    h *= UINT64_C(1099511628211);
    h ^= (uint64_t)((v >> 8u) & 0xFFu);
    h *= UINT64_C(1099511628211);
    h ^= (uint64_t)((v >> 16u) & 0xFFu);
    h *= UINT64_C(1099511628211);
    h ^= (uint64_t)((v >> 24u) & 0xFFu);
    h *= UINT64_C(1099511628211);
    return h;
}

/* Exact integer RMS-like normalization in Q16 (zero floats, zero div-by-zero). */
static inline void zc_mor_rmsnorm_q16(int32_t *vec_q16, uint32_t dim) {
    uint32_t d;
    uint64_t sum_sq = 0u;
    uint32_t rms;
    if (vec_q16 == NULL || dim == 0u) {
        return;
    }
    for (d = 0u; d < dim; ++d) {
        int64_t v = (int64_t)vec_q16[d];
        uint64_t av = (v >= 0) ? (uint64_t)v : (uint64_t)(-v);
        /* Scale down by 16 before squaring so sum_sq stays << 2^64 */
        uint64_t sv = av >> 4u;
        sum_sq += sv * sv;
    }
    rms = zc_jev_isqrt64(sum_sq / (uint64_t)dim);
    if (rms < 16u) {
        rms = 16u; /* epsilon floor -> avoids amplification of near-zero vectors */
    }
    /* vec_q16[d] = vec_q16[d] * 4096 / rms (since sv = av / 16, 65536 / 16 = 4096) */
    for (d = 0u; d < dim; ++d) {
        int64_t scaled = ((int64_t)vec_q16[d] * (int64_t)4096) / (int64_t)rms;
        vec_q16[d] = zc_jev_clamp_i32(scaled, -ZC_MOR_ACT_CLAMP, ZC_MOR_ACT_CLAMP);
    }
}

static inline int32_t zc_mor_validate_block_and_ws(
    const ZcMorSharedBlock *blk,
    uint32_t                seq_len,
    ZcMorKvMode             kv_mode,
    const ZcMorWorkspace   *ws
) {
    uint32_t need_kv_depths;
    if (blk == NULL || ws == NULL || seq_len == 0u || seq_len > ZC_MOR_MAX_TOKENS) {
        return ZC_JEV_ERR_ARG;
    }
    if (blk->max_depth == 0u || blk->max_depth > ZC_MOR_MAX_DEPTH) {
        return ZC_JEV_ERR_DEPTH;
    }
    if (blk->dim == 0u || blk->dim > ZC_MOR_MAX_DIM ||
        blk->hidden_dim == 0u || blk->hidden_dim > ZC_MOR_MAX_HIDDEN) {
        return ZC_JEV_ERR_ARG;
    }
    if (zc_mor_linear_rows(&blk->w_q) != blk->dim || zc_mor_linear_cols(&blk->w_q) != blk->dim ||
        zc_mor_linear_rows(&blk->w_k) != blk->dim || zc_mor_linear_cols(&blk->w_k) != blk->dim ||
        zc_mor_linear_rows(&blk->w_v) != blk->dim || zc_mor_linear_cols(&blk->w_v) != blk->dim ||
        zc_mor_linear_rows(&blk->w_o) != blk->dim || zc_mor_linear_cols(&blk->w_o) != blk->dim ||
        zc_mor_linear_rows(&blk->w_ffn_up) != blk->hidden_dim ||
        zc_mor_linear_cols(&blk->w_ffn_up) != blk->dim ||
        zc_mor_linear_rows(&blk->w_ffn_down) != blk->dim ||
        zc_mor_linear_cols(&blk->w_ffn_down) != blk->hidden_dim) {
        return ZC_JEV_ERR_BOUNDS;
    }
    if (blk->router_w_q16 == NULL || blk->router_b_q16 == NULL || blk->router_temp_q16 == 0u) {
        return ZC_JEV_ERR_ARG;
    }
    if (blk->router_mode == ZC_MOR_ROUTER_CHOICE &&
        (blk->router_num_classes < 2u || blk->router_num_classes > ZC_JEV_MAX_CLASSES)) {
        return ZC_JEV_ERR_ARG;
    }
    need_kv_depths = (kv_mode == ZC_MOR_KV_SHARED_DEPTH1) ? 1u : blk->max_depth;
    if (ws->hidden_q16 == NULL || ws->kv_k_q16 == NULL || ws->kv_v_q16 == NULL ||
        ws->kv_depths_cap < need_kv_depths || ws->kv_last_depth == NULL ||
        ws->exit_depth == NULL || ws->exit_conf_q16 == NULL || ws->exit_decision == NULL ||
        ws->scratch_q == NULL || ws->scratch_attn == NULL || ws->scratch_ffn == NULL ||
        ws->scratch_out == NULL || ws->scratch_scores == NULL || ws->scratch_probs == NULL) {
        return ZC_JEV_ERR_ARG;
    }
    return ZC_JEV_OK;
}

/* Evaluate Jev-calibrated early-exit router for one token hidden state. */
static inline void zc_mor_eval_router(
    const ZcMorSharedBlock *blk,
    const int32_t          *h_q16,
    int32_t                *scratch_scores,
    uint32_t               *scratch_probs,
    uint32_t               *out_conf_q16,
    uint32_t               *out_decision,
    bool                   *out_should_exit
) {
    uint32_t d;
    if (blk->router_mode == ZC_MOR_ROUTER_NOUL) {
        int64_t   dot = 0;
        int32_t   logit_q16;
        ZcJevNoul noul;
        memset(&noul, 0, sizeof(noul));
        for (d = 0u; d < blk->dim; ++d) {
            dot = zc_jev_sat_add_i64(dot, (int64_t)blk->router_w_q16[d] * (int64_t)h_q16[d]);
        }
        logit_q16 = zc_jev_clamp_i32(
            zc_jev_sat_add_i64(dot / (int64_t)ZC_JEV_Q16, (int64_t)blk->router_b_q16[0]),
            -16 * (int32_t)ZC_JEV_Q16, 16 * (int32_t)ZC_JEV_Q16);
        if (zc_jev_noul_from_logit(logit_q16, blk->router_temp_q16, &noul) == ZC_JEV_OK) {
            *out_conf_q16    = noul.conf_q16;
            *out_decision    = (uint32_t)noul.value;
            /* Early exit when calibrated Noul confidence meets threshold AND value == 1 (easy) */
            *out_should_exit = (noul.value == 1u) &&
                               (zc_jev_gate_noul(&noul, blk->exit_thresh_q16) == ZC_JEV_FAST_ACCEPT);
        } else {
            *out_conf_q16    = 0u;
            *out_decision    = 0u;
            *out_should_exit = false;
        }
    } else {
        uint32_t    c;
        ZcJevChoice ch;
        memset(&ch, 0, sizeof(ch));
        for (c = 0u; c < blk->router_num_classes; ++c) {
            int64_t        dot = 0;
            const int32_t *wrow = blk->router_w_q16 + (size_t)c * (size_t)blk->dim;
            for (d = 0u; d < blk->dim; ++d) {
                dot = zc_jev_sat_add_i64(dot, (int64_t)wrow[d] * (int64_t)h_q16[d]);
            }
            scratch_scores[c] = zc_jev_clamp_i32(
                zc_jev_sat_add_i64(dot / (int64_t)ZC_JEV_Q16, (int64_t)blk->router_b_q16[c]),
                -16 * (int32_t)ZC_JEV_Q16, 16 * (int32_t)ZC_JEV_Q16
            );
        }
        if (zc_jev_choice_from_logits(scratch_scores, blk->router_num_classes,
                                      blk->router_temp_q16, scratch_probs, &ch) == ZC_JEV_OK) {
            *out_conf_q16    = ch.conf_q16;
            *out_decision    = ch.selected;
            *out_should_exit = (zc_jev_gate_choice(&ch, blk->exit_thresh_q16) == ZC_JEV_FAST_ACCEPT);
        } else {
            *out_conf_q16    = 0u;
            *out_decision    = 0u;
            *out_should_exit = false;
        }
    }
}

/* Core single-depth execution for an arbitrary compacted active token list. */
static inline void zc_mor_execute_depth_compacted(
    const ZcMorSharedBlock *blk,
    uint32_t                depth_idx,
    uint32_t                seq_len,
    const uint32_t         *active_idx,
    uint32_t                active_count,
    ZcMorKvMode             kv_mode,
    ZcMorWorkspace         *ws,
    uint64_t               *io_macs,
    uint64_t               *io_kv_bytes
) {
    uint32_t dim = blk->dim;
    uint32_t hdim = blk->hidden_dim;
    uint32_t inv_sqrt_d = zc_jev_isqrt64((uint64_t)dim);
    bool     write_kv = (kv_mode == ZC_MOR_KV_PER_DEPTH) || (depth_idx == 0u);
    uint32_t kv_plane = (kv_mode == ZC_MOR_KV_SHARED_DEPTH1) ? 0u : depth_idx;
    size_t   plane_stride = (size_t)seq_len * (size_t)dim;
    uint32_t ai;

    if (inv_sqrt_d == 0u) {
        inv_sqrt_d = 1u;
    }

    /* Phase 1: Add optional depth embedding and write K/V ONLY for compacted active tokens
     * (skipped completely at depth > 0 in ZC_MOR_KV_SHARED_DEPTH1 mode). */
    for (ai = 0u; ai < active_count; ++ai) {
        uint32_t tok = active_idx[ai];
        int32_t *h_tok = ws->hidden_q16 + (size_t)tok * (size_t)dim;
        if (blk->depth_emb_q16 != NULL) {
            const int32_t *demb = blk->depth_emb_q16 + (size_t)depth_idx * (size_t)dim;
            uint32_t d;
            for (d = 0u; d < dim; ++d) {
                h_tok[d] = zc_jev_clamp_i32((int64_t)h_tok[d] + (int64_t)demb[d],
                                            -ZC_MOR_ACT_CLAMP, ZC_MOR_ACT_CLAMP);
            }
        }
        if (write_kv) {
            int32_t *k_dst = ws->kv_k_q16 + (size_t)kv_plane * plane_stride + (size_t)tok * (size_t)dim;
            int32_t *v_dst = ws->kv_v_q16 + (size_t)kv_plane * plane_stride + (size_t)tok * (size_t)dim;
            zc_mor_linear_matvec_q16(&blk->w_k, h_tok, k_dst);
            zc_mor_linear_matvec_q16(&blk->w_v, h_tok, v_dst);
            ws->kv_last_depth[tok] = (uint8_t)kv_plane;
            *io_macs += UINT64_C(2) * (uint64_t)dim * (uint64_t)dim;
            *io_kv_bytes += UINT64_C(2) * (uint64_t)dim * (uint64_t)sizeof(int32_t);
        }
    }

    /* Phase 2: Compacted causal self-attention + O projection + ReLU FFN for active tokens ONLY. */
    for (ai = 0u; ai < active_count; ++ai) {
        uint32_t tok = active_idx[ai];
        int32_t *h_tok = ws->hidden_q16 + (size_t)tok * (size_t)dim;
        uint32_t klen = tok + 1u;
        uint32_t j;
        uint32_t d;

        /* Q projection */
        zc_mor_linear_matvec_q16(&blk->w_q, h_tok, ws->scratch_q);
        *io_macs += (uint64_t)dim * (uint64_t)dim;

        /* Causal attention scores over keys 0..tok */
        for (j = 0u; j < klen; ++j) {
            uint32_t       src_plane = (kv_mode == ZC_MOR_KV_SHARED_DEPTH1)
                                           ? 0u
                                           : (uint32_t)ws->kv_last_depth[j];
            const int32_t *k_j = ws->kv_k_q16 + (size_t)src_plane * plane_stride + (size_t)j * (size_t)dim;
            int64_t        dot = 0;
            for (d = 0u; d < dim; ++d) {
                dot += (int64_t)ws->scratch_q[d] * (int64_t)k_j[d];
            }
            ws->scratch_scores[j] = zc_jev_clamp_i32(
                dot / ((int64_t)ZC_JEV_Q16 * (int64_t)inv_sqrt_d),
                -16 * (int32_t)ZC_JEV_Q16, 16 * (int32_t)ZC_JEV_Q16
            );
        }
        *io_macs += (uint64_t)klen * (uint64_t)dim;

        /* Exact integer Q16 attention weights */
        (void)zc_jev_logits_to_probs_q16(ws->scratch_scores, klen, ZC_JEV_Q16, ws->scratch_probs);

        /* Attention context weighted sum of V */
        memset(ws->scratch_attn, 0, (size_t)dim * sizeof(int32_t));
        for (d = 0u; d < dim; ++d) {
            int64_t acc = 0;
            for (j = 0u; j < klen; ++j) {
                uint32_t       src_plane = (kv_mode == ZC_MOR_KV_SHARED_DEPTH1)
                                               ? 0u
                                               : (uint32_t)ws->kv_last_depth[j];
                const int32_t *v_j = ws->kv_v_q16 + (size_t)src_plane * plane_stride + (size_t)j * (size_t)dim;
                acc += (int64_t)ws->scratch_probs[j] * (int64_t)v_j[d];
            }
            ws->scratch_attn[d] = zc_jev_clamp_i32(acc / (int64_t)ZC_JEV_Q16,
                                                   -ZC_MOR_ACT_CLAMP, ZC_MOR_ACT_CLAMP);
        }
        *io_macs += (uint64_t)klen * (uint64_t)dim;

        /* Output projection + residual + RMSNorm */
        zc_mor_linear_matvec_q16(&blk->w_o, ws->scratch_attn, ws->scratch_out);
        *io_macs += (uint64_t)dim * (uint64_t)dim;
        for (d = 0u; d < dim; ++d) {
            h_tok[d] = zc_jev_clamp_i32((int64_t)h_tok[d] + (int64_t)ws->scratch_out[d],
                                        -ZC_MOR_ACT_CLAMP, ZC_MOR_ACT_CLAMP);
        }
        zc_mor_rmsnorm_q16(h_tok, dim);

        /* Quantized FFN: up -> ReLU -> down + residual */
        zc_mor_linear_matvec_q16(&blk->w_ffn_up, h_tok, ws->scratch_ffn);
        for (d = 0u; d < hdim; ++d) {
            if (ws->scratch_ffn[d] < 0) {
                ws->scratch_ffn[d] = 0;
            }
        }
        zc_mor_linear_matvec_q16(&blk->w_ffn_down, ws->scratch_ffn, ws->scratch_out);
        *io_macs += UINT64_C(2) * (uint64_t)dim * (uint64_t)hdim;
        for (d = 0u; d < dim; ++d) {
            h_tok[d] = zc_jev_clamp_i32((int64_t)h_tok[d] + (int64_t)ws->scratch_out[d],
                                        -ZC_MOR_ACT_CLAMP, ZC_MOR_ACT_CLAMP);
        }
    }
}

/* Compute exact dense MAC count for fixed-depth R execution over all seq_len tokens. */
static inline uint64_t zc_mor_dense_theoretical_macs(
    uint32_t seq_len,
    uint32_t max_depth,
    uint32_t dim,
    uint32_t hidden_dim
) {
    /* Per token per depth: Q, K, V, O (4*dim^2) + FFN up/down (2*dim*hdim) */
    uint64_t proj_per_depth = (uint64_t)seq_len *
        (UINT64_C(4) * (uint64_t)dim * (uint64_t)dim +
         UINT64_C(2) * (uint64_t)dim * (uint64_t)hidden_dim);
    /* Causal attention per depth: sum_{t=0..S-1} 2*(t+1)*dim = S*(S+1)*dim */
    uint64_t attn_per_depth = (uint64_t)seq_len * (uint64_t)(seq_len + 1u) * (uint64_t)dim;
    return (uint64_t)max_depth * (proj_per_depth + attn_per_depth);
}

static inline uint64_t zc_mor_compute_checksum(
    const ZcMorWorkspace *ws,
    uint32_t              seq_len,
    uint32_t              dim
) {
    uint64_t h = UINT64_C(14695981039346656037);
    uint32_t i;
    uint32_t total = seq_len * dim;
    for (i = 0u; i < total; ++i) {
        h = zc_mor_fnv1a_u32(h, (uint32_t)ws->hidden_q16[i]);
    }
    for (i = 0u; i < seq_len; ++i) {
        h = zc_mor_fnv1a_u32(h, ws->exit_depth[i]);
        h = zc_mor_fnv1a_u32(h, ws->exit_conf_q16[i]);
        h = zc_mor_fnv1a_u32(h, ws->exit_decision[i]);
    }
    return h;
}

/* Run Mixture-of-Recursions with Jev-calibrated per-token early exit & 64-bit bitmask compaction. */
static inline int32_t zc_mor_run_dynamic(
    const ZcMorSharedBlock *blk,
    uint32_t                seq_len,
    ZcMorKvMode             kv_mode,
    ZcMorWorkspace         *ws,
    ZcMorRunStats          *stats
) {
    int32_t  rc;
    uint64_t active_mask[ZC_MOR_MASK_WORDS];
    uint32_t compacted_idx[ZC_MOR_MAX_TOKENS];
    uint32_t r;
    uint32_t i;
    uint64_t macs = 0u;
    uint64_t kv_bytes = 0u;
    uint32_t total_steps = 0u;
    uint32_t fast_cnt = 0u;
    uint32_t esc_cnt = 0u;
    ZcMorRunStats local_stats;

    rc = zc_mor_validate_block_and_ws(blk, seq_len, kv_mode, ws);
    if (rc != ZC_JEV_OK) {
        return rc;
    }

    memset(&local_stats, 0, sizeof(local_stats));
    local_stats.seq_len               = seq_len;
    local_stats.max_depth             = blk->max_depth;
    local_stats.dim                   = blk->dim;
    local_stats.hidden_dim            = blk->hidden_dim;
    local_stats.dense_token_steps     = blk->max_depth * seq_len;
    local_stats.dense_macs            = zc_mor_dense_theoretical_macs(seq_len, blk->max_depth,
                                                                      blk->dim, blk->hidden_dim);
    local_stats.dense_kv_bytes        = (uint64_t)blk->max_depth * (uint64_t)seq_len *
                                        UINT64_C(2) * (uint64_t)blk->dim * (uint64_t)sizeof(int32_t);
    local_stats.shared_weight_bytes   = zc_mor_block_weight_bytes(blk);
    local_stats.unshared_weight_bytes = (size_t)blk->max_depth * local_stats.shared_weight_bytes;

    memset(ws->kv_last_depth, 0, seq_len);
    for (i = 0u; i < seq_len; ++i) {
        ws->exit_depth[i]    = blk->max_depth;
        ws->exit_conf_q16[i] = 0u;
        ws->exit_decision[i] = 0u;
    }

    zc_mor_mask_init_all(active_mask, seq_len);

    for (r = 0u; r < blk->max_depth; ++r) {
        uint32_t active_cnt = zc_mor_compact_active_indices(active_mask, seq_len, compacted_idx);
        local_stats.active_per_depth[r] = active_cnt;
        total_steps += active_cnt;

        if (active_cnt == 0u) {
            break;
        }

        zc_mor_execute_depth_compacted(blk, r, seq_len, compacted_idx, active_cnt,
                                       kv_mode, ws, &macs, &kv_bytes);

        /* Run Jev-calibrated early-exit router for active tokens */
        for (i = 0u; i < active_cnt; ++i) {
            uint32_t tok = compacted_idx[i];
            const int32_t *h_tok = ws->hidden_q16 + (size_t)tok * (size_t)blk->dim;
            uint32_t conf_q16 = 0u;
            uint32_t dec = 0u;
            bool     should_exit = false;

            zc_mor_eval_router(blk, h_tok, ws->scratch_scores, ws->scratch_probs,
                               &conf_q16, &dec, &should_exit);
            ws->exit_conf_q16[tok] = conf_q16;
            ws->exit_decision[tok] = dec;

            if (r + 1u < blk->max_depth) {
                if (should_exit) {
                    zc_mor_mask_clear_bit(active_mask, tok);
                    ws->exit_depth[tok] = r + 1u;
                    local_stats.exits_per_depth[r] += 1u;
                    fast_cnt += 1u;
                }
            } else {
                ws->exit_depth[tok] = blk->max_depth;
                local_stats.exits_per_depth[r] += 1u;
                if (zc_jev_gate_eval(conf_q16, blk->exit_thresh_q16) == ZC_JEV_FAST_ACCEPT) {
                    fast_cnt += 1u;
                } else {
                    esc_cnt += 1u;
                }
            }
        }
    }

    local_stats.total_token_steps = total_steps;
    local_stats.macs_executed     = macs;
    local_stats.kv_bytes_written  = kv_bytes;
    local_stats.fast_accept_count = fast_cnt;
    local_stats.escalate_count    = esc_cnt;
    local_stats.output_checksum   = zc_mor_compute_checksum(ws, seq_len, blk->dim);

    if (stats != NULL) {
        *stats = local_stats;
    }
    return ZC_JEV_OK;
}

/* Fixed-depth R dense baseline: executes ALL seq_len tokens across ALL R depths with full
 * per-depth KV writes (apples-to-apples reference & equivalence oracle for MoR). */
static inline int32_t zc_mor_run_dense_fixed(
    const ZcMorSharedBlock *blk,
    uint32_t                seq_len,
    ZcMorWorkspace         *ws,
    ZcMorRunStats          *stats
) {
    int32_t  rc;
    uint32_t all_idx[ZC_MOR_MAX_TOKENS];
    uint32_t r;
    uint32_t i;
    uint64_t macs = 0u;
    uint64_t kv_bytes = 0u;
    uint32_t fast_cnt = 0u;
    uint32_t esc_cnt = 0u;
    ZcMorRunStats local_stats;

    rc = zc_mor_validate_block_and_ws(blk, seq_len, ZC_MOR_KV_PER_DEPTH, ws);
    if (rc != ZC_JEV_OK) {
        return rc;
    }

    memset(&local_stats, 0, sizeof(local_stats));
    local_stats.seq_len               = seq_len;
    local_stats.max_depth             = blk->max_depth;
    local_stats.dim                   = blk->dim;
    local_stats.hidden_dim            = blk->hidden_dim;
    local_stats.total_token_steps     = blk->max_depth * seq_len;
    local_stats.dense_token_steps     = blk->max_depth * seq_len;
    local_stats.dense_macs            = zc_mor_dense_theoretical_macs(seq_len, blk->max_depth,
                                                                      blk->dim, blk->hidden_dim);
    local_stats.dense_kv_bytes        = (uint64_t)blk->max_depth * (uint64_t)seq_len *
                                        UINT64_C(2) * (uint64_t)blk->dim * (uint64_t)sizeof(int32_t);
    local_stats.shared_weight_bytes   = zc_mor_block_weight_bytes(blk);
    local_stats.unshared_weight_bytes = (size_t)blk->max_depth * local_stats.shared_weight_bytes;

    memset(ws->kv_last_depth, 0, seq_len);
    for (i = 0u; i < seq_len; ++i) {
        all_idx[i]           = i;
        ws->exit_depth[i]    = blk->max_depth;
        ws->exit_conf_q16[i] = 0u;
        ws->exit_decision[i] = 0u;
    }

    for (r = 0u; r < blk->max_depth; ++r) {
        local_stats.active_per_depth[r] = seq_len;
        zc_mor_execute_depth_compacted(blk, r, seq_len, all_idx, seq_len,
                                       ZC_MOR_KV_PER_DEPTH, ws, &macs, &kv_bytes);
    }

    for (i = 0u; i < seq_len; ++i) {
        const int32_t *h_tok = ws->hidden_q16 + (size_t)i * (size_t)blk->dim;
        uint32_t conf_q16 = 0u;
        uint32_t dec = 0u;
        bool     unused_exit = false;
        zc_mor_eval_router(blk, h_tok, ws->scratch_scores, ws->scratch_probs,
                           &conf_q16, &dec, &unused_exit);
        ws->exit_depth[i]    = blk->max_depth;
        ws->exit_conf_q16[i] = conf_q16;
        ws->exit_decision[i] = dec;
        if (zc_jev_gate_eval(conf_q16, blk->exit_thresh_q16) == ZC_JEV_FAST_ACCEPT) {
            fast_cnt += 1u;
        } else {
            esc_cnt += 1u;
        }
    }
    local_stats.exits_per_depth[blk->max_depth - 1u] = seq_len;
    local_stats.macs_executed     = macs;
    local_stats.kv_bytes_written  = kv_bytes;
    local_stats.fast_accept_count = fast_cnt;
    local_stats.escalate_count    = esc_cnt;
    local_stats.output_checksum   = zc_mor_compute_checksum(ws, seq_len, blk->dim);

    if (stats != NULL) {
        *stats = local_stats;
    }
    return ZC_JEV_OK;
}

#ifdef __cplusplus
}
#endif

#endif /* ZCVID_JEV_MOR_H */
