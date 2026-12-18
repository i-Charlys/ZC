/*
 * ZC Pure Decision AI — Zero-Float, Zero-Malloc Ternary 1.58-bit Delta-NNUE Q20
 * (`csrc/zc_nnue_q20.h`)
 *
 * Strictly ISO C11 header-only runtime:
 *   - ZERO dynamic heap allocation (0 malloc/calloc/realloc/free, 0 <stdlib.h>)
 *   - ZERO floating-point types or operations (100% exact int32_t / int64_t Q20)
 *   - ZERO side effects (pure deterministic heuristic for compiler rule ranking)
 *   - Packed 2-bit ternary weights {-1, 0, +1} (4 weights per byte, 1.58-bit alphabet)
 *   - Incremental Delta-NNUE accumulator update with exact 0-drift vs full refresh
 *   - Conformal Alpha-Beta margin pruning + Fallback Valve
 *   - Strict MDL Gate (Ponytail: reject bloat when saved <= cost)
 */

#ifndef ZC_NNUE_Q20_H
#define ZC_NNUE_Q20_H

#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

#define ZC_NNUE_Q20_SCALE       ((int64_t)(1 << 20))
#define ZC_NNUE_MAX_FEATURES    64u
#define ZC_NNUE_HIDDEN          16u
#define ZC_NNUE_W1_BYTES        ((ZC_NNUE_MAX_FEATURES * ZC_NNUE_HIDDEN) / 4u)
#define ZC_NNUE_MAX_CANDIDATES  64u

/* 2-bit ternary encoding: 0 -> 0, 1 -> +1, 2 -> -1, 3 -> 0 */
static inline int32_t zc_nnue_unpack_trit(uint8_t byte, unsigned slot) {
    uint8_t code = (uint8_t)((byte >> (slot * 2u)) & 0x3u);
    if (code == 1u) {
        return 1;
    }
    if (code == 2u) {
        return -1;
    }
    return 0;
}

static inline uint8_t zc_nnue_pack_4trits(int32_t t0, int32_t t1, int32_t t2, int32_t t3) {
    uint8_t c0 = (t0 > 0) ? 1u : ((t0 < 0) ? 2u : 0u);
    uint8_t c1 = (t1 > 0) ? 1u : ((t1 < 0) ? 2u : 0u);
    uint8_t c2 = (t2 > 0) ? 1u : ((t2 < 0) ? 2u : 0u);
    uint8_t c3 = (t3 > 0) ? 1u : ((t3 < 0) ? 2u : 0u);
    return (uint8_t)(c0 | (uint8_t)(c1 << 2u) | (uint8_t)(c2 << 4u) | (uint8_t)(c3 << 6u));
}

typedef struct ZcNnueQ20Model {
    uint32_t n_features;
    uint32_t n_hidden;
    /* Packed 1.58-bit ternary input weights: [feat * ZC_NNUE_HIDDEN + h] */
    uint8_t  w1_packed[ZC_NNUE_W1_BYTES];
    int32_t  b1_q20[ZC_NNUE_HIDDEN];
    /* Packed ternary output weights (4 bytes for 16 hidden units) */
    uint8_t  w2_packed[ZC_NNUE_HIDDEN / 4u];
    int32_t  b2_q20;
    /* Input contribution magnitude in Q20 (default: 1 << 16) */
    int32_t  unit_q20;
} ZcNnueQ20Model;

typedef struct ZcNnueQ20State {
    uint64_t active_mask;
    int64_t  acc_q20[ZC_NNUE_HIDDEN];
} ZcNnueQ20State;

static inline int32_t zc_nnue_get_w1(const ZcNnueQ20Model *m, uint32_t feat, uint32_t h) {
    uint32_t idx = feat * ZC_NNUE_HIDDEN + h;
    return zc_nnue_unpack_trit(m->w1_packed[idx >> 2u], idx & 3u);
}

static inline int32_t zc_nnue_get_w2(const ZcNnueQ20Model *m, uint32_t h) {
    return zc_nnue_unpack_trit(m->w2_packed[h >> 2u], h & 3u);
}

static inline int64_t zc_nnue_clamp_q20(int64_t x) {
    const int64_t hi = ZC_NNUE_Q20_SCALE;
    if (x < 0) {
        return 0;
    }
    if (x > hi) {
        return hi;
    }
    return x;
}

/* Full accumulator recomputation from active feature bitmask */
static inline void zc_nnue_q20_refresh(
    const ZcNnueQ20Model *m,
    ZcNnueQ20State *st,
    uint64_t active_mask
) {
    uint32_t h;
    uint32_t f;
    st->active_mask = active_mask;
    for (h = 0u; h < ZC_NNUE_HIDDEN; ++h) {
        st->acc_q20[h] = (int64_t)m->b1_q20[h];
    }
    for (f = 0u; f < m->n_features && f < ZC_NNUE_MAX_FEATURES; ++f) {
        if (((active_mask >> f) & 1ULL) == 0ULL) {
            continue;
        }
        for (h = 0u; h < m->n_hidden && h < ZC_NNUE_HIDDEN; ++h) {
            int32_t w = zc_nnue_get_w1(m, f, h);
            if (w > 0) {
                st->acc_q20[h] += (int64_t)m->unit_q20;
            } else if (w < 0) {
                st->acc_q20[h] -= (int64_t)m->unit_q20;
            }
        }
    }
}

/* O(n_hidden) incremental toggle — pure add/sub, ZERO drift vs refresh */
static inline void zc_nnue_q20_toggle(
    const ZcNnueQ20Model *m,
    ZcNnueQ20State *st,
    uint32_t feat
) {
    uint64_t bit;
    int64_t sign;
    uint32_t h;
    if (feat >= m->n_features || feat >= ZC_NNUE_MAX_FEATURES) {
        return;
    }
    bit = 1ULL << feat;
    if ((st->active_mask & bit) != 0ULL) {
        st->active_mask &= ~bit;
        sign = -1;
    } else {
        st->active_mask |= bit;
        sign = 1;
    }
    for (h = 0u; h < m->n_hidden && h < ZC_NNUE_HIDDEN; ++h) {
        int32_t w = zc_nnue_get_w1(m, feat, h);
        if (w > 0) {
            st->acc_q20[h] += sign * (int64_t)m->unit_q20;
        } else if (w < 0) {
            st->acc_q20[h] -= sign * (int64_t)m->unit_q20;
        }
    }
}

/* Pure deterministic forward evaluation in Q20 integer units */
static inline int64_t zc_nnue_q20_eval(const ZcNnueQ20Model *m, const ZcNnueQ20State *st) {
    int64_t out = (int64_t)m->b2_q20;
    uint32_t h;
    for (h = 0u; h < m->n_hidden && h < ZC_NNUE_HIDDEN; ++h) {
        int64_t a = zc_nnue_clamp_q20(st->acc_q20[h]);
        int32_t w = zc_nnue_get_w2(m, h);
        if (w > 0) {
            out += a;
        } else if (w < 0) {
            out -= a;
        }
    }
    return out;
}

/* Conformal Alpha-Beta pruning: keep candidates with score_i + delta_q20 >= best_score - delta_q20 */
static inline uint32_t zc_nnue_conformal_prune(
    const int64_t *scores_q20,
    uint32_t n,
    int64_t delta_q20,
    uint8_t *keep_out
) {
    uint32_t i;
    int64_t best;
    uint32_t kept = 0u;
    if (n == 0u) {
        return 0u;
    }
    best = scores_q20[0];
    for (i = 1u; i < n; ++i) {
        if (scores_q20[i] > best) {
            best = scores_q20[i];
        }
    }
    for (i = 0u; i < n; ++i) {
        if (scores_q20[i] + delta_q20 >= best - delta_q20) {
            keep_out[i] = 1u;
            kept++;
        } else {
            keep_out[i] = 0u;
        }
    }
    return kept;
}

/* Fallback Valve: if all surviving candidates failed verification, revive all pruned candidates */
static inline uint32_t zc_nnue_fallback_revive(uint32_t n, uint8_t *keep_out) {
    uint32_t i;
    uint32_t revived = 0u;
    for (i = 0u; i < n; ++i) {
        if (keep_out[i] == 0u) {
            keep_out[i] = 1u;
            revived++;
        }
    }
    return revived;
}

/* Strict MDL Gate (Ponytail principle): admit change iff saved > cost */
static inline int zc_mdl_gate_admit(int64_t saved_units, int64_t cost_units) {
    return (saved_units > cost_units) ? 1 : 0;
}

#ifdef __cplusplus
}
#endif

#endif /* ZC_NNUE_Q20_H */
