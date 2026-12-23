/*
 * zc_holographic_eval.h — ZC 0.01% Holographic Lazy Semigroup Evaluator
 *
 * Strictly ISO C11 header-only runtime:
 *   - ZERO malloc/calloc/realloc/free, ZERO <stdlib.h>
 *   - ZERO binary floating-point types or operations
 *   - ZERO __int128 (fully portable across GCC/Clang/MSVC/MinGW)
 *   - Strict-aliasing safe under -std=c11 -O3 -Wall -Wextra -Werror -Wpedantic & UBSan
 *
 * Four physical execution regimes matching `lean4/ZcvidHolographicEvalProof.lean`:
 *   0. ZC_HOLO_REGIME_SEMIGROUP : O(log dt) binary exponentiation jump across silent intervals
 *                                 (plus 2-mode spectral conjugacy P^-1 * Lambda^dt * P decoupling)
 *   1. ZC_HOLO_REGIME_ABELIAN   : Order-independent signed delta Z-set + exact `-1` anti-delta
 *   2. ZC_HOLO_REGIME_LIGHTCONE : Honest chaotic fallback evaluating strictly the past lightcone
 *   3. ZC_HOLO_REGIME_COLLAPSE  : Deterministic arrival-order-independent lazy conflict collapse
 */

#ifndef ZCVID_HOLOGRAPHIC_EVAL_H
#define ZCVID_HOLOGRAPHIC_EVAL_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <string.h>

#ifdef __cplusplus
extern "C" {
#endif

#define ZC_HOLO_REGIME_SEMIGROUP 0u
#define ZC_HOLO_REGIME_ABELIAN   1u
#define ZC_HOLO_REGIME_LIGHTCONE 2u
#define ZC_HOLO_REGIME_COLLAPSE  3u

#define ZC_HOLO_OK               0
#define ZC_HOLO_ERR_ARG          (-1)
#define ZC_HOLO_ERR_FULL         (-2)
#define ZC_HOLO_ERR_NOT_FOUND    (-3)
#define ZC_HOLO_ERR_SCRATCH      (-4)

#define ZC_HOLO_FLAG_SPECTRAL2   1u

/* =========================================================================
 * Exact Overflow-Free 64-Bit Modular Arithmetic (zero __int128, zero floats)
 * ========================================================================= */

static inline uint64_t zc_holo_add_mod(uint64_t a, uint64_t b, uint64_t mod_p) {
    if (mod_p == 0u) {
        return a + b;
    }
    a %= mod_p;
    b %= mod_p;
    return (a >= mod_p - b) ? (a - (mod_p - b)) : (a + b);
}

static inline uint64_t zc_holo_sub_mod(uint64_t a, uint64_t b, uint64_t mod_p) {
    if (mod_p == 0u) {
        return a - b;
    }
    a %= mod_p;
    b %= mod_p;
    return (a >= b) ? (a - b) : (mod_p - (b - a));
}

static inline uint64_t zc_holo_mul_mod(uint64_t a, uint64_t b, uint64_t mod_p) {
    if (mod_p == 0u) {
        return a * b;
    }
    a %= mod_p;
    b %= mod_p;
    if (mod_p <= UINT64_C(0xFFFFFFFF)) {
        return (a * b) % mod_p;
    }
    uint64_t res = 0u;
    while (b > 0u) {
        if ((b & 1u) != 0u) {
            res = zc_holo_add_mod(res, a, mod_p);
        }
        a = zc_holo_add_mod(a, a, mod_p);
        b >>= 1u;
    }
    return res;
}

static inline uint64_t zc_holo_pow_mod(uint64_t base, uint64_t exp, uint64_t mod_p) {
    uint64_t res = (mod_p == 1u) ? 0u : 1u;
    uint64_t b = (mod_p == 0u) ? base : (base % mod_p);
    while (exp > 0u) {
        if ((exp & 1u) != 0u) {
            res = zc_holo_mul_mod(res, b, mod_p);
        }
        exp >>= 1u;
        if (exp > 0u) {
            b = zc_holo_mul_mod(b, b, mod_p);
        }
    }
    return res;
}

static inline uint64_t zc_holo_i64_to_mod(int64_t v, uint64_t mod_p) {
    if (mod_p == 0u) {
        uint64_t u = 0u;
        memcpy(&u, &v, sizeof(u));
        return u;
    }
    if (v >= 0) {
        return ((uint64_t)v) % mod_p;
    }
    /* Avoid UB on INT64_MIN negation via unsigned magnitude. */
    uint64_t mag = 0u;
    memcpy(&mag, &v, sizeof(mag));
    uint64_t neg_mag = (uint64_t)0u - mag;
    uint64_t r = neg_mag % mod_p;
    return (r == 0u) ? 0u : (mod_p - r);
}

static inline int64_t zc_holo_u64_to_i64_bits(uint64_t u) {
    int64_t s = 0;
    memcpy(&s, &u, sizeof(s));
    return s;
}

/* =========================================================================
 * Regime 0a: 2x2 Matrix Semigroup (O(log dt) Binary Exponentiation)
 * ========================================================================= */

typedef struct ZcHoloMat2 {
    uint64_t m00;
    uint64_t m01;
    uint64_t m10;
    uint64_t m11;
    uint64_t mod_p;
} ZcHoloMat2;

static inline ZcHoloMat2 zc_holo_mat2_id(uint64_t mod_p) {
    ZcHoloMat2 id;
    id.m00 = (mod_p == 1u) ? 0u : 1u;
    id.m01 = 0u;
    id.m10 = 0u;
    id.m11 = (mod_p == 1u) ? 0u : 1u;
    id.mod_p = mod_p;
    return id;
}

static inline ZcHoloMat2 zc_holo_mat2_mul(ZcHoloMat2 a, ZcHoloMat2 b) {
    uint64_t p = a.mod_p;
    ZcHoloMat2 r;
    r.m00 = zc_holo_add_mod(zc_holo_mul_mod(a.m00, b.m00, p), zc_holo_mul_mod(a.m01, b.m10, p), p);
    r.m01 = zc_holo_add_mod(zc_holo_mul_mod(a.m00, b.m01, p), zc_holo_mul_mod(a.m01, b.m11, p), p);
    r.m10 = zc_holo_add_mod(zc_holo_mul_mod(a.m10, b.m00, p), zc_holo_mul_mod(a.m11, b.m10, p), p);
    r.m11 = zc_holo_add_mod(zc_holo_mul_mod(a.m10, b.m01, p), zc_holo_mul_mod(a.m11, b.m11, p), p);
    r.mod_p = p;
    return r;
}

static inline ZcHoloMat2 zc_holo_mat2_pow(ZcHoloMat2 base, uint64_t exp) {
    ZcHoloMat2 res = zc_holo_mat2_id(base.mod_p);
    while (exp > 0u) {
        if ((exp & 1u) != 0u) {
            res = zc_holo_mat2_mul(res, base);
        }
        exp >>= 1u;
        if (exp > 0u) {
            base = zc_holo_mat2_mul(base, base);
        }
    }
    return res;
}

static inline void zc_holo_mat2_apply(
    ZcHoloMat2 m,
    int64_t s0,
    int64_t s1,
    int64_t *out0,
    int64_t *out1
) {
    uint64_t p = m.mod_p;
    uint64_t x0 = zc_holo_i64_to_mod(s0, p);
    uint64_t x1 = zc_holo_i64_to_mod(s1, p);
    uint64_t y0 = zc_holo_add_mod(zc_holo_mul_mod(m.m00, x0, p), zc_holo_mul_mod(m.m01, x1, p), p);
    uint64_t y1 = zc_holo_add_mod(zc_holo_mul_mod(m.m10, x0, p), zc_holo_mul_mod(m.m11, x1, p), p);
    *out0 = zc_holo_u64_to_i64_bits(y0);
    *out1 = zc_holo_u64_to_i64_bits(y1);
}

/* =========================================================================
 * Regime 0b: 2-Mode Spectral Conjugacy (P^-1 * diag(lam0^dt, lam1^dt) * P)
 *   Zero cross-mode communication over arbitrary dt ticks!
 * ========================================================================= */

typedef struct ZcHoloSpectral2 {
    ZcHoloMat2 P;
    ZcHoloMat2 Pinv;
    uint64_t lam0;
    uint64_t lam1;
    uint64_t mod_p;
} ZcHoloSpectral2;

static inline void zc_holo_spectral2_eval(
    const ZcHoloSpectral2 *sp,
    int64_t s0,
    int64_t s1,
    uint64_t dt,
    int64_t *out0,
    int64_t *out1
) {
    int64_t u0 = 0;
    int64_t u1 = 0;
    zc_holo_mat2_apply(sp->P, s0, s1, &u0, &u1);
    /* Independent eigenmodes: zero cross-mode coupling for all dt ticks. */
    uint64_t e0 = zc_holo_mul_mod(zc_holo_pow_mod(sp->lam0, dt, sp->mod_p), zc_holo_i64_to_mod(u0, sp->mod_p), sp->mod_p);
    uint64_t e1 = zc_holo_mul_mod(zc_holo_pow_mod(sp->lam1, dt, sp->mod_p), zc_holo_i64_to_mod(u1, sp->mod_p), sp->mod_p);
    zc_holo_mat2_apply(
        sp->Pinv,
        zc_holo_u64_to_i64_bits(e0),
        zc_holo_u64_to_i64_bits(e1),
        out0,
        out1
    );
}

/* =========================================================================
 * Entropy Event Log, Entities, Lazy Observation & GVT Renormalization
 * ========================================================================= */

typedef struct ZcHoloEvent {
    uint64_t tick;
    uint32_t entity_id;
    uint16_t regime;
    int16_t  sign;   /* +1 apply, -1 signed anti-delta retraction */
    int64_t  d0;
    int64_t  d1;
} ZcHoloEvent;

typedef struct ZcHoloEntity {
    uint32_t   entity_id;
    uint16_t   regime;
    uint16_t   flags;
    uint64_t   base_tick;
    uint64_t   last_observed_tick;
    uint64_t   mod_p;
    int64_t    s0;
    int64_t    s1;
    ZcHoloMat2 step_mat;
} ZcHoloEntity;

typedef struct ZcHoloWorld {
    ZcHoloEntity *entities;
    size_t        num_entities;
    ZcHoloEvent  *events;
    size_t        num_events;
    size_t        cap_events;
    uint64_t      gvt_tick;
    uint64_t      lazy_jumps;
    uint64_t      eager_ticks_skipped;
    bool          events_sorted;
} ZcHoloWorld;

static inline bool zc_holo_event_before(const ZcHoloEvent *a, const ZcHoloEvent *b) {
    if (a->tick != b->tick) {
        return a->tick < b->tick;
    }
    if (a->entity_id != b->entity_id) {
        return a->entity_id < b->entity_id;
    }
    return a->sign > b->sign;
}

static inline void zc_holo_sort_events(ZcHoloWorld *world) {
    if (world == NULL || world->events_sorted || world->num_events < 2u) {
        if (world != NULL) {
            world->events_sorted = true;
        }
        return;
    }
    /* Iterative Shell sort (zero recursion, zero malloc, O(N log^2 N)). */
    size_t n = world->num_events;
    size_t gap = 1u;
    while (gap < n / 3u) {
        gap = gap * 3u + 1u;
    }
    while (gap >= 1u) {
        for (size_t i = gap; i < n; ++i) {
            ZcHoloEvent tmp = world->events[i];
            size_t j = i;
            while (j >= gap && zc_holo_event_before(&tmp, &world->events[j - gap])) {
                world->events[j] = world->events[j - gap];
                j -= gap;
            }
            world->events[j] = tmp;
        }
        gap /= 3u;
    }
    world->events_sorted = true;
}

static inline int zc_holo_world_init(
    ZcHoloWorld *world,
    ZcHoloEntity *entities,
    size_t num_entities,
    ZcHoloEvent *events,
    size_t cap_events
) {
    if (world == NULL || (num_entities > 0u && entities == NULL) || (cap_events > 0u && events == NULL)) {
        return ZC_HOLO_ERR_ARG;
    }
    memset(world, 0, sizeof(*world));
    world->entities = entities;
    world->num_entities = num_entities;
    world->events = events;
    world->cap_events = cap_events;
    world->events_sorted = true;
    return ZC_HOLO_OK;
}

static inline int zc_holo_emit_event(ZcHoloWorld *world, ZcHoloEvent ev) {
    if (world == NULL || world->events == NULL) {
        return ZC_HOLO_ERR_ARG;
    }
    if (ev.tick < world->gvt_tick) {
        return ZC_HOLO_ERR_ARG;
    }
    if (world->num_events >= world->cap_events) {
        return ZC_HOLO_ERR_FULL;
    }
    if (world->num_events > 0u && zc_holo_event_before(&ev, &world->events[world->num_events - 1u])) {
        world->events_sorted = false;
    }
    world->events[world->num_events++] = ev;
    return ZC_HOLO_OK;
}

static inline int zc_holo_find_entity(const ZcHoloWorld *world, uint32_t entity_id, size_t *out_idx) {
    if (entity_id < world->num_entities && world->entities[entity_id].entity_id == entity_id) {
        *out_idx = (size_t)entity_id;
        return ZC_HOLO_OK;
    }
    for (size_t i = 0u; i < world->num_entities; ++i) {
        if (world->entities[i].entity_id == entity_id) {
            *out_idx = i;
            return ZC_HOLO_OK;
        }
    }
    return ZC_HOLO_ERR_NOT_FOUND;
}

static inline void zc_holo_apply_delta(
    uint16_t regime,
    uint64_t mod_p,
    int16_t sign,
    int64_t d0,
    int64_t d1,
    int64_t *s0,
    int64_t *s1
) {
    (void)regime;
    int64_t sgn = (sign < 0) ? -1 : 1;
    if (mod_p == 0u) {
        uint64_t a0 = zc_holo_i64_to_mod(*s0, 0u);
        uint64_t a1 = zc_holo_i64_to_mod(*s1, 0u);
        uint64_t b0 = zc_holo_i64_to_mod(d0, 0u);
        uint64_t b1 = zc_holo_i64_to_mod(d1, 0u);
        *s0 = zc_holo_u64_to_i64_bits((sgn > 0) ? (a0 + b0) : (a0 - b0));
        *s1 = zc_holo_u64_to_i64_bits((sgn > 0) ? (a1 + b1) : (a1 - b1));
    } else {
        uint64_t a0 = zc_holo_i64_to_mod(*s0, mod_p);
        uint64_t a1 = zc_holo_i64_to_mod(*s1, mod_p);
        uint64_t b0 = zc_holo_i64_to_mod(d0, mod_p);
        uint64_t b1 = zc_holo_i64_to_mod(d1, mod_p);
        *s0 = zc_holo_u64_to_i64_bits((sgn > 0) ? zc_holo_add_mod(a0, b0, mod_p) : zc_holo_sub_mod(a0, b0, mod_p));
        *s1 = zc_holo_u64_to_i64_bits((sgn > 0) ? zc_holo_add_mod(a1, b1, mod_p) : zc_holo_sub_mod(a1, b1, mod_p));
    }
}

static inline int zc_holo_observe_entity(
    ZcHoloWorld *world,
    uint32_t entity_id,
    uint64_t query_tick,
    int64_t *out0,
    int64_t *out1
) {
    if (world == NULL || out0 == NULL || out1 == NULL) {
        return ZC_HOLO_ERR_ARG;
    }
    size_t idx = 0u;
    int rc = zc_holo_find_entity(world, entity_id, &idx);
    if (rc != ZC_HOLO_OK) {
        return rc;
    }
    ZcHoloEntity *ent = &world->entities[idx];
    if (query_tick < ent->base_tick) {
        return ZC_HOLO_ERR_ARG;
    }
    zc_holo_sort_events(world);

    uint64_t cur = ent->base_tick;
    int64_t s0 = ent->s0;
    int64_t s1 = ent->s1;

    if (ent->regime == ZC_HOLO_REGIME_ABELIAN) {
        /* Order-independent signed Abelian accumulation over [base_tick, query_tick]. */
        for (size_t i = 0u; i < world->num_events; ++i) {
            const ZcHoloEvent *ev = &world->events[i];
            if (ev->tick > query_tick) {
                break;
            }
            if (ev->entity_id == entity_id && ev->tick >= ent->base_tick) {
                zc_holo_apply_delta(ent->regime, ent->mod_p, ev->sign, ev->d0, ev->d1, &s0, &s1);
            }
        }
        world->eager_ticks_skipped += (query_tick - ent->base_tick);
    } else {
        /* Regime 0: O(log dt) semigroup jumps across silent gaps between entropy events. */
        for (size_t i = 0u; i < world->num_events; ++i) {
            const ZcHoloEvent *ev = &world->events[i];
            if (ev->tick > query_tick) {
                break;
            }
            if (ev->entity_id != entity_id || ev->tick < ent->base_tick) {
                continue;
            }
            if (ev->tick > cur) {
                uint64_t dt = ev->tick - cur;
                ZcHoloMat2 p = zc_holo_mat2_pow(ent->step_mat, dt);
                zc_holo_mat2_apply(p, s0, s1, &s0, &s1);
                world->lazy_jumps += 1u;
                world->eager_ticks_skipped += dt;
                cur = ev->tick;
            }
            zc_holo_apply_delta(ent->regime, ent->mod_p, ev->sign, ev->d0, ev->d1, &s0, &s1);
        }
        if (query_tick > cur) {
            uint64_t dt = query_tick - cur;
            ZcHoloMat2 p = zc_holo_mat2_pow(ent->step_mat, dt);
            zc_holo_mat2_apply(p, s0, s1, &s0, &s1);
            world->lazy_jumps += 1u;
            world->eager_ticks_skipped += dt;
        }
    }

    ent->last_observed_tick = query_tick;
    *out0 = s0;
    *out1 = s1;
    return ZC_HOLO_OK;
}

static inline int zc_holo_renormalize_gvt(ZcHoloWorld *world, uint64_t new_gvt_tick) {
    if (world == NULL || new_gvt_tick < world->gvt_tick) {
        return ZC_HOLO_ERR_ARG;
    }
    zc_holo_sort_events(world);

    /* Fold all events <= new_gvt_tick into entity checkpoints (exact!). */
    for (size_t eidx = 0u; eidx < world->num_entities; ++eidx) {
        ZcHoloEntity *ent = &world->entities[eidx];
        if (ent->base_tick >= new_gvt_tick) {
            continue;
        }
        uint64_t cur = ent->base_tick;
        int64_t s0 = ent->s0;
        int64_t s1 = ent->s1;
        if (ent->regime == ZC_HOLO_REGIME_ABELIAN) {
            for (size_t i = 0u; i < world->num_events; ++i) {
                const ZcHoloEvent *ev = &world->events[i];
                if (ev->tick > new_gvt_tick) {
                    break;
                }
                if (ev->entity_id == ent->entity_id && ev->tick >= ent->base_tick) {
                    zc_holo_apply_delta(ent->regime, ent->mod_p, ev->sign, ev->d0, ev->d1, &s0, &s1);
                }
            }
        } else {
            for (size_t i = 0u; i < world->num_events; ++i) {
                const ZcHoloEvent *ev = &world->events[i];
                if (ev->tick > new_gvt_tick) {
                    break;
                }
                if (ev->entity_id != ent->entity_id || ev->tick < ent->base_tick) {
                    continue;
                }
                if (ev->tick > cur) {
                    uint64_t dt = ev->tick - cur;
                    ZcHoloMat2 p = zc_holo_mat2_pow(ent->step_mat, dt);
                    zc_holo_mat2_apply(p, s0, s1, &s0, &s1);
                    world->lazy_jumps += 1u;
                    world->eager_ticks_skipped += dt;
                    cur = ev->tick;
                }
                zc_holo_apply_delta(ent->regime, ent->mod_p, ev->sign, ev->d0, ev->d1, &s0, &s1);
            }
            if (new_gvt_tick > cur) {
                uint64_t dt = new_gvt_tick - cur;
                ZcHoloMat2 p = zc_holo_mat2_pow(ent->step_mat, dt);
                zc_holo_mat2_apply(p, s0, s1, &s0, &s1);
                world->lazy_jumps += 1u;
                world->eager_ticks_skipped += dt;
            }
        }
        ent->s0 = s0;
        ent->s1 = s1;
        ent->base_tick = new_gvt_tick;
    }

    /* Compact event log in-place: drop all events with tick <= new_gvt_tick. */
    size_t keep = 0u;
    for (size_t i = 0u; i < world->num_events; ++i) {
        if (world->events[i].tick > new_gvt_tick) {
            world->events[keep++] = world->events[i];
        }
    }
    world->num_events = keep;
    world->gvt_tick = new_gvt_tick;
    return ZC_HOLO_OK;
}

/* =========================================================================
 * Regime 2: Honest Chaotic Fallback — Lazy 1D Past-Lightcone Evaluator
 *   Nonlinear Rule-30 (`left ^ (center | right)`) with c_sim = 1.
 *   Evaluates strictly the causal triangle feeding `(obs_x, dt)` (0 malloc!).
 * ========================================================================= */

static inline uint8_t zc_holo_rule30_step(uint8_t left, uint8_t center, uint8_t right) {
    return (uint8_t)((left ^ (center | right)) & 1u);
}

static inline int zc_holo_lightcone_eval_1d(
    const uint8_t *init,
    size_t grid_n,
    size_t obs_x,
    size_t dt,
    uint8_t *scratch_cur,
    uint8_t *scratch_next,
    size_t scratch_cap,
    uint8_t *out_cell,
    uint64_t *out_cells_evaluated
) {
    if (init == NULL || scratch_cur == NULL || scratch_next == NULL || out_cell == NULL) {
        return ZC_HOLO_ERR_ARG;
    }
    if (grid_n == 0u || obs_x >= grid_n) {
        return ZC_HOLO_ERR_ARG;
    }
    if (scratch_cap < grid_n) {
        return ZC_HOLO_ERR_SCRATCH;
    }
    if (dt == 0u) {
        *out_cell = (uint8_t)(init[obs_x] & 1u);
        if (out_cells_evaluated != NULL) {
            *out_cells_evaluated = 1u;
        }
        return ZC_HOLO_OK;
    }

    size_t lo = (obs_x > dt) ? (obs_x - dt) : 0u;
    size_t hi = (obs_x + dt < grid_n) ? (obs_x + dt) : (grid_n - 1u);
    /* Wrap-safe fallback when the cone wraps around periodic boundaries. */
    if (dt >= grid_n / 2u) {
        lo = 0u;
        hi = grid_n - 1u;
    }
    bool full_wrap = (lo == 0u && hi == grid_n - 1u && dt >= grid_n / 2u);
    if (full_wrap) {
        memcpy(scratch_cur, init, grid_n);
    } else {
        /* Copy only the base slice needed by the causal past lightcone. */
        size_t need_lo = (obs_x >= dt) ? (obs_x - dt) : (grid_n - (dt - obs_x));
        size_t span = 2u * dt + 1u;
        if (span > grid_n) {
            span = grid_n;
        }
        for (size_t k = 0u; k < span; ++k) {
            scratch_cur[k] = (uint8_t)(init[(need_lo + k) % grid_n] & 1u);
        }
        uint64_t evals = (uint64_t)span;
        size_t width = span;
        for (size_t t = 1u; t <= dt; ++t) {
            size_t next_w = width - 2u;
            for (size_t k = 0u; k < next_w; ++k) {
                scratch_next[k] = zc_holo_rule30_step(
                    scratch_cur[k],
                    scratch_cur[k + 1u],
                    scratch_cur[k + 2u]
                );
            }
            uint8_t *tmp = scratch_cur;
            scratch_cur = scratch_next;
            scratch_next = tmp;
            width = next_w;
            evals += (uint64_t)width;
        }
        *out_cell = scratch_cur[0];
        if (out_cells_evaluated != NULL) {
            *out_cells_evaluated = evals;
        }
        return ZC_HOLO_OK;
    }

    uint64_t evals = 0u;
    for (size_t t = 1u; t <= dt; ++t) {
        for (size_t x = 0u; x < grid_n; ++x) {
            size_t l = (x == 0u) ? (grid_n - 1u) : (x - 1u);
            size_t r = (x + 1u == grid_n) ? 0u : (x + 1u);
            scratch_next[x] = zc_holo_rule30_step(scratch_cur[l], scratch_cur[x], scratch_cur[r]);
        }
        uint8_t *tmp = scratch_cur;
        scratch_cur = scratch_next;
        scratch_next = tmp;
        evals += (uint64_t)grid_n;
    }
    *out_cell = scratch_cur[obs_x];
    if (out_cells_evaluated != NULL) {
        *out_cells_evaluated = evals;
    }
    return ZC_HOLO_OK;
}

/* =========================================================================
 * Regime 3: Deterministic Observer-Relative Lazy Collapse
 *   Arrival-order-independent greedy independent set on resource conflicts
 *   ordered by strict rank `(tick, entity_id)` (mirrors `ZcvidCausalFrontier`).
 * ========================================================================= */

typedef struct ZcHoloClaim {
    uint64_t tick;
    uint32_t entity_id;
    uint32_t resource_id;
} ZcHoloClaim;

static inline bool zc_holo_claim_rank_lt(const ZcHoloClaim *a, const ZcHoloClaim *b) {
    if (a->tick != b->tick) {
        return a->tick < b->tick;
    }
    if (a->entity_id != b->entity_id) {
        return a->entity_id < b->entity_id;
    }
    return a->resource_id < b->resource_id;
}

static inline int zc_holo_lazy_collapse_resolve(
    const ZcHoloClaim *claims,
    size_t n,
    size_t *order_scratch,
    uint8_t *chosen_out,
    size_t *out_accepted
) {
    if ((n > 0u && (claims == NULL || order_scratch == NULL || chosen_out == NULL))) {
        return ZC_HOLO_ERR_ARG;
    }
    for (size_t i = 0u; i < n; ++i) {
        order_scratch[i] = i;
        chosen_out[i] = 0u;
    }
    /* Sort indices by canonical deterministic rank (Shell sort, 0 malloc). */
    size_t gap = 1u;
    while (gap < n / 3u) {
        gap = gap * 3u + 1u;
    }
    while (gap >= 1u) {
        for (size_t i = gap; i < n; ++i) {
            size_t tmp = order_scratch[i];
            size_t j = i;
            while (j >= gap && zc_holo_claim_rank_lt(&claims[tmp], &claims[order_scratch[j - gap]])) {
                order_scratch[j] = order_scratch[j - gap];
                j -= gap;
            }
            order_scratch[j] = tmp;
        }
        gap /= 3u;
    }
    size_t accepted = 0u;
    for (size_t pos = 0u; pos < n; ++pos) {
        size_t idx = order_scratch[pos];
        uint32_t res_id = claims[idx].resource_id;
        bool blocked = false;
        for (size_t prev = 0u; prev < pos; ++prev) {
            size_t pidx = order_scratch[prev];
            if (chosen_out[pidx] != 0u && claims[pidx].resource_id == res_id) {
                blocked = true;
                break;
            }
        }
        if (!blocked) {
            chosen_out[idx] = 1u;
            accepted += 1u;
        }
    }
    if (out_accepted != NULL) {
        *out_accepted = accepted;
    }
    return ZC_HOLO_OK;
}

#ifdef __cplusplus
}
#endif

#endif /* ZCVID_HOLOGRAPHIC_EVAL_H */
