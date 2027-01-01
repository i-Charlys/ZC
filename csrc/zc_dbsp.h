#ifndef ZCVID_DBSP_H
#define ZCVID_DBSP_H

/**
 * @file zc_dbsp.h
 * @brief ZC 2.0 — Zero-Malloc Algebraic DBSP Engine on Flat Z-Sets.
 *
 * Strictly portable ISO C11 header-only implementation:
 *   - ZERO dynamic heap allocation (no malloc/calloc/realloc/free, no <stdlib.h>)
 *   - ZERO binary floating-point types or literals (100% exact integer math)
 *   - ZERO POSIX-only headers (portable GCC/Clang, macOS ARM64, Windows MSVC/MinGW)
 *   - Strict-aliasing safe under -O3 -Wall -Wextra -Werror -Wpedantic & UBSan+ASan
 *
 * Mathematical model checked in `lean4/ZcDbspAlgebra.lean`;
 * C11 implementation verified by tests & sanitizers:
 *   1. Fundamental Theorem of DBSP: I(D(s)) = s  and  D(I(d)) = d
 *   2. Linear Incrementality:       L^Δ(Δx) = L(Δx)
 *   3. Bilinear Leibniz Equi-Join:  (A ⋈ B)^Δ = (ΔA ⋈ B_{t-1}) + (A_{t-1} ⋈ ΔB) + (ΔA ⋈ ΔB)
 *   4. Chain Rule:                  (Q2 ∘ Q1)^Δ = Q2^Δ ∘ Q1^Δ
 *
 * Engines:
 *   - `ZcZSet`:          Flat power-of-2 open-addressing Z-Set (`key -> int32_t`,
 *                        optional `int64_t payload`) with zero-tombstone backward-shift
 *                        deletion on `weight == 0`.
 *   - `ZcDbspDelay`, `ZcDbspDiff`, `ZcDbspInteg`: Stream operators (`z^-1`, `D`, `I`).
 *   - `zc_dbsp_filter_delta`, `zc_dbsp_map_delta`, `ZcDbspGroupSum`: Exact O(|Δ|) linear ops.
 *   - `ZcDbspJoinState` + `ZcDbspJoinOut`: Exact Leibniz equi-join with AMAC software prefetching.
 *   - `ZcDbspReachState`: Exact incremental recursive graph reachability with Forest-Cut DRed
 *                        handling arbitrary cycles and `-1` edge/root retractions.
 *   - `ZcDbspMinMax`:    Honest O(log N) zero-malloc dual indexed min/max heap for non-invertible
 *                        `min`/`max` aggregates supporting arbitrary deletions.
 */

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <string.h>

#if defined(_MSC_VER) && !defined(__clang__)
#  if defined(_M_X64) || defined(_M_IX86)
#    include <xmmintrin.h>
#  elif defined(_M_ARM64)
#    include <arm64intr.h>
#  endif
#endif

#ifdef __cplusplus
extern "C" {
#endif

/* =========================================================================
 * Portable Compiler Helpers & Return Codes
 * ========================================================================= */

#ifndef ZC_DBSP_UNUSED
#  if defined(__GNUC__) || defined(__clang__)
#    define ZC_DBSP_UNUSED __attribute__((unused))
#  else
#    define ZC_DBSP_UNUSED
#  endif
#endif

#define ZC_DBSP_OK            0
#define ZC_DBSP_ERR_ARG       (-1)
#define ZC_DBSP_ERR_FULL      (-2)
#define ZC_DBSP_ERR_NOT_FOUND (-3)
#define ZC_DBSP_ERR_BOUNDS    (-4)
#define ZC_DBSP_ERR_OVERFLOW  (-5)

#define ZC_DBSP_NULL_IDX      UINT32_MAX
#define ZC_DBSP_AMAC_DIST     8u

#define ZC_ZSET_EMPTY         0u
#define ZC_ZSET_OCCUPIED      1u

static inline void zc_dbsp_prefetch_r(const void *ptr) {
#if defined(__GNUC__) || defined(__clang__)
    __builtin_prefetch(ptr, 0, 3);
#elif defined(_MSC_VER) && (defined(_M_X64) || defined(_M_IX86))
    _mm_prefetch((const char *)ptr, _MM_HINT_T0);
#elif defined(_MSC_VER) && defined(_M_ARM64)
    __prefetch(ptr);
#else
    (void)ptr;
#endif
}

static inline uint64_t zc_dbsp_hash64(uint64_t x) {
    x += UINT64_C(0x9E3779B97F4A7C15);
    x = (x ^ (x >> 30u)) * UINT64_C(0xBF58476D1CE4E5B9);
    x = (x ^ (x >> 27u)) * UINT64_C(0x94D049BB133111EB);
    return x ^ (x >> 31u);
}

static inline uint64_t zc_dbsp_hash_triple(
    uint64_t a,
    uint64_t b,
    uint64_t c
) {
    uint64_t h = zc_dbsp_hash64(a);
    h ^= zc_dbsp_hash64(b + UINT64_C(0x517CC1B727220A95));
    h = zc_dbsp_hash64(h ^ (c * UINT64_C(0x9E3779B97F4A7C15)));
    return h;
}

static inline bool zc_dbsp_is_pow2_u32(uint32_t x) {
    return (x >= 2u) && ((x & (x - 1u)) == 0u);
}

static inline size_t zc_dbsp_align_up(size_t n, size_t align) {
    return (n + (align - 1u)) & ~(align - 1u);
}

/* =========================================================================
 * 1. Flat Zero-Malloc Z-Set (`uint64_t key -> int32_t weight`, optional `int64_t payload`)
 * ========================================================================= */

typedef struct ZcZSetEntry {
    uint64_t key;
    int64_t  payload;
    int32_t  weight;
    uint8_t  state;
    uint8_t  pad[3];
} ZcZSetEntry;

typedef struct ZcZSet {
    ZcZSetEntry *entries;
    uint32_t     cap;
    uint32_t     mask;
    uint32_t     nnz;
    uint32_t     pad;
} ZcZSet;

static inline int zc_zset_init(
    ZcZSet *z,
    ZcZSetEntry *backing,
    uint32_t cap
) {
    if (z == NULL || backing == NULL || !zc_dbsp_is_pow2_u32(cap)) {
        return ZC_DBSP_ERR_ARG;
    }
    z->entries = backing;
    z->cap     = cap;
    z->mask    = cap - 1u;
    z->nnz     = 0u;
    z->pad     = 0u;
    memset(backing, 0, (size_t)cap * sizeof(ZcZSetEntry));
    return ZC_DBSP_OK;
}

static inline void zc_zset_clear(ZcZSet *z) {
    if (z == NULL || z->entries == NULL) {
        return;
    }
    memset(z->entries, 0, (size_t)z->cap * sizeof(ZcZSetEntry));
    z->nnz = 0u;
}

static inline uint32_t zc_zset_nnz(const ZcZSet *z) {
    return (z != NULL) ? z->nnz : 0u;
}

static inline void zc_zset_delete_slot(ZcZSet *z, uint32_t pos) {
    uint32_t mask = z->mask;
    uint32_t hole = pos;
    uint32_t cur  = (pos + 1u) & mask;
    while (z->entries[cur].state == ZC_ZSET_OCCUPIED) {
        uint32_t ideal     = (uint32_t)(zc_dbsp_hash64(z->entries[cur].key) & (uint64_t)mask);
        uint32_t dist_cur  = (cur - ideal) & mask;
        uint32_t dist_hole = (hole - ideal) & mask;
        if (dist_hole < dist_cur) {
            z->entries[hole] = z->entries[cur];
            hole = cur;
        }
        cur = (cur + 1u) & mask;
    }
    z->entries[hole].key     = 0u;
    z->entries[hole].payload = 0;
    z->entries[hole].weight  = 0;
    z->entries[hole].state   = ZC_ZSET_EMPTY;
    z->nnz--;
}

static inline int zc_zset_insert_internal(
    ZcZSet *z,
    uint64_t key,
    int64_t payload,
    bool has_payload,
    int32_t weight
) {
    uint32_t mask;
    uint32_t pos;
    uint32_t probe;

    if (z == NULL || z->entries == NULL || !zc_dbsp_is_pow2_u32(z->cap)) {
        return ZC_DBSP_ERR_ARG;
    }
    if (weight == 0) {
        return ZC_DBSP_OK;
    }

    mask = z->mask;
    pos  = (uint32_t)(zc_dbsp_hash64(key) & (uint64_t)mask);

    for (probe = 0u; probe < z->cap; ++probe) {
        ZcZSetEntry *e = &z->entries[pos];
        if (e->state == ZC_ZSET_EMPTY) {
            if (z->nnz + 1u >= z->cap) {
                return ZC_DBSP_ERR_FULL;
            }
            e->key     = key;
            e->payload = has_payload ? payload : 0;
            e->weight  = weight;
            e->state   = ZC_ZSET_OCCUPIED;
            z->nnz++;
            return ZC_DBSP_OK;
        }
        if (e->key == key) {
            int64_t nw = (int64_t)e->weight + (int64_t)weight;
            if (nw > (int64_t)INT32_MAX || nw < (int64_t)INT32_MIN) {
                return ZC_DBSP_ERR_OVERFLOW;
            }
            if (nw == 0) {
                zc_zset_delete_slot(z, pos);
                return ZC_DBSP_OK;
            }
            e->weight = (int32_t)nw;
            if (has_payload) {
                e->payload = payload;
            }
            return ZC_DBSP_OK;
        }
        pos = (pos + 1u) & mask;
    }
    return ZC_DBSP_ERR_FULL;
}

static inline int zc_zset_insert(
    ZcZSet *z,
    uint64_t key,
    int32_t weight
) {
    return zc_zset_insert_internal(z, key, 0, false, weight);
}

static inline int zc_zset_insert_payload(
    ZcZSet *z,
    uint64_t key,
    int64_t payload,
    int32_t weight
) {
    return zc_zset_insert_internal(z, key, payload, true, weight);
}

static inline int32_t zc_zset_get_weight(
    const ZcZSet *z,
    uint64_t key
) {
    uint32_t mask;
    uint32_t pos;
    uint32_t probe;

    if (z == NULL || z->entries == NULL || z->nnz == 0u) {
        return 0;
    }
    mask = z->mask;
    pos  = (uint32_t)(zc_dbsp_hash64(key) & (uint64_t)mask);

    for (probe = 0u; probe < z->cap; ++probe) {
        const ZcZSetEntry *e = &z->entries[pos];
        if (e->state == ZC_ZSET_EMPTY) {
            return 0;
        }
        if (e->key == key) {
            return e->weight;
        }
        pos = (pos + 1u) & mask;
    }
    return 0;
}

static inline bool zc_zset_get_payload(
    const ZcZSet *z,
    uint64_t key,
    int64_t *out_payload
) {
    uint32_t mask;
    uint32_t pos;
    uint32_t probe;

    if (z == NULL || z->entries == NULL || z->nnz == 0u) {
        return false;
    }
    mask = z->mask;
    pos  = (uint32_t)(zc_dbsp_hash64(key) & (uint64_t)mask);

    for (probe = 0u; probe < z->cap; ++probe) {
        const ZcZSetEntry *e = &z->entries[pos];
        if (e->state == ZC_ZSET_EMPTY) {
            return false;
        }
        if (e->key == key) {
            if (out_payload != NULL) {
                *out_payload = e->payload;
            }
            return true;
        }
        pos = (pos + 1u) & mask;
    }
    return false;
}

static inline int zc_zset_copy(ZcZSet *dst, const ZcZSet *src) {
    uint32_t i;
    if (dst == NULL || src == NULL || dst->entries == NULL || src->entries == NULL) {
        return ZC_DBSP_ERR_ARG;
    }
    if (dst == src) {
        return ZC_DBSP_OK;
    }
    if (dst->cap == src->cap) {
        memcpy(dst->entries, src->entries, (size_t)src->cap * sizeof(ZcZSetEntry));
        dst->nnz = src->nnz;
        return ZC_DBSP_OK;
    }
    zc_zset_clear(dst);
    for (i = 0u; i < src->cap; ++i) {
        const ZcZSetEntry *e = &src->entries[i];
        if (e->state == ZC_ZSET_OCCUPIED) {
            int rc = zc_zset_insert_payload(dst, e->key, e->payload, e->weight);
            if (rc != ZC_DBSP_OK) {
                return rc;
            }
        }
    }
    return ZC_DBSP_OK;
}

static inline int zc_zset_add_inplace(
    ZcZSet *dst,
    const ZcZSet *src
) {
    uint32_t i;
    if (dst == NULL || src == NULL || dst->entries == NULL || src->entries == NULL) {
        return ZC_DBSP_ERR_ARG;
    }
    if (dst == src) {
        for (i = 0u; i < dst->cap; ++i) {
            ZcZSetEntry *e = &dst->entries[i];
            if (e->state == ZC_ZSET_OCCUPIED) {
                int64_t nw = (int64_t)e->weight + (int64_t)e->weight;
                if (nw > (int64_t)INT32_MAX || nw < (int64_t)INT32_MIN) {
                    return ZC_DBSP_ERR_OVERFLOW;
                }
                e->weight = (int32_t)nw;
            }
        }
        return ZC_DBSP_OK;
    }
    for (i = 0u; i < src->cap; ++i) {
        const ZcZSetEntry *e = &src->entries[i];
        if (e->state == ZC_ZSET_OCCUPIED) {
            int rc = zc_zset_insert_internal(
                dst, e->key, e->payload, e->payload != 0, e->weight
            );
            if (rc != ZC_DBSP_OK) {
                return rc;
            }
        }
    }
    return ZC_DBSP_OK;
}

static inline int zc_zset_neg(ZcZSet *out, const ZcZSet *a) {
    uint32_t i;
    if (out == NULL || a == NULL || out->entries == NULL || a->entries == NULL) {
        return ZC_DBSP_ERR_ARG;
    }
    if (out == a) {
        for (i = 0u; i < out->cap; ++i) {
            ZcZSetEntry *e = &out->entries[i];
            if (e->state == ZC_ZSET_OCCUPIED) {
                if (e->weight == INT32_MIN) {
                    return ZC_DBSP_ERR_OVERFLOW;
                }
                e->weight = -e->weight;
            }
        }
        return ZC_DBSP_OK;
    }
    zc_zset_clear(out);
    for (i = 0u; i < a->cap; ++i) {
        const ZcZSetEntry *e = &a->entries[i];
        if (e->state == ZC_ZSET_OCCUPIED) {
            int rc;
            if (e->weight == INT32_MIN) {
                return ZC_DBSP_ERR_OVERFLOW;
            }
            rc = zc_zset_insert_payload(out, e->key, e->payload, -e->weight);
            if (rc != ZC_DBSP_OK) {
                return rc;
            }
        }
    }
    return ZC_DBSP_OK;
}

static inline int zc_zset_sub_inplace(
    ZcZSet *dst,
    const ZcZSet *src
) {
    uint32_t i;
    if (dst == NULL || src == NULL || dst->entries == NULL || src->entries == NULL) {
        return ZC_DBSP_ERR_ARG;
    }
    if (dst == src) {
        zc_zset_clear(dst);
        return ZC_DBSP_OK;
    }
    for (i = 0u; i < src->cap; ++i) {
        const ZcZSetEntry *e = &src->entries[i];
        if (e->state == ZC_ZSET_OCCUPIED) {
            int rc;
            if (e->weight == INT32_MIN) {
                return ZC_DBSP_ERR_OVERFLOW;
            }
            rc = zc_zset_insert_internal(
                dst, e->key, e->payload, e->payload != 0, -e->weight
            );
            if (rc != ZC_DBSP_OK) {
                return rc;
            }
        }
    }
    return ZC_DBSP_OK;
}

static inline int zc_zset_add(
    ZcZSet *out,
    const ZcZSet *a,
    const ZcZSet *b
) {
    int rc;
    if (out == NULL || a == NULL || b == NULL) {
        return ZC_DBSP_ERR_ARG;
    }
    if (out == a) {
        return zc_zset_add_inplace(out, b);
    }
    if (out == b) {
        return zc_zset_add_inplace(out, a);
    }
    rc = zc_zset_copy(out, a);
    if (rc != ZC_DBSP_OK) {
        return rc;
    }
    return zc_zset_add_inplace(out, b);
}

static inline int zc_zset_sub(
    ZcZSet *out,
    const ZcZSet *a,
    const ZcZSet *b
) {
    int rc;
    if (out == NULL || a == NULL || b == NULL) {
        return ZC_DBSP_ERR_ARG;
    }
    if (out == a) {
        return zc_zset_sub_inplace(out, b);
    }
    if (out == b) {
        rc = zc_zset_neg(out, b);
        if (rc != ZC_DBSP_OK) {
            return rc;
        }
        return zc_zset_add_inplace(out, a);
    }
    rc = zc_zset_copy(out, a);
    if (rc != ZC_DBSP_OK) {
        return rc;
    }
    return zc_zset_sub_inplace(out, b);
}

static inline bool zc_zset_equal(
    const ZcZSet *a,
    const ZcZSet *b
) {
    uint32_t i;
    if (a == NULL || b == NULL) {
        return false;
    }
    if (a->nnz != b->nnz) {
        return false;
    }
    for (i = 0u; i < a->cap; ++i) {
        const ZcZSetEntry *e = &a->entries[i];
        if (e->state == ZC_ZSET_OCCUPIED) {
            if (zc_zset_get_weight(b, e->key) != e->weight) {
                return false;
            }
        }
    }
    return true;
}

/* =========================================================================
 * 2. DBSP Stream Operators: Delay (z^-1), Diff (D), Integrate (I)
 * ========================================================================= */

typedef struct ZcDbspDelay {
    ZcZSet prev;
} ZcDbspDelay;

typedef struct ZcDbspDiff {
    ZcZSet prev;
} ZcDbspDiff;

typedef struct ZcDbspInteg {
    ZcZSet acc;
} ZcDbspInteg;

static inline int zc_dbsp_delay_init(
    ZcDbspDelay *d,
    ZcZSetEntry *backing,
    uint32_t cap
) {
    if (d == NULL) {
        return ZC_DBSP_ERR_ARG;
    }
    return zc_zset_init(&d->prev, backing, cap);
}

static inline void zc_dbsp_delay_reset(ZcDbspDelay *d) {
    if (d != NULL) {
        zc_zset_clear(&d->prev);
    }
}

static inline int zc_dbsp_delay_step(
    ZcDbspDelay *d,
    const ZcZSet *in_now,
    ZcZSet *out_prev
) {
    int rc;
    if (d == NULL || in_now == NULL || out_prev == NULL) {
        return ZC_DBSP_ERR_ARG;
    }
    rc = zc_zset_copy(out_prev, &d->prev);
    if (rc != ZC_DBSP_OK) {
        return rc;
    }
    return zc_zset_copy(&d->prev, in_now);
}

static inline int zc_dbsp_diff_init(
    ZcDbspDiff *d,
    ZcZSetEntry *backing,
    uint32_t cap
) {
    if (d == NULL) {
        return ZC_DBSP_ERR_ARG;
    }
    return zc_zset_init(&d->prev, backing, cap);
}

static inline void zc_dbsp_diff_reset(ZcDbspDiff *d) {
    if (d != NULL) {
        zc_zset_clear(&d->prev);
    }
}

static inline int zc_dbsp_diff_step(
    ZcDbspDiff *d,
    const ZcZSet *in_now,
    ZcZSet *out_delta
) {
    int rc;
    if (d == NULL || in_now == NULL || out_delta == NULL) {
        return ZC_DBSP_ERR_ARG;
    }
    rc = zc_zset_sub(out_delta, in_now, &d->prev);
    if (rc != ZC_DBSP_OK) {
        return rc;
    }
    return zc_zset_copy(&d->prev, in_now);
}

static inline int zc_dbsp_integ_init(
    ZcDbspInteg *ig,
    ZcZSetEntry *backing,
    uint32_t cap
) {
    if (ig == NULL) {
        return ZC_DBSP_ERR_ARG;
    }
    return zc_zset_init(&ig->acc, backing, cap);
}

static inline void zc_dbsp_integ_reset(ZcDbspInteg *ig) {
    if (ig != NULL) {
        zc_zset_clear(&ig->acc);
    }
}

static inline int zc_dbsp_integ_step(
    ZcDbspInteg *ig,
    const ZcZSet *in_delta,
    ZcZSet *out_state
) {
    int rc;
    if (ig == NULL || in_delta == NULL) {
        return ZC_DBSP_ERR_ARG;
    }
    rc = zc_zset_add_inplace(&ig->acc, in_delta);
    if (rc != ZC_DBSP_OK) {
        return rc;
    }
    if (out_state != NULL) {
        return zc_zset_copy(out_state, &ig->acc);
    }
    return ZC_DBSP_OK;
}

/* =========================================================================
 * 3. Linear Operators: Filter, Map, and Incremental GroupBy + Sum/Count
 *    Law: L^Δ(Δx) = L(Δx)  [exact O(|Δ|)]
 * ========================================================================= */

typedef bool (*ZcDbspPredFn)(uint64_t key, int64_t payload, void *ctx);

typedef void (*ZcDbspMapFn)(
    uint64_t in_key,
    int64_t in_payload,
    void *ctx,
    uint64_t *out_key,
    int64_t *out_payload
);

static inline int zc_dbsp_filter_delta(
    const ZcZSet *delta_in,
    ZcDbspPredFn pred,
    void *ctx,
    ZcZSet *delta_out
) {
    uint32_t i;
    if (delta_in == NULL || pred == NULL || delta_out == NULL) {
        return ZC_DBSP_ERR_ARG;
    }
    zc_zset_clear(delta_out);
    for (i = 0u; i < delta_in->cap; ++i) {
        const ZcZSetEntry *e = &delta_in->entries[i];
        if (e->state == ZC_ZSET_OCCUPIED) {
            if (pred(e->key, e->payload, ctx)) {
                int rc = zc_zset_insert_payload(
                    delta_out, e->key, e->payload, e->weight
                );
                if (rc != ZC_DBSP_OK) {
                    return rc;
                }
            }
        }
    }
    return ZC_DBSP_OK;
}

static inline int zc_dbsp_map_delta(
    const ZcZSet *delta_in,
    ZcDbspMapFn map_fn,
    void *ctx,
    ZcZSet *delta_out
) {
    uint32_t i;
    if (delta_in == NULL || map_fn == NULL || delta_out == NULL) {
        return ZC_DBSP_ERR_ARG;
    }
    zc_zset_clear(delta_out);
    for (i = 0u; i < delta_in->cap; ++i) {
        const ZcZSetEntry *e = &delta_in->entries[i];
        if (e->state == ZC_ZSET_OCCUPIED) {
            uint64_t out_key = 0u;
            int64_t  out_pay = 0;
            int      rc;
            map_fn(e->key, e->payload, ctx, &out_key, &out_pay);
            rc = zc_zset_insert_payload(delta_out, out_key, out_pay, e->weight);
            if (rc != ZC_DBSP_OK) {
                return rc;
            }
        }
    }
    return ZC_DBSP_OK;
}

typedef struct ZcDbspGroupDelta {
    uint64_t group_key;
    int64_t  value;
    int32_t  weight;
    uint32_t pad;
} ZcDbspGroupDelta;

typedef struct ZcDbspGroupAggEntry {
    uint64_t group_key;
    int64_t  sum;
    int64_t  count;
    uint8_t  state;
    uint8_t  pad[7];
} ZcDbspGroupAggEntry;

typedef struct ZcDbspGroupSum {
    ZcDbspGroupAggEntry *entries;
    uint32_t             cap;
    uint32_t             mask;
    uint32_t             active_groups;
    uint32_t             last_delta_count;
} ZcDbspGroupSum;

static inline int zc_dbsp_group_sum_init(
    ZcDbspGroupSum *gs,
    ZcDbspGroupAggEntry *backing,
    uint32_t cap
) {
    if (gs == NULL || backing == NULL || !zc_dbsp_is_pow2_u32(cap)) {
        return ZC_DBSP_ERR_ARG;
    }
    gs->entries          = backing;
    gs->cap              = cap;
    gs->mask             = cap - 1u;
    gs->active_groups    = 0u;
    gs->last_delta_count = 0u;
    memset(backing, 0, (size_t)cap * sizeof(ZcDbspGroupAggEntry));
    return ZC_DBSP_OK;
}

static inline void zc_dbsp_group_sum_clear(ZcDbspGroupSum *gs) {
    if (gs == NULL || gs->entries == NULL) {
        return;
    }
    memset(gs->entries, 0, (size_t)gs->cap * sizeof(ZcDbspGroupAggEntry));
    gs->active_groups    = 0u;
    gs->last_delta_count = 0u;
}

static inline void zc_dbsp_group_sum_delete_slot(
    ZcDbspGroupSum *gs,
    uint32_t pos
) {
    uint32_t mask = gs->mask;
    uint32_t hole = pos;
    uint32_t cur  = (pos + 1u) & mask;
    while (gs->entries[cur].state == ZC_ZSET_OCCUPIED) {
        uint32_t ideal     = (uint32_t)(zc_dbsp_hash64(gs->entries[cur].group_key) & (uint64_t)mask);
        uint32_t dist_cur  = (cur - ideal) & mask;
        uint32_t dist_hole = (hole - ideal) & mask;
        if (dist_hole < dist_cur) {
            gs->entries[hole] = gs->entries[cur];
            hole = cur;
        }
        cur = (cur + 1u) & mask;
    }
    gs->entries[hole].group_key = 0u;
    gs->entries[hole].sum       = 0;
    gs->entries[hole].count     = 0;
    gs->entries[hole].state     = ZC_ZSET_EMPTY;
    gs->active_groups--;
}

static inline bool zc_dbsp_mul_i64_checked(int64_t a, int64_t b, int64_t *out) {
    if (a == 0 || b == 0) {
        *out = 0;
        return true;
    }
    if ((a == -1 && b == INT64_MIN) || (b == -1 && a == INT64_MIN)) {
        return false;
    }
    if (a > 0) {
        if (b > 0) {
            if (a > INT64_MAX / b) { return false; }
        } else {
            if (b < INT64_MIN / a) { return false; }
        }
    } else {
        if (b > 0) {
            if (a < INT64_MIN / b) { return false; }
        } else {
            if (b < INT64_MAX / a) { return false; }
        }
    }
    *out = a * b;
    return true;
}

static inline bool zc_dbsp_add_i64_checked(int64_t a, int64_t b, int64_t *out) {
    if ((b > 0 && a > INT64_MAX - b) || (b < 0 && a < INT64_MIN - b)) {
        return false;
    }
    *out = a + b;
    return true;
}

static inline int zc_dbsp_group_sum_apply_one(
    ZcDbspGroupSum *gs,
    uint64_t group_key,
    int64_t value,
    int32_t weight
) {
    uint32_t mask;
    uint32_t pos;
    uint32_t probe;
    int64_t  d_count;
    int64_t  d_sum = 0;

    if (gs == NULL || gs->entries == NULL || !zc_dbsp_is_pow2_u32(gs->cap)) {
        return ZC_DBSP_ERR_ARG;
    }
    if (weight == 0) {
        return ZC_DBSP_OK;
    }

    d_count = (int64_t)weight;
    if (!zc_dbsp_mul_i64_checked((int64_t)weight, value, &d_sum)) {
        return ZC_DBSP_ERR_OVERFLOW;
    }
    mask    = gs->mask;
    pos     = (uint32_t)(zc_dbsp_hash64(group_key) & (uint64_t)mask);

    for (probe = 0u; probe < gs->cap; ++probe) {
        ZcDbspGroupAggEntry *e = &gs->entries[pos];
        if (e->state == ZC_ZSET_EMPTY) {
            if (gs->active_groups + 1u >= gs->cap) {
                return ZC_DBSP_ERR_FULL;
            }
            e->group_key = group_key;
            e->sum       = d_sum;
            e->count     = d_count;
            e->state     = ZC_ZSET_OCCUPIED;
            gs->active_groups++;
            return ZC_DBSP_OK;
        }
        if (e->group_key == group_key) {
            int64_t new_sum = 0;
            int64_t new_count = 0;
            if (!zc_dbsp_add_i64_checked(e->sum, d_sum, &new_sum) ||
                !zc_dbsp_add_i64_checked(e->count, d_count, &new_count)) {
                return ZC_DBSP_ERR_OVERFLOW;
            }
            e->sum   = new_sum;
            e->count = new_count;
            if (e->count == 0 && e->sum == 0) {
                zc_dbsp_group_sum_delete_slot(gs, pos);
            }
            return ZC_DBSP_OK;
        }
        pos = (pos + 1u) & mask;
    }
    return ZC_DBSP_ERR_FULL;
}

/* A view without `group_by` holds one group: replace it by totals computed
 * from scratch. */
static inline void zc_dbsp_group_sum_set_only(ZcDbspGroupSum *gs, uint64_t group_key, int64_t sum, int64_t count) {
    ZcDbspGroupAggEntry *e = &gs->entries[(uint32_t)(zc_dbsp_hash64(group_key) & (uint64_t)gs->mask)];
    bool live = count != 0 || sum != 0;
    e->group_key = live ? group_key : 0u;
    e->sum = sum;
    e->count = count;
    e->state = live ? ZC_ZSET_OCCUPIED : ZC_ZSET_EMPTY;
    gs->active_groups = live ? 1u : 0u;
}

static inline int zc_dbsp_group_sum_step(
    ZcDbspGroupSum *gs,
    const ZcDbspGroupDelta *deltas,
    uint32_t delta_len
) {
    uint32_t i;
    if (gs == NULL || (delta_len > 0u && deltas == NULL)) {
        return ZC_DBSP_ERR_ARG;
    }
    gs->last_delta_count = delta_len;
    for (i = 0u; i < delta_len; ++i) {
        int rc;
        if (i + ZC_DBSP_AMAC_DIST < delta_len) {
            uint32_t pf_pos = (uint32_t)(
                zc_dbsp_hash64(deltas[i + ZC_DBSP_AMAC_DIST].group_key) & (uint64_t)gs->mask
            );
            zc_dbsp_prefetch_r(&gs->entries[pf_pos]);
        }
        rc = zc_dbsp_group_sum_apply_one(
            gs, deltas[i].group_key, deltas[i].value, deltas[i].weight
        );
        if (rc != ZC_DBSP_OK) {
            return rc;
        }
    }
    return ZC_DBSP_OK;
}

static inline bool zc_dbsp_group_sum_get(
    const ZcDbspGroupSum *gs,
    uint64_t group_key,
    int64_t *out_sum,
    int64_t *out_count
) {
    uint32_t mask;
    uint32_t pos;
    uint32_t probe;

    if (out_sum != NULL) {
        *out_sum = 0;
    }
    if (out_count != NULL) {
        *out_count = 0;
    }
    if (gs == NULL || gs->entries == NULL || gs->active_groups == 0u) {
        return false;
    }

    mask = gs->mask;
    pos  = (uint32_t)(zc_dbsp_hash64(group_key) & (uint64_t)mask);

    for (probe = 0u; probe < gs->cap; ++probe) {
        const ZcDbspGroupAggEntry *e = &gs->entries[pos];
        if (e->state == ZC_ZSET_EMPTY) {
            return false;
        }
        if (e->group_key == group_key) {
            if (out_sum != NULL) {
                *out_sum = e->sum;
            }
            if (out_count != NULL) {
                *out_count = e->count;
            }
            return true;
        }
        pos = (pos + 1u) & mask;
    }
    return false;
}

static inline int64_t zc_dbsp_group_sum_get_sum(
    const ZcDbspGroupSum *gs,
    uint64_t group_key
) {
    int64_t s = 0;
    (void)zc_dbsp_group_sum_get(gs, group_key, &s, NULL);
    return s;
}

static inline int64_t zc_dbsp_group_sum_get_count(
    const ZcDbspGroupSum *gs,
    uint64_t group_key
) {
    int64_t c = 0;
    (void)zc_dbsp_group_sum_get(gs, group_key, NULL, &c);
    return c;
}

static inline uint32_t zc_dbsp_group_sum_active_groups(
    const ZcDbspGroupSum *gs
) {
    return (gs != NULL) ? gs->active_groups : 0u;
}

static inline bool zc_dbsp_group_sum_equal(
    const ZcDbspGroupSum *a,
    const ZcDbspGroupSum *b
) {
    uint32_t i;
    if (a == NULL || b == NULL) {
        return false;
    }
    if (a->active_groups != b->active_groups) {
        return false;
    }
    for (i = 0u; i < a->cap; ++i) {
        const ZcDbspGroupAggEntry *e = &a->entries[i];
        if (e->state == ZC_ZSET_OCCUPIED) {
            int64_t bs = 0;
            int64_t bc = 0;
            if (!zc_dbsp_group_sum_get(b, e->group_key, &bs, &bc)) {
                return false;
            }
            if (bs != e->sum || bc != e->count) {
                return false;
            }
        }
    }
    return true;
}

/* =========================================================================
 * 4. Bilinear Equi-Join — Exact Leibniz Rule with AMAC Software Prefetching
 *    Law: (A ⋈ B)^Δ = (ΔA ⋈ B_{t-1}) + (A_{t-1} ⋈ ΔB) + (ΔA ⋈ ΔB)
 *                   = (ΔA ⋈ B_{t-1}) + (A_t ⋈ ΔB)
 * ========================================================================= */

typedef struct ZcDbspJoinTuple {
    uint64_t join_key;
    uint64_t row_id;
    int32_t  weight;
    uint32_t pad;
} ZcDbspJoinTuple;

typedef struct ZcDbspJoinNode {
    uint64_t join_key;
    uint64_t row_id;
    int32_t  weight;
    uint32_t next;
    uint32_t prev;
    uint32_t bucket;
} ZcDbspJoinNode;

typedef struct ZcDbspJoinIndex {
    uint32_t       *buckets;
    uint32_t        bucket_cap;
    uint32_t        bucket_mask;
    uint32_t        node_cap;
    ZcDbspJoinNode *nodes;
    uint32_t        used_hw;
    uint32_t        free_head;
    uint32_t        active_tuples;
    uint32_t        pad;
} ZcDbspJoinIndex;

typedef struct ZcDbspJoinState {
    ZcDbspJoinIndex idx_a;
    ZcDbspJoinIndex idx_b;
    uint64_t        total_probes;
    uint32_t        last_delta_out;
    uint32_t        pad;
} ZcDbspJoinState;

typedef struct ZcDbspJoinOutEntry {
    uint64_t join_key;
    uint64_t row_a;
    uint64_t row_b;
    int32_t  weight;
    uint8_t  state;
    uint8_t  pad[3];
} ZcDbspJoinOutEntry;

typedef struct ZcDbspJoinOut {
    ZcDbspJoinOutEntry *entries;
    uint32_t            cap;
    uint32_t            mask;
    uint32_t            nnz;
    uint32_t            pad;
} ZcDbspJoinOut;

static inline int zc_dbsp_join_index_init(
    ZcDbspJoinIndex *idx,
    uint32_t *buckets,
    uint32_t bucket_cap,
    ZcDbspJoinNode *nodes,
    uint32_t node_cap
) {
    uint32_t i;
    if (idx == NULL || buckets == NULL || nodes == NULL ||
        !zc_dbsp_is_pow2_u32(bucket_cap) || node_cap == 0u) {
        return ZC_DBSP_ERR_ARG;
    }
    idx->buckets       = buckets;
    idx->bucket_cap    = bucket_cap;
    idx->bucket_mask   = bucket_cap - 1u;
    idx->nodes         = nodes;
    idx->node_cap      = node_cap;
    idx->used_hw       = 0u;
    idx->free_head     = ZC_DBSP_NULL_IDX;
    idx->active_tuples = 0u;
    idx->pad           = 0u;
    for (i = 0u; i < bucket_cap; ++i) {
        buckets[i] = ZC_DBSP_NULL_IDX;
    }
    return ZC_DBSP_OK;
}

static inline void zc_dbsp_join_index_clear(ZcDbspJoinIndex *idx) {
    uint32_t i;
    if (idx == NULL || idx->buckets == NULL) {
        return;
    }
    for (i = 0u; i < idx->bucket_cap; ++i) {
        idx->buckets[i] = ZC_DBSP_NULL_IDX;
    }
    idx->used_hw       = 0u;
    idx->free_head     = ZC_DBSP_NULL_IDX;
    idx->active_tuples = 0u;
}

static inline int zc_dbsp_join_index_apply(
    ZcDbspJoinIndex *idx,
    uint64_t join_key,
    uint64_t row_id,
    int32_t weight
) {
    uint32_t b;
    uint32_t cur;
    uint32_t alloc_idx;

    if (idx == NULL || idx->buckets == NULL || idx->nodes == NULL) {
        return ZC_DBSP_ERR_ARG;
    }
    if (weight == 0) {
        return ZC_DBSP_OK;
    }

    b   = (uint32_t)(zc_dbsp_hash64(join_key) & (uint64_t)idx->bucket_mask);
    cur = idx->buckets[b];

    while (cur != ZC_DBSP_NULL_IDX) {
        ZcDbspJoinNode *n = &idx->nodes[cur];
        if (n->join_key == join_key && n->row_id == row_id) {
            int64_t nw = (int64_t)n->weight + (int64_t)weight;
            if (nw > (int64_t)INT32_MAX || nw < (int64_t)INT32_MIN) {
                return ZC_DBSP_ERR_OVERFLOW;
            }
            if (nw == 0) {
                /* O(1) doubly-linked unlink + push onto free list */
                if (n->prev != ZC_DBSP_NULL_IDX) {
                    idx->nodes[n->prev].next = n->next;
                } else {
                    idx->buckets[n->bucket] = n->next;
                }
                if (n->next != ZC_DBSP_NULL_IDX) {
                    idx->nodes[n->next].prev = n->prev;
                }
                n->next        = idx->free_head;
                n->prev        = ZC_DBSP_NULL_IDX;
                n->weight      = 0;
                idx->free_head = cur;
                idx->active_tuples--;
            } else {
                n->weight = (int32_t)nw;
            }
            return ZC_DBSP_OK;
        }
        cur = n->next;
    }

    /* Not found: allocate node from free list or bump pool */
    if (idx->free_head != ZC_DBSP_NULL_IDX) {
        alloc_idx      = idx->free_head;
        idx->free_head = idx->nodes[alloc_idx].next;
    } else if (idx->used_hw < idx->node_cap) {
        alloc_idx = idx->used_hw++;
    } else {
        return ZC_DBSP_ERR_FULL;
    }

    idx->nodes[alloc_idx].join_key = join_key;
    idx->nodes[alloc_idx].row_id   = row_id;
    idx->nodes[alloc_idx].weight   = weight;
    idx->nodes[alloc_idx].bucket   = b;
    idx->nodes[alloc_idx].prev     = ZC_DBSP_NULL_IDX;
    idx->nodes[alloc_idx].next     = idx->buckets[b];
    if (idx->buckets[b] != ZC_DBSP_NULL_IDX) {
        idx->nodes[idx->buckets[b]].prev = alloc_idx;
    }
    idx->buckets[b] = alloc_idx;
    idx->active_tuples++;
    return ZC_DBSP_OK;
}

static inline int zc_dbsp_join_state_init(
    ZcDbspJoinState *st,
    uint32_t *buckets_a,
    uint32_t bucket_cap_a,
    ZcDbspJoinNode *nodes_a,
    uint32_t node_cap_a,
    uint32_t *buckets_b,
    uint32_t bucket_cap_b,
    ZcDbspJoinNode *nodes_b,
    uint32_t node_cap_b
) {
    int rc;
    if (st == NULL) {
        return ZC_DBSP_ERR_ARG;
    }
    rc = zc_dbsp_join_index_init(&st->idx_a, buckets_a, bucket_cap_a, nodes_a, node_cap_a);
    if (rc != ZC_DBSP_OK) {
        return rc;
    }
    rc = zc_dbsp_join_index_init(&st->idx_b, buckets_b, bucket_cap_b, nodes_b, node_cap_b);
    if (rc != ZC_DBSP_OK) {
        return rc;
    }
    st->total_probes   = 0u;
    st->last_delta_out = 0u;
    st->pad            = 0u;
    return ZC_DBSP_OK;
}

static inline int zc_dbsp_join_out_init(
    ZcDbspJoinOut *out,
    ZcDbspJoinOutEntry *backing,
    uint32_t cap
) {
    if (out == NULL || backing == NULL || !zc_dbsp_is_pow2_u32(cap)) {
        return ZC_DBSP_ERR_ARG;
    }
    out->entries = backing;
    out->cap     = cap;
    out->mask    = cap - 1u;
    out->nnz     = 0u;
    out->pad     = 0u;
    memset(backing, 0, (size_t)cap * sizeof(ZcDbspJoinOutEntry));
    return ZC_DBSP_OK;
}

static inline void zc_dbsp_join_out_clear(ZcDbspJoinOut *out) {
    if (out == NULL || out->entries == NULL) {
        return;
    }
    memset(out->entries, 0, (size_t)out->cap * sizeof(ZcDbspJoinOutEntry));
    out->nnz = 0u;
}

static inline uint32_t zc_dbsp_join_out_nnz(const ZcDbspJoinOut *out) {
    return (out != NULL) ? out->nnz : 0u;
}

static inline void zc_dbsp_join_out_delete_slot(
    ZcDbspJoinOut *out,
    uint32_t pos
) {
    uint32_t mask = out->mask;
    uint32_t hole = pos;
    uint32_t cur  = (pos + 1u) & mask;
    while (out->entries[cur].state == ZC_ZSET_OCCUPIED) {
        uint32_t ideal = (uint32_t)(
            zc_dbsp_hash_triple(
                out->entries[cur].join_key,
                out->entries[cur].row_a,
                out->entries[cur].row_b
            ) & (uint64_t)mask
        );
        uint32_t dist_cur  = (cur - ideal) & mask;
        uint32_t dist_hole = (hole - ideal) & mask;
        if (dist_hole < dist_cur) {
            out->entries[hole] = out->entries[cur];
            hole = cur;
        }
        cur = (cur + 1u) & mask;
    }
    out->entries[hole].join_key = 0u;
    out->entries[hole].row_a    = 0u;
    out->entries[hole].row_b    = 0u;
    out->entries[hole].weight   = 0;
    out->entries[hole].state    = ZC_ZSET_EMPTY;
    out->nnz--;
}

static inline int zc_dbsp_join_out_insert(
    ZcDbspJoinOut *out,
    uint64_t join_key,
    uint64_t row_a,
    uint64_t row_b,
    int32_t weight
) {
    uint32_t mask;
    uint32_t pos;
    uint32_t probe;

    if (out == NULL || out->entries == NULL || !zc_dbsp_is_pow2_u32(out->cap)) {
        return ZC_DBSP_ERR_ARG;
    }
    if (weight == 0) {
        return ZC_DBSP_OK;
    }

    mask = out->mask;
    pos  = (uint32_t)(zc_dbsp_hash_triple(join_key, row_a, row_b) & (uint64_t)mask);

    for (probe = 0u; probe < out->cap; ++probe) {
        ZcDbspJoinOutEntry *e = &out->entries[pos];
        if (e->state == ZC_ZSET_EMPTY) {
            if (out->nnz + 1u >= out->cap) {
                return ZC_DBSP_ERR_FULL;
            }
            e->join_key = join_key;
            e->row_a    = row_a;
            e->row_b    = row_b;
            e->weight   = weight;
            e->state    = ZC_ZSET_OCCUPIED;
            out->nnz++;
            return ZC_DBSP_OK;
        }
        if (e->join_key == join_key && e->row_a == row_a && e->row_b == row_b) {
            int64_t nw = (int64_t)e->weight + (int64_t)weight;
            if (nw > (int64_t)INT32_MAX || nw < (int64_t)INT32_MIN) {
                return ZC_DBSP_ERR_OVERFLOW;
            }
            if (nw == 0) {
                zc_dbsp_join_out_delete_slot(out, pos);
            } else {
                e->weight = (int32_t)nw;
            }
            return ZC_DBSP_OK;
        }
        pos = (pos + 1u) & mask;
    }
    return ZC_DBSP_ERR_FULL;
}

static inline int32_t zc_dbsp_join_out_get_weight(
    const ZcDbspJoinOut *out,
    uint64_t join_key,
    uint64_t row_a,
    uint64_t row_b
) {
    uint32_t mask;
    uint32_t pos;
    uint32_t probe;

    if (out == NULL || out->entries == NULL || out->nnz == 0u) {
        return 0;
    }
    mask = out->mask;
    pos  = (uint32_t)(zc_dbsp_hash_triple(join_key, row_a, row_b) & (uint64_t)mask);

    for (probe = 0u; probe < out->cap; ++probe) {
        const ZcDbspJoinOutEntry *e = &out->entries[pos];
        if (e->state == ZC_ZSET_EMPTY) {
            return 0;
        }
        if (e->join_key == join_key && e->row_a == row_a && e->row_b == row_b) {
            return e->weight;
        }
        pos = (pos + 1u) & mask;
    }
    return 0;
}

static inline int zc_dbsp_join_out_apply(
    ZcDbspJoinOut *acc,
    const ZcDbspJoinOut *delta
) {
    uint32_t i;
    if (acc == NULL || delta == NULL || acc->entries == NULL || delta->entries == NULL) {
        return ZC_DBSP_ERR_ARG;
    }
    for (i = 0u; i < delta->cap; ++i) {
        const ZcDbspJoinOutEntry *e = &delta->entries[i];
        if (e->state == ZC_ZSET_OCCUPIED) {
            int rc = zc_dbsp_join_out_insert(
                acc, e->join_key, e->row_a, e->row_b, e->weight
            );
            if (rc != ZC_DBSP_OK) {
                return rc;
            }
        }
    }
    return ZC_DBSP_OK;
}

static inline bool zc_dbsp_join_out_equal(
    const ZcDbspJoinOut *a,
    const ZcDbspJoinOut *b
) {
    uint32_t i;
    if (a == NULL || b == NULL) {
        return false;
    }
    if (a->nnz != b->nnz) {
        return false;
    }
    for (i = 0u; i < a->cap; ++i) {
        const ZcDbspJoinOutEntry *e = &a->entries[i];
        if (e->state == ZC_ZSET_OCCUPIED) {
            if (zc_dbsp_join_out_get_weight(b, e->join_key, e->row_a, e->row_b) != e->weight) {
                return false;
            }
        }
    }
    return true;
}

static inline int zc_dbsp_join_probe_side_amac(
    const ZcDbspJoinIndex *probe_idx,
    const ZcDbspJoinTuple *deltas,
    uint32_t delta_len,
    bool delta_is_left,
    ZcDbspJoinOut *out_delta_join,
    uint64_t *probe_counter
) {
    uint32_t i;
    uint32_t warmup;

    if (delta_len == 0u) {
        return ZC_DBSP_OK;
    }

    /* Stage 0 AMAC warmup: prefetch first K bucket heads */
    warmup = (delta_len < ZC_DBSP_AMAC_DIST) ? delta_len : ZC_DBSP_AMAC_DIST;
    for (i = 0u; i < warmup; ++i) {
        uint32_t hb = (uint32_t)(
            zc_dbsp_hash64(deltas[i].join_key) & (uint64_t)probe_idx->bucket_mask
        );
        zc_dbsp_prefetch_r(&probe_idx->buckets[hb]);
    }

    for (i = 0u; i < delta_len; ++i) {
        uint32_t hb;
        uint32_t cur;

        /* AMAC Stage 1: prefetch bucket head K iterations ahead */
        if (i + ZC_DBSP_AMAC_DIST < delta_len) {
            uint32_t h_ahead = (uint32_t)(
                zc_dbsp_hash64(deltas[i + ZC_DBSP_AMAC_DIST].join_key) &
                (uint64_t)probe_idx->bucket_mask
            );
            zc_dbsp_prefetch_r(&probe_idx->buckets[h_ahead]);
        }

        /* AMAC Stage 2: prefetch first chain node 2 iterations ahead */
        if (i + 2u < delta_len) {
            uint32_t h2 = (uint32_t)(
                zc_dbsp_hash64(deltas[i + 2u].join_key) &
                (uint64_t)probe_idx->bucket_mask
            );
            uint32_t head2 = probe_idx->buckets[h2];
            if (head2 != ZC_DBSP_NULL_IDX) {
                zc_dbsp_prefetch_r(&probe_idx->nodes[head2]);
            }
        }

        if (deltas[i].weight == 0) {
            continue;
        }

        hb  = (uint32_t)(
            zc_dbsp_hash64(deltas[i].join_key) & (uint64_t)probe_idx->bucket_mask
        );
        cur = probe_idx->buckets[hb];
        if (probe_counter != NULL) {
            (*probe_counter)++;
        }

        while (cur != ZC_DBSP_NULL_IDX) {
            const ZcDbspJoinNode *n = &probe_idx->nodes[cur];
            if (n->next != ZC_DBSP_NULL_IDX) {
                zc_dbsp_prefetch_r(&probe_idx->nodes[n->next]);
            }
            if (n->join_key == deltas[i].join_key) {
                int64_t prod = (int64_t)deltas[i].weight * (int64_t)n->weight;
                int     rc;
                if (prod > (int64_t)INT32_MAX || prod < (int64_t)INT32_MIN) {
                    return ZC_DBSP_ERR_OVERFLOW;
                }
                if (delta_is_left) {
                    rc = zc_dbsp_join_out_insert(
                        out_delta_join,
                        deltas[i].join_key,
                        deltas[i].row_id,
                        n->row_id,
                        (int32_t)prod
                    );
                } else {
                    rc = zc_dbsp_join_out_insert(
                        out_delta_join,
                        deltas[i].join_key,
                        n->row_id,
                        deltas[i].row_id,
                        (int32_t)prod
                    );
                }
                if (rc != ZC_DBSP_OK) {
                    return rc;
                }
            }
            cur = n->next;
        }
    }
    return ZC_DBSP_OK;
}

/**
 * Exact DBSP Leibniz Equi-Join step:
 *   1. Emit ΔA ⋈ B_{t-1}
 *   2. Advance index A: A_t = A_{t-1} + ΔA
 *   3. Emit A_t ⋈ ΔB  (= (A_{t-1} ⋈ ΔB) + (ΔA ⋈ ΔB))
 *   4. Advance index B: B_t = B_{t-1} + ΔB
 * Total emitted delta = (ΔA ⋈ B_{t-1}) + (A_{t-1} ⋈ ΔB) + (ΔA ⋈ ΔB) in O(|ΔA|·deg + |ΔB|·deg).
 */
static inline int zc_dbsp_join_step(
    ZcDbspJoinState *st,
    const ZcDbspJoinTuple *delta_a,
    uint32_t delta_a_len,
    const ZcDbspJoinTuple *delta_b,
    uint32_t delta_b_len,
    ZcDbspJoinOut *out_delta_join
) {
    uint32_t i;
    int      rc;

    if (st == NULL || out_delta_join == NULL ||
        (delta_a_len > 0u && delta_a == NULL) ||
        (delta_b_len > 0u && delta_b == NULL)) {
        return ZC_DBSP_ERR_ARG;
    }

    zc_dbsp_join_out_clear(out_delta_join);

    /* Term 1: ΔA ⋈ B_{t-1} */
    rc = zc_dbsp_join_probe_side_amac(
        &st->idx_b, delta_a, delta_a_len, true, out_delta_join, &st->total_probes
    );
    if (rc != ZC_DBSP_OK) {
        return rc;
    }

    /* Update A: A_t = A_{t-1} + ΔA */
    for (i = 0u; i < delta_a_len; ++i) {
        rc = zc_dbsp_join_index_apply(
            &st->idx_a, delta_a[i].join_key, delta_a[i].row_id, delta_a[i].weight
        );
        if (rc != ZC_DBSP_OK) {
            return rc;
        }
    }

    /* Terms 2 + 3: A_t ⋈ ΔB = (A_{t-1} ⋈ ΔB) + (ΔA ⋈ ΔB) */
    rc = zc_dbsp_join_probe_side_amac(
        &st->idx_a, delta_b, delta_b_len, false, out_delta_join, &st->total_probes
    );
    if (rc != ZC_DBSP_OK) {
        return rc;
    }

    /* Update B: B_t = B_{t-1} + ΔB */
    for (i = 0u; i < delta_b_len; ++i) {
        rc = zc_dbsp_join_index_apply(
            &st->idx_b, delta_b[i].join_key, delta_b[i].row_id, delta_b[i].weight
        );
        if (rc != ZC_DBSP_OK) {
            return rc;
        }
    }

    st->last_delta_out = out_delta_join->nnz;
    return ZC_DBSP_OK;
}

/* =========================================================================
 * 5. Incremental Recursive Fixpoint — Graph Reachability with `-1` Retraction
 *    Forest-Cut DRed: 100% exact on arbitrary cyclic directed graphs!
 * ========================================================================= */

typedef struct ZcDbspReachEdge {
    uint32_t src;
    uint32_t dst;
    int32_t  weight;
    uint32_t out_next;
    uint32_t out_prev;
    uint32_t in_next;
    uint32_t in_prev;
    uint32_t pad;
} ZcDbspReachEdge;

typedef struct ZcDbspReachState {
    uint32_t         num_nodes;
    uint32_t         edge_cap;
    uint32_t         edge_used_hw;
    uint32_t         edge_free_head;
    uint32_t         active_edges;
    uint32_t         reachable_count;
    uint32_t        *out_head;
    uint32_t        *in_head;
    uint32_t        *parent;
    uint32_t        *queue;
    uint32_t        *suspect;
    uint8_t         *is_root;
    uint8_t         *reachable;
    uint8_t         *in_suspect;
    ZcDbspReachEdge *edges;
} ZcDbspReachState;

static inline size_t zc_dbsp_reach_required_bytes(
    uint32_t num_nodes,
    uint32_t edge_cap
) {
    size_t off = 0u;
    size_t n   = (size_t)num_nodes;
    size_t e   = (size_t)edge_cap;
    off = zc_dbsp_align_up(off, 8u) + e * sizeof(ZcDbspReachEdge);
    off = zc_dbsp_align_up(off, 4u) + n * sizeof(uint32_t); /* out_head */
    off = zc_dbsp_align_up(off, 4u) + n * sizeof(uint32_t); /* in_head */
    off = zc_dbsp_align_up(off, 4u) + n * sizeof(uint32_t); /* parent */
    off = zc_dbsp_align_up(off, 4u) + n * sizeof(uint32_t); /* queue */
    off = zc_dbsp_align_up(off, 4u) + n * sizeof(uint32_t); /* suspect */
    off = zc_dbsp_align_up(off, 1u) + n * sizeof(uint8_t);  /* is_root */
    off = zc_dbsp_align_up(off, 1u) + n * sizeof(uint8_t);  /* reachable */
    off = zc_dbsp_align_up(off, 1u) + n * sizeof(uint8_t);  /* in_suspect */
    off = zc_dbsp_align_up(off, 8u) + 8u; /* alignment headroom */
    return off;
}

static inline int zc_dbsp_reach_init(
    ZcDbspReachState *st,
    uint32_t num_nodes,
    uint32_t edge_cap,
    uint8_t *backing,
    size_t backing_bytes
) {
    size_t    req;
    size_t    off = 0u;
    size_t    n   = (size_t)num_nodes;
    size_t    e   = (size_t)edge_cap;
    uintptr_t raw_addr;
    size_t    align_pad;
    uint8_t  *abuf;
    uint32_t  i;

    if (st == NULL || backing == NULL || num_nodes == 0u || edge_cap == 0u) {
        return ZC_DBSP_ERR_ARG;
    }
    req = zc_dbsp_reach_required_bytes(num_nodes, edge_cap);
    if (backing_bytes < req) {
        return ZC_DBSP_ERR_BOUNDS;
    }

    raw_addr  = (uintptr_t)backing;
    align_pad = (size_t)(((raw_addr + 7u) & ~(uintptr_t)7u) - raw_addr);
    abuf      = backing + align_pad;

    memset(abuf, 0, req - 8u);

    off = zc_dbsp_align_up(off, 8u);
    st->edges = (ZcDbspReachEdge *)(void *)(abuf + off);
    off += e * sizeof(ZcDbspReachEdge);

    off = zc_dbsp_align_up(off, 4u);
    st->out_head = (uint32_t *)(void *)(abuf + off);
    off += n * sizeof(uint32_t);

    off = zc_dbsp_align_up(off, 4u);
    st->in_head = (uint32_t *)(void *)(abuf + off);
    off += n * sizeof(uint32_t);

    off = zc_dbsp_align_up(off, 4u);
    st->parent = (uint32_t *)(void *)(abuf + off);
    off += n * sizeof(uint32_t);

    off = zc_dbsp_align_up(off, 4u);
    st->queue = (uint32_t *)(void *)(abuf + off);
    off += n * sizeof(uint32_t);

    off = zc_dbsp_align_up(off, 4u);
    st->suspect = (uint32_t *)(void *)(abuf + off);
    off += n * sizeof(uint32_t);

    st->is_root = abuf + off;
    off += n;

    st->reachable = abuf + off;
    off += n;

    st->in_suspect = abuf + off;

    st->num_nodes       = num_nodes;
    st->edge_cap        = edge_cap;
    st->edge_used_hw    = 0u;
    st->edge_free_head  = ZC_DBSP_NULL_IDX;
    st->active_edges    = 0u;
    st->reachable_count = 0u;

    for (i = 0u; i < num_nodes; ++i) {
        st->out_head[i] = ZC_DBSP_NULL_IDX;
        st->in_head[i]  = ZC_DBSP_NULL_IDX;
        st->parent[i]   = ZC_DBSP_NULL_IDX;
    }
    return ZC_DBSP_OK;
}

static inline int zc_dbsp_reach_forward_propagate(
    ZcDbspReachState *st,
    uint32_t start_node,
    uint32_t start_parent,
    ZcZSet *out_delta
) {
    uint32_t qh = 0u;
    uint32_t qt = 0u;

    if (st->reachable[start_node] != 0u) {
        return ZC_DBSP_OK;
    }

    st->reachable[start_node] = 1u;
    st->parent[start_node]    = start_parent;
    st->reachable_count++;
    st->queue[qt++] = start_node;

    if (out_delta != NULL) {
        int rc = zc_zset_insert(out_delta, (uint64_t)start_node, 1);
        if (rc != ZC_DBSP_OK) {
            return rc;
        }
    }

    while (qh < qt) {
        uint32_t u  = st->queue[qh++];
        uint32_t ei = st->out_head[u];
        while (ei != ZC_DBSP_NULL_IDX) {
            const ZcDbspReachEdge *ed = &st->edges[ei];
            if (ed->weight > 0) {
                uint32_t v = ed->dst;
                if (st->reachable[v] == 0u) {
                    st->reachable[v] = 1u;
                    st->parent[v]    = u;
                    st->reachable_count++;
                    st->queue[qt++]  = v;
                    if (out_delta != NULL) {
                        int rc = zc_zset_insert(out_delta, (uint64_t)v, 1);
                        if (rc != ZC_DBSP_OK) {
                            return rc;
                        }
                    }
                }
            }
            ei = ed->out_next;
        }
    }
    return ZC_DBSP_OK;
}

/**
 * Forest-Cut DRed Retraction rooted at `cut_root`:
 *   Phase 1: Unmark ONLY `cut_root` and its parent-forest subtree T_{cut_root}.
 *            All reachable nodes outside T_{cut_root} keep intact parent paths to roots!
 *   Phase 2: Re-derive any x in T_{cut_root} that has a reachable incoming neighbor p
 *            (p is outside T_{cut_root}) or is itself an active root.
 *   Phase 3: Forward propagate from re-derived boundary nodes inside T_{cut_root}.
 *   Emit `-1` in `out_delta` strictly for nodes remaining unreachable.
 */
static inline int zc_dbsp_reach_retract_subtree(
    ZcDbspReachState *st,
    uint32_t cut_root,
    ZcZSet *out_delta
) {
    uint32_t qh = 0u;
    uint32_t qt = 0u;
    uint32_t sc = 0u;
    uint32_t i;

    if (st->reachable[cut_root] == 0u) {
        return ZC_DBSP_OK;
    }

    /* Phase 1: Collect & unmark parent-forest subtree of cut_root */
    st->reachable[cut_root]  = 0u;
    st->parent[cut_root]     = ZC_DBSP_NULL_IDX;
    st->in_suspect[cut_root] = 1u;
    st->reachable_count--;
    st->suspect[sc++] = cut_root;
    st->queue[qt++]   = cut_root;

    while (qh < qt) {
        uint32_t x  = st->queue[qh++];
        uint32_t ei = st->out_head[x];
        while (ei != ZC_DBSP_NULL_IDX) {
            const ZcDbspReachEdge *ed = &st->edges[ei];
            if (ed->weight > 0) {
                uint32_t y = ed->dst;
                if (st->reachable[y] != 0u && st->parent[y] == x && st->is_root[y] == 0u) {
                    st->reachable[y]  = 0u;
                    st->parent[y]     = ZC_DBSP_NULL_IDX;
                    st->in_suspect[y] = 1u;
                    st->reachable_count--;
                    st->suspect[sc++] = y;
                    st->queue[qt++]   = y;
                }
            }
            ei = ed->out_next;
        }
    }

    /* Phase 2: Re-derive boundary nodes in suspect that have reachable predecessors */
    qh = 0u;
    qt = 0u;
    for (i = 0u; i < sc; ++i) {
        uint32_t x = st->suspect[i];
        if (st->is_root[x] != 0u) {
            st->reachable[x] = 1u;
            st->parent[x]    = ZC_DBSP_NULL_IDX;
            st->reachable_count++;
            st->queue[qt++] = x;
            continue;
        }
        {
            uint32_t ei = st->in_head[x];
            while (ei != ZC_DBSP_NULL_IDX) {
                const ZcDbspReachEdge *ed = &st->edges[ei];
                if (ed->weight > 0 && st->reachable[ed->src] != 0u &&
                    st->in_suspect[ed->src] == 0u) {
                    st->reachable[x] = 1u;
                    st->parent[x]    = ed->src;
                    st->reachable_count++;
                    st->queue[qt++] = x;
                    break;
                }
                ei = ed->in_next;
            }
        }
    }

    /* Phase 3: Forward propagate inside suspect cone from re-derived boundary */
    while (qh < qt) {
        uint32_t a  = st->queue[qh++];
        uint32_t ei = st->out_head[a];
        while (ei != ZC_DBSP_NULL_IDX) {
            const ZcDbspReachEdge *ed = &st->edges[ei];
            if (ed->weight > 0) {
                uint32_t b = ed->dst;
                if (st->reachable[b] == 0u) {
                    st->reachable[b] = 1u;
                    st->parent[b]    = a;
                    st->reachable_count++;
                    st->queue[qt++]  = b;
                }
            }
            ei = ed->out_next;
        }
    }

    /* Cleanup ALL suspect flags first so ERR_FULL never leaks stale in_suspect bits */
    for (i = 0u; i < sc; ++i) {
        st->in_suspect[st->suspect[i]] = 0u;
    }
    /* Emit exact -1 retractions */
    if (out_delta != NULL) {
        for (i = 0u; i < sc; ++i) {
            uint32_t x = st->suspect[i];
            if (st->reachable[x] == 0u) {
                int rc = zc_zset_insert(out_delta, (uint64_t)x, -1);
                if (rc != ZC_DBSP_OK) {
                    return rc;
                }
            }
        }
    }
    return ZC_DBSP_OK;
}

static inline int zc_dbsp_reach_set_root(
    ZcDbspReachState *st,
    uint32_t node,
    bool active,
    ZcZSet *out_delta
) {
    if (st == NULL || node >= st->num_nodes) {
        return ZC_DBSP_ERR_ARG;
    }
    if (active) {
        if (st->is_root[node] != 0u) {
            return ZC_DBSP_OK;
        }
        st->is_root[node] = 1u;
        if (st->reachable[node] != 0u) {
            /* Already reachable via another path: detach parent so it is a root */
            st->parent[node] = ZC_DBSP_NULL_IDX;
            return ZC_DBSP_OK;
        }
        return zc_dbsp_reach_forward_propagate(st, node, ZC_DBSP_NULL_IDX, out_delta);
    } else {
        if (st->is_root[node] == 0u) {
            return ZC_DBSP_OK;
        }
        st->is_root[node] = 0u;
        return zc_dbsp_reach_retract_subtree(st, node, out_delta);
    }
}

static inline int zc_dbsp_reach_add_edge(
    ZcDbspReachState *st,
    uint32_t src,
    uint32_t dst,
    ZcZSet *out_delta
) {
    uint32_t ei;
    uint32_t alloc_idx;

    if (st == NULL || src >= st->num_nodes || dst >= st->num_nodes) {
        return ZC_DBSP_ERR_ARG;
    }

    /* Check if edge (src -> dst) already exists */
    ei = st->out_head[src];
    while (ei != ZC_DBSP_NULL_IDX) {
        if (st->edges[ei].dst == dst) {
            if (st->edges[ei].weight == INT32_MAX) {
                return ZC_DBSP_ERR_OVERFLOW;
            }
            st->edges[ei].weight++;
            return ZC_DBSP_OK;
        }
        ei = st->edges[ei].out_next;
    }

    /* Allocate new edge slot */
    if (st->edge_free_head != ZC_DBSP_NULL_IDX) {
        alloc_idx          = st->edge_free_head;
        st->edge_free_head = st->edges[alloc_idx].out_next;
    } else if (st->edge_used_hw < st->edge_cap) {
        alloc_idx = st->edge_used_hw++;
    } else {
        return ZC_DBSP_ERR_FULL;
    }

    st->edges[alloc_idx].src      = src;
    st->edges[alloc_idx].dst      = dst;
    st->edges[alloc_idx].weight   = 1;
    st->edges[alloc_idx].out_prev = ZC_DBSP_NULL_IDX;
    st->edges[alloc_idx].out_next = st->out_head[src];
    if (st->out_head[src] != ZC_DBSP_NULL_IDX) {
        st->edges[st->out_head[src]].out_prev = alloc_idx;
    }
    st->out_head[src] = alloc_idx;

    st->edges[alloc_idx].in_prev = ZC_DBSP_NULL_IDX;
    st->edges[alloc_idx].in_next = st->in_head[dst];
    if (st->in_head[dst] != ZC_DBSP_NULL_IDX) {
        st->edges[st->in_head[dst]].in_prev = alloc_idx;
    }
    st->in_head[dst] = alloc_idx;
    st->active_edges++;

    if (st->reachable[src] != 0u && st->reachable[dst] == 0u) {
        return zc_dbsp_reach_forward_propagate(st, dst, src, out_delta);
    }
    return ZC_DBSP_OK;
}

static inline int zc_dbsp_reach_remove_edge(
    ZcDbspReachState *st,
    uint32_t src,
    uint32_t dst,
    ZcZSet *out_delta
) {
    uint32_t ei;

    if (st == NULL || src >= st->num_nodes || dst >= st->num_nodes) {
        return ZC_DBSP_ERR_ARG;
    }

    ei = st->out_head[src];
    while (ei != ZC_DBSP_NULL_IDX) {
        if (st->edges[ei].dst == dst) {
            ZcDbspReachEdge *ed = &st->edges[ei];
            ed->weight--;
            if (ed->weight > 0) {
                return ZC_DBSP_OK;
            }
            /* Unlink from out_head[src] */
            if (ed->out_prev != ZC_DBSP_NULL_IDX) {
                st->edges[ed->out_prev].out_next = ed->out_next;
            } else {
                st->out_head[src] = ed->out_next;
            }
            if (ed->out_next != ZC_DBSP_NULL_IDX) {
                st->edges[ed->out_next].out_prev = ed->out_prev;
            }
            /* Unlink from in_head[dst] */
            if (ed->in_prev != ZC_DBSP_NULL_IDX) {
                st->edges[ed->in_prev].in_next = ed->in_next;
            } else {
                st->in_head[dst] = ed->in_next;
            }
            if (ed->in_next != ZC_DBSP_NULL_IDX) {
                st->edges[ed->in_next].in_prev = ed->in_prev;
            }
            ed->out_next       = st->edge_free_head;
            ed->out_prev       = ZC_DBSP_NULL_IDX;
            ed->in_next        = ZC_DBSP_NULL_IDX;
            ed->in_prev        = ZC_DBSP_NULL_IDX;
            ed->weight         = 0;
            st->edge_free_head = ei;
            st->active_edges--;

            /* Fast path O(1): if (src -> dst) is NOT a forest parent edge, no reachability lost! */
            if (st->reachable[dst] != 0u && st->is_root[dst] == 0u && st->parent[dst] == src) {
                return zc_dbsp_reach_retract_subtree(st, dst, out_delta);
            }
            return ZC_DBSP_OK;
        }
        ei = st->edges[ei].out_next;
    }
    return ZC_DBSP_ERR_NOT_FOUND;
}

static inline bool zc_dbsp_reach_is_reachable(
    const ZcDbspReachState *st,
    uint32_t node
) {
    if (st == NULL || node >= st->num_nodes) {
        return false;
    }
    return st->reachable[node] != 0u;
}

static inline uint32_t zc_dbsp_reach_count(
    const ZcDbspReachState *st
) {
    return (st != NULL) ? st->reachable_count : 0u;
}

/* =========================================================================
 * 6. Honest Non-Invertible Aggregate: Zero-Malloc O(log N) Dual Indexed Heap
 *    Supports insertions, value updates, AND arbitrary deletions!
 * ========================================================================= */

typedef struct ZcDbspMinMaxSlot {
    uint64_t key;
    int64_t  value;
    int32_t  weight;
    uint32_t min_pos;
    uint32_t max_pos;
    uint32_t next_free;
} ZcDbspMinMaxSlot;

typedef struct ZcDbspMinMaxHash {
    uint64_t key;
    uint32_t slot_idx;
    uint8_t  state;
    uint8_t  pad[3];
} ZcDbspMinMaxHash;

typedef struct ZcDbspMinMax {
    ZcDbspMinMaxSlot *slots;
    uint32_t         *min_heap;
    uint32_t         *max_heap;
    ZcDbspMinMaxHash *key_map;
    uint32_t          cap;
    uint32_t          hash_cap;
    uint32_t          hash_mask;
    uint32_t          count;
    uint32_t          used_hw;
    uint32_t          free_head;
} ZcDbspMinMax;

static inline size_t zc_dbsp_minmax_required_bytes(uint32_t cap) {
    size_t off  = 0u;
    size_t hcap = (size_t)cap * 2u;
    off = zc_dbsp_align_up(off, 8u) + (size_t)cap * sizeof(ZcDbspMinMaxSlot);
    off = zc_dbsp_align_up(off, 8u) + hcap * sizeof(ZcDbspMinMaxHash);
    off = zc_dbsp_align_up(off, 4u) + (size_t)cap * sizeof(uint32_t);
    off = zc_dbsp_align_up(off, 4u) + (size_t)cap * sizeof(uint32_t);
    off = zc_dbsp_align_up(off, 8u) + 8u; /* alignment headroom */
    return off;
}

static inline int zc_dbsp_minmax_init(
    ZcDbspMinMax *mm,
    uint32_t cap,
    uint8_t *backing,
    size_t backing_bytes
) {
    size_t    req;
    size_t    off  = 0u;
    size_t    hcap = (size_t)cap * 2u;
    uintptr_t raw_addr;
    size_t    align_pad;
    uint8_t  *abuf;

    if (mm == NULL || backing == NULL || !zc_dbsp_is_pow2_u32(cap) || cap > 0x40000000u) {
        return ZC_DBSP_ERR_ARG;
    }
    req = zc_dbsp_minmax_required_bytes(cap);
    if (backing_bytes < req) {
        return ZC_DBSP_ERR_BOUNDS;
    }

    raw_addr  = (uintptr_t)backing;
    align_pad = (size_t)(((raw_addr + 7u) & ~(uintptr_t)7u) - raw_addr);
    abuf      = backing + align_pad;

    memset(abuf, 0, req - 8u);

    off = zc_dbsp_align_up(off, 8u);
    mm->slots = (ZcDbspMinMaxSlot *)(void *)(abuf + off);
    off += (size_t)cap * sizeof(ZcDbspMinMaxSlot);

    off = zc_dbsp_align_up(off, 8u);
    mm->key_map = (ZcDbspMinMaxHash *)(void *)(abuf + off);
    off += hcap * sizeof(ZcDbspMinMaxHash);

    off = zc_dbsp_align_up(off, 4u);
    mm->min_heap = (uint32_t *)(void *)(abuf + off);
    off += (size_t)cap * sizeof(uint32_t);

    off = zc_dbsp_align_up(off, 4u);
    mm->max_heap = (uint32_t *)(void *)(abuf + off);

    mm->cap       = cap;
    mm->hash_cap  = cap * 2u;
    mm->hash_mask = mm->hash_cap - 1u;
    mm->count     = 0u;
    mm->used_hw   = 0u;
    mm->free_head = ZC_DBSP_NULL_IDX;
    return ZC_DBSP_OK;
}

static inline void zc_dbsp_minmax_clear(ZcDbspMinMax *mm) {
    if (mm == NULL || mm->key_map == NULL) {
        return;
    }
    memset(mm->key_map, 0, (size_t)mm->hash_cap * sizeof(ZcDbspMinMaxHash));
    mm->count     = 0u;
    mm->used_hw   = 0u;
    mm->free_head = ZC_DBSP_NULL_IDX;
}

static inline bool zc_dbsp_minmax_less(
    const ZcDbspMinMaxSlot *a,
    const ZcDbspMinMaxSlot *b
) {
    if (a->value != b->value) {
        return a->value < b->value;
    }
    return a->key < b->key;
}

static inline bool zc_dbsp_minmax_greater(
    const ZcDbspMinMaxSlot *a,
    const ZcDbspMinMaxSlot *b
) {
    if (a->value != b->value) {
        return a->value > b->value;
    }
    return a->key > b->key;
}

static inline void zc_dbsp_min_swap(
    ZcDbspMinMax *mm,
    uint32_t i,
    uint32_t j
) {
    uint32_t si = mm->min_heap[i];
    uint32_t sj = mm->min_heap[j];
    mm->min_heap[i]     = sj;
    mm->min_heap[j]     = si;
    mm->slots[sj].min_pos = i;
    mm->slots[si].min_pos = j;
}

static inline void zc_dbsp_max_swap(
    ZcDbspMinMax *mm,
    uint32_t i,
    uint32_t j
) {
    uint32_t si = mm->max_heap[i];
    uint32_t sj = mm->max_heap[j];
    mm->max_heap[i]     = sj;
    mm->max_heap[j]     = si;
    mm->slots[sj].max_pos = i;
    mm->slots[si].max_pos = j;
}

static inline void zc_dbsp_min_sift_up(ZcDbspMinMax *mm, uint32_t pos) {
    while (pos > 0u) {
        uint32_t p = (pos - 1u) >> 1u;
        if (zc_dbsp_minmax_less(&mm->slots[mm->min_heap[pos]], &mm->slots[mm->min_heap[p]])) {
            zc_dbsp_min_swap(mm, pos, p);
            pos = p;
        } else {
            break;
        }
    }
}

static inline void zc_dbsp_min_sift_down(ZcDbspMinMax *mm, uint32_t pos) {
    for (;;) {
        uint32_t left  = (pos << 1u) + 1u;
        uint32_t right = left + 1u;
        uint32_t best  = pos;
        if (left < mm->count &&
            zc_dbsp_minmax_less(&mm->slots[mm->min_heap[left]], &mm->slots[mm->min_heap[best]])) {
            best = left;
        }
        if (right < mm->count &&
            zc_dbsp_minmax_less(&mm->slots[mm->min_heap[right]], &mm->slots[mm->min_heap[best]])) {
            best = right;
        }
        if (best != pos) {
            zc_dbsp_min_swap(mm, pos, best);
            pos = best;
        } else {
            break;
        }
    }
}

static inline void zc_dbsp_max_sift_up(ZcDbspMinMax *mm, uint32_t pos) {
    while (pos > 0u) {
        uint32_t p = (pos - 1u) >> 1u;
        if (zc_dbsp_minmax_greater(&mm->slots[mm->max_heap[pos]], &mm->slots[mm->max_heap[p]])) {
            zc_dbsp_max_swap(mm, pos, p);
            pos = p;
        } else {
            break;
        }
    }
}

static inline void zc_dbsp_max_sift_down(ZcDbspMinMax *mm, uint32_t pos) {
    for (;;) {
        uint32_t left  = (pos << 1u) + 1u;
        uint32_t right = left + 1u;
        uint32_t best  = pos;
        if (left < mm->count &&
            zc_dbsp_minmax_greater(&mm->slots[mm->max_heap[left]], &mm->slots[mm->max_heap[best]])) {
            best = left;
        }
        if (right < mm->count &&
            zc_dbsp_minmax_greater(&mm->slots[mm->max_heap[right]], &mm->slots[mm->max_heap[best]])) {
            best = right;
        }
        if (best != pos) {
            zc_dbsp_max_swap(mm, pos, best);
            pos = best;
        } else {
            break;
        }
    }
}

static inline uint32_t zc_dbsp_minmax_find_hash(
    const ZcDbspMinMax *mm,
    uint64_t key
) {
    uint32_t mask  = mm->hash_mask;
    uint32_t pos   = (uint32_t)(zc_dbsp_hash64(key) & (uint64_t)mask);
    uint32_t probe;
    for (probe = 0u; probe < mm->hash_cap; ++probe) {
        const ZcDbspMinMaxHash *h = &mm->key_map[pos];
        if (h->state == ZC_ZSET_EMPTY) {
            return ZC_DBSP_NULL_IDX;
        }
        if (h->key == key) {
            return pos;
        }
        pos = (pos + 1u) & mask;
    }
    return ZC_DBSP_NULL_IDX;
}

static inline void zc_dbsp_minmax_hash_delete(
    ZcDbspMinMax *mm,
    uint32_t pos
) {
    uint32_t mask = mm->hash_mask;
    uint32_t hole = pos;
    uint32_t cur  = (pos + 1u) & mask;
    while (mm->key_map[cur].state == ZC_ZSET_OCCUPIED) {
        uint32_t ideal     = (uint32_t)(zc_dbsp_hash64(mm->key_map[cur].key) & (uint64_t)mask);
        uint32_t dist_cur  = (cur - ideal) & mask;
        uint32_t dist_hole = (hole - ideal) & mask;
        if (dist_hole < dist_cur) {
            mm->key_map[hole] = mm->key_map[cur];
            hole = cur;
        }
        cur = (cur + 1u) & mask;
    }
    mm->key_map[hole].key      = 0u;
    mm->key_map[hole].slot_idx = 0u;
    mm->key_map[hole].state    = ZC_ZSET_EMPTY;
}

static inline void zc_dbsp_minmax_remove_slot_internal(
    ZcDbspMinMax *mm,
    uint32_t hash_pos
) {
    uint32_t sidx     = mm->key_map[hash_pos].slot_idx;
    uint32_t min_p    = mm->slots[sidx].min_pos;
    uint32_t max_p    = mm->slots[sidx].max_pos;
    uint32_t last_idx = mm->count - 1u;

    /* Remove from min_heap in O(log N) */
    if (min_p != last_idx) {
        uint32_t moved = mm->min_heap[last_idx];
        mm->min_heap[min_p]     = moved;
        mm->slots[moved].min_pos = min_p;
    }
    /* Remove from max_heap in O(log N) */
    if (max_p != last_idx) {
        uint32_t moved = mm->max_heap[last_idx];
        mm->max_heap[max_p]     = moved;
        mm->slots[moved].max_pos = max_p;
    }
    mm->count--;

    if (min_p < mm->count) {
        zc_dbsp_min_sift_up(mm, min_p);
        zc_dbsp_min_sift_down(mm, mm->slots[mm->min_heap[min_p]].min_pos);
    }
    if (max_p < mm->count) {
        zc_dbsp_max_sift_up(mm, max_p);
        zc_dbsp_max_sift_down(mm, mm->slots[mm->max_heap[max_p]].max_pos);
    }

    zc_dbsp_minmax_hash_delete(mm, hash_pos);

    mm->slots[sidx].weight    = 0;
    mm->slots[sidx].next_free = mm->free_head;
    mm->free_head             = sidx;
}

static inline int zc_dbsp_minmax_upsert(
    ZcDbspMinMax *mm,
    uint64_t key,
    int64_t value
) {
    uint32_t hpos;
    uint32_t sidx;
    uint32_t mask;
    uint32_t pos;

    if (mm == NULL || mm->slots == NULL) {
        return ZC_DBSP_ERR_ARG;
    }

    hpos = zc_dbsp_minmax_find_hash(mm, key);
    if (hpos != ZC_DBSP_NULL_IDX) {
        sidx = mm->key_map[hpos].slot_idx;
        mm->slots[sidx].value = value;
        zc_dbsp_min_sift_up(mm, mm->slots[sidx].min_pos);
        zc_dbsp_min_sift_down(mm, mm->slots[sidx].min_pos);
        zc_dbsp_max_sift_up(mm, mm->slots[sidx].max_pos);
        zc_dbsp_max_sift_down(mm, mm->slots[sidx].max_pos);
        return ZC_DBSP_OK;
    }

    if (mm->count >= mm->cap) {
        return ZC_DBSP_ERR_FULL;
    }

    if (mm->free_head != ZC_DBSP_NULL_IDX) {
        sidx          = mm->free_head;
        mm->free_head = mm->slots[sidx].next_free;
    } else {
        sidx = mm->used_hw++;
    }

    mm->slots[sidx].key       = key;
    mm->slots[sidx].value     = value;
    mm->slots[sidx].weight    = 1;
    mm->slots[sidx].min_pos   = mm->count;
    mm->slots[sidx].max_pos   = mm->count;
    mm->slots[sidx].next_free = ZC_DBSP_NULL_IDX;

    mm->min_heap[mm->count] = sidx;
    mm->max_heap[mm->count] = sidx;
    mm->count++;

    zc_dbsp_min_sift_up(mm, mm->slots[sidx].min_pos);
    zc_dbsp_max_sift_up(mm, mm->slots[sidx].max_pos);

    /* Insert into key_map */
    mask = mm->hash_mask;
    pos  = (uint32_t)(zc_dbsp_hash64(key) & (uint64_t)mask);
    while (mm->key_map[pos].state == ZC_ZSET_OCCUPIED) {
        pos = (pos + 1u) & mask;
    }
    mm->key_map[pos].key      = key;
    mm->key_map[pos].slot_idx = sidx;
    mm->key_map[pos].state    = ZC_ZSET_OCCUPIED;
    return ZC_DBSP_OK;
}

static inline int zc_dbsp_minmax_delete(
    ZcDbspMinMax *mm,
    uint64_t key
) {
    uint32_t hpos;
    if (mm == NULL || mm->slots == NULL) {
        return ZC_DBSP_ERR_ARG;
    }
    hpos = zc_dbsp_minmax_find_hash(mm, key);
    if (hpos == ZC_DBSP_NULL_IDX) {
        return ZC_DBSP_ERR_NOT_FOUND;
    }
    zc_dbsp_minmax_remove_slot_internal(mm, hpos);
    return ZC_DBSP_OK;
}

static inline int zc_dbsp_minmax_apply_delta(
    ZcDbspMinMax *mm,
    uint64_t key,
    int64_t value,
    int32_t weight
) {
    uint32_t hpos;
    if (mm == NULL || mm->slots == NULL) {
        return ZC_DBSP_ERR_ARG;
    }
    if (weight == 0) {
        return ZC_DBSP_OK;
    }
    hpos = zc_dbsp_minmax_find_hash(mm, key);
    if (hpos == ZC_DBSP_NULL_IDX) {
        int rc;
        if (weight < 0) {
            return ZC_DBSP_ERR_NOT_FOUND;
        }
        rc = zc_dbsp_minmax_upsert(mm, key, value);
        if (rc != ZC_DBSP_OK) {
            return rc;
        }
        hpos = zc_dbsp_minmax_find_hash(mm, key);
        if (hpos != ZC_DBSP_NULL_IDX) {
            mm->slots[mm->key_map[hpos].slot_idx].weight = weight;
        }
        return ZC_DBSP_OK;
    } else {
        uint32_t sidx = mm->key_map[hpos].slot_idx;
        int64_t  nw   = (int64_t)mm->slots[sidx].weight + (int64_t)weight;
        if (nw <= 0) {
            zc_dbsp_minmax_remove_slot_internal(mm, hpos);
            return ZC_DBSP_OK;
        }
        if (nw > (int64_t)INT32_MAX) {
            return ZC_DBSP_ERR_OVERFLOW;
        }
        mm->slots[sidx].weight = (int32_t)nw;
        if (weight > 0) {
            mm->slots[sidx].value = value;
            zc_dbsp_min_sift_up(mm, mm->slots[sidx].min_pos);
            zc_dbsp_min_sift_down(mm, mm->slots[sidx].min_pos);
            zc_dbsp_max_sift_up(mm, mm->slots[sidx].max_pos);
            zc_dbsp_max_sift_down(mm, mm->slots[sidx].max_pos);
        }
        return ZC_DBSP_OK;
    }
}

static inline bool zc_dbsp_minmax_get_min(
    const ZcDbspMinMax *mm,
    int64_t *out_value,
    uint64_t *out_key
) {
    const ZcDbspMinMaxSlot *s;
    if (mm == NULL || mm->count == 0u) {
        return false;
    }
    s = &mm->slots[mm->min_heap[0]];
    if (out_value != NULL) {
        *out_value = s->value;
    }
    if (out_key != NULL) {
        *out_key = s->key;
    }
    return true;
}

/* Keys whose value is <= limit, in O(number found): a heap child is never below
 * its parent, so a subtree whose root is above the limit is skipped whole. The
 * found positions double as the queue of the walk. Order is the heap's. */
static inline uint32_t zc_dbsp_minmax_keys_upto(
    const ZcDbspMinMax *mm,
    int64_t limit,
    uint32_t *out_keys,
    uint32_t out_cap
) {
    uint32_t n = 0u;
    uint32_t done = 0u;
    if (mm == NULL || mm->count == 0u || out_cap == 0u ||
        mm->slots[mm->min_heap[0]].value > limit) {
        return 0u;
    }
    out_keys[n++] = 0u;
    while (done < n) {
        uint32_t child = out_keys[done] * 2u + 1u;
        uint32_t end = child + 2u;
        for (; child < end && child < mm->count && n < out_cap; ++child) {
            if (mm->slots[mm->min_heap[child]].value <= limit) {
                out_keys[n++] = child;
            }
        }
        out_keys[done] = (uint32_t)mm->slots[mm->min_heap[out_keys[done]]].key;
        done++;
    }
    return n;
}

static inline bool zc_dbsp_minmax_get_max(
    const ZcDbspMinMax *mm,
    int64_t *out_value,
    uint64_t *out_key
) {
    const ZcDbspMinMaxSlot *s;
    if (mm == NULL || mm->count == 0u) {
        return false;
    }
    s = &mm->slots[mm->max_heap[0]];
    if (out_value != NULL) {
        *out_value = s->value;
    }
    if (out_key != NULL) {
        *out_key = s->key;
    }
    return true;
}

static inline uint32_t zc_dbsp_minmax_count(
    const ZcDbspMinMax *mm
) {
    return (mm != NULL) ? mm->count : 0u;
}

/* =========================================================================
 * 7. Wave 3: DBSP + Exact Fixed-Radix Kulisch/ReproBLAS Abelian Integrator
 *
 * Self-contained 54-bin exact 40-bit fixed-radix integer superaccumulator
 * (54 * 40 = 2160 bits covering IEEE 754 binary64 exponents [-1080 .. +1080),
 * from smallest subnormal 2^-1074 up to DBL_MAX ~ 2^1024, with 24 guard bits
 * per int64_t bin for deferred carry propagation):
 *   - 0 heap allocation, 0 <stdlib.h>, 0 <math.h>, 0 __int128
 *   - 0 hardware FP rounding drift (operates on exact IEEE 754 binary64 bits)
 *   - Exact Abelian group laws on finite IEEE 754 binary64 values:
 *       commutativity, associativity, exact inverse (+x insert / -x retract),
 *       DBSP Fundamental Theorem D(I(s)) == s and I(D(s)) == s BIT-EXACTLY!
 *   - Canonical normalized `zc_dbsp_kulisch_hash64`: bit-identical across
 *     arbitrary delta shuffles, merge trees, and BFT replicas.
 * ========================================================================= */

#define ZC_DBSP_KULISCH_BIN_BITS      40u
#define ZC_DBSP_KULISCH_BINS          54u
#define ZC_DBSP_KULISCH_EXP_BIAS      1080
#define ZC_DBSP_KULISCH_RENORM_LIMIT  4096u

#define ZC_DBSP_KULISCH_FLAG_POS_INF  (1u << 0)
#define ZC_DBSP_KULISCH_FLAG_NEG_INF  (1u << 1)
#define ZC_DBSP_KULISCH_FLAG_NAN      (1u << 2)

typedef struct ZcDbspKulischAcc {
    int64_t  bins[ZC_DBSP_KULISCH_BINS];
    uint32_t flags;
    uint32_t pending_carries;
    uint64_t ops_count;
} ZcDbspKulischAcc;

static inline void zc_dbsp_kulisch_init(ZcDbspKulischAcc *acc) {
    if (acc == NULL) {
        return;
    }
    memset(acc, 0, sizeof(*acc));
}

static inline void zc_dbsp_kulisch_renorm_bins(
    int64_t bins[ZC_DBSP_KULISCH_BINS]
) {
    const int64_t base = (int64_t)(UINT64_C(1) << ZC_DBSP_KULISCH_BIN_BITS);
    uint32_t i;
    for (i = 0u; i + 1u < ZC_DBSP_KULISCH_BINS; ++i) {
        int64_t v = bins[i];
        int64_t q = v / base;
        int64_t r = v % base;
        if (r < 0) {
            r += base;
            q -= 1;
        }
        bins[i]      = r;
        bins[i + 1u] += q;
    }
}

static inline void zc_dbsp_kulisch_add_u64_shifted(
    ZcDbspKulischAcc *acc,
    uint64_t val,
    int32_t bit_pos,
    bool neg
) {
    const uint64_t mask40 = (UINT64_C(1) << ZC_DBSP_KULISCH_BIN_BITS) - UINT64_C(1);
    uint32_t bin_idx;
    uint32_t bit_off;
    uint32_t lo_bits;
    uint64_t lo_mask;
    uint64_t w0;
    uint64_t rem1;
    uint64_t w1;
    uint64_t w2;

    if (val == UINT64_C(0) || bit_pos < 0) {
        return;
    }

    bin_idx = (uint32_t)(bit_pos / (int32_t)ZC_DBSP_KULISCH_BIN_BITS);
    bit_off = (uint32_t)(bit_pos % (int32_t)ZC_DBSP_KULISCH_BIN_BITS);
    lo_bits = ZC_DBSP_KULISCH_BIN_BITS - bit_off; /* [1 .. 40] */
    lo_mask = (UINT64_C(1) << lo_bits) - UINT64_C(1);

    w0   = (val & lo_mask) << bit_off;
    rem1 = val >> lo_bits;
    w1   = rem1 & mask40;
    w2   = rem1 >> ZC_DBSP_KULISCH_BIN_BITS;

    if (!neg) {
        if (bin_idx < ZC_DBSP_KULISCH_BINS) {
            acc->bins[bin_idx] += (int64_t)w0;
        }
        if (w1 != UINT64_C(0) && (bin_idx + 1u) < ZC_DBSP_KULISCH_BINS) {
            acc->bins[bin_idx + 1u] += (int64_t)w1;
        }
        if (w2 != UINT64_C(0) && (bin_idx + 2u) < ZC_DBSP_KULISCH_BINS) {
            acc->bins[bin_idx + 2u] += (int64_t)w2;
        }
    } else {
        if (bin_idx < ZC_DBSP_KULISCH_BINS) {
            acc->bins[bin_idx] -= (int64_t)w0;
        }
        if (w1 != UINT64_C(0) && (bin_idx + 1u) < ZC_DBSP_KULISCH_BINS) {
            acc->bins[bin_idx + 1u] -= (int64_t)w1;
        }
        if (w2 != UINT64_C(0) && (bin_idx + 2u) < ZC_DBSP_KULISCH_BINS) {
            acc->bins[bin_idx + 2u] -= (int64_t)w2;
        }
    }
}

/*
 * Exact weighted delta update: acc += weight * ieee754_f64(f64_bits).
 * Handles arbitrary int32_t weights (including INT32_MIN) without overflow
 * or __int128 by splitting the 53-bit significand into 27-bit + 26-bit limbs.
 */
static inline void zc_dbsp_kulisch_add_delta(
    ZcDbspKulischAcc *acc,
    uint64_t f64_bits,
    int32_t weight
) {
    uint64_t sign;
    uint32_t exp_raw;
    uint64_t frac;
    uint64_t sig;
    int32_t  exp2;
    int32_t  bit_pos;
    bool     neg;
    uint64_t abs_w;

    if (acc == NULL || weight == 0) {
        return;
    }

    acc->ops_count += UINT64_C(1);

    sign    = f64_bits >> 63u;
    exp_raw = (uint32_t)((f64_bits >> 52u) & UINT64_C(0x7FF));
    frac    = f64_bits & ((UINT64_C(1) << 52u) - UINT64_C(1));
    neg     = (sign != UINT64_C(0)) ^ (weight < 0);

    if (exp_raw == 0x7FFu) {
        if (frac != UINT64_C(0)) {
            acc->flags |= ZC_DBSP_KULISCH_FLAG_NAN;
        } else if (neg) {
            acc->flags |= ZC_DBSP_KULISCH_FLAG_NEG_INF;
        } else {
            acc->flags |= ZC_DBSP_KULISCH_FLAG_POS_INF;
        }
        return;
    }

    if (exp_raw == 0u && frac == UINT64_C(0)) {
        return;
    }

    if (exp_raw == 0u) {
        sig  = frac;
        exp2 = -1074;
    } else {
        sig  = (UINT64_C(1) << 52u) | frac;
        exp2 = (int32_t)exp_raw - 1075;
    }

    bit_pos = exp2 + ZC_DBSP_KULISCH_EXP_BIAS; /* [6 .. 2051] */
    abs_w   = (weight >= 0)
        ? (uint64_t)weight
        : ((uint64_t)(-(weight + 1)) + UINT64_C(1));

    if (abs_w == UINT64_C(1)) {
        zc_dbsp_kulisch_add_u64_shifted(acc, sig, bit_pos, neg);
    } else {
        uint64_t sig_lo = sig & ((UINT64_C(1) << 27u) - UINT64_C(1));
        uint64_t sig_hi = sig >> 27u;
        uint64_t p_lo   = sig_lo * abs_w; /* < 2^27 * 2^31 = 2^58 < 2^64 */
        uint64_t p_hi   = sig_hi * abs_w; /* < 2^26 * 2^31 = 2^57 < 2^64 */
        zc_dbsp_kulisch_add_u64_shifted(acc, p_lo, bit_pos, neg);
        zc_dbsp_kulisch_add_u64_shifted(acc, p_hi, bit_pos + 27, neg);
    }

    acc->pending_carries += 1u;
    if (acc->pending_carries >= ZC_DBSP_KULISCH_RENORM_LIMIT) {
        zc_dbsp_kulisch_renorm_bins(acc->bins);
        acc->pending_carries = 0u;
    }
}

static inline void zc_dbsp_kulisch_insert_f64(
    ZcDbspKulischAcc *acc,
    uint64_t f64_bits
) {
    zc_dbsp_kulisch_add_delta(acc, f64_bits, 1);
}

static inline void zc_dbsp_kulisch_retract_f64(
    ZcDbspKulischAcc *acc,
    uint64_t f64_bits
) {
    zc_dbsp_kulisch_add_delta(acc, f64_bits, -1);
}

/* Strict-aliasing-safe memcpy entry points for callers holding IEEE 754 binary64 objects. */
static inline void zc_dbsp_kulisch_add_delta_ptr(
    ZcDbspKulischAcc *acc,
    const void *f64_ptr,
    int32_t weight
) {
    uint64_t bits = UINT64_C(0);
    if (acc == NULL || f64_ptr == NULL) {
        return;
    }
    memcpy(&bits, f64_ptr, sizeof(bits));
    zc_dbsp_kulisch_add_delta(acc, bits, weight);
}

static inline void zc_dbsp_kulisch_insert_f64_ptr(
    ZcDbspKulischAcc *acc,
    const void *f64_ptr
) {
    zc_dbsp_kulisch_add_delta_ptr(acc, f64_ptr, 1);
}

static inline void zc_dbsp_kulisch_retract_f64_ptr(
    ZcDbspKulischAcc *acc,
    const void *f64_ptr
) {
    zc_dbsp_kulisch_add_delta_ptr(acc, f64_ptr, -1);
}

/* Exact associative & commutative merge: dst = a + b (aliasing-safe). */
static inline void zc_dbsp_kulisch_merge(
    ZcDbspKulischAcc *dst,
    const ZcDbspKulischAcc *a,
    const ZcDbspKulischAcc *b
) {
    int64_t ba[ZC_DBSP_KULISCH_BINS];
    int64_t bb[ZC_DBSP_KULISCH_BINS];
    ZcDbspKulischAcc tmp;
    uint32_t i;

    if (dst == NULL || a == NULL || b == NULL) {
        return;
    }
    memcpy(ba, a->bins, sizeof(ba));
    memcpy(bb, b->bins, sizeof(bb));
    zc_dbsp_kulisch_renorm_bins(ba);
    zc_dbsp_kulisch_renorm_bins(bb);

    zc_dbsp_kulisch_init(&tmp);
    tmp.flags     = a->flags | b->flags;
    tmp.ops_count = a->ops_count + b->ops_count;
    for (i = 0u; i + 1u < ZC_DBSP_KULISCH_BINS; ++i) {
        tmp.bins[i] = ba[i] + bb[i];
    }
    {
        uint32_t top = ZC_DBSP_KULISCH_BINS - 1u;
        int64_t sum_top = 0;
        if (zc_dbsp_add_i64_checked(ba[top], bb[top], &sum_top)) {
            tmp.bins[top] = sum_top;
        } else {
            tmp.bins[top] = 0;
            tmp.flags |= (ba[top] > 0) ? ZC_DBSP_KULISCH_FLAG_POS_INF
                                       : ZC_DBSP_KULISCH_FLAG_NEG_INF;
        }
    }
    zc_dbsp_kulisch_renorm_bins(tmp.bins);
    *dst = tmp;
}

/* Exact Abelian difference: dst = a - b (aliasing-safe, for DBSP differentiation D). */
static inline void zc_dbsp_kulisch_sub(
    ZcDbspKulischAcc *dst,
    const ZcDbspKulischAcc *a,
    const ZcDbspKulischAcc *b
) {
    int64_t ba[ZC_DBSP_KULISCH_BINS];
    int64_t bb[ZC_DBSP_KULISCH_BINS];
    ZcDbspKulischAcc tmp;
    uint32_t i;

    if (dst == NULL || a == NULL || b == NULL) {
        return;
    }
    memcpy(ba, a->bins, sizeof(ba));
    memcpy(bb, b->bins, sizeof(bb));
    zc_dbsp_kulisch_renorm_bins(ba);
    zc_dbsp_kulisch_renorm_bins(bb);

    zc_dbsp_kulisch_init(&tmp);
    tmp.flags = a->flags;
    if ((b->flags & ZC_DBSP_KULISCH_FLAG_NAN) != 0u) {
        tmp.flags |= ZC_DBSP_KULISCH_FLAG_NAN;
    }
    if ((b->flags & ZC_DBSP_KULISCH_FLAG_POS_INF) != 0u) {
        tmp.flags |= ZC_DBSP_KULISCH_FLAG_NEG_INF;
    }
    if ((b->flags & ZC_DBSP_KULISCH_FLAG_NEG_INF) != 0u) {
        tmp.flags |= ZC_DBSP_KULISCH_FLAG_POS_INF;
    }
    tmp.ops_count = a->ops_count + b->ops_count;
    for (i = 0u; i + 1u < ZC_DBSP_KULISCH_BINS; ++i) {
        tmp.bins[i] = ba[i] - bb[i];
    }
    {
        uint32_t top = ZC_DBSP_KULISCH_BINS - 1u;
        int64_t diff_top = 0;
        if (bb[top] != INT64_MIN && zc_dbsp_add_i64_checked(ba[top], -bb[top], &diff_top)) {
            tmp.bins[top] = diff_top;
        } else if (bb[top] == INT64_MIN && ba[top] < 0) {
            tmp.bins[top] = (int64_t)((uint64_t)ba[top] - (uint64_t)bb[top]);
        } else {
            tmp.bins[top] = 0;
            tmp.flags |= (ba[top] >= 0) ? ZC_DBSP_KULISCH_FLAG_POS_INF
                                        : ZC_DBSP_KULISCH_FLAG_NEG_INF;
        }
    }
    zc_dbsp_kulisch_renorm_bins(tmp.bins);
    *dst = tmp;
}

static inline uint32_t zc_dbsp_kulisch_get_bit_u64(
    const uint64_t u[ZC_DBSP_KULISCH_BINS],
    int32_t pos
) {
    uint32_t bi;
    uint32_t bo;
    if (pos < 0) {
        return 0u;
    }
    bi = (uint32_t)(pos / (int32_t)ZC_DBSP_KULISCH_BIN_BITS);
    bo = (uint32_t)(pos % (int32_t)ZC_DBSP_KULISCH_BIN_BITS);
    if (bi >= ZC_DBSP_KULISCH_BINS) {
        return 0u;
    }
    return (uint32_t)((u[bi] >> bo) & UINT64_C(1));
}

static inline bool zc_dbsp_kulisch_any_below_u64(
    const uint64_t u[ZC_DBSP_KULISCH_BINS],
    int32_t pos
) {
    uint32_t bi;
    uint32_t bo;
    uint32_t i;
    if (pos <= 0) {
        return false;
    }
    bi = (uint32_t)(pos / (int32_t)ZC_DBSP_KULISCH_BIN_BITS);
    bo = (uint32_t)(pos % (int32_t)ZC_DBSP_KULISCH_BIN_BITS);
    if (bi >= ZC_DBSP_KULISCH_BINS) {
        bi = ZC_DBSP_KULISCH_BINS - 1u;
        bo = ZC_DBSP_KULISCH_BIN_BITS;
    }
    if (bo > 0u) {
        uint64_t mask = (bo >= 64u) ? UINT64_MAX : ((UINT64_C(1) << bo) - UINT64_C(1));
        if ((u[bi] & mask) != UINT64_C(0)) {
            return true;
        }
    }
    for (i = 0u; i < bi; ++i) {
        if (u[i] != UINT64_C(0)) {
            return true;
        }
    }
    return false;
}

static inline uint32_t zc_dbsp_kulisch_msb_index_u64(uint64_t v) {
    uint32_t msb = 0u;
    while (v > UINT64_C(1)) {
        v >>= 1u;
        msb += 1u;
    }
    return msb;
}

/*
 * Exact single-rounding IEEE 754 binary64 Round-to-Nearest-Even (RNE) finalization.
 * Returns the exact 64-bit IEEE 754 binary64 representation (0 hardware FP ops!).
 */
static inline uint64_t zc_dbsp_kulisch_finalize_f64(
    const ZcDbspKulischAcc *acc
) {
    int64_t  b[ZC_DBSP_KULISCH_BINS];
    uint64_t u[ZC_DBSP_KULISCH_BINS];
    uint64_t sign_bit = UINT64_C(0);
    const int64_t base = (int64_t)(UINT64_C(1) << ZC_DBSP_KULISCH_BIN_BITS);
    int32_t  hi = -1;
    int32_t  i;
    uint32_t msb;
    int32_t  top_bit_pos;
    int32_t  exp2;

    if (acc == NULL) {
        return UINT64_C(0);
    }
    if ((acc->flags & ZC_DBSP_KULISCH_FLAG_NAN) != 0u ||
        ((acc->flags & ZC_DBSP_KULISCH_FLAG_POS_INF) != 0u &&
         (acc->flags & ZC_DBSP_KULISCH_FLAG_NEG_INF) != 0u)) {
        return UINT64_C(0x7FF8000000000000); /* canonical qNaN */
    }
    if ((acc->flags & ZC_DBSP_KULISCH_FLAG_POS_INF) != 0u) {
        return UINT64_C(0x7FF0000000000000); /* +Inf */
    }
    if ((acc->flags & ZC_DBSP_KULISCH_FLAG_NEG_INF) != 0u) {
        return UINT64_C(0xFFF0000000000000); /* -Inf */
    }

    memcpy(b, acc->bins, sizeof(b));
    zc_dbsp_kulisch_renorm_bins(b);

    if (b[ZC_DBSP_KULISCH_BINS - 1u] < 0) {
        int64_t borrow = 0;
        uint32_t ui;
        sign_bit = UINT64_C(1) << 63u;
        for (ui = 0u; ui + 1u < ZC_DBSP_KULISCH_BINS; ++ui) {
            int64_t v = -b[ui] + borrow;
            if (v < 0) {
                v += base;
                borrow = -1;
            } else {
                borrow = 0;
            }
            u[ui] = (uint64_t)v;
        }
        uint64_t mag_top = UINT64_C(0) - (uint64_t)b[ZC_DBSP_KULISCH_BINS - 1u];
        if (borrow < 0 && mag_top > UINT64_C(0)) {
            mag_top -= UINT64_C(1);
        }
        u[ZC_DBSP_KULISCH_BINS - 1u] = mag_top;
    } else {
        uint32_t ui;
        for (ui = 0u; ui < ZC_DBSP_KULISCH_BINS; ++ui) {
            u[ui] = (uint64_t)b[ui];
        }
    }

    for (i = (int32_t)ZC_DBSP_KULISCH_BINS - 1; i >= 0; --i) {
        if (u[i] != UINT64_C(0)) {
            hi = i;
            break;
        }
    }
    if (hi < 0) {
        return UINT64_C(0); /* exact +0.0 */
    }

    msb         = zc_dbsp_kulisch_msb_index_u64(u[hi]);
    top_bit_pos = hi * (int32_t)ZC_DBSP_KULISCH_BIN_BITS + (int32_t)msb;
    exp2        = top_bit_pos - ZC_DBSP_KULISCH_EXP_BIAS;

    if (exp2 > 1023) {
        return sign_bit | UINT64_C(0x7FF0000000000000);
    }

    if (exp2 >= -1022) {
        uint64_t sig = UINT64_C(0);
        int32_t  k;
        uint32_t guard;
        bool     sticky;
        uint64_t exp_field;
        uint64_t frac_field;

        for (k = 0; k < 53; ++k) {
            sig = (sig << 1u) | (uint64_t)zc_dbsp_kulisch_get_bit_u64(u, top_bit_pos - k);
        }
        guard  = zc_dbsp_kulisch_get_bit_u64(u, top_bit_pos - 53);
        sticky = zc_dbsp_kulisch_any_below_u64(u, top_bit_pos - 53);
        if (guard != 0u && (sticky || ((sig & UINT64_C(1)) != UINT64_C(0)))) {
            sig += UINT64_C(1);
            if (sig == (UINT64_C(1) << 53u)) {
                sig >>= 1u;
                exp2 += 1;
            }
        }
        if (exp2 > 1023) {
            return sign_bit | UINT64_C(0x7FF0000000000000);
        }
        exp_field  = ((uint64_t)(uint32_t)(exp2 + 1023)) << 52u;
        frac_field = sig & ((UINT64_C(1) << 52u) - UINT64_C(1));
        return sign_bit | exp_field | frac_field;
    }

    /* Subnormal result (exp2 < -1022): bits [57 .. 6], guard at bit 5 */
    {
        uint64_t sub_sig = UINT64_C(0);
        int32_t  pos;
        uint32_t guard;
        bool     sticky;
        for (pos = 57; pos >= 6; --pos) {
            sub_sig = (sub_sig << 1u) | (uint64_t)zc_dbsp_kulisch_get_bit_u64(u, pos);
        }
        guard  = zc_dbsp_kulisch_get_bit_u64(u, 5);
        sticky = zc_dbsp_kulisch_any_below_u64(u, 5);
        if (guard != 0u && (sticky || ((sub_sig & UINT64_C(1)) != UINT64_C(0)))) {
            sub_sig += UINT64_C(1);
        }
        if (sub_sig == (UINT64_C(1) << 52u)) {
            return sign_bit | (UINT64_C(1) << 52u);
        }
        return sign_bit | sub_sig;
    }
}

/* Strict-aliasing-safe memcpy finalization into caller's 8-byte IEEE 754 binary64 storage. */
static inline void zc_dbsp_kulisch_finalize_f64_ptr(
    const ZcDbspKulischAcc *acc,
    void *out_f64_ptr
) {
    uint64_t bits;
    if (out_f64_ptr == NULL) {
        return;
    }
    bits = zc_dbsp_kulisch_finalize_f64(acc);
    memcpy(out_f64_ptr, &bits, sizeof(bits));
}

/*
 * Canonical permutation-invariant 64-bit digest of the exact normalized
 * superaccumulator state (excludes diagnostic ops_count / pending_carries!).
 * Any BFT replicas receiving shuffled deltas produce bit-identical hash64.
 */
static inline uint64_t zc_dbsp_kulisch_hash64(
    const ZcDbspKulischAcc *acc
) {
    int64_t  b[ZC_DBSP_KULISCH_BINS];
    uint64_t h = UINT64_C(0x4B554C4953434831); /* "KULISCH1" */
    uint32_t canon_flags;
    uint32_t i;

    if (acc == NULL) {
        return UINT64_C(0);
    }

    canon_flags = acc->flags;
    if ((canon_flags & ZC_DBSP_KULISCH_FLAG_POS_INF) != 0u &&
        (canon_flags & ZC_DBSP_KULISCH_FLAG_NEG_INF) != 0u) {
        canon_flags |= ZC_DBSP_KULISCH_FLAG_NAN;
    }
    if ((canon_flags & ZC_DBSP_KULISCH_FLAG_NAN) != 0u) {
        return zc_dbsp_hash64(h ^ UINT64_C(0x7FF8000000000000));
    }
    if ((canon_flags & ZC_DBSP_KULISCH_FLAG_POS_INF) != 0u) {
        return zc_dbsp_hash64(h ^ UINT64_C(0x7FF0000000000000));
    }
    if ((canon_flags & ZC_DBSP_KULISCH_FLAG_NEG_INF) != 0u) {
        return zc_dbsp_hash64(h ^ UINT64_C(0xFFF0000000000000));
    }

    memcpy(b, acc->bins, sizeof(b));
    zc_dbsp_kulisch_renorm_bins(b);

    h = zc_dbsp_hash64(h ^ (uint64_t)canon_flags);
    for (i = 0u; i < ZC_DBSP_KULISCH_BINS; ++i) {
        h = zc_dbsp_hash64(h ^ ((uint64_t)b[i] + ((uint64_t)i * UINT64_C(0x9E3779B97F4A7C15))));
    }
    return h;
}

static inline uint32_t zc_dbsp_kulisch_canon_class(uint32_t flags) {
    if ((flags & ZC_DBSP_KULISCH_FLAG_NAN) != 0u ||
        ((flags & ZC_DBSP_KULISCH_FLAG_POS_INF) != 0u &&
         (flags & ZC_DBSP_KULISCH_FLAG_NEG_INF) != 0u)) {
        return 3u; /* canonical NaN */
    }
    if ((flags & ZC_DBSP_KULISCH_FLAG_POS_INF) != 0u) {
        return 1u; /* +Inf */
    }
    if ((flags & ZC_DBSP_KULISCH_FLAG_NEG_INF) != 0u) {
        return 2u; /* -Inf */
    }
    return 0u; /* finite */
}

/* Exact mathematical equality of two Kulisch superaccumulators (consistent with hash64). */
static inline bool zc_dbsp_kulisch_equal(
    const ZcDbspKulischAcc *a,
    const ZcDbspKulischAcc *b
) {
    int64_t ba[ZC_DBSP_KULISCH_BINS];
    int64_t bb[ZC_DBSP_KULISCH_BINS];
    uint32_t cls_a;
    uint32_t cls_b;
    uint32_t i;

    if (a == NULL || b == NULL) {
        return false;
    }
    cls_a = zc_dbsp_kulisch_canon_class(a->flags);
    cls_b = zc_dbsp_kulisch_canon_class(b->flags);
    if (cls_a != cls_b) {
        return false;
    }
    if (cls_a != 0u) {
        return true;
    }
    memcpy(ba, a->bins, sizeof(ba));
    memcpy(bb, b->bins, sizeof(bb));
    zc_dbsp_kulisch_renorm_bins(ba);
    zc_dbsp_kulisch_renorm_bins(bb);
    for (i = 0u; i < ZC_DBSP_KULISCH_BINS; ++i) {
        if (ba[i] != bb[i]) {
            return false;
        }
    }
    return true;
}

/* =========================================================================
 * 8. Wave 3: Static Anti-Run-Away DBSP Recursion Guard
 *
 * Zero-malloc, iterative (0 C-stack recursion) Kosaraju SCC + stratification
 * + DISTINCT cycle-cut verifier for recursive DBSP query graphs (V <= 64, E <= 256):
 *   1. Decomposes the query dependency graph into Strongly Connected Components.
 *   2. Rejects any cyclic SCC containing a non-monotone edge (negation/except/agg)
 *      unless EVERY node in that SCC carries an explicit finite decreasing rank bound.
 *   3. Rejects any cyclic positive SCC unless removing all `DISTINCT` nodes breaks
 *      every cycle (preventing unbounded Z-Set multiplicity blowup).
 *   4. Computes exact minimal topological stratification across the SCC DAG.
 * ========================================================================= */

#define ZC_DBSP_REC_MAX_NODES 64u
#define ZC_DBSP_REC_MAX_EDGES 256u

typedef enum ZcDbspRecEdgeKind {
    ZC_DBSP_EDGE_POSITIVE     = 0,
    ZC_DBSP_EDGE_NON_MONOTONE = 1
} ZcDbspRecEdgeKind;

typedef enum ZcDbspRecVerifyStatus {
    ZC_DBSP_REC_SAFE                 =  0,
    ZC_DBSP_REC_ERR_INVALID_SPEC     = -1,
    ZC_DBSP_REC_ERR_MISSING_DISTINCT = -2,
    ZC_DBSP_REC_ERR_UNSTRATIFIED_NEG = -3
} ZcDbspRecVerifyStatus;

typedef struct ZcDbspRecEdge {
    uint32_t          from_node;
    uint32_t          to_node;
    ZcDbspRecEdgeKind kind;
    uint32_t          reserved;
} ZcDbspRecEdge;

typedef struct ZcDbspRecQuerySpec {
    uint32_t      num_nodes;
    uint32_t      num_edges;
    ZcDbspRecEdge edges[ZC_DBSP_REC_MAX_EDGES];
    bool          node_has_distinct[ZC_DBSP_REC_MAX_NODES];
    bool          node_has_finite_rank[ZC_DBSP_REC_MAX_NODES];
    uint32_t      node_rank_bound[ZC_DBSP_REC_MAX_NODES];
} ZcDbspRecQuerySpec;

typedef struct ZcDbspRecVerifyReport {
    ZcDbspRecVerifyStatus status;
    uint32_t              scc_count;
    uint32_t              cyclic_scc_count;
    uint32_t              max_stratum;
    uint32_t              offending_node;
    uint32_t              node_scc[ZC_DBSP_REC_MAX_NODES];
    uint32_t              node_stratum[ZC_DBSP_REC_MAX_NODES];
} ZcDbspRecVerifyReport;

static inline void zc_dbsp_rec_spec_init(
    ZcDbspRecQuerySpec *spec,
    uint32_t num_nodes
) {
    if (spec == NULL) {
        return;
    }
    memset(spec, 0, sizeof(*spec));
    spec->num_nodes = num_nodes;
}

static inline int zc_dbsp_rec_spec_add_edge(
    ZcDbspRecQuerySpec *spec,
    uint32_t from_node,
    uint32_t to_node,
    ZcDbspRecEdgeKind kind
) {
    uint32_t idx;
    if (spec == NULL ||
        spec->num_nodes > ZC_DBSP_REC_MAX_NODES ||
        spec->num_edges >= ZC_DBSP_REC_MAX_EDGES ||
        from_node >= spec->num_nodes ||
        to_node >= spec->num_nodes) {
        return ZC_DBSP_ERR_ARG;
    }
    idx = spec->num_edges;
    spec->edges[idx].from_node = from_node;
    spec->edges[idx].to_node   = to_node;
    spec->edges[idx].kind      = kind;
    spec->edges[idx].reserved  = 0u;
    spec->num_edges            = idx + 1u;
    return ZC_DBSP_OK;
}

static inline ZcDbspRecVerifyStatus zc_dbsp_verify_recursion_safe(
    const ZcDbspRecQuerySpec *spec,
    ZcDbspRecVerifyReport *out_report
) {
    ZcDbspRecVerifyReport rep;
    uint64_t fwd_adj[ZC_DBSP_REC_MAX_NODES];
    uint64_t rev_adj[ZC_DBSP_REC_MAX_NODES];
    uint8_t  visited[ZC_DBSP_REC_MAX_NODES];
    uint32_t order[ZC_DBSP_REC_MAX_NODES];
    uint32_t order_len = 0u;
    uint32_t stack_node[ZC_DBSP_REC_MAX_NODES];
    uint32_t stack_next[ZC_DBSP_REC_MAX_NODES];
    uint32_t scc_size[ZC_DBSP_REC_MAX_NODES];
    bool     scc_has_self_loop[ZC_DBSP_REC_MAX_NODES];
    bool     scc_has_nonmono[ZC_DBSP_REC_MAX_NODES];
    uint32_t scc_stratum[ZC_DBSP_REC_MAX_NODES];
    uint32_t n;
    uint32_t i;
    uint32_t c;

    memset(&rep, 0, sizeof(rep));
    rep.status         = ZC_DBSP_REC_ERR_INVALID_SPEC;
    rep.offending_node = ZC_DBSP_NULL_IDX;

    if (spec == NULL ||
        spec->num_nodes == 0u ||
        spec->num_nodes > ZC_DBSP_REC_MAX_NODES ||
        spec->num_edges > ZC_DBSP_REC_MAX_EDGES) {
        if (out_report != NULL) {
            *out_report = rep;
        }
        return rep.status;
    }

    n = spec->num_nodes;
    memset(fwd_adj, 0, sizeof(fwd_adj));
    memset(rev_adj, 0, sizeof(rev_adj));

    for (i = 0u; i < spec->num_edges; ++i) {
        uint32_t u = spec->edges[i].from_node;
        uint32_t v = spec->edges[i].to_node;
        if (u >= n || v >= n) {
            if (out_report != NULL) {
                *out_report = rep;
            }
            return rep.status;
        }
        fwd_adj[u] |= (UINT64_C(1) << v);
        rev_adj[v] |= (UINT64_C(1) << u);
    }

    /* Kosaraju Pass 1: iterative DFS on forward graph to compute finish order. */
    memset(visited, 0, sizeof(visited));
    for (i = 0u; i < n; ++i) {
        uint32_t sp;
        if (visited[i] != 0u) {
            continue;
        }
        visited[i]    = 1u;
        stack_node[0] = i;
        stack_next[0] = 0u;
        sp            = 1u;
        while (sp > 0u) {
            uint32_t u    = stack_node[sp - 1u];
            uint32_t scan = stack_next[sp - 1u];
            bool pushed   = false;
            while (scan < n) {
                uint32_t v = scan;
                scan += 1u;
                if (((fwd_adj[u] >> v) & UINT64_C(1)) != UINT64_C(0) && visited[v] == 0u) {
                    stack_next[sp - 1u] = scan;
                    visited[v]          = 1u;
                    stack_node[sp]      = v;
                    stack_next[sp]      = 0u;
                    sp                 += 1u;
                    pushed              = true;
                    break;
                }
            }
            if (!pushed) {
                order[order_len++] = u;
                sp -= 1u;
            }
        }
    }

    /* Kosaraju Pass 2: iterative DFS on reverse graph in reverse finish order. */
    memset(visited, 0, sizeof(visited));
    memset(scc_size, 0, sizeof(scc_size));
    memset(scc_has_self_loop, 0, sizeof(scc_has_self_loop));
    memset(scc_has_nonmono, 0, sizeof(scc_has_nonmono));
    memset(scc_stratum, 0, sizeof(scc_stratum));
    rep.scc_count = 0u;

    for (i = order_len; i > 0u; --i) {
        uint32_t root = order[i - 1u];
        uint32_t cid;
        uint32_t sp;
        if (visited[root] != 0u) {
            continue;
        }
        cid = rep.scc_count;
        rep.scc_count += 1u;
        visited[root] = 1u;
        stack_node[0] = root;
        sp            = 1u;
        while (sp > 0u) {
            uint32_t u = stack_node[--sp];
            uint32_t v;
            rep.node_scc[u] = cid;
            scc_size[cid]  += 1u;
            for (v = 0u; v < n; ++v) {
                if (((rev_adj[u] >> v) & UINT64_C(1)) != UINT64_C(0) && visited[v] == 0u) {
                    visited[v]       = 1u;
                    stack_node[sp++] = v;
                }
            }
        }
    }

    /* Inspect intra-SCC edges for self-loops and non-monotone cycles. */
    for (i = 0u; i < spec->num_edges; ++i) {
        uint32_t u = spec->edges[i].from_node;
        uint32_t v = spec->edges[i].to_node;
        if (rep.node_scc[u] == rep.node_scc[v]) {
            uint32_t cid = rep.node_scc[u];
            if (u == v) {
                scc_has_self_loop[cid] = true;
            }
            if (spec->edges[i].kind == ZC_DBSP_EDGE_NON_MONOTONE) {
                scc_has_nonmono[cid] = true;
            }
        }
    }

    /* Validate every cyclic SCC. */
    for (c = 0u; c < rep.scc_count; ++c) {
        bool is_cyclic = (scc_size[c] > 1u) || scc_has_self_loop[c];
        if (!is_cyclic) {
            continue;
        }
        rep.cyclic_scc_count += 1u;

        /* Rule A: Unstratified non-monotone cycle requires explicit finite rank bound! */
        if (scc_has_nonmono[c]) {
            uint32_t u;
            for (u = 0u; u < n; ++u) {
                if (rep.node_scc[u] == c) {
                    if (!spec->node_has_finite_rank[u] || spec->node_rank_bound[u] == 0u) {
                        rep.status         = ZC_DBSP_REC_ERR_UNSTRATIFIED_NEG;
                        rep.offending_node = u;
                        if (out_report != NULL) {
                            *out_report = rep;
                        }
                        return rep.status;
                    }
                }
            }
        }

        /* Rule B: Cyclic positive recursion must break EVERY simple cycle with DISTINCT
         * (verified via Kahn's topological sort on the non-DISTINCT subgraph of SCC c). */
        if (!scc_has_nonmono[c]) {
            uint32_t indeg[ZC_DBSP_REC_MAX_NODES];
            uint32_t q[ZC_DBSP_REC_MAX_NODES];
            uint32_t qh = 0u;
            uint32_t qt = 0u;
            uint32_t non_dist_total = 0u;
            uint32_t u;

            memset(indeg, 0, sizeof(indeg));
            for (u = 0u; u < n; ++u) {
                if (rep.node_scc[u] == c && !spec->node_has_distinct[u]) {
                    non_dist_total += 1u;
                }
            }
            for (i = 0u; i < spec->num_edges; ++i) {
                uint32_t eu = spec->edges[i].from_node;
                uint32_t ev = spec->edges[i].to_node;
                if (rep.node_scc[eu] == c && rep.node_scc[ev] == c &&
                    !spec->node_has_distinct[eu] && !spec->node_has_distinct[ev]) {
                    indeg[ev] += 1u;
                }
            }
            for (u = 0u; u < n; ++u) {
                if (rep.node_scc[u] == c && !spec->node_has_distinct[u] && indeg[u] == 0u) {
                    q[qt++] = u;
                }
            }
            while (qh < qt) {
                uint32_t cur = q[qh++];
                for (i = 0u; i < spec->num_edges; ++i) {
                    uint32_t eu = spec->edges[i].from_node;
                    uint32_t ev = spec->edges[i].to_node;
                    if (eu == cur && rep.node_scc[ev] == c && !spec->node_has_distinct[ev]) {
                        indeg[ev] -= 1u;
                        if (indeg[ev] == 0u) {
                            q[qt++] = ev;
                        }
                    }
                }
            }
            if (qt < non_dist_total) {
                for (u = 0u; u < n; ++u) {
                    if (rep.node_scc[u] == c && !spec->node_has_distinct[u] && indeg[u] > 0u) {
                        rep.offending_node = u;
                        break;
                    }
                }
                rep.status = ZC_DBSP_REC_ERR_MISSING_DISTINCT;
                if (out_report != NULL) {
                    *out_report = rep;
                }
                return rep.status;
            }
        }
    }

    /* Compute minimal SCC stratification over the topological condensation DAG
     * (Kosaraju guarantees inter-SCC edges satisfy node_scc[u] < node_scc[v]). */
    for (c = 0u; c < rep.scc_count; ++c) {
        for (i = 0u; i < spec->num_edges; ++i) {
            uint32_t cu = rep.node_scc[spec->edges[i].from_node];
            uint32_t cv = rep.node_scc[spec->edges[i].to_node];
            if (cu == c && cu != cv) {
                uint32_t req = scc_stratum[cu] +
                    ((spec->edges[i].kind == ZC_DBSP_EDGE_NON_MONOTONE) ? 1u : 0u);
                if (req > scc_stratum[cv]) {
                    scc_stratum[cv] = req;
                }
            }
        }
    }

    rep.max_stratum = 0u;
    for (i = 0u; i < n; ++i) {
        rep.node_stratum[i] = scc_stratum[rep.node_scc[i]];
        if (rep.node_stratum[i] > rep.max_stratum) {
            rep.max_stratum = rep.node_stratum[i];
        }
    }

    rep.status = ZC_DBSP_REC_SAFE;
    if (out_report != NULL) {
        *out_report = rep;
    }
    return ZC_DBSP_REC_SAFE;
}

#ifdef __cplusplus
}
#endif

#endif /* ZCVID_DBSP_H */
