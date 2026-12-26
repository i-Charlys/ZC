/*
 * zc_inplace_mutation.h - Brique 3: In-Place Mutation Algebra on Linearized
 *                            Stack-Allocated Structures (PMA, Zippers & FBIP)
 *                            (Strict Header-Only ISO C11, Zero Heap)
 *
 * Mirrors `lean4/ZcInplaceMutation.lean` and integrates directly with:
 *   - Brique 1 (`csrc/zc_region_dps.h` — LIFO Region Stack & QTT linearity),
 *   - Brique 2 (`csrc/zc_aara_stack.h` — Static Stack High-Water-Mark Bounds).
 *
 * Components:
 *   1. Fixed-Stack Packed Memory Array (`ZcPma`):
 *      - Contiguous stack slice of `M = L * 2^H` slots (`L >= 4*H`),
 *      - Exact cleared-denominator thresholds `tau(h) = (4H-h)/(4H)` and
 *        `rho(h) = (H+h)/(4H)` (50%-75% utilization at root),
 *      - 100% in-place two-pass Bresenham rebalance (0 bytes auxiliary scratch!),
 *      - Exact runtime potential evaluator `zc_pma_potential_4x` verifying
 *        `work + 4*Phi(t_n) <= 4*Phi(t_0) + T * (L + 16*H^2)`.
 *   2. McBride Formal Type Derivatives (`ZcTyExpr`) & Zero-Copy Flat-Array
 *      Huet Zipper (`ZcFlatTree`, `ZcZipper`):
 *      - Symbolic polynomial functor differentiation `d(F)/dX` + chain rule,
 *      - Relative-index linearized binary tree (zero raw pointers inside buffers!),
 *      - Fixed-stack 8-byte crumb trail bounded statically by Brique 2 height `H`,
 *      - O(1) navigation (`go_left`, `go_right`, `go_up`), graft/prune, and
 *        in-place local rotations (`rotate_left`, `rotate_right`).
 *   3. FBIP (Functional-But-In-Place) Reuse Slab (`ZcFbipSlab`) & Algorithms:
 *      - Fixed-capacity slab with per-cell byte size & uniqueness count `rc`,
 *      - Linear `ZcReuseTok` discipline rejecting shared aliases (`rc >= 2`),
 *        free cells (`rc == 0`), size mismatches, and double reuse,
 *      - Strictly iterative (zero C recursion, zero allocation) FBIP algorithms:
 *        `zc_fbip_list_map`, `zc_fbip_list_reverse`, unified Zipper+FBIP
 *        `zc_fbip_tree_transform_zipper` (map & mirror), and 3-node Red-Black
 *        balance `zc_fbip_rb_balance_3nodes`.
 *
 * Safety invariants:
 *   - Zero `malloc` / `calloc` / `realloc` / `free`.
 *   - Strict-aliasing safe (`memcpy` helpers only, never raw struct casts on `uint8_t*`).
 *   - Zero raw `T*` pointers inside relocatable packed buffers (`uint32_t` indices only).
 *   - Overflow-checked arithmetic, `-std=c11 -O3 -Wall -Wextra -Werror -Wpedantic`,
 *     UBSan & ASan clean.
 */

#ifndef ZCVID_INPLACE_MUTATION_H
#define ZCVID_INPLACE_MUTATION_H

#include <limits.h>
#include <stdalign.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <string.h>

#ifdef __cplusplus
extern "C" {
#endif

/* =========================================================================
 * 0. Constants, Status Codes & Strict-Aliasing-Safe Byte Helpers
 * ========================================================================= */

#define ZC_IM_NONE            UINT32_MAX
#define ZC_IM_PMA_SLOT_BYTES  16u
#define ZC_IM_PMA_MAX_HEIGHT  16u
#define ZC_IM_CRUMB_BYTES     8u
#define ZC_IM_CELL_BYTES      24u
#define ZC_IM_TY_MAX_NODES    64u

#define ZC_IM_TAG_NONE        0u
#define ZC_IM_TAG_CONS        1u
#define ZC_IM_TAG_RED         2u
#define ZC_IM_TAG_BLACK       3u

typedef enum {
    ZC_IM_OK                  = 0,
    ZC_IM_ERR_INVALID_ARG     = 1,
    ZC_IM_ERR_OVERFLOW        = 2,
    ZC_IM_ERR_BUFFER_TOO_SMALL = 3,
    ZC_IM_ERR_PMA_FULL        = 4,
    ZC_IM_ERR_PMA_UNDERFLOW   = 5,
    ZC_IM_ERR_NOT_FOUND       = 6,
    ZC_IM_ERR_ZIPPER_DEPTH    = 7,
    ZC_IM_ERR_ZIPPER_BOUND    = 8,
    ZC_IM_ERR_SLAB_FULL       = 9,
    ZC_IM_ERR_SHARED_ALIAS    = 10,
    ZC_IM_ERR_NOT_LIVE        = 11,
    ZC_IM_ERR_SIZE_MISMATCH   = 12,
    ZC_IM_ERR_DOUBLE_REUSE    = 13,
    ZC_IM_ERR_INVARIANT       = 14
} ZcImStatus;

static inline bool zc_im_add_u64(uint64_t a, uint64_t b, uint64_t *out) {
    if (a > UINT64_MAX - b) return false;
    *out = a + b;
    return true;
}

static inline bool zc_im_mul_u64(uint64_t a, uint64_t b, uint64_t *out) {
    if (a == 0u || b == 0u) {
        *out = 0u;
        return true;
    }
    if (a > UINT64_MAX / b) return false;
    *out = a * b;
    return true;
}

static inline uint16_t zc_im_load_u16(const uint8_t *buf, size_t off) {
    uint16_t v = 0u;
    memcpy(&v, buf + off, sizeof(v));
    return v;
}

static inline void zc_im_store_u16(uint8_t *buf, size_t off, uint16_t v) {
    memcpy(buf + off, &v, sizeof(v));
}

static inline uint32_t zc_im_load_u32(const uint8_t *buf, size_t off) {
    uint32_t v = 0u;
    memcpy(&v, buf + off, sizeof(v));
    return v;
}

static inline void zc_im_store_u32(uint8_t *buf, size_t off, uint32_t v) {
    memcpy(buf + off, &v, sizeof(v));
}

static inline int32_t zc_im_load_i32(const uint8_t *buf, size_t off) {
    int32_t v = 0;
    memcpy(&v, buf + off, sizeof(v));
    return v;
}

static inline void zc_im_store_i32(uint8_t *buf, size_t off, int32_t v) {
    memcpy(buf + off, &v, sizeof(v));
}

static inline int64_t zc_im_load_i64(const uint8_t *buf, size_t off) {
    int64_t v = 0;
    memcpy(&v, buf + off, sizeof(v));
    return v;
}

static inline void zc_im_store_i64(uint8_t *buf, size_t off, int64_t v) {
    memcpy(buf + off, &v, sizeof(v));
}

/* =========================================================================
 * 1. Fixed-Stack Packed Memory Array (PMA) — O(log^2 M) Amortized, 0 Scratch
 * =========================================================================
 *
 * Slot layout (ZC_IM_PMA_SLOT_BYTES = 16 bytes, strict-aliasing safe):
 *   [0..7]   int64_t key
 *   [8..11]  int32_t val
 *   [12]     uint8_t occupied (0 = empty, 1 = occupied)
 *   [13..15] reserved zero bytes
 */

typedef struct {
    uint8_t *buf;            /* Caller-owned fixed stack slice (M * 16 bytes) */
    uint32_t leaf_size;      /* L >= 4 * H */
    uint32_t height;         /* H in [1, ZC_IM_PMA_MAX_HEIGHT] */
    uint32_t capacity;       /* M = L * 2^H */
    uint32_t count;          /* Current number of occupied elements */
    uint32_t max_count;      /* Exact root upper cap = (3 * M) / 4 */
    uint32_t min_count;      /* Exact root lower floor = M / 2 */
    bool     enforce_lower;  /* If true, maintains full [rho_h, tau_h] on delete */
    uint64_t total_slot_ops; /* Exact physical slot work counter */
    uint64_t rebalance_ops;  /* Number of triggered window rebalances */
    uint64_t op_count;       /* Number of completed inserts/deletes */
} ZcPma;

static inline uint32_t zc_pma_window_size(uint32_t leaf_size, uint32_t h) {
    return leaf_size << h;
}

static inline uint64_t zc_pma_upper_num(uint32_t H, uint32_t h) {
    return (uint64_t)(4u * H - h);
}

static inline uint64_t zc_pma_lower_num(uint32_t H, uint32_t h) {
    return (uint64_t)(H + h);
}

static inline bool zc_pma_in_upper(uint32_t H, uint32_t L, uint32_t h, uint32_t c) {
    uint64_t lhs = (uint64_t)(4u * H) * (uint64_t)c;
    uint64_t rhs = zc_pma_upper_num(H, h) * (uint64_t)zc_pma_window_size(L, h);
    return lhs <= rhs;
}

static inline bool zc_pma_in_lower(uint32_t H, uint32_t L, uint32_t h, uint32_t c) {
    uint64_t lhs = zc_pma_lower_num(H, h) * (uint64_t)zc_pma_window_size(L, h);
    uint64_t rhs = (uint64_t)(4u * H) * (uint64_t)c;
    return lhs <= rhs;
}

static inline bool zc_pma_in_bounds(uint32_t H, uint32_t L, uint32_t h, uint32_t c, bool check_lower) {
    if (!zc_pma_in_upper(H, L, h, c)) return false;
    if (check_lower && !zc_pma_in_lower(H, L, h, c)) return false;
    return true;
}

static inline uint8_t zc_pma_slot_occ(const ZcPma *pma, uint32_t idx) {
    return pma->buf[(size_t)idx * ZC_IM_PMA_SLOT_BYTES + 12u];
}

static inline int64_t zc_pma_slot_key(const ZcPma *pma, uint32_t idx) {
    return zc_im_load_i64(pma->buf, (size_t)idx * ZC_IM_PMA_SLOT_BYTES);
}

static inline int32_t zc_pma_slot_val(const ZcPma *pma, uint32_t idx) {
    return zc_im_load_i32(pma->buf, (size_t)idx * ZC_IM_PMA_SLOT_BYTES + 8u);
}

static inline void zc_pma_slot_write(ZcPma *pma, uint32_t idx, int64_t key, int32_t val) {
    size_t off = (size_t)idx * ZC_IM_PMA_SLOT_BYTES;
    zc_im_store_i64(pma->buf, off, key);
    zc_im_store_i32(pma->buf, off + 8u, val);
    pma->buf[off + 12u] = 1u;
    pma->buf[off + 13u] = 0u;
    pma->buf[off + 14u] = 0u;
    pma->buf[off + 15u] = 0u;
}

static inline void zc_pma_slot_clear(ZcPma *pma, uint32_t idx) {
    size_t off = (size_t)idx * ZC_IM_PMA_SLOT_BYTES;
    memset(pma->buf + off, 0, ZC_IM_PMA_SLOT_BYTES);
}

static inline void zc_pma_slot_move(ZcPma *pma, uint32_t dst, uint32_t src) {
    if (dst == src) return;
    size_t doff = (size_t)dst * ZC_IM_PMA_SLOT_BYTES;
    size_t soff = (size_t)src * ZC_IM_PMA_SLOT_BYTES;
    memcpy(pma->buf + doff, pma->buf + soff, ZC_IM_PMA_SLOT_BYTES);
    memset(pma->buf + soff, 0, ZC_IM_PMA_SLOT_BYTES);
}

static inline ZcImStatus zc_pma_required_bytes(uint32_t leaf_size, uint32_t height, uint64_t *out_bytes) {
    if (out_bytes == NULL || height < 1u || height > ZC_IM_PMA_MAX_HEIGHT) {
        return ZC_IM_ERR_INVALID_ARG;
    }
    if (leaf_size < 4u * height) {
        return ZC_IM_ERR_INVALID_ARG;
    }
    uint64_t cap = (uint64_t)leaf_size << height;
    if (cap > (uint64_t)UINT32_MAX / ZC_IM_PMA_SLOT_BYTES) {
        return ZC_IM_ERR_OVERFLOW;
    }
    uint64_t bytes = 0u;
    if (!zc_im_mul_u64(cap, (uint64_t)ZC_IM_PMA_SLOT_BYTES, &bytes)) {
        return ZC_IM_ERR_OVERFLOW;
    }
    *out_bytes = bytes;
    return ZC_IM_OK;
}

static inline ZcImStatus zc_pma_init(
    ZcPma *pma,
    uint8_t *buf,
    size_t buf_bytes,
    uint32_t leaf_size,
    uint32_t height,
    bool enforce_lower
) {
    if (pma == NULL || buf == NULL) return ZC_IM_ERR_INVALID_ARG;
    uint64_t req = 0u;
    ZcImStatus st = zc_pma_required_bytes(leaf_size, height, &req);
    if (st != ZC_IM_OK) return st;
    if ((uint64_t)buf_bytes < req) return ZC_IM_ERR_BUFFER_TOO_SMALL;

    uint32_t cap = leaf_size << height;
    memset(buf, 0, (size_t)req);

    pma->buf = buf;
    pma->leaf_size = leaf_size;
    pma->height = height;
    pma->capacity = cap;
    pma->count = 0u;
    pma->max_count = (uint32_t)(((uint64_t)3u * (uint64_t)cap) / 4u);
    pma->min_count = cap / 2u;
    pma->enforce_lower = enforce_lower;
    pma->total_slot_ops = 0u;
    pma->rebalance_ops = 0u;
    pma->op_count = 0u;
    return ZC_IM_OK;
}

static inline uint32_t zc_pma_count_range(const ZcPma *pma, uint32_t lo, uint32_t width) {
    uint32_t c = 0u;
    for (uint32_t i = 0u; i < width; ++i) {
        if (zc_pma_slot_occ(pma, lo + i) != 0u) c++;
    }
    return c;
}

/*
 * 100% In-Place Two-Pass Bresenham Rebalance (ZERO auxiliary buffer!):
 *   Pass 1 (left-to-right): compacts all `c` elements to `[lo, lo + c)`.
 *   Pass 2 (right-to-left): moves element `i` (`c-1` down to `0`) from `lo + i`
 *                           to `lo + (i * width) / c >= lo + i`.
 * Matches `bresenhamPos` & `spreadEven` in `lean4/ZcInplaceMutation.lean`.
 */
static inline void zc_pma_rebalance_window(ZcPma *pma, uint32_t lo, uint32_t width) {
    uint32_t c = 0u;
    for (uint32_t i = 0u; i < width; ++i) {
        if (zc_pma_slot_occ(pma, lo + i) != 0u) {
            if (lo + c != lo + i) {
                zc_pma_slot_move(pma, lo + c, lo + i);
            }
            c++;
        }
    }
    if (c > 0u) {
        for (uint32_t rev = c; rev > 0u; --rev) {
            uint32_t i = rev - 1u;
            uint32_t dst = lo + (uint32_t)(((uint64_t)i * (uint64_t)width) / (uint64_t)c);
            if (dst != lo + i) {
                zc_pma_slot_move(pma, dst, lo + i);
            }
        }
    }
    pma->total_slot_ops += (uint64_t)width;
    pma->rebalance_ops++;
}

/*
 * 100% In-Place Two-Pass Bresenham Rebalance WITH Simultaneous Sorted Insertion
 * (ZERO auxiliary buffer, exact 1-to-1 match with Lean 4 `PmaStep`!):
 *   Pass 1 (left-to-right): compacts all `c` existing elements to `[lo, lo + c)`.
 *   Insert (in-place):      shifts elements `>= key` one slot right into empty
 *                           slot `lo + c` (`c + 1 <= width` guaranteed!) and
 *                           writes `(key, val)` in sorted position (`c' = c + 1`).
 *   Pass 2 (right-to-left): spreads all `c'` elements from `[lo, lo + c')` to
 *                           `lo + (i * width) / c' >= lo + i`.
 */
static inline void zc_pma_rebalance_window_with_insert(
    ZcPma *pma,
    uint32_t lo,
    uint32_t width,
    int64_t key,
    int32_t val
) {
    uint32_t c = 0u;
    for (uint32_t i = 0u; i < width; ++i) {
        if (zc_pma_slot_occ(pma, lo + i) != 0u) {
            if (lo + c != lo + i) {
                zc_pma_slot_move(pma, lo + c, lo + i);
            }
            c++;
        }
    }
    /* Insert (key, val) in sorted order into dense [lo, lo + c), using empty lo + c */
    uint32_t ins = c;
    while (ins > 0u && zc_pma_slot_key(pma, lo + ins - 1u) >= key) {
        zc_pma_slot_move(pma, lo + ins, lo + ins - 1u);
        ins--;
    }
    zc_pma_slot_write(pma, lo + ins, key, val);
    c++;
    for (uint32_t rev = c; rev > 0u; --rev) {
        uint32_t i = rev - 1u;
        uint32_t dst = lo + (uint32_t)(((uint64_t)i * (uint64_t)width) / (uint64_t)c);
        if (dst != lo + i) {
            zc_pma_slot_move(pma, dst, lo + i);
        }
    }
    pma->total_slot_ops += (uint64_t)width;
    pma->rebalance_ops++;
}

/*
 * Bulk-load a sorted sequence of `n` key/value pairs (`n <= max_count`, and
 * if `enforce_lower`, `n >= min_count`) in evenly spread Bresenham layout
 * (`treePot == 0` identically!).
 */
static inline ZcImStatus zc_pma_bulk_load_sorted(
    ZcPma *pma,
    const int64_t *keys,
    const int32_t *vals,
    uint32_t n
) {
    if (pma == NULL || pma->buf == NULL || (n > 0u && (keys == NULL || vals == NULL))) {
        return ZC_IM_ERR_INVALID_ARG;
    }
    if (n > pma->max_count) return ZC_IM_ERR_PMA_FULL;
    if (pma->enforce_lower && n < pma->min_count) return ZC_IM_ERR_PMA_UNDERFLOW;
    for (uint32_t i = 1u; i < n; ++i) {
        if (keys[i] < keys[i - 1u]) return ZC_IM_ERR_INVALID_ARG;
    }
    memset(pma->buf, 0, (size_t)pma->capacity * ZC_IM_PMA_SLOT_BYTES);
    for (uint32_t i = 0u; i < n; ++i) {
        uint32_t dst = (uint32_t)(((uint64_t)i * (uint64_t)pma->capacity) / (uint64_t)n);
        zc_pma_slot_write(pma, dst, keys[i], vals[i]);
    }
    pma->count = n;
    pma->total_slot_ops = 0u;
    pma->rebalance_ops = 0u;
    pma->op_count = 0u;
    return ZC_IM_OK;
}

/* Sparse binary search: returns index of first occupied slot with key >= target,
 * or `pma->capacity` if all occupied keys are < target. */
static inline uint32_t zc_pma_lower_bound_slot(const ZcPma *pma, int64_t key) {
    uint32_t lo = 0u;
    uint32_t hi = pma->capacity;
    while (lo < hi) {
        uint32_t mid = lo + (hi - lo) / 2u;
        /* Probe right from mid to find an occupied slot in [mid, hi) */
        uint32_t probe = mid;
        while (probe < hi && zc_pma_slot_occ(pma, probe) == 0u) {
            probe++;
        }
        if (probe == hi) {
            /* Entire [mid, hi) is empty */
            hi = mid;
        } else {
            int64_t k = zc_pma_slot_key(pma, probe);
            if (k < key) {
                lo = probe + 1u;
            } else {
                hi = mid;
            }
        }
    }
    /* Advance lo to the first occupied slot if any */
    while (lo < pma->capacity && zc_pma_slot_occ(pma, lo) == 0u) {
        lo++;
    }
    return lo;
}

static inline ZcImStatus zc_pma_find(const ZcPma *pma, int64_t key, int32_t *out_val) {
    if (pma == NULL || pma->buf == NULL) return ZC_IM_ERR_INVALID_ARG;
    uint32_t idx = zc_pma_lower_bound_slot(pma, key);
    if (idx < pma->capacity && zc_pma_slot_occ(pma, idx) != 0u && zc_pma_slot_key(pma, idx) == key) {
        if (out_val != NULL) *out_val = zc_pma_slot_val(pma, idx);
        return ZC_IM_OK;
    }
    return ZC_IM_ERR_NOT_FOUND;
}

/* Climb from leaf `leaf_idx` to the lowest ancestor in bounds and rebalance it. */
static inline ZcImStatus zc_pma_fix_from_leaf(ZcPma *pma, uint32_t leaf_idx, bool check_lower) {
    uint32_t h = 0u;
    uint32_t lo = leaf_idx * pma->leaf_size;
    uint32_t width = pma->leaf_size;
    uint32_t cnt = zc_pma_count_range(pma, lo, width);
    if (zc_pma_in_bounds(pma->height, pma->leaf_size, 0u, cnt, check_lower)) {
        return ZC_IM_OK;
    }
    while (h < pma->height) {
        h++;
        width <<= 1u;
        lo = (leaf_idx >> h) * width;
        cnt = zc_pma_count_range(pma, lo, width);
        if (zc_pma_in_bounds(pma->height, pma->leaf_size, h, cnt, check_lower)) {
            zc_pma_rebalance_window(pma, lo, width);
            return ZC_IM_OK;
        }
    }
    return ZC_IM_ERR_INVARIANT;
}

/*
 * Insert `(key, val)` in sorted order inside the fixed stack slice.
 * If the target leaf is already full (`L` occupied elements), climbs to the
 * lowest in-bounds ancestor for `wcnt + 1` and performs a single 100% in-place
 * Bresenham rebalance including `(key, val)` (exact 1-to-1 match with Lean 4
 * `PmaStep`: zero auxiliary scratch, zero post-rebalance potential residue!).
 */
static inline ZcImStatus zc_pma_insert(ZcPma *pma, int64_t key, int32_t val) {
    if (pma == NULL || pma->buf == NULL || pma->leaf_size == 0u || pma->capacity == 0u) {
        return ZC_IM_ERR_INVALID_ARG;
    }
    if (pma->count >= pma->max_count) return ZC_IM_ERR_PMA_FULL;

    uint32_t pos = zc_pma_lower_bound_slot(pma, key);
    /* Determine target leaf index */
    uint32_t leaf_idx = (pos < pma->capacity)
        ? (pos / pma->leaf_size)
        : ((pma->capacity / pma->leaf_size) - 1u);
    uint32_t leaf_lo = leaf_idx * pma->leaf_size;
    uint32_t leaf_hi = leaf_lo + pma->leaf_size;

    uint32_t leaf_cnt = zc_pma_count_range(pma, leaf_lo, pma->leaf_size);
    bool chk_lo_after = pma->enforce_lower && (pma->count + 1u >= pma->min_count);
    if (leaf_cnt == pma->leaf_size) {
        /* Exact 1-to-1 Lean `PmaStep`: leaf would become `L + 1 > tau(0)*L`, so
         * climb to the lowest ancestor where `wcnt + 1` is in-bounds and spread
         * all `wcnt + 1` elements (including `(key, val)`) in-place! */
        uint32_t h = 0u;
        bool rebalanced = false;
        while (h < pma->height) {
            h++;
            uint32_t w = pma->leaf_size << h;
            uint32_t wlo = (leaf_idx >> h) * w;
            uint32_t wcnt = zc_pma_count_range(pma, wlo, w);
            if (zc_pma_in_bounds(pma->height, pma->leaf_size, h, wcnt + 1u, chk_lo_after)) {
                zc_pma_rebalance_window_with_insert(pma, wlo, w, key, val);
                rebalanced = true;
                break;
            }
        }
        if (!rebalanced) return ZC_IM_ERR_PMA_FULL;
        pma->count++;
        pma->total_slot_ops += (uint64_t)pma->leaf_size;
        pma->op_count++;
        /* One-time root normalization when crossing from empty up to `min_count`
         * under `enforce_lower = true` so every leaf outside `[wlo, wlo + w)` also
         * enters `[rho(0), tau(0)]`. */
        if (pma->enforce_lower && pma->count == pma->min_count && h < pma->height) {
            zc_pma_rebalance_window(pma, 0u, pma->capacity);
        }
        return ZC_IM_OK;
    }

    /* Target leaf has at least one free slot: insert in sorted order inside [leaf_lo, leaf_hi). */
    uint32_t ins = (pos >= leaf_lo && pos < leaf_hi) ? pos : leaf_hi;
    /* Prefer shifting right into a free slot at or after `ins` within the leaf */
    uint32_t gap = ins;
    while (gap < leaf_hi && zc_pma_slot_occ(pma, gap) != 0u) {
        gap++;
    }
    if (gap < leaf_hi) {
        /* Shift [ins, gap) one slot right */
        for (uint32_t k = gap; k > ins; --k) {
            zc_pma_slot_move(pma, k, k - 1u);
        }
        zc_pma_slot_write(pma, ins, key, val);
    } else {
        /* No gap at/after `ins`; shift left into nearest gap before `ins` within leaf */
        uint32_t lgap = ins;
        bool found = false;
        while (lgap > leaf_lo) {
            lgap--;
            if (zc_pma_slot_occ(pma, lgap) == 0u) {
                found = true;
                break;
            }
        }
        if (!found) return ZC_IM_ERR_INVARIANT;
        for (uint32_t k = lgap; k + 1u < ins; ++k) {
            zc_pma_slot_move(pma, k, k + 1u);
        }
        zc_pma_slot_write(pma, ins - 1u, key, val);
    }

    pma->count++;
    pma->total_slot_ops += (uint64_t)pma->leaf_size;
    pma->op_count++;

    /* One-time root normalization when crossing `min_count - 1 -> min_count` from empty
     * under `enforce_lower = true` (fixes `H = 1` / sparse-sibling leaves at `min_count`). */
    if (pma->enforce_lower && pma->count == pma->min_count) {
        zc_pma_rebalance_window(pma, 0u, pma->capacity);
        return ZC_IM_OK;
    }

    return zc_pma_fix_from_leaf(pma, leaf_idx, chk_lo_after);
}

static inline ZcImStatus zc_pma_delete(ZcPma *pma, int64_t key) {
    if (pma == NULL || pma->buf == NULL) return ZC_IM_ERR_INVALID_ARG;
    if (pma->count == 0u) return ZC_IM_ERR_NOT_FOUND;
    if (pma->enforce_lower && pma->count <= pma->min_count) {
        return ZC_IM_ERR_PMA_UNDERFLOW;
    }

    uint32_t idx = zc_pma_lower_bound_slot(pma, key);
    if (idx >= pma->capacity || zc_pma_slot_occ(pma, idx) == 0u || zc_pma_slot_key(pma, idx) != key) {
        return ZC_IM_ERR_NOT_FOUND;
    }
    uint32_t leaf_idx = idx / pma->leaf_size;
    zc_pma_slot_clear(pma, idx);
    pma->count--;
    pma->total_slot_ops += (uint64_t)pma->leaf_size;
    pma->op_count++;

    bool chk_lo = pma->enforce_lower && (pma->count >= pma->min_count);
    return zc_pma_fix_from_leaf(pma, leaf_idx, chk_lo);
}

/* Exact C11 implementation of `4 * treePot H L` from `lean4/ZcInplaceMutation.lean`! */
static inline uint64_t zc_pma_potential_4x(const ZcPma *pma) {
    uint64_t total_pot = 0u;
    uint32_t H = pma->height;
    uint32_t L = pma->leaf_size;
    for (uint32_t h = 0u; h < H; ++h) {
        uint32_t w = L << h;
        uint32_t num_nodes = 1u << (H - h);
        uint64_t up_ceil = zc_pma_upper_num(H, h + 1u) * (uint64_t)w + 2u * (uint64_t)H;
        uint64_t lo_raw  = zc_pma_lower_num(H, h + 1u) * (uint64_t)w;
        uint64_t lo_floor = (lo_raw > 2u * (uint64_t)H) ? (lo_raw - 2u * (uint64_t)H) : 0u;
        for (uint32_t b = 0u; b < num_nodes; ++b) {
            uint32_t c = zc_pma_count_range(pma, b * w, w);
            uint64_t scaled = (uint64_t)(4u * H) * (uint64_t)c;
            uint64_t np = 0u;
            if (scaled > up_ceil) np += (scaled - up_ceil);
            if (pma->enforce_lower && lo_floor > scaled) np += (lo_floor - scaled);
            total_pot += np;
        }
    }
    return 4u * total_pot;
}

/* Exhaustively verify sortedness, exact count, and density invariants. */
static inline ZcImStatus zc_pma_verify_invariants(const ZcPma *pma) {
    if (pma == NULL || pma->buf == NULL) return ZC_IM_ERR_INVALID_ARG;
    uint32_t seen = 0u;
    bool has_prev = false;
    int64_t prev = 0;
    for (uint32_t i = 0u; i < pma->capacity; ++i) {
        if (zc_pma_slot_occ(pma, i) != 0u) {
            int64_t k = zc_pma_slot_key(pma, i);
            if (has_prev && k < prev) return ZC_IM_ERR_INVARIANT;
            prev = k;
            has_prev = true;
            seen++;
        }
    }
    if (seen != pma->count) return ZC_IM_ERR_INVARIANT;
    if (pma->count > pma->max_count) return ZC_IM_ERR_INVARIANT;
    if (pma->enforce_lower && pma->count < pma->min_count) return ZC_IM_ERR_INVARIANT;
    /* Check leaf thresholds */
    uint32_t num_leaves = 1u << pma->height;
    bool chk_lo = pma->enforce_lower && (pma->count >= pma->min_count);
    for (uint32_t lf = 0u; lf < num_leaves; ++lf) {
        uint32_t lc = zc_pma_count_range(pma, lf * pma->leaf_size, pma->leaf_size);
        if (!zc_pma_in_bounds(pma->height, pma->leaf_size, 0u, lc, chk_lo)) {
            return ZC_IM_ERR_INVARIANT;
        }
    }
    return ZC_IM_OK;
}

/* =========================================================================
 * 2. McBride Formal Type Derivatives (dT) & Fixed-Stack Flat-Array Zipper
 * ========================================================================= */

typedef enum {
    ZC_TY_ZERO  = 0,
    ZC_TY_ONE   = 1,
    ZC_TY_VAR   = 2,
    ZC_TY_CONST = 3,
    ZC_TY_ADD   = 4,
    ZC_TY_MUL   = 5
} ZcTyKind;

typedef struct {
    ZcTyKind kind;
    uint32_t k;     /* payload size for ZC_TY_CONST */
    uint32_t lhs;   /* child index for ADD/MUL */
    uint32_t rhs;   /* child index for ADD/MUL */
} ZcTyNode;

typedef struct {
    ZcTyNode nodes[ZC_IM_TY_MAX_NODES];
    uint32_t count;
} ZcTyArena;

static inline uint32_t zc_ty_add_node(ZcTyArena *a, ZcTyKind kind, uint32_t k, uint32_t lhs, uint32_t rhs) {
    if (a == NULL || a->count >= ZC_IM_TY_MAX_NODES) return ZC_IM_NONE;
    uint32_t idx = a->count++;
    a->nodes[idx].kind = kind;
    a->nodes[idx].k = k;
    a->nodes[idx].lhs = lhs;
    a->nodes[idx].rhs = rhs;
    return idx;
}

/* Iterative-safe evaluation of `⟦F⟧(x)` and `⟦∂F⟧(x)` simultaneously via dual numbers!
 * (Dual-number forward differentiation `(F(x), F'(x))` is mathematically identical to
 * McBride's symbolic derivative `deriv F` evaluated at `x`!) */
static inline ZcImStatus zc_ty_eval_and_deriv(
    const ZcTyArena *a,
    uint32_t root,
    uint64_t x,
    uint64_t *out_val,
    uint64_t *out_deriv
) {
    if (a == NULL || a->count > ZC_IM_TY_MAX_NODES || root >= a->count ||
        out_val == NULL || out_deriv == NULL) {
        return ZC_IM_ERR_INVALID_ARG;
    }
    uint64_t val[ZC_IM_TY_MAX_NODES];
    uint64_t der[ZC_IM_TY_MAX_NODES];
    /* Nodes are constructed bottom-up (DAG topological order: children < parent). */
    for (uint32_t i = 0u; i <= root; ++i) {
        const ZcTyNode *nd = &a->nodes[i];
        switch (nd->kind) {
            case ZC_TY_ZERO:
                val[i] = 0u; der[i] = 0u;
                break;
            case ZC_TY_ONE:
                val[i] = 1u; der[i] = 0u;
                break;
            case ZC_TY_VAR:
                val[i] = x; der[i] = 1u;
                break;
            case ZC_TY_CONST:
                val[i] = (uint64_t)nd->k; der[i] = 0u;
                break;
            case ZC_TY_ADD: {
                if (nd->lhs >= i || nd->rhs >= i) return ZC_IM_ERR_INVALID_ARG;
                if (!zc_im_add_u64(val[nd->lhs], val[nd->rhs], &val[i])) return ZC_IM_ERR_OVERFLOW;
                if (!zc_im_add_u64(der[nd->lhs], der[nd->rhs], &der[i])) return ZC_IM_ERR_OVERFLOW;
                break;
            }
            case ZC_TY_MUL: {
                if (nd->lhs >= i || nd->rhs >= i) return ZC_IM_ERR_INVALID_ARG;
                uint64_t t1 = 0u, t2 = 0u;
                if (!zc_im_mul_u64(val[nd->lhs], val[nd->rhs], &val[i])) return ZC_IM_ERR_OVERFLOW;
                if (!zc_im_mul_u64(der[nd->lhs], val[nd->rhs], &t1)) return ZC_IM_ERR_OVERFLOW;
                if (!zc_im_mul_u64(val[nd->lhs], der[nd->rhs], &t2)) return ZC_IM_ERR_OVERFLOW;
                if (!zc_im_add_u64(t1, t2, &der[i])) return ZC_IM_ERR_OVERFLOW;
                break;
            }
            default:
                return ZC_IM_ERR_INVALID_ARG;
        }
    }
    *out_val = val[root];
    *out_deriv = der[root];
    return ZC_IM_OK;
}

/* =========================================================================
 * 3. Unified Fixed-Capacity FBIP Slab & Zero-Copy Flat-Array Zipper
 * =========================================================================
 *
 * Cell layout inside caller-owned `uint8_t *buf` (ZC_IM_CELL_BYTES = 24 bytes):
 *   [0..7]   int64_t  val
 *   [8..11]  uint32_t left       (ZC_IM_NONE = null / nil)
 *   [12..15] uint32_t right      (ZC_IM_NONE = null / nil)
 *   [16..19] uint32_t rc         (0 = free/token-owned, 1 = unique, >= 2 = shared)
 *   [20..21] uint16_t cell_size  (constructor byte size)
 *   [22..23] uint16_t tag        (constructor tag)
 *
 * Zipper crumb layout inside caller-owned `uint8_t *trail_buf` (8 bytes):
 *   [0..3]   uint32_t parent_idx
 *   [4]      uint8_t  went_left  (1 = went left, 0 = went right)
 *   [5..7]   reserved zero bytes
 */

typedef struct {
    uint8_t *buf;
    uint32_t capacity;       /* Fixed max cell count */
    uint32_t bump;           /* Next never-used cell index */
    uint32_t live_count;     /* Current live (rc > 0) cell count */
    uint64_t alloc_count;    /* Monotone count of NEW allocations */
    uint64_t reuse_count;    /* Monotone count of FBIP IN-PLACE reuses */
} ZcFbipSlab;

typedef struct {
    uint32_t addr;
    uint16_t tok_size;
    bool     valid;          /* Linear flag: set false immediately upon consumption! */
} ZcReuseTok;

static inline int64_t zc_slab_val(const ZcFbipSlab *s, uint32_t idx) {
    return zc_im_load_i64(s->buf, (size_t)idx * ZC_IM_CELL_BYTES);
}
static inline uint32_t zc_slab_left(const ZcFbipSlab *s, uint32_t idx) {
    return zc_im_load_u32(s->buf, (size_t)idx * ZC_IM_CELL_BYTES + 8u);
}
static inline uint32_t zc_slab_right(const ZcFbipSlab *s, uint32_t idx) {
    return zc_im_load_u32(s->buf, (size_t)idx * ZC_IM_CELL_BYTES + 12u);
}
static inline uint32_t zc_slab_rc(const ZcFbipSlab *s, uint32_t idx) {
    if (idx >= s->bump) return 0u;
    return zc_im_load_u32(s->buf, (size_t)idx * ZC_IM_CELL_BYTES + 16u);
}
static inline uint16_t zc_slab_size(const ZcFbipSlab *s, uint32_t idx) {
    return zc_im_load_u16(s->buf, (size_t)idx * ZC_IM_CELL_BYTES + 20u);
}
static inline uint16_t zc_slab_tag(const ZcFbipSlab *s, uint32_t idx) {
    return zc_im_load_u16(s->buf, (size_t)idx * ZC_IM_CELL_BYTES + 22u);
}

static inline void zc_slab_write_raw(
    ZcFbipSlab *s,
    uint32_t idx,
    int64_t val,
    uint32_t left,
    uint32_t right,
    uint32_t rc,
    uint16_t cell_size,
    uint16_t tag
) {
    size_t off = (size_t)idx * ZC_IM_CELL_BYTES;
    zc_im_store_i64(s->buf, off, val);
    zc_im_store_u32(s->buf, off + 8u, left);
    zc_im_store_u32(s->buf, off + 12u, right);
    zc_im_store_u32(s->buf, off + 16u, rc);
    zc_im_store_u16(s->buf, off + 20u, cell_size);
    zc_im_store_u16(s->buf, off + 22u, tag);
}

static inline ZcImStatus zc_fbip_slab_init(
    ZcFbipSlab *s,
    uint8_t *buf,
    size_t buf_bytes,
    uint32_t capacity
) {
    if (s == NULL || buf == NULL || capacity == 0u) return ZC_IM_ERR_INVALID_ARG;
    uint64_t req = 0u;
    if (!zc_im_mul_u64((uint64_t)capacity, (uint64_t)ZC_IM_CELL_BYTES, &req)) {
        return ZC_IM_ERR_OVERFLOW;
    }
    if ((uint64_t)buf_bytes < req) return ZC_IM_ERR_BUFFER_TOO_SMALL;
    /* Lazy init: cells [0, bump) are fully written on bump-alloc; cells [bump, capacity)
     * are never read, avoiding eager physical page faults on large .bss/TLS slabs. */
    s->buf = buf;
    s->capacity = capacity;
    s->bump = 0u;
    s->live_count = 0u;
    s->alloc_count = 0u;
    s->reuse_count = 0u;
    return ZC_IM_OK;
}

static inline ZcImStatus zc_fbip_alloc_cell(
    ZcFbipSlab *s,
    uint16_t cell_size,
    uint16_t tag,
    int64_t val,
    uint32_t left,
    uint32_t right,
    uint32_t *out_idx
) {
    if (s == NULL || s->buf == NULL || out_idx == NULL || cell_size == 0u) {
        return ZC_IM_ERR_INVALID_ARG;
    }
    if ((left != ZC_IM_NONE && left >= s->capacity) ||
        (right != ZC_IM_NONE && right >= s->capacity)) {
        return ZC_IM_ERR_INVALID_ARG;
    }
    if (s->bump >= s->capacity) return ZC_IM_ERR_SLAB_FULL;
    uint32_t idx = s->bump++;
    zc_slab_write_raw(s, idx, val, left, right, 1u, cell_size, tag);
    s->live_count++;
    s->alloc_count++;
    *out_idx = idx;
    return ZC_IM_OK;
}

static inline ZcImStatus zc_fbip_inc_rc(ZcFbipSlab *s, uint32_t idx) {
    if (s == NULL || s->buf == NULL || idx >= s->capacity) return ZC_IM_ERR_INVALID_ARG;
    uint32_t rc = zc_slab_rc(s, idx);
    if (rc == 0u) return ZC_IM_ERR_NOT_LIVE;
    if (rc == UINT32_MAX) return ZC_IM_ERR_OVERFLOW;
    zc_im_store_u32(s->buf, (size_t)idx * ZC_IM_CELL_BYTES + 16u, rc + 1u);
    return ZC_IM_OK;
}

/* Perceus / FBIP `tryDropReuse`:
 * - `rc == 1` -> sets `rc = 0`, returns valid linear `ZcReuseTok` (ZC_IM_OK).
 * - `rc >= 2` -> decrements `rc`, returns invalid token (ZC_IM_ERR_SHARED_ALIAS).
 * - `rc == 0` -> returns invalid token (ZC_IM_ERR_NOT_LIVE). */
static inline ZcImStatus zc_fbip_try_drop_reuse(
    ZcFbipSlab *s,
    uint32_t idx,
    ZcReuseTok *out_tok
) {
    if (out_tok != NULL) {
        out_tok->addr = ZC_IM_NONE;
        out_tok->tok_size = 0u;
        out_tok->valid = false;
    }
    if (s == NULL || s->buf == NULL || out_tok == NULL || idx >= s->capacity) {
        return ZC_IM_ERR_INVALID_ARG;
    }
    uint32_t rc = zc_slab_rc(s, idx);
    if (rc == 0u) return ZC_IM_ERR_NOT_LIVE;
    if (rc == 1u) {
        zc_im_store_u32(s->buf, (size_t)idx * ZC_IM_CELL_BYTES + 16u, 0u);
        s->live_count--;
        out_tok->addr = idx;
        out_tok->tok_size = zc_slab_size(s, idx);
        out_tok->valid = true;
        return ZC_IM_OK;
    }
    zc_im_store_u32(s->buf, (size_t)idx * ZC_IM_CELL_BYTES + 16u, rc - 1u);
    return ZC_IM_ERR_SHARED_ALIAS;
}

/* FBIP in-place overwrite via linear `ZcReuseTok` (0 allocations, +1 reuse!).
 * Strictly enforces size equality AND linear single-use! */
static inline ZcImStatus zc_fbip_reuse_overwrite(
    ZcFbipSlab *s,
    ZcReuseTok *tok,
    uint16_t req_size,
    uint16_t tag,
    int64_t val,
    uint32_t left,
    uint32_t right
) {
    if (s == NULL || s->buf == NULL || tok == NULL || req_size == 0u) {
        return ZC_IM_ERR_INVALID_ARG;
    }
    if ((left != ZC_IM_NONE && left >= s->capacity) ||
        (right != ZC_IM_NONE && right >= s->capacity)) {
        return ZC_IM_ERR_INVALID_ARG;
    }
    if (!tok->valid || tok->addr >= s->bump || tok->addr >= s->capacity) return ZC_IM_ERR_DOUBLE_REUSE;
    if (tok->tok_size != req_size || zc_slab_size(s, tok->addr) != req_size) {
        return ZC_IM_ERR_SIZE_MISMATCH;
    }
    if (zc_slab_rc(s, tok->addr) != 0u) {
        return ZC_IM_ERR_DOUBLE_REUSE;
    }
    zc_slab_write_raw(s, tok->addr, val, left, right, 1u, req_size, tag);
    tok->valid = false;
    s->live_count++;
    s->reuse_count++;
    return ZC_IM_OK;
}

/* -------------------------------------------------------------------------
 * 3.1 Fixed-Stack Zero-Copy Huet Zipper over `ZcFbipSlab` (Zero Pointers!)
 * ------------------------------------------------------------------------- */

typedef struct {
    ZcFbipSlab *slab;
    uint8_t    *trail_buf;   /* Caller-owned fixed stack slice (max_depth * 8 B) */
    uint32_t    max_depth;   /* Static height bound certified by Brique 2! */
    uint32_t    depth;       /* Current trail length */
    uint32_t    focus;       /* Current focus node index (`ZC_IM_NONE` = leaf) */
    uint32_t    root;        /* Current root node index (kept up-to-date on rotations/grafts!) */
} ZcZipper;

static inline ZcImStatus zc_zip_init(
    ZcZipper *z,
    ZcFbipSlab *slab,
    uint8_t *trail_buf,
    size_t trail_bytes,
    uint32_t max_depth,
    uint32_t root
) {
    if (z == NULL || slab == NULL || slab->buf == NULL ||
        (max_depth > 0u && trail_buf == NULL)) {
        return ZC_IM_ERR_INVALID_ARG;
    }
    uint64_t req = 0u;
    if (!zc_im_mul_u64((uint64_t)max_depth, (uint64_t)ZC_IM_CRUMB_BYTES, &req)) {
        return ZC_IM_ERR_OVERFLOW;
    }
    if ((uint64_t)trail_bytes < req) return ZC_IM_ERR_BUFFER_TOO_SMALL;
    if (root != ZC_IM_NONE) {
        if (root >= slab->capacity) return ZC_IM_ERR_INVALID_ARG;
        if (zc_slab_rc(slab, root) == 0u) return ZC_IM_ERR_NOT_LIVE;
    }
    z->slab = slab;
    z->trail_buf = trail_buf;
    z->max_depth = max_depth;
    z->depth = 0u;
    z->focus = root;
    z->root = root;
    return ZC_IM_OK;
}

static inline void zc_zip_store_crumb(ZcZipper *z, uint32_t slot, uint32_t parent_idx, uint8_t went_left) {
    size_t off = (size_t)slot * ZC_IM_CRUMB_BYTES;
    zc_im_store_u32(z->trail_buf, off, parent_idx);
    z->trail_buf[off + 4u] = went_left;
    z->trail_buf[off + 5u] = 0u;
    z->trail_buf[off + 6u] = 0u;
    z->trail_buf[off + 7u] = 0u;
}

static inline uint32_t zc_zip_crumb_parent(const ZcZipper *z, uint32_t slot) {
    return zc_im_load_u32(z->trail_buf, (size_t)slot * ZC_IM_CRUMB_BYTES);
}

static inline uint8_t zc_zip_crumb_left(const ZcZipper *z, uint32_t slot) {
    return z->trail_buf[(size_t)slot * ZC_IM_CRUMB_BYTES + 4u];
}

static inline ZcImStatus zc_zip_go_left(ZcZipper *z) {
    if (z == NULL || z->slab == NULL || z->focus == ZC_IM_NONE) return ZC_IM_ERR_ZIPPER_BOUND;
    if (z->focus >= z->slab->bump || z->focus >= z->slab->capacity) return ZC_IM_ERR_INVARIANT;
    if (z->depth >= z->max_depth) return ZC_IM_ERR_ZIPPER_DEPTH;
    uint32_t cur = z->focus;
    uint32_t nxt = zc_slab_left(z->slab, cur);
    if (nxt != ZC_IM_NONE && (nxt >= z->slab->bump || nxt >= z->slab->capacity)) return ZC_IM_ERR_INVARIANT;
    zc_zip_store_crumb(z, z->depth, cur, 1u);
    z->depth++;
    z->focus = nxt;
    return ZC_IM_OK;
}

static inline ZcImStatus zc_zip_go_right(ZcZipper *z) {
    if (z == NULL || z->slab == NULL || z->focus == ZC_IM_NONE) return ZC_IM_ERR_ZIPPER_BOUND;
    if (z->focus >= z->slab->bump || z->focus >= z->slab->capacity) return ZC_IM_ERR_INVARIANT;
    if (z->depth >= z->max_depth) return ZC_IM_ERR_ZIPPER_DEPTH;
    uint32_t cur = z->focus;
    uint32_t nxt = zc_slab_right(z->slab, cur);
    if (nxt != ZC_IM_NONE && (nxt >= z->slab->bump || nxt >= z->slab->capacity)) return ZC_IM_ERR_INVARIANT;
    zc_zip_store_crumb(z, z->depth, cur, 0u);
    z->depth++;
    z->focus = nxt;
    return ZC_IM_OK;
}

static inline ZcImStatus zc_zip_go_up(ZcZipper *z) {
    if (z == NULL || z->depth == 0u) return ZC_IM_ERR_ZIPPER_BOUND;
    z->depth--;
    z->focus = zc_zip_crumb_parent(z, z->depth);
    return ZC_IM_OK;
}

static inline void zc_zip_to_root(ZcZipper *z) {
    if (z == NULL) return;
    while (z->depth > 0u) {
        z->depth--;
        z->focus = zc_zip_crumb_parent(z, z->depth);
    }
    z->root = z->focus;
}

/* Re-link the parent crumb (or root) to point to `new_focus` in O(1). */
static inline ZcImStatus zc_zip_replace_focus(ZcZipper *z, uint32_t new_focus) {
    if (z == NULL || z->slab == NULL) return ZC_IM_ERR_INVALID_ARG;
    if (new_focus != ZC_IM_NONE && new_focus >= z->slab->capacity) {
        return ZC_IM_ERR_INVALID_ARG;
    }
    if (z->depth == 0u) {
        z->focus = new_focus;
        z->root = new_focus;
        return ZC_IM_OK;
    }
    uint32_t parent = zc_zip_crumb_parent(z, z->depth - 1u);
    uint8_t went_left = zc_zip_crumb_left(z, z->depth - 1u);
    if (parent >= z->slab->capacity) return ZC_IM_ERR_INVARIANT;
    uint32_t prc = zc_slab_rc(z->slab, parent);
    if (prc == 0u) return ZC_IM_ERR_NOT_LIVE;
    if (prc != 1u) return ZC_IM_ERR_SHARED_ALIAS;
    size_t off = (size_t)parent * ZC_IM_CELL_BYTES + (went_left ? 8u : 12u);
    zc_im_store_u32(z->slab->buf, off, new_focus);
    z->focus = new_focus;
    return ZC_IM_OK;
}

/* Helper: validate that `idx` is in-bounds and uniquely owned (`rc == 1`). */
static inline ZcImStatus zc_slab_check_unique(const ZcFbipSlab *s, uint32_t idx) {
    if (idx >= s->capacity) return ZC_IM_ERR_INVARIANT;
    uint32_t rc = zc_slab_rc(s, idx);
    if (rc == 0u) return ZC_IM_ERR_NOT_LIVE;
    if (rc != 1u) return ZC_IM_ERR_SHARED_ALIAS;
    return ZC_IM_OK;
}

/* In-place O(1) local left rotation at zipper focus (0 allocations, atomic on error!):
 *   Node x a (Node y b c)  -->  Node y (Node x a b) c */
static inline ZcImStatus zc_zip_rotate_left(ZcZipper *z) {
    if (z == NULL || z->slab == NULL || z->focus == ZC_IM_NONE) return ZC_IM_ERR_ZIPPER_BOUND;
    uint32_t x = z->focus;
    ZcImStatus st = zc_slab_check_unique(z->slab, x);
    if (st != ZC_IM_OK) return st;
    uint32_t y = zc_slab_right(z->slab, x);
    if (y == ZC_IM_NONE) return ZC_IM_ERR_ZIPPER_BOUND;
    if (y == x) return ZC_IM_ERR_INVARIANT;
    st = zc_slab_check_unique(z->slab, y);
    if (st != ZC_IM_OK) return st;
    uint32_t b = zc_slab_left(z->slab, y);
    if (b != ZC_IM_NONE && b >= z->slab->capacity) return ZC_IM_ERR_INVARIANT;
    /* Pre-check parent uniqueness BEFORE mutating x or y so failure is 100% atomic! */
    if (z->depth > 0u) {
        uint32_t parent = zc_zip_crumb_parent(z, z->depth - 1u);
        st = zc_slab_check_unique(z->slab, parent);
        if (st != ZC_IM_OK) return st;
    }
    zc_im_store_u32(z->slab->buf, (size_t)x * ZC_IM_CELL_BYTES + 12u, b);
    zc_im_store_u32(z->slab->buf, (size_t)y * ZC_IM_CELL_BYTES + 8u, x);
    return zc_zip_replace_focus(z, y);
}

/* In-place O(1) local right rotation at zipper focus (0 allocations, atomic on error!):
 *   Node y (Node x a b) c  -->  Node x a (Node y b c) */
static inline ZcImStatus zc_zip_rotate_right(ZcZipper *z) {
    if (z == NULL || z->slab == NULL || z->focus == ZC_IM_NONE) return ZC_IM_ERR_ZIPPER_BOUND;
    uint32_t y = z->focus;
    ZcImStatus st = zc_slab_check_unique(z->slab, y);
    if (st != ZC_IM_OK) return st;
    uint32_t x = zc_slab_left(z->slab, y);
    if (x == ZC_IM_NONE) return ZC_IM_ERR_ZIPPER_BOUND;
    if (x == y) return ZC_IM_ERR_INVARIANT;
    st = zc_slab_check_unique(z->slab, x);
    if (st != ZC_IM_OK) return st;
    uint32_t b = zc_slab_right(z->slab, x);
    if (b != ZC_IM_NONE && b >= z->slab->capacity) return ZC_IM_ERR_INVARIANT;
    /* Pre-check parent uniqueness BEFORE mutating x or y so failure is 100% atomic! */
    if (z->depth > 0u) {
        uint32_t parent = zc_zip_crumb_parent(z, z->depth - 1u);
        st = zc_slab_check_unique(z->slab, parent);
        if (st != ZC_IM_OK) return st;
    }
    zc_im_store_u32(z->slab->buf, (size_t)y * ZC_IM_CELL_BYTES + 8u, b);
    zc_im_store_u32(z->slab->buf, (size_t)x * ZC_IM_CELL_BYTES + 12u, y);
    return zc_zip_replace_focus(z, x);
}

/* Strictly iterative (zero C recursion) inorder traversal using caller-owned stack buffer. */
static inline ZcImStatus zc_slab_tree_inorder(
    const ZcFbipSlab *s,
    uint32_t root,
    uint32_t *stack_idx,
    uint32_t stack_cap,
    int64_t *out_vals,
    uint32_t out_cap,
    uint32_t *out_len
) {
    if (s == NULL || stack_idx == NULL || out_vals == NULL || out_len == NULL) {
        return ZC_IM_ERR_INVALID_ARG;
    }
    uint32_t sp = 0u;
    uint32_t len = 0u;
    uint32_t cur = root;
    while (cur != ZC_IM_NONE || sp > 0u) {
        while (cur != ZC_IM_NONE) {
            if (cur >= s->bump || cur >= s->capacity) return ZC_IM_ERR_INVARIANT;
            if (sp >= stack_cap) return ZC_IM_ERR_ZIPPER_DEPTH;
            stack_idx[sp++] = cur;
            cur = zc_slab_left(s, cur);
        }
        cur = stack_idx[--sp];
        if (len >= out_cap) return ZC_IM_ERR_BUFFER_TOO_SMALL;
        out_vals[len++] = zc_slab_val(s, cur);
        cur = zc_slab_right(s, cur);
    }
    *out_len = len;
    return ZC_IM_OK;
}

/* -------------------------------------------------------------------------
 * 3.2 Certified Zero-Allocation Iterative FBIP Algorithms
 * ------------------------------------------------------------------------- */

typedef int64_t (*ZcFbipMapFn)(int64_t x, void *ctx);

/* FBIP in-place list map: 0 allocations, 0 extra stack frames, O(N) time.
 * Pre-validates uniqueness and cell size before `try_drop_reuse` so errors never leak cells. */
static inline ZcImStatus zc_fbip_list_map(
    ZcFbipSlab *s,
    uint32_t head,
    uint16_t cell_size,
    ZcFbipMapFn fn,
    void *ctx
) {
    if (s == NULL || s->buf == NULL || fn == NULL || cell_size == 0u) {
        return ZC_IM_ERR_INVALID_ARG;
    }
    uint32_t cur = head;
    uint32_t steps = 0u;
    while (cur != ZC_IM_NONE) {
        if (cur >= s->capacity || steps >= s->capacity) return ZC_IM_ERR_INVARIANT;
        ZcImStatus st = zc_slab_check_unique(s, cur);
        if (st != ZC_IM_OK) return st;
        if (zc_slab_size(s, cur) != cell_size) return ZC_IM_ERR_SIZE_MISMATCH;
        int64_t v = zc_slab_val(s, cur);
        uint32_t next = zc_slab_left(s, cur);
        uint32_t r = zc_slab_right(s, cur);
        uint16_t tag = zc_slab_tag(s, cur);
        if ((next != ZC_IM_NONE && next >= s->capacity) ||
            (r != ZC_IM_NONE && r >= s->capacity)) {
            return ZC_IM_ERR_INVARIANT;
        }
        ZcReuseTok tok;
        st = zc_fbip_try_drop_reuse(s, cur, &tok);
        if (st != ZC_IM_OK) return st;
        st = zc_fbip_reuse_overwrite(s, &tok, cell_size, tag, fn(v, ctx), next, r);
        if (st != ZC_IM_OK) return st;
        cur = next;
        steps++;
    }
    return ZC_IM_OK;
}

/* FBIP in-place list reversal: 0 allocations, O(1) stack space, exact reversal,
 * non-leaking pre-checks, and O(1)-space cycle detection! */
static inline ZcImStatus zc_fbip_list_reverse(
    ZcFbipSlab *s,
    uint32_t head,
    uint16_t cell_size,
    uint32_t *out_new_head
) {
    if (s == NULL || s->buf == NULL || out_new_head == NULL || cell_size == 0u) {
        return ZC_IM_ERR_INVALID_ARG;
    }
    uint32_t cur = head;
    uint32_t acc = ZC_IM_NONE;
    uint32_t steps = 0u;
    while (cur != ZC_IM_NONE) {
        if (cur >= s->capacity || steps >= s->capacity) return ZC_IM_ERR_INVARIANT;
        ZcImStatus st = zc_slab_check_unique(s, cur);
        if (st != ZC_IM_OK) return st;
        if (zc_slab_size(s, cur) != cell_size) return ZC_IM_ERR_SIZE_MISMATCH;
        int64_t v = zc_slab_val(s, cur);
        uint32_t next = zc_slab_left(s, cur);
        uint32_t r = zc_slab_right(s, cur);
        uint16_t tag = zc_slab_tag(s, cur);
        if ((next != ZC_IM_NONE && next >= s->capacity) ||
            (r != ZC_IM_NONE && r >= s->capacity)) {
            return ZC_IM_ERR_INVARIANT;
        }
        ZcReuseTok tok;
        st = zc_fbip_try_drop_reuse(s, cur, &tok);
        if (st != ZC_IM_OK) return st;
        st = zc_fbip_reuse_overwrite(s, &tok, cell_size, tag, v, acc, r);
        if (st != ZC_IM_OK) return st;
        acc = cur;
        cur = next;
        steps++;
    }
    /* Exact O(1)-space cycle detection: in-place pointer reversal on ANY cyclic
     * list (self-loop, pure cycle, or rho-shaped) ALWAYS finishes at `acc == head`
     * with `steps >= 2` (and restores the stem edges)! */
    if (acc == head && steps > 1u) {
        return ZC_IM_ERR_INVARIANT;
    }
    *out_new_head = acc;
    return ZC_IM_OK;
}

/*
 * UNIFIED ZIPPER + FBIP In-Place Tree Transform (Map and/or Mirror):
 * Strictly iterative using a fixed-stack explicit 8-byte `(idx, depth)` trail
 * (`max_depth` bounded by Brique 2's Sized Type height `H`!), ZERO C recursion,
 * ZERO heap allocations, strictly enforces `height <= max_depth` on EVERY tree
 * shape (including skewed spines!), and consumes/reuses EVERY node in-place via
 * `try_drop_reuse` + `reuse_overwrite` without leaking cells on error!
 */
static inline ZcImStatus zc_fbip_tree_transform_zipper(
    ZcFbipSlab *s,
    uint32_t root,
    uint16_t cell_size,
    uint8_t *trail_buf,
    size_t trail_bytes,
    uint32_t max_depth,
    ZcFbipMapFn fn,
    void *ctx,
    bool swap_children
) {
    if (s == NULL || s->buf == NULL || cell_size == 0u ||
        (max_depth > 0u && trail_buf == NULL)) {
        return ZC_IM_ERR_INVALID_ARG;
    }
    if (root == ZC_IM_NONE) return ZC_IM_OK;
    if (max_depth == 0u) return ZC_IM_ERR_ZIPPER_DEPTH;
    if (trail_buf == NULL) return ZC_IM_ERR_INVALID_ARG;
    uint64_t req = 0u;
    if (!zc_im_mul_u64((uint64_t)max_depth, (uint64_t)ZC_IM_CRUMB_BYTES, &req)) {
        return ZC_IM_ERR_OVERFLOW;
    }
    if ((uint64_t)trail_bytes < req) return ZC_IM_ERR_BUFFER_TOO_SMALL;
    if (root >= s->capacity) return ZC_IM_ERR_INVARIANT;

    /* Explicit stack of 8-byte `(uint32_t idx, uint32_t depth)` entries inside
     * `trail_buf`, strictly capped at `max_depth` entries (`max_depth * 8 B`). */
    uint32_t sp = 0u;
    zc_im_store_u32(trail_buf, 0u, root);
    zc_im_store_u32(trail_buf, 4u, 0u);
    sp = 1u;

    uint32_t visited = 0u;
    while (sp > 0u) {
        if (visited >= s->capacity) return ZC_IM_ERR_INVARIANT;
        sp--;
        size_t off = (size_t)sp * ZC_IM_CRUMB_BYTES;
        uint32_t idx = zc_im_load_u32(trail_buf, off);
        uint32_t depth = zc_im_load_u32(trail_buf, off + 4u);
        if (idx >= s->capacity) return ZC_IM_ERR_INVARIANT;

        ZcImStatus st = zc_slab_check_unique(s, idx);
        if (st != ZC_IM_OK) return st;
        if (zc_slab_size(s, idx) != cell_size) return ZC_IM_ERR_SIZE_MISMATCH;

        int64_t v = zc_slab_val(s, idx);
        uint32_t l = zc_slab_left(s, idx);
        uint32_t r = zc_slab_right(s, idx);
        uint16_t tag = zc_slab_tag(s, idx);
        if ((l != ZC_IM_NONE && l >= s->capacity) ||
            (r != ZC_IM_NONE && r >= s->capacity)) {
            return ZC_IM_ERR_INVARIANT;
        }

        /* Enforce exact height bound `height <= max_depth` before mutating children! */
        uint32_t child_depth = depth + 1u;
        uint32_t push_cnt = (l != ZC_IM_NONE ? 1u : 0u) + (r != ZC_IM_NONE ? 1u : 0u);
        if (push_cnt > 0u && (child_depth >= max_depth || sp > max_depth - push_cnt)) {
            return ZC_IM_ERR_ZIPPER_DEPTH;
        }

        int64_t new_v = (fn != NULL) ? fn(v, ctx) : v;
        uint32_t new_l = swap_children ? r : l;
        uint32_t new_r = swap_children ? l : r;

        ZcReuseTok tok;
        st = zc_fbip_try_drop_reuse(s, idx, &tok);
        if (st != ZC_IM_OK) return st;
        st = zc_fbip_reuse_overwrite(s, &tok, cell_size, tag, new_v, new_l, new_r);
        if (st != ZC_IM_OK) return st;
        visited++;

        if (r != ZC_IM_NONE) {
            size_t poff = (size_t)sp * ZC_IM_CRUMB_BYTES;
            zc_im_store_u32(trail_buf, poff, r);
            zc_im_store_u32(trail_buf, poff + 4u, child_depth);
            sp++;
        }
        if (l != ZC_IM_NONE) {
            size_t poff = (size_t)sp * ZC_IM_CRUMB_BYTES;
            zc_im_store_u32(trail_buf, poff, l);
            zc_im_store_u32(trail_buf, poff + 4u, child_depth);
            sp++;
        }
    }
    return ZC_IM_OK;
}

/* FBIP 3-Node Red-Black Balance (Okasaki / Lorenzen-Leijen-Swierstra):
 * Atomically pre-checks all 3 cells before mutating anything, then reuses the
 * 3 consumed node addresses `(a, b, c)` in-place (`0` allocations, `+3` reuses)
 * to form `Red(y, Black(x, t1, t2), Black(z, t3, t4))`. */
static inline ZcImStatus zc_fbip_rb_balance_3nodes(
    ZcFbipSlab *s,
    uint16_t cell_size,
    uint32_t a, uint32_t b, uint32_t c,
    int64_t x, int64_t y, int64_t z,
    uint32_t t1, uint32_t t2, uint32_t t3, uint32_t t4,
    uint32_t *out_root
) {
    if (s == NULL || s->buf == NULL || out_root == NULL || cell_size == 0u) {
        return ZC_IM_ERR_INVALID_ARG;
    }
    if (a == b || a == c || b == c) return ZC_IM_ERR_INVALID_ARG;
    if (a >= s->capacity || b >= s->capacity || c >= s->capacity) {
        return ZC_IM_ERR_INVALID_ARG;
    }
    if ((t1 != ZC_IM_NONE && t1 >= s->capacity) ||
        (t2 != ZC_IM_NONE && t2 >= s->capacity) ||
        (t3 != ZC_IM_NONE && t3 >= s->capacity) ||
        (t4 != ZC_IM_NONE && t4 >= s->capacity)) {
        return ZC_IM_ERR_INVALID_ARG;
    }
    /* Atomic pre-validation of uniqueness and size for ALL 3 cells before any drop! */
    ZcImStatus st;
    if ((st = zc_slab_check_unique(s, a)) != ZC_IM_OK) return st;
    if ((st = zc_slab_check_unique(s, b)) != ZC_IM_OK) return st;
    if ((st = zc_slab_check_unique(s, c)) != ZC_IM_OK) return st;
    if (zc_slab_size(s, a) != cell_size ||
        zc_slab_size(s, b) != cell_size ||
        zc_slab_size(s, c) != cell_size) {
        return ZC_IM_ERR_SIZE_MISMATCH;
    }

    ZcReuseTok ta, tb, tc;
    if ((st = zc_fbip_try_drop_reuse(s, a, &ta)) != ZC_IM_OK) return st;
    if ((st = zc_fbip_try_drop_reuse(s, b, &tb)) != ZC_IM_OK) return st;
    if ((st = zc_fbip_try_drop_reuse(s, c, &tc)) != ZC_IM_OK) return st;
    if ((st = zc_fbip_reuse_overwrite(s, &ta, cell_size, ZC_IM_TAG_BLACK, x, t1, t2)) != ZC_IM_OK) return st;
    if ((st = zc_fbip_reuse_overwrite(s, &tb, cell_size, ZC_IM_TAG_BLACK, z, t3, t4)) != ZC_IM_OK) return st;
    if ((st = zc_fbip_reuse_overwrite(s, &tc, cell_size, ZC_IM_TAG_RED,   y, a,  b )) != ZC_IM_OK) return st;
    *out_root = c;
    return ZC_IM_OK;
}

/* =========================================================================
 * 4. Brique 1 + Brique 2 + Brique 3 Combined Static Stack Budget Calculator
 * ========================================================================= */

static inline ZcImStatus zc_brique3_total_stack_bytes(
    uint32_t pma_leaf_size,
    uint32_t pma_height,
    uint32_t tree_max_height,
    uint32_t slab_capacity,
    uint64_t *out_total_bytes
) {
    if (out_total_bytes == NULL) return ZC_IM_ERR_INVALID_ARG;
    uint64_t pma_b = 0u, zip_b = 0u, slab_b = 0u, sum1 = 0u, total = 0u;
    ZcImStatus st = zc_pma_required_bytes(pma_leaf_size, pma_height, &pma_b);
    if (st != ZC_IM_OK) return st;
    if (!zc_im_mul_u64((uint64_t)tree_max_height, (uint64_t)ZC_IM_CRUMB_BYTES, &zip_b)) {
        return ZC_IM_ERR_OVERFLOW;
    }
    if (!zc_im_mul_u64((uint64_t)slab_capacity, (uint64_t)ZC_IM_CELL_BYTES, &slab_b)) {
        return ZC_IM_ERR_OVERFLOW;
    }
    if (!zc_im_add_u64(pma_b, zip_b, &sum1)) return ZC_IM_ERR_OVERFLOW;
    if (!zc_im_add_u64(sum1, slab_b, &total)) return ZC_IM_ERR_OVERFLOW;
    *out_total_bytes = total;
    return ZC_IM_OK;
}

#ifdef __cplusplus
}
#endif

#endif /* ZCVID_INPLACE_MUTATION_H */
