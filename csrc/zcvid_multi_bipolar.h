/*
 * zcvid_multi_bipolar.h - Brique 10: Multi-Bipolar Clique-Cover Memory Algebra
 *                         (Breaking the K_3 Relocation Wall)
 *                         Strict Header-Only ISO C11, Zero Heap, Zero UB
 *
 * Mirrors `lean4/ZcvidMultiBipolarAlgebra.lean`:
 *   - Exact multi-bipolar pairing algebra: k = chi(O(I)) color classes map into
 *     L = ceil(k / 2) = (k + 1) / 2 bipolar lanes (lane = c / 2, side = c % 2).
 *   - Up to ZC_MB_MAX_LANES = 8 lanes = ZC_MB_MAX_ARRAYS = 16 mutually
 *     overlapping non-relocating dynamic arrays inside a single flat backing
 *     buffer with 32-byte aligned lane bases.
 *   - Zero malloc/calloc/realloc/free; 100% strict-aliasing clean (memcpy only,
 *     no raw T* casts into uint8_t[] buffers); opaque handle structs (no raw T*
 *     pointers stored in handles).
 *   - Zero-relocation Slice<T> / MutSlice<T> stability: snapshot slices (ptr, len)
 *     and element byte addresses remain 100% invariant across push operations on
 *     ALL arrays across ALL lanes (including the same array).
 *   - Deterministic DSATUR overlap-graph coloring (up to 32 nodes) and
 *     maximum-conservation bipolar lane pairing (exact branch-and-bound for
 *     k <= 10, greedy + 2-opt swap refinement for 11 <= k <= 16).
 */

#ifndef ZCVID_MULTI_BIPOLAR_H
#define ZCVID_MULTI_BIPOLAR_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <string.h>

#ifdef __cplusplus
extern "C" {
#endif

#define ZC_MB_MAX_LANES       8u
#define ZC_MB_MAX_ARRAYS      16u
#define ZC_MB_ALIGN           32u
#define ZC_MB_MAX_GRAPH_NODES 32u
#define ZC_MB_COLOR_NONE      0xFFFFFFFFu

typedef enum {
    ZC_MB_OK = 0,
    ZC_MB_ERR_INVALID_ARG = 1,
    ZC_MB_ERR_OOM = 2,
    ZC_MB_ERR_EMPTY = 3,
    ZC_MB_ERR_OUT_OF_BOUNDS = 4,
    ZC_MB_ERR_LANE_FULL = 5,
    ZC_MB_ERR_OVERFLOW = 6,
    ZC_MB_ERR_TOO_MANY_LANES = 7,
    ZC_MB_ERR_TOO_MANY_ARRAYS = 8,
    ZC_MB_ERR_STALE_HANDLE = 9
} ZcMbStatus;

typedef enum {
    ZC_MB_LEFT = 0,
    ZC_MB_RIGHT = 1
} ZcMbSide;

/* Opaque typed handle (no raw pointers inside). */
typedef struct {
    uint8_t lane_idx;
    uint8_t side;
    uint8_t array_idx;
    uint8_t active;
    uint32_t generation;
} ZcMbHandle;

/* Stable non-relocating contiguous byte slice (ptr, len) across pushes. */
typedef struct {
    uint8_t *ptr;       /* Stable physical start of contiguous slice bytes */
    size_t len;         /* Number of elements in the slice */
    size_t elem_size;   /* Element size in bytes */
    ZcMbSide side;      /* ZC_MB_LEFT (ascending) or ZC_MB_RIGHT (reverse-pushed) */
} ZcMbSlice;

typedef struct {
    uint8_t *buf;       /* 32-byte aligned start of lane backing storage */
    size_t cap;         /* Usable byte capacity of this lane */
    size_t left_bytes;  /* Currently occupied bytes on Left [0, left_bytes) */
    size_t right_bytes; /* Currently occupied bytes on Right [cap - right_bytes, cap) */
    size_t peak_bytes;  /* Observed joint peak left_bytes + right_bytes */
    uint8_t left_used;
    uint8_t right_used;
    uint8_t left_array_idx;
    uint8_t right_array_idx;
} ZcMbLane;

typedef struct {
    uint8_t active;
    uint8_t lane_idx;
    uint8_t side;
    size_t elem_size;
    size_t len;
    size_t peak_len;
    uint32_t generation;
} ZcMbArrayMeta;

typedef struct {
    uint8_t *backing_buf;
    size_t backing_size;
    uint32_t num_lanes;
    uint32_t num_arrays;
    uint32_t next_generation;
    ZcMbLane lanes[ZC_MB_MAX_LANES];
    ZcMbArrayMeta arrays[ZC_MB_MAX_ARRAYS];
} ZcMultiBipolarArena;

/* =========================================================================
 * Part 1: Exact Multi-Bipolar Color-to-Lane Algebra Helpers
 * ========================================================================= */

static inline uint32_t zc_mb_num_lanes_for_colors(uint32_t k) {
    return (k + 1u) / 2u;
}

static inline uint32_t zc_mb_lane_of_color(uint32_t color) {
    return color / 2u;
}

static inline ZcMbSide zc_mb_side_of_color(uint32_t color) {
    return ((color % 2u) == 0u) ? ZC_MB_LEFT : ZC_MB_RIGHT;
}

static inline size_t zc_mb_align_up_32(size_t n, bool *overflow) {
    const size_t mask = (size_t)ZC_MB_ALIGN - 1u;
    if (n > SIZE_MAX - mask) {
        *overflow = true;
        return 0u;
    }
    *overflow = false;
    return (n + mask) & ~mask;
}

static inline size_t zc_mb_align_down_32(size_t n) {
    const size_t mask = (size_t)ZC_MB_ALIGN - 1u;
    return n & ~mask;
}

/* =========================================================================
 * Part 2: Multi-Bipolar Arena Core Operations (Zero Heap, 32-Byte Aligned)
 * ========================================================================= */

/*
 * Initialize a Multi-Bipolar Arena over a caller-supplied flat buffer.
 * - If `lane_caps != NULL`, assigns `lane_caps[j]` usable bytes to lane `j`
 *   with every lane's base pointer aligned to 32 bytes.
 * - If `lane_caps == NULL`, evenly partitions the 32-byte aligned buffer
 *   across `num_lanes` lanes (each lane capacity rounded down to a multiple
 *   of 32 bytes).
 */
static inline ZcMbStatus zc_mb_init(
    ZcMultiBipolarArena *arena,
    uint8_t *backing_buf,
    size_t backing_size,
    uint32_t num_lanes,
    const size_t *lane_caps)
{
    if (arena == NULL || backing_buf == NULL) {
        return ZC_MB_ERR_INVALID_ARG;
    }
    if (num_lanes == 0u || num_lanes > ZC_MB_MAX_LANES) {
        return ZC_MB_ERR_TOO_MANY_LANES;
    }

    memset(arena, 0, sizeof(*arena));
    arena->backing_buf = backing_buf;
    arena->backing_size = backing_size;
    arena->num_lanes = num_lanes;
    arena->next_generation = 1u;

    /* Align initial pointer up to 32 bytes. */
    uintptr_t raw_addr = (uintptr_t)backing_buf;
    uintptr_t rem = raw_addr % (uintptr_t)ZC_MB_ALIGN;
    size_t align_pad = (rem == 0u) ? 0u : (size_t)((uintptr_t)ZC_MB_ALIGN - rem);
    if (align_pad > backing_size) {
        return ZC_MB_ERR_OOM;
    }

    uint8_t *aligned_base = backing_buf + align_pad;
    size_t usable_total = backing_size - align_pad;

    if (lane_caps != NULL) {
        size_t cursor = 0u;
        for (uint32_t j = 0u; j < num_lanes; ++j) {
            size_t cap_j = lane_caps[j];
            if (cap_j > usable_total - cursor) {
                memset(arena, 0, sizeof(*arena));
                return ZC_MB_ERR_OOM;
            }
            arena->lanes[j].buf = aligned_base + cursor;
            arena->lanes[j].cap = cap_j;

            if (j + 1u < num_lanes) {
                bool ovf = false;
                size_t step = zc_mb_align_up_32(cap_j, &ovf);
                if (ovf || step > usable_total - cursor) {
                    memset(arena, 0, sizeof(*arena));
                    return ZC_MB_ERR_OOM;
                }
                cursor += step;
            } else {
                cursor += cap_j;
            }
        }
    } else {
        size_t per_lane = zc_mb_align_down_32(usable_total / (size_t)num_lanes);
        if (per_lane == 0u) {
            memset(arena, 0, sizeof(*arena));
            return ZC_MB_ERR_OOM;
        }
        for (uint32_t j = 0u; j < num_lanes; ++j) {
            arena->lanes[j].buf = aligned_base + (size_t)j * per_lane;
            arena->lanes[j].cap = per_lane;
        }
    }

    return ZC_MB_OK;
}

static inline bool zc_mb_handle_valid(const ZcMultiBipolarArena *arena, ZcMbHandle h) {
    if (arena == NULL || h.active == 0u) {
        return false;
    }
    if (h.lane_idx >= arena->num_lanes || h.array_idx >= ZC_MB_MAX_ARRAYS) {
        return false;
    }
    if (h.side != (uint8_t)ZC_MB_LEFT && h.side != (uint8_t)ZC_MB_RIGHT) {
        return false;
    }
    const ZcMbArrayMeta *m = &arena->arrays[h.array_idx];
    if (m->active == 0u || m->generation != h.generation) {
        return false;
    }
    if (m->lane_idx != h.lane_idx || m->side != h.side) {
        return false;
    }
    return true;
}

/* Allocate a non-relocating dynamic array on `(lane_idx, side)`. */
static inline ZcMbStatus zc_mb_alloc(
    ZcMultiBipolarArena *arena,
    uint32_t lane_idx,
    ZcMbSide side,
    size_t elem_size,
    ZcMbHandle *out_handle)
{
    if (arena == NULL || out_handle == NULL || elem_size == 0u) {
        return ZC_MB_ERR_INVALID_ARG;
    }
    if (lane_idx >= arena->num_lanes) {
        return ZC_MB_ERR_OUT_OF_BOUNDS;
    }
    if (side != ZC_MB_LEFT && side != ZC_MB_RIGHT) {
        return ZC_MB_ERR_INVALID_ARG;
    }

    ZcMbLane *lane = &arena->lanes[lane_idx];
    if (side == ZC_MB_LEFT && lane->left_used != 0u) {
        return ZC_MB_ERR_LANE_FULL;
    }
    if (side == ZC_MB_RIGHT && lane->right_used != 0u) {
        return ZC_MB_ERR_LANE_FULL;
    }

    uint32_t slot = ZC_MB_MAX_ARRAYS;
    for (uint32_t i = 0u; i < ZC_MB_MAX_ARRAYS; ++i) {
        if (arena->arrays[i].active == 0u) {
            slot = i;
            break;
        }
    }
    if (slot >= ZC_MB_MAX_ARRAYS) {
        return ZC_MB_ERR_TOO_MANY_ARRAYS;
    }

    uint32_t gen = arena->next_generation++;
    if (arena->next_generation == 0u) {
        arena->next_generation = 1u;
    }

    ZcMbArrayMeta *m = &arena->arrays[slot];
    m->active = 1u;
    m->lane_idx = (uint8_t)lane_idx;
    m->side = (uint8_t)side;
    m->elem_size = elem_size;
    m->len = 0u;
    m->peak_len = 0u;
    m->generation = gen;

    if (side == ZC_MB_LEFT) {
        lane->left_used = 1u;
        lane->left_array_idx = (uint8_t)slot;
        lane->left_bytes = 0u;
    } else {
        lane->right_used = 1u;
        lane->right_array_idx = (uint8_t)slot;
        lane->right_bytes = 0u;
    }
    arena->num_arrays += 1u;

    out_handle->lane_idx = (uint8_t)lane_idx;
    out_handle->side = (uint8_t)side;
    out_handle->array_idx = (uint8_t)slot;
    out_handle->active = 1u;
    out_handle->generation = gen;
    return ZC_MB_OK;
}

/* Convenience allocator using the exact Brique 10 color-to-(lane, side) algebra. */
static inline ZcMbStatus zc_mb_alloc_by_color(
    ZcMultiBipolarArena *arena,
    uint32_t color,
    size_t elem_size,
    ZcMbHandle *out_handle)
{
    return zc_mb_alloc(
        arena,
        zc_mb_lane_of_color(color),
        zc_mb_side_of_color(color),
        elem_size,
        out_handle);
}

/* Release an array side back to its lane and invalidate its handle. */
static inline ZcMbStatus zc_mb_release(ZcMultiBipolarArena *arena, ZcMbHandle *handle) {
    if (arena == NULL || handle == NULL) {
        return ZC_MB_ERR_INVALID_ARG;
    }
    if (!zc_mb_handle_valid(arena, *handle)) {
        return ZC_MB_ERR_STALE_HANDLE;
    }
    ZcMbArrayMeta *m = &arena->arrays[handle->array_idx];
    ZcMbLane *lane = &arena->lanes[handle->lane_idx];
    if (m->side == (uint8_t)ZC_MB_LEFT) {
        lane->left_used = 0u;
        lane->left_bytes = 0u;
        lane->left_array_idx = 0u;
    } else {
        lane->right_used = 0u;
        lane->right_bytes = 0u;
        lane->right_array_idx = 0u;
    }
    m->active = 0u;
    m->len = 0u;
    m->generation = 0u;
    if (arena->num_arrays > 0u) {
        arena->num_arrays -= 1u;
    }
    memset(handle, 0, sizeof(*handle));
    return ZC_MB_OK;
}

/* O(1) push with zero relocation, strict-aliasing safe via memcpy. */
static inline ZcMbStatus zc_mb_push(
    ZcMultiBipolarArena *arena,
    ZcMbHandle handle,
    const void *elem)
{
    if (arena == NULL || elem == NULL) {
        return ZC_MB_ERR_INVALID_ARG;
    }
    if (!zc_mb_handle_valid(arena, handle)) {
        return ZC_MB_ERR_STALE_HANDLE;
    }

    ZcMbArrayMeta *m = &arena->arrays[handle.array_idx];
    ZcMbLane *lane = &arena->lanes[handle.lane_idx];
    size_t es = m->elem_size;
    size_t live = lane->left_bytes + lane->right_bytes;
    if (es > lane->cap - live) {
        return ZC_MB_ERR_OOM;
    }

    if (m->side == (uint8_t)ZC_MB_LEFT) {
        uint8_t *dst = lane->buf + lane->left_bytes;
        memcpy(dst, elem, es);
        lane->left_bytes += es;
    } else {
        lane->right_bytes += es;
        uint8_t *dst = lane->buf + (lane->cap - lane->right_bytes);
        memcpy(dst, elem, es);
    }

    m->len += 1u;
    if (m->len > m->peak_len) {
        m->peak_len = m->len;
    }
    size_t new_live = live + es;
    if (new_live > lane->peak_bytes) {
        lane->peak_bytes = new_live;
    }
    return ZC_MB_OK;
}

/* Typed O(1) uint64_t push (compile-time 8-byte memcpy, zero call overhead). */
static inline ZcMbStatus zc_mb_push_u64(
    ZcMultiBipolarArena * restrict arena,
    ZcMbHandle handle,
    uint64_t val)
{
    if (arena == NULL || handle.array_idx >= ZC_MB_MAX_ARRAYS || handle.generation == 0u) {
        return ZC_MB_ERR_STALE_HANDLE;
    }
    ZcMbArrayMeta * restrict m = &arena->arrays[handle.array_idx];
    if (m->generation != handle.generation || m->elem_size != sizeof(uint64_t)) {
        return (m->generation != handle.generation) ? ZC_MB_ERR_STALE_HANDLE : ZC_MB_ERR_INVALID_ARG;
    }
    ZcMbLane * restrict lane = &arena->lanes[m->lane_idx];
    size_t live = lane->left_bytes + lane->right_bytes;
    if (sizeof(uint64_t) > lane->cap - live) {
        return ZC_MB_ERR_OOM;
    }
    uint8_t * restrict buf = lane->buf;
    if (m->side == (uint8_t)ZC_MB_LEFT) {
        size_t off = lane->left_bytes;
        lane->left_bytes = off + sizeof(uint64_t);
        memcpy(buf + off, &val, sizeof(uint64_t));
    } else {
        size_t rb = lane->right_bytes + sizeof(uint64_t);
        lane->right_bytes = rb;
        memcpy(buf + (lane->cap - rb), &val, sizeof(uint64_t));
    }
    size_t new_len = m->len + 1u;
    m->len = new_len;
    if (new_len > m->peak_len) {
        m->peak_len = new_len;
    }
    size_t new_live = live + sizeof(uint64_t);
    if (new_live > lane->peak_bytes) {
        lane->peak_bytes = new_live;
    }
    return ZC_MB_OK;
}

/* O(1) pop, optionally writing the popped element to `out_elem` via memcpy. */
static inline ZcMbStatus zc_mb_pop(
    ZcMultiBipolarArena *arena,
    ZcMbHandle handle,
    void *out_elem)
{
    if (arena == NULL) {
        return ZC_MB_ERR_INVALID_ARG;
    }
    if (!zc_mb_handle_valid(arena, handle)) {
        return ZC_MB_ERR_STALE_HANDLE;
    }

    ZcMbArrayMeta *m = &arena->arrays[handle.array_idx];
    ZcMbLane *lane = &arena->lanes[handle.lane_idx];
    if (m->len == 0u) {
        return ZC_MB_ERR_EMPTY;
    }

    size_t es = m->elem_size;
    if (m->side == (uint8_t)ZC_MB_LEFT) {
        lane->left_bytes -= es;
        if (out_elem != NULL) {
            memcpy(out_elem, lane->buf + lane->left_bytes, es);
        }
    } else {
        if (out_elem != NULL) {
            memcpy(out_elem, lane->buf + (lane->cap - lane->right_bytes), es);
        }
        lane->right_bytes -= es;
    }
    m->len -= 1u;
    return ZC_MB_OK;
}

/* Stable byte address of logical element `idx` (100% invariant across all pushes). */
static inline uint8_t *zc_mb_elem_ptr(
    const ZcMultiBipolarArena *arena,
    ZcMbHandle handle,
    size_t idx)
{
    if (!zc_mb_handle_valid(arena, handle)) {
        return NULL;
    }
    const ZcMbArrayMeta *m = &arena->arrays[handle.array_idx];
    if (idx >= m->len) {
        return NULL;
    }
    const ZcMbLane *lane = &arena->lanes[handle.lane_idx];
    if (m->side == (uint8_t)ZC_MB_LEFT) {
        return lane->buf + idx * m->elem_size;
    } else {
        return lane->buf + (lane->cap - (idx + 1u) * m->elem_size);
    }
}

/* O(1) bounds-checked element read (strict-aliasing safe via memcpy). */
static inline ZcMbStatus zc_mb_get(
    const ZcMultiBipolarArena *arena,
    ZcMbHandle handle,
    size_t idx,
    void *out_elem)
{
    if (arena == NULL || out_elem == NULL) {
        return ZC_MB_ERR_INVALID_ARG;
    }
    if (!zc_mb_handle_valid(arena, handle)) {
        return ZC_MB_ERR_STALE_HANDLE;
    }
    const ZcMbArrayMeta *m = &arena->arrays[handle.array_idx];
    if (idx >= m->len) {
        return ZC_MB_ERR_OUT_OF_BOUNDS;
    }
    const uint8_t *src = zc_mb_elem_ptr(arena, handle, idx);
    memcpy(out_elem, src, m->elem_size);
    return ZC_MB_OK;
}

/* O(1) bounds-checked in-place element write (strict-aliasing safe via memcpy). */
static inline ZcMbStatus zc_mb_set(
    ZcMultiBipolarArena *arena,
    ZcMbHandle handle,
    size_t idx,
    const void *elem)
{
    if (arena == NULL || elem == NULL) {
        return ZC_MB_ERR_INVALID_ARG;
    }
    if (!zc_mb_handle_valid(arena, handle)) {
        return ZC_MB_ERR_STALE_HANDLE;
    }
    const ZcMbArrayMeta *m = &arena->arrays[handle.array_idx];
    if (idx >= m->len) {
        return ZC_MB_ERR_OUT_OF_BOUNDS;
    }
    uint8_t *dst = zc_mb_elem_ptr(arena, handle, idx);
    memcpy(dst, elem, m->elem_size);
    return ZC_MB_OK;
}

/*
 * Return a stable non-relocating contiguous byte slice `(ptr, len)` covering
 * the array's current elements.
 * - For ZC_MB_LEFT: `ptr = lane->buf`, occupying `[ptr, ptr + len * elem_size)`.
 * - For ZC_MB_RIGHT: `ptr = lane->buf + (lane->cap - right_bytes)`, occupying
 *   `[ptr, ptr + len * elem_size)` in reverse-push order.
 * In BOTH cases, subsequent `zc_mb_push` calls on ANY array (including this one)
 * NEVER move `[ptr, ptr + len * elem_size)`.
 */
static inline ZcMbStatus zc_mb_slice(
    const ZcMultiBipolarArena *arena,
    ZcMbHandle handle,
    ZcMbSlice *out_slice)
{
    if (arena == NULL || out_slice == NULL) {
        return ZC_MB_ERR_INVALID_ARG;
    }
    if (!zc_mb_handle_valid(arena, handle)) {
        return ZC_MB_ERR_STALE_HANDLE;
    }
    const ZcMbArrayMeta *m = &arena->arrays[handle.array_idx];
    const ZcMbLane *lane = &arena->lanes[handle.lane_idx];

    out_slice->len = m->len;
    out_slice->elem_size = m->elem_size;
    out_slice->side = (ZcMbSide)m->side;
    if (m->side == (uint8_t)ZC_MB_LEFT) {
        out_slice->ptr = lane->buf;
    } else {
        out_slice->ptr = lane->buf + (lane->cap - lane->right_bytes);
    }
    return ZC_MB_OK;
}

/* Return a stable sub-slice covering logical indices `[start, start + count)`. */
static inline ZcMbStatus zc_mb_slice_sub(
    const ZcMultiBipolarArena *arena,
    ZcMbHandle handle,
    size_t start,
    size_t count,
    ZcMbSlice *out_slice)
{
    if (arena == NULL || out_slice == NULL) {
        return ZC_MB_ERR_INVALID_ARG;
    }
    if (!zc_mb_handle_valid(arena, handle)) {
        return ZC_MB_ERR_STALE_HANDLE;
    }
    const ZcMbArrayMeta *m = &arena->arrays[handle.array_idx];
    if (start > m->len || count > m->len - start) {
        return ZC_MB_ERR_OUT_OF_BOUNDS;
    }
    const ZcMbLane *lane = &arena->lanes[handle.lane_idx];

    out_slice->len = count;
    out_slice->elem_size = m->elem_size;
    out_slice->side = (ZcMbSide)m->side;
    if (m->side == (uint8_t)ZC_MB_LEFT) {
        out_slice->ptr = lane->buf + start * m->elem_size;
    } else {
        out_slice->ptr = lane->buf + (lane->cap - (start + count) * m->elem_size);
    }
    return ZC_MB_OK;
}

/* Read logical index `idx` from a snapshot `ZcMbSlice` (strict-aliasing safe). */
static inline ZcMbStatus zc_mb_slice_get(
    const ZcMbSlice *slice,
    size_t idx,
    void *out_elem)
{
    if (slice == NULL || out_elem == NULL || slice->ptr == NULL) {
        return ZC_MB_ERR_INVALID_ARG;
    }
    if (idx >= slice->len) {
        return ZC_MB_ERR_OUT_OF_BOUNDS;
    }
    size_t phys_idx = (slice->side == ZC_MB_LEFT) ? idx : (slice->len - 1u - idx);
    memcpy(out_elem, slice->ptr + phys_idx * slice->elem_size, slice->elem_size);
    return ZC_MB_OK;
}

/* Mutate logical index `idx` in-place through a `ZcMbSlice` (MutSlice<T>). */
static inline ZcMbStatus zc_mb_slice_set(
    ZcMbSlice *slice,
    size_t idx,
    const void *elem)
{
    if (slice == NULL || elem == NULL || slice->ptr == NULL) {
        return ZC_MB_ERR_INVALID_ARG;
    }
    if (idx >= slice->len) {
        return ZC_MB_ERR_OUT_OF_BOUNDS;
    }
    size_t phys_idx = (slice->side == ZC_MB_LEFT) ? idx : (slice->len - 1u - idx);
    memcpy(slice->ptr + phys_idx * slice->elem_size, elem, slice->elem_size);
    return ZC_MB_OK;
}

static inline size_t zc_mb_len(const ZcMultiBipolarArena *arena, ZcMbHandle handle) {
    if (!zc_mb_handle_valid(arena, handle)) {
        return 0u;
    }
    return arena->arrays[handle.array_idx].len;
}

static inline size_t zc_mb_lane_live_bytes(const ZcMultiBipolarArena *arena, uint32_t lane_idx) {
    if (arena == NULL || lane_idx >= arena->num_lanes) {
        return 0u;
    }
    return arena->lanes[lane_idx].left_bytes + arena->lanes[lane_idx].right_bytes;
}

static inline size_t zc_mb_lane_free_bytes(const ZcMultiBipolarArena *arena, uint32_t lane_idx) {
    if (arena == NULL || lane_idx >= arena->num_lanes) {
        return 0u;
    }
    const ZcMbLane *lane = &arena->lanes[lane_idx];
    return lane->cap - (lane->left_bytes + lane->right_bytes);
}

static inline size_t zc_mb_lane_peak_bytes(const ZcMultiBipolarArena *arena, uint32_t lane_idx) {
    if (arena == NULL || lane_idx >= arena->num_lanes) {
        return 0u;
    }
    return arena->lanes[lane_idx].peak_bytes;
}

/* =========================================================================
 * Part 3: Overlap Graph Construction & Deterministic DSATUR Coloring
 * ========================================================================= */

typedef struct {
    uint32_t birth;
    uint32_t death;
} ZcMbInterval;

static inline bool zc_mb_intervals_overlap(ZcMbInterval a, ZcMbInterval b) {
    return (a.birth < b.birth && b.birth < a.death && a.death < b.death) ||
           (b.birth < a.birth && a.birth < b.death && b.death < a.death);
}

static inline uint32_t zc_mb_popcount32(uint32_t x) {
    uint32_t c = 0u;
    while (x != 0u) {
        x &= (x - 1u);
        c += 1u;
    }
    return c;
}

static inline ZcMbStatus zc_mb_build_overlap_graph(
    const ZcMbInterval *intervals,
    uint32_t n,
    uint32_t *out_adj_mask)
{
    if (n > ZC_MB_MAX_GRAPH_NODES) {
        return ZC_MB_ERR_INVALID_ARG;
    }
    if (n > 0u && (intervals == NULL || out_adj_mask == NULL)) {
        return ZC_MB_ERR_INVALID_ARG;
    }
    for (uint32_t i = 0u; i < n; ++i) {
        out_adj_mask[i] = 0u;
    }
    for (uint32_t i = 0u; i < n; ++i) {
        for (uint32_t j = i + 1u; j < n; ++j) {
            if (zc_mb_intervals_overlap(intervals[i], intervals[j])) {
                out_adj_mask[i] |= (1u << j);
                out_adj_mask[j] |= (1u << i);
            }
        }
    }
    return ZC_MB_OK;
}

/* Verify that `colors[0..n-1]` is a proper coloring using `< num_colors` colors. */
static inline bool zc_mb_verify_coloring(
    const uint32_t *adj_mask,
    uint32_t n,
    const uint32_t *colors,
    uint32_t num_colors)
{
    if (n == 0u) {
        return true;
    }
    if (adj_mask == NULL || colors == NULL || n > ZC_MB_MAX_GRAPH_NODES) {
        return false;
    }
    for (uint32_t u = 0u; u < n; ++u) {
        if (colors[u] >= num_colors) {
            return false;
        }
        for (uint32_t v = u + 1u; v < n; ++v) {
            if (((adj_mask[u] >> v) & 1u) != 0u) {
                if (colors[u] == colors[v]) {
                    return false;
                }
            }
        }
    }
    return true;
}

/*
 * Deterministic DSATUR graph coloring (Brelaz's algorithm) for `n <= 32` nodes.
 * Picks the uncolored vertex with maximum saturation degree (distinct neighbor
 * colors), breaking ties by highest uncolored degree, then lowest vertex index.
 */
static inline ZcMbStatus zc_mb_dsatur_color(
    const uint32_t *adj_mask,
    uint32_t n,
    uint32_t *out_colors,
    uint32_t *out_num_colors)
{
    if (n > ZC_MB_MAX_GRAPH_NODES || out_num_colors == NULL) {
        return ZC_MB_ERR_INVALID_ARG;
    }
    if (n == 0u) {
        *out_num_colors = 0u;
        return ZC_MB_OK;
    }
    if (adj_mask == NULL || out_colors == NULL) {
        return ZC_MB_ERR_INVALID_ARG;
    }

    uint32_t neigh_color_mask[ZC_MB_MAX_GRAPH_NODES];
    uint32_t uncolored_mask = 0u;
    for (uint32_t i = 0u; i < n; ++i) {
        out_colors[i] = ZC_MB_COLOR_NONE;
        neigh_color_mask[i] = 0u;
        uncolored_mask |= (1u << i);
    }

    uint32_t max_color_used = 0u;
    for (uint32_t step = 0u; step < n; ++step) {
        uint32_t best_u = ZC_MB_MAX_GRAPH_NODES;
        uint32_t best_sat = 0u;
        uint32_t best_deg = 0u;

        for (uint32_t u = 0u; u < n; ++u) {
            if (out_colors[u] != ZC_MB_COLOR_NONE) {
                continue;
            }
            uint32_t sat = zc_mb_popcount32(neigh_color_mask[u]);
            uint32_t deg = zc_mb_popcount32(adj_mask[u] & uncolored_mask);
            if (best_u == ZC_MB_MAX_GRAPH_NODES ||
                sat > best_sat ||
                (sat == best_sat && deg > best_deg)) {
                best_u = u;
                best_sat = sat;
                best_deg = deg;
            }
        }

        /* Assign smallest available color not used by any colored neighbor. */
        uint32_t used = neigh_color_mask[best_u];
        uint32_t c = 0u;
        while (c < ZC_MB_MAX_GRAPH_NODES && (((used >> c) & 1u) != 0u)) {
            c += 1u;
        }
        out_colors[best_u] = c;
        if (c + 1u > max_color_used) {
            max_color_used = c + 1u;
        }
        uncolored_mask &= ~(1u << best_u);

        uint32_t nbrs = adj_mask[best_u] & uncolored_mask;
        for (uint32_t v = 0u; v < n; ++v) {
            if (((nbrs >> v) & 1u) != 0u) {
                neigh_color_mask[v] |= (1u << c);
            }
        }
    }

    *out_num_colors = max_color_used;
    return ZC_MB_OK;
}

/* =========================================================================
 * Part 4: Optimal Maximum-Conservation Bipolar Lane Pairing
 * ========================================================================= */

typedef struct {
    uint32_t left_color;
    uint32_t right_color;
    uint8_t has_right;
    size_t lane_cap;
    size_t savings;
} ZcMbLanePair;

static inline size_t zc_mb_pair_savings_of(
    uint32_t num_colors,
    const size_t *class_peaks,
    const size_t *joint_peaks_flat,
    uint32_t c1,
    uint32_t c2)
{
    size_t jp = joint_peaks_flat[(size_t)c1 * (size_t)num_colors + (size_t)c2];
    if (class_peaks[c1] > SIZE_MAX - class_peaks[c2]) {
        return SIZE_MAX - jp;
    }
    size_t naive = class_peaks[c1] + class_peaks[c2];
    return (naive >= jp) ? (naive - jp) : 0u;
}

/* Internal DFS state for exact optimal pairing on small k <= 10 (max 9!! = 945 leaves). */
typedef struct {
    uint32_t k;
    const size_t *class_peaks;
    const size_t *joint_peaks_flat;
    size_t best_savings;
    uint32_t cur_partner[ZC_MB_MAX_ARRAYS];
    uint32_t best_partner[ZC_MB_MAX_ARRAYS];
} ZcMbExactPairCtx;

static inline void zc_mb_exact_pair_dfs(
    ZcMbExactPairCtx *ctx,
    uint32_t used_mask,
    uint32_t remaining,
    size_t cur_savings)
{
    if (remaining <= 1u) {
        if (cur_savings > ctx->best_savings ||
            (cur_savings == ctx->best_savings && ctx->best_partner[0] == ZC_MB_COLOR_NONE)) {
            ctx->best_savings = cur_savings;
            for (uint32_t i = 0u; i < ctx->k; ++i) {
                ctx->best_partner[i] = ctx->cur_partner[i];
            }
        }
        return;
    }

    /* Pick first unpaired vertex `u`. */
    uint32_t u = 0u;
    while (u < ctx->k && (((used_mask >> u) & 1u) != 0u)) {
        u += 1u;
    }

    /* If odd number of remaining vertices, option to leave `u` solo (at most once). */
    if ((remaining % 2u) == 1u) {
        ctx->cur_partner[u] = u;
        zc_mb_exact_pair_dfs(ctx, used_mask | (1u << u), remaining - 1u, cur_savings);
        ctx->cur_partner[u] = ZC_MB_COLOR_NONE;
    }

    /* Try pairing `u` with every unpaired `v > u`. */
    for (uint32_t v = u + 1u; v < ctx->k; ++v) {
        if (((used_mask >> v) & 1u) != 0u) {
            continue;
        }
        size_t sav = zc_mb_pair_savings_of(
            ctx->k, ctx->class_peaks, ctx->joint_peaks_flat, u, v);
        ctx->cur_partner[u] = v;
        ctx->cur_partner[v] = u;
        zc_mb_exact_pair_dfs(
            ctx,
            used_mask | (1u << u) | (1u << v),
            remaining - 2u,
            cur_savings + sav);
        ctx->cur_partner[u] = ZC_MB_COLOR_NONE;
        ctx->cur_partner[v] = ZC_MB_COLOR_NONE;
    }
}

/*
 * Pair `num_colors <= ZC_MB_MAX_ARRAYS` color classes into `ceil(num_colors / 2)`
 * bipolar lanes maximizing joint-peak conservation savings:
 *   savings(c1, c2) = (class_peaks[c1] + class_peaks[c2]) - joint_peaks[c1][c2].
 * Uses exact branch-and-bound matching for `num_colors <= 10`, and deterministic
 * greedy maximum-savings matching + 2-opt swap refinement for `11 <= num_colors <= 16`.
 */
static inline ZcMbStatus zc_mb_pair_colors_conservation(
    uint32_t num_colors,
    const size_t *class_peaks,
    const size_t *joint_peaks_flat,
    ZcMbLanePair *out_pairs,
    uint32_t *out_num_lanes,
    size_t *out_total_cap,
    size_t *out_total_savings)
{
    if (num_colors > ZC_MB_MAX_ARRAYS || out_num_lanes == NULL) {
        return ZC_MB_ERR_INVALID_ARG;
    }
    if (num_colors == 0u) {
        *out_num_lanes = 0u;
        if (out_total_cap != NULL) *out_total_cap = 0u;
        if (out_total_savings != NULL) *out_total_savings = 0u;
        return ZC_MB_OK;
    }
    if (class_peaks == NULL || joint_peaks_flat == NULL || out_pairs == NULL) {
        return ZC_MB_ERR_INVALID_ARG;
    }

    uint32_t partner[ZC_MB_MAX_ARRAYS];
    for (uint32_t i = 0u; i < num_colors; ++i) {
        partner[i] = ZC_MB_COLOR_NONE;
    }

    if (num_colors <= 10u) {
        ZcMbExactPairCtx ctx;
        ctx.k = num_colors;
        ctx.class_peaks = class_peaks;
        ctx.joint_peaks_flat = joint_peaks_flat;
        ctx.best_savings = 0u;
        for (uint32_t i = 0u; i < ZC_MB_MAX_ARRAYS; ++i) {
            ctx.cur_partner[i] = ZC_MB_COLOR_NONE;
            ctx.best_partner[i] = ZC_MB_COLOR_NONE;
        }
        zc_mb_exact_pair_dfs(&ctx, 0u, num_colors, 0u);
        for (uint32_t i = 0u; i < num_colors; ++i) {
            partner[i] = (ctx.best_partner[i] == ZC_MB_COLOR_NONE) ? i : ctx.best_partner[i];
        }
    } else {
        /* Deterministic greedy maximum-savings pairing */
        uint32_t paired_mask = 0u;
        uint32_t pairs_needed = num_colors / 2u;
        for (uint32_t p = 0u; p < pairs_needed; ++p) {
            uint32_t best_u = ZC_MB_COLOR_NONE;
            uint32_t best_v = ZC_MB_COLOR_NONE;
            size_t best_sav = 0u;
            for (uint32_t u = 0u; u < num_colors; ++u) {
                if (((paired_mask >> u) & 1u) != 0u) continue;
                for (uint32_t v = u + 1u; v < num_colors; ++v) {
                    if (((paired_mask >> v) & 1u) != 0u) continue;
                    size_t sav = zc_mb_pair_savings_of(
                        num_colors, class_peaks, joint_peaks_flat, u, v);
                    if (best_u == ZC_MB_COLOR_NONE || sav > best_sav) {
                        best_u = u;
                        best_v = v;
                        best_sav = sav;
                    }
                }
            }
            partner[best_u] = best_v;
            partner[best_v] = best_u;
            paired_mask |= (1u << best_u) | (1u << best_v);
        }
        for (uint32_t u = 0u; u < num_colors; ++u) {
            if (partner[u] == ZC_MB_COLOR_NONE) {
                partner[u] = u;
            }
        }

        /* Exhaustive 2-opt swap refinement until local optimality */
        bool improved = true;
        while (improved) {
            improved = false;
            for (uint32_t a = 0u; a < num_colors && !improved; ++a) {
                uint32_t b = partner[a];
                if (b < a) continue;
                for (uint32_t c = a + 1u; c < num_colors && !improved; ++c) {
                    if (c == b) continue;
                    uint32_t d = partner[c];
                    if (d < c || d == a || d == b) continue;

                    size_t cur_sav =
                        ((a == b) ? 0u : zc_mb_pair_savings_of(num_colors, class_peaks, joint_peaks_flat, a, b)) +
                        ((c == d) ? 0u : zc_mb_pair_savings_of(num_colors, class_peaks, joint_peaks_flat, c, d));

                    if (a != b && c != d) {
                        /* Option 1: (a, c) + (b, d) */
                        size_t opt1 =
                            zc_mb_pair_savings_of(num_colors, class_peaks, joint_peaks_flat, a, c) +
                            zc_mb_pair_savings_of(num_colors, class_peaks, joint_peaks_flat, b, d);
                        if (opt1 > cur_sav) {
                            partner[a] = c; partner[c] = a;
                            partner[b] = d; partner[d] = b;
                            improved = true;
                            break;
                        }
                        /* Option 2: (a, d) + (b, c) */
                        size_t opt2 =
                            zc_mb_pair_savings_of(num_colors, class_peaks, joint_peaks_flat, a, d) +
                            zc_mb_pair_savings_of(num_colors, class_peaks, joint_peaks_flat, b, c);
                        if (opt2 > cur_sav) {
                            partner[a] = d; partner[d] = a;
                            partner[b] = c; partner[c] = b;
                            improved = true;
                            break;
                        }
                    } else if (a == b && c != d) {
                        /* Solo `a` swaps into pair `(c, d)` */
                        size_t opt1 = zc_mb_pair_savings_of(num_colors, class_peaks, joint_peaks_flat, a, c);
                        size_t opt2 = zc_mb_pair_savings_of(num_colors, class_peaks, joint_peaks_flat, a, d);
                        if (opt1 > cur_sav && opt1 >= opt2) {
                            partner[a] = c; partner[c] = a; partner[d] = d;
                            improved = true;
                            break;
                        } else if (opt2 > cur_sav) {
                            partner[a] = d; partner[d] = a; partner[c] = c;
                            improved = true;
                            break;
                        }
                    } else if (c == d && a != b) {
                        /* Solo `c` swaps into pair `(a, b)` */
                        size_t opt1 = zc_mb_pair_savings_of(num_colors, class_peaks, joint_peaks_flat, c, a);
                        size_t opt2 = zc_mb_pair_savings_of(num_colors, class_peaks, joint_peaks_flat, c, b);
                        if (opt1 > cur_sav && opt1 >= opt2) {
                            partner[c] = a; partner[a] = c; partner[b] = b;
                            improved = true;
                            break;
                        } else if (opt2 > cur_sav) {
                            partner[c] = b; partner[b] = c; partner[a] = a;
                            improved = true;
                            break;
                        }
                    }
                }
            }
        }
    }

    /* Emit deterministic sorted lane pairs */
    uint32_t emitted_mask = 0u;
    uint32_t lane_count = 0u;
    size_t total_cap = 0u;
    size_t total_sav = 0u;
    for (uint32_t u = 0u; u < num_colors; ++u) {
        if (((emitted_mask >> u) & 1u) != 0u) {
            continue;
        }
        uint32_t v = partner[u];
        ZcMbLanePair *lp = &out_pairs[lane_count++];
        lp->left_color = u;
        if (v == u) {
            lp->right_color = ZC_MB_COLOR_NONE;
            lp->has_right = 0u;
            lp->lane_cap = class_peaks[u];
            lp->savings = 0u;
            emitted_mask |= (1u << u);
        } else {
            lp->right_color = v;
            lp->has_right = 1u;
            size_t jp = joint_peaks_flat[(size_t)u * (size_t)num_colors + (size_t)v];
            lp->lane_cap = jp;
            lp->savings = zc_mb_pair_savings_of(num_colors, class_peaks, joint_peaks_flat, u, v);
            emitted_mask |= (1u << u) | (1u << v);
        }
        total_cap += lp->lane_cap;
        total_sav += lp->savings;
    }

    *out_num_lanes = lane_count;
    if (out_total_cap != NULL) *out_total_cap = total_cap;
    if (out_total_savings != NULL) *out_total_savings = total_sav;
    return ZC_MB_OK;
}

#ifdef __cplusplus
}
#endif

#endif /* ZCVID_MULTI_BIPOLAR_H */
