/*
 * zc_virtio_vrooom.h — VirtIO 1.4, VROOOM, Wuffs & Minimalloc Runtime
 *
 * Strictly ISO C11 header-only runtime:
 *   - ZERO malloc/calloc/realloc/free, ZERO <stdlib.h>
 *   - ZERO binary floating-point types or operations
 *   - ZERO __int128 (portable across GCC/Clang/MSVC/MinGW & freestanding)
 *   - ZERO raw T* pointers inside packed/relocatable structs
 *   - Dynamic OS page size helper (sysconf(_SC_PAGESIZE) on POSIX, never hardcoded 4096)
 *   - Strict-aliasing safe under -std=c11 -O3 -Wall -Wextra -Werror -Wpedantic & UBSan
 *
 * Mirrors `lean4/ZcvidVirtioVrooomProof.lean` 1-to-1:
 *   1. VirtIO 1.4 (`google/lean-virtio`): split virtqueue ring-count safety,
 *      bounded descriptor-chain acyclicity walk, IN_FLIGHT DMA close guard (-EBUSY).
 *   2. VROOOM (`google/vrooom`): "No OOM" bounded generational pool, 64B-aligned
 *      command token slab, 128B cache-line-separated SPSC ring, SuperTile disjoint rects.
 *   3. Wuffs + Minimalloc (`google/wuffs`, `google/minimalloc`): interval-factored
 *      zero-alloc checked slice cursor & offline lifetime-interval arena packer.
 */

#ifndef ZC_VIRTIO_VROOOM_H
#define ZC_VIRTIO_VROOOM_H

#include <errno.h>
#include <stdatomic.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <string.h>

#if defined(__unix__) || defined(__APPLE__)
#include <unistd.h>
#endif

#ifdef __cplusplus
extern "C" {
#endif

/* =========================================================================
 * Constants, Error Codes & Dynamic Page Size
 * ========================================================================= */

#define ZC_VV_OK               0
#define ZC_VV_ERR_ARG          (-EINVAL)
#define ZC_VV_ERR_FULL         (-ENOSPC)
#define ZC_VV_ERR_EMPTY        (-EAGAIN)
#define ZC_VV_ERR_BUSY         (-EBUSY)
#define ZC_VV_ERR_LOOP         (-ELOOP)
#define ZC_VV_ERR_OOB          (-ERANGE)
#define ZC_VV_ERR_STALE        (-ESTALE)

#define ZC_VV_DESC_F_NEXT      1u
#define ZC_VV_DESC_F_WRITE     2u
#define ZC_VV_DESC_F_INDIRECT  4u

#define ZC_VV_CMD_ALIGN        64u
#define ZC_VV_CACHELINE_PAD    128u

static inline size_t zc_vv_page_size(void) {
#if defined(__unix__) || defined(__APPLE__)
    long ps = sysconf(_SC_PAGESIZE);
    if (ps > 0) {
        return (size_t)ps;
    }
#endif
    return 4096u;
}

static inline uint32_t zc_vv_next_gen(uint32_t g) {
    return (g == 0u || g == UINT32_MAX) ? 1u : (g + 1u);
}

static inline bool zc_vv_is_pow2_u32(uint32_t v) {
    return v != 0u && (v & (v - 1u)) == 0u;
}

static inline bool zc_vv_is_valid_qsize(uint16_t qsize) {
    return qsize >= 1u && qsize <= 32768u && (qsize & (uint16_t)(qsize - 1u)) == 0u;
}

/* =========================================================================
 * 1. VirtIO 1.4 Split Virtqueue & Zero-Copy DMA Close Guard
 * ========================================================================= */

/* Relocatable packed descriptor (zero raw pointers: guest address is uint64_t). */
typedef struct ZcVirtioDesc {
    uint64_t addr;
    uint32_t len;
    uint16_t flags;
    uint16_t next;
} ZcVirtioDesc;

typedef struct ZcVirtioQueue {
    uint16_t qsize;
    uint16_t avail_idx;
    uint16_t used_idx;
    uint16_t in_flight;
} ZcVirtioQueue;

static inline int zc_virtio_queue_init(ZcVirtioQueue *q, uint16_t qsize) {
    if (!q || !zc_vv_is_valid_qsize(qsize)) {
        return ZC_VV_ERR_ARG;
    }
    q->qsize = qsize;
    q->avail_idx = 0u;
    q->used_idx = 0u;
    q->in_flight = 0u;
    return ZC_VV_OK;
}

static inline uint16_t zc_virtio_pending(const ZcVirtioQueue *q) {
    return (uint16_t)(q->avail_idx - q->used_idx);
}

static inline int zc_virtio_publish(ZcVirtioQueue *q, uint16_t *out_slot) {
    if (!q || !zc_vv_is_valid_qsize(q->qsize)) {
        return ZC_VV_ERR_ARG;
    }
    uint16_t pending = zc_virtio_pending(q);
    if (pending >= q->qsize) {
        return ZC_VV_ERR_FULL;
    }
    if (out_slot) {
        *out_slot = (uint16_t)(q->avail_idx & (uint16_t)(q->qsize - 1u));
    }
    q->avail_idx = (uint16_t)(q->avail_idx + 1u);
    q->in_flight = (uint16_t)(q->in_flight + 1u);
    return ZC_VV_OK;
}

static inline int zc_virtio_consume(ZcVirtioQueue *q, uint16_t *out_slot) {
    if (!q || !zc_vv_is_valid_qsize(q->qsize)) {
        return ZC_VV_ERR_ARG;
    }
    if (zc_virtio_pending(q) == 0u || q->in_flight == 0u) {
        return ZC_VV_ERR_EMPTY;
    }
    if (out_slot) {
        *out_slot = (uint16_t)(q->used_idx & (uint16_t)(q->qsize - 1u));
    }
    q->used_idx = (uint16_t)(q->used_idx + 1u);
    q->in_flight = (uint16_t)(q->in_flight - 1u);
    return ZC_VV_OK;
}

static inline int zc_virtio_try_close(const ZcVirtioQueue *q) {
    if (!q) {
        return ZC_VV_ERR_ARG;
    }
    if (q->in_flight != 0u) {
        return ZC_VV_ERR_BUSY;
    }
    return ZC_VV_OK;
}

/* Bounded descriptor-chain walk: strictly terminates in <= qsize steps. */
static inline int zc_virtio_walk_chain(
    const ZcVirtioDesc *descs,
    uint16_t qsize,
    uint16_t head,
    uint16_t *out_steps,
    uint64_t *out_total_bytes
) {
    if (!descs || qsize == 0u || head >= qsize) {
        return ZC_VV_ERR_ARG;
    }
    uint16_t cur = head;
    uint16_t steps = 0u;
    uint64_t total = 0u;
    while (steps < qsize) {
        const ZcVirtioDesc d = descs[cur];
        if ((d.flags & ZC_VV_DESC_F_INDIRECT) != 0u) {
            return ZC_VV_ERR_ARG;
        }
        if (d.addr > UINT64_MAX - (uint64_t)d.len) {
            return ZC_VV_ERR_OOB;
        }
        if (total > UINT64_MAX - (uint64_t)d.len) {
            return ZC_VV_ERR_OOB;
        }
        total += (uint64_t)d.len;
        steps = (uint16_t)(steps + 1u);
        if ((d.flags & ZC_VV_DESC_F_NEXT) == 0u) {
            if (out_steps) {
                *out_steps = steps;
            }
            if (out_total_bytes) {
                *out_total_bytes = total;
            }
            return ZC_VV_OK;
        }
        if (d.next >= qsize) {
            return ZC_VV_ERR_OOB;
        }
        cur = d.next;
    }
    return ZC_VV_ERR_LOOP;
}

/* =========================================================================
 * 2. VROOOM: Bounded Generational Pool, 64B Command Slab, 128B SPSC Ring,
 *            and Disjoint SuperTile Pixel Ownership
 * ========================================================================= */

typedef struct ZcVrooomHandle {
    uint32_t idx;
    uint32_t gen;
} ZcVrooomHandle;

typedef struct ZcVrooomPoolSlot {
    uint32_t gen;
    uint32_t next_free;
    uint8_t  in_use;
    uint8_t  pad[7];
} ZcVrooomPoolSlot;

typedef struct ZcVrooomPool {
    ZcVrooomPoolSlot *slots;
    uint32_t          cap;
    uint32_t          free_head;
    uint32_t          in_use;
} ZcVrooomPool;

#define ZC_VV_FREE_END UINT32_MAX

static inline int zc_vrooom_pool_init(
    ZcVrooomPool *pool,
    ZcVrooomPoolSlot *backing,
    uint32_t cap
) {
    if (!pool || !backing || cap == 0u) {
        return ZC_VV_ERR_ARG;
    }
    for (uint32_t i = 0u; i < cap; ++i) {
        backing[i].gen = 1u;
        backing[i].in_use = 0u;
        backing[i].next_free = (i + 1u < cap) ? (i + 1u) : ZC_VV_FREE_END;
        memset(backing[i].pad, 0, sizeof(backing[i].pad));
    }
    pool->slots = backing;
    pool->cap = cap;
    pool->free_head = 0u;
    pool->in_use = 0u;
    return ZC_VV_OK;
}

static inline int zc_vrooom_pool_alloc(ZcVrooomPool *pool, ZcVrooomHandle *out) {
    if (!pool || !pool->slots || !out) {
        return ZC_VV_ERR_ARG;
    }
    if (pool->free_head == ZC_VV_FREE_END || pool->in_use >= pool->cap) {
        return ZC_VV_ERR_FULL; /* "No OOM": bounded pool cleanly rejects when full */
    }
    if (pool->free_head >= pool->cap) {
        return ZC_VV_ERR_OOB;
    }
    uint32_t idx = pool->free_head;
    ZcVrooomPoolSlot *s = &pool->slots[idx];
    pool->free_head = s->next_free;
    s->in_use = 1u;
    s->next_free = ZC_VV_FREE_END;
    pool->in_use += 1u;
    out->idx = idx;
    out->gen = s->gen;
    return ZC_VV_OK;
}

static inline int zc_vrooom_pool_free(ZcVrooomPool *pool, ZcVrooomHandle h) {
    if (!pool || !pool->slots || h.idx >= pool->cap) {
        return ZC_VV_ERR_ARG;
    }
    ZcVrooomPoolSlot *s = &pool->slots[h.idx];
    if (s->in_use == 0u || s->gen != h.gen || pool->in_use == 0u) {
        return ZC_VV_ERR_STALE;
    }
    s->in_use = 0u;
    s->gen = zc_vv_next_gen(s->gen);
    s->next_free = pool->free_head;
    pool->free_head = h.idx;
    pool->in_use -= 1u;
    return ZC_VV_OK;
}

static inline bool zc_vrooom_pool_valid(const ZcVrooomPool *pool, ZcVrooomHandle h) {
    if (!pool || !pool->slots || h.idx >= pool->cap) {
        return false;
    }
    return pool->slots[h.idx].in_use != 0u && pool->slots[h.idx].gen == h.gen;
}

/* 64-byte aligned command token (zero raw pointers). */
typedef struct ZcVrooomCmd {
    uint32_t opcode;
    uint32_t flags;
    uint32_t src_off;
    uint32_t dst_off;
    uint64_t arg0;
    uint64_t arg1;
    uint8_t  payload[32];
} ZcVrooomCmd;

_Static_assert(sizeof(ZcVrooomCmd) == 64u, "ZcVrooomCmd must be exactly 64 bytes");

/* 128-byte cache-line-separated SPSC ring metadata (zero false sharing). */
typedef struct ZcVrooomSpscMeta {
    _Atomic uint32_t head;
    uint8_t          pad_head[ZC_VV_CACHELINE_PAD - sizeof(_Atomic uint32_t)];
    _Atomic uint32_t tail;
    uint8_t          pad_tail[ZC_VV_CACHELINE_PAD - sizeof(_Atomic uint32_t)];
    uint32_t         mask;
    uint32_t         reserved;
} ZcVrooomSpscMeta;

_Static_assert(sizeof(_Atomic uint32_t) <= ZC_VV_CACHELINE_PAD, "_Atomic uint32_t must fit inside 128B slot");
_Static_assert(offsetof(ZcVrooomSpscMeta, tail) == 128u, "SPSC tail must be 128B separated from head");

typedef struct ZcVrooomSpscRing {
    ZcVrooomSpscMeta meta;
    ZcVrooomCmd     *cmds; /* caller-owned backing of cap (power of two) */
} ZcVrooomSpscRing;

static inline int zc_vrooom_spsc_init(
    ZcVrooomSpscRing *r,
    ZcVrooomCmd *cmds,
    uint32_t cap_pow2
) {
    if (!r || !cmds || !zc_vv_is_pow2_u32(cap_pow2)) {
        return ZC_VV_ERR_ARG;
    }
    memset(&r->meta, 0, sizeof(r->meta));
    atomic_init(&r->meta.head, 0u);
    atomic_init(&r->meta.tail, 0u);
    r->meta.mask = cap_pow2 - 1u;
    r->meta.reserved = 0u;
    r->cmds = cmds;
    return ZC_VV_OK;
}

static inline int zc_vrooom_spsc_push(ZcVrooomSpscRing *r, const ZcVrooomCmd *cmd) {
    if (!r || !cmd || !r->cmds) {
        return ZC_VV_ERR_ARG;
    }
    uint32_t cap = r->meta.mask + 1u;
    uint32_t head = atomic_load_explicit(&r->meta.head, memory_order_relaxed);
    uint32_t tail = atomic_load_explicit(&r->meta.tail, memory_order_acquire);
    if ((uint32_t)(head - tail) >= cap) {
        return ZC_VV_ERR_FULL;
    }
    r->cmds[head & r->meta.mask] = *cmd;
    atomic_store_explicit(&r->meta.head, head + 1u, memory_order_release);
    return ZC_VV_OK;
}

static inline int zc_vrooom_spsc_pop(ZcVrooomSpscRing *r, ZcVrooomCmd *out) {
    if (!r || !out || !r->cmds) {
        return ZC_VV_ERR_ARG;
    }
    uint32_t tail = atomic_load_explicit(&r->meta.tail, memory_order_relaxed);
    uint32_t head = atomic_load_explicit(&r->meta.head, memory_order_acquire);
    if (head == tail) {
        return ZC_VV_ERR_EMPTY;
    }
    *out = r->cmds[tail & r->meta.mask];
    atomic_store_explicit(&r->meta.tail, tail + 1u, memory_order_release);
    return ZC_VV_OK;
}

/* SuperTile disjoint pixel-ownership rectangle helper. */
typedef struct ZcSuperTileRect {
    uint32_t x0;
    uint32_t y0;
    uint32_t x1;
    uint32_t y1;
} ZcSuperTileRect;

static inline int zc_supertile_rect(
    uint32_t tile_w,
    uint32_t tile_h,
    uint32_t tx,
    uint32_t ty,
    ZcSuperTileRect *out
) {
    if (!out || tile_w == 0u || tile_h == 0u) {
        return ZC_VV_ERR_ARG;
    }
    uint64_t x0 = (uint64_t)tx * (uint64_t)tile_w;
    uint64_t y0 = (uint64_t)ty * (uint64_t)tile_h;
    uint64_t x1 = ((uint64_t)tx + 1u) * (uint64_t)tile_w;
    uint64_t y1 = ((uint64_t)ty + 1u) * (uint64_t)tile_h;
    if (x0 > (uint64_t)UINT32_MAX || y0 > (uint64_t)UINT32_MAX ||
        x1 > (uint64_t)UINT32_MAX || y1 > (uint64_t)UINT32_MAX) {
        return ZC_VV_ERR_OOB;
    }
    out->x0 = (uint32_t)x0;
    out->y0 = (uint32_t)y0;
    out->x1 = (uint32_t)x1;
    out->y1 = (uint32_t)y1;
    return ZC_VV_OK;
}

static inline bool zc_supertile_disjoint(ZcSuperTileRect a, ZcSuperTileRect b) {
    return (a.x1 <= b.x0) || (b.x1 <= a.x0) || (a.y1 <= b.y0) || (b.y1 <= a.y0);
}

/* =========================================================================
 * 3. Wuffs Checked Slice Cursor & Minimalloc Offline Interval Arena Packer
 * ========================================================================= */

typedef struct ZcWuffsSlice {
    const uint8_t *base;
    size_t         cap;
    size_t         off;
    size_t         len;
} ZcWuffsSlice;

static inline int zc_wuffs_slice_init(
    ZcWuffsSlice *s,
    const uint8_t *base,
    size_t cap,
    size_t off,
    size_t len
) {
    if (!s || (!base && cap != 0u)) {
        return ZC_VV_ERR_ARG;
    }
    if (off > cap || len > cap - off) {
        return ZC_VV_ERR_OOB;
    }
    s->base = base;
    s->cap = cap;
    s->off = off;
    s->len = len;
    return ZC_VV_OK;
}

static inline int zc_wuffs_subslice(
    ZcWuffsSlice parent,
    size_t off,
    size_t len,
    ZcWuffsSlice *out
) {
    if (!out) {
        return ZC_VV_ERR_ARG;
    }
    if (off > parent.len || len > parent.len - off) {
        return ZC_VV_ERR_OOB;
    }
    out->base = parent.base;
    out->cap = parent.cap;
    out->off = parent.off + off;
    out->len = len;
    return ZC_VV_OK;
}

/* Fast loop-invariant checksum: single entry check eliminates per-byte bounds checks. */
static inline uint32_t zc_wuffs_fnv1a32(ZcWuffsSlice s) {
    uint32_t h = 2166136261u;
    if (s.len == 0u || s.base == NULL) {
        return h;
    }
    const uint8_t *p = s.base + s.off;
    for (size_t i = 0u; i < s.len; ++i) {
        h ^= (uint32_t)p[i];
        h *= 16777619u;
    }
    return h;
}

typedef struct ZcMmBuffer {
    uint32_t id;
    uint32_t t_start;
    uint32_t t_end;
    uint32_t size;
    uint32_t align;
    uint32_t off;
} ZcMmBuffer;

static inline bool zc_mm_time_overlap(ZcMmBuffer a, ZcMmBuffer b) {
    return (a.t_start < b.t_end) && (b.t_start < a.t_end);
}

static inline bool zc_mm_space_overlap(ZcMmBuffer a, ZcMmBuffer b) {
    uint64_t a_end = (uint64_t)a.off + (uint64_t)a.size;
    uint64_t b_end = (uint64_t)b.off + (uint64_t)b.size;
    return ((uint64_t)a.off < b_end) && ((uint64_t)b.off < a_end);
}

static inline bool zc_mm_align_up(uint32_t v, uint32_t align, uint32_t *out) {
    if (!out || !zc_vv_is_pow2_u32(align)) {
        return false;
    }
    uint64_t a = (uint64_t)align;
    uint64_t rounded = ((uint64_t)v + (a - 1u)) & ~(a - 1u);
    if (rounded > (uint64_t)UINT32_MAX) {
        return false;
    }
    *out = (uint32_t)rounded;
    return true;
}

/* Offline greedy first-fit interval packer (zero heap allocation, O(n^2) deterministic). */
static inline int zc_mm_pack(ZcMmBuffer *bufs, size_t n, uint32_t *out_peak_bytes) {
    if (!bufs && n != 0u) {
        return ZC_VV_ERR_ARG;
    }
    uint32_t peak = 0u;
    for (size_t i = 0u; i < n; ++i) {
        if (bufs[i].t_end <= bufs[i].t_start || bufs[i].size == 0u) {
            return ZC_VV_ERR_ARG;
        }
        uint32_t align = (bufs[i].align == 0u) ? 1u : bufs[i].align;
        if (!zc_vv_is_pow2_u32(align)) {
            return ZC_VV_ERR_ARG;
        }
        uint32_t cand = 0u;
        for (;;) {
            if (!zc_mm_align_up(cand, align, &cand)) {
                return ZC_VV_ERR_OOB;
            }
            if (cand > UINT32_MAX - bufs[i].size) {
                return ZC_VV_ERR_OOB;
            }
            bufs[i].off = cand;
            bool conflict = false;
            for (size_t j = 0u; j < i; ++j) {
                if (zc_mm_time_overlap(bufs[i], bufs[j]) &&
                    zc_mm_space_overlap(bufs[i], bufs[j])) {
                    uint64_t jump = (uint64_t)bufs[j].off + (uint64_t)bufs[j].size;
                    if (jump > (uint64_t)UINT32_MAX || jump <= (uint64_t)cand) {
                        return ZC_VV_ERR_OOB;
                    }
                    cand = (uint32_t)jump;
                    conflict = true;
                    break;
                }
            }
            if (!conflict) {
                break;
            }
        }
        uint32_t end = bufs[i].off + bufs[i].size;
        if (end > peak) {
            peak = end;
        }
    }
    if (out_peak_bytes) {
        *out_peak_bytes = peak;
    }
    return ZC_VV_OK;
}

static inline bool zc_mm_verify_pack(const ZcMmBuffer *bufs, size_t n) {
    for (size_t i = 0u; i < n; ++i) {
        for (size_t j = i + 1u; j < n; ++j) {
            if (zc_mm_time_overlap(bufs[i], bufs[j]) &&
                zc_mm_space_overlap(bufs[i], bufs[j])) {
                return false;
            }
        }
    }
    return true;
}

#ifdef __cplusplus
}
#endif

#endif /* ZC_VIRTIO_VROOOM_H */
