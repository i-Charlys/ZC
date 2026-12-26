/*
 * zc_packed_compact.h - Problem #2: Pause-Free Local Incremental Compaction
 *                          on Variable-Size Packed Flat Buffers (Strict C11)
 *
 * Solves fragmentation and pause-free mutation of heterogeneous variable-size
 * packed graph/enum records (Goose-style Shape..[>..] / Order[>..]) inside a
 * flat _Alignas(16) uint8_t[] arena with zero GC pauses and zero raw pointers:
 *
 *   1. Strict C11 Aliasing & Alignment Safety:
 *      - Backing storage is an _Alignas(16) flat uint8_t[] buffer.
 *      - ZERO raw struct pointer casts on uint8_t[]! Every record header,
 *        inline relative edge, and variable payload is loaded/stored strictly
 *        via memcpy into/from typed local C11 structs.
 *
 *   2. Opaque Typed Handles & Dual Relative-Offset Navigation:
 *      - Active references are exclusively opaque typed handles:
 *          typedef struct { uint32_t slot; } ZcPackHandle;
 *      - Slot table maps slot -> int32_t byte_off inside the flat buffer.
 *      - Each record stores inline outgoing edges containing BOTH the semantic
 *        ZcPackHandle target AND a direct signed int32_t relative byte offset
 *        (dst_off - src_off) for pointerless O(1) flat traversal.
 *      - A flat intrusive doubly-linked reverse-edge pool (zero per-edge malloc)
 *        tracks all incoming edges per target so moving or deleting a record
 *        updates every incoming and outgoing relative offset in O(in_deg + out_deg).
 *
 *   3. Bounded O(degree + window) Pause-Free Local Compaction:
 *      - Every block (live record or hole) is >= 24 bytes and 8-byte aligned
 *        with boundary-tag prev_bytes + total_bytes for O(1) bidirectional
 *        neighbor inspection and O(1) left/right hole coalescing.
 *      - Active holes are tracked in an O(1) swap-remove index table (hole index
 *        stored inside the hole header's unused payload_bytes field).
 *      - Deleting or shrinking a record creates/coalesces a hole and slides ONLY
 *        a bounded local window (<= window_bytes) of immediately following live
 *        records via a single bounded memmove, migrating holes incrementally
 *        toward adjacent holes (coalescing) or the buffer tail (evaporation).
 *      - Growing a record expands in-place at tail or into adjacent left/right
 *        holes when available, or relocates ONLY that single record + runs one
 *        bounded window slide (memmove <= record_bytes + window_bytes).
 *      - Zero stop-the-world full-buffer scans or compactions; 100% of active
 *        handles and relative edge offsets remain valid after every operation.
 */

#ifndef ZCVID_PACKED_COMPACT_H
#define ZCVID_PACKED_COMPACT_H

#include <stdalign.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <string.h>

#ifdef __cplusplus
extern "C" {
#endif

/* =========================================================================
 * Opaque Typed Handle & Constants
 * ========================================================================= */

typedef struct {
    uint32_t slot;
} ZcPackHandle;

#define ZC_PACK_HANDLE_NULL_VAL  UINT32_MAX
#define ZC_PACK_HOLE_SLOT        ((uint32_t)0xFFFFFFFEu)
#define ZC_PACK_ALIGN            ((uint32_t)8u)
#define ZC_PACK_REV_NONE         UINT32_MAX

#ifndef ZC_PACK_INLINE_MAX_SLOTS
#define ZC_PACK_INLINE_MAX_SLOTS 1024u
#endif
#ifndef ZC_PACK_INLINE_MAX_EDGES
#define ZC_PACK_INLINE_MAX_EDGES 1024u
#endif
#define ZC_PACK_INLINE_MAX_HOLES (ZC_PACK_INLINE_MAX_SLOTS + 4u)

static inline ZcPackHandle zc_pack_handle_null(void) {
    ZcPackHandle h;
    h.slot = ZC_PACK_HANDLE_NULL_VAL;
    return h;
}

static inline bool zc_pack_handle_is_null(ZcPackHandle h) {
    return h.slot == ZC_PACK_HANDLE_NULL_VAL;
}

static inline bool zc_pack_handle_eq(ZcPackHandle a, ZcPackHandle b) {
    return a.slot == b.slot;
}

/* =========================================================================
 * Packed On-Buffer Record Structures (Accessed ONLY via memcpy!)
 * ========================================================================= */

/*
 * 24-byte block header (exact multiple of ZC_PACK_ALIGN = 8).
 * For live records:
 *   slot          = owner ZcPackHandle.slot
 *   payload_bytes = exact logical variable payload length
 * For holes (slot == ZC_PACK_HOLE_SLOT):
 *   payload_bytes = exact index into ZcPackBuffer.hole_offs[] (O(1) tracking!)
 */
typedef struct {
    uint32_t slot;
    uint32_t total_bytes;
    uint32_t prev_bytes;
    uint32_t payload_bytes;
    uint16_t type_tag;
    uint16_t out_degree;
} ZcPackRecHdr;

/*
 * 16-byte inline outgoing edge stored immediately after ZcPackRecHdr.
 * rel_off = target_byte_off - source_byte_off (maintained exact on every move).
 */
typedef struct {
    ZcPackHandle target;
    int32_t      rel_off;
    uint32_t     rev_link_id;
    uint32_t     edge_tag;
} ZcPackOutEdge;

/* Slot table entry mapping opaque ZcPackHandle -> int32_t byte offset */
typedef struct {
    int32_t  byte_off;
    uint32_t total_bytes;
    uint32_t payload_bytes;
    uint16_t type_tag;
    uint16_t out_degree;
    uint32_t in_head;
    uint32_t in_degree;
    uint32_t next_free;
    uint8_t  alive;
} ZcPackSlot;

/* Flat intrusive doubly-linked reverse-edge node (zero per-edge malloc) */
typedef struct {
    uint32_t src_slot;
    uint32_t dst_slot;
    uint16_t edge_idx;
    uint8_t  active;
    uint8_t  pad;
    uint32_t prev;
    uint32_t next;
} ZcPackRevLink;

/* =========================================================================
 * Strict-Aliasing-Safe memcpy Helpers (ZERO raw casts on uint8_t[])
 * ========================================================================= */

static inline uint32_t zc_pack_align8(uint32_t n) {
    return (n + (ZC_PACK_ALIGN - 1u)) & ~(ZC_PACK_ALIGN - 1u);
}

static inline uint32_t zc_pack_min_block_bytes(uint16_t out_degree, uint32_t payload_bytes) {
    uint32_t raw = (uint32_t)sizeof(ZcPackRecHdr)
                 + (uint32_t)out_degree * (uint32_t)sizeof(ZcPackOutEdge)
                 + payload_bytes;
    return zc_pack_align8(raw);
}

static inline void zc_pack_read_hdr(const uint8_t *data, uint32_t off, ZcPackRecHdr *out) {
    memcpy(out, data + off, sizeof(ZcPackRecHdr));
}

static inline void zc_pack_write_hdr(uint8_t *data, uint32_t off, const ZcPackRecHdr *in) {
    memcpy(data + off, in, sizeof(ZcPackRecHdr));
}

static inline uint32_t zc_pack_edge_off(uint32_t rec_off, uint16_t edge_idx) {
    return rec_off + (uint32_t)sizeof(ZcPackRecHdr)
         + (uint32_t)edge_idx * (uint32_t)sizeof(ZcPackOutEdge);
}

static inline uint32_t zc_pack_payload_off(uint32_t rec_off, uint16_t out_degree) {
    return rec_off + (uint32_t)sizeof(ZcPackRecHdr)
         + (uint32_t)out_degree * (uint32_t)sizeof(ZcPackOutEdge);
}

static inline void zc_pack_read_edge(const uint8_t *data, uint32_t rec_off,
                                     uint16_t edge_idx, ZcPackOutEdge *out) {
    memcpy(out, data + zc_pack_edge_off(rec_off, edge_idx), sizeof(ZcPackOutEdge));
}

static inline void zc_pack_write_edge(uint8_t *data, uint32_t rec_off,
                                      uint16_t edge_idx, const ZcPackOutEdge *in) {
    memcpy(data + zc_pack_edge_off(rec_off, edge_idx), in, sizeof(ZcPackOutEdge));
}

/* =========================================================================
 * Buffer Configuration, Stats & Container
 * ========================================================================= */

typedef struct {
    uint32_t capacity_bytes;   /* Flat uint8_t[] arena byte capacity */
    uint32_t max_slots;        /* Max concurrent handles */
    uint32_t max_edges;        /* Max concurrent directed edges */
    uint32_t window_bytes;     /* Hard per-step local compaction memmove cap W */
    uint32_t hole_probe_limit; /* Max holes probed on insert/relocate (O(1) bound) */
} ZcPackConfig;

typedef struct {
    uint32_t capacity_bytes;
    uint32_t used_bytes;
    uint32_t live_bytes;
    uint32_t hole_bytes;
    uint32_t active_records;
    uint32_t active_holes;
    uint32_t active_edges;
    uint32_t window_bytes;
    uint64_t last_op_memmove_bytes;
    uint64_t max_op_memmove_bytes;
    uint64_t max_compact_step_bytes;
    uint64_t total_memmove_bytes;
    uint64_t last_op_edges_updated;
    uint64_t total_edges_updated;
    uint64_t holes_coalesced;
    uint64_t holes_evaporated;
    uint64_t holes_reused;
    uint64_t compact_steps;
} ZcPackStats;

typedef struct {
    _Alignas(16) uint8_t *data; /* 16-byte aligned flat packed byte buffer (caller-owned) */
    bool          uses_external_workspace;
    uint32_t      capacity_bytes;
    uint32_t      used_bytes;
    uint32_t      live_bytes;
    uint32_t      hole_bytes;
    uint32_t      tail_block_bytes; /* total_bytes of last block ending at used_bytes */

    ZcPackSlot   *slots;
    uint32_t      max_slots;
    uint32_t      slots_inited;     /* High-water mark: slots[0..slots_inited) are initialized */
    uint32_t      free_slot_head;
    uint32_t      active_records;

    ZcPackRevLink *rev_links;
    uint32_t      max_edges;
    uint32_t      revs_inited;      /* High-water mark: rev_links[0..revs_inited) are initialized */
    uint32_t      free_rev_head;
    uint32_t      active_edges;

    uint32_t     *hole_offs;        /* Flat dense array of active hole byte offsets */
    uint32_t      hole_cap;
    uint32_t      hole_count;
    uint32_t      hole_cursor;

    uint32_t      window_bytes;
    uint32_t      hole_probe_limit;

    /* Pause-bound & compaction telemetry */
    uint64_t      last_op_memmove_bytes;
    uint64_t      max_op_memmove_bytes;
    uint64_t      max_compact_step_bytes;
    uint64_t      total_memmove_bytes;
    uint64_t      last_op_edges_updated;
    uint64_t      total_edges_updated;
    uint64_t      holes_coalesced;
    uint64_t      holes_evaporated;
    uint64_t      holes_reused;
    uint64_t      compact_steps;

    /* Embedded zero-heap metadata workspace (used when no external workspace is passed) */
    ZcPackSlot    inline_slots[ZC_PACK_INLINE_MAX_SLOTS];
    ZcPackRevLink inline_rev_links[ZC_PACK_INLINE_MAX_EDGES];
    uint32_t      inline_hole_offs[ZC_PACK_INLINE_MAX_HOLES];
} ZcPackBuffer;

static inline ZcPackConfig zc_pack_default_config(void) {
    ZcPackConfig cfg;
    cfg.capacity_bytes   = 256u * 1024u;
    cfg.max_slots        = ZC_PACK_INLINE_MAX_SLOTS;
    cfg.max_edges        = ZC_PACK_INLINE_MAX_EDGES;
    cfg.window_bytes     = 512u;
    cfg.hole_probe_limit = 8u;
    return cfg;
}

static inline size_t zc_pack_align_sz(size_t n, size_t align) {
    return (n + (align - 1u)) & ~(align - 1u);
}

/*
 * Exact metadata workspace byte requirement for zc_pack_init_with_workspace().
 * Includes up to 16-byte alignment padding so any caller-owned scratch/BootArena
 * buffer suffices with strictly zero heap allocations.
 */
static inline size_t zc_pack_workspace_bytes(const ZcPackConfig *cfg_in) {
    ZcPackConfig cfg = cfg_in ? *cfg_in : zc_pack_default_config();
    if (cfg.max_slots == 0u || cfg.max_edges == 0u) return 0u;
    size_t hole_cap   = (size_t)cfg.max_slots + 4u;
    size_t slots_sz   = zc_pack_align_sz((size_t)cfg.max_slots * sizeof(ZcPackSlot), 16u);
    size_t revs_sz    = zc_pack_align_sz((size_t)cfg.max_edges * sizeof(ZcPackRevLink), 16u);
    size_t holes_sz   = zc_pack_align_sz(hole_cap * sizeof(uint32_t), 16u);
    return 16u + slots_sz + revs_sz + holes_sz;
}

/*
 * Initialize a ZcPackBuffer with strictly ZERO heap allocations.
 *   - external_aligned_buf: required caller-owned flat byte arena (>= cfg.capacity_bytes).
 *   - meta_workspace: optional caller-owned metadata workspace (>= zc_pack_workspace_bytes(cfg)).
 *     Pass NULL to use the embedded inline workspace (up to ZC_PACK_INLINE_MAX_SLOTS/EDGES).
 */
static inline bool zc_pack_init_with_workspace(ZcPackBuffer *b, const ZcPackConfig *cfg_in,
                                               uint8_t *external_aligned_buf,
                                               void *meta_workspace,
                                               size_t meta_workspace_bytes) {
    if (!b || !external_aligned_buf) return false;
    /* Zero header fields only; avoid eagerly faulting 56 KiB inline workspace pages. */
    memset(b, 0, offsetof(ZcPackBuffer, inline_slots));

    ZcPackConfig cfg = cfg_in ? *cfg_in : zc_pack_default_config();
    if (cfg.capacity_bytes < 64u || cfg.max_slots == 0u || cfg.max_edges == 0u) {
        return false;
    }
    cfg.capacity_bytes = cfg.capacity_bytes & ~(ZC_PACK_ALIGN - 1u);
    if (cfg.capacity_bytes < 64u) return false;
    if (cfg.window_bytes < (uint32_t)sizeof(ZcPackRecHdr)) {
        cfg.window_bytes = (uint32_t)sizeof(ZcPackRecHdr);
    }
    if (cfg.hole_probe_limit == 0u) cfg.hole_probe_limit = 8u;

    /* Steady-state hole_count <= active_records <= max_slots; transient peak <= max_slots + 1. */
    uint32_t hole_cap = cfg.max_slots + 4u;
    if (hole_cap < cfg.max_slots) return false; /* overflow guard */

    ZcPackSlot *slots = NULL;
    ZcPackRevLink *revs = NULL;
    uint32_t *holes = NULL;
    bool uses_ext = false;

    if (meta_workspace != NULL) {
        size_t slots_sz = zc_pack_align_sz((size_t)cfg.max_slots * sizeof(ZcPackSlot), 16u);
        size_t revs_sz  = zc_pack_align_sz((size_t)cfg.max_edges * sizeof(ZcPackRevLink), 16u);
        size_t holes_sz = zc_pack_align_sz((size_t)hole_cap * sizeof(uint32_t), 16u);

        uintptr_t base_addr    = (uintptr_t)meta_workspace;
        uintptr_t aligned_addr = (base_addr + 15u) & ~(uintptr_t)15u;
        size_t lead_pad        = (size_t)(aligned_addr - base_addr);
        size_t total_need      = lead_pad + slots_sz + revs_sz + holes_sz;
        if (meta_workspace_bytes < total_need) return false;

        uint8_t *ws = (uint8_t *)meta_workspace + lead_pad;
        slots = (ZcPackSlot *)(void *)ws;
        revs  = (ZcPackRevLink *)(void *)(ws + slots_sz);
        holes = (uint32_t *)(void *)(ws + slots_sz + revs_sz);
        uses_ext = true;
    } else {
        if (cfg.max_slots > ZC_PACK_INLINE_MAX_SLOTS ||
            cfg.max_edges > ZC_PACK_INLINE_MAX_EDGES) {
            return false;
        }
        slots = b->inline_slots;
        revs  = b->inline_rev_links;
        holes = b->inline_hole_offs;
        uses_ext = false;
    }

    /* Lazy initialization: slots/revs initialize on demand via slots_inited/revs_inited
     * and data bytes are written strictly on insert/resize (0 eager arena/metadata page faults). */
    b->data                    = external_aligned_buf;
    b->uses_external_workspace = uses_ext;
    b->capacity_bytes          = cfg.capacity_bytes;
    b->slots                   = slots;
    b->max_slots               = cfg.max_slots;
    b->slots_inited            = 0u;
    b->free_slot_head          = ZC_PACK_HANDLE_NULL_VAL;
    b->rev_links               = revs;
    b->max_edges               = cfg.max_edges;
    b->revs_inited             = 0u;
    b->free_rev_head           = ZC_PACK_REV_NONE;
    b->hole_offs               = holes;
    b->hole_cap                = hole_cap;
    b->window_bytes            = cfg.window_bytes;
    b->hole_probe_limit        = cfg.hole_probe_limit;
    return true;
}

static inline bool zc_pack_init(ZcPackBuffer *b, const ZcPackConfig *cfg_in,
                                uint8_t *external_aligned_buf) {
    return zc_pack_init_with_workspace(b, cfg_in, external_aligned_buf, NULL, 0u);
}

static inline void zc_pack_destroy(ZcPackBuffer *b) {
    if (!b) return;
    /* Zero header fields only so teardown never faults untouched inline pages. */
    memset(b, 0, offsetof(ZcPackBuffer, inline_slots));
}

/* =========================================================================
 * Internal O(1) Hole Table & Reverse-Edge Pool Helpers
 * ========================================================================= */

static inline void zc_pack_set_next_prev_bytes(ZcPackBuffer *b, uint32_t block_off,
                                               uint32_t block_total) {
    uint32_t next_off = block_off + block_total;
    if (next_off < b->used_bytes) {
        ZcPackRecHdr nh;
        zc_pack_read_hdr(b->data, next_off, &nh);
        nh.prev_bytes = block_total;
        zc_pack_write_hdr(b->data, next_off, &nh);
    } else if (next_off == b->used_bytes) {
        b->tail_block_bytes = block_total;
    }
}

static inline void zc_pack_hole_register(ZcPackBuffer *b, uint32_t hole_off,
                                         uint32_t total_bytes, uint32_t prev_bytes) {
    uint32_t idx = b->hole_count++;
    b->hole_offs[idx] = hole_off;

    ZcPackRecHdr hh;
    hh.slot          = ZC_PACK_HOLE_SLOT;
    hh.total_bytes   = total_bytes;
    hh.prev_bytes    = prev_bytes;
    hh.payload_bytes = idx; /* exact O(1) back-index into hole_offs[] */
    hh.type_tag      = 0u;
    hh.out_degree    = 0u;
    zc_pack_write_hdr(b->data, hole_off, &hh);
    b->hole_bytes += total_bytes;
}

static inline void zc_pack_hole_unregister(ZcPackBuffer *b, uint32_t hole_off) {
    ZcPackRecHdr hh;
    zc_pack_read_hdr(b->data, hole_off, &hh);
    uint32_t idx = hh.payload_bytes;
    uint32_t tot = hh.total_bytes;
    /* Clear hole tag immediately so coalescing never mistakes an unregistered hole */
    hh.slot = ZC_PACK_HANDLE_NULL_VAL;
    zc_pack_write_hdr(b->data, hole_off, &hh);

    uint32_t last_idx = --b->hole_count;
    if (idx != last_idx) {
        uint32_t moved_hole_off = b->hole_offs[last_idx];
        b->hole_offs[idx] = moved_hole_off;
        ZcPackRecHdr mh;
        zc_pack_read_hdr(b->data, moved_hole_off, &mh);
        mh.payload_bytes = idx;
        zc_pack_write_hdr(b->data, moved_hole_off, &mh);
    }
    b->hole_bytes -= tot;
}

/*
 * Coalesce a newly-created or moved registered hole at hole_off with immediate
 * left/right hole neighbors in O(1). Evaporates the hole if it reaches used_bytes.
 * Returns the surviving hole offset, or UINT32_MAX if the hole evaporated.
 */
static inline uint32_t zc_pack_coalesce_hole(ZcPackBuffer *b, uint32_t hole_off) {
    ZcPackRecHdr cur;
    zc_pack_read_hdr(b->data, hole_off, &cur);

    /* Merge with left neighbor if it is a hole */
    if (hole_off > 0u && cur.prev_bytes > 0u) {
        uint32_t left_off = hole_off - cur.prev_bytes;
        ZcPackRecHdr lh;
        zc_pack_read_hdr(b->data, left_off, &lh);
        if (lh.slot == ZC_PACK_HOLE_SLOT) {
            uint32_t add_bytes = cur.total_bytes;
            zc_pack_hole_unregister(b, hole_off);
            /* Reload lh in case swap-remove updated left_off's hole_offs index */
            zc_pack_read_hdr(b->data, left_off, &lh);
            lh.total_bytes += add_bytes;
            b->hole_bytes  += add_bytes;
            zc_pack_write_hdr(b->data, left_off, &lh);
            hole_off = left_off;
            cur = lh;
            b->holes_coalesced += 1u;
        }
    }

    /* Merge with right neighbor if it is a hole */
    uint32_t right_off = hole_off + cur.total_bytes;
    if (right_off < b->used_bytes) {
        ZcPackRecHdr rh;
        zc_pack_read_hdr(b->data, right_off, &rh);
        if (rh.slot == ZC_PACK_HOLE_SLOT) {
            uint32_t add_bytes = rh.total_bytes;
            zc_pack_hole_unregister(b, right_off);
            zc_pack_read_hdr(b->data, hole_off, &cur); /* reload in case swap-remove changed idx */
            cur.total_bytes += add_bytes;
            b->hole_bytes   += add_bytes;
            zc_pack_write_hdr(b->data, hole_off, &cur);
            b->holes_coalesced += 1u;
        }
    }

    /* If hole reaches tail of used buffer, evaporate it completely with 0 copies! */
    if (hole_off + cur.total_bytes == b->used_bytes) {
        uint32_t prev_b = cur.prev_bytes;
        zc_pack_hole_unregister(b, hole_off);
        b->used_bytes       = hole_off;
        b->tail_block_bytes = (hole_off == 0u) ? 0u : prev_b;
        b->holes_evaporated += 1u;
        return UINT32_MAX;
    }

    zc_pack_set_next_prev_bytes(b, hole_off, cur.total_bytes);
    return hole_off;
}

static inline uint32_t zc_pack_rev_alloc(ZcPackBuffer *b, uint32_t src_slot,
                                         uint32_t dst_slot, uint16_t edge_idx) {
    uint32_t id = ZC_PACK_REV_NONE;
    if (b->free_rev_head != ZC_PACK_REV_NONE) {
        id = b->free_rev_head;
        b->free_rev_head = b->rev_links[id].next;
    } else if (b->revs_inited < b->max_edges) {
        id = b->revs_inited++;
    } else {
        return ZC_PACK_REV_NONE;
    }

    ZcPackRevLink *rl = &b->rev_links[id];
    rl->src_slot = src_slot;
    rl->dst_slot = dst_slot;
    rl->edge_idx = edge_idx;
    rl->active   = 1u;
    rl->pad      = 0u;
    rl->prev     = ZC_PACK_REV_NONE;
    rl->next     = b->slots[dst_slot].in_head;

    if (b->slots[dst_slot].in_head != ZC_PACK_REV_NONE) {
        b->rev_links[b->slots[dst_slot].in_head].prev = id;
    }
    b->slots[dst_slot].in_head = id;
    b->slots[dst_slot].in_degree += 1u;
    b->active_edges += 1u;
    return id;
}

static inline void zc_pack_rev_free(ZcPackBuffer *b, uint32_t id) {
    if (id == ZC_PACK_REV_NONE || id >= b->revs_inited) return;
    ZcPackRevLink *rl = &b->rev_links[id];
    if (!rl->active) return;

    uint32_t dst = rl->dst_slot;
    if (rl->prev != ZC_PACK_REV_NONE) {
        b->rev_links[rl->prev].next = rl->next;
    } else {
        b->slots[dst].in_head = rl->next;
    }
    if (rl->next != ZC_PACK_REV_NONE) {
        b->rev_links[rl->next].prev = rl->prev;
    }
    if (b->slots[dst].in_degree > 0u) {
        b->slots[dst].in_degree -= 1u;
    }

    rl->active = 0u;
    rl->prev   = ZC_PACK_REV_NONE;
    rl->next   = b->free_rev_head;
    b->free_rev_head = id;
    if (b->active_edges > 0u) b->active_edges -= 1u;
}

/* Update all outgoing and incoming relative byte offsets for one moved slot: O(deg). */
static inline uint64_t zc_pack_fixup_slot_edges(ZcPackBuffer *b, uint32_t slot) {
    uint64_t updated = 0u;
    ZcPackSlot *sl = &b->slots[slot];
    if (!sl->alive || sl->byte_off < 0) return 0u;
    uint32_t my_off = (uint32_t)sl->byte_off;

    /* 1. Outgoing edges: O(out_degree) */
    for (uint16_t i = 0u; i < sl->out_degree; ++i) {
        ZcPackOutEdge e;
        zc_pack_read_edge(b->data, my_off, i, &e);
        if (!zc_pack_handle_is_null(e.target) && e.target.slot < b->slots_inited &&
            b->slots[e.target.slot].alive) {
            e.rel_off = b->slots[e.target.slot].byte_off - (int32_t)my_off;
            zc_pack_write_edge(b->data, my_off, i, &e);
            updated += 1u;
        }
    }

    /* 2. Incoming edges via flat intrusive reverse-link list: O(in_degree) */
    uint32_t rid = sl->in_head;
    while (rid != ZC_PACK_REV_NONE) {
        const ZcPackRevLink *rl = &b->rev_links[rid];
        uint32_t src_slot = rl->src_slot;
        if (src_slot < b->slots_inited && b->slots[src_slot].alive && b->slots[src_slot].byte_off >= 0) {
            uint32_t src_off = (uint32_t)b->slots[src_slot].byte_off;
            ZcPackOutEdge e;
            zc_pack_read_edge(b->data, src_off, rl->edge_idx, &e);
            e.rel_off = (int32_t)my_off - (int32_t)src_off;
            zc_pack_write_edge(b->data, src_off, rl->edge_idx, &e);
            updated += 1u;
        }
        rid = rl->next;
    }
    return updated;
}

/* =========================================================================
 * Core Bounded O(degree + window) Local Incremental Compaction Step
 * ========================================================================= */

/*
 * Slides ONE registered hole at hole_off rightward across a contiguous run of
 * live records whose total byte span is strictly <= budget_bytes.
 * Updates all moved slots and all incoming/outgoing relative edge offsets in
 * O(sum deg(moved)). Coalesces with any encountered hole or evaporates at tail.
 */
static inline uint64_t zc_pack_slide_hole_bounded(ZcPackBuffer *b, uint32_t hole_off,
                                                  uint32_t budget_bytes,
                                                  uint64_t *out_edges_updated) {
    if (out_edges_updated) *out_edges_updated = 0u;
    if (!b || hole_off >= b->used_bytes || budget_bytes == 0u) return 0u;

    ZcPackRecHdr hh;
    zc_pack_read_hdr(b->data, hole_off, &hh);
    if (hh.slot != ZC_PACK_HOLE_SLOT) return 0u;

    uint32_t hole_sz      = hh.total_bytes;
    uint32_t prev_of_hole = hh.prev_bytes;
    uint32_t hole_idx     = hh.payload_bytes;
    uint32_t run_start    = hole_off + hole_sz;
    if (run_start >= b->used_bytes) {
        (void)zc_pack_coalesce_hole(b, hole_off);
        return 0u;
    }

    /* Measure maximal contiguous live run within hard byte budget */
    uint32_t run_bytes      = 0u;
    uint32_t run_count      = 0u;
    uint32_t last_rec_bytes = 0u;
    while (run_start + run_bytes < b->used_bytes) {
        ZcPackRecHdr rh;
        zc_pack_read_hdr(b->data, run_start + run_bytes, &rh);
        if (rh.slot == ZC_PACK_HOLE_SLOT) break;
        if (run_bytes + rh.total_bytes > budget_bytes) break;
        run_bytes     += rh.total_bytes;
        last_rec_bytes = rh.total_bytes;
        run_count     += 1u;
    }
    if (run_bytes == 0u) return 0u;

    /* Single bounded local memmove: strictly <= budget_bytes! */
    memmove(b->data + hole_off, b->data + run_start, (size_t)run_bytes);
    b->compact_steps += 1u;
    if ((uint64_t)run_bytes > b->max_compact_step_bytes) {
        b->max_compact_step_bytes = (uint64_t)run_bytes;
    }

    /* Pass 1: update prev_bytes of first moved record + all slot offsets in run */
    uint32_t cur_off = hole_off;
    for (uint32_t i = 0u; i < run_count; ++i) {
        ZcPackRecHdr rh;
        zc_pack_read_hdr(b->data, cur_off, &rh);
        if (i == 0u) {
            rh.prev_bytes = prev_of_hole;
            zc_pack_write_hdr(b->data, cur_off, &rh);
        }
        b->slots[rh.slot].byte_off = (int32_t)cur_off;
        cur_off += rh.total_bytes;
    }

    /* Pass 2: update all outgoing & incoming relative offsets (handles intra-run edges!) */
    uint64_t edges_upd = 0u;
    cur_off = hole_off;
    for (uint32_t i = 0u; i < run_count; ++i) {
        ZcPackRecHdr rh;
        zc_pack_read_hdr(b->data, cur_off, &rh);
        edges_upd += zc_pack_fixup_slot_edges(b, rh.slot);
        cur_off += rh.total_bytes;
    }

    /* Re-stamp moved hole right after the shifted run and coalesce / evaporate */
    uint32_t new_hole_off = hole_off + run_bytes;
    b->hole_offs[hole_idx] = new_hole_off;

    ZcPackRecHdr new_hh;
    new_hh.slot          = ZC_PACK_HOLE_SLOT;
    new_hh.total_bytes   = hole_sz;
    new_hh.prev_bytes    = last_rec_bytes;
    new_hh.payload_bytes = hole_idx;
    new_hh.type_tag      = 0u;
    new_hh.out_degree    = 0u;
    zc_pack_write_hdr(b->data, new_hole_off, &new_hh);
    zc_pack_set_next_prev_bytes(b, new_hole_off, hole_sz);
    (void)zc_pack_coalesce_hole(b, new_hole_off);

    if (out_edges_updated) *out_edges_updated = edges_upd;
    return (uint64_t)run_bytes;
}

/* Public deterministic incremental compaction step (strictly bounded by budget_bytes). */
static inline uint64_t zc_pack_compact_step(ZcPackBuffer *b, uint32_t budget_bytes) {
    if (!b || b->hole_count == 0u) return 0u;
    if (budget_bytes == 0u) budget_bytes = b->window_bytes;

    uint32_t idx = b->hole_cursor % b->hole_count;
    b->hole_cursor = idx + 1u;
    uint32_t hole_off = b->hole_offs[idx];

    uint64_t edges_upd = 0u;
    uint64_t moved = zc_pack_slide_hole_bounded(b, hole_off, budget_bytes, &edges_upd);
    b->last_op_memmove_bytes = moved;
    b->total_memmove_bytes  += moved;
    b->last_op_edges_updated = edges_upd;
    b->total_edges_updated  += edges_upd;
    if (moved > b->max_op_memmove_bytes) b->max_op_memmove_bytes = moved;
    return moved;
}

/* =========================================================================
 * Internal Space Allocation (O(1)-Bounded Hole Reuse or Tail Append)
 * ========================================================================= */

static inline bool zc_pack_alloc_space(ZcPackBuffer *b, uint32_t needed_bytes,
                                       uint32_t *out_off, uint32_t *out_actual_bytes,
                                       uint32_t *out_prev_bytes) {
    /* 1. Probe up to hole_probe_limit tracked holes for O(1)-bounded reuse */
    uint32_t probes = (b->hole_count < b->hole_probe_limit)
                    ? b->hole_count : b->hole_probe_limit;
    for (uint32_t p = 0u; p < probes; ++p) {
        uint32_t idx = (b->hole_cursor + p) % b->hole_count;
        uint32_t hoff = b->hole_offs[idx];
        ZcPackRecHdr hh;
        zc_pack_read_hdr(b->data, hoff, &hh);
        if (hh.slot == ZC_PACK_HOLE_SLOT && hh.total_bytes >= needed_bytes) {
            uint32_t h_total = hh.total_bytes;
            uint32_t h_prev  = hh.prev_bytes;
            zc_pack_hole_unregister(b, hoff);
            b->holes_reused += 1u;

            uint32_t rem = h_total - needed_bytes;
            if (rem >= (uint32_t)sizeof(ZcPackRecHdr)) {
                uint32_t rem_off = hoff + needed_bytes;
                zc_pack_hole_register(b, rem_off, rem, needed_bytes);
                (void)zc_pack_coalesce_hole(b, rem_off);
                *out_actual_bytes = needed_bytes;
            } else {
                /* Absorb tiny 8/16-byte sliver cleanly into the allocated record */
                *out_actual_bytes = h_total;
                zc_pack_set_next_prev_bytes(b, hoff, h_total);
            }
            *out_off        = hoff;
            *out_prev_bytes = h_prev;
            return true;
        }
    }

    /* 2. Append at tail of flat buffer if space permits */
    if (needed_bytes <= b->capacity_bytes - b->used_bytes) {
        *out_off          = b->used_bytes;
        *out_actual_bytes = needed_bytes;
        *out_prev_bytes   = (b->used_bytes == 0u) ? 0u : b->tail_block_bytes;
        b->used_bytes    += needed_bytes;
        b->tail_block_bytes = needed_bytes;
        return true;
    }
    return false;
}

/* =========================================================================
 * Public Variable-Size Packed Graph / Record Operations
 * ========================================================================= */

static inline ZcPackHandle zc_pack_insert(ZcPackBuffer *b, uint16_t type_tag,
                                          const void *payload, uint32_t payload_bytes,
                                          const ZcPackHandle *out_targets,
                                          const uint32_t *out_edge_tags,
                                          uint16_t out_degree) {
    if (!b || !b->data || !b->slots ||
        (b->free_slot_head == ZC_PACK_HANDLE_NULL_VAL && b->slots_inited >= b->max_slots)) {
        return zc_pack_handle_null();
    }
    if (out_degree > 0u && !out_targets) return zc_pack_handle_null();
    if ((uint32_t)out_degree > b->max_edges - b->active_edges) return zc_pack_handle_null();

    /* Validate targets before mutating state */
    for (uint16_t i = 0u; i < out_degree; ++i) {
        if (!zc_pack_handle_is_null(out_targets[i])) {
            if (out_targets[i].slot >= b->slots_inited || !b->slots[out_targets[i].slot].alive) {
                return zc_pack_handle_null();
            }
        }
    }

    uint32_t needed = zc_pack_min_block_bytes(out_degree, payload_bytes);
    uint32_t off = 0u, actual_bytes = 0u, prev_bytes = 0u;
    if (!zc_pack_alloc_space(b, needed, &off, &actual_bytes, &prev_bytes)) {
        return zc_pack_handle_null();
    }

    uint32_t slot;
    if (b->free_slot_head != ZC_PACK_HANDLE_NULL_VAL) {
        slot = b->free_slot_head;
        b->free_slot_head = b->slots[slot].next_free;
    } else {
        slot = b->slots_inited++;
    }

    ZcPackSlot *sl = &b->slots[slot];
    sl->byte_off      = (int32_t)off;
    sl->total_bytes   = actual_bytes;
    sl->payload_bytes = payload_bytes;
    sl->type_tag      = type_tag;
    sl->out_degree    = out_degree;
    sl->in_head       = ZC_PACK_REV_NONE;
    sl->in_degree     = 0u;
    sl->next_free     = ZC_PACK_HANDLE_NULL_VAL;
    sl->alive         = 1u;

    ZcPackRecHdr hdr;
    hdr.slot          = slot;
    hdr.total_bytes   = actual_bytes;
    hdr.prev_bytes    = prev_bytes;
    hdr.payload_bytes = payload_bytes;
    hdr.type_tag      = type_tag;
    hdr.out_degree    = out_degree;
    zc_pack_write_hdr(b->data, off, &hdr);

    /* Write inline outgoing edges with exact signed relative offsets */
    uint64_t edges_upd = 0u;
    for (uint16_t i = 0u; i < out_degree; ++i) {
        ZcPackOutEdge e;
        e.target   = out_targets[i];
        e.edge_tag = out_edge_tags ? out_edge_tags[i] : 0u;
        if (!zc_pack_handle_is_null(e.target)) {
            e.rel_off     = b->slots[e.target.slot].byte_off - (int32_t)off;
            e.rev_link_id = zc_pack_rev_alloc(b, slot, e.target.slot, i);
            edges_upd    += 1u;
        } else {
            e.rel_off     = 0;
            e.rev_link_id = ZC_PACK_REV_NONE;
        }
        zc_pack_write_edge(b->data, off, i, &e);
    }

    /* Write variable-size payload + zero padding strictly via memcpy/memset */
    uint32_t p_off = zc_pack_payload_off(off, out_degree);
    if (payload_bytes > 0u && payload) {
        memcpy(b->data + p_off, payload, (size_t)payload_bytes);
    } else if (payload_bytes > 0u) {
        memset(b->data + p_off, 0, (size_t)payload_bytes);
    }
    uint32_t pad_start = p_off + payload_bytes;
    uint32_t rec_end   = off + actual_bytes;
    if (pad_start < rec_end) {
        memset(b->data + pad_start, 0, (size_t)(rec_end - pad_start));
    }

    b->live_bytes            += actual_bytes;
    b->active_records        += 1u;
    b->last_op_memmove_bytes  = 0u;
    b->last_op_edges_updated  = edges_upd;
    b->total_edges_updated   += edges_upd;

    ZcPackHandle h;
    h.slot = slot;
    return h;
}

/*
 * Delete a variable-size element by opaque handle and perform ONE strictly
 * bounded O(degree + window) local incremental compaction step.
 */
static inline bool zc_pack_delete(ZcPackBuffer *b, ZcPackHandle h) {
    if (!b || !b->slots || h.slot >= b->slots_inited || !b->slots[h.slot].alive) return false;

    ZcPackSlot *sl = &b->slots[h.slot];
    uint32_t off   = (uint32_t)sl->byte_off;
    uint32_t tot   = sl->total_bytes;

    ZcPackRecHdr hdr;
    zc_pack_read_hdr(b->data, off, &hdr);

    uint64_t edges_upd = 0u;

    /* 1. Unlink outgoing edges from target reverse lists: O(out_degree) */
    for (uint16_t i = 0u; i < sl->out_degree; ++i) {
        ZcPackOutEdge e;
        zc_pack_read_edge(b->data, off, i, &e);
        if (e.rev_link_id != ZC_PACK_REV_NONE) {
            zc_pack_rev_free(b, e.rev_link_id);
            edges_upd += 1u;
        }
    }

    /* 2. Nullify incoming edges pointing to h so zero dangling refs exist: O(in_degree) */
    while (sl->in_head != ZC_PACK_REV_NONE) {
        uint32_t rid = sl->in_head;
        uint32_t src_slot = b->rev_links[rid].src_slot;
        uint16_t eidx     = b->rev_links[rid].edge_idx;
        if (src_slot < b->slots_inited && b->slots[src_slot].alive && b->slots[src_slot].byte_off >= 0) {
            uint32_t src_off = (uint32_t)b->slots[src_slot].byte_off;
            ZcPackOutEdge e;
            zc_pack_read_edge(b->data, src_off, eidx, &e);
            e.target      = zc_pack_handle_null();
            e.rel_off     = 0;
            e.rev_link_id = ZC_PACK_REV_NONE;
            zc_pack_write_edge(b->data, src_off, eidx, &e);
            edges_upd += 1u;
        }
        zc_pack_rev_free(b, rid);
    }

    /* 3. Free handle slot */
    sl->alive         = 0u;
    sl->byte_off      = -1;
    sl->total_bytes   = 0u;
    sl->payload_bytes = 0u;
    sl->out_degree    = 0u;
    sl->next_free     = b->free_slot_head;
    b->free_slot_head = h.slot;
    b->live_bytes    -= tot;
    b->active_records -= 1u;

    /* 4. Turn record into hole, coalesce O(1), and slide <= window_bytes! */
    zc_pack_hole_register(b, off, tot, hdr.prev_bytes);
    uint32_t h_off = zc_pack_coalesce_hole(b, off);

    uint64_t moved = 0u;
    uint64_t comp_edges = 0u;
    if (h_off != UINT32_MAX) {
        moved = zc_pack_slide_hole_bounded(b, h_off, b->window_bytes, &comp_edges);
    }

    b->last_op_memmove_bytes = moved;
    b->total_memmove_bytes  += moved;
    if (moved > b->max_op_memmove_bytes) b->max_op_memmove_bytes = moved;
    b->last_op_edges_updated = edges_upd + comp_edges;
    b->total_edges_updated  += edges_upd + comp_edges;
    return true;
}

/*
 * Resize a variable-size record's payload (shrink or grow) preserving its
 * opaque handle, all incoming/outgoing edges, and prefix payload bytes.
 * Strictly bounded pause: memmove <= old_record_bytes + window_bytes.
 */
static inline bool zc_pack_resize(ZcPackBuffer *b, ZcPackHandle h,
                                  const void *new_payload, uint32_t new_payload_bytes) {
    if (!b || !b->slots || h.slot >= b->slots_inited || !b->slots[h.slot].alive) return false;

    ZcPackSlot *sl = &b->slots[h.slot];
    uint32_t old_off   = (uint32_t)sl->byte_off;
    uint32_t old_tot   = sl->total_bytes;
    uint32_t old_plen  = sl->payload_bytes;
    uint16_t out_deg   = sl->out_degree;
    uint32_t new_min   = zc_pack_min_block_bytes(out_deg, new_payload_bytes);

    ZcPackRecHdr hdr;
    zc_pack_read_hdr(b->data, old_off, &hdr);

    uint64_t moved     = 0u;
    uint64_t edges_upd = 0u;

    /* Case 1: Fits inside current block (shrink or absorb slack) */
    if (new_min <= old_tot) {
        uint32_t p_off = zc_pack_payload_off(old_off, out_deg);
        if (new_payload && new_payload_bytes > 0u) {
            memcpy(b->data + p_off, new_payload, (size_t)new_payload_bytes);
        } else if (new_payload_bytes > old_plen) {
            memset(b->data + p_off + old_plen, 0, (size_t)(new_payload_bytes - old_plen));
        }

        uint32_t slack = old_tot - new_min;
        if (slack >= (uint32_t)sizeof(ZcPackRecHdr)) {
            hdr.total_bytes   = new_min;
            hdr.payload_bytes = new_payload_bytes;
            zc_pack_write_hdr(b->data, old_off, &hdr);
            sl->total_bytes   = new_min;
            sl->payload_bytes = new_payload_bytes;
            b->live_bytes    -= slack;

            uint32_t split_hole = old_off + new_min;
            zc_pack_hole_register(b, split_hole, slack, new_min);
            uint32_t h_off = zc_pack_coalesce_hole(b, split_hole);
            if (h_off != UINT32_MAX) {
                moved = zc_pack_slide_hole_bounded(b, h_off, b->window_bytes, &edges_upd);
            }
        } else {
            hdr.payload_bytes = new_payload_bytes;
            zc_pack_write_hdr(b->data, old_off, &hdr);
            sl->payload_bytes = new_payload_bytes;
        }
        b->last_op_memmove_bytes = moved;
        b->total_memmove_bytes  += moved;
        if (moved > b->max_op_memmove_bytes) b->max_op_memmove_bytes = moved;
        b->last_op_edges_updated = edges_upd;
        b->total_edges_updated  += edges_upd;
        return true;
    }

    uint32_t delta = new_min - old_tot;

    /* Case 2a: Record is at tail -> expand in-place with ZERO bytes moved! */
    if (old_off + old_tot == b->used_bytes && new_min <= b->capacity_bytes - old_off) {
        hdr.total_bytes   = new_min;
        hdr.payload_bytes = new_payload_bytes;
        zc_pack_write_hdr(b->data, old_off, &hdr);
        uint32_t p_off = zc_pack_payload_off(old_off, out_deg);
        if (new_payload && new_payload_bytes > 0u) {
            memcpy(b->data + p_off, new_payload, (size_t)new_payload_bytes);
        } else if (new_payload_bytes > old_plen) {
            memset(b->data + p_off + old_plen, 0, (size_t)(new_payload_bytes - old_plen));
        }
        uint32_t pad_start = p_off + new_payload_bytes;
        uint32_t rec_end   = old_off + new_min;
        if (pad_start < rec_end) {
            memset(b->data + pad_start, 0, (size_t)(rec_end - pad_start));
        }
        sl->total_bytes     = new_min;
        sl->payload_bytes   = new_payload_bytes;
        b->used_bytes       = old_off + new_min;
        b->tail_block_bytes = new_min;
        b->live_bytes      += delta;
        b->last_op_memmove_bytes = 0u;
        b->last_op_edges_updated = 0u;
        return true;
    }

    /* Case 2b: Immediately followed by a large-enough hole -> expand in-place (0 copies!) */
    uint32_t right_off = old_off + old_tot;
    if (right_off < b->used_bytes) {
        ZcPackRecHdr rh;
        zc_pack_read_hdr(b->data, right_off, &rh);
        if (rh.slot == ZC_PACK_HOLE_SLOT && rh.total_bytes >= delta) {
            uint32_t rh_tot = rh.total_bytes;
            zc_pack_hole_unregister(b, right_off);
            b->holes_reused += 1u;

            uint32_t rem = rh_tot - delta;
            uint32_t final_tot = (rem >= (uint32_t)sizeof(ZcPackRecHdr))
                               ? new_min : (old_tot + rh_tot);
            hdr.total_bytes   = final_tot;
            hdr.payload_bytes = new_payload_bytes;
            zc_pack_write_hdr(b->data, old_off, &hdr);

            uint32_t p_off = zc_pack_payload_off(old_off, out_deg);
            if (new_payload && new_payload_bytes > 0u) {
                memcpy(b->data + p_off, new_payload, (size_t)new_payload_bytes);
            } else if (new_payload_bytes > old_plen) {
                memset(b->data + p_off + old_plen, 0, (size_t)(new_payload_bytes - old_plen));
            }
            uint32_t pad_start = p_off + new_payload_bytes;
            uint32_t rec_end   = old_off + final_tot;
            if (pad_start < rec_end) {
                memset(b->data + pad_start, 0, (size_t)(rec_end - pad_start));
            }

            if (rem >= (uint32_t)sizeof(ZcPackRecHdr)) {
                uint32_t rem_off = old_off + final_tot;
                zc_pack_hole_register(b, rem_off, rem, final_tot);
                (void)zc_pack_coalesce_hole(b, rem_off);
            } else {
                zc_pack_set_next_prev_bytes(b, old_off, final_tot);
            }
            b->live_bytes    += (final_tot - old_tot);
            sl->total_bytes   = final_tot;
            sl->payload_bytes = new_payload_bytes;
            b->last_op_memmove_bytes = 0u;
            b->last_op_edges_updated = 0u;
            return true;
        }
    }

    /* Case 2c: Immediately preceded by a large-enough hole -> slide ONLY record h left! */
    if (old_off > 0u && hdr.prev_bytes > 0u) {
        uint32_t left_off = old_off - hdr.prev_bytes;
        ZcPackRecHdr lh;
        zc_pack_read_hdr(b->data, left_off, &lh);
        if (lh.slot == ZC_PACK_HOLE_SLOT && lh.total_bytes >= delta) {
            uint32_t lh_tot  = lh.total_bytes;
            uint32_t lh_prev = lh.prev_bytes;
            zc_pack_hole_unregister(b, left_off);
            b->holes_reused += 1u;

            uint32_t combined = lh_tot + old_tot;
            uint32_t rem = combined - new_min;
            uint32_t final_tot = (rem >= (uint32_t)sizeof(ZcPackRecHdr)) ? new_min : combined;

            memmove(b->data + left_off, b->data + old_off, (size_t)old_tot);
            moved = (uint64_t)old_tot;

            hdr.total_bytes   = final_tot;
            hdr.prev_bytes    = lh_prev;
            hdr.payload_bytes = new_payload_bytes;
            zc_pack_write_hdr(b->data, left_off, &hdr);

            uint32_t p_off = zc_pack_payload_off(left_off, out_deg);
            if (new_payload && new_payload_bytes > 0u) {
                memcpy(b->data + p_off, new_payload, (size_t)new_payload_bytes);
            } else if (new_payload_bytes > old_plen) {
                memset(b->data + p_off + old_plen, 0, (size_t)(new_payload_bytes - old_plen));
            }
            uint32_t pad_start = p_off + new_payload_bytes;
            uint32_t rec_end   = left_off + final_tot;
            if (pad_start < rec_end) {
                memset(b->data + pad_start, 0, (size_t)(rec_end - pad_start));
            }

            sl->byte_off      = (int32_t)left_off;
            sl->total_bytes   = final_tot;
            sl->payload_bytes = new_payload_bytes;
            b->live_bytes    += (final_tot - old_tot);
            edges_upd         = zc_pack_fixup_slot_edges(b, h.slot);

            if (rem >= (uint32_t)sizeof(ZcPackRecHdr)) {
                uint32_t rem_off = left_off + final_tot;
                zc_pack_hole_register(b, rem_off, rem, final_tot);
                (void)zc_pack_coalesce_hole(b, rem_off);
            } else {
                zc_pack_set_next_prev_bytes(b, left_off, final_tot);
            }
            b->last_op_memmove_bytes = moved;
            b->total_memmove_bytes  += moved;
            if (moved > b->max_op_memmove_bytes) b->max_op_memmove_bytes = moved;
            b->last_op_edges_updated = edges_upd;
            b->total_edges_updated  += edges_upd;
            return true;
        }
    }

    /* Case 2d: Relocate ONLY record h + run 1 bounded local compaction step on old spot */
    uint32_t dst_off = 0u, actual_bytes = 0u, dst_prev = 0u;
    if (!zc_pack_alloc_space(b, new_min, &dst_off, &actual_bytes, &dst_prev)) {
        return false;
    }

    /* Copy existing header + inline edges + preserved payload prefix (<= old_tot bytes) */
    uint32_t prefix_bytes = (uint32_t)sizeof(ZcPackRecHdr)
                          + (uint32_t)out_deg * (uint32_t)sizeof(ZcPackOutEdge)
                          + old_plen;
    memcpy(b->data + dst_off, b->data + old_off, (size_t)prefix_bytes);
    moved = (uint64_t)prefix_bytes;

    ZcPackRecHdr new_hdr = hdr;
    new_hdr.total_bytes   = actual_bytes;
    new_hdr.prev_bytes    = dst_prev;
    new_hdr.payload_bytes = new_payload_bytes;
    zc_pack_write_hdr(b->data, dst_off, &new_hdr);

    uint32_t dst_p_off = zc_pack_payload_off(dst_off, out_deg);
    if (new_payload && new_payload_bytes > 0u) {
        memcpy(b->data + dst_p_off, new_payload, (size_t)new_payload_bytes);
    } else if (new_payload_bytes > old_plen) {
        memset(b->data + dst_p_off + old_plen, 0, (size_t)(new_payload_bytes - old_plen));
    }
    if (dst_p_off + new_payload_bytes < dst_off + actual_bytes) {
        memset(b->data + dst_p_off + new_payload_bytes, 0,
               (size_t)((dst_off + actual_bytes) - (dst_p_off + new_payload_bytes)));
    }

    sl->byte_off      = (int32_t)dst_off;
    sl->total_bytes   = actual_bytes;
    sl->payload_bytes = new_payload_bytes;
    b->live_bytes     = b->live_bytes - old_tot + actual_bytes;
    edges_upd         = zc_pack_fixup_slot_edges(b, h.slot);

    /* Reload old_off prev_bytes in case alloc_space modified adjacent hole before old_off */
    ZcPackRecHdr old_hdr_now;
    zc_pack_read_hdr(b->data, old_off, &old_hdr_now);
    zc_pack_hole_register(b, old_off, old_tot, old_hdr_now.prev_bytes);
    uint32_t h_off = zc_pack_coalesce_hole(b, old_off);

    uint64_t comp_edges = 0u;
    if (h_off != UINT32_MAX) {
        moved += zc_pack_slide_hole_bounded(b, h_off, b->window_bytes, &comp_edges);
    }

    b->last_op_memmove_bytes = moved;
    b->total_memmove_bytes  += moved;
    if (moved > b->max_op_memmove_bytes) b->max_op_memmove_bytes = moved;
    b->last_op_edges_updated = edges_upd + comp_edges;
    b->total_edges_updated  += edges_upd + comp_edges;
    return true;
}

/* =========================================================================
 * Strict-Aliasing-Safe Readers, Relative-Offset Traversal & Invariant Audit
 * ========================================================================= */

static inline bool zc_pack_is_alive(const ZcPackBuffer *b, ZcPackHandle h) {
    return b && b->slots && h.slot < b->slots_inited && b->slots[h.slot].alive != 0u;
}

static inline bool zc_pack_read_payload(const ZcPackBuffer *b, ZcPackHandle h,
                                        void *out_buf, uint32_t out_cap,
                                        uint32_t *out_len, uint16_t *out_tag) {
    if (!zc_pack_is_alive(b, h)) return false;
    const ZcPackSlot *sl = &b->slots[h.slot];
    if (out_len) *out_len = sl->payload_bytes;
    if (out_tag) *out_tag = sl->type_tag;
    if (out_buf && sl->payload_bytes > 0u) {
        if (out_cap < sl->payload_bytes) return false;
        uint32_t p_off = zc_pack_payload_off((uint32_t)sl->byte_off, sl->out_degree);
        memcpy(out_buf, b->data + p_off, (size_t)sl->payload_bytes);
    }
    return true;
}

/*
 * Traverse edge_idx from handle h using ONLY the inline signed relative offset
 * (no slot table lookup for the destination!) and confirm target header match.
 */
static inline ZcPackHandle zc_pack_follow_edge_rel(const ZcPackBuffer *b, ZcPackHandle h,
                                                   uint16_t edge_idx, int32_t *out_rel_off) {
    if (!zc_pack_is_alive(b, h)) return zc_pack_handle_null();
    const ZcPackSlot *sl = &b->slots[h.slot];
    if (edge_idx >= sl->out_degree) return zc_pack_handle_null();

    uint32_t src_off = (uint32_t)sl->byte_off;
    ZcPackOutEdge e;
    zc_pack_read_edge(b->data, src_off, edge_idx, &e);
    if (out_rel_off) *out_rel_off = e.rel_off;
    if (zc_pack_handle_is_null(e.target)) return zc_pack_handle_null();

    int64_t dst_off = (int64_t)src_off + (int64_t)e.rel_off;
    if (dst_off < 0 || (uint64_t)dst_off >= (uint64_t)b->used_bytes) {
        return zc_pack_handle_null();
    }
    ZcPackRecHdr dst_hdr;
    zc_pack_read_hdr(b->data, (uint32_t)dst_off, &dst_hdr);
    ZcPackHandle resolved;
    resolved.slot = dst_hdr.slot;
    return resolved;
}

static inline ZcPackStats zc_pack_stats(const ZcPackBuffer *b) {
    ZcPackStats st;
    memset(&st, 0, sizeof(st));
    if (!b) return st;
    st.capacity_bytes         = b->capacity_bytes;
    st.used_bytes             = b->used_bytes;
    st.live_bytes             = b->live_bytes;
    st.hole_bytes             = b->hole_bytes;
    st.active_records         = b->active_records;
    st.active_holes           = b->hole_count;
    st.active_edges           = b->active_edges;
    st.window_bytes           = b->window_bytes;
    st.last_op_memmove_bytes  = b->last_op_memmove_bytes;
    st.max_op_memmove_bytes   = b->max_op_memmove_bytes;
    st.max_compact_step_bytes = b->max_compact_step_bytes;
    st.total_memmove_bytes    = b->total_memmove_bytes;
    st.last_op_edges_updated  = b->last_op_edges_updated;
    st.total_edges_updated    = b->total_edges_updated;
    st.holes_coalesced        = b->holes_coalesced;
    st.holes_evaporated       = b->holes_evaporated;
    st.holes_reused           = b->holes_reused;
    st.compact_steps          = b->compact_steps;
    return st;
}

/*
 * Exhaustive structural & pointer-free invariant verifier (used in tests/audits):
 * Verifies block contiguity, prev_bytes doubly-linked chain, no adjacent holes,
 * exact hole_offs[] bijection, slot offsets, reverse-link parity, and exact
 * rel_off == dst_off - src_off for 100% of edges.
 */
static inline bool zc_pack_verify_invariants(const ZcPackBuffer *b) {
    if (!b || !b->data || !b->slots || !b->rev_links || !b->hole_offs) return false;
    if (b->slots_inited > b->max_slots || b->revs_inited > b->max_edges) return false;
    if (b->used_bytes > b->capacity_bytes) return false;
    if (b->live_bytes + b->hole_bytes != b->used_bytes) return false;

    uint32_t off = 0u, prev_sz = 0u;
    uint32_t seen_live = 0u, seen_holes = 0u;
    uint32_t seen_live_bytes = 0u, seen_hole_bytes = 0u;
    uint32_t seen_edges = 0u;
    bool prev_was_hole = false;

    while (off < b->used_bytes) {
        ZcPackRecHdr hdr;
        zc_pack_read_hdr(b->data, off, &hdr);
        if (hdr.total_bytes < (uint32_t)sizeof(ZcPackRecHdr)) return false;
        if ((hdr.total_bytes % ZC_PACK_ALIGN) != 0u) return false;
        if (hdr.prev_bytes != prev_sz) return false;
        if (off + hdr.total_bytes > b->used_bytes) return false;

        if (hdr.slot == ZC_PACK_HOLE_SLOT) {
            if (prev_was_hole) return false; /* adjacent holes must always coalesce */
            if (hdr.payload_bytes >= b->hole_count) return false;
            if (b->hole_offs[hdr.payload_bytes] != off) return false;
            seen_holes += 1u;
            seen_hole_bytes += hdr.total_bytes;
            prev_was_hole = true;
        } else {
            if (hdr.slot >= b->slots_inited) return false;
            const ZcPackSlot *sl = &b->slots[hdr.slot];
            if (!sl->alive) return false;
            if (sl->byte_off != (int32_t)off) return false;
            if (sl->total_bytes != hdr.total_bytes) return false;
            if (sl->payload_bytes != hdr.payload_bytes) return false;
            if (sl->out_degree != hdr.out_degree) return false;

            for (uint16_t i = 0u; i < hdr.out_degree; ++i) {
                ZcPackOutEdge e;
                zc_pack_read_edge(b->data, off, i, &e);
                if (!zc_pack_handle_is_null(e.target)) {
                    if (e.target.slot >= b->slots_inited || !b->slots[e.target.slot].alive) {
                        return false;
                    }
                    int32_t expected_rel = b->slots[e.target.slot].byte_off - (int32_t)off;
                    if (e.rel_off != expected_rel) return false;
                    if (e.rev_link_id >= b->revs_inited || !b->rev_links[e.rev_link_id].active) {
                        return false;
                    }
                    if (b->rev_links[e.rev_link_id].src_slot != hdr.slot ||
                        b->rev_links[e.rev_link_id].dst_slot != e.target.slot ||
                        b->rev_links[e.rev_link_id].edge_idx != i) {
                        return false;
                    }
                    seen_edges += 1u;
                }
            }
            seen_live += 1u;
            seen_live_bytes += hdr.total_bytes;
            prev_was_hole = false;
        }

        prev_sz = hdr.total_bytes;
        off += hdr.total_bytes;
    }

    if (off != b->used_bytes) return false;
    if (b->used_bytes > 0u && b->tail_block_bytes != prev_sz) return false;
    if (seen_live != b->active_records) return false;
    if (seen_holes != b->hole_count) return false;
    if (seen_live_bytes != b->live_bytes) return false;
    if (seen_hole_bytes != b->hole_bytes) return false;
    if (seen_edges != b->active_edges) return false;

    /* Verify every active reverse link points back to a live edge */
    uint32_t rev_total = 0u;
    for (uint32_t s = 0u; s < b->slots_inited; ++s) {
        if (!b->slots[s].alive) {
            if (b->slots[s].in_head != ZC_PACK_REV_NONE || b->slots[s].in_degree != 0u) {
                return false;
            }
            continue;
        }
        uint32_t cnt = 0u;
        uint32_t rid = b->slots[s].in_head;
        uint32_t prev_rid = ZC_PACK_REV_NONE;
        while (rid != ZC_PACK_REV_NONE) {
            if (rid >= b->revs_inited || !b->rev_links[rid].active) return false;
            if (b->rev_links[rid].dst_slot != s) return false;
            if (b->rev_links[rid].prev != prev_rid) return false;
            prev_rid = rid;
            rid = b->rev_links[rid].next;
            cnt += 1u;
        }
        if (cnt != b->slots[s].in_degree) return false;
        rev_total += cnt;
    }
    return rev_total == b->active_edges;
}

#ifdef __cplusplus
}
#endif

#endif /* ZCVID_PACKED_COMPACT_H */
