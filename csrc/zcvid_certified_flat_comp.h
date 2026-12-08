/*
 * zcvid_certified_flat_comp.h - Brique 5: Certified Compilation
 *                               Layout -> Flat Byte-Array Machine
 *                               (CompCert-Style Forward Simulation ABI,
 *                                Alignment, Zero Stack Overflow, Zero UAF &
 *                                Strict-Aliasing Safety)
 *                               (Strict Header-Only ISO C11, Zero Heap)
 *
 * Byte-for-byte ABI mirror of `lean4/ZcvidCertifiedFlatComp.lean`:
 *   - Alignment:         8 bytes (`ZC_FC_ALIGN`)
 *   - Frame Header:     16 bytes (`[prev_sp:u32, rid:u32, magic:u32=0x5A434635, 0:u32]`)
 *   - Tree Node:        24 bytes (`[tag:u32, left_rel:i32, right_rel:i32, flags:u32, val:i64]`)
 *   - Graph Node:       24 bytes (`[left_rel:i32, right_rel:i32, flags:u32, reserved:u32, val:i64]`)
 *   - Closure Record:   24 bytes (`[tag:u32, c0_rel:i32, c1_rel:i32, reserved:u32, imm:i64]`)
 *   - Null Rel-Offset:  `INT32_MIN` (`-2^31`, zero collision even on self-loops `rel = 0`)
 *
 * Safety invariants:
 *   - Zero `malloc` / `calloc` / `realloc` / `free`.
 *   - Zero C recursion anywhere in this header (100% iterative state machines).
 *   - Strict-aliasing safe: byte-level little-endian `memcpy` / `memmove` only;
 *     never casts raw pointers inside `uint8_t[]`.
 *   - Zero raw `T*` pointers stored inside packed buffers (only `int32_t` relative
 *     byte offsets and `uint32_t` indices -> 100% `memmove`-relocatable with 0 fixup).
 *   - Explicit runtime ghost shadow verifier (`ZcFcShadowMeta`) enforcing all four
 *     properties of Lean 4 `checkSafeAccess`: alignment, bounds/no-stack-overflow,
 *     live LIFO region (no use-after-free), and strict-aliasing (`EffTag` + exact span).
 *   - Overflow-checked arithmetic, `-std=c11 -O3 -Wall -Wextra -Werror -Wpedantic`,
 *     UBSan & ASan clean.
 */

#ifndef ZCVID_CERTIFIED_FLAT_COMP_H
#define ZCVID_CERTIFIED_FLAT_COMP_H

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
 * 0. ABI Constants, Status Codes & Checked Arithmetic
 * ========================================================================= */

#define ZC_FC_ALIGN            8u
#define ZC_FC_FRAME_HDR_BYTES  16u
#define ZC_FC_TREE_NODE_BYTES  24u
#define ZC_FC_GRAPH_NODE_BYTES 24u
#define ZC_FC_CLO_REC_BYTES    24u

#define ZC_FC_FRAME_MAGIC      0x5A434635u /* "ZCF5" */
#define ZC_FC_REL_NULL         INT32_MIN   /* -2^31 */
#define ZC_FC_NONE             UINT32_MAX

#define ZC_FC_MAX_FLAT_CAP     (1u << 30)  /* 2^30 bytes */
#define ZC_FC_MAX_GRAPH_NODES  (1u << 24)  /* 2^24 nodes */

#define ZC_FC_MAX_FRAMES       64u
#define ZC_FC_MAX_REGS         32u
#define ZC_FC_MAX_SLOTS        32u
#define ZC_FC_MAX_WORK         2048u
#define ZC_FC_MAX_PROG_NODES   256u
#define ZC_FC_MAX_CODE         512u

typedef enum {
    ZC_FC_OK                  = 0,
    ZC_FC_ERR_INVALID_ARG     = 1,
    ZC_FC_ERR_OVERFLOW        = 2,
    ZC_FC_ERR_STACK_OVERFLOW  = 3,
    ZC_FC_ERR_MISALIGNED      = 4,
    ZC_FC_ERR_UAF             = 5,
    ZC_FC_ERR_STRICT_ALIAS    = 6,
    ZC_FC_ERR_REGION_ESCAPE   = 7,
    ZC_FC_ERR_SLOT_IN_USE     = 8,
    ZC_FC_ERR_UNBOUND_SLOT    = 9,
    ZC_FC_ERR_BAD_GRAPH       = 10,
    ZC_FC_ERR_CORRUPT_OFFSET  = 11,
    ZC_FC_ERR_WORK_OVERFLOW   = 12,
    ZC_FC_ERR_CODE_OVERFLOW   = 13,
    ZC_FC_ERR_CYCLE_OR_FUEL   = 14
} ZcFcStatus;

static inline bool zc_fc_add_u32(uint32_t a, uint32_t b, uint32_t *out) {
    if (a > UINT32_MAX - b) return false;
    *out = a + b;
    return true;
}

static inline bool zc_fc_mul_u32(uint32_t a, uint32_t b, uint32_t *out) {
    if (a == 0u || b == 0u) {
        *out = 0u;
        return true;
    }
    if (a > UINT32_MAX / b) return false;
    *out = a * b;
    return true;
}

static inline bool zc_fc_add_i64(int64_t a, int64_t b, int64_t *out) {
    if ((b > 0 && a > INT64_MAX - b) || (b < 0 && a < INT64_MIN - b)) return false;
    *out = a + b;
    return true;
}

static inline bool zc_fc_sub_i64(int64_t a, int64_t b, int64_t *out) {
    if ((b < 0 && a > INT64_MAX + b) || (b > 0 && a < INT64_MIN + b)) return false;
    *out = a - b;
    return true;
}

static inline bool zc_fc_mul_i64(int64_t a, int64_t b, int64_t *out) {
    if (a == 0 || b == 0) {
        *out = 0;
        return true;
    }
    if ((a == -1 && b == INT64_MIN) || (b == -1 && a == INT64_MIN)) return false;
    if (a > 0) {
        if (b > 0) {
            if (a > INT64_MAX / b) return false;
        } else {
            if (b < INT64_MIN / a) return false;
        }
    } else {
        if (b > 0) {
            if (a < INT64_MIN / b) return false;
        } else {
            if (a < INT64_MAX / b) return false;
        }
    }
    *out = a * b;
    return true;
}

/* =========================================================================
 * 1. Exact Little-Endian Byte Codec & Signed `int32_t` Relative Byte Offsets
 * ========================================================================= */

static inline void zc_fc_store_u32_le(uint8_t *buf, uint32_t off, uint32_t v) {
    uint8_t tmp[4];
    tmp[0] = (uint8_t)(v & 0xFFu);
    tmp[1] = (uint8_t)((v >> 8) & 0xFFu);
    tmp[2] = (uint8_t)((v >> 16) & 0xFFu);
    tmp[3] = (uint8_t)((v >> 24) & 0xFFu);
    memcpy(buf + off, tmp, 4u);
}

static inline uint32_t zc_fc_load_u32_le(const uint8_t *buf, uint32_t off) {
    uint8_t tmp[4];
    memcpy(tmp, buf + off, 4u);
    return ((uint32_t)tmp[0]) |
           (((uint32_t)tmp[1]) << 8) |
           (((uint32_t)tmp[2]) << 16) |
           (((uint32_t)tmp[3]) << 24);
}

static inline void zc_fc_store_i32_le(uint8_t *buf, uint32_t off, int32_t v) {
    uint32_t u = 0u;
    memcpy(&u, &v, sizeof(u));
    zc_fc_store_u32_le(buf, off, u);
}

static inline int32_t zc_fc_load_i32_le(const uint8_t *buf, uint32_t off) {
    uint32_t u = zc_fc_load_u32_le(buf, off);
    int32_t v = 0;
    memcpy(&v, &u, sizeof(v));
    return v;
}

static inline void zc_fc_store_i64_le(uint8_t *buf, uint32_t off, int64_t v) {
    uint64_t u = 0ULL;
    memcpy(&u, &v, sizeof(u));
    zc_fc_store_u32_le(buf, off, (uint32_t)(u & 0xFFFFFFFFULL));
    zc_fc_store_u32_le(buf, off + 4u, (uint32_t)(u >> 32));
}

static inline int64_t zc_fc_load_i64_le(const uint8_t *buf, uint32_t off) {
    uint64_t lo = (uint64_t)zc_fc_load_u32_le(buf, off);
    uint64_t hi = (uint64_t)zc_fc_load_u32_le(buf, off + 4u);
    uint64_t u = lo | (hi << 32);
    int64_t v = 0;
    memcpy(&v, &u, sizeof(v));
    return v;
}

static inline bool zc_fc_encode_byte_rel(uint32_t src, uint32_t dst, bool is_null, int32_t *out) {
    if (is_null) {
        *out = ZC_FC_REL_NULL;
        return true;
    }
    if (src > ZC_FC_MAX_FLAT_CAP || dst > ZC_FC_MAX_FLAT_CAP) return false;
    int64_t diff = (int64_t)dst - (int64_t)src;
    if (diff <= (int64_t)ZC_FC_REL_NULL || diff > (int64_t)INT32_MAX) return false;
    *out = (int32_t)diff;
    return true;
}

static inline bool zc_fc_decode_byte_rel(uint32_t src, int32_t rel, uint32_t cap,
                                         uint32_t *out_dst, bool *out_is_null) {
    if (rel == ZC_FC_REL_NULL) {
        *out_is_null = true;
        *out_dst = 0u;
        return true;
    }
    int64_t target = (int64_t)src + (int64_t)rel;
    if (target < 0 || target > (int64_t)cap) return false;
    *out_is_null = false;
    *out_dst = (uint32_t)target;
    return true;
}

/* =========================================================================
 * 2. Flat Byte-Array Memory (`ZcFcMem`) with LIFO Frames & Shadow Strict-Aliasing
 * ========================================================================= */

typedef enum {
    ZC_FC_EFF_UNINIT     = 0,
    ZC_FC_EFF_FRAME_HDR  = 1,
    ZC_FC_EFF_TREE_NODE  = 2,
    ZC_FC_EFF_GRAPH_NODE = 3,
    ZC_FC_EFF_CLO_REC    = 4
} ZcFcEffTag;

/* Ghost shadow metadata per 8-byte aligned granule (exact mirror of Lean 4 `ByteMeta`). */
typedef struct {
    uint8_t  tag;
    uint8_t  reserved;
    uint16_t region_id;
    uint32_t obj_start;
    uint32_t obj_size;
} ZcFcShadowCell;

typedef struct {
    uint32_t base;
    uint32_t region_id;
} ZcFcFrameDesc;

typedef struct {
    uint8_t        *bytes;
    ZcFcShadowCell *shadow;      /* optional: cap / 8 entries; NULL disables shadow check */
    uint32_t        shadow_len;  /* must be >= cap / 8 when shadow != NULL */
    uint32_t        sp;
    uint32_t        cap;
    uint32_t        peak_sp;
    ZcFcFrameDesc   frames[ZC_FC_MAX_FRAMES];
    uint32_t        frame_depth;
} ZcFcMem;

static inline ZcFcStatus zc_fc_mem_init(ZcFcMem *m, uint8_t *buf, uint32_t cap,
                                        ZcFcShadowCell *shadow, uint32_t shadow_len) {
    if (!m || !buf || cap > ZC_FC_MAX_FLAT_CAP || (cap % ZC_FC_ALIGN) != 0u) {
        return ZC_FC_ERR_INVALID_ARG;
    }
    if (shadow && shadow_len < (cap / ZC_FC_ALIGN)) {
        return ZC_FC_ERR_INVALID_ARG;
    }
    memset(buf, 0, (size_t)cap);
    if (shadow && cap > 0u) {
        memset(shadow, 0, (size_t)(cap / ZC_FC_ALIGN) * sizeof(ZcFcShadowCell));
    }
    m->bytes = buf;
    m->shadow = shadow;
    m->shadow_len = shadow_len;
    m->sp = 0u;
    m->cap = cap;
    m->peak_sp = 0u;
    m->frame_depth = 0u;
    return ZC_FC_OK;
}

static inline void zc_fc_shadow_stamp(ZcFcMem *m, uint32_t off, uint32_t sz,
                                      ZcFcEffTag tag, uint32_t rid) {
    if (!m->shadow) return;
    uint32_t g0 = off / ZC_FC_ALIGN;
    uint32_t gn = sz / ZC_FC_ALIGN;
    for (uint32_t i = 0u; i < gn; ++i) {
        m->shadow[g0 + i].tag = (uint8_t)tag;
        m->shadow[g0 + i].reserved = 0u;
        m->shadow[g0 + i].region_id = (uint16_t)rid;
        m->shadow[g0 + i].obj_start = off;
        m->shadow[g0 + i].obj_size = sz;
    }
}

static inline void zc_fc_shadow_revoke(ZcFcMem *m, uint32_t lo, uint32_t hi) {
    if (!m->shadow || lo >= hi) return;
    uint32_t g0 = lo / ZC_FC_ALIGN;
    uint32_t g1 = hi / ZC_FC_ALIGN;
    for (uint32_t i = g0; i < g1; ++i) {
        m->shadow[i].tag = (uint8_t)ZC_FC_EFF_UNINIT;
        m->shadow[i].reserved = 0u;
        m->shadow[i].region_id = 0u;
        m->shadow[i].obj_start = 0u;
        m->shadow[i].obj_size = 0u;
    }
}

/* Exact C11 mirror of Lean 4 `checkSafeAccess`: checks alignment, bounds/no-OOB,
 * liveness (no UAF), and strict-aliasing (`EffTag` + exact object boundaries). */
static inline ZcFcStatus zc_fc_check_safe_access(const ZcFcMem *m, uint32_t off,
                                                 uint32_t sz, ZcFcEffTag tag) {
    if (!m || !m->bytes || tag == ZC_FC_EFF_UNINIT || sz == 0u) {
        return ZC_FC_ERR_INVALID_ARG;
    }
    if ((off % ZC_FC_ALIGN) != 0u || (sz % ZC_FC_ALIGN) != 0u) {
        return ZC_FC_ERR_MISALIGNED;
    }
    uint32_t end_off = 0u;
    if (!zc_fc_add_u32(off, sz, &end_off) || end_off > m->cap) {
        return ZC_FC_ERR_STACK_OVERFLOW;
    }
    if (end_off > m->sp) {
        return ZC_FC_ERR_UAF;
    }
    if (m->shadow) {
        uint32_t g0 = off / ZC_FC_ALIGN;
        uint32_t gn = sz / ZC_FC_ALIGN;
        for (uint32_t i = 0u; i < gn; ++i) {
            const ZcFcShadowCell *c = &m->shadow[g0 + i];
            if (c->tag == (uint8_t)ZC_FC_EFF_UNINIT || (uint32_t)c->region_id >= m->frame_depth) {
                return ZC_FC_ERR_UAF;
            }
            if (c->tag != (uint8_t)tag || c->obj_start != off || c->obj_size != sz) {
                return ZC_FC_ERR_STRICT_ALIAS;
            }
        }
    }
    return ZC_FC_OK;
}

static inline ZcFcStatus zc_fc_push_frame(ZcFcMem *m) {
    if (!m || !m->bytes) return ZC_FC_ERR_INVALID_ARG;
    if (m->frame_depth >= ZC_FC_MAX_FRAMES) return ZC_FC_ERR_STACK_OVERFLOW;
    uint32_t next_sp = 0u;
    if (!zc_fc_add_u32(m->sp, ZC_FC_FRAME_HDR_BYTES, &next_sp) || next_sp > m->cap) {
        return ZC_FC_ERR_STACK_OVERFLOW;
    }
    uint32_t rid = m->frame_depth;
    uint32_t base = m->sp;
    zc_fc_store_u32_le(m->bytes, base + 0u, base);
    zc_fc_store_u32_le(m->bytes, base + 4u, rid);
    zc_fc_store_u32_le(m->bytes, base + 8u, ZC_FC_FRAME_MAGIC);
    zc_fc_store_u32_le(m->bytes, base + 12u, 0u);
    zc_fc_shadow_stamp(m, base, ZC_FC_FRAME_HDR_BYTES, ZC_FC_EFF_FRAME_HDR, rid);
    m->frames[rid].base = base;
    m->frames[rid].region_id = rid;
    m->frame_depth = rid + 1u;
    m->sp = next_sp;
    if (m->sp > m->peak_sp) m->peak_sp = m->sp;
    return ZC_FC_OK;
}

static inline void zc_fc_mem_rollback(ZcFcMem *m, uint32_t saved_sp, uint32_t saved_peak) {
    if (m->sp > saved_sp) {
        zc_fc_shadow_revoke(m, saved_sp, m->sp);
        memset(m->bytes + saved_sp, 0, (size_t)(m->sp - saved_sp));
        m->sp = saved_sp;
    }
    m->peak_sp = saved_peak;
}

static inline ZcFcStatus zc_fc_pop_frame(ZcFcMem *m) {
    if (!m || !m->bytes || m->frame_depth == 0u) return ZC_FC_ERR_INVALID_ARG;
    uint32_t top = m->frame_depth - 1u;
    uint32_t base = m->frames[top].base;
    /* Verify complete 16-byte frame header before teardown */
    ZcFcStatus st = zc_fc_check_safe_access(m, base, ZC_FC_FRAME_HDR_BYTES, ZC_FC_EFF_FRAME_HDR);
    if (st != ZC_FC_OK) return st;
    if (zc_fc_load_u32_le(m->bytes, base + 0u) != base ||
        zc_fc_load_u32_le(m->bytes, base + 4u) != top ||
        zc_fc_load_u32_le(m->bytes, base + 8u) != ZC_FC_FRAME_MAGIC ||
        zc_fc_load_u32_le(m->bytes, base + 12u) != 0u) {
        return ZC_FC_ERR_CORRUPT_OFFSET;
    }
    zc_fc_shadow_revoke(m, base, m->sp);
    m->sp = base;
    m->frame_depth = top;
    return ZC_FC_OK;
}

static inline ZcFcStatus zc_fc_alloc_obj(ZcFcMem *m, ZcFcEffTag tag, uint32_t sz, uint32_t *out_off) {
    if (!m || !m->bytes || !out_off || tag == ZC_FC_EFF_UNINIT || sz == 0u) {
        return ZC_FC_ERR_INVALID_ARG;
    }
    if ((sz % ZC_FC_ALIGN) != 0u) return ZC_FC_ERR_MISALIGNED;
    if (m->frame_depth == 0u) return ZC_FC_ERR_REGION_ESCAPE;
    uint32_t next_sp = 0u;
    if (!zc_fc_add_u32(m->sp, sz, &next_sp) || next_sp > m->cap) {
        return ZC_FC_ERR_STACK_OVERFLOW;
    }
    uint32_t off = m->sp;
    uint32_t rid = m->frame_depth - 1u;
    zc_fc_shadow_stamp(m, off, sz, tag, rid);
    m->sp = next_sp;
    if (m->sp > m->peak_sp) m->peak_sp = m->sp;
    *out_off = off;
    return ZC_FC_OK;
}

/* =========================================================================
 * 3. High-Level Source ASTs (Trees, Closures, Directed Graphs, Programs)
 * ========================================================================= */

typedef struct {
    uint32_t tag;   /* 0 = LEAF, 1 = NODE */
    int64_t  val;
    uint32_t left;  /* index in ZcFcSrcTree.nodes (ignored for leaf) */
    uint32_t right;
} ZcFcSrcTreeNode;

typedef struct {
    const ZcFcSrcTreeNode *nodes;
    uint32_t               count;
    uint32_t               root;
} ZcFcSrcTree;

typedef enum {
    ZC_FC_CLO_ID       = 0,
    ZC_FC_CLO_ADD_K    = 1,
    ZC_FC_CLO_MUL_K    = 2,
    ZC_FC_CLO_SUB_FROM = 3,
    ZC_FC_CLO_COMP     = 4,
    ZC_FC_CLO_COND_POS = 5
} ZcFcCloTag;

typedef struct {
    uint32_t tag;
    int64_t  imm;
    uint32_t c0;
    uint32_t c1;
} ZcFcSrcCloNode;

typedef struct {
    const ZcFcSrcCloNode *nodes;
    uint32_t              count;
    uint32_t              root;
} ZcFcSrcClos;

typedef struct {
    int64_t  val;
    uint32_t left;  /* ZC_FC_NONE = null */
    uint32_t right; /* ZC_FC_NONE = null */
} ZcFcSrcGraphNode;

typedef struct {
    const ZcFcSrcGraphNode *nodes;
    uint32_t                count;
} ZcFcSrcGraph;

/* =========================================================================
 * 4. Iterative Post-Order Linearization & Checked Flat Evaluators
 *    (Zero C Recursion!)
 * ========================================================================= */

/* Count reachable tree nodes iteratively and validate acyclicity/indices. */
static inline ZcFcStatus zc_fc_tree_node_count(const ZcFcSrcTree *t, uint32_t *out_count) {
    if (!t || !t->nodes || t->count == 0u || t->root >= t->count || !out_count) {
        return ZC_FC_ERR_INVALID_ARG;
    }
    uint32_t stk[ZC_FC_MAX_WORK];
    uint32_t sp = 0u;
    uint32_t total = 0u;
    stk[sp++] = t->root;
    while (sp > 0u) {
        if (total >= ZC_FC_MAX_WORK) return ZC_FC_ERR_CYCLE_OR_FUEL;
        uint32_t idx = stk[--sp];
        if (idx >= t->count) return ZC_FC_ERR_INVALID_ARG;
        total++;
        const ZcFcSrcTreeNode *nd = &t->nodes[idx];
        if (nd->tag == 1u) {
            if (sp + 2u > ZC_FC_MAX_WORK) return ZC_FC_ERR_WORK_OVERFLOW;
            stk[sp++] = nd->right;
            stk[sp++] = nd->left;
        } else if (nd->tag != 0u) {
            return ZC_FC_ERR_INVALID_ARG;
        }
    }
    *out_count = total;
    return ZC_FC_OK;
}

/* Iterative post-order tree emission into `ZcFcMem` (exact match to Lean `emitTreeFlat`,
 * atomic rollback on any error so failed emits leave `m` untouched). */
static inline ZcFcStatus zc_fc_emit_tree_flat(ZcFcMem *m, const ZcFcSrcTree *t,
                                              uint32_t *out_root_off, uint32_t *out_node_count) {
    if (!m || !m->bytes || !t || !t->nodes || t->count == 0u || t->root >= t->count ||
        !out_root_off || !out_node_count) {
        return ZC_FC_ERR_INVALID_ARG;
    }
    const uint32_t saved_sp = m->sp;
    const uint32_t saved_peak = m->peak_sp;
    typedef struct { uint32_t idx; uint8_t state; uint32_t l_off; uint32_t r_off; } Frame;
    Frame stk[ZC_FC_MAX_WORK];
    uint32_t sp = 0u;
    uint32_t emitted = 0u;
    uint32_t last_off = 0u;
    ZcFcStatus err = ZC_FC_OK;

    stk[sp].idx = t->root;
    stk[sp].state = 0u;
    stk[sp].l_off = 0u;
    stk[sp].r_off = 0u;
    sp++;

    while (sp > 0u) {
        if (emitted >= ZC_FC_MAX_WORK) { err = ZC_FC_ERR_CYCLE_OR_FUEL; goto fail; }
        Frame *fr = &stk[sp - 1u];
        if (fr->idx >= t->count) { err = ZC_FC_ERR_INVALID_ARG; goto fail; }
        const ZcFcSrcTreeNode *nd = &t->nodes[fr->idx];
        if (nd->tag == 0u) {
            uint32_t off = 0u;
            err = zc_fc_alloc_obj(m, ZC_FC_EFF_TREE_NODE, ZC_FC_TREE_NODE_BYTES, &off);
            if (err != ZC_FC_OK) goto fail;
            zc_fc_store_u32_le(m->bytes, off + 0u, 0u);
            zc_fc_store_i32_le(m->bytes, off + 4u, ZC_FC_REL_NULL);
            zc_fc_store_i32_le(m->bytes, off + 8u, ZC_FC_REL_NULL);
            zc_fc_store_u32_le(m->bytes, off + 12u, 0u);
            zc_fc_store_i64_le(m->bytes, off + 16u, nd->val);
            emitted++;
            last_off = off;
            sp--;
            if (sp > 0u) {
                if (stk[sp - 1u].state == 1u) stk[sp - 1u].l_off = last_off;
                else if (stk[sp - 1u].state == 2u) stk[sp - 1u].r_off = last_off;
            }
        } else if (nd->tag == 1u) {
            if (fr->state == 0u) {
                fr->state = 1u;
                if (sp >= ZC_FC_MAX_WORK) { err = ZC_FC_ERR_WORK_OVERFLOW; goto fail; }
                stk[sp].idx = nd->left;
                stk[sp].state = 0u;
                stk[sp].l_off = 0u;
                stk[sp].r_off = 0u;
                sp++;
            } else if (fr->state == 1u) {
                fr->state = 2u;
                if (sp >= ZC_FC_MAX_WORK) { err = ZC_FC_ERR_WORK_OVERFLOW; goto fail; }
                stk[sp].idx = nd->right;
                stk[sp].state = 0u;
                stk[sp].l_off = 0u;
                stk[sp].r_off = 0u;
                sp++;
            } else {
                uint32_t off = 0u;
                err = zc_fc_alloc_obj(m, ZC_FC_EFF_TREE_NODE, ZC_FC_TREE_NODE_BYTES, &off);
                if (err != ZC_FC_OK) goto fail;
                int32_t l_rel = 0, r_rel = 0;
                if (!zc_fc_encode_byte_rel(off, fr->l_off, false, &l_rel) ||
                    !zc_fc_encode_byte_rel(off, fr->r_off, false, &r_rel)) {
                    err = ZC_FC_ERR_CORRUPT_OFFSET;
                    goto fail;
                }
                zc_fc_store_u32_le(m->bytes, off + 0u, 1u);
                zc_fc_store_i32_le(m->bytes, off + 4u, l_rel);
                zc_fc_store_i32_le(m->bytes, off + 8u, r_rel);
                zc_fc_store_u32_le(m->bytes, off + 12u, 0u);
                zc_fc_store_i64_le(m->bytes, off + 16u, nd->val);
                emitted++;
                last_off = off;
                sp--;
                if (sp > 0u) {
                    if (stk[sp - 1u].state == 1u) stk[sp - 1u].l_off = last_off;
                    else if (stk[sp - 1u].state == 2u) stk[sp - 1u].r_off = last_off;
                }
            }
        } else {
            err = ZC_FC_ERR_INVALID_ARG;
            goto fail;
        }
    }
    *out_root_off = last_off;
    *out_node_count = emitted;
    return ZC_FC_OK;

fail:
    zc_fc_mem_rollback(m, saved_sp, saved_peak);
    return err;
}

/* Count reachable closure records iteratively. */
static inline ZcFcStatus zc_fc_clos_node_count(const ZcFcSrcClos *c, uint32_t *out_count) {
    if (!c || !c->nodes || c->count == 0u || c->root >= c->count || !out_count) {
        return ZC_FC_ERR_INVALID_ARG;
    }
    uint32_t stk[ZC_FC_MAX_WORK];
    uint32_t sp = 0u;
    uint32_t total = 0u;
    stk[sp++] = c->root;
    while (sp > 0u) {
        if (total >= ZC_FC_MAX_WORK) return ZC_FC_ERR_CYCLE_OR_FUEL;
        uint32_t idx = stk[--sp];
        if (idx >= c->count) return ZC_FC_ERR_INVALID_ARG;
        total++;
        const ZcFcSrcCloNode *nd = &c->nodes[idx];
        if (nd->tag == ZC_FC_CLO_COMP || nd->tag == ZC_FC_CLO_COND_POS) {
            if (sp + 2u > ZC_FC_MAX_WORK) return ZC_FC_ERR_WORK_OVERFLOW;
            stk[sp++] = nd->c1;
            stk[sp++] = nd->c0;
        } else if (nd->tag > ZC_FC_CLO_COND_POS) {
            return ZC_FC_ERR_INVALID_ARG;
        }
    }
    *out_count = total;
    return ZC_FC_OK;
}

/* Iterative post-order closure defunctionalization (exact match to Lean `emitClosFlat`,
 * atomic rollback on any error). */
static inline ZcFcStatus zc_fc_emit_clos_flat(ZcFcMem *m, const ZcFcSrcClos *c,
                                              uint32_t *out_root_off, uint32_t *out_node_count) {
    if (!m || !m->bytes || !c || !c->nodes || c->count == 0u || c->root >= c->count ||
        !out_root_off || !out_node_count) {
        return ZC_FC_ERR_INVALID_ARG;
    }
    const uint32_t saved_sp = m->sp;
    const uint32_t saved_peak = m->peak_sp;
    typedef struct { uint32_t idx; uint8_t state; uint32_t c0_off; uint32_t c1_off; } Frame;
    Frame stk[ZC_FC_MAX_WORK];
    uint32_t sp = 0u;
    uint32_t emitted = 0u;
    uint32_t last_off = 0u;
    ZcFcStatus err = ZC_FC_OK;

    stk[sp].idx = c->root;
    stk[sp].state = 0u;
    stk[sp].c0_off = 0u;
    stk[sp].c1_off = 0u;
    sp++;

    while (sp > 0u) {
        if (emitted >= ZC_FC_MAX_WORK) { err = ZC_FC_ERR_CYCLE_OR_FUEL; goto fail; }
        Frame *fr = &stk[sp - 1u];
        if (fr->idx >= c->count) { err = ZC_FC_ERR_INVALID_ARG; goto fail; }
        const ZcFcSrcCloNode *nd = &c->nodes[fr->idx];
        if (nd->tag <= ZC_FC_CLO_SUB_FROM) {
            uint32_t off = 0u;
            err = zc_fc_alloc_obj(m, ZC_FC_EFF_CLO_REC, ZC_FC_CLO_REC_BYTES, &off);
            if (err != ZC_FC_OK) goto fail;
            zc_fc_store_u32_le(m->bytes, off + 0u, nd->tag);
            zc_fc_store_i32_le(m->bytes, off + 4u, ZC_FC_REL_NULL);
            zc_fc_store_i32_le(m->bytes, off + 8u, ZC_FC_REL_NULL);
            zc_fc_store_u32_le(m->bytes, off + 12u, 0u);
            zc_fc_store_i64_le(m->bytes, off + 16u, (nd->tag == ZC_FC_CLO_ID) ? 0 : nd->imm);
            emitted++;
            last_off = off;
            sp--;
            if (sp > 0u) {
                if (stk[sp - 1u].state == 1u) stk[sp - 1u].c0_off = last_off;
                else if (stk[sp - 1u].state == 2u) stk[sp - 1u].c1_off = last_off;
            }
        } else if (nd->tag == ZC_FC_CLO_COMP || nd->tag == ZC_FC_CLO_COND_POS) {
            if (fr->state == 0u) {
                fr->state = 1u;
                if (sp >= ZC_FC_MAX_WORK) { err = ZC_FC_ERR_WORK_OVERFLOW; goto fail; }
                stk[sp].idx = nd->c0;
                stk[sp].state = 0u;
                stk[sp].c0_off = 0u;
                stk[sp].c1_off = 0u;
                sp++;
            } else if (fr->state == 1u) {
                fr->state = 2u;
                if (sp >= ZC_FC_MAX_WORK) { err = ZC_FC_ERR_WORK_OVERFLOW; goto fail; }
                stk[sp].idx = nd->c1;
                stk[sp].state = 0u;
                stk[sp].c0_off = 0u;
                stk[sp].c1_off = 0u;
                sp++;
            } else {
                uint32_t off = 0u;
                err = zc_fc_alloc_obj(m, ZC_FC_EFF_CLO_REC, ZC_FC_CLO_REC_BYTES, &off);
                if (err != ZC_FC_OK) goto fail;
                int32_t c0_rel = 0, c1_rel = 0;
                if (!zc_fc_encode_byte_rel(off, fr->c0_off, false, &c0_rel) ||
                    !zc_fc_encode_byte_rel(off, fr->c1_off, false, &c1_rel)) {
                    err = ZC_FC_ERR_CORRUPT_OFFSET;
                    goto fail;
                }
                zc_fc_store_u32_le(m->bytes, off + 0u, nd->tag);
                zc_fc_store_i32_le(m->bytes, off + 4u, c0_rel);
                zc_fc_store_i32_le(m->bytes, off + 8u, c1_rel);
                zc_fc_store_u32_le(m->bytes, off + 12u, 0u);
                zc_fc_store_i64_le(m->bytes, off + 16u, 0);
                emitted++;
                last_off = off;
                sp--;
                if (sp > 0u) {
                    if (stk[sp - 1u].state == 1u) stk[sp - 1u].c0_off = last_off;
                    else if (stk[sp - 1u].state == 2u) stk[sp - 1u].c1_off = last_off;
                }
            }
        } else {
            err = ZC_FC_ERR_INVALID_ARG;
            goto fail;
        }
    }
    *out_root_off = last_off;
    *out_node_count = emitted;
    return ZC_FC_OK;

fail:
    zc_fc_mem_rollback(m, saved_sp, saved_peak);
    return err;
}

/* Linearize arbitrary directed graph (trees, shared DAGs, cycles, self-loops),
 * with upfront capacity check and atomic rollback on any error. */
static inline ZcFcStatus zc_fc_emit_graph_flat(ZcFcMem *m, const ZcFcSrcGraph *g,
                                               uint32_t *out_base) {
    if (!m || !m->bytes || !g || !out_base) return ZC_FC_ERR_INVALID_ARG;
    if (g->count > 0u && !g->nodes) return ZC_FC_ERR_INVALID_ARG;
    if (g->count > ZC_FC_MAX_GRAPH_NODES) return ZC_FC_ERR_BAD_GRAPH;
    for (uint32_t u = 0u; u < g->count; ++u) {
        if (g->nodes[u].left != ZC_FC_NONE && g->nodes[u].left >= g->count) {
            return ZC_FC_ERR_BAD_GRAPH;
        }
        if (g->nodes[u].right != ZC_FC_NONE && g->nodes[u].right >= g->count) {
            return ZC_FC_ERR_BAD_GRAPH;
        }
    }
    if (m->frame_depth == 0u) return ZC_FC_ERR_REGION_ESCAPE;
    uint32_t total_bytes = 0u, end_sp = 0u;
    if (!zc_fc_mul_u32(g->count, ZC_FC_GRAPH_NODE_BYTES, &total_bytes) ||
        !zc_fc_add_u32(m->sp, total_bytes, &end_sp) || end_sp > m->cap) {
        return ZC_FC_ERR_STACK_OVERFLOW;
    }
    const uint32_t saved_sp = m->sp;
    const uint32_t saved_peak = m->peak_sp;
    uint32_t base = m->sp;
    for (uint32_t u = 0u; u < g->count; ++u) {
        uint32_t off = 0u;
        ZcFcStatus st = zc_fc_alloc_obj(m, ZC_FC_EFF_GRAPH_NODE, ZC_FC_GRAPH_NODE_BYTES, &off);
        if (st != ZC_FC_OK) {
            zc_fc_mem_rollback(m, saved_sp, saved_peak);
            return st;
        }
        bool l_null = (g->nodes[u].left == ZC_FC_NONE);
        bool r_null = (g->nodes[u].right == ZC_FC_NONE);
        uint32_t l_dst = l_null ? 0u : (base + g->nodes[u].left * ZC_FC_GRAPH_NODE_BYTES);
        uint32_t r_dst = r_null ? 0u : (base + g->nodes[u].right * ZC_FC_GRAPH_NODE_BYTES);
        int32_t l_rel = 0, r_rel = 0;
        if (!zc_fc_encode_byte_rel(off, l_dst, l_null, &l_rel) ||
            !zc_fc_encode_byte_rel(off, r_dst, r_null, &r_rel)) {
            zc_fc_mem_rollback(m, saved_sp, saved_peak);
            return ZC_FC_ERR_CORRUPT_OFFSET;
        }
        zc_fc_store_i32_le(m->bytes, off + 0u, l_rel);
        zc_fc_store_i32_le(m->bytes, off + 4u, r_rel);
        zc_fc_store_u32_le(m->bytes, off + 8u, 0u);
        zc_fc_store_u32_le(m->bytes, off + 12u, 0u);
        zc_fc_store_i64_le(m->bytes, off + 16u, g->nodes[u].val);
    }
    *out_base = base;
    return ZC_FC_OK;
}

/* Strictly iterative byte-level closure evaluator (`flatEvalClos`). */
static inline ZcFcStatus zc_fc_eval_clos_flat(const ZcFcMem *m, uint32_t root_off,
                                              int64_t x, int64_t *out) {
    if (!m || !out) return ZC_FC_ERR_INVALID_ARG;
    uint32_t work[ZC_FC_MAX_WORK];
    uint32_t wsp = 0u;
    uint32_t steps = 0u;
    int64_t cur = x;
    work[wsp++] = root_off;

    while (wsp > 0u) {
        if (++steps > ZC_FC_MAX_WORK * 4u) return ZC_FC_ERR_CYCLE_OR_FUEL;
        uint32_t off = work[--wsp];
        ZcFcStatus st = zc_fc_check_safe_access(m, off, ZC_FC_CLO_REC_BYTES, ZC_FC_EFF_CLO_REC);
        if (st != ZC_FC_OK) return st;
        uint32_t tag = zc_fc_load_u32_le(m->bytes, off + 0u);
        int64_t imm = zc_fc_load_i64_le(m->bytes, off + 16u);
        if (tag == ZC_FC_CLO_ID) {
            /* cur unchanged */
        } else if (tag == ZC_FC_CLO_ADD_K) {
            if (!zc_fc_add_i64(cur, imm, &cur)) return ZC_FC_ERR_OVERFLOW;
        } else if (tag == ZC_FC_CLO_MUL_K) {
            if (!zc_fc_mul_i64(cur, imm, &cur)) return ZC_FC_ERR_OVERFLOW;
        } else if (tag == ZC_FC_CLO_SUB_FROM) {
            if (!zc_fc_sub_i64(imm, cur, &cur)) return ZC_FC_ERR_OVERFLOW;
        } else if (tag == ZC_FC_CLO_COMP) {
            int32_t r0 = zc_fc_load_i32_le(m->bytes, off + 4u);
            int32_t r1 = zc_fc_load_i32_le(m->bytes, off + 8u);
            uint32_t f_off = 0u, g_off = 0u;
            bool n0 = false, n1 = false;
            if (!zc_fc_decode_byte_rel(off, r0, m->cap, &f_off, &n0) || n0 ||
                !zc_fc_decode_byte_rel(off, r1, m->cap, &g_off, &n1) || n1) {
                return ZC_FC_ERR_CORRUPT_OFFSET;
            }
            /* comp f g x = f (g x): push f first, then g on top */
            if (wsp + 2u > ZC_FC_MAX_WORK) return ZC_FC_ERR_WORK_OVERFLOW;
            work[wsp++] = f_off;
            work[wsp++] = g_off;
        } else if (tag == ZC_FC_CLO_COND_POS) {
            int32_t r0 = zc_fc_load_i32_le(m->bytes, off + 4u);
            int32_t r1 = zc_fc_load_i32_le(m->bytes, off + 8u);
            uint32_t f_off = 0u, g_off = 0u;
            bool n0 = false, n1 = false;
            if (!zc_fc_decode_byte_rel(off, r0, m->cap, &f_off, &n0) || n0 ||
                !zc_fc_decode_byte_rel(off, r1, m->cap, &g_off, &n1) || n1) {
                return ZC_FC_ERR_CORRUPT_OFFSET;
            }
            if (wsp + 1u > ZC_FC_MAX_WORK) return ZC_FC_ERR_WORK_OVERFLOW;
            work[wsp++] = (cur > 0) ? f_off : g_off;
        } else {
            return ZC_FC_ERR_CORRUPT_OFFSET;
        }
    }
    *out = cur;
    return ZC_FC_OK;
}

/* Strictly iterative byte-level tree evaluator (optional closure map). */
static inline ZcFcStatus zc_fc_eval_tree_flat(const ZcFcMem *m, uint32_t root_off,
                                              bool has_clo, uint32_t clo_off, int64_t *out) {
    if (!m || !out) return ZC_FC_ERR_INVALID_ARG;
    typedef struct { uint32_t off; uint8_t state; int64_t fv; int64_t lv; int64_t rv; } Frame;
    Frame stk[ZC_FC_MAX_WORK];
    uint32_t sp = 0u;
    uint32_t steps = 0u;
    int64_t last_val = 0;

    stk[sp].off = root_off;
    stk[sp].state = 0u;
    stk[sp].fv = 0;
    stk[sp].lv = 0;
    stk[sp].rv = 0;
    sp++;

    while (sp > 0u) {
        if (++steps > ZC_FC_MAX_WORK * 4u) return ZC_FC_ERR_CYCLE_OR_FUEL;
        Frame *fr = &stk[sp - 1u];
        ZcFcStatus st = zc_fc_check_safe_access(m, fr->off, ZC_FC_TREE_NODE_BYTES, ZC_FC_EFF_TREE_NODE);
        if (st != ZC_FC_OK) return st;
        uint32_t tag = zc_fc_load_u32_le(m->bytes, fr->off + 0u);
        if (fr->state == 0u) {
            if (tag != 0u && tag != 1u) return ZC_FC_ERR_CORRUPT_OFFSET;
            int64_t v = zc_fc_load_i64_le(m->bytes, fr->off + 16u);
            if (has_clo) {
                st = zc_fc_eval_clos_flat(m, clo_off, v, &fr->fv);
                if (st != ZC_FC_OK) return st;
            } else {
                fr->fv = v;
            }
            if (tag == 0u) {
                last_val = fr->fv;
                sp--;
                if (sp > 0u) {
                    if (stk[sp - 1u].state == 1u) stk[sp - 1u].lv = last_val;
                    else if (stk[sp - 1u].state == 2u) stk[sp - 1u].rv = last_val;
                }
            } else {
                int32_t l_rel = zc_fc_load_i32_le(m->bytes, fr->off + 4u);
                uint32_t l_off = 0u;
                bool l_null = false;
                if (!zc_fc_decode_byte_rel(fr->off, l_rel, m->cap, &l_off, &l_null) || l_null) {
                    return ZC_FC_ERR_CORRUPT_OFFSET;
                }
                fr->state = 1u;
                if (sp >= ZC_FC_MAX_WORK) return ZC_FC_ERR_WORK_OVERFLOW;
                stk[sp].off = l_off;
                stk[sp].state = 0u;
                stk[sp].fv = 0; stk[sp].lv = 0; stk[sp].rv = 0;
                sp++;
            }
        } else if (fr->state == 1u) {
            int32_t r_rel = zc_fc_load_i32_le(m->bytes, fr->off + 8u);
            uint32_t r_off = 0u;
            bool r_null = false;
            if (!zc_fc_decode_byte_rel(fr->off, r_rel, m->cap, &r_off, &r_null) || r_null) {
                return ZC_FC_ERR_CORRUPT_OFFSET;
            }
            fr->state = 2u;
            if (sp >= ZC_FC_MAX_WORK) return ZC_FC_ERR_WORK_OVERFLOW;
            stk[sp].off = r_off;
            stk[sp].state = 0u;
            stk[sp].fv = 0; stk[sp].lv = 0; stk[sp].rv = 0;
            sp++;
        } else {
            int64_t t2l = 0, t3r = 0, s1 = 0, s2 = 0;
            if (!zc_fc_mul_i64(2, fr->lv, &t2l) ||
                !zc_fc_mul_i64(3, fr->rv, &t3r) ||
                !zc_fc_add_i64(fr->fv, t2l, &s1) ||
                !zc_fc_add_i64(s1, t3r, &s2)) {
                return ZC_FC_ERR_OVERFLOW;
            }
            last_val = s2;
            sp--;
            if (sp > 0u) {
                if (stk[sp - 1u].state == 1u) stk[sp - 1u].lv = last_val;
                else if (stk[sp - 1u].state == 2u) stk[sp - 1u].rv = last_val;
            }
        }
    }
    *out = last_val;
    return ZC_FC_OK;
}

static inline bool zc_fc_graph_off_in_slice(uint32_t off, uint32_t base, uint32_t end_off) {
    return off >= base && off < end_off && ((off - base) % ZC_FC_GRAPH_NODE_BYTES) == 0u;
}

/* O(1)-stack unwind helper to guarantee 100% link/tag/mark restoration even on error! */
static inline void zc_fc_sw_unwind_and_clear(ZcFcMem *m, uint32_t base, uint32_t num_nodes,
                                             uint32_t end_off,
                                             bool curr_is_null, uint32_t curr_off,
                                             bool prev_is_null, uint32_t prev_off) {
    uint32_t steps = 0u;
    uint32_t max_steps = num_nodes + 1u;
    while (!prev_is_null && steps < max_steps) {
        steps++;
        if (!zc_fc_graph_off_in_slice(prev_off, base, end_off) ||
            zc_fc_check_safe_access(m, prev_off, ZC_FC_GRAPH_NODE_BYTES, ZC_FC_EFF_GRAPH_NODE) != ZC_FC_OK) {
            break;
        }
        uint32_t flags = zc_fc_load_u32_le(m->bytes, prev_off + 8u);
        bool tag = ((flags >> 1) & 1u) != 0u;
        int32_t p_lrel = zc_fc_load_i32_le(m->bytes, prev_off + 0u);
        int32_t p_rrel = zc_fc_load_i32_le(m->bytes, prev_off + 4u);
        uint32_t old_prev = 0u;
        bool old_prev_null = true;
        int32_t new_rel = 0;
        if (!zc_fc_encode_byte_rel(prev_off, curr_off, curr_is_null, &new_rel)) break;
        if (!tag) {
            if (!zc_fc_decode_byte_rel(prev_off, p_lrel, m->cap, &old_prev, &old_prev_null)) break;
            zc_fc_store_i32_le(m->bytes, prev_off + 0u, new_rel);
        } else {
            if (!zc_fc_decode_byte_rel(prev_off, p_rrel, m->cap, &old_prev, &old_prev_null)) break;
            zc_fc_store_i32_le(m->bytes, prev_off + 4u, new_rel);
        }
        zc_fc_store_u32_le(m->bytes, prev_off + 8u, flags & 1u);
        curr_is_null = false;
        curr_off = prev_off;
        prev_is_null = old_prev_null;
        prev_off = old_prev;
    }
    for (uint32_t u = 0u; u < num_nodes; ++u) {
        uint32_t off = base + u * ZC_FC_GRAPH_NODE_BYTES;
        if (zc_fc_check_safe_access(m, off, ZC_FC_GRAPH_NODE_BYTES, ZC_FC_EFF_GRAPH_NODE) == ZC_FC_OK) {
            zc_fc_store_u32_le(m->bytes, off + 8u, 0u);
        }
    }
}

/* Strictly O(1)-stack byte-level Schorr-Waite reachability sum (exact match to Lean
 * `flatGraphMapReachSum`), with 100% bit-exact byte restoration on BOTH success and error,
 * strict per-graph slice isolation `[base, base + 24 * num_nodes)`, and overflow-safe span check! */
static inline ZcFcStatus zc_fc_eval_graph_flat(ZcFcMem *m, uint32_t base, uint32_t num_nodes,
                                               uint32_t root, bool has_clo, uint32_t clo_off,
                                               int64_t *out) {
    if (!m || !m->bytes || !out) return ZC_FC_ERR_INVALID_ARG;
    if (num_nodes > ZC_FC_MAX_GRAPH_NODES) return ZC_FC_ERR_BAD_GRAPH;
    if ((base % ZC_FC_ALIGN) != 0u) return ZC_FC_ERR_MISALIGNED;
    uint32_t span = 0u, end_off = 0u;
    if (!zc_fc_mul_u32(num_nodes, ZC_FC_GRAPH_NODE_BYTES, &span) ||
        !zc_fc_add_u32(base, span, &end_off) || end_off > m->cap) {
        return ZC_FC_ERR_STACK_OVERFLOW;
    }
    if (end_off > m->sp) return ZC_FC_ERR_UAF;
    if (has_clo) {
        ZcFcStatus stc = zc_fc_check_safe_access(m, clo_off, ZC_FC_CLO_REC_BYTES, ZC_FC_EFF_CLO_REC);
        if (stc != ZC_FC_OK) return stc;
    }
    /* Pre-check: every graph node must be safe-accessible and have clean flags == 0 */
    for (uint32_t u = 0u; u < num_nodes; ++u) {
        uint32_t off = base + u * ZC_FC_GRAPH_NODE_BYTES;
        ZcFcStatus st = zc_fc_check_safe_access(m, off, ZC_FC_GRAPH_NODE_BYTES, ZC_FC_EFF_GRAPH_NODE);
        if (st != ZC_FC_OK) return st;
        if (zc_fc_load_u32_le(m->bytes, off + 8u) != 0u) return ZC_FC_ERR_CORRUPT_OFFSET;
    }
    bool curr_null = !(root < num_nodes);
    uint32_t curr_off = curr_null ? 0u : (base + root * ZC_FC_GRAPH_NODE_BYTES);
    bool prev_null = true;
    uint32_t prev_off = 0u;
    int64_t acc = 0;

    uint32_t max_steps = 0u;
    if (!zc_fc_mul_u32(3u, num_nodes, &max_steps)) return ZC_FC_ERR_OVERFLOW;

    for (uint32_t step = 0u; step < max_steps; ++step) {
        bool do_swing_or_pop = false;
        if (!curr_null) {
            ZcFcStatus st = zc_fc_check_safe_access(m, curr_off, ZC_FC_GRAPH_NODE_BYTES, ZC_FC_EFF_GRAPH_NODE);
            if (st != ZC_FC_OK) {
                zc_fc_sw_unwind_and_clear(m, base, num_nodes, end_off, curr_null, curr_off, prev_null, prev_off);
                return st;
            }
            if (!zc_fc_graph_off_in_slice(curr_off, base, end_off)) {
                zc_fc_sw_unwind_and_clear(m, base, num_nodes, end_off, curr_null, curr_off, prev_null, prev_off);
                return ZC_FC_ERR_CORRUPT_OFFSET;
            }
            uint32_t u_flags = zc_fc_load_u32_le(m->bytes, curr_off + 8u);
            bool u_mark = (u_flags & 1u) != 0u;
            if (!u_mark) {
                int64_t u_val = zc_fc_load_i64_le(m->bytes, curr_off + 16u);
                int64_t fv = u_val;
                if (has_clo) {
                    st = zc_fc_eval_clos_flat(m, clo_off, u_val, &fv);
                    if (st != ZC_FC_OK) {
                        zc_fc_sw_unwind_and_clear(m, base, num_nodes, end_off, curr_null, curr_off, prev_null, prev_off);
                        return st;
                    }
                }
                if (!zc_fc_add_i64(acc, fv, &acc)) {
                    zc_fc_sw_unwind_and_clear(m, base, num_nodes, end_off, curr_null, curr_off, prev_null, prev_off);
                    return ZC_FC_ERR_OVERFLOW;
                }
                int32_t u_lrel = zc_fc_load_i32_le(m->bytes, curr_off + 0u);
                uint32_t next_off = 0u;
                bool next_null = true;
                if (!zc_fc_decode_byte_rel(curr_off, u_lrel, m->cap, &next_off, &next_null)) {
                    zc_fc_sw_unwind_and_clear(m, base, num_nodes, end_off, curr_null, curr_off, prev_null, prev_off);
                    return ZC_FC_ERR_CORRUPT_OFFSET;
                }
                int32_t new_lrel = 0;
                if (!zc_fc_encode_byte_rel(curr_off, prev_off, prev_null, &new_lrel)) {
                    zc_fc_sw_unwind_and_clear(m, base, num_nodes, end_off, curr_null, curr_off, prev_null, prev_off);
                    return ZC_FC_ERR_CORRUPT_OFFSET;
                }
                zc_fc_store_i32_le(m->bytes, curr_off + 0u, new_lrel);
                zc_fc_store_u32_le(m->bytes, curr_off + 8u, 1u); /* mark=1, tag=0 */
                prev_null = false;
                prev_off = curr_off;
                curr_null = next_null;
                curr_off = next_off;
            } else {
                do_swing_or_pop = true;
            }
        } else {
            do_swing_or_pop = true;
        }

        if (do_swing_or_pop) {
            if (prev_null) break; /* Done! */
            ZcFcStatus st = zc_fc_check_safe_access(m, prev_off, ZC_FC_GRAPH_NODE_BYTES, ZC_FC_EFF_GRAPH_NODE);
            if (st != ZC_FC_OK) {
                zc_fc_sw_unwind_and_clear(m, base, num_nodes, end_off, curr_null, curr_off, prev_null, prev_off);
                return st;
            }
            if (!zc_fc_graph_off_in_slice(prev_off, base, end_off)) {
                zc_fc_sw_unwind_and_clear(m, base, num_nodes, end_off, curr_null, curr_off, prev_null, prev_off);
                return ZC_FC_ERR_CORRUPT_OFFSET;
            }
            uint32_t p_flags = zc_fc_load_u32_le(m->bytes, prev_off + 8u);
            bool p_mark = (p_flags & 1u) != 0u;
            bool p_tag = ((p_flags >> 1) & 1u) != 0u;
            int32_t p_lrel = zc_fc_load_i32_le(m->bytes, prev_off + 0u);
            int32_t p_rrel = zc_fc_load_i32_le(m->bytes, prev_off + 4u);
            if (!p_tag) {
                /* Swing left -> right */
                uint32_t old_prev = 0u, next_r = 0u;
                bool old_prev_null = true, next_r_null = true;
                int32_t new_lrel = 0, new_rrel = 0;
                if (!zc_fc_decode_byte_rel(prev_off, p_lrel, m->cap, &old_prev, &old_prev_null) ||
                    !zc_fc_decode_byte_rel(prev_off, p_rrel, m->cap, &next_r, &next_r_null) ||
                    !zc_fc_encode_byte_rel(prev_off, curr_off, curr_null, &new_lrel) ||
                    !zc_fc_encode_byte_rel(prev_off, old_prev, old_prev_null, &new_rrel)) {
                    zc_fc_sw_unwind_and_clear(m, base, num_nodes, end_off, curr_null, curr_off, prev_null, prev_off);
                    return ZC_FC_ERR_CORRUPT_OFFSET;
                }
                zc_fc_store_i32_le(m->bytes, prev_off + 0u, new_lrel);
                zc_fc_store_i32_le(m->bytes, prev_off + 4u, new_rrel);
                zc_fc_store_u32_le(m->bytes, prev_off + 8u, (p_mark ? 1u : 0u) | 2u);
                curr_null = next_r_null;
                curr_off = next_r;
            } else {
                /* Pop right */
                uint32_t old_prev = 0u;
                bool old_prev_null = true;
                int32_t new_rrel = 0;
                if (!zc_fc_decode_byte_rel(prev_off, p_rrel, m->cap, &old_prev, &old_prev_null) ||
                    !zc_fc_encode_byte_rel(prev_off, curr_off, curr_null, &new_rrel)) {
                    zc_fc_sw_unwind_and_clear(m, base, num_nodes, end_off, curr_null, curr_off, prev_null, prev_off);
                    return ZC_FC_ERR_CORRUPT_OFFSET;
                }
                zc_fc_store_i32_le(m->bytes, prev_off + 4u, new_rrel);
                zc_fc_store_u32_le(m->bytes, prev_off + 8u, p_mark ? 1u : 0u);
                curr_null = false;
                curr_off = prev_off;
                prev_null = old_prev_null;
                prev_off = old_prev;
            }
        }
    }

    if (!prev_null) {
        zc_fc_sw_unwind_and_clear(m, base, num_nodes, end_off, curr_null, curr_off, prev_null, prev_off);
        return ZC_FC_ERR_CYCLE_OR_FUEL;
    }

    /* Clear all mark/tag flags back to 0 -> 100% bit-exact byte restoration! */
    for (uint32_t u = 0u; u < num_nodes; ++u) {
        uint32_t off = base + u * ZC_FC_GRAPH_NODE_BYTES;
        ZcFcStatus st = zc_fc_check_safe_access(m, off, ZC_FC_GRAPH_NODE_BYTES, ZC_FC_EFF_GRAPH_NODE);
        if (st != ZC_FC_OK) return st;
        zc_fc_store_u32_le(m->bytes, off + 8u, 0u);
    }

    *out = acc;
    return ZC_FC_OK;
}

/* =========================================================================
 * 5. Certified Source AST, Static WF + Non-Monotone Budget Checker,
 *    Linear Bytecode Compiler & Flat Byte-Array VM (Zero Recursion!)
 * ========================================================================= */

typedef enum {
    ZC_FC_SRC_RET_CONST           = 0,
    ZC_FC_SRC_ADD_REG             = 1,
    ZC_FC_SRC_SUB_REG             = 2,
    ZC_FC_SRC_ALLOC_TREE          = 3,
    ZC_FC_SRC_ALLOC_GRAPH         = 4,
    ZC_FC_SRC_ALLOC_CLOS          = 5,
    ZC_FC_SRC_EVAL_TREE           = 6,
    ZC_FC_SRC_EVAL_TREE_MAP       = 7,
    ZC_FC_SRC_EVAL_GRAPH_REACH    = 8,
    ZC_FC_SRC_EVAL_GRAPH_MAP      = 9,
    ZC_FC_SRC_EVAL_CLOS_APPLY     = 10,
    ZC_FC_SRC_SEQ                 = 11,
    ZC_FC_SRC_IF_POS              = 12,
    ZC_FC_SRC_LET_REGION          = 13
} ZcFcSrcKind;

typedef struct {
    ZcFcSrcKind         kind;
    uint32_t            a;     /* dst / slot / cond / lhs child */
    uint32_t            b;     /* r1 / tree_slot / graph_slot / rhs child / body */
    uint32_t            c;     /* r2 / clo_slot / arg_reg / else child */
    uint32_t            d;     /* graph root */
    int64_t             imm;
    const ZcFcSrcTree  *tree;
    const ZcFcSrcGraph *graph;
    const ZcFcSrcClos  *clos;
} ZcFcSrcNode;

typedef struct {
    const ZcFcSrcNode *nodes;
    uint32_t           count;
    uint32_t           root;
} ZcFcSrcProg;

typedef struct {
    uint32_t tree_reg[ZC_FC_MAX_SLOTS];  /* ZC_FC_NONE = unbound */
    uint32_t graph_reg[ZC_FC_MAX_SLOTS];
    uint32_t clo_reg[ZC_FC_MAX_SLOTS];
} ZcFcCtx;

static inline void zc_fc_ctx_init(ZcFcCtx *ctx) {
    for (uint32_t i = 0u; i < ZC_FC_MAX_SLOTS; ++i) {
        ctx->tree_reg[i] = ZC_FC_NONE;
        ctx->graph_reg[i] = ZC_FC_NONE;
        ctx->clo_reg[i] = ZC_FC_NONE;
    }
}

typedef enum {
    ZC_FC_OP_PUSH_FRAME        = 0,
    ZC_FC_OP_POP_FRAME         = 1,
    ZC_FC_OP_CONST_I64         = 2,
    ZC_FC_OP_ADD_REG           = 3,
    ZC_FC_OP_SUB_REG           = 4,
    ZC_FC_OP_EMIT_TREE         = 5,
    ZC_FC_OP_EMIT_GRAPH        = 6,
    ZC_FC_OP_EMIT_CLOS         = 7,
    ZC_FC_OP_TREE_EVAL         = 8,
    ZC_FC_OP_TREE_MAP_EVAL     = 9,
    ZC_FC_OP_GRAPH_REACH_SUM   = 10,
    ZC_FC_OP_GRAPH_MAP_REACH   = 11,
    ZC_FC_OP_CLOS_APPLY        = 12,
    ZC_FC_OP_JMP_IF_NOT_POS    = 13,
    ZC_FC_OP_JMP               = 14
} ZcFcOpcode;

typedef struct {
    ZcFcOpcode          op;
    uint32_t            a;
    uint32_t            b;
    uint32_t            c;
    uint32_t            d;
    int64_t             imm;
    const ZcFcSrcTree  *tree;
    const ZcFcSrcGraph *graph;
    const ZcFcSrcClos  *clos;
} ZcFcInstr;

typedef struct {
    ZcFcInstr code[ZC_FC_MAX_CODE];
    uint32_t  len;
    uint32_t  static_hwm_bytes;
    uint32_t  static_net_bytes;
} ZcFcCompiledProg;

/* Strictly iterative static checker (`SrcWF`), non-monotone `(hwm, net)` budget
 * calculator (`progBudget`), and linear bytecode compiler (`compileProg`). */
static inline ZcFcStatus zc_fc_check_and_compile(const ZcFcSrcProg *prog,
                                                 ZcFcCompiledProg *out) {
    if (!prog || !prog->nodes || prog->count == 0u || prog->root >= prog->count || !out) {
        return ZC_FC_ERR_INVALID_ARG;
    }
    out->len = 0u;
    out->static_hwm_bytes = 0u;
    out->static_net_bytes = 0u;

    typedef struct {
        uint32_t idx;
        uint8_t  state;
        uint32_t depth;
        ZcFcCtx  saved_ctx;
        uint32_t h1;
        uint32_t n1;
        uint32_t patch1;
        uint32_t patch2;
    } CFrame;

    CFrame stk[ZC_FC_MAX_PROG_NODES];
    uint32_t sp = 0u;
    uint32_t visits = 0u;
    ZcFcCtx ctx;
    zc_fc_ctx_init(&ctx);
    uint32_t last_h = 0u, last_n = 0u;

    stk[sp].idx = prog->root;
    stk[sp].state = 0u;
    stk[sp].depth = 0u;
    stk[sp].saved_ctx = ctx;
    stk[sp].h1 = 0u; stk[sp].n1 = 0u;
    stk[sp].patch1 = 0u; stk[sp].patch2 = 0u;
    sp++;

    while (sp > 0u) {
        if (++visits > ZC_FC_MAX_PROG_NODES * 4u) return ZC_FC_ERR_CYCLE_OR_FUEL;
        CFrame *fr = &stk[sp - 1u];
        if (fr->idx >= prog->count) return ZC_FC_ERR_INVALID_ARG;
        const ZcFcSrcNode *nd = &prog->nodes[fr->idx];

        if (nd->kind == ZC_FC_SRC_RET_CONST) {
            if (nd->a >= ZC_FC_MAX_REGS) return ZC_FC_ERR_INVALID_ARG;
            if (out->len >= ZC_FC_MAX_CODE) return ZC_FC_ERR_CODE_OVERFLOW;
            ZcFcInstr *ins = &out->code[out->len++];
            memset(ins, 0, sizeof(*ins));
            ins->op = ZC_FC_OP_CONST_I64; ins->a = nd->a; ins->imm = nd->imm;
            last_h = 0u; last_n = 0u; sp--;
        } else if (nd->kind == ZC_FC_SRC_ADD_REG || nd->kind == ZC_FC_SRC_SUB_REG) {
            if (nd->a >= ZC_FC_MAX_REGS || nd->b >= ZC_FC_MAX_REGS || nd->c >= ZC_FC_MAX_REGS) {
                return ZC_FC_ERR_INVALID_ARG;
            }
            if (out->len >= ZC_FC_MAX_CODE) return ZC_FC_ERR_CODE_OVERFLOW;
            ZcFcInstr *ins = &out->code[out->len++];
            memset(ins, 0, sizeof(*ins));
            ins->op = (nd->kind == ZC_FC_SRC_ADD_REG) ? ZC_FC_OP_ADD_REG : ZC_FC_OP_SUB_REG;
            ins->a = nd->a; ins->b = nd->b; ins->c = nd->c;
            last_h = 0u; last_n = 0u; sp--;
        } else if (nd->kind == ZC_FC_SRC_ALLOC_TREE) {
            if (fr->depth == 0u) return ZC_FC_ERR_REGION_ESCAPE;
            if (nd->a >= ZC_FC_MAX_SLOTS) return ZC_FC_ERR_INVALID_ARG;
            if (ctx.tree_reg[nd->a] != ZC_FC_NONE) return ZC_FC_ERR_SLOT_IN_USE;
            uint32_t cnt = 0u;
            ZcFcStatus st = zc_fc_tree_node_count(nd->tree, &cnt);
            if (st != ZC_FC_OK) return st;
            uint32_t bytes = 0u;
            if (!zc_fc_mul_u32(ZC_FC_TREE_NODE_BYTES, cnt, &bytes)) return ZC_FC_ERR_OVERFLOW;
            if (out->len >= ZC_FC_MAX_CODE) return ZC_FC_ERR_CODE_OVERFLOW;
            ZcFcInstr *ins = &out->code[out->len++];
            memset(ins, 0, sizeof(*ins));
            ins->op = ZC_FC_OP_EMIT_TREE; ins->a = nd->a; ins->tree = nd->tree;
            ctx.tree_reg[nd->a] = fr->depth - 1u;
            last_h = bytes; last_n = bytes; sp--;
        } else if (nd->kind == ZC_FC_SRC_ALLOC_GRAPH) {
            if (fr->depth == 0u) return ZC_FC_ERR_REGION_ESCAPE;
            if (nd->a >= ZC_FC_MAX_SLOTS || !nd->graph) return ZC_FC_ERR_INVALID_ARG;
            if (ctx.graph_reg[nd->a] != ZC_FC_NONE) return ZC_FC_ERR_SLOT_IN_USE;
            if (nd->graph->count > ZC_FC_MAX_GRAPH_NODES) return ZC_FC_ERR_BAD_GRAPH;
            if (nd->graph->count > 0u && !nd->graph->nodes) return ZC_FC_ERR_BAD_GRAPH;
            for (uint32_t u = 0u; u < nd->graph->count; ++u) {
                if ((nd->graph->nodes[u].left != ZC_FC_NONE && nd->graph->nodes[u].left >= nd->graph->count) ||
                    (nd->graph->nodes[u].right != ZC_FC_NONE && nd->graph->nodes[u].right >= nd->graph->count)) {
                    return ZC_FC_ERR_BAD_GRAPH;
                }
            }
            uint32_t bytes = 0u;
            if (!zc_fc_mul_u32(ZC_FC_GRAPH_NODE_BYTES, nd->graph->count, &bytes)) return ZC_FC_ERR_OVERFLOW;
            if (out->len >= ZC_FC_MAX_CODE) return ZC_FC_ERR_CODE_OVERFLOW;
            ZcFcInstr *ins = &out->code[out->len++];
            memset(ins, 0, sizeof(*ins));
            ins->op = ZC_FC_OP_EMIT_GRAPH; ins->a = nd->a; ins->graph = nd->graph;
            ctx.graph_reg[nd->a] = fr->depth - 1u;
            last_h = bytes; last_n = bytes; sp--;
        } else if (nd->kind == ZC_FC_SRC_ALLOC_CLOS) {
            if (fr->depth == 0u) return ZC_FC_ERR_REGION_ESCAPE;
            if (nd->a >= ZC_FC_MAX_SLOTS) return ZC_FC_ERR_INVALID_ARG;
            if (ctx.clo_reg[nd->a] != ZC_FC_NONE) return ZC_FC_ERR_SLOT_IN_USE;
            uint32_t cnt = 0u;
            ZcFcStatus st = zc_fc_clos_node_count(nd->clos, &cnt);
            if (st != ZC_FC_OK) return st;
            uint32_t bytes = 0u;
            if (!zc_fc_mul_u32(ZC_FC_CLO_REC_BYTES, cnt, &bytes)) return ZC_FC_ERR_OVERFLOW;
            if (out->len >= ZC_FC_MAX_CODE) return ZC_FC_ERR_CODE_OVERFLOW;
            ZcFcInstr *ins = &out->code[out->len++];
            memset(ins, 0, sizeof(*ins));
            ins->op = ZC_FC_OP_EMIT_CLOS; ins->a = nd->a; ins->clos = nd->clos;
            ctx.clo_reg[nd->a] = fr->depth - 1u;
            last_h = bytes; last_n = bytes; sp--;
        } else if (nd->kind == ZC_FC_SRC_EVAL_TREE) {
            if (nd->a >= ZC_FC_MAX_REGS || nd->b >= ZC_FC_MAX_SLOTS) return ZC_FC_ERR_INVALID_ARG;
            if (ctx.tree_reg[nd->b] == ZC_FC_NONE || ctx.tree_reg[nd->b] >= fr->depth) {
                return ZC_FC_ERR_UNBOUND_SLOT;
            }
            if (out->len >= ZC_FC_MAX_CODE) return ZC_FC_ERR_CODE_OVERFLOW;
            ZcFcInstr *ins = &out->code[out->len++];
            memset(ins, 0, sizeof(*ins));
            ins->op = ZC_FC_OP_TREE_EVAL; ins->a = nd->a; ins->b = nd->b;
            last_h = 0u; last_n = 0u; sp--;
        } else if (nd->kind == ZC_FC_SRC_EVAL_TREE_MAP) {
            if (nd->a >= ZC_FC_MAX_REGS || nd->b >= ZC_FC_MAX_SLOTS || nd->c >= ZC_FC_MAX_SLOTS) {
                return ZC_FC_ERR_INVALID_ARG;
            }
            if (ctx.tree_reg[nd->b] == ZC_FC_NONE || ctx.tree_reg[nd->b] >= fr->depth ||
                ctx.clo_reg[nd->c] == ZC_FC_NONE || ctx.clo_reg[nd->c] >= fr->depth) {
                return ZC_FC_ERR_UNBOUND_SLOT;
            }
            if (out->len >= ZC_FC_MAX_CODE) return ZC_FC_ERR_CODE_OVERFLOW;
            ZcFcInstr *ins = &out->code[out->len++];
            memset(ins, 0, sizeof(*ins));
            ins->op = ZC_FC_OP_TREE_MAP_EVAL; ins->a = nd->a; ins->b = nd->b; ins->c = nd->c;
            last_h = 0u; last_n = 0u; sp--;
        } else if (nd->kind == ZC_FC_SRC_EVAL_GRAPH_REACH) {
            if (nd->a >= ZC_FC_MAX_REGS || nd->b >= ZC_FC_MAX_SLOTS) return ZC_FC_ERR_INVALID_ARG;
            if (ctx.graph_reg[nd->b] == ZC_FC_NONE || ctx.graph_reg[nd->b] >= fr->depth) {
                return ZC_FC_ERR_UNBOUND_SLOT;
            }
            if (out->len >= ZC_FC_MAX_CODE) return ZC_FC_ERR_CODE_OVERFLOW;
            ZcFcInstr *ins = &out->code[out->len++];
            memset(ins, 0, sizeof(*ins));
            ins->op = ZC_FC_OP_GRAPH_REACH_SUM; ins->a = nd->a; ins->b = nd->b; ins->d = nd->d;
            last_h = 0u; last_n = 0u; sp--;
        } else if (nd->kind == ZC_FC_SRC_EVAL_GRAPH_MAP) {
            if (nd->a >= ZC_FC_MAX_REGS || nd->b >= ZC_FC_MAX_SLOTS || nd->c >= ZC_FC_MAX_SLOTS) {
                return ZC_FC_ERR_INVALID_ARG;
            }
            if (ctx.graph_reg[nd->b] == ZC_FC_NONE || ctx.graph_reg[nd->b] >= fr->depth ||
                ctx.clo_reg[nd->c] == ZC_FC_NONE || ctx.clo_reg[nd->c] >= fr->depth) {
                return ZC_FC_ERR_UNBOUND_SLOT;
            }
            if (out->len >= ZC_FC_MAX_CODE) return ZC_FC_ERR_CODE_OVERFLOW;
            ZcFcInstr *ins = &out->code[out->len++];
            memset(ins, 0, sizeof(*ins));
            ins->op = ZC_FC_OP_GRAPH_MAP_REACH;
            ins->a = nd->a; ins->b = nd->b; ins->c = nd->c; ins->d = nd->d;
            last_h = 0u; last_n = 0u; sp--;
        } else if (nd->kind == ZC_FC_SRC_EVAL_CLOS_APPLY) {
            if (nd->a >= ZC_FC_MAX_REGS || nd->b >= ZC_FC_MAX_SLOTS || nd->c >= ZC_FC_MAX_REGS) {
                return ZC_FC_ERR_INVALID_ARG;
            }
            if (ctx.clo_reg[nd->b] == ZC_FC_NONE || ctx.clo_reg[nd->b] >= fr->depth) {
                return ZC_FC_ERR_UNBOUND_SLOT;
            }
            if (out->len >= ZC_FC_MAX_CODE) return ZC_FC_ERR_CODE_OVERFLOW;
            ZcFcInstr *ins = &out->code[out->len++];
            memset(ins, 0, sizeof(*ins));
            ins->op = ZC_FC_OP_CLOS_APPLY; ins->a = nd->a; ins->b = nd->b; ins->c = nd->c;
            last_h = 0u; last_n = 0u; sp--;
        } else if (nd->kind == ZC_FC_SRC_SEQ) {
            if (fr->state == 0u) {
                fr->state = 1u;
                if (sp >= ZC_FC_MAX_PROG_NODES) return ZC_FC_ERR_WORK_OVERFLOW;
                memset(&stk[sp], 0, sizeof(stk[sp]));
                stk[sp].idx = nd->a;
                stk[sp].depth = fr->depth;
                stk[sp].saved_ctx = ctx;
                sp++;
            } else if (fr->state == 1u) {
                fr->h1 = last_h;
                fr->n1 = last_n;
                fr->state = 2u;
                if (sp >= ZC_FC_MAX_PROG_NODES) return ZC_FC_ERR_WORK_OVERFLOW;
                memset(&stk[sp], 0, sizeof(stk[sp]));
                stk[sp].idx = nd->b;
                stk[sp].depth = fr->depth;
                stk[sp].saved_ctx = ctx;
                sp++;
            } else {
                uint32_t sum_h = 0u, sum_n = 0u;
                if (!zc_fc_add_u32(fr->n1, last_h, &sum_h) ||
                    !zc_fc_add_u32(fr->n1, last_n, &sum_n)) {
                    return ZC_FC_ERR_OVERFLOW;
                }
                last_h = (fr->h1 > sum_h) ? fr->h1 : sum_h;
                last_n = sum_n;
                sp--;
            }
        } else if (nd->kind == ZC_FC_SRC_IF_POS) {
            if (nd->a >= ZC_FC_MAX_REGS) return ZC_FC_ERR_INVALID_ARG;
            if (fr->state == 0u) {
                if (out->len >= ZC_FC_MAX_CODE) return ZC_FC_ERR_CODE_OVERFLOW;
                fr->saved_ctx = ctx;
                fr->patch1 = out->len;
                ZcFcInstr *ins = &out->code[out->len++];
                memset(ins, 0, sizeof(*ins));
                ins->op = ZC_FC_OP_JMP_IF_NOT_POS; ins->a = nd->a;
                fr->state = 1u;
                if (sp >= ZC_FC_MAX_PROG_NODES) return ZC_FC_ERR_WORK_OVERFLOW;
                memset(&stk[sp], 0, sizeof(stk[sp]));
                stk[sp].idx = nd->b;
                stk[sp].depth = fr->depth;
                stk[sp].saved_ctx = ctx;
                sp++;
            } else if (fr->state == 1u) {
                fr->h1 = last_h;
                fr->n1 = last_n;
                if (out->len >= ZC_FC_MAX_CODE) return ZC_FC_ERR_CODE_OVERFLOW;
                fr->patch2 = out->len;
                ZcFcInstr *ins = &out->code[out->len++];
                memset(ins, 0, sizeof(*ins));
                ins->op = ZC_FC_OP_JMP;
                out->code[fr->patch1].b = out->len - (fr->patch1 + 1u);
                ctx = fr->saved_ctx;
                fr->state = 2u;
                if (sp >= ZC_FC_MAX_PROG_NODES) return ZC_FC_ERR_WORK_OVERFLOW;
                memset(&stk[sp], 0, sizeof(stk[sp]));
                stk[sp].idx = nd->c;
                stk[sp].depth = fr->depth;
                stk[sp].saved_ctx = ctx;
                sp++;
            } else {
                out->code[fr->patch2].b = out->len - (fr->patch2 + 1u);
                ctx = fr->saved_ctx;
                last_h = (fr->h1 > last_h) ? fr->h1 : last_h;
                last_n = (fr->n1 > last_n) ? fr->n1 : last_n;
                sp--;
            }
        } else if (nd->kind == ZC_FC_SRC_LET_REGION) {
            if (fr->state == 0u) {
                if (fr->depth >= ZC_FC_MAX_FRAMES) return ZC_FC_ERR_STACK_OVERFLOW;
                if (out->len >= ZC_FC_MAX_CODE) return ZC_FC_ERR_CODE_OVERFLOW;
                fr->saved_ctx = ctx;
                ZcFcInstr *ins = &out->code[out->len++];
                memset(ins, 0, sizeof(*ins));
                ins->op = ZC_FC_OP_PUSH_FRAME;
                fr->state = 1u;
                if (sp >= ZC_FC_MAX_PROG_NODES) return ZC_FC_ERR_WORK_OVERFLOW;
                memset(&stk[sp], 0, sizeof(stk[sp]));
                stk[sp].idx = nd->b;
                stk[sp].depth = fr->depth + 1u;
                stk[sp].saved_ctx = ctx;
                sp++;
            } else {
                if (out->len >= ZC_FC_MAX_CODE) return ZC_FC_ERR_CODE_OVERFLOW;
                ZcFcInstr *ins = &out->code[out->len++];
                memset(ins, 0, sizeof(*ins));
                ins->op = ZC_FC_OP_POP_FRAME;
                ctx = fr->saved_ctx; /* non-escape: discard all inner bindings! */
                uint32_t h = 0u;
                if (!zc_fc_add_u32(ZC_FC_FRAME_HDR_BYTES, last_h, &h)) return ZC_FC_ERR_OVERFLOW;
                last_h = h;
                last_n = 0u; /* LIFO stack reuse: net growth = 0! */
                sp--;
            }
        } else {
            return ZC_FC_ERR_INVALID_ARG;
        }
    }

    if (last_h > ZC_FC_MAX_FLAT_CAP) return ZC_FC_ERR_STACK_OVERFLOW;
    out->static_hwm_bytes = last_h;
    out->static_net_bytes = last_n;
    return ZC_FC_OK;
}

/* =========================================================================
 * 6. Flat Byte-Array Virtual Machine (`ZcFcVm`)
 * ========================================================================= */

typedef struct {
    bool     valid;
    bool     revoked;
    uint32_t region_id;
    uint32_t root_off;
    uint32_t node_count;
} ZcFcTreeHandle;

typedef struct {
    bool     valid;
    bool     revoked;
    uint32_t region_id;
    uint32_t base;
    uint32_t num_nodes;
} ZcFcGraphHandle;

typedef struct {
    bool     valid;
    bool     revoked;
    uint32_t region_id;
    uint32_t root_off;
    uint32_t node_count;
} ZcFcClosHandle;

typedef struct {
    ZcFcMem         mem;
    int64_t         regs[ZC_FC_MAX_REGS];
    ZcFcTreeHandle  tree_slots[ZC_FC_MAX_SLOTS];
    ZcFcGraphHandle graph_slots[ZC_FC_MAX_SLOTS];
    ZcFcClosHandle  clo_slots[ZC_FC_MAX_SLOTS];
    uint32_t        pc;
    uint32_t        steps_executed;
} ZcFcVm;

static inline void zc_fc_vm_revoke_slots_from(ZcFcVm *vm, uint32_t min_rid) {
    for (uint32_t s = 0u; s < ZC_FC_MAX_SLOTS; ++s) {
        if (vm->tree_slots[s].valid && vm->tree_slots[s].region_id >= min_rid) {
            vm->tree_slots[s].valid = false;
            vm->tree_slots[s].revoked = true;
        }
        if (vm->graph_slots[s].valid && vm->graph_slots[s].region_id >= min_rid) {
            vm->graph_slots[s].valid = false;
            vm->graph_slots[s].revoked = true;
        }
        if (vm->clo_slots[s].valid && vm->clo_slots[s].region_id >= min_rid) {
            vm->clo_slots[s].valid = false;
            vm->clo_slots[s].revoked = true;
        }
    }
}

static inline ZcFcStatus zc_fc_vm_init(ZcFcVm *vm, uint8_t *buf, uint32_t cap,
                                       ZcFcShadowCell *shadow, uint32_t shadow_len) {
    if (!vm) return ZC_FC_ERR_INVALID_ARG;
    memset(vm, 0, sizeof(*vm));
    return zc_fc_mem_init(&vm->mem, buf, cap, shadow, shadow_len);
}

static inline ZcFcStatus zc_fc_vm_run(ZcFcVm *vm, const ZcFcCompiledProg *prog, uint32_t max_steps) {
    if (!vm || !prog || prog->len > ZC_FC_MAX_CODE) return ZC_FC_ERR_INVALID_ARG;
    while (vm->pc < prog->len) {
        if (vm->steps_executed >= max_steps) return ZC_FC_ERR_CYCLE_OR_FUEL;
        const ZcFcInstr *ins = &prog->code[vm->pc];
        vm->steps_executed++;
        ZcFcStatus st = ZC_FC_OK;

        switch (ins->op) {
            case ZC_FC_OP_PUSH_FRAME:
                st = zc_fc_push_frame(&vm->mem);
                if (st != ZC_FC_OK) return st;
                vm->pc++;
                break;
            case ZC_FC_OP_POP_FRAME:
                st = zc_fc_pop_frame(&vm->mem);
                if (st != ZC_FC_OK) return st;
                zc_fc_vm_revoke_slots_from(vm, vm->mem.frame_depth);
                vm->pc++;
                break;
            case ZC_FC_OP_CONST_I64:
                if (ins->a >= ZC_FC_MAX_REGS) return ZC_FC_ERR_INVALID_ARG;
                vm->regs[ins->a] = ins->imm;
                vm->pc++;
                break;
            case ZC_FC_OP_ADD_REG:
                if (ins->a >= ZC_FC_MAX_REGS || ins->b >= ZC_FC_MAX_REGS || ins->c >= ZC_FC_MAX_REGS) {
                    return ZC_FC_ERR_INVALID_ARG;
                }
                if (!zc_fc_add_i64(vm->regs[ins->b], vm->regs[ins->c], &vm->regs[ins->a])) {
                    return ZC_FC_ERR_OVERFLOW;
                }
                vm->pc++;
                break;
            case ZC_FC_OP_SUB_REG:
                if (ins->a >= ZC_FC_MAX_REGS || ins->b >= ZC_FC_MAX_REGS || ins->c >= ZC_FC_MAX_REGS) {
                    return ZC_FC_ERR_INVALID_ARG;
                }
                if (!zc_fc_sub_i64(vm->regs[ins->b], vm->regs[ins->c], &vm->regs[ins->a])) {
                    return ZC_FC_ERR_OVERFLOW;
                }
                vm->pc++;
                break;
            case ZC_FC_OP_EMIT_TREE: {
                if (ins->a >= ZC_FC_MAX_SLOTS) return ZC_FC_ERR_INVALID_ARG;
                uint32_t root_off = 0u, cnt = 0u;
                st = zc_fc_emit_tree_flat(&vm->mem, ins->tree, &root_off, &cnt);
                if (st != ZC_FC_OK) return st;
                vm->tree_slots[ins->a].valid = true;
                vm->tree_slots[ins->a].revoked = false;
                vm->tree_slots[ins->a].region_id = vm->mem.frame_depth - 1u;
                vm->tree_slots[ins->a].root_off = root_off;
                vm->tree_slots[ins->a].node_count = cnt;
                vm->pc++;
                break;
            }
            case ZC_FC_OP_EMIT_GRAPH: {
                if (ins->a >= ZC_FC_MAX_SLOTS || !ins->graph) return ZC_FC_ERR_INVALID_ARG;
                uint32_t base = 0u;
                st = zc_fc_emit_graph_flat(&vm->mem, ins->graph, &base);
                if (st != ZC_FC_OK) return st;
                vm->graph_slots[ins->a].valid = true;
                vm->graph_slots[ins->a].revoked = false;
                vm->graph_slots[ins->a].region_id = vm->mem.frame_depth - 1u;
                vm->graph_slots[ins->a].base = base;
                vm->graph_slots[ins->a].num_nodes = ins->graph->count;
                vm->pc++;
                break;
            }
            case ZC_FC_OP_EMIT_CLOS: {
                if (ins->a >= ZC_FC_MAX_SLOTS) return ZC_FC_ERR_INVALID_ARG;
                uint32_t root_off = 0u, cnt = 0u;
                st = zc_fc_emit_clos_flat(&vm->mem, ins->clos, &root_off, &cnt);
                if (st != ZC_FC_OK) return st;
                vm->clo_slots[ins->a].valid = true;
                vm->clo_slots[ins->a].revoked = false;
                vm->clo_slots[ins->a].region_id = vm->mem.frame_depth - 1u;
                vm->clo_slots[ins->a].root_off = root_off;
                vm->clo_slots[ins->a].node_count = cnt;
                vm->pc++;
                break;
            }
            case ZC_FC_OP_TREE_EVAL: {
                if (ins->a >= ZC_FC_MAX_REGS || ins->b >= ZC_FC_MAX_SLOTS) {
                    return ZC_FC_ERR_INVALID_ARG;
                }
                if (!vm->tree_slots[ins->b].valid) {
                    return vm->tree_slots[ins->b].revoked ? ZC_FC_ERR_UAF : ZC_FC_ERR_UNBOUND_SLOT;
                }
                if (vm->tree_slots[ins->b].region_id >= vm->mem.frame_depth) {
                    return ZC_FC_ERR_UAF;
                }
                int64_t res = 0;
                st = zc_fc_eval_tree_flat(&vm->mem, vm->tree_slots[ins->b].root_off, false, 0u, &res);
                if (st != ZC_FC_OK) return st;
                vm->regs[ins->a] = res;
                vm->pc++;
                break;
            }
            case ZC_FC_OP_TREE_MAP_EVAL: {
                if (ins->a >= ZC_FC_MAX_REGS || ins->b >= ZC_FC_MAX_SLOTS || ins->c >= ZC_FC_MAX_SLOTS) {
                    return ZC_FC_ERR_INVALID_ARG;
                }
                if (!vm->tree_slots[ins->b].valid) {
                    return vm->tree_slots[ins->b].revoked ? ZC_FC_ERR_UAF : ZC_FC_ERR_UNBOUND_SLOT;
                }
                if (!vm->clo_slots[ins->c].valid) {
                    return vm->clo_slots[ins->c].revoked ? ZC_FC_ERR_UAF : ZC_FC_ERR_UNBOUND_SLOT;
                }
                if (vm->tree_slots[ins->b].region_id >= vm->mem.frame_depth ||
                    vm->clo_slots[ins->c].region_id >= vm->mem.frame_depth) {
                    return ZC_FC_ERR_UAF;
                }
                int64_t res = 0;
                st = zc_fc_eval_tree_flat(&vm->mem, vm->tree_slots[ins->b].root_off, true,
                                          vm->clo_slots[ins->c].root_off, &res);
                if (st != ZC_FC_OK) return st;
                vm->regs[ins->a] = res;
                vm->pc++;
                break;
            }
            case ZC_FC_OP_GRAPH_REACH_SUM: {
                if (ins->a >= ZC_FC_MAX_REGS || ins->b >= ZC_FC_MAX_SLOTS) {
                    return ZC_FC_ERR_INVALID_ARG;
                }
                if (!vm->graph_slots[ins->b].valid) {
                    return vm->graph_slots[ins->b].revoked ? ZC_FC_ERR_UAF : ZC_FC_ERR_UNBOUND_SLOT;
                }
                if (vm->graph_slots[ins->b].region_id >= vm->mem.frame_depth) {
                    return ZC_FC_ERR_UAF;
                }
                int64_t res = 0;
                st = zc_fc_eval_graph_flat(&vm->mem, vm->graph_slots[ins->b].base,
                                           vm->graph_slots[ins->b].num_nodes, ins->d, false, 0u, &res);
                if (st != ZC_FC_OK) return st;
                vm->regs[ins->a] = res;
                vm->pc++;
                break;
            }
            case ZC_FC_OP_GRAPH_MAP_REACH: {
                if (ins->a >= ZC_FC_MAX_REGS || ins->b >= ZC_FC_MAX_SLOTS || ins->c >= ZC_FC_MAX_SLOTS) {
                    return ZC_FC_ERR_INVALID_ARG;
                }
                if (!vm->graph_slots[ins->b].valid) {
                    return vm->graph_slots[ins->b].revoked ? ZC_FC_ERR_UAF : ZC_FC_ERR_UNBOUND_SLOT;
                }
                if (!vm->clo_slots[ins->c].valid) {
                    return vm->clo_slots[ins->c].revoked ? ZC_FC_ERR_UAF : ZC_FC_ERR_UNBOUND_SLOT;
                }
                if (vm->graph_slots[ins->b].region_id >= vm->mem.frame_depth ||
                    vm->clo_slots[ins->c].region_id >= vm->mem.frame_depth) {
                    return ZC_FC_ERR_UAF;
                }
                int64_t res = 0;
                st = zc_fc_eval_graph_flat(&vm->mem, vm->graph_slots[ins->b].base,
                                           vm->graph_slots[ins->b].num_nodes, ins->d,
                                           true, vm->clo_slots[ins->c].root_off, &res);
                if (st != ZC_FC_OK) return st;
                vm->regs[ins->a] = res;
                vm->pc++;
                break;
            }
            case ZC_FC_OP_CLOS_APPLY: {
                if (ins->a >= ZC_FC_MAX_REGS || ins->b >= ZC_FC_MAX_SLOTS || ins->c >= ZC_FC_MAX_REGS) {
                    return ZC_FC_ERR_INVALID_ARG;
                }
                if (!vm->clo_slots[ins->b].valid) {
                    return vm->clo_slots[ins->b].revoked ? ZC_FC_ERR_UAF : ZC_FC_ERR_UNBOUND_SLOT;
                }
                if (vm->clo_slots[ins->b].region_id >= vm->mem.frame_depth) {
                    return ZC_FC_ERR_UAF;
                }
                int64_t res = 0;
                st = zc_fc_eval_clos_flat(&vm->mem, vm->clo_slots[ins->b].root_off, vm->regs[ins->c], &res);
                if (st != ZC_FC_OK) return st;
                vm->regs[ins->a] = res;
                vm->pc++;
                break;
            }
            case ZC_FC_OP_JMP_IF_NOT_POS:
                if (ins->a >= ZC_FC_MAX_REGS) return ZC_FC_ERR_INVALID_ARG;
                if (vm->regs[ins->a] > 0) {
                    vm->pc++;
                } else {
                    uint32_t next_pc = 0u;
                    if (!zc_fc_add_u32(vm->pc + 1u, ins->b, &next_pc) || next_pc > prog->len) {
                        return ZC_FC_ERR_CORRUPT_OFFSET;
                    }
                    vm->pc = next_pc;
                }
                break;
            case ZC_FC_OP_JMP: {
                uint32_t next_pc = 0u;
                if (!zc_fc_add_u32(vm->pc + 1u, ins->b, &next_pc) || next_pc > prog->len) {
                    return ZC_FC_ERR_CORRUPT_OFFSET;
                }
                vm->pc = next_pc;
                break;
            }
            default:
                return ZC_FC_ERR_INVALID_ARG;
        }
    }
    return ZC_FC_OK;
}

#ifdef __cplusplus
}
#endif

#endif /* ZCVID_CERTIFIED_FLAT_COMP_H */
