/*
 * zc_structured_concurrency.h - Brique 7: Zero-Copy Structured Concurrency
 *   1. 64-bit Packed Wire Extent & Linear Handle (`ZcOwnedExtent`, anti-tearing)
 *   2. Static Concurrent Type Checker (`HasTypeConc d_ro d`, zero `'a` lifetimes)
 *   3. Lexical Fork-Join Runtime (`ZcFjPool`, `zc_fj_parallel`, 4-state `_Alignas(128)`
 *      latch, inline sequential fallback, frozen `shared_rs`)
 *   4. Wait-Free SPSC Channel over `S¹` (`ZcSpscChan`, `<= 4` steps, sandwich cache,
 *      0 CAS, 0 FAA, `_Alignas(128)` for Apple M1 L2 128B cache lines) + 32-bit wrap helper
 *   5. Canonical Wait-Free MPSC (`ZcMpscWfChan`: `P`-Sharded SPSC, `O(1)` push / `O(P)` pop,
 *      `rr = (found_pid + 1) % P` zero-starvation round-robin)
 *   6. Opt-In Lock-Free / HOL-Stalling MPSC (`ZcMpscLfRing`: Vyukov `S¹` sequenced ring,
 *      explicitly labeled lock-free push & `ZC_CONC_ERR_BUSY` HOL-stalling pop)
 *   7. Owner-Segregated Anti-ABA Ping-Pong Zero-Copy Pool (`ZcPingPongPool` + `RetRing`,
 *      0 CAS, 0 Treiber ABA, QTT `1` 5-state conservation, `nextGen 65535 -> 1`, DMA pin guard)
 *
 * Strictly ISO C11 (`<stdatomic.h>`, `<stdalign.h>`, `<pthread.h>`):
 *   - ZERO `malloc`/`calloc`/`realloc`/`free`
 *   - ZERO floats / doubles
 *   - ZERO raw struct casts inside `uint8_t[]` (`memcpy` only)
 *   - Mirrors `lean4/ZcStructuredConcurrency.lean` 1-to-1
 */

#ifndef ZCVID_STRUCTURED_CONCURRENCY_H
#define ZCVID_STRUCTURED_CONCURRENCY_H

#if !defined(_POSIX_C_SOURCE)
#define _POSIX_C_SOURCE 200809L
#endif

#include <pthread.h>
#include <sched.h>
#include <stdalign.h>
#include <stdatomic.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <string.h>

#include "zcrudp_dma_wrap.h"
#include "zc_aara_stack.h"
#include "zc_region_dps.h"

#ifdef __cplusplus
extern "C" {
#endif

/* =========================================================================
 * 0. Hardware & ABI Compile-Time Assertions
 * ========================================================================= */

#define ZC_CACHELINE_ALIGN    128u
#define ZC_FJ_MAX_WORKERS     16u
#define ZC_FJ_SCRATCH_BYTES   4096u
#define ZC_MPSC_MAX_P         16u
#define ZC_PP_MAX_SHARD_PAGES 64u
#define ZC_CONC_MAX_CAP       (1u << 30u)

/** Stride in bytes between adjacent producer lanes in a flat slot buffer,
    rounded up to a multiple of `ZC_CACHELINE_ALIGN` (128 B) so small rings
    (`cap < 16`) never suffer Apple M1 L2 cache-line false sharing. */
#define ZC_CONC_LANE_STRIDE_BYTES(cap) \
    ((((size_t)(cap) * sizeof(uint64_t)) + (size_t)ZC_CACHELINE_ALIGN - 1u) & \
     ~((size_t)ZC_CACHELINE_ALIGN - 1u))

_Static_assert(ATOMIC_LLONG_LOCK_FREE == 2,
               "64-bit atomics must be hardware lock-free");
_Static_assert(ATOMIC_INT_LOCK_FREE == 2,
               "32-bit atomics must be hardware lock-free");
_Static_assert(sizeof(zcrudp_page_extent_s) == 12u,
               "zcrudp_page_extent_s ABI must remain 12 bytes");

typedef enum {
    ZC_CONC_OK                 = 0,
    ZC_CONC_ERR_INVALID_ARG    = -1,
    ZC_CONC_ERR_FULL           = -2,
    ZC_CONC_ERR_EMPTY          = -3,
    ZC_CONC_ERR_BUSY           = -4, /* Vyukov HOL-blocking under preempted producer */
    ZC_CONC_ERR_TOKEN_INACTIVE = -5, /* Linear QTT 1 violation: double-send/use */
    ZC_CONC_ERR_STALE_EXTENT   = -6, /* Anti-ABA generation mismatch or gen == 0 */
    ZC_CONC_ERR_OVERLAP        = -7, /* Shared slice overlaps writable cursor span */
    ZC_CONC_ERR_CAPACITY       = -8, /* Capacity not power-of-two in [2, 2^30] or OOB */
    ZC_CONC_ERR_DMA_PINNED     = -9, /* io_refs > 0 blocks page drain/reclaim */
    ZC_CONC_ERR_THREAD_INIT    = -10,
    ZC_CONC_ERR_REGION         = -11,
    ZC_CONC_ERR_TASK_FAILED    = -12
} ZcConcStatus;

static inline bool zc_conc_is_pow2_u32(uint32_t x) {
    return (x >= 2u) && (x <= ZC_CONC_MAX_CAP) && ((x & (x - 1u)) == 0u);
}

/** 16-bit anti-ABA generation increment matching Lean `nextGen`:
    wraps `65535 -> 1`, strictly skipping `0` (invalid sentinel). */
static inline uint16_t zc_conc_next_gen(uint16_t g) {
    return (g == 0u || g == 65535u) ? 1u : (uint16_t)(g + 1u);
}

/* =========================================================================
 * 1. Canonical 64-Bit Wire Extent (Anti-Tearing) & Linear Handle
 *    Bit layout: [15:0] page_id | [31:16] offset | [47:32] len | [63:48] gen
 * ========================================================================= */

typedef struct {
    zcrudp_page_extent_s ext;
    uint8_t active; /* 1 = live linear QTT token, 0 = consumed/moved */
    uint8_t _pad[3];
} ZcOwnedExtent;

_Static_assert(sizeof(ZcOwnedExtent) == 16u, "ZcOwnedExtent must be 16 bytes");

static inline bool zc_extent_fields_valid(uint16_t offset, uint16_t len, uint16_t gen) {
    if (gen == 0u || len == 0u) return false;
    if ((uint32_t)offset + (uint32_t)len > ZCRUDP_PAGE_SIZE) return false;
    return true;
}

static inline uint64_t zc_pack_extent(uint16_t page_id, uint16_t offset,
                                      uint16_t len, uint16_t gen) {
    return ((uint64_t)page_id) |
           ((uint64_t)offset << 16u) |
           ((uint64_t)len << 32u) |
           ((uint64_t)gen << 48u);
}

static inline bool zc_unpack_extent(uint64_t raw, zcrudp_page_extent_s *out_ext) {
    if (!out_ext) return false;
    uint16_t page_id = (uint16_t)(raw & 0xFFFFu);
    uint16_t offset  = (uint16_t)((raw >> 16u) & 0xFFFFu);
    uint16_t len     = (uint16_t)((raw >> 32u) & 0xFFFFu);
    uint16_t gen     = (uint16_t)((raw >> 48u) & 0xFFFFu);
    if (!zc_extent_fields_valid(offset, len, gen)) {
        return false;
    }
    out_ext->page_id   = page_id;
    out_ext->offset    = offset;
    out_ext->len       = len;
    out_ext->gen       = gen;
    out_ext->_reserved = 0u;
    return true;
}

/* =========================================================================
 * 2. Static Concurrent Type Checker (`HasTypeConc d_ro d`, Zero `'a`)
 *    Extends Brique 1 AST with `ZC_CONC_EXPR_PARALLEL` setting `alloc_min = d`
 * ========================================================================= */

#define ZC_CONC_EXPR_PARALLEL 100u

static inline ZcRdStatus zc_conc_typecheck_rec(
    ZcRdProgram *p,
    uint32_t alloc_min,
    uint32_t depth,
    ZcRdCtx *ctx,
    uint32_t expr_id,
    uint32_t rec_depth,
    bool erased,
    uint32_t *out_tid,
    ZcRdCheckResult *res)
{
    if (!p || !ctx || !out_tid || !res || expr_id >= p->node_count ||
        rec_depth >= ZC_RD_MAX_NODES || alloc_min > depth) {
        return ZC_RD_ERR_INVALID_ARG;
    }
    if (!erased && depth > res->max_depth_seen) res->max_depth_seen = depth;
    const ZcRdExpr e = p->nodes[expr_id];

    if ((uint32_t)e.kind == ZC_CONC_EXPR_PARALLEL) {
        uint32_t tl = ZC_RD_NONE, tr = ZC_RD_NONE;
        /* Freeze ancestor frames: alloc_min := depth inside both branches. */
        ZcRdStatus st = zc_conc_typecheck_rec(p, depth, depth, ctx, e.a,
                                              rec_depth + 1u, erased, &tl, res);
        if (st != ZC_RD_OK) return st;
        st = zc_conc_typecheck_rec(p, depth, depth, ctx, e.b,
                                   rec_depth + 1u, erased, &tr, res);
        if (st != ZC_RD_OK) return st;
        uint32_t tp = zc_rd_ty_pair(p, tl, tr);
        if (tp == ZC_RD_NONE) return ZC_RD_ERR_CAPACITY;
        *out_tid = tp;
        return ZC_RD_OK;
    }

    switch (e.kind) {
        case ZC_EXPR_UNIT: {
            uint32_t tu = zc_rd_ty_unit(p);
            if (tu == ZC_RD_NONE) return ZC_RD_ERR_CAPACITY;
            *out_tid = tu;
            return ZC_RD_OK;
        }
        case ZC_EXPR_LIT: {
            uint32_t ti = zc_rd_ty_int(p);
            if (ti == ZC_RD_NONE) return ZC_RD_ERR_CAPACITY;
            *out_tid = ti;
            return ZC_RD_OK;
        }
        case ZC_EXPR_VAR: {
            if (e.a >= ctx->len) return ZC_RD_ERR_INVALID_ARG;
            uint32_t slot = ctx->len - 1u - e.a;
            ZcRdCtxEntry *ent = &ctx->entries[slot];
            if (ent->orig_mult == ZC_MULT_ZERO) {
                return ZC_RD_ERR_ERASED_USE;
            }
            if (ent->rem_mult == ZC_MULT_ZERO) {
                return ZC_RD_ERR_LINEAR_DUPLICATE;
            }
            if (!zc_rd_type_wf_in(p, ent->type_id, depth)) {
                return ZC_RD_ERR_REGION_OOB;
            }
            if (ent->rem_mult == ZC_MULT_ONE) {
                ent->rem_mult = ZC_MULT_ZERO;
            }
            *out_tid = ent->type_id;
            return ZC_RD_OK;
        }
        case ZC_EXPR_PAIR: {
            uint32_t t1 = ZC_RD_NONE, t2 = ZC_RD_NONE;
            ZcRdStatus st = zc_conc_typecheck_rec(p, alloc_min, depth, ctx, e.a,
                                                  rec_depth + 1u, erased, &t1, res);
            if (st != ZC_RD_OK) return st;
            st = zc_conc_typecheck_rec(p, alloc_min, depth, ctx, e.b,
                                       rec_depth + 1u, erased, &t2, res);
            if (st != ZC_RD_OK) return st;
            uint32_t tp = zc_rd_ty_pair(p, t1, t2);
            if (tp == ZC_RD_NONE) return ZC_RD_ERR_CAPACITY;
            *out_tid = tp;
            return ZC_RD_OK;
        }
        case ZC_EXPR_LET_VAL: {
            if (!zc_mult_is_valid(e.mult1)) return ZC_RD_ERR_INVALID_ARG;
            uint32_t t1 = ZC_RD_NONE, t2 = ZC_RD_NONE;
            ZcRdCtx saved;
            bool masked = (zc_mult_cbv_scale(e.mult1) == ZC_MULT_ZERO);
            if (masked) {
                /* Erased 0-binding: Gamma = 0*Gamma1 + Gamma2.
                   Mask outer context to MANY while preserving strict linear
                   checking of any inner bindings created inside e.a! */
                saved = *ctx;
                for (uint32_t i = 0u; i < ctx->len; ++i) {
                    ctx->entries[i].orig_mult = ZC_MULT_MANY;
                    ctx->entries[i].rem_mult  = ZC_MULT_MANY;
                }
            }
            ZcRdStatus st = zc_conc_typecheck_rec(p, alloc_min, depth, ctx, e.a,
                                                  rec_depth + 1u, erased || masked, &t1, res);
            if (masked) {
                *ctx = saved;
            }
            if (st != ZC_RD_OK) return st;
            st = zc_rd_check_mult_allowed(p, e.mult1, t1);
            if (st != ZC_RD_OK) return st;
            if (ctx->len >= ZC_RD_MAX_CTX) return ZC_RD_ERR_CAPACITY;
            uint32_t slot = ctx->len++;
            ctx->entries[slot].orig_mult = e.mult1;
            ctx->entries[slot].rem_mult  = e.mult1;
            ctx->entries[slot].type_id   = t1;
            st = zc_conc_typecheck_rec(p, alloc_min, depth, ctx, e.b,
                                       rec_depth + 1u, erased, &t2, res);
            ZcMult rem = ctx->entries[slot].rem_mult;
            ctx->len--;
            if (st != ZC_RD_OK) return st;
            if (!zc_mult_discardable(rem)) return ZC_RD_ERR_LINEAR_DROP;
            *out_tid = t2;
            return ZC_RD_OK;
        }
        case ZC_EXPR_LET_PAIR: {
            if (!zc_mult_is_valid(e.mult1) || !zc_mult_is_valid(e.mult2)) {
                return ZC_RD_ERR_INVALID_ARG;
            }
            uint32_t tp = ZC_RD_NONE, t3 = ZC_RD_NONE;
            ZcRdCtx saved;
            bool masked = (zc_mult_cbv_scale(zc_mult_add(e.mult1, e.mult2)) == ZC_MULT_ZERO);
            if (masked) {
                saved = *ctx;
                for (uint32_t i = 0u; i < ctx->len; ++i) {
                    ctx->entries[i].orig_mult = ZC_MULT_MANY;
                    ctx->entries[i].rem_mult  = ZC_MULT_MANY;
                }
            }
            ZcRdStatus st = zc_conc_typecheck_rec(p, alloc_min, depth, ctx, e.a,
                                                  rec_depth + 1u, erased || masked, &tp, res);
            if (masked) {
                *ctx = saved;
            }
            if (st != ZC_RD_OK) return st;
            if (p->types[tp].kind != ZC_TY_PAIR) return ZC_RD_ERR_TYPE_MISMATCH;
            uint32_t t1 = p->types[tp].left;
            uint32_t t2 = p->types[tp].right;
            st = zc_rd_check_mult_allowed(p, e.mult1, t1);
            if (st != ZC_RD_OK) return st;
            st = zc_rd_check_mult_allowed(p, e.mult2, t2);
            if (st != ZC_RD_OK) return st;
            if (ctx->len + 2u > ZC_RD_MAX_CTX) return ZC_RD_ERR_CAPACITY;
            /* Match Lean De Bruijn convention: var 0 = first (t1), var 1 = second (t2). */
            uint32_t slot2 = ctx->len++;
            ctx->entries[slot2].orig_mult = e.mult2;
            ctx->entries[slot2].rem_mult  = e.mult2;
            ctx->entries[slot2].type_id   = t2;
            uint32_t slot1 = ctx->len++;
            ctx->entries[slot1].orig_mult = e.mult1;
            ctx->entries[slot1].rem_mult  = e.mult1;
            ctx->entries[slot1].type_id   = t1;
            st = zc_conc_typecheck_rec(p, alloc_min, depth, ctx, e.b,
                                       rec_depth + 1u, erased, &t3, res);
            ZcMult rem1 = ctx->entries[slot1].rem_mult;
            ZcMult rem2 = ctx->entries[slot2].rem_mult;
            ctx->len -= 2u;
            if (st != ZC_RD_OK) return st;
            if (!zc_mult_discardable(rem1) || !zc_mult_discardable(rem2)) {
                return ZC_RD_ERR_LINEAR_DROP;
            }
            *out_tid = t3;
            return ZC_RD_OK;
        }
        case ZC_EXPR_LET_REGION: {
            if (depth >= ZC_RD_MAX_DEPTH) return ZC_RD_ERR_CAPACITY;
            uint32_t prev_req = res->region_words_required[depth];
            if (!erased) {
                res->region_words_required[depth] = 0u;
            }
            uint32_t tbody = ZC_RD_NONE;
            ZcRdStatus st = zc_conc_typecheck_rec(p, alloc_min, depth + 1u, ctx, e.b,
                                                  rec_depth + 1u, erased, &tbody, res);
            uint32_t inner_req = 0u;
            if (!erased) {
                inner_req = res->region_words_required[depth];
                res->region_words_required[depth] = (inner_req > prev_req) ? inner_req : prev_req;
            }
            if (st != ZC_RD_OK) return st;
            if (!zc_rd_type_wf_in(p, tbody, depth)) return ZC_RD_ERR_REGION_ESCAPE;
            if (!erased && inner_req > e.a) return ZC_RD_ERR_OOM;
            *out_tid = tbody;
            return ZC_RD_OK;
        }
        case ZC_EXPR_ALLOC_CURSOR: {
            /* Dual-depth guard `alloc_min <= rho < depth`: forbids concurrent outer alloc! */
            if (e.a < alloc_min || e.a >= depth) return ZC_RD_ERR_REGION_OOB;
            if (!erased && e.a < ZC_RD_MAX_DEPTH) {
                if (UINT32_MAX - res->region_words_required[e.a] < e.b) {
                    return ZC_RD_ERR_OOM;
                }
                res->region_words_required[e.a] += e.b;
            }
            uint32_t tc = zc_rd_ty_cursor(p, e.a, e.b, 0u);
            if (tc == ZC_RD_NONE) return ZC_RD_ERR_CAPACITY;
            *out_tid = tc;
            return ZC_RD_OK;
        }
        case ZC_EXPR_WRITE_CURSOR: {
            uint32_t tc = ZC_RD_NONE, tv = ZC_RD_NONE;
            ZcRdStatus st = zc_conc_typecheck_rec(p, alloc_min, depth, ctx, e.a,
                                                  rec_depth + 1u, erased, &tc, res);
            if (st != ZC_RD_OK) return st;
            if (p->types[tc].kind != ZC_TY_CURSOR) return ZC_RD_ERR_TYPE_MISMATCH;
            st = zc_conc_typecheck_rec(p, alloc_min, depth, ctx, e.b,
                                       rec_depth + 1u, erased, &tv, res);
            if (st != ZC_RD_OK) return st;
            if (p->types[tv].kind != ZC_TY_INT) return ZC_RD_ERR_TYPE_MISMATCH;
            ZcRdType ct = p->types[tc];
            if (ct.written >= ct.cap) return ZC_RD_ERR_CURSOR_OVERFLOW;
            uint32_t tnext = zc_rd_ty_cursor(p, ct.region, ct.cap, ct.written + 1u);
            if (tnext == ZC_RD_NONE) return ZC_RD_ERR_CAPACITY;
            *out_tid = tnext;
            return ZC_RD_OK;
        }
        case ZC_EXPR_SPLIT_CURSOR: {
            uint32_t tc = ZC_RD_NONE;
            ZcRdStatus st = zc_conc_typecheck_rec(p, alloc_min, depth, ctx, e.a,
                                                  rec_depth + 1u, erased, &tc, res);
            if (st != ZC_RD_OK) return st;
            if (p->types[tc].kind != ZC_TY_CURSOR) return ZC_RD_ERR_TYPE_MISMATCH;
            ZcRdType ct = p->types[tc];
            if (e.b > ct.cap - ct.written) return ZC_RD_ERR_CURSOR_OVERFLOW;
            uint32_t rem = ct.cap - ct.written - e.b;
            uint32_t tl = zc_rd_ty_cursor(p, ct.region, e.b, 0u);
            uint32_t tr = zc_rd_ty_cursor(p, ct.region, rem, 0u);
            uint32_t tp = zc_rd_ty_pair(p, tl, tr);
            if (tp == ZC_RD_NONE) return ZC_RD_ERR_CAPACITY;
            *out_tid = tp;
            return ZC_RD_OK;
        }
        case ZC_EXPR_SEAL_CURSOR: {
            uint32_t tc = ZC_RD_NONE;
            ZcRdStatus st = zc_conc_typecheck_rec(p, alloc_min, depth, ctx, e.a,
                                                  rec_depth + 1u, erased, &tc, res);
            if (st != ZC_RD_OK) return st;
            if (p->types[tc].kind != ZC_TY_CURSOR) return ZC_RD_ERR_TYPE_MISMATCH;
            ZcRdType ct = p->types[tc];
            uint32_t tp = zc_rd_ty_packed(p, ct.region, ct.written);
            if (tp == ZC_RD_NONE) return ZC_RD_ERR_CAPACITY;
            *out_tid = tp;
            return ZC_RD_OK;
        }
        case ZC_EXPR_READ_PACKED: {
            uint32_t tr = ZC_RD_NONE;
            ZcRdStatus st = zc_conc_typecheck_rec(p, alloc_min, depth, ctx, e.a,
                                                  rec_depth + 1u, erased, &tr, res);
            if (st != ZC_RD_OK) return st;
            if (p->types[tr].kind != ZC_TY_PACKED) return ZC_RD_ERR_TYPE_MISMATCH;
            if (e.b >= p->types[tr].cap) return ZC_RD_ERR_READ_OOB;
            uint32_t ti = zc_rd_ty_int(p);
            if (ti == ZC_RD_NONE) return ZC_RD_ERR_CAPACITY;
            *out_tid = ti;
            return ZC_RD_OK;
        }
        default:
            return ZC_RD_ERR_INVALID_ARG;
    }
}

static inline uint32_t zc_conc_expr_parallel(ZcRdProgram *p, uint32_t e_left, uint32_t e_right) {
    ZcRdExpr e;
    memset(&e, 0, sizeof(e));
    e.kind = (ZcRdExprKind)ZC_CONC_EXPR_PARALLEL;
    e.a = e_left;
    e.b = e_right;
    return zc_rd_add_expr(p, e);
}

static inline ZcRdStatus zc_conc_typecheck(
    ZcRdProgram *p,
    uint32_t init_depth,
    const ZcMult *init_mults,
    const uint32_t *init_types,
    uint32_t init_ctx_len,
    uint32_t root_expr_id,
    ZcRdCheckResult *out_res)
{
    if (!p || !out_res || init_ctx_len > ZC_RD_MAX_CTX || init_depth > ZC_RD_MAX_DEPTH) {
        return ZC_RD_ERR_INVALID_ARG;
    }
    memset(out_res, 0, sizeof(*out_res));
    out_res->out_type_id = ZC_RD_NONE;
    ZcRdCtx ctx;
    memset(&ctx, 0, sizeof(ctx));
    ctx.len = init_ctx_len;
    for (uint32_t i = 0u; i < init_ctx_len; ++i) {
        if (!init_mults || !init_types) return ZC_RD_ERR_INVALID_ARG;
        if (init_types[i] >= p->type_count) return ZC_RD_ERR_INVALID_ARG;
        if (!zc_rd_type_wf_in(p, init_types[i], init_depth)) return ZC_RD_ERR_REGION_OOB;
        ZcRdStatus ms = zc_rd_check_mult_allowed(p, init_mults[i], init_types[i]);
        if (ms != ZC_RD_OK) return ms;
        uint32_t slot = init_ctx_len - 1u - i;
        ctx.entries[slot].orig_mult = init_mults[i];
        ctx.entries[slot].rem_mult  = init_mults[i];
        ctx.entries[slot].type_id   = init_types[i];
    }
    uint32_t tid = ZC_RD_NONE;
    ZcRdStatus st = zc_conc_typecheck_rec(p, 0u, init_depth, &ctx, root_expr_id,
                                          0u, false, &tid, out_res);
    if (st != ZC_RD_OK) return st;
    for (uint32_t i = 0u; i < ctx.len; ++i) {
        if (!zc_mult_discardable(ctx.entries[i].rem_mult)) return ZC_RD_ERR_LINEAR_DROP;
    }
    out_res->out_type_id = tid;
    return ZC_RD_OK;
}

/* =========================================================================
 * 3. Lexical Fork-Join Runtime (`ZcFjPool`, `zc_fj_parallel`)
 *    - Static POSIX pthread worker pool (zero malloc)
 *    - 4-state `_Alignas(128)` latch: IDLE(0) -> CLAIMED(1) -> READY(2) -> DONE(3)
 *    - Frozen `shared_rs` during [t_fork, t_join]; workers use `ZcParWriteView`,
 *      `ZcParReadView` (memcpy-only) and private `scratch_rs`
 *    - Automatic inline sequential fallback when pool is saturated (zero deadlock)
 * ========================================================================= */

typedef struct {
    uint8_t *buf;
    size_t   abs_start;
    size_t   abs_cur;
    size_t   abs_lim;
} ZcParWriteView;

typedef struct {
    const uint8_t *buf;
    size_t         abs_start;
    size_t         len_bytes;
    uint8_t        valid;
    uint8_t        _pad[7];
} ZcParReadView;

static inline ZcConcStatus zc_par_write_u32(ZcParWriteView *v, uint32_t val) {
    if (!v || !v->buf) return ZC_CONC_ERR_INVALID_ARG;
    if (v->abs_lim - v->abs_cur < 4u) return ZC_CONC_ERR_CAPACITY;
    memcpy(v->buf + v->abs_cur, &val, sizeof(val));
    v->abs_cur += 4u;
    return ZC_CONC_OK;
}

static inline ZcConcStatus zc_par_write_i64(ZcParWriteView *v, int64_t val) {
    if (!v || !v->buf) return ZC_CONC_ERR_INVALID_ARG;
    if (v->abs_lim - v->abs_cur < 8u) return ZC_CONC_ERR_CAPACITY;
    memcpy(v->buf + v->abs_cur, &val, sizeof(val));
    v->abs_cur += 8u;
    return ZC_CONC_OK;
}

static inline ZcConcStatus zc_par_read_u32(const ZcParReadView *v, uint32_t rel_off,
                                           uint32_t *out_val) {
    if (!v || !v->valid || !v->buf || !out_val) return ZC_CONC_ERR_INVALID_ARG;
    if ((size_t)rel_off > v->len_bytes || v->len_bytes - (size_t)rel_off < 4u) {
        return ZC_CONC_ERR_CAPACITY;
    }
    memcpy(out_val, v->buf + v->abs_start + (size_t)rel_off, sizeof(*out_val));
    return ZC_CONC_OK;
}

static inline ZcConcStatus zc_par_read_i64(const ZcParReadView *v, uint32_t rel_off,
                                           int64_t *out_val) {
    if (!v || !v->valid || !v->buf || !out_val) return ZC_CONC_ERR_INVALID_ARG;
    if ((size_t)rel_off > v->len_bytes || v->len_bytes - (size_t)rel_off < 8u) {
        return ZC_CONC_ERR_CAPACITY;
    }
    memcpy(out_val, v->buf + v->abs_start + (size_t)rel_off, sizeof(*out_val));
    return ZC_CONC_OK;
}

typedef ZcConcStatus (*ZcFjBranchFn)(
    ZcParWriteView *write_view,
    const ZcParReadView *shared_read_view,
    ZcRegionStack *private_scratch_rs,
    void *user_ctx);

#define ZC_FJ_LATCH_IDLE    0u
#define ZC_FJ_LATCH_CLAIMED 1u
#define ZC_FJ_LATCH_READY   2u
#define ZC_FJ_LATCH_DONE    3u

typedef struct {
    _Alignas(ZC_CACHELINE_ALIGN) atomic_uint_least32_t state;
    uint8_t _pad[ZC_CACHELINE_ALIGN - sizeof(atomic_uint_least32_t)];
} ZcFjJoinLatch;

_Static_assert(sizeof(ZcFjJoinLatch) == ZC_CACHELINE_ALIGN,
               "ZcFjJoinLatch must occupy exactly one 128B cache line");

typedef struct {
    ZcFjBranchFn   fn;
    void          *ctx;
    ZcParWriteView write_view;
    ZcParReadView  read_view;
    ZcConcStatus   out_status;
    size_t         out_abs_cur;
} ZcFjTask;

typedef struct {
    ZcFjJoinLatch latch;
    _Alignas(ZC_CACHELINE_ALIGN) atomic_uint_least32_t shutdown;
    pthread_t     tid;
    uint8_t       started;
    ZcFjTask      task;
    ZcRegionStack scratch_rs;
    _Alignas(ZC_CACHELINE_ALIGN) uint8_t scratch_buf[ZC_FJ_SCRATCH_BYTES];
} ZcFjWorkerSlot;

typedef struct {
    uint32_t num_workers;
    _Alignas(ZC_CACHELINE_ALIGN) atomic_uint_least64_t inline_fallbacks;
    _Alignas(ZC_CACHELINE_ALIGN) atomic_uint_least64_t offloaded_tasks;
    _Alignas(ZC_CACHELINE_ALIGN) ZcFjWorkerSlot workers[ZC_FJ_MAX_WORKERS];
} ZcFjPool;

static inline void *zc_fj_worker_main(void *arg) {
#ifdef ZC_STACK_GUARD_THREAD
    ZC_STACK_GUARD_THREAD();
#endif
    ZcFjWorkerSlot *slot = (ZcFjWorkerSlot *)arg;
    uint32_t spins = 0u;
    for (;;) {
        uint32_t st = atomic_load_explicit(&slot->latch.state, memory_order_acquire);
        if (st == ZC_FJ_LATCH_READY) {
            spins = 0u;
            (void)zc_rstack_init(&slot->scratch_rs, slot->scratch_buf, ZC_FJ_SCRATCH_BYTES);
            ZcParWriteView wv = slot->task.write_view;
            ZcParReadView  rv = slot->task.read_view;
            ZcConcStatus rc = slot->task.fn(&wv, &rv, &slot->scratch_rs, slot->task.ctx);
            slot->task.out_status  = rc;
            slot->task.out_abs_cur = wv.abs_cur;
            atomic_store_explicit(&slot->latch.state, ZC_FJ_LATCH_DONE, memory_order_release);
            continue;
        }
        if (atomic_load_explicit(&slot->shutdown, memory_order_acquire) != 0u) {
            /* Double-check no READY task was published before shutdown. */
            if (atomic_load_explicit(&slot->latch.state, memory_order_acquire) != ZC_FJ_LATCH_READY) {
                break;
            }
        }
        if (++spins >= 64u) {
            spins = 0u;
            (void)sched_yield();
        }
    }
    return NULL;
}

static inline ZcConcStatus zc_fj_pool_init(ZcFjPool *pool, uint32_t num_workers) {
    if (!pool || num_workers > ZC_FJ_MAX_WORKERS) return ZC_CONC_ERR_INVALID_ARG;
    memset(pool, 0, sizeof(*pool));
    pool->num_workers = num_workers;
    atomic_init(&pool->inline_fallbacks, 0u);
    atomic_init(&pool->offloaded_tasks, 0u);
    for (uint32_t i = 0u; i < num_workers; ++i) {
        ZcFjWorkerSlot *w = &pool->workers[i];
        atomic_init(&w->latch.state, ZC_FJ_LATCH_IDLE);
        atomic_init(&w->shutdown, 0u);
        w->started = 0u;
        if (pthread_create(&w->tid, NULL, zc_fj_worker_main, w) != 0) {
            for (uint32_t j = 0u; j < i; ++j) {
                atomic_store_explicit(&pool->workers[j].shutdown, 1u, memory_order_release);
                (void)pthread_join(pool->workers[j].tid, NULL);
                pool->workers[j].started = 0u;
            }
            pool->num_workers = 0u;
            return ZC_CONC_ERR_THREAD_INIT;
        }
        w->started = 1u;
    }
    return ZC_CONC_OK;
}

static inline void zc_fj_pool_destroy(ZcFjPool *pool) {
    if (!pool) return;
    for (uint32_t i = 0u; i < pool->num_workers; ++i) {
        if (pool->workers[i].started) {
            atomic_store_explicit(&pool->workers[i].shutdown, 1u, memory_order_release);
            (void)pthread_join(pool->workers[i].tid, NULL);
            pool->workers[i].started = 0u;
        }
    }
    pool->num_workers = 0u;
}

/** Checks strict interval disjointness between a shared `ZcPackedSlice` and full `OwnCap`
    span `[cur->start_off, cur->lim_off)` when both live in the same region frame. */
static inline bool zc_fj_slice_disjoint_from_cursor(const ZcDpsCursor *cur,
                                                    ZcPackedSlice slice) {
    if (cur->region != slice.region) return true;
    size_t s_start = (size_t)slice.start_off;
    size_t s_end   = s_start + (size_t)slice.len_bytes;
    return (s_end <= (size_t)cur->start_off) || ((size_t)cur->lim_off <= s_start);
}

/** Lexical structured Fork-Join over a pre-allocated linear DPS cursor:
    1. Validates `parent_cur` and (if `has_shared`) `shared_sealed` + full-`OwnCap` disjointness.
    2. Splits `parent_cur` on the parent thread (`zc_dps_split`) into disjoint `c_l`, `c_r`.
    3. Offloads `fn_l` to a free worker (or falls back inline if pool is saturated), runs `fn_r`
       inline on parent, joins via `release`/`acquire` latch.
    4. Parent receives updated active cursors `out_l`, `out_r` strictly AFTER join. */
static inline ZcConcStatus zc_fj_parallel(
    ZcFjPool *pool,
    ZcRegionStack *rs,
    ZcDpsCursor *parent_cur,
    uint32_t left_bytes,
    bool has_shared,
    ZcPackedSlice shared_sealed,
    ZcFjBranchFn fn_l,
    void *ctx_l,
    ZcFjBranchFn fn_r,
    void *ctx_r,
    ZcDpsCursor *out_l,
    ZcDpsCursor *out_r)
{
    if (!rs || !parent_cur || !fn_l || !fn_r || !out_l || !out_r || out_l == out_r) {
        return ZC_CONC_ERR_INVALID_ARG;
    }
    if (zc_dps_validate_cursor(rs, parent_cur) != ZC_RD_OK) {
        return ZC_CONC_ERR_REGION;
    }
    ZcParReadView rv;
    memset(&rv, 0, sizeof(rv));
    if (has_shared) {
        if (zc_dps_validate_slice(rs, shared_sealed) != ZC_RD_OK) {
            return ZC_CONC_ERR_REGION;
        }
        if (!zc_fj_slice_disjoint_from_cursor(parent_cur, shared_sealed)) {
            return ZC_CONC_ERR_OVERLAP;
        }
        rv.buf       = rs->buf;
        rv.abs_start = (size_t)rs->frames[shared_sealed.region].base_off +
                       (size_t)shared_sealed.start_off;
        rv.len_bytes = (size_t)shared_sealed.len_bytes;
        rv.valid     = 1u;
    }

    ZcDpsCursor c_l, c_r;
    if (zc_dps_split(rs, parent_cur, left_bytes, &c_l, &c_r) != ZC_RD_OK) {
        return ZC_CONC_ERR_REGION;
    }

    size_t frame_base = (size_t)rs->frames[c_l.region].base_off;
    ZcParWriteView wv_l = {
        .buf       = rs->buf,
        .abs_start = frame_base + (size_t)c_l.start_off,
        .abs_cur   = frame_base + (size_t)c_l.cur_off,
        .abs_lim   = frame_base + (size_t)c_l.lim_off
    };
    ZcParWriteView wv_r = {
        .buf       = rs->buf,
        .abs_start = frame_base + (size_t)c_r.start_off,
        .abs_cur   = frame_base + (size_t)c_r.cur_off,
        .abs_lim   = frame_base + (size_t)c_r.lim_off
    };

    /* Attempt to claim an idle worker via CAS(IDLE -> CLAIMED). */
    ZcFjWorkerSlot *claimed = NULL;
    if (pool != NULL) {
        for (uint32_t i = 0u; i < pool->num_workers; ++i) {
            uint32_t expected = ZC_FJ_LATCH_IDLE;
            if (atomic_compare_exchange_strong_explicit(
                    &pool->workers[i].latch.state, &expected, ZC_FJ_LATCH_CLAIMED,
                    memory_order_acq_rel, memory_order_relaxed)) {
                claimed = &pool->workers[i];
                break;
            }
        }
    }

    _Alignas(16) uint8_t inline_scratch_buf[ZC_FJ_SCRATCH_BYTES];
    ZcRegionStack inline_scratch_rs;
    ZcConcStatus rc_l = ZC_CONC_OK;
    ZcConcStatus rc_r = ZC_CONC_OK;

    if (claimed != NULL) {
        claimed->task.fn          = fn_l;
        claimed->task.ctx         = ctx_l;
        claimed->task.write_view  = wv_l;
        claimed->task.read_view   = rv;
        claimed->task.out_status  = ZC_CONC_OK;
        claimed->task.out_abs_cur = wv_l.abs_cur;
        atomic_store_explicit(&claimed->latch.state, ZC_FJ_LATCH_READY, memory_order_release);
        atomic_fetch_add_explicit(&pool->offloaded_tasks, 1u, memory_order_relaxed);

        /* Execute right branch inline on parent while worker runs left branch. */
        (void)zc_rstack_init(&inline_scratch_rs, inline_scratch_buf, ZC_FJ_SCRATCH_BYTES);
        rc_r = fn_r(&wv_r, &rv, &inline_scratch_rs, ctx_r);

        /* Lexical join barrier: acquire DONE from worker before reading results. */
        uint32_t spins = 0u;
        while (atomic_load_explicit(&claimed->latch.state, memory_order_acquire) !=
               ZC_FJ_LATCH_DONE) {
            if (++spins >= 64u) {
                spins = 0u;
                (void)sched_yield();
            }
        }
        rc_l         = claimed->task.out_status;
        wv_l.abs_cur = claimed->task.out_abs_cur;
        atomic_store_explicit(&claimed->latch.state, ZC_FJ_LATCH_IDLE, memory_order_release);
    } else {
        /* Pool saturated (e.g. nested parallel): safe inline fallback (`seq <= par` HWM). */
        if (pool != NULL) {
            atomic_fetch_add_explicit(&pool->inline_fallbacks, 1u, memory_order_relaxed);
        }
        (void)zc_rstack_init(&inline_scratch_rs, inline_scratch_buf, ZC_FJ_SCRATCH_BYTES);
        rc_l = fn_l(&wv_l, &rv, &inline_scratch_rs, ctx_l);
        (void)zc_rstack_init(&inline_scratch_rs, inline_scratch_buf, ZC_FJ_SCRATCH_BYTES);
        rc_r = fn_r(&wv_r, &rv, &inline_scratch_rs, ctx_r);
    }

    bool cur_bounds_ok = true;
    if (wv_l.abs_cur < wv_l.abs_start || wv_l.abs_cur > wv_l.abs_lim) {
        wv_l.abs_cur = wv_l.abs_start;
        cur_bounds_ok = false;
    }
    if (wv_r.abs_cur < wv_r.abs_start || wv_r.abs_cur > wv_r.abs_lim) {
        wv_r.abs_cur = wv_r.abs_start;
        cur_bounds_ok = false;
    }
    c_l.cur_off = (uint32_t)(wv_l.abs_cur - frame_base);
    c_r.cur_off = (uint32_t)(wv_r.abs_cur - frame_base);
    *out_l = c_l;
    *out_r = c_r;

    if (!cur_bounds_ok) return ZC_CONC_ERR_REGION;
    if (rc_l != ZC_CONC_OK) return rc_l;
    if (rc_r != ZC_CONC_OK) return rc_r;
    return ZC_CONC_OK;
}

/* =========================================================================
 * 4. Wait-Free SPSC Channel over `S¹` (`ZcSpscChan`, `<= 4` steps, 0 CAS/FAA)
 *    - `_Alignas(128)` separation of RO metadata, producer line, consumer line
 *    - Sandwich cache invariant: cached_head <= head <= cached_tail <= tail <= cached_head + cap
 *    - Pure `memcpy` into caller-provided `uint8_t[]` slot buffer (strict-aliasing safe)
 * ========================================================================= */

typedef struct {
    _Alignas(ZC_CACHELINE_ALIGN) uint8_t *slot_buf; /* cap * 8 bytes */
    uint32_t cap;
    uint32_t mask;

    _Alignas(ZC_CACHELINE_ALIGN) atomic_uint_least64_t tail;
    uint64_t cached_head;

    _Alignas(ZC_CACHELINE_ALIGN) atomic_uint_least64_t head;
    uint64_t cached_tail;
} ZcSpscChan;

_Static_assert(offsetof(ZcSpscChan, tail) >= ZC_CACHELINE_ALIGN,
               "ZcSpscChan tail must reside on its own 128B cache line");
_Static_assert(offsetof(ZcSpscChan, head) >= 2u * ZC_CACHELINE_ALIGN,
               "ZcSpscChan head must reside on its own 128B cache line");
_Static_assert((sizeof(ZcSpscChan) % ZC_CACHELINE_ALIGN) == 0u,
               "ZcSpscChan size must be a multiple of 128B cache line");

static inline ZcConcStatus zc_spsc_init(ZcSpscChan *ch, uint8_t *slot_buf, uint32_t cap) {
    if (!ch || !slot_buf || !zc_conc_is_pow2_u32(cap)) {
        return ZC_CONC_ERR_CAPACITY;
    }
    memset(ch, 0, sizeof(*ch));
    ch->slot_buf    = slot_buf;
    ch->cap         = cap;
    ch->mask        = cap - 1u;
    atomic_init(&ch->tail, 0u);
    ch->cached_head = 0u;
    atomic_init(&ch->head, 0u);
    ch->cached_tail = 0u;
    return ZC_CONC_OK;
}

static inline ZcConcStatus zc_spsc_try_push_u64(ZcSpscChan *ch, uint64_t raw_word) {
    if (!ch || !ch->slot_buf) return ZC_CONC_ERR_INVALID_ARG;
    uint64_t t = atomic_load_explicit(&ch->tail, memory_order_relaxed);
    if (t - ch->cached_head >= (uint64_t)ch->cap) {
        ch->cached_head = atomic_load_explicit(&ch->head, memory_order_acquire);
        if (t - ch->cached_head >= (uint64_t)ch->cap) {
            return ZC_CONC_ERR_FULL;
        }
    }
    size_t byte_off = (size_t)(t & (uint64_t)ch->mask) * sizeof(uint64_t);
    memcpy(ch->slot_buf + byte_off, &raw_word, sizeof(raw_word));
    atomic_store_explicit(&ch->tail, t + 1u, memory_order_release);
    return ZC_CONC_OK;
}

static inline ZcConcStatus zc_spsc_try_pop_u64(ZcSpscChan *ch, uint64_t *out_word) {
    if (!ch || !ch->slot_buf || !out_word) return ZC_CONC_ERR_INVALID_ARG;
    uint64_t h = atomic_load_explicit(&ch->head, memory_order_relaxed);
    if (h >= ch->cached_tail) {
        ch->cached_tail = atomic_load_explicit(&ch->tail, memory_order_acquire);
        if (h >= ch->cached_tail) {
            return ZC_CONC_ERR_EMPTY;
        }
    }
    size_t byte_off = (size_t)(h & (uint64_t)ch->mask) * sizeof(uint64_t);
    uint64_t raw_word = 0u;
    memcpy(&raw_word, ch->slot_buf + byte_off, sizeof(raw_word));
    atomic_store_explicit(&ch->head, h + 1u, memory_order_release);
    *out_word = raw_word;
    return ZC_CONC_OK;
}

/* Scalar pipes. The value and the mark that says it is there sit in the same
 * cache line, so a message moves one line from core to core: `ZcSpscChan` moves
 * two, the consumer's look at `tail` and then the slot.
 *
 * `seq` of the slot of position `p` is `2p` when free for `p`, `2p + 1` when it
 * holds the value of `p`, and `2(p + cap)` once that value was taken. */
typedef struct {
    atomic_uint_least64_t seq;
    uint64_t val;
} ZcSpscSlot;

/* A small pipe gives each message its own 64 B line; a large one packs four. */
#define ZC_SPSC_SLOT_STRIDE(cap) ((cap) <= 1024u ? 4u : 1u)

typedef struct {
    _Alignas(ZC_CACHELINE_ALIGN) ZcSpscSlot *slots; /* cap * stride entries */
    uint32_t mask;
    uint32_t stride;
    _Alignas(ZC_CACHELINE_ALIGN) uint64_t tail; /* the producer's alone */
    _Alignas(ZC_CACHELINE_ALIGN) uint64_t head; /* the consumer's alone */
} ZcSpscSlotChan;

static inline ZcConcStatus zc_spsc_slot_init(ZcSpscSlotChan *ch, ZcSpscSlot *slots, uint32_t cap) {
    if (!ch || !slots || !zc_conc_is_pow2_u32(cap)) {
        return ZC_CONC_ERR_CAPACITY;
    }
    memset(ch, 0, sizeof(*ch));
    ch->slots  = slots;
    ch->mask   = cap - 1u;
    ch->stride = ZC_SPSC_SLOT_STRIDE(cap);
    for (uint32_t i = 0u; i < cap; ++i) {
        ZcSpscSlot *s = &slots[(size_t)i * ch->stride];
        atomic_init(&s->seq, (uint_least64_t)i * 2u);
        s->val = 0u;
    }
    return ZC_CONC_OK;
}

static inline ZcConcStatus zc_spsc_slot_try_push(ZcSpscSlotChan *ch, uint64_t raw_word) {
    if (!ch || !ch->slots) return ZC_CONC_ERR_INVALID_ARG;
    uint64_t t = ch->tail;
    ZcSpscSlot *s = &ch->slots[(size_t)(t & (uint64_t)ch->mask) * ch->stride];
    if (atomic_load_explicit(&s->seq, memory_order_acquire) != t * 2u) {
        return ZC_CONC_ERR_FULL;
    }
    s->val = raw_word;
    atomic_store_explicit(&s->seq, t * 2u + 1u, memory_order_release);
    ch->tail = t + 1u;
    return ZC_CONC_OK;
}

static inline ZcConcStatus zc_spsc_slot_try_pop(ZcSpscSlotChan *ch, uint64_t *out_word) {
    if (!ch || !ch->slots || !out_word) return ZC_CONC_ERR_INVALID_ARG;
    uint64_t h = ch->head;
    ZcSpscSlot *s = &ch->slots[(size_t)(h & (uint64_t)ch->mask) * ch->stride];
    if (atomic_load_explicit(&s->seq, memory_order_acquire) != h * 2u + 1u) {
        return ZC_CONC_ERR_EMPTY;
    }
    *out_word = s->val;
    atomic_store_explicit(&s->seq, (h + (uint64_t)ch->mask + 1u) * 2u, memory_order_release);
    ch->head = h + 1u;
    return ZC_CONC_OK;
}

/** Linear-token Wait-Free `O(1)` SPSC push: consumes `tok->active = 0` on success,
    preserves `tok->active = 1` intact if `ZC_CONC_ERR_FULL`. */
static inline ZcConcStatus zc_spsc_try_push(ZcSpscChan *ch, ZcOwnedExtent *tok) {
    if (!ch || !tok) return ZC_CONC_ERR_INVALID_ARG;
    if (tok->active != 1u) return ZC_CONC_ERR_TOKEN_INACTIVE;
    if (!zc_extent_fields_valid(tok->ext.offset, tok->ext.len, tok->ext.gen)) {
        return ZC_CONC_ERR_STALE_EXTENT;
    }
    uint64_t packed = zc_pack_extent(tok->ext.page_id, tok->ext.offset,
                                     tok->ext.len, tok->ext.gen);
    ZcConcStatus st = zc_spsc_try_push_u64(ch, packed);
    if (st == ZC_CONC_OK) {
        tok->active = 0u; /* Linear QTT 1 move completed */
    }
    return st;
}

/** Linear-token Wait-Free `O(1)` SPSC pop: mints `out_tok->active = 1` after `acquire`. */
static inline ZcConcStatus zc_spsc_try_pop(ZcSpscChan *ch, ZcOwnedExtent *out_tok) {
    if (!ch || !out_tok) return ZC_CONC_ERR_INVALID_ARG;
    uint64_t packed = 0u;
    ZcConcStatus st = zc_spsc_try_pop_u64(ch, &packed);
    if (st != ZC_CONC_OK) return st;
    if (!zc_unpack_extent(packed, &out_tok->ext)) {
        out_tok->active = 0u;
        return ZC_CONC_ERR_STALE_EXTENT;
    }
    out_tok->active = 1u;
    return ZC_CONC_OK;
}

/** Explicit 32-bit wrap-around SPSC helper mirroring Lean `BitVec 32` theorems
    (`slotMask_eq_slotMod`, `uint32_max_wrap_slot`, `push_slot_disjoint_from_live`). */
typedef struct {
    _Alignas(ZC_CACHELINE_ALIGN) uint8_t *slot_buf;
    uint32_t cap;
    uint32_t mask;
    _Alignas(ZC_CACHELINE_ALIGN) atomic_uint_least32_t tail;
    uint32_t cached_head;
    _Alignas(ZC_CACHELINE_ALIGN) atomic_uint_least32_t head;
    uint32_t cached_tail;
} ZcSpscU32Chan;

static inline ZcConcStatus zc_spsc_u32_init_at(ZcSpscU32Chan *ch, uint8_t *slot_buf,
                                               uint32_t cap, uint32_t start_pos) {
    if (!ch || !slot_buf || !zc_conc_is_pow2_u32(cap)) return ZC_CONC_ERR_CAPACITY;
    memset(ch, 0, sizeof(*ch));
    ch->slot_buf    = slot_buf;
    ch->cap         = cap;
    ch->mask        = cap - 1u;
    atomic_init(&ch->tail, start_pos);
    ch->cached_head = start_pos;
    atomic_init(&ch->head, start_pos);
    ch->cached_tail = start_pos;
    return ZC_CONC_OK;
}

static inline ZcConcStatus zc_spsc_u32_try_push(ZcSpscU32Chan *ch, uint64_t val) {
    if (!ch || !ch->slot_buf) return ZC_CONC_ERR_INVALID_ARG;
    uint32_t t = (uint32_t)atomic_load_explicit(&ch->tail, memory_order_relaxed);
    if ((uint32_t)(t - ch->cached_head) >= ch->cap) {
        ch->cached_head = (uint32_t)atomic_load_explicit(&ch->head, memory_order_acquire);
        if ((uint32_t)(t - ch->cached_head) >= ch->cap) {
            return ZC_CONC_ERR_FULL;
        }
    }
    size_t off = (size_t)(t & ch->mask) * sizeof(uint64_t);
    memcpy(ch->slot_buf + off, &val, sizeof(val));
    atomic_store_explicit(&ch->tail, (uint32_t)(t + 1u), memory_order_release);
    return ZC_CONC_OK;
}

static inline ZcConcStatus zc_spsc_u32_try_pop(ZcSpscU32Chan *ch, uint64_t *out_val) {
    if (!ch || !ch->slot_buf || !out_val) return ZC_CONC_ERR_INVALID_ARG;
    uint32_t h = (uint32_t)atomic_load_explicit(&ch->head, memory_order_relaxed);
    if ((uint32_t)(ch->cached_tail - h) == 0u) {
        ch->cached_tail = (uint32_t)atomic_load_explicit(&ch->tail, memory_order_acquire);
        if ((uint32_t)(ch->cached_tail - h) == 0u) {
            return ZC_CONC_ERR_EMPTY;
        }
    }
    size_t off = (size_t)(h & ch->mask) * sizeof(uint64_t);
    uint64_t v = 0u;
    memcpy(&v, ch->slot_buf + off, sizeof(v));
    atomic_store_explicit(&ch->head, (uint32_t)(h + 1u), memory_order_release);
    *out_val = v;
    return ZC_CONC_OK;
}

/* =========================================================================
 * 5. Canonical Wait-Free MPSC (`ZcMpscWfChan`: P-Sharded SPSC)
 *    - Producer `try_push`: Wait-Free O(1), 0 CAS, 0 FAA
 *    - Consumer `try_pop`:  Wait-Free O(P), bounded starvation <= P via
 *                           strict `rr_cursor = (found_pid + 1u) % P`
 * ========================================================================= */

typedef struct {
    uint32_t num_producers;
    uint32_t rr_cursor; /* private to single consumer */
    _Alignas(ZC_CACHELINE_ALIGN) ZcSpscChan lanes[ZC_MPSC_MAX_P];
} ZcMpscWfChan;

static inline ZcConcStatus zc_mpsc_wf_init(
    ZcMpscWfChan *m,
    uint32_t num_producers,
    uint8_t *slot_bufs_flat, /* num_producers * ZC_CONC_LANE_STRIDE_BYTES(lane_cap) bytes */
    uint32_t lane_cap)
{
    if (!m || !slot_bufs_flat || num_producers == 0u || num_producers > ZC_MPSC_MAX_P ||
        !zc_conc_is_pow2_u32(lane_cap)) {
        return ZC_CONC_ERR_CAPACITY;
    }
    memset(m, 0, sizeof(*m));
    m->num_producers = num_producers;
    m->rr_cursor     = 0u;
    size_t lane_stride = ZC_CONC_LANE_STRIDE_BYTES(lane_cap);
    for (uint32_t p = 0u; p < num_producers; ++p) {
        ZcConcStatus st = zc_spsc_init(&m->lanes[p], slot_bufs_flat + (size_t)p * lane_stride,
                                       lane_cap);
        if (st != ZC_CONC_OK) return st;
    }
    return ZC_CONC_OK;
}

static inline ZcConcStatus zc_mpsc_wf_try_push(ZcMpscWfChan *m, uint32_t pid,
                                               ZcOwnedExtent *tok) {
    if (!m || pid >= m->num_producers) return ZC_CONC_ERR_INVALID_ARG;
    return zc_spsc_try_push(&m->lanes[pid], tok);
}

static inline ZcConcStatus zc_mpsc_wf_try_pop(ZcMpscWfChan *m, uint32_t *out_pid,
                                              ZcOwnedExtent *out_tok) {
    if (!m || !out_tok || m->num_producers == 0u) return ZC_CONC_ERR_INVALID_ARG;
    uint32_t P = m->num_producers;
    uint32_t start = m->rr_cursor;
    for (uint32_t k = 0u; k < P; ++k) {
        uint32_t pid = (start + k) % P;
        ZcConcStatus st = zc_spsc_try_pop(&m->lanes[pid], out_tok);
        if (st == ZC_CONC_OK) {
            /* Strict fairness update proved in Lean (`mpsc_zero_starvation_round_robin`). */
            m->rr_cursor = (pid + 1u) % P;
            if (out_pid) *out_pid = pid;
            return ZC_CONC_OK;
        }
        if (st != ZC_CONC_ERR_EMPTY) return st;
    }
    return ZC_CONC_ERR_EMPTY;
}

/* =========================================================================
 * 6. Opt-In Secondary MPSC (`ZcMpscLfRing`: Vyukov `S¹` Sequenced Ring)
 *    HONEST PROGRESS LABEL:
 *      - `try_push`: LOCK-FREE (CAS loop on `enq_pos`, NOT wait-free)
 *      - `try_pop`:  NON-BLOCKING / HOL-STALLING (returns `ZC_CONC_ERR_BUSY`
 *                    if ticket `deq_pos` was reserved by a preempted producer)
 * ========================================================================= */

typedef struct {
    _Alignas(ZC_CACHELINE_ALIGN) atomic_uint_least64_t seq;
    uint64_t packed_ext;
} ZcVyukovSlot;

_Static_assert(sizeof(ZcVyukovSlot) == ZC_CACHELINE_ALIGN,
               "ZcVyukovSlot must occupy exactly one 128B cache line");

typedef struct {
    _Alignas(ZC_CACHELINE_ALIGN) ZcVyukovSlot *slots;
    uint32_t cap;
    uint32_t mask;
    _Alignas(ZC_CACHELINE_ALIGN) atomic_uint_least64_t enq_pos;
    _Alignas(ZC_CACHELINE_ALIGN) uint64_t deq_pos; /* private to single consumer */
} ZcMpscLfRing;

_Static_assert(offsetof(ZcMpscLfRing, enq_pos) >= ZC_CACHELINE_ALIGN,
               "ZcMpscLfRing enq_pos must reside on its own 128B cache line");
_Static_assert(offsetof(ZcMpscLfRing, deq_pos) >= 2u * ZC_CACHELINE_ALIGN,
               "ZcMpscLfRing deq_pos must reside on its own 128B cache line");

static inline ZcConcStatus zc_mpsc_lf_init(ZcMpscLfRing *r, ZcVyukovSlot *slots, uint32_t cap) {
    if (!r || !slots || !zc_conc_is_pow2_u32(cap)) return ZC_CONC_ERR_CAPACITY;
    memset(r, 0, sizeof(*r));
    r->slots = slots;
    r->cap   = cap;
    r->mask  = cap - 1u;
    atomic_init(&r->enq_pos, 0u);
    r->deq_pos = 0u;
    for (uint32_t i = 0u; i < cap; ++i) {
        atomic_init(&slots[i].seq, (uint64_t)i);
        slots[i].packed_ext = 0u;
    }
    return ZC_CONC_OK;
}

static inline ZcConcStatus zc_mpsc_lf_try_push(ZcMpscLfRing *r, ZcOwnedExtent *tok) {
    if (!r || !r->slots || !tok) return ZC_CONC_ERR_INVALID_ARG;
    if (tok->active != 1u) return ZC_CONC_ERR_TOKEN_INACTIVE;
    if (!zc_extent_fields_valid(tok->ext.offset, tok->ext.len, tok->ext.gen)) {
        return ZC_CONC_ERR_STALE_EXTENT;
    }
    uint64_t packed = zc_pack_extent(tok->ext.page_id, tok->ext.offset,
                                     tok->ext.len, tok->ext.gen);
    uint64_t pos = atomic_load_explicit(&r->enq_pos, memory_order_relaxed);
    for (;;) {
        ZcVyukovSlot *slot = &r->slots[pos & (uint64_t)r->mask];
        uint64_t seq = atomic_load_explicit(&slot->seq, memory_order_acquire);
        if (seq == pos) {
            if (atomic_compare_exchange_weak_explicit(
                    &r->enq_pos, &pos, pos + 1u,
                    memory_order_relaxed, memory_order_relaxed)) {
                slot->packed_ext = packed;
                tok->active = 0u;
                atomic_store_explicit(&slot->seq, pos + 1u, memory_order_release);
                return ZC_CONC_OK;
            }
        } else if (seq < pos) {
            return ZC_CONC_ERR_FULL;
        } else {
            pos = atomic_load_explicit(&r->enq_pos, memory_order_relaxed);
        }
    }
}

static inline ZcConcStatus zc_mpsc_lf_try_pop(ZcMpscLfRing *r, ZcOwnedExtent *out_tok) {
    if (!r || !r->slots || !out_tok) return ZC_CONC_ERR_INVALID_ARG;
    uint64_t pos = r->deq_pos;
    ZcVyukovSlot *slot = &r->slots[pos & (uint64_t)r->mask];
    uint64_t seq = atomic_load_explicit(&slot->seq, memory_order_acquire);
    if (seq == pos + 1u) {
        uint64_t packed = slot->packed_ext;
        atomic_store_explicit(&slot->seq, pos + (uint64_t)r->cap, memory_order_release);
        r->deq_pos = pos + 1u;
        if (!zc_unpack_extent(packed, &out_tok->ext)) {
            out_tok->active = 0u;
            return ZC_CONC_ERR_STALE_EXTENT;
        }
        out_tok->active = 1u;
        return ZC_CONC_OK;
    }
    /* Distinguish truly empty vs HOL-stalled by an in-flight preempted producer! */
    uint64_t enq = atomic_load_explicit(&r->enq_pos, memory_order_relaxed);
    if (enq > pos) {
        return ZC_CONC_ERR_BUSY;
    }
    return ZC_CONC_ERR_EMPTY;
}

/* =========================================================================
 * 7. Owner-Segregated Anti-ABA Ping-Pong Pool (`ZcPingPongPool` + `RetRing`)
 *    - 0 CAS, 0 Treiber ABA, QTT `1` 5-state conservation
 *    - `N = P * M` fixed 4096B pages partitioned contiguously (`owner = page_id / M`)
 *    - `RetRing[p]` capacity `C_ret >= M` (power-of-two) => NEVER full on return
 *    - Generation bump `65535 -> 1` (skipping `0`) on local producer reclaim
 *    - DMA pin guard (`io_refs > 0`) blocks reclaim until unpinned
 * ========================================================================= */

typedef enum {
    ZC_PP_FREE       = 0,
    ZC_PP_PROD_OWNED = 1,
    ZC_PP_IN_FWD     = 2,
    ZC_PP_CONS_OWNED = 3,
    ZC_PP_IN_RET     = 4
} ZcPpPageState;

#define ZC_PP_LOC_FREE     0u
#define ZC_PP_LOC_LIVE     1u
#define ZC_PP_LOC_DEFERRED 2u

typedef struct {
    _Alignas(ZC_CACHELINE_ALIGN) uint16_t free_stack[ZC_PP_MAX_SHARD_PAGES];
    uint16_t free_top;
    uint16_t gen[ZC_PP_MAX_SHARD_PAGES];
    uint16_t io_refs[ZC_PP_MAX_SHARD_PAGES];
    uint8_t  local_state[ZC_PP_MAX_SHARD_PAGES]; /* producer-private: FREE/LIVE/DEFERRED */
    uint16_t deferred_stack[ZC_PP_MAX_SHARD_PAGES];  /* DMA-pinned pages waiting unpin */
    uint16_t deferred_top;
} ZcPpShard;

typedef struct {
    uint8_t  *pages_buf;      /* P * M * ZCRUDP_PAGE_SIZE bytes */
    uint32_t  num_producers;  /* P <= ZC_MPSC_MAX_P */
    uint32_t  pages_per_prod; /* M <= ZC_PP_MAX_SHARD_PAGES */
    uint32_t  ret_cap;        /* power of 2 >= M */
    _Alignas(ZC_CACHELINE_ALIGN) ZcPpShard  shards[ZC_MPSC_MAX_P];
    _Alignas(ZC_CACHELINE_ALIGN) ZcSpscChan ret_rings[ZC_MPSC_MAX_P];
} ZcPingPongPool;

static inline ZcConcStatus zc_pp_init(
    ZcPingPongPool *pool,
    uint8_t *pages_buf,
    uint8_t *ret_slots_buf, /* P * ZC_CONC_LANE_STRIDE_BYTES(ret_cap) bytes */
    uint32_t num_producers,
    uint32_t pages_per_prod,
    uint32_t ret_cap)
{
    if (!pool || !pages_buf || !ret_slots_buf ||
        num_producers == 0u || num_producers > ZC_MPSC_MAX_P ||
        pages_per_prod == 0u || pages_per_prod > ZC_PP_MAX_SHARD_PAGES ||
        !zc_conc_is_pow2_u32(ret_cap) || ret_cap < pages_per_prod) {
        return ZC_CONC_ERR_CAPACITY;
    }
    memset(pool, 0, sizeof(*pool));
    pool->pages_buf      = pages_buf;
    pool->num_producers  = num_producers;
    pool->pages_per_prod = pages_per_prod;
    pool->ret_cap        = ret_cap;

    size_t ret_stride = ZC_CONC_LANE_STRIDE_BYTES(ret_cap);
    for (uint32_t p = 0u; p < num_producers; ++p) {
        ZcPpShard *sh = &pool->shards[p];
        sh->free_top     = (uint16_t)pages_per_prod;
        sh->deferred_top = 0u;
        for (uint32_t j = 0u; j < pages_per_prod; ++j) {
            uint32_t rev = pages_per_prod - 1u - j;
            sh->free_stack[j]  = (uint16_t)(p * pages_per_prod + rev);
            sh->gen[j]         = 1u;
            sh->io_refs[j]     = 0u;
            sh->local_state[j] = ZC_PP_LOC_FREE;
        }
        ZcConcStatus st = zc_spsc_init(&pool->ret_rings[p],
                                       ret_slots_buf + (size_t)p * ret_stride,
                                       ret_cap);
        if (st != ZC_CONC_OK) return st;
    }
    return ZC_CONC_OK;
}

static inline uint8_t *zc_pp_page_ptr(ZcPingPongPool *pool, uint16_t page_id) {
    if (!pool || !pool->pages_buf || pool->num_producers == 0u || pool->pages_per_prod == 0u) {
        return NULL;
    }
    uint32_t total = pool->num_producers * pool->pages_per_prod;
    if ((uint32_t)page_id >= total) return NULL;
    return pool->pages_buf + (size_t)page_id * ZCRUDP_PAGE_SIZE;
}

static inline ZcConcStatus zc_pp_dma_pin(ZcPingPongPool *pool, uint32_t pid, uint16_t page_id) {
    if (!pool || pool->num_producers == 0u || pool->pages_per_prod == 0u ||
        pid >= pool->num_producers) {
        return ZC_CONC_ERR_INVALID_ARG;
    }
    uint32_t owner = (uint32_t)page_id / pool->pages_per_prod;
    uint32_t local = (uint32_t)page_id % pool->pages_per_prod;
    if (owner != pid || local >= pool->pages_per_prod) return ZC_CONC_ERR_INVALID_ARG;
    ZcPpShard *sh = &pool->shards[pid];
    if (sh->local_state[local] == ZC_PP_LOC_FREE) return ZC_CONC_ERR_STALE_EXTENT;
    if (sh->io_refs[local] == UINT16_MAX) return ZC_CONC_ERR_CAPACITY;
    sh->io_refs[local]++;
    return ZC_CONC_OK;
}

static inline ZcConcStatus zc_pp_dma_unpin(ZcPingPongPool *pool, uint32_t pid, uint16_t page_id) {
    if (!pool || pool->num_producers == 0u || pool->pages_per_prod == 0u ||
        pid >= pool->num_producers) {
        return ZC_CONC_ERR_INVALID_ARG;
    }
    uint32_t owner = (uint32_t)page_id / pool->pages_per_prod;
    uint32_t local = (uint32_t)page_id % pool->pages_per_prod;
    if (owner != pid || local >= pool->pages_per_prod) return ZC_CONC_ERR_INVALID_ARG;
    ZcPpShard *sh = &pool->shards[pid];
    if (sh->io_refs[local] == 0u) return ZC_CONC_ERR_INVALID_ARG;
    sh->io_refs[local]--;
    return ZC_CONC_OK;
}

/** Producer-local validation of an extent against shard's current generation & allocation state. */
static inline bool zc_pp_validate_extent_local(const ZcPingPongPool *pool, uint32_t pid,
                                               zcrudp_page_extent_s ext) {
    if (!pool || pool->num_producers == 0u || pool->pages_per_prod == 0u ||
        pid >= pool->num_producers) {
        return false;
    }
    uint32_t total = pool->num_producers * pool->pages_per_prod;
    if ((uint32_t)ext.page_id >= total) return false;
    uint32_t owner = (uint32_t)ext.page_id / pool->pages_per_prod;
    uint32_t local = (uint32_t)ext.page_id % pool->pages_per_prod;
    if (owner != pid) return false;
    if (!zc_extent_fields_valid(ext.offset, ext.len, ext.gen)) return false;
    const ZcPpShard *sh = &pool->shards[pid];
    if (sh->local_state[local] == ZC_PP_LOC_FREE || sh->gen[local] != ext.gen) return false;
    return true;
}

/** Reclaims one page from shard `pid`'s deferred list or `ret_rings[pid]` (0 CAS):
    - Rejects stale or duplicate returns (including already-deferred pages) cleanly;
    - If `io_refs > 0`, marks page `ZC_PP_LOC_DEFERRED` once and returns `ZC_CONC_ERR_DMA_PINNED`;
    - Otherwise bumps `gen = zc_conc_next_gen(gen)` (`65535 -> 1`, skipping `0`)
      and pushes `page_id` back to `free_stack`. */
static inline ZcConcStatus zc_pp_reclaim_one(ZcPingPongPool *pool, uint32_t pid) {
    if (!pool || pool->num_producers == 0u || pool->pages_per_prod == 0u ||
        pid >= pool->num_producers) {
        return ZC_CONC_ERR_INVALID_ARG;
    }
    ZcPpShard *sh = &pool->shards[pid];

    /* First retry any previously DMA-pinned deferred page that is now unpinned. */
    for (uint16_t i = 0u; i < sh->deferred_top; ++i) {
        uint16_t page_id = sh->deferred_stack[i];
        uint32_t local   = (uint32_t)page_id % pool->pages_per_prod;
        if (sh->io_refs[local] == 0u) {
            sh->deferred_stack[i] = sh->deferred_stack[--sh->deferred_top];
            sh->gen[local]         = zc_conc_next_gen(sh->gen[local]);
            sh->local_state[local] = ZC_PP_LOC_FREE;
            sh->free_stack[sh->free_top++] = page_id;
            return ZC_CONC_OK;
        }
    }

    ZcOwnedExtent ret_tok;
    ZcConcStatus st = zc_spsc_try_pop(&pool->ret_rings[pid], &ret_tok);
    if (st != ZC_CONC_OK) return st;

    uint32_t owner = (uint32_t)ret_tok.ext.page_id / pool->pages_per_prod;
    uint32_t local = (uint32_t)ret_tok.ext.page_id % pool->pages_per_prod;
    if (owner != pid || local >= pool->pages_per_prod ||
        sh->local_state[local] != ZC_PP_LOC_LIVE || sh->gen[local] != ret_tok.ext.gen) {
        return ZC_CONC_ERR_STALE_EXTENT;
    }
    if (sh->io_refs[local] > 0u) {
        sh->local_state[local] = ZC_PP_LOC_DEFERRED;
        sh->deferred_stack[sh->deferred_top++] = ret_tok.ext.page_id;
        return ZC_CONC_ERR_DMA_PINNED;
    }
    sh->gen[local]                 = zc_conc_next_gen(sh->gen[local]);
    sh->local_state[local]         = ZC_PP_LOC_FREE;
    sh->free_stack[sh->free_top++] = ret_tok.ext.page_id;
    return ZC_CONC_OK;
}

/** Producer-local Wait-Free page allocation (`O(1)` fast path, bounded `<= M` reclaim scan
    so an unpinned returned page behind a DMA-pinned page in `RetRing` is still reclaimed). */
static inline ZcConcStatus zc_pp_alloc(ZcPingPongPool *pool, uint32_t pid,
                                       uint16_t len, ZcOwnedExtent *out_tok) {
    if (!pool || !out_tok || pool->num_producers == 0u || pool->pages_per_prod == 0u ||
        pid >= pool->num_producers || len == 0u || len > ZCRUDP_PAGE_SIZE) {
        return ZC_CONC_ERR_INVALID_ARG;
    }
    ZcPpShard *sh = &pool->shards[pid];
    if (sh->free_top == 0u) {
        bool saw_pinned = false;
        for (uint32_t tries = 0u; tries < pool->pages_per_prod && sh->free_top == 0u; ++tries) {
            ZcConcStatus rst = zc_pp_reclaim_one(pool, pid);
            if (rst == ZC_CONC_OK) break;
            if (rst == ZC_CONC_ERR_DMA_PINNED) {
                saw_pinned = true;
                continue;
            }
            if (rst == ZC_CONC_ERR_EMPTY) break;
        }
        if (sh->free_top == 0u) {
            return saw_pinned ? ZC_CONC_ERR_DMA_PINNED : ZC_CONC_ERR_EMPTY;
        }
    }

    uint16_t page_id = sh->free_stack[--sh->free_top];
    uint32_t local   = (uint32_t)page_id % pool->pages_per_prod;
    sh->local_state[local] = ZC_PP_LOC_LIVE;
    out_tok->ext.page_id   = page_id;
    out_tok->ext.offset    = 0u;
    out_tok->ext.len       = len;
    out_tok->ext.gen       = sh->gen[local];
    out_tok->ext._reserved = 0u;
    out_tok->active        = 1u;
    out_tok->_pad[0]       = 0u;
    out_tok->_pad[1]       = 0u;
    out_tok->_pad[2]       = 0u;
    return ZC_CONC_OK;
}

/** Consumer Wait-Free `O(1)` page return into `ret_rings[page_id / M]`:
    guaranteed NEVER FULL by QTT `1` 5-state conservation (`C_ret >= M`). */
static inline ZcConcStatus zc_pp_return(ZcPingPongPool *pool, ZcOwnedExtent *tok) {
    if (!pool || !tok || pool->num_producers == 0u || pool->pages_per_prod == 0u) {
        return ZC_CONC_ERR_INVALID_ARG;
    }
    if (tok->active != 1u) return ZC_CONC_ERR_TOKEN_INACTIVE;
    uint32_t total = pool->num_producers * pool->pages_per_prod;
    if ((uint32_t)tok->ext.page_id >= total) return ZC_CONC_ERR_STALE_EXTENT;
    uint32_t owner = (uint32_t)tok->ext.page_id / pool->pages_per_prod;
    return zc_spsc_try_push(&pool->ret_rings[owner], tok);
}

#ifdef __cplusplus
}
#endif

#endif /* ZCVID_STRUCTURED_CONCURRENCY_H */
