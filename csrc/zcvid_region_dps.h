/*
 * zcvid_region_dps.h - Brique 1: LIFO Region Calculus + QTT {0,1,omega} +
 *                      Gibbon-Style Destination-Passing Style (DPS)
 *                      (Strict Header-Only ISO C11, Zero Heap)
 *
 * Implements the verified compile-time type checker and zero-heap runtime
 * mirroring `lean4/ZcvidRegionDpsTypes.lean`:
 *   1. QTT Multiplicity Semiring {0, 1, omega} (ZcMult).
 *   2. Static Region + QTT + DPS Type Checker (ZcRdProgram / zc_rd_typecheck):
 *      - Proves non-escape at `LET_REGION` (`tau.wfIn d`).
 *      - Proves exclusive linear cursor ownership (zero aliasing, zero silent
 *        drop, zero promotion of linear cursors to `omega`, zero erased `0` use).
 *      - Proves static cursor write/split bounds and `#1/#2` graph outlives
 *        (`dst_region <= src_region`).
 *      - Computes static per-region word budgets.
 *   3. Zero-Heap LIFO Region Stack (ZcRegionStack) over caller-provided
 *      `_Alignas(16) uint8_t[]`:
 *      - O(1) LIFO push/pop with generation tags and active-cursor guards.
 *      - Zero `malloc`/`calloc`/`realloc`/`free`, zero raw struct casts on
 *        byte arrays (`memcpy` helpers only), zero raw pointers inside buffers.
 *   4. Gibbon-Style DPS Packed Trees, Disjoint Cursor Split, `#1/#2`
 *      Relative-Offset Region Graph Bridge, and `#10` Packed LOUDS Bridge.
 */

#ifndef ZCVID_REGION_DPS_H
#define ZCVID_REGION_DPS_H

#include <stdalign.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <string.h>

#ifdef __cplusplus
extern "C" {
#endif

/* =========================================================================
 * 0. Strict-Aliasing-Safe Byte Buffer Helpers & Constants
 * ========================================================================= */

#define ZC_RD_MAX_DEPTH  32u
#define ZC_RD_MAX_TYPES  256u
#define ZC_RD_MAX_NODES  256u
#define ZC_RD_MAX_CTX    64u
#define ZC_RD_ALIGN      8u
#define ZC_RD_NONE       UINT32_MAX

static inline uint32_t zc_rd_align_up(uint32_t n, uint32_t a) {
    uint32_t rem = n % a;
    return (rem == 0u) ? n : (n + (a - rem));
}

static inline uint32_t zc_rd_load_u32(const uint8_t *buf, size_t off) {
    uint32_t v = 0u;
    memcpy(&v, buf + off, sizeof(v));
    return v;
}

static inline void zc_rd_store_u32(uint8_t *buf, size_t off, uint32_t v) {
    memcpy(buf + off, &v, sizeof(v));
}

static inline int32_t zc_rd_load_i32(const uint8_t *buf, size_t off) {
    int32_t v = 0;
    memcpy(&v, buf + off, sizeof(v));
    return v;
}

static inline void zc_rd_store_i32(uint8_t *buf, size_t off, int32_t v) {
    memcpy(buf + off, &v, sizeof(v));
}

static inline uint64_t zc_rd_load_u64(const uint8_t *buf, size_t off) {
    uint64_t v = 0ULL;
    memcpy(&v, buf + off, sizeof(v));
    return v;
}

static inline void zc_rd_store_u64(uint8_t *buf, size_t off, uint64_t v) {
    memcpy(buf + off, &v, sizeof(v));
}

static inline int64_t zc_rd_load_i64(const uint8_t *buf, size_t off) {
    int64_t v = 0;
    memcpy(&v, buf + off, sizeof(v));
    return v;
}

static inline void zc_rd_store_i64(uint8_t *buf, size_t off, int64_t v) {
    memcpy(buf + off, &v, sizeof(v));
}

/* =========================================================================
 * 1. QTT Multiplicity Semiring {0, 1, omega}
 * ========================================================================= */

typedef enum {
    ZC_MULT_ZERO = 0,
    ZC_MULT_ONE  = 1,
    ZC_MULT_MANY = 2
} ZcMult;

static inline ZcMult zc_mult_add(ZcMult a, ZcMult b) {
    if (a == ZC_MULT_ZERO) return b;
    if (b == ZC_MULT_ZERO) return a;
    return ZC_MULT_MANY;
}

static inline ZcMult zc_mult_mul(ZcMult a, ZcMult b) {
    if (a == ZC_MULT_ZERO || b == ZC_MULT_ZERO) return ZC_MULT_ZERO;
    if (a == ZC_MULT_ONE) return b;
    if (b == ZC_MULT_ONE) return a;
    return ZC_MULT_MANY;
}

/* Graded linear partial order: 0 and 1 are incomparable; omega dominates both. */
static inline bool zc_mult_le(ZcMult a, ZcMult b) {
    return (a == b) || (b == ZC_MULT_MANY);
}

static inline bool zc_mult_discardable(ZcMult a) {
    return (a == ZC_MULT_ZERO) || (a == ZC_MULT_MANY);
}

static inline bool zc_rd_checked_add_i64(int64_t a, int64_t b, int64_t *out) {
    if (b > 0 && a > INT64_MAX - b) return false;
    if (b < 0 && a < INT64_MIN - b) return false;
    *out = a + b;
    return true;
}

static inline bool zc_rd_checked_mul2_add_i64(int64_t a, int64_t add, int64_t *out) {
    int64_t doubled = 0;
    if (!zc_rd_checked_add_i64(a, a, &doubled)) return false;
    return zc_rd_checked_add_i64(doubled, add, out);
}

static inline bool zc_mult_is_valid(ZcMult a) {
    return (a == ZC_MULT_ZERO) || (a == ZC_MULT_ONE) || (a == ZC_MULT_MANY);
}

static inline ZcMult zc_mult_cbv_scale(ZcMult a) {
    return (a == ZC_MULT_ZERO) ? ZC_MULT_ZERO : ZC_MULT_ONE;
}

/* =========================================================================
 * 2. Static QTT + Region + DPS Type Checker (Zero Heap, Flat AST)
 * ========================================================================= */

typedef enum {
    ZC_RD_OK = 0,
    ZC_RD_ERR_INVALID_ARG      = -1,
    ZC_RD_ERR_CAPACITY         = -2,
    ZC_RD_ERR_REGION_OOB       = -3,
    ZC_RD_ERR_REGION_ESCAPE    = -4,
    ZC_RD_ERR_LINEAR_DUPLICATE = -5,
    ZC_RD_ERR_LINEAR_DROP      = -6,
    ZC_RD_ERR_LINEAR_PROMOTE   = -7,
    ZC_RD_ERR_ERASED_USE       = -8,
    ZC_RD_ERR_CURSOR_OVERFLOW  = -9,
    ZC_RD_ERR_READ_OOB         = -10,
    ZC_RD_ERR_TYPE_MISMATCH    = -11,
    ZC_RD_ERR_EDGE_ESCAPE      = -12,
    ZC_RD_ERR_LIFO_ORDER       = -13,
    ZC_RD_ERR_UNSEALED_CURSORS = -14,
    ZC_RD_ERR_STALE_HANDLE     = -15,
    ZC_RD_ERR_CURSOR_INACTIVE  = -16,
    ZC_RD_ERR_OOM              = -17,
    ZC_RD_ERR_ARITH_OVERFLOW   = -18
} ZcRdStatus;

typedef enum {
    ZC_TY_UNIT = 0,
    ZC_TY_INT,
    ZC_TY_CURSOR,
    ZC_TY_PACKED,
    ZC_TY_PAIR
} ZcRdTypeKind;

typedef struct {
    ZcRdTypeKind kind;
    uint32_t region;
    uint32_t cap;     /* cursor: capacity words; packed: len words */
    uint32_t written; /* cursor: written words */
    uint32_t left;    /* pair: left type id */
    uint32_t right;   /* pair: right type id */
} ZcRdType;

typedef enum {
    ZC_EXPR_UNIT = 0,
    ZC_EXPR_LIT,
    ZC_EXPR_VAR,
    ZC_EXPR_PAIR,
    ZC_EXPR_LET_VAL,
    ZC_EXPR_LET_PAIR,
    ZC_EXPR_LET_REGION,
    ZC_EXPR_ALLOC_CURSOR,
    ZC_EXPR_WRITE_CURSOR,
    ZC_EXPR_SPLIT_CURSOR,
    ZC_EXPR_SEAL_CURSOR,
    ZC_EXPR_READ_PACKED,
    ZC_EXPR_ADD_GRAPH_EDGE
} ZcRdExprKind;

typedef struct {
    ZcRdExprKind kind;
    int64_t  lit_val;
    uint32_t a;      /* child 0 / var idx / region / src_region */
    uint32_t b;      /* child 1 / cap / split k / read off / dst_region */
    ZcMult   mult1;  /* LET_VAL / LET_PAIR first binding mult */
    ZcMult   mult2;  /* LET_PAIR second binding mult */
} ZcRdExpr;

typedef struct {
    ZcRdType types[ZC_RD_MAX_TYPES];
    uint32_t type_count;
    ZcRdExpr nodes[ZC_RD_MAX_NODES];
    uint32_t node_count;
} ZcRdProgram;

typedef struct {
    uint32_t out_type_id;
    uint32_t max_depth_seen;
    uint32_t region_words_required[ZC_RD_MAX_DEPTH];
} ZcRdCheckResult;

static inline void zc_rd_prog_init(ZcRdProgram *p) {
    memset(p, 0, sizeof(*p));
}

static inline uint32_t zc_rd_intern_type(ZcRdProgram *p, ZcRdType t) {
    if (!p) return ZC_RD_NONE;
    for (uint32_t i = 0u; i < p->type_count; i++) {
        const ZcRdType *cur = &p->types[i];
        if (cur->kind == t.kind && cur->region == t.region &&
            cur->cap == t.cap && cur->written == t.written &&
            cur->left == t.left && cur->right == t.right) {
            return i;
        }
    }
    if (p->type_count >= ZC_RD_MAX_TYPES) return ZC_RD_NONE;
    uint32_t id = p->type_count++;
    p->types[id] = t;
    return id;
}

static inline uint32_t zc_rd_ty_unit(ZcRdProgram *p) {
    ZcRdType t;
    memset(&t, 0, sizeof(t));
    t.kind = ZC_TY_UNIT;
    return zc_rd_intern_type(p, t);
}

static inline uint32_t zc_rd_ty_int(ZcRdProgram *p) {
    ZcRdType t;
    memset(&t, 0, sizeof(t));
    t.kind = ZC_TY_INT;
    return zc_rd_intern_type(p, t);
}

static inline uint32_t zc_rd_ty_cursor(ZcRdProgram *p, uint32_t region, uint32_t cap, uint32_t written) {
    ZcRdType t;
    memset(&t, 0, sizeof(t));
    t.kind = ZC_TY_CURSOR;
    t.region = region;
    t.cap = cap;
    t.written = written;
    return zc_rd_intern_type(p, t);
}

static inline uint32_t zc_rd_ty_packed(ZcRdProgram *p, uint32_t region, uint32_t len) {
    ZcRdType t;
    memset(&t, 0, sizeof(t));
    t.kind = ZC_TY_PACKED;
    t.region = region;
    t.cap = len;
    return zc_rd_intern_type(p, t);
}

static inline uint32_t zc_rd_ty_pair(ZcRdProgram *p, uint32_t left, uint32_t right) {
    if (left == ZC_RD_NONE || right == ZC_RD_NONE) return ZC_RD_NONE;
    ZcRdType t;
    memset(&t, 0, sizeof(t));
    t.kind = ZC_TY_PAIR;
    t.left = left;
    t.right = right;
    return zc_rd_intern_type(p, t);
}

static inline bool zc_rd_type_is_linear_rec(const ZcRdProgram *p, uint32_t tid, uint32_t fuel) {
    if (!p || tid >= p->type_count || fuel == 0u) return false;
    const ZcRdType *t = &p->types[tid];
    switch (t->kind) {
        case ZC_TY_CURSOR: return true;
        case ZC_TY_PAIR:
            return zc_rd_type_is_linear_rec(p, t->left, fuel - 1u) ||
                   zc_rd_type_is_linear_rec(p, t->right, fuel - 1u);
        default:
            return false;
    }
}

static inline bool zc_rd_type_is_linear(const ZcRdProgram *p, uint32_t tid) {
    return zc_rd_type_is_linear_rec(p, tid, ZC_RD_MAX_TYPES);
}

static inline bool zc_rd_type_wf_in_rec(const ZcRdProgram *p, uint32_t tid, uint32_t depth, uint32_t fuel) {
    if (!p || tid >= p->type_count || fuel == 0u) return false;
    const ZcRdType *t = &p->types[tid];
    switch (t->kind) {
        case ZC_TY_UNIT:
        case ZC_TY_INT:
            return true;
        case ZC_TY_CURSOR:
            return (t->region < depth) && (t->written <= t->cap);
        case ZC_TY_PACKED:
            return (t->region < depth);
        case ZC_TY_PAIR:
            return zc_rd_type_wf_in_rec(p, t->left, depth, fuel - 1u) &&
                   zc_rd_type_wf_in_rec(p, t->right, depth, fuel - 1u);
        default:
            return false;
    }
}

static inline bool zc_rd_type_wf_in(const ZcRdProgram *p, uint32_t tid, uint32_t depth) {
    return zc_rd_type_wf_in_rec(p, tid, depth, ZC_RD_MAX_TYPES);
}

static inline uint32_t zc_rd_add_expr(ZcRdProgram *p, ZcRdExpr e) {
    if (!p || p->node_count >= ZC_RD_MAX_NODES) return ZC_RD_NONE;
    uint32_t id = p->node_count++;
    p->nodes[id] = e;
    return id;
}

static inline uint32_t zc_rd_expr_unit(ZcRdProgram *p) {
    ZcRdExpr e; memset(&e, 0, sizeof(e)); e.kind = ZC_EXPR_UNIT;
    return zc_rd_add_expr(p, e);
}

static inline uint32_t zc_rd_expr_lit(ZcRdProgram *p, int64_t val) {
    ZcRdExpr e; memset(&e, 0, sizeof(e)); e.kind = ZC_EXPR_LIT; e.lit_val = val;
    return zc_rd_add_expr(p, e);
}

static inline uint32_t zc_rd_expr_var(ZcRdProgram *p, uint32_t debruijn_idx) {
    ZcRdExpr e; memset(&e, 0, sizeof(e)); e.kind = ZC_EXPR_VAR; e.a = debruijn_idx;
    return zc_rd_add_expr(p, e);
}

static inline uint32_t zc_rd_expr_pair(ZcRdProgram *p, uint32_t e1, uint32_t e2) {
    ZcRdExpr e; memset(&e, 0, sizeof(e)); e.kind = ZC_EXPR_PAIR; e.a = e1; e.b = e2;
    return zc_rd_add_expr(p, e);
}

static inline uint32_t zc_rd_expr_let_val(ZcRdProgram *p, uint32_t e1, ZcMult pi, uint32_t e2) {
    ZcRdExpr e; memset(&e, 0, sizeof(e));
    e.kind = ZC_EXPR_LET_VAL; e.a = e1; e.b = e2; e.mult1 = pi;
    return zc_rd_add_expr(p, e);
}

static inline uint32_t zc_rd_expr_let_pair(ZcRdProgram *p, uint32_t e1,
                                           ZcMult pi1, ZcMult pi2, uint32_t e2) {
    ZcRdExpr e; memset(&e, 0, sizeof(e));
    e.kind = ZC_EXPR_LET_PAIR; e.a = e1; e.b = e2; e.mult1 = pi1; e.mult2 = pi2;
    return zc_rd_add_expr(p, e);
}

static inline uint32_t zc_rd_expr_let_region(ZcRdProgram *p, uint32_t cap_words, uint32_t body) {
    ZcRdExpr e; memset(&e, 0, sizeof(e));
    e.kind = ZC_EXPR_LET_REGION; e.a = cap_words; e.b = body;
    return zc_rd_add_expr(p, e);
}

static inline uint32_t zc_rd_expr_alloc_cursor(ZcRdProgram *p, uint32_t region, uint32_t cap_words) {
    ZcRdExpr e; memset(&e, 0, sizeof(e));
    e.kind = ZC_EXPR_ALLOC_CURSOR; e.a = region; e.b = cap_words;
    return zc_rd_add_expr(p, e);
}

static inline uint32_t zc_rd_expr_write_cursor(ZcRdProgram *p, uint32_t e_cur, uint32_t e_val) {
    ZcRdExpr e; memset(&e, 0, sizeof(e));
    e.kind = ZC_EXPR_WRITE_CURSOR; e.a = e_cur; e.b = e_val;
    return zc_rd_add_expr(p, e);
}

static inline uint32_t zc_rd_expr_split_cursor(ZcRdProgram *p, uint32_t e_cur, uint32_t k_words) {
    ZcRdExpr e; memset(&e, 0, sizeof(e));
    e.kind = ZC_EXPR_SPLIT_CURSOR; e.a = e_cur; e.b = k_words;
    return zc_rd_add_expr(p, e);
}

static inline uint32_t zc_rd_expr_seal_cursor(ZcRdProgram *p, uint32_t e_cur) {
    ZcRdExpr e; memset(&e, 0, sizeof(e));
    e.kind = ZC_EXPR_SEAL_CURSOR; e.a = e_cur;
    return zc_rd_add_expr(p, e);
}

static inline uint32_t zc_rd_expr_read_packed(ZcRdProgram *p, uint32_t e_ref, uint32_t word_off) {
    ZcRdExpr e; memset(&e, 0, sizeof(e));
    e.kind = ZC_EXPR_READ_PACKED; e.a = e_ref; e.b = word_off;
    return zc_rd_add_expr(p, e);
}

static inline uint32_t zc_rd_expr_add_graph_edge(ZcRdProgram *p, uint32_t src_region, uint32_t dst_region) {
    ZcRdExpr e; memset(&e, 0, sizeof(e));
    e.kind = ZC_EXPR_ADD_GRAPH_EDGE; e.a = src_region; e.b = dst_region;
    return zc_rd_add_expr(p, e);
}

typedef struct {
    ZcMult   orig_mult;
    ZcMult   rem_mult;
    uint32_t type_id;
} ZcRdCtxEntry;

typedef struct {
    ZcRdCtxEntry entries[ZC_RD_MAX_CTX]; /* stack order: top is entries[len - 1] = var 0 */
    uint32_t len;
} ZcRdCtx;

static inline ZcRdStatus zc_rd_check_mult_allowed(const ZcRdProgram *p, ZcMult pi, uint32_t tid) {
    if (!zc_mult_is_valid(pi)) return ZC_RD_ERR_INVALID_ARG;
    if (zc_rd_type_is_linear(p, tid)) {
        if (pi == ZC_MULT_MANY) return ZC_RD_ERR_LINEAR_PROMOTE;
        if (pi == ZC_MULT_ZERO) return ZC_RD_ERR_LINEAR_DROP;
    }
    return ZC_RD_OK;
}

static inline ZcRdStatus zc_rd_typecheck_rec(
    ZcRdProgram *p,
    uint32_t depth,
    ZcRdCtx *ctx,
    uint32_t expr_id,
    uint32_t rec_depth,
    bool erased,
    uint32_t *out_tid,
    ZcRdCheckResult *res)
{
    if (!p || !ctx || !out_tid || !res || expr_id >= p->node_count || rec_depth >= ZC_RD_MAX_NODES) {
        return ZC_RD_ERR_INVALID_ARG;
    }
    if (!erased && depth > res->max_depth_seen) res->max_depth_seen = depth;
    const ZcRdExpr e = p->nodes[expr_id];

    switch (e.kind) {
        case ZC_EXPR_UNIT: {
            uint32_t tid = zc_rd_ty_unit(p);
            if (tid == ZC_RD_NONE) return ZC_RD_ERR_CAPACITY;
            *out_tid = tid;
            return ZC_RD_OK;
        }
        case ZC_EXPR_LIT: {
            uint32_t tid = zc_rd_ty_int(p);
            if (tid == ZC_RD_NONE) return ZC_RD_ERR_CAPACITY;
            *out_tid = tid;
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
            ZcRdStatus st = zc_rd_typecheck_rec(p, depth, ctx, e.a, rec_depth + 1u, erased, &t1, res);
            if (st != ZC_RD_OK) return st;
            st = zc_rd_typecheck_rec(p, depth, ctx, e.b, rec_depth + 1u, erased, &t2, res);
            if (st != ZC_RD_OK) return st;
            uint32_t tp = zc_rd_ty_pair(p, t1, t2);
            if (tp == ZC_RD_NONE) return ZC_RD_ERR_CAPACITY;
            *out_tid = tp;
            return ZC_RD_OK;
        }
        case ZC_EXPR_LET_VAL: {
            if (!zc_mult_is_valid(e.mult1)) return ZC_RD_ERR_INVALID_ARG;
            uint32_t t1 = ZC_RD_NONE;
            ZcRdCtx saved;
            bool masked = (zc_mult_cbv_scale(e.mult1) == ZC_MULT_ZERO);
            if (masked) {
                /* Erased 0-binding: Gamma = 0*Gamma1 + Gamma2.
                   Matches Lean `typecheckAlg` (`ctxMany Gamma`): outer vars are
                   freely readable inside erased e1 without consuming runtime
                   multiplicities or runtime region word budgets. */
                saved = *ctx;
                for (uint32_t i = 0u; i < ctx->len; i++) {
                    ctx->entries[i].orig_mult = ZC_MULT_MANY;
                    ctx->entries[i].rem_mult  = ZC_MULT_MANY;
                }
            }
            ZcRdStatus st = zc_rd_typecheck_rec(p, depth, ctx, e.a, rec_depth + 1u,
                                                erased || masked, &t1, res);
            if (masked) {
                *ctx = saved;
            }
            if (st != ZC_RD_OK) return st;
            st = zc_rd_check_mult_allowed(p, e.mult1, t1);
            if (st != ZC_RD_OK) return st;
            if (ctx->len >= ZC_RD_MAX_CTX) return ZC_RD_ERR_CAPACITY;
            ctx->entries[ctx->len].orig_mult = e.mult1;
            ctx->entries[ctx->len].rem_mult  = e.mult1;
            ctx->entries[ctx->len].type_id   = t1;
            ctx->len++;
            uint32_t t2 = ZC_RD_NONE;
            st = zc_rd_typecheck_rec(p, depth, ctx, e.b, rec_depth + 1u, erased, &t2, res);
            ZcMult leftover = ctx->entries[ctx->len - 1u].rem_mult;
            ctx->len--;
            if (st != ZC_RD_OK) return st;
            if (!zc_mult_discardable(leftover)) {
                return ZC_RD_ERR_LINEAR_DROP;
            }
            *out_tid = t2;
            return ZC_RD_OK;
        }
        case ZC_EXPR_LET_PAIR: {
            if (!zc_mult_is_valid(e.mult1) || !zc_mult_is_valid(e.mult2)) {
                return ZC_RD_ERR_INVALID_ARG;
            }
            uint32_t tp = ZC_RD_NONE;
            ZcRdCtx saved;
            bool masked = (zc_mult_cbv_scale(zc_mult_add(e.mult1, e.mult2)) == ZC_MULT_ZERO);
            if (masked) {
                saved = *ctx;
                for (uint32_t i = 0u; i < ctx->len; i++) {
                    ctx->entries[i].orig_mult = ZC_MULT_MANY;
                    ctx->entries[i].rem_mult  = ZC_MULT_MANY;
                }
            }
            ZcRdStatus st = zc_rd_typecheck_rec(p, depth, ctx, e.a, rec_depth + 1u,
                                                erased || masked, &tp, res);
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
            /* Match Lean De Bruijn order: ((pi1, t1) :: (pi2, t2) :: Gamma)
               => var 0 is t1 (top), var 1 is t2 (second from top). */
            ctx->entries[ctx->len].orig_mult = e.mult2;
            ctx->entries[ctx->len].rem_mult  = e.mult2;
            ctx->entries[ctx->len].type_id   = t2;
            ctx->entries[ctx->len + 1u].orig_mult = e.mult1;
            ctx->entries[ctx->len + 1u].rem_mult  = e.mult1;
            ctx->entries[ctx->len + 1u].type_id   = t1;
            ctx->len += 2u;
            uint32_t tout = ZC_RD_NONE;
            st = zc_rd_typecheck_rec(p, depth, ctx, e.b, rec_depth + 1u, erased, &tout, res);
            ZcMult rem1 = ctx->entries[ctx->len - 1u].rem_mult;
            ZcMult rem2 = ctx->entries[ctx->len - 2u].rem_mult;
            ctx->len -= 2u;
            if (st != ZC_RD_OK) return st;
            if (!zc_mult_discardable(rem1) || !zc_mult_discardable(rem2)) {
                return ZC_RD_ERR_LINEAR_DROP;
            }
            *out_tid = tout;
            return ZC_RD_OK;
        }
        case ZC_EXPR_LET_REGION: {
            if (depth + 1u > ZC_RD_MAX_DEPTH) return ZC_RD_ERR_CAPACITY;
            uint32_t tbody = ZC_RD_NONE;
            uint32_t prev_req = res->region_words_required[depth];
            if (!erased) {
                res->region_words_required[depth] = 0u;
            }
            ZcRdStatus st = zc_rd_typecheck_rec(p, depth + 1u, ctx, e.b, rec_depth + 1u,
                                                erased, &tbody, res);
            uint32_t inner_req = 0u;
            if (!erased) {
                inner_req = res->region_words_required[depth];
                res->region_words_required[depth] = (inner_req > prev_req) ? inner_req : prev_req;
            }
            if (st != ZC_RD_OK) return st;
            /* Tofte-Talpin non-escape side condition: result MUST be wfIn(depth)! */
            if (!zc_rd_type_wf_in(p, tbody, depth)) {
                return ZC_RD_ERR_REGION_ESCAPE;
            }
            if (!erased && inner_req > e.a) {
                return ZC_RD_ERR_OOM;
            }
            *out_tid = tbody;
            return ZC_RD_OK;
        }
        case ZC_EXPR_ALLOC_CURSOR: {
            if (e.a >= depth) return ZC_RD_ERR_REGION_OOB;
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
            ZcRdStatus st = zc_rd_typecheck_rec(p, depth, ctx, e.a, rec_depth + 1u, erased, &tc, res);
            if (st != ZC_RD_OK) return st;
            if (p->types[tc].kind != ZC_TY_CURSOR) return ZC_RD_ERR_TYPE_MISMATCH;
            st = zc_rd_typecheck_rec(p, depth, ctx, e.b, rec_depth + 1u, erased, &tv, res);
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
            ZcRdStatus st = zc_rd_typecheck_rec(p, depth, ctx, e.a, rec_depth + 1u, erased, &tc, res);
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
            ZcRdStatus st = zc_rd_typecheck_rec(p, depth, ctx, e.a, rec_depth + 1u, erased, &tc, res);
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
            ZcRdStatus st = zc_rd_typecheck_rec(p, depth, ctx, e.a, rec_depth + 1u, erased, &tr, res);
            if (st != ZC_RD_OK) return st;
            if (p->types[tr].kind != ZC_TY_PACKED) return ZC_RD_ERR_TYPE_MISMATCH;
            if (e.b >= p->types[tr].cap) return ZC_RD_ERR_READ_OOB;
            uint32_t ti = zc_rd_ty_int(p);
            if (ti == ZC_RD_NONE) return ZC_RD_ERR_CAPACITY;
            *out_tid = ti;
            return ZC_RD_OK;
        }
        case ZC_EXPR_ADD_GRAPH_EDGE: {
            /* #1/#2 outlives discipline: src_region < depth, dst_region < depth,
               and dst_region <= src_region (outer frames never point to inner frames). */
            if (e.a >= depth || e.b >= depth) return ZC_RD_ERR_REGION_OOB;
            if (e.b > e.a) return ZC_RD_ERR_EDGE_ESCAPE;
            uint32_t tu = zc_rd_ty_unit(p);
            if (tu == ZC_RD_NONE) return ZC_RD_ERR_CAPACITY;
            *out_tid = tu;
            return ZC_RD_OK;
        }
        default:
            return ZC_RD_ERR_INVALID_ARG;
    }
}

static inline ZcRdStatus zc_rd_typecheck(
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
    /* init_mults[0] = De Bruijn var 0 -> stored at top ctx.entries[len - 1] */
    for (uint32_t i = 0u; i < init_ctx_len; i++) {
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
    ZcRdStatus st = zc_rd_typecheck_rec(p, init_depth, &ctx, root_expr_id, 0u, false, &tid, out_res);
    if (st != ZC_RD_OK) return st;

    for (uint32_t i = 0u; i < ctx.len; i++) {
        if (!zc_mult_discardable(ctx.entries[i].rem_mult)) {
            return ZC_RD_ERR_LINEAR_DROP;
        }
    }
    out_res->out_type_id = tid;
    return ZC_RD_OK;
}

/* =========================================================================
 * 3. Zero-Heap LIFO Region Stack (O(1) Push/Pop, Zero Fragmentation)
 * ========================================================================= */

typedef struct {
    uint32_t base_off;
    uint32_t cap_bytes;
    uint32_t used_bytes;
    uint32_t gen;
    uint32_t active_cursors;
} ZcRegionFrame;

typedef struct {
    uint8_t *buf;
    uint32_t total_cap;
    uint32_t reserved_bytes;
    uint32_t peak_reserved_bytes;
    uint32_t depth;
    uint32_t next_gen;
    uint32_t total_pushes;
    uint32_t total_pops;
    uint32_t total_cursors;
    ZcRegionFrame frames[ZC_RD_MAX_DEPTH];
} ZcRegionStack;

/** Opaque linear write cursor handle (zero raw T* pointers). */
typedef struct {
    uint32_t region;
    uint32_t gen;
    uint32_t start_off; /* relative to frame base_off */
    uint32_t cur_off;   /* relative to frame base_off */
    uint32_t lim_off;   /* relative to frame base_off */
    uint8_t  active;    /* 1 = live linear token, 0 = consumed/moved/sealed */
} ZcDpsCursor;

/** Opaque shareable immutable packed slice handle (multiplicity omega inside region). */
typedef struct {
    uint32_t region;
    uint32_t gen;
    uint32_t start_off; /* relative to frame base_off */
    uint32_t len_bytes;
} ZcPackedSlice;

static inline ZcRdStatus zc_rstack_init(ZcRegionStack *rs, uint8_t *buf, uint32_t cap_bytes) {
    if (!rs || !buf || cap_bytes == 0u) return ZC_RD_ERR_INVALID_ARG;
    memset(rs, 0, sizeof(*rs));
    rs->buf = buf;
    rs->total_cap = cap_bytes;
    rs->next_gen = 1u;
    return ZC_RD_OK;
}

static inline ZcRdStatus zc_rstack_push(ZcRegionStack *rs, uint32_t frame_cap_bytes, uint32_t *out_region_id) {
    if (!rs || !out_region_id) return ZC_RD_ERR_INVALID_ARG;
    if (rs->depth >= ZC_RD_MAX_DEPTH) return ZC_RD_ERR_CAPACITY;
    uint32_t aligned_cap = zc_rd_align_up(frame_cap_bytes, ZC_RD_ALIGN);
    if (aligned_cap < frame_cap_bytes) return ZC_RD_ERR_OOM;
    if (rs->total_cap - rs->reserved_bytes < aligned_cap) return ZC_RD_ERR_OOM;

    uint32_t id = rs->depth++;
    ZcRegionFrame *f = &rs->frames[id];
    f->base_off       = rs->reserved_bytes;
    f->cap_bytes      = aligned_cap;
    f->used_bytes     = 0u;
    if (rs->next_gen == 0u) rs->next_gen = 1u;
    f->gen            = rs->next_gen++;
    f->active_cursors = 0u;

    rs->reserved_bytes += aligned_cap;
    if (rs->reserved_bytes > rs->peak_reserved_bytes) {
        rs->peak_reserved_bytes = rs->reserved_bytes;
    }
    rs->total_pushes++;
    *out_region_id = id;
    return ZC_RD_OK;
}

static inline ZcRdStatus zc_rstack_pop(ZcRegionStack *rs, uint32_t region_id) {
    if (!rs || rs->depth == 0u) return ZC_RD_ERR_LIFO_ORDER;
    if (region_id != rs->depth - 1u) return ZC_RD_ERR_LIFO_ORDER;
    ZcRegionFrame *f = &rs->frames[region_id];
    if (f->active_cursors != 0u) return ZC_RD_ERR_UNSEALED_CURSORS;

    rs->reserved_bytes = f->base_off;
    f->gen = 0u;
    f->used_bytes = 0u;
    f->cap_bytes = 0u;
    rs->depth--;
    rs->total_pops++;
    return ZC_RD_OK;
}

static inline ZcRdStatus zc_rstack_alloc_cursor(
    ZcRegionStack *rs,
    uint32_t region_id,
    uint32_t cap_bytes,
    ZcDpsCursor *out_cur)
{
    if (!rs || !out_cur) return ZC_RD_ERR_INVALID_ARG;
    memset(out_cur, 0, sizeof(*out_cur));
    if (region_id >= rs->depth) return ZC_RD_ERR_REGION_OOB;
    ZcRegionFrame *f = &rs->frames[region_id];
    if (f->active_cursors == UINT32_MAX) return ZC_RD_ERR_CAPACITY;
    uint32_t aligned = zc_rd_align_up(cap_bytes, ZC_RD_ALIGN);
    if (aligned < cap_bytes) return ZC_RD_ERR_OOM;
    if (f->cap_bytes - f->used_bytes < aligned) return ZC_RD_ERR_OOM;

    out_cur->region    = region_id;
    out_cur->gen       = f->gen;
    out_cur->start_off = f->used_bytes;
    out_cur->cur_off   = f->used_bytes;
    out_cur->lim_off   = f->used_bytes + aligned;
    out_cur->active    = 1u;

    f->used_bytes += aligned;
    f->active_cursors++;
    rs->total_cursors++;
    return ZC_RD_OK;
}

static inline ZcRdStatus zc_dps_validate_cursor(const ZcRegionStack *rs, const ZcDpsCursor *c) {
    if (!rs || !c) return ZC_RD_ERR_INVALID_ARG;
    if (!c->active) return ZC_RD_ERR_CURSOR_INACTIVE;
    if (c->region >= rs->depth) return ZC_RD_ERR_STALE_HANDLE;
    const ZcRegionFrame *f = &rs->frames[c->region];
    if (f->gen == 0u || f->gen != c->gen) return ZC_RD_ERR_STALE_HANDLE;
    if (c->start_off > c->cur_off || c->cur_off > c->lim_off || c->lim_off > f->used_bytes) {
        return ZC_RD_ERR_CURSOR_OVERFLOW;
    }
    return ZC_RD_OK;
}

static inline ZcRdStatus zc_dps_validate_slice(const ZcRegionStack *rs, ZcPackedSlice s) {
    if (!rs) return ZC_RD_ERR_INVALID_ARG;
    if (s.region >= rs->depth) return ZC_RD_ERR_STALE_HANDLE;
    const ZcRegionFrame *f = &rs->frames[s.region];
    if (f->gen == 0u || f->gen != s.gen) return ZC_RD_ERR_STALE_HANDLE;
    if (s.start_off > f->used_bytes || s.len_bytes > f->used_bytes - s.start_off) {
        return ZC_RD_ERR_READ_OOB;
    }
    return ZC_RD_OK;
}

/* =========================================================================
 * 4. Linear DPS Write, Disjoint Split & Immutable Seal Operations
 * ========================================================================= */

static inline ZcRdStatus zc_dps_write_u32(ZcRegionStack *rs, ZcDpsCursor *c, uint32_t val) {
    ZcRdStatus st = zc_dps_validate_cursor(rs, c);
    if (st != ZC_RD_OK) return st;
    if (c->lim_off - c->cur_off < 4u) return ZC_RD_ERR_CURSOR_OVERFLOW;
    size_t abs_off = (size_t)rs->frames[c->region].base_off + (size_t)c->cur_off;
    zc_rd_store_u32(rs->buf, abs_off, val);
    c->cur_off += 4u;
    return ZC_RD_OK;
}

static inline ZcRdStatus zc_dps_write_i32(ZcRegionStack *rs, ZcDpsCursor *c, int32_t val) {
    ZcRdStatus st = zc_dps_validate_cursor(rs, c);
    if (st != ZC_RD_OK) return st;
    if (c->lim_off - c->cur_off < 4u) return ZC_RD_ERR_CURSOR_OVERFLOW;
    size_t abs_off = (size_t)rs->frames[c->region].base_off + (size_t)c->cur_off;
    zc_rd_store_i32(rs->buf, abs_off, val);
    c->cur_off += 4u;
    return ZC_RD_OK;
}

static inline ZcRdStatus zc_dps_write_u64(ZcRegionStack *rs, ZcDpsCursor *c, uint64_t val) {
    ZcRdStatus st = zc_dps_validate_cursor(rs, c);
    if (st != ZC_RD_OK) return st;
    if (c->lim_off - c->cur_off < 8u) return ZC_RD_ERR_CURSOR_OVERFLOW;
    size_t abs_off = (size_t)rs->frames[c->region].base_off + (size_t)c->cur_off;
    zc_rd_store_u64(rs->buf, abs_off, val);
    c->cur_off += 8u;
    return ZC_RD_OK;
}

static inline ZcRdStatus zc_dps_write_i64(ZcRegionStack *rs, ZcDpsCursor *c, int64_t val) {
    ZcRdStatus st = zc_dps_validate_cursor(rs, c);
    if (st != ZC_RD_OK) return st;
    if (c->lim_off - c->cur_off < 8u) return ZC_RD_ERR_CURSOR_OVERFLOW;
    size_t abs_off = (size_t)rs->frames[c->region].base_off + (size_t)c->cur_off;
    zc_rd_store_i64(rs->buf, abs_off, val);
    c->cur_off += 8u;
    return ZC_RD_OK;
}

/** Consumes linear cursor `parent` and partitions `[cur, lim)` into two strictly
    disjoint non-aliasing linear cursors `left = [cur, cur + left_bytes)` and
    `right = [cur + left_bytes, lim)`. */
static inline ZcRdStatus zc_dps_split(
    ZcRegionStack *rs,
    ZcDpsCursor *parent,
    uint32_t left_bytes,
    ZcDpsCursor *out_left,
    ZcDpsCursor *out_right)
{
    if (!out_left || !out_right || out_left == out_right) return ZC_RD_ERR_INVALID_ARG;
    ZcRdStatus st = zc_dps_validate_cursor(rs, parent);
    if (st != ZC_RD_OK) return st;
    if (rs->frames[parent->region].active_cursors == UINT32_MAX) return ZC_RD_ERR_CAPACITY;
    uint32_t rem = parent->lim_off - parent->cur_off;
    if (left_bytes > rem) return ZC_RD_ERR_CURSOR_OVERFLOW;

    ZcDpsCursor p = *parent;
    parent->active = 0u; /* Linear consumption of parent token */

    out_left->region    = p.region;
    out_left->gen       = p.gen;
    out_left->start_off = p.cur_off;
    out_left->cur_off   = p.cur_off;
    out_left->lim_off   = p.cur_off + left_bytes;
    out_left->active    = 1u;

    out_right->region    = p.region;
    out_right->gen       = p.gen;
    out_right->start_off = p.cur_off + left_bytes;
    out_right->cur_off   = p.cur_off + left_bytes;
    out_right->lim_off   = p.lim_off;
    out_right->active    = 1u;

    /* 1 parent consumed, 2 children minted => net +1 active cursor in frame. */
    rs->frames[p.region].active_cursors++;
    return ZC_RD_OK;
}

/** Consumes linear cursor `c` and seals `[start_off, cur_off)` into a shareable
    immutable `ZcPackedSlice` (multiplicity omega inside `c->region`). */
static inline ZcRdStatus zc_dps_seal(
    ZcRegionStack *rs,
    ZcDpsCursor *c,
    ZcPackedSlice *out_slice)
{
    if (!out_slice) return ZC_RD_ERR_INVALID_ARG;
    ZcRdStatus st = zc_dps_validate_cursor(rs, c);
    if (st != ZC_RD_OK) return st;

    out_slice->region    = c->region;
    out_slice->gen       = c->gen;
    out_slice->start_off = c->start_off;
    out_slice->len_bytes = c->cur_off - c->start_off;

    c->active = 0u; /* Linear consumption */
    rs->frames[c->region].active_cursors--;
    return ZC_RD_OK;
}

static inline ZcRdStatus zc_dps_read_u32(const ZcRegionStack *rs, ZcPackedSlice s,
                                         uint32_t rel_off, uint32_t *out_val) {
    if (!out_val) return ZC_RD_ERR_INVALID_ARG;
    ZcRdStatus st = zc_dps_validate_slice(rs, s);
    if (st != ZC_RD_OK) return st;
    if (rel_off > s.len_bytes || s.len_bytes - rel_off < 4u) return ZC_RD_ERR_READ_OOB;
    size_t abs_off = (size_t)rs->frames[s.region].base_off + (size_t)s.start_off + (size_t)rel_off;
    *out_val = zc_rd_load_u32(rs->buf, abs_off);
    return ZC_RD_OK;
}

static inline ZcRdStatus zc_dps_read_i64(const ZcRegionStack *rs, ZcPackedSlice s,
                                         uint32_t rel_off, int64_t *out_val) {
    if (!out_val) return ZC_RD_ERR_INVALID_ARG;
    ZcRdStatus st = zc_dps_validate_slice(rs, s);
    if (st != ZC_RD_OK) return st;
    if (rel_off > s.len_bytes || s.len_bytes - rel_off < 8u) return ZC_RD_ERR_READ_OOB;
    size_t abs_off = (size_t)rs->frames[s.region].base_off + (size_t)s.start_off + (size_t)rel_off;
    *out_val = zc_rd_load_i64(rs->buf, abs_off);
    return ZC_RD_OK;
}

/* =========================================================================
 * 5. Gibbon-Style Packed Binary Trees via DPS (Zero Pointers, 16B / Node)
 *    Node record in preorder stream:
 *      [0..3]  uint32_t tag (0 = Leaf, 1 = Node)
 *      [4..7]  uint32_t meta (reserved = 0)
 *      [8..15] int64_t  val
 *    Followed immediately by packed left subtree then packed right subtree.
 * ========================================================================= */

#define ZC_DPS_TREE_TAG_LEAF   0u
#define ZC_DPS_TREE_TAG_NODE   1u
#define ZC_DPS_TREE_NODE_BYTES 16u

static inline uint32_t zc_dps_balanced_tree_nodes(uint32_t depth) {
    return (depth >= 30u) ? UINT32_MAX : ((1u << (depth + 1u)) - 1u);
}

static inline ZcRdStatus zc_dps_write_tree_leaf(ZcRegionStack *rs, ZcDpsCursor *c, int64_t val) {
    ZcRdStatus st = zc_dps_write_u32(rs, c, ZC_DPS_TREE_TAG_LEAF);
    if (st != ZC_RD_OK) return st;
    st = zc_dps_write_u32(rs, c, 0u);
    if (st != ZC_RD_OK) return st;
    return zc_dps_write_i64(rs, c, val);
}

static inline ZcRdStatus zc_dps_write_tree_node_hdr(ZcRegionStack *rs, ZcDpsCursor *c, int64_t val) {
    ZcRdStatus st = zc_dps_write_u32(rs, c, ZC_DPS_TREE_TAG_NODE);
    if (st != ZC_RD_OK) return st;
    st = zc_dps_write_u32(rs, c, 0u);
    if (st != ZC_RD_OK) return st;
    return zc_dps_write_i64(rs, c, val);
}

/** Builds a complete binary tree of height `depth` directly into caller's linear
    DPS cursor `c` (zero heap, zero pointers, strictly bounded, max depth < 30). */
static inline ZcRdStatus zc_dps_build_balanced_tree(
    ZcRegionStack *rs,
    ZcDpsCursor *c,
    uint32_t depth,
    int64_t base_val)
{
    if (depth >= 30u) return ZC_RD_ERR_OOM;
    if (depth == 0u) {
        return zc_dps_write_tree_leaf(rs, c, base_val);
    }
    int64_t left_val = 0, right_val = 0;
    if (!zc_rd_checked_mul2_add_i64(base_val, 1, &left_val) ||
        !zc_rd_checked_mul2_add_i64(base_val, 2, &right_val)) {
        return ZC_RD_ERR_ARITH_OVERFLOW;
    }
    ZcRdStatus st = zc_dps_write_tree_node_hdr(rs, c, base_val);
    if (st != ZC_RD_OK) return st;
    st = zc_dps_build_balanced_tree(rs, c, depth - 1u, left_val);
    if (st != ZC_RD_OK) return st;
    return zc_dps_build_balanced_tree(rs, c, depth - 1u, right_val);
}

/** Iterative O(1)-stack verifier and sum over a preorder packed binary tree
    (zero C recursion, zero stack overflow on arbitrary untrusted slices,
    checked int64_t addition). */
static inline ZcRdStatus zc_dps_tree_sum_and_verify(
    const ZcRegionStack *rs,
    ZcPackedSlice s,
    uint32_t *out_nodes,
    int64_t *out_sum)
{
    if (!out_nodes || !out_sum) return ZC_RD_ERR_INVALID_ARG;
    ZcRdStatus st = zc_dps_validate_slice(rs, s);
    if (st != ZC_RD_OK) return st;

    uint32_t pos = 0u;
    uint32_t nodes = 0u;
    uint32_t pending = 1u;
    int64_t sum = 0;

    while (pending > 0u) {
        if (s.len_bytes - pos < ZC_DPS_TREE_NODE_BYTES) return ZC_RD_ERR_READ_OOB;
        uint32_t tag = 0u;
        int64_t val = 0;
        st = zc_dps_read_u32(rs, s, pos, &tag);
        if (st != ZC_RD_OK) return st;
        st = zc_dps_read_i64(rs, s, pos + 8u, &val);
        if (st != ZC_RD_OK) return st;

        pos += ZC_DPS_TREE_NODE_BYTES;
        nodes++;
        if (!zc_rd_checked_add_i64(sum, val, &sum)) return ZC_RD_ERR_ARITH_OVERFLOW;
        pending--;

        if (tag == ZC_DPS_TREE_TAG_LEAF) {
            continue;
        }
        if (tag == ZC_DPS_TREE_TAG_NODE) {
            if (pending > UINT32_MAX - 2u) return ZC_RD_ERR_CAPACITY;
            pending += 2u;
            continue;
        }
        return ZC_RD_ERR_TYPE_MISMATCH;
    }
    if (pos != s.len_bytes) return ZC_RD_ERR_TYPE_MISMATCH;
    *out_nodes = nodes;
    *out_sum = sum;
    return ZC_RD_OK;
}

/** Iterative O(1)-stack Gibbon-style DPS tree transformation: reads packed tree
    `src` (in any active region) and writes mapped tree (`val + delta`) directly
    into caller's linear cursor `dst` (in caller's region). Zero pointers, zero
    heap, zero recursion, checked int64_t arithmetic! */
static inline ZcRdStatus zc_dps_map_tree_add(
    ZcRegionStack *rs,
    ZcPackedSlice src,
    ZcDpsCursor *dst,
    int64_t delta)
{
    ZcRdStatus st = zc_dps_validate_slice(rs, src);
    if (st != ZC_RD_OK) return st;
    st = zc_dps_validate_cursor(rs, dst);
    if (st != ZC_RD_OK) return st;

    uint32_t pos = 0u;
    uint32_t pending = 1u;

    while (pending > 0u) {
        if (src.len_bytes - pos < ZC_DPS_TREE_NODE_BYTES) return ZC_RD_ERR_READ_OOB;
        uint32_t tag = 0u;
        int64_t val = 0;
        st = zc_dps_read_u32(rs, src, pos, &tag);
        if (st != ZC_RD_OK) return st;
        st = zc_dps_read_i64(rs, src, pos + 8u, &val);
        if (st != ZC_RD_OK) return st;
        pos += ZC_DPS_TREE_NODE_BYTES;
        pending--;

        int64_t mapped = 0;
        if (!zc_rd_checked_add_i64(val, delta, &mapped)) return ZC_RD_ERR_ARITH_OVERFLOW;

        if (tag == ZC_DPS_TREE_TAG_LEAF) {
            st = zc_dps_write_tree_leaf(rs, dst, mapped);
            if (st != ZC_RD_OK) return st;
            continue;
        }
        if (tag == ZC_DPS_TREE_TAG_NODE) {
            st = zc_dps_write_tree_node_hdr(rs, dst, mapped);
            if (st != ZC_RD_OK) return st;
            if (pending > UINT32_MAX - 2u) return ZC_RD_ERR_CAPACITY;
            pending += 2u;
            continue;
        }
        return ZC_RD_ERR_TYPE_MISMATCH;
    }
    if (pos != src.len_bytes) return ZC_RD_ERR_TYPE_MISMATCH;
    return ZC_RD_OK;
}

/* =========================================================================
 * 6. Bridge to #1/#2 (Region-Safe Relative-Offset Packed Graph) &
 *    #10 (Succinct LOUDS Bitvector Packed via Linear DPS Cursor)
 * ========================================================================= */

/** Opaque typed region-qualified node handle (zero raw T* pointers). */
typedef struct {
    uint32_t region;
    uint32_t gen;
    uint32_t off;       /* byte offset relative to frame base_off */
    uint32_t max_edges;
} ZcRegionNodeRef;

/* On-buffer packed node layout (all accesses via memcpy):
 *   [0..7]   int64_t  payload
 *   [8..11]  uint32_t edge_count
 *   [12..15] uint32_t max_edges
 *   [16 + 12*i ..] edge i = { uint32_t dst_region, uint32_t dst_off, int32_t rel_off_bytes }
 */
#define ZC_RGRAPH_HDR_BYTES  16u
#define ZC_RGRAPH_EDGE_BYTES 12u

static inline bool zc_rgraph_node_bytes_checked(uint32_t max_edges, uint32_t *out_bytes) {
    if (!out_bytes) return false;
    if (max_edges > (UINT32_MAX - ZC_RGRAPH_HDR_BYTES) / ZC_RGRAPH_EDGE_BYTES) return false;
    uint32_t raw = ZC_RGRAPH_HDR_BYTES + max_edges * ZC_RGRAPH_EDGE_BYTES;
    uint32_t aligned = zc_rd_align_up(raw, ZC_RD_ALIGN);
    if (aligned < raw) return false;
    *out_bytes = aligned;
    return true;
}

static inline uint32_t zc_rgraph_node_bytes(uint32_t max_edges) {
    uint32_t out = 0u;
    return zc_rgraph_node_bytes_checked(max_edges, &out) ? out : 0u;
}

static inline ZcRdStatus zc_rgraph_alloc_node(
    ZcRegionStack *rs,
    uint32_t region,
    int64_t payload,
    uint32_t max_edges,
    ZcRegionNodeRef *out_node)
{
    if (!rs || !out_node) return ZC_RD_ERR_INVALID_ARG;
    uint32_t need = 0u;
    if (!zc_rgraph_node_bytes_checked(max_edges, &need)) return ZC_RD_ERR_OOM;
    ZcDpsCursor cur;
    ZcRdStatus st = zc_rstack_alloc_cursor(rs, region, need, &cur);
    if (st != ZC_RD_OK) return st;
    st = zc_dps_write_i64(rs, &cur, payload);
    if (st != ZC_RD_OK) goto rollback;
    st = zc_dps_write_u32(rs, &cur, 0u);
    if (st != ZC_RD_OK) goto rollback;
    st = zc_dps_write_u32(rs, &cur, max_edges);
    if (st != ZC_RD_OK) goto rollback;
    /* Reserve edge slots via zero-init through cursor */
    for (uint32_t i = 0u; i < max_edges; i++) {
        st = zc_dps_write_u32(rs, &cur, 0u); if (st != ZC_RD_OK) goto rollback;
        st = zc_dps_write_u32(rs, &cur, 0u); if (st != ZC_RD_OK) goto rollback;
        st = zc_dps_write_i32(rs, &cur, 0);  if (st != ZC_RD_OK) goto rollback;
    }
    ZcPackedSlice sealed;
    st = zc_dps_seal(rs, &cur, &sealed);
    if (st != ZC_RD_OK) goto rollback;

    out_node->region    = sealed.region;
    out_node->gen       = sealed.gen;
    out_node->off       = sealed.start_off;
    out_node->max_edges = max_edges;
    return ZC_RD_OK;

rollback:
    if (cur.active && cur.region < rs->depth) {
        ZcRegionFrame *f = &rs->frames[cur.region];
        if (f->active_cursors > 0u) f->active_cursors--;
        if (f->used_bytes == cur.lim_off) f->used_bytes = cur.start_off;
        cur.active = 0u;
    }
    return st;
}

static inline ZcRdStatus zc_rgraph_validate_node(const ZcRegionStack *rs, ZcRegionNodeRef n) {
    if (!rs) return ZC_RD_ERR_INVALID_ARG;
    if (n.region >= rs->depth) return ZC_RD_ERR_STALE_HANDLE;
    const ZcRegionFrame *f = &rs->frames[n.region];
    if (f->gen == 0u || f->gen != n.gen) return ZC_RD_ERR_STALE_HANDLE;
    uint32_t need = 0u;
    if (!zc_rgraph_node_bytes_checked(n.max_edges, &need)) return ZC_RD_ERR_READ_OOB;
    if (n.off > f->used_bytes || need > f->used_bytes - n.off) return ZC_RD_ERR_READ_OOB;
    size_t abs_off = (size_t)f->base_off + (size_t)n.off;
    uint32_t cnt = zc_rd_load_u32(rs->buf, abs_off + 8u);
    uint32_t stored_max = zc_rd_load_u32(rs->buf, abs_off + 12u);
    if (stored_max != n.max_edges || cnt > stored_max) return ZC_RD_ERR_READ_OOB;
    return ZC_RD_OK;
}

/** Enforces the #1/#2 outlives invariant (`dst.region <= src.region`) before
    storing a relative-offset packed edge inside `src`. */
static inline ZcRdStatus zc_rgraph_add_edge(
    ZcRegionStack *rs,
    ZcRegionNodeRef src,
    ZcRegionNodeRef dst)
{
    ZcRdStatus st = zc_rgraph_validate_node(rs, src);
    if (st != ZC_RD_OK) return st;
    st = zc_rgraph_validate_node(rs, dst);
    if (st != ZC_RD_OK) return st;
    /* Outlives discipline: an outer region may NEVER point into a younger inner region! */
    if (dst.region > src.region) {
        return ZC_RD_ERR_EDGE_ESCAPE;
    }
    size_t src_abs = (size_t)rs->frames[src.region].base_off + (size_t)src.off;
    size_t dst_abs = (size_t)rs->frames[dst.region].base_off + (size_t)dst.off;
    uint32_t cnt = zc_rd_load_u32(rs->buf, src_abs + 8u);
    uint32_t max_e = zc_rd_load_u32(rs->buf, src_abs + 12u);
    if (cnt >= max_e) return ZC_RD_ERR_CAPACITY;

    int64_t diff = (int64_t)dst_abs - (int64_t)src_abs;
    if (diff < (int64_t)INT32_MIN || diff > (int64_t)INT32_MAX) return ZC_RD_ERR_OOM;

    size_t edge_abs = src_abs + ZC_RGRAPH_HDR_BYTES + (size_t)cnt * ZC_RGRAPH_EDGE_BYTES;
    zc_rd_store_u32(rs->buf, edge_abs + 0u, dst.region);
    zc_rd_store_u32(rs->buf, edge_abs + 4u, dst.off);
    zc_rd_store_i32(rs->buf, edge_abs + 8u, (int32_t)diff);
    zc_rd_store_u32(rs->buf, src_abs + 8u, cnt + 1u);
    return ZC_RD_OK;
}

static inline ZcRdStatus zc_rgraph_follow_edge_payload(
    const ZcRegionStack *rs,
    ZcRegionNodeRef src,
    uint32_t edge_idx,
    int64_t *out_dst_payload)
{
    if (!out_dst_payload) return ZC_RD_ERR_INVALID_ARG;
    ZcRdStatus st = zc_rgraph_validate_node(rs, src);
    if (st != ZC_RD_OK) return st;
    size_t src_abs = (size_t)rs->frames[src.region].base_off + (size_t)src.off;
    uint32_t cnt = zc_rd_load_u32(rs->buf, src_abs + 8u);
    if (edge_idx >= cnt) return ZC_RD_ERR_READ_OOB;

    size_t edge_abs = src_abs + ZC_RGRAPH_HDR_BYTES + (size_t)edge_idx * ZC_RGRAPH_EDGE_BYTES;
    uint32_t dst_reg = zc_rd_load_u32(rs->buf, edge_abs + 0u);
    uint32_t dst_off = zc_rd_load_u32(rs->buf, edge_abs + 4u);
    int32_t  rel_off = zc_rd_load_i32(rs->buf, edge_abs + 8u);
    if (dst_reg >= rs->depth || dst_reg > src.region) return ZC_RD_ERR_STALE_HANDLE;

    int64_t computed_abs = (int64_t)src_abs + (int64_t)rel_off;
    size_t expected_abs = (size_t)rs->frames[dst_reg].base_off + (size_t)dst_off;
    if (computed_abs < 0 || (size_t)computed_abs != expected_abs) return ZC_RD_ERR_STALE_HANDLE;
    if (dst_off > rs->frames[dst_reg].used_bytes ||
        rs->frames[dst_reg].used_bytes - dst_off < ZC_RGRAPH_HDR_BYTES) {
        return ZC_RD_ERR_READ_OOB;
    }

    *out_dst_payload = zc_rd_load_i64(rs->buf, expected_abs);
    return ZC_RD_OK;
}

/** Bridge to #10: packs a `num_bits` LOUDS bitvector (`2n + 1` bits) via linear
    DPS cursor into caller's stack frame and seals to an immutable slice.
    Layout: [0..3] num_bits, [4..7] num_words, [8..] uint64_t words[]. */
static inline ZcRdStatus zc_dps_pack_louds_bits(
    ZcRegionStack *rs,
    ZcDpsCursor *c,
    const uint8_t *bits01,
    uint32_t num_bits,
    ZcPackedSlice *out_slice)
{
    if (!out_slice || (num_bits > 0u && !bits01)) return ZC_RD_ERR_INVALID_ARG;
    ZcRdStatus st = zc_dps_validate_cursor(rs, c);
    if (st != ZC_RD_OK) return st;
    uint32_t num_words = (num_bits == 0u) ? 0u : ((num_bits - 1u) / 64u + 1u);
    if (num_words > (UINT32_MAX - 8u) / 8u) return ZC_RD_ERR_OOM;
    uint32_t total_bytes = 8u + num_words * 8u;
    if (c->lim_off - c->cur_off < total_bytes) return ZC_RD_ERR_CURSOR_OVERFLOW;

    st = zc_dps_write_u32(rs, c, num_bits);
    if (st != ZC_RD_OK) return st;
    st = zc_dps_write_u32(rs, c, num_words);
    if (st != ZC_RD_OK) return st;
    for (uint32_t w = 0u; w < num_words; w++) {
        uint64_t word = 0ULL;
        uint32_t base = w * 64u;
        uint32_t rem_bits = num_bits - base;
        uint32_t limit = (rem_bits < 64u) ? rem_bits : 64u;
        for (uint32_t b = 0u; b < limit; b++) {
            if ((bits01[base + b] & 1u) != 0u) {
                word |= (1ULL << b);
            }
        }
        st = zc_dps_write_u64(rs, c, word);
        if (st != ZC_RD_OK) return st;
    }
    return zc_dps_seal(rs, c, out_slice);
}

static inline ZcRdStatus zc_dps_louds_get_bit(
    const ZcRegionStack *rs,
    ZcPackedSlice s,
    uint32_t bit_idx,
    uint8_t *out_bit)
{
    if (!out_bit) return ZC_RD_ERR_INVALID_ARG;
    uint32_t num_bits = 0u, num_words = 0u;
    ZcRdStatus st = zc_dps_read_u32(rs, s, 0u, &num_bits);
    if (st != ZC_RD_OK) return st;
    st = zc_dps_read_u32(rs, s, 4u, &num_words);
    if (st != ZC_RD_OK) return st;
    if (bit_idx >= num_bits) return ZC_RD_ERR_READ_OOB;
    uint32_t w = bit_idx / 64u;
    if (w >= num_words || w > (UINT32_MAX - 8u) / 8u) return ZC_RD_ERR_READ_OOB;
    uint32_t byte_off = 8u + w * 8u;
    if (byte_off > s.len_bytes || s.len_bytes - byte_off < 8u) return ZC_RD_ERR_READ_OOB;
    size_t abs_off = (size_t)rs->frames[s.region].base_off + (size_t)s.start_off + (size_t)byte_off;
    uint64_t word = zc_rd_load_u64(rs->buf, abs_off);
    *out_bit = (uint8_t)((word >> (bit_idx % 64u)) & 1ULL);
    return ZC_RD_OK;
}

#ifdef __cplusplus
}
#endif

#endif /* ZCVID_REGION_DPS_H */
