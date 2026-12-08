/*
 * zcvid_recursion_closures.h - Brique 4: Taming Recursion & Higher-Order Closures
 *                              on a Fixed Stack (Reynolds Defunctionalization,
 *                              Contification, Strahler/Ershov Scheduling &
 *                              Schorr-Waite O(1)-Stack Relative-Offset Traversal)
 *                              (Strict Header-Only ISO C11, Zero Heap)
 *
 * Mirrors `lean4/ZcvidRecursionClosures.lean` and integrates directly with:
 *   - Brique 1 (`csrc/zcvid_region_dps.h` — LIFO Region Stack & zero raw pointers),
 *   - Brique 2 (`csrc/zcvid_aara_stack.h` — Static Stack High-Water-Mark Bounds),
 *   - Brique 3 (`csrc/zcvid_inplace_mutation.h` — In-Place Mutation on Fixed Slices),
 *   - Problem #11 (`csrc/zcvid_stack_foundations.h` — Pebbling / Pathwidth extension).
 *
 * Safety invariants:
 *   - Zero `malloc` / `calloc` / `realloc` / `free`.
 *   - Zero C recursion anywhere in this header (100% iterative state machines).
 *   - Strict-aliasing safe (`memcpy` helpers only; never raw struct casts on `uint8_t*`).
 *   - Zero raw `T*` pointers inside relocatable packed buffers (`uint32_t` indices and
 *     signed `int32_t` relative offsets with `INT32_MIN` null sentinel).
 *   - Overflow-checked arithmetic, `-std=c11 -O3 -Wall -Wextra -Werror -Wpedantic`,
 *     UBSan & ASan clean.
 */

#ifndef ZCVID_RECURSION_CLOSURES_H
#define ZCVID_RECURSION_CLOSURES_H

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
 * 0. Constants, Status Codes & Strict-Aliasing-Safe Helpers
 * ========================================================================= */

#define ZC_RC_NONE            UINT32_MAX
#define ZC_RC_REL_NULL        INT32_MIN
#define ZC_RC_MAX_GRAPH_NODES (1u << 30) /* 2^30: guarantees |v - u| < 2^30 < INT32_MAX */

#define ZC_RC_CLO_REC_BYTES   24u
#define ZC_RC_EXPR_NODE_BYTES 24u
#define ZC_RC_CONT_FRAME_BYTES 16u
#define ZC_RC_VM_INSTR_BYTES  16u
#define ZC_RC_SW_NODE_BYTES   24u
#define ZC_RC_SW_EXPR_NODE_BYTES 32u
#define ZC_RC_SW_AUX_SLOTS    2u

#define ZC_RC_CONT_MAX_FNS    64u
#define ZC_RC_CONT_MAX_CALLS  128u

typedef enum {
    ZC_RC_OK                   = 0,
    ZC_RC_ERR_INVALID_ARG      = 1,
    ZC_RC_ERR_OVERFLOW         = 2,
    ZC_RC_ERR_BUFFER_TOO_SMALL = 3,
    ZC_RC_ERR_ARENA_FULL       = 4,
    ZC_RC_ERR_STACK_OVERFLOW   = 5,
    ZC_RC_ERR_OUT_OF_BOUNDS    = 6,
    ZC_RC_ERR_CYCLE_OR_FUEL    = 7,
    ZC_RC_ERR_NOT_CONTIFIABLE  = 8,
    ZC_RC_ERR_CORRUPT_OFFSET   = 9,
    ZC_RC_ERR_INVARIANT        = 10
} ZcRcStatus;

/* Overflow-checked exact integer arithmetic (zero signed UB) */
static inline bool zc_rc_add_u64(uint64_t a, uint64_t b, uint64_t *out) {
    if (a > UINT64_MAX - b) return false;
    *out = a + b;
    return true;
}

static inline bool zc_rc_mul_u64(uint64_t a, uint64_t b, uint64_t *out) {
    if (a == 0u || b == 0u) {
        *out = 0u;
        return true;
    }
    if (a > UINT64_MAX / b) return false;
    *out = a * b;
    return true;
}

static inline bool zc_rc_add_i64(int64_t a, int64_t b, int64_t *out) {
    if ((b > 0 && a > INT64_MAX - b) || (b < 0 && a < INT64_MIN - b)) return false;
    *out = a + b;
    return true;
}

static inline bool zc_rc_sub_i64(int64_t a, int64_t b, int64_t *out) {
    if ((b < 0 && a > INT64_MAX + b) || (b > 0 && a < INT64_MIN + b)) return false;
    *out = a - b;
    return true;
}

static inline bool zc_rc_mul_i64(int64_t a, int64_t b, int64_t *out) {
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

/* Strict-aliasing-safe byte loads / stores */
static inline uint32_t zc_rc_load_u32(const uint8_t *buf, size_t off) {
    uint32_t v = 0u;
    memcpy(&v, buf + off, sizeof(v));
    return v;
}

static inline void zc_rc_store_u32(uint8_t *buf, size_t off, uint32_t v) {
    memcpy(buf + off, &v, sizeof(v));
}

static inline int32_t zc_rc_load_i32(const uint8_t *buf, size_t off) {
    int32_t v = 0;
    memcpy(&v, buf + off, sizeof(v));
    return v;
}

static inline void zc_rc_store_i32(uint8_t *buf, size_t off, int32_t v) {
    memcpy(buf + off, &v, sizeof(v));
}

static inline int64_t zc_rc_load_i64(const uint8_t *buf, size_t off) {
    int64_t v = 0;
    memcpy(&v, buf + off, sizeof(v));
    return v;
}

static inline void zc_rc_store_i64(uint8_t *buf, size_t off, int64_t v) {
    memcpy(buf + off, &v, sizeof(v));
}

/* =========================================================================
 * 1A. Reynolds Closure Defunctionalization (Bounded-Width Stack Enum Arena)
 * ========================================================================= */

typedef enum {
    ZC_CLO_ID       = 0u,
    ZC_CLO_ADD_K    = 1u,
    ZC_CLO_MUL_K    = 2u,
    ZC_CLO_SUB_FROM = 3u,
    ZC_CLO_COMP     = 4u,
    ZC_CLO_COND_POS = 5u
} ZcCloTag;

/*
 * Packed 24-byte closure record layout in `ZcCloArena.buf`:
 *   [ 0.. 3]: uint32_t tag (ZcCloTag)
 *   [ 4.. 7]: uint32_t reserved (0)
 *   [ 8..15]: int64_t  imm
 *   [16..19]: uint32_t c0
 *   [20..23]: uint32_t c1
 */
typedef struct {
    uint8_t *buf;
    uint32_t cap;
    uint32_t count;
} ZcCloArena;

static inline ZcRcStatus zc_clo_arena_init(ZcCloArena *a, uint8_t *buf, size_t buf_bytes, uint32_t cap) {
    if (!a || (!buf && cap > 0u)) return ZC_RC_ERR_INVALID_ARG;
    uint64_t need = 0u;
    if (!zc_rc_mul_u64((uint64_t)cap, (uint64_t)ZC_RC_CLO_REC_BYTES, &need)) return ZC_RC_ERR_OVERFLOW;
    if ((uint64_t)buf_bytes < need) return ZC_RC_ERR_BUFFER_TOO_SMALL;
    a->buf = buf;
    a->cap = cap;
    a->count = 0u;
    return ZC_RC_OK;
}

static inline ZcRcStatus zc_clo_push_rec(ZcCloArena *a, ZcCloTag tag, int64_t imm,
                                         uint32_t c0, uint32_t c1, uint32_t *out_idx) {
    if (!a || !out_idx) return ZC_RC_ERR_INVALID_ARG;
    if (a->count >= a->cap) return ZC_RC_ERR_ARENA_FULL;
    if (!a->buf) return ZC_RC_ERR_INVALID_ARG;
    if (tag == ZC_CLO_COMP || tag == ZC_CLO_COND_POS) {
        if (c0 >= a->count || c1 >= a->count) return ZC_RC_ERR_OUT_OF_BOUNDS;
    }
    uint32_t idx = a->count;
    size_t off = (size_t)idx * (size_t)ZC_RC_CLO_REC_BYTES;
    zc_rc_store_u32(a->buf, off + 0u, (uint32_t)tag);
    zc_rc_store_u32(a->buf, off + 4u, 0u);
    zc_rc_store_i64(a->buf, off + 8u, imm);
    zc_rc_store_u32(a->buf, off + 16u, c0);
    zc_rc_store_u32(a->buf, off + 20u, c1);
    a->count = idx + 1u;
    *out_idx = idx;
    return ZC_RC_OK;
}

static inline ZcRcStatus zc_clo_id(ZcCloArena *a, uint32_t *out) {
    return zc_clo_push_rec(a, ZC_CLO_ID, 0, 0u, 0u, out);
}
static inline ZcRcStatus zc_clo_add_k(ZcCloArena *a, int64_t k, uint32_t *out) {
    return zc_clo_push_rec(a, ZC_CLO_ADD_K, k, 0u, 0u, out);
}
static inline ZcRcStatus zc_clo_mul_k(ZcCloArena *a, int64_t k, uint32_t *out) {
    return zc_clo_push_rec(a, ZC_CLO_MUL_K, k, 0u, 0u, out);
}
static inline ZcRcStatus zc_clo_sub_from(ZcCloArena *a, int64_t k, uint32_t *out) {
    return zc_clo_push_rec(a, ZC_CLO_SUB_FROM, k, 0u, 0u, out);
}
static inline ZcRcStatus zc_clo_comp(ZcCloArena *a, uint32_t f_idx, uint32_t g_idx, uint32_t *out) {
    return zc_clo_push_rec(a, ZC_CLO_COMP, 0, f_idx, g_idx, out);
}
static inline ZcRcStatus zc_clo_cond_pos(ZcCloArena *a, uint32_t f_idx, uint32_t g_idx, uint32_t *out) {
    return zc_clo_push_rec(a, ZC_CLO_COND_POS, 0, f_idx, g_idx, out);
}

/*
 * Strictly iterative first-order Reynolds closure evaluator (zero C recursion!).
 * `work_stk` holds pending closure indices to apply in LIFO order:
 * for `comp(f, g)`, push `f`, then jump to `g` (tail-calling the second step!).
 */
static inline ZcRcStatus zc_clo_eval(const ZcCloArena *a, uint32_t root_idx, int64_t x,
                                     uint32_t *work_stk, uint32_t work_cap,
                                     uint32_t max_steps, int64_t *out_val,
                                     uint32_t *out_peak_stk) {
    if (!a || !out_val) return ZC_RC_ERR_INVALID_ARG;
    if (a->count > 0u && !a->buf) return ZC_RC_ERR_INVALID_ARG;
    if (root_idx >= a->count) return ZC_RC_ERR_OUT_OF_BOUNDS;
    if (work_cap > 0u && !work_stk) return ZC_RC_ERR_INVALID_ARG;

    uint32_t sp = 0u;
    uint32_t peak = 0u;
    uint32_t cur = root_idx;
    int64_t val = x;
    uint32_t steps = 0u;

    for (;;) {
        if (steps >= max_steps) return ZC_RC_ERR_CYCLE_OR_FUEL;
        steps++;
        if (cur >= a->count) return ZC_RC_ERR_OUT_OF_BOUNDS;
        size_t off = (size_t)cur * (size_t)ZC_RC_CLO_REC_BYTES;
        uint32_t tag = zc_rc_load_u32(a->buf, off + 0u);
        int64_t imm  = zc_rc_load_i64(a->buf, off + 8u);
        uint32_t c0  = zc_rc_load_u32(a->buf, off + 16u);
        uint32_t c1  = zc_rc_load_u32(a->buf, off + 20u);

        if (tag == ZC_CLO_COMP) {
            if (c0 >= a->count || c1 >= a->count) return ZC_RC_ERR_OUT_OF_BOUNDS;
            if (sp >= work_cap) return ZC_RC_ERR_STACK_OVERFLOW;
            work_stk[sp++] = c0; /* apply f AFTER g */
            if (sp > peak) peak = sp;
            cur = c1;            /* tail-descend into g */
            continue;
        }
        if (tag == ZC_CLO_COND_POS) {
            if (c0 >= a->count || c1 >= a->count) return ZC_RC_ERR_OUT_OF_BOUNDS;
            cur = (val > 0) ? c0 : c1; /* pure tail branch: 0 stack push! */
            continue;
        }

        if (tag == ZC_CLO_ID) {
            /* val unchanged */
        } else if (tag == ZC_CLO_ADD_K) {
            if (!zc_rc_add_i64(val, imm, &val)) return ZC_RC_ERR_OVERFLOW;
        } else if (tag == ZC_CLO_MUL_K) {
            if (!zc_rc_mul_i64(val, imm, &val)) return ZC_RC_ERR_OVERFLOW;
        } else if (tag == ZC_CLO_SUB_FROM) {
            if (!zc_rc_sub_i64(imm, val, &val)) return ZC_RC_ERR_OVERFLOW;
        } else {
            return ZC_RC_ERR_INVARIANT;
        }

        if (sp == 0u) break;
        cur = work_stk[--sp];
    }

    *out_val = val;
    if (out_peak_stk) *out_peak_stk = peak;
    return ZC_RC_OK;
}

/* =========================================================================
 * 1B. Fluet-Weeks Contification Static Analyzer & O(1)-Frame Executor
 * ========================================================================= */

typedef struct {
    uint32_t caller;
    uint32_t callee;
    bool     is_tail;
    uint32_t ret_cont; /* meaningful when !is_tail */
} ZcCallEdge;

typedef struct {
    uint32_t   num_fns;
    uint32_t   num_edges;
    ZcCallEdge edges[ZC_RC_CONT_MAX_CALLS];
} ZcContCallGraph;

/*
 * Static Fluet-Weeks contification verifier for a local function group `in_group[num_fns]`:
 *   1. Every call originating inside `in_group` must be a tail call to a member of `in_group`
 *      (no internal non-tail calls pushing unbounded return frames).
 *   2. Every external call entering `in_group` must return to the EXACT SAME unique
 *      continuation label `k_exit` (otherwise returns ZC_RC_ERR_NOT_CONTIFIABLE!).
 *   3. At least one external entry exists.
 */
static inline ZcRcStatus zc_cont_verify_group(const ZcContCallGraph *g,
                                              const bool *in_group,
                                              uint32_t *out_unique_exit) {
    if (!g || !in_group || !out_unique_exit) return ZC_RC_ERR_INVALID_ARG;
    if (g->num_fns == 0u || g->num_fns > ZC_RC_CONT_MAX_FNS ||
        g->num_edges > ZC_RC_CONT_MAX_CALLS) {
        return ZC_RC_ERR_INVALID_ARG;
    }

    bool has_entry = false;
    uint32_t unique_k = 0u;

    for (uint32_t i = 0u; i < g->num_edges; ++i) {
        const ZcCallEdge *e = &g->edges[i];
        if (e->caller >= g->num_fns || e->callee >= g->num_fns) {
            return ZC_RC_ERR_OUT_OF_BOUNDS;
        }
        bool src_in = in_group[e->caller];
        bool dst_in = in_group[e->callee];
        if (src_in && dst_in) {
            if (!e->is_tail) {
                /* Internal non-tail recursion prevents O(1) contification */
                return ZC_RC_ERR_NOT_CONTIFIABLE;
            }
        } else if (src_in && !dst_in) {
            /* Calling outside the group breaks closedness of the contified block */
            return ZC_RC_ERR_NOT_CONTIFIABLE;
        } else if (!src_in && dst_in) {
            if (e->is_tail) {
                /* External tail-call inherits caller's unknown continuation unless unified */
                return ZC_RC_ERR_NOT_CONTIFIABLE;
            }
            if (!has_entry) {
                has_entry = true;
                unique_k = e->ret_cont;
            } else if (e->ret_cont != unique_k) {
                /* Sharpness obstruction: two distinct return continuations k1 != k2 */
                return ZC_RC_ERR_NOT_CONTIFIABLE;
            }
        }
    }

    if (!has_entry) return ZC_RC_ERR_NOT_CONTIFIABLE;
    *out_unique_exit = unique_k;
    return ZC_RC_OK;
}

typedef enum {
    ZC_CONT_RET_VAL   = 0u,
    ZC_CONT_TAIL_CALL = 1u
} ZcContStepKind;

typedef struct {
    ZcContStepKind kind;
    uint32_t       next_fn;
    int64_t        val;
} ZcContStepOut;

typedef ZcContStepOut (*ZcContBodyFn)(uint32_t fn_id, int64_t arg, void *ctx);
typedef int64_t (*ZcContExitFn)(uint32_t k_exit, int64_t val, void *ctx);

/*
 * Contified O(1)-frame iterative loop runner (peak stack frames == 1 for ANY iteration count!).
 */
static inline ZcRcStatus zc_cont_run_o1(uint32_t entry_fn, int64_t init_arg,
                                        uint32_t k_exit, uint32_t max_steps,
                                        ZcContBodyFn body, ZcContExitFn exit_fn, void *ctx,
                                        int64_t *out_val, uint32_t *out_steps,
                                        uint32_t *out_peak_frames) {
    if (!body || !exit_fn || !out_val) return ZC_RC_ERR_INVALID_ARG;
    uint32_t fn = entry_fn;
    int64_t arg = init_arg;
    for (uint32_t step = 0u; step < max_steps; ++step) {
        ZcContStepOut res = body(fn, arg, ctx);
        if (res.kind == ZC_CONT_RET_VAL) {
            *out_val = exit_fn(k_exit, res.val, ctx);
            if (out_steps) *out_steps = step + 1u;
            if (out_peak_frames) *out_peak_frames = 1u;
            return ZC_RC_OK;
        }
        if (res.kind != ZC_CONT_TAIL_CALL) {
            return ZC_RC_ERR_INVARIANT;
        }
        fn = res.next_fn;
        arg = res.val;
    }
    return ZC_RC_ERR_CYCLE_OR_FUEL;
}

/* =========================================================================
 * 2. Strahler / Ershov Expression Arena, Defunctionalized Trampoline &
 *    True O(log n) Total-Stack Compiled Strahler Bytecode VM
 * ========================================================================= */

typedef enum {
    ZC_RC_EXPR_LIT = 0u,
    ZC_RC_EXPR_ADD = 1u,
    ZC_RC_EXPR_SUB = 2u,
    ZC_RC_EXPR_MUL = 3u
} ZcRcExprTag;

/*
 * Packed 24-byte expression node layout in `ZcExprArena.buf`:
 *   [ 0.. 3]: uint32_t tag (ZcExprTag)
 *   [ 4.. 7]: uint32_t strahler (>= 1)
 *   [ 8..15]: int64_t  val (literal payload for ZC_EXPR_LIT)
 *   [16..19]: uint32_t left  (ZC_RC_NONE for leaf)
 *   [20..23]: uint32_t right (ZC_RC_NONE for leaf)
 */
typedef struct {
    uint8_t *buf;
    uint32_t cap;
    uint32_t count;
} ZcExprArena;

static inline ZcRcStatus zc_expr_arena_init(ZcExprArena *a, uint8_t *buf, size_t buf_bytes, uint32_t cap) {
    if (!a || (!buf && cap > 0u)) return ZC_RC_ERR_INVALID_ARG;
    uint64_t need = 0u;
    if (!zc_rc_mul_u64((uint64_t)cap, (uint64_t)ZC_RC_EXPR_NODE_BYTES, &need)) return ZC_RC_ERR_OVERFLOW;
    if ((uint64_t)buf_bytes < need) return ZC_RC_ERR_BUFFER_TOO_SMALL;
    a->buf = buf;
    a->cap = cap;
    a->count = 0u;
    return ZC_RC_OK;
}

static inline uint32_t zc_expr_strahler(const ZcExprArena *a, uint32_t idx) {
    return zc_rc_load_u32(a->buf, (size_t)idx * (size_t)ZC_RC_EXPR_NODE_BYTES + 4u);
}

static inline ZcRcStatus zc_expr_lit(ZcExprArena *a, int64_t val, uint32_t *out_idx) {
    if (!a || !out_idx) return ZC_RC_ERR_INVALID_ARG;
    if (a->count >= a->cap) return ZC_RC_ERR_ARENA_FULL;
    if (!a->buf) return ZC_RC_ERR_INVALID_ARG;
    uint32_t idx = a->count;
    size_t off = (size_t)idx * (size_t)ZC_RC_EXPR_NODE_BYTES;
    zc_rc_store_u32(a->buf, off + 0u, (uint32_t)ZC_RC_EXPR_LIT);
    zc_rc_store_u32(a->buf, off + 4u, 1u); /* strahler(lit) = 1 */
    zc_rc_store_i64(a->buf, off + 8u, val);
    zc_rc_store_u32(a->buf, off + 16u, ZC_RC_NONE);
    zc_rc_store_u32(a->buf, off + 20u, ZC_RC_NONE);
    a->count = idx + 1u;
    *out_idx = idx;
    return ZC_RC_OK;
}

static inline ZcRcStatus zc_expr_bin(ZcExprArena *a, ZcRcExprTag op,
                                     uint32_t left, uint32_t right, uint32_t *out_idx) {
    if (!a || !out_idx) return ZC_RC_ERR_INVALID_ARG;
    if (op != ZC_RC_EXPR_ADD && op != ZC_RC_EXPR_SUB && op != ZC_RC_EXPR_MUL) return ZC_RC_ERR_INVALID_ARG;
    if (left >= a->count || right >= a->count) return ZC_RC_ERR_OUT_OF_BOUNDS;
    if (a->count >= a->cap) return ZC_RC_ERR_ARENA_FULL;
    if (!a->buf) return ZC_RC_ERR_INVALID_ARG;

    uint32_t sl = zc_expr_strahler(a, left);
    uint32_t sr = zc_expr_strahler(a, right);
    uint32_t st = (sl == sr) ? (sl + 1u) : ((sl > sr) ? sl : sr);

    uint32_t idx = a->count;
    size_t off = (size_t)idx * (size_t)ZC_RC_EXPR_NODE_BYTES;
    zc_rc_store_u32(a->buf, off + 0u, (uint32_t)op);
    zc_rc_store_u32(a->buf, off + 4u, st);
    zc_rc_store_i64(a->buf, off + 8u, 0);
    zc_rc_store_u32(a->buf, off + 16u, left);
    zc_rc_store_u32(a->buf, off + 20u, right);
    a->count = idx + 1u;
    *out_idx = idx;
    return ZC_RC_OK;
}

static inline ZcRcStatus zc_expr_apply_op(uint32_t op, int64_t a, int64_t b, int64_t *out) {
    if (op == ZC_RC_EXPR_ADD) return zc_rc_add_i64(a, b, out) ? ZC_RC_OK : ZC_RC_ERR_OVERFLOW;
    if (op == ZC_RC_EXPR_SUB) return zc_rc_sub_i64(a, b, out) ? ZC_RC_OK : ZC_RC_ERR_OVERFLOW;
    if (op == ZC_RC_EXPR_MUL) return zc_rc_mul_i64(a, b, out) ? ZC_RC_OK : ZC_RC_ERR_OVERFLOW;
    return ZC_RC_ERR_INVARIANT;
}

/*
 * 4-tag Reynolds Defunctionalized Continuation Frame (`ContFrame`):
 * Packed 16-byte layout in caller-provided `cont_buf`:
 *   [ 0.. 3]: uint32_t kind (ZC_CF_EVAL_RIGHT / EVAL_LEFT / APPLY_RIGHT / APPLY_LEFT)
 *   [ 4.. 7]: uint32_t op   (ZcExprTag)
 *   [ 8..15]: int64_t  payload (node index as uint32_t in low bits, OR int64_t value)
 */
typedef enum {
    ZC_CF_EVAL_RIGHT  = 0u,
    ZC_CF_EVAL_LEFT   = 1u,
    ZC_CF_APPLY_RIGHT = 2u,
    ZC_CF_APPLY_LEFT  = 3u
} ZcContFrameKind;

typedef struct {
    int64_t  result;
    uint32_t steps;
    uint32_t peak_cont_frames;
    uint32_t peak_live_vals;
} ZcDefuncEvalReport;

/*
 * Strictly iterative Reynolds defunctionalized CEK trampoline (`stepDefunc`).
 * When `heavy_first = true`, evaluates the heavier-Strahler subtree first and
 * achieves `peak_live_vals == root.strahler` (exact match with Lean `defuncHeavy_liveVal_peak_eq_strahler`).
 */
static inline ZcRcStatus zc_expr_eval_defunc(const ZcExprArena *a, uint32_t root_idx,
                                             bool heavy_first,
                                             uint8_t *cont_buf, size_t cont_bytes,
                                             uint32_t cont_cap, uint32_t max_steps,
                                             ZcDefuncEvalReport *out_rep) {
    if (!a || !out_rep) return ZC_RC_ERR_INVALID_ARG;
    if (a->count > 0u && !a->buf) return ZC_RC_ERR_INVALID_ARG;
    if (root_idx >= a->count) return ZC_RC_ERR_OUT_OF_BOUNDS;
    if (cont_cap > 0u && !cont_buf) return ZC_RC_ERR_INVALID_ARG;
    uint64_t need = 0u;
    if (!zc_rc_mul_u64((uint64_t)cont_cap, (uint64_t)ZC_RC_CONT_FRAME_BYTES, &need)) return ZC_RC_ERR_OVERFLOW;
    if ((uint64_t)cont_bytes < need) return ZC_RC_ERR_BUFFER_TOO_SMALL;

    bool mode_eval = true;
    uint32_t cur_node = root_idx;
    int64_t cur_val = 0;

    uint32_t sp = 0u;
    uint32_t live_vals = 0u;
    uint32_t peak_cont = 0u;
    uint32_t peak_live = 0u;
    uint32_t steps = 0u;

    for (;;) {
        uint32_t cur_live = live_vals + (mode_eval ? 0u : 1u);
        if (cur_live > peak_live) peak_live = cur_live;
        if (sp > peak_cont) peak_cont = sp;

        if (!mode_eval && sp == 0u) break;
        if (steps >= max_steps) return ZC_RC_ERR_CYCLE_OR_FUEL;
        steps++;

        if (mode_eval) {
            if (cur_node >= a->count) return ZC_RC_ERR_OUT_OF_BOUNDS;
            size_t noff = (size_t)cur_node * (size_t)ZC_RC_EXPR_NODE_BYTES;
            uint32_t tag = zc_rc_load_u32(a->buf, noff + 0u);
            if (tag == ZC_RC_EXPR_LIT) {
                cur_val = zc_rc_load_i64(a->buf, noff + 8u);
                mode_eval = false;
            } else if (tag == ZC_RC_EXPR_ADD || tag == ZC_RC_EXPR_SUB || tag == ZC_RC_EXPR_MUL) {
                uint32_t l = zc_rc_load_u32(a->buf, noff + 16u);
                uint32_t r = zc_rc_load_u32(a->buf, noff + 20u);
                if (l >= a->count || r >= a->count) return ZC_RC_ERR_OUT_OF_BOUNDS;
                if (sp >= cont_cap) return ZC_RC_ERR_STACK_OVERFLOW;
                uint32_t sl = zc_expr_strahler(a, l);
                uint32_t sr = zc_expr_strahler(a, r);
                size_t foff = (size_t)sp * (size_t)ZC_RC_CONT_FRAME_BYTES;
                if (heavy_first && sl < sr) {
                    zc_rc_store_u32(cont_buf, foff + 0u, (uint32_t)ZC_CF_EVAL_LEFT);
                    zc_rc_store_u32(cont_buf, foff + 4u, tag);
                    zc_rc_store_i64(cont_buf, foff + 8u, (int64_t)l);
                    cur_node = r;
                } else {
                    zc_rc_store_u32(cont_buf, foff + 0u, (uint32_t)ZC_CF_EVAL_RIGHT);
                    zc_rc_store_u32(cont_buf, foff + 4u, tag);
                    zc_rc_store_i64(cont_buf, foff + 8u, (int64_t)r);
                    cur_node = l;
                }
                sp++;
            } else {
                return ZC_RC_ERR_INVARIANT;
            }
        } else {
            size_t foff = (size_t)(sp - 1u) * (size_t)ZC_RC_CONT_FRAME_BYTES;
            uint32_t kind = zc_rc_load_u32(cont_buf, foff + 0u);
            uint32_t op   = zc_rc_load_u32(cont_buf, foff + 4u);
            int64_t  pay  = zc_rc_load_i64(cont_buf, foff + 8u);

            if (kind == ZC_CF_EVAL_RIGHT) {
                zc_rc_store_u32(cont_buf, foff + 0u, (uint32_t)ZC_CF_APPLY_RIGHT);
                zc_rc_store_i64(cont_buf, foff + 8u, cur_val);
                live_vals++;
                cur_node = (uint32_t)pay;
                mode_eval = true;
            } else if (kind == ZC_CF_EVAL_LEFT) {
                zc_rc_store_u32(cont_buf, foff + 0u, (uint32_t)ZC_CF_APPLY_LEFT);
                zc_rc_store_i64(cont_buf, foff + 8u, cur_val);
                live_vals++;
                cur_node = (uint32_t)pay;
                mode_eval = true;
            } else if (kind == ZC_CF_APPLY_RIGHT) {
                int64_t res = 0;
                ZcRcStatus st = zc_expr_apply_op(op, pay, cur_val, &res);
                if (st != ZC_RC_OK) return st;
                cur_val = res;
                live_vals--;
                sp--;
            } else if (kind == ZC_CF_APPLY_LEFT) {
                int64_t res = 0;
                ZcRcStatus st = zc_expr_apply_op(op, cur_val, pay, &res);
                if (st != ZC_RC_OK) return st;
                cur_val = res;
                live_vals--;
                sp--;
            } else {
                return ZC_RC_ERR_INVARIANT;
            }
        }
    }

    out_rep->result = cur_val;
    out_rep->steps = steps;
    out_rep->peak_cont_frames = peak_cont;
    out_rep->peak_live_vals = peak_live;
    return ZC_RC_OK;
}

/*
 * Compiled Strahler 3-Opcode Stack-Machine Bytecode (`StackInstr`):
 * Eliminates the control stack completely so TOTAL runtime stack height
 * equals `root.strahler <= floor(log2(leaves)) + 1`!
 *
 * Packed 16-byte instruction layout:
 *   [ 0.. 3]: uint32_t opcode (ZC_VM_PUSH_LIT / ZC_VM_APPLY_BIN / ZC_VM_APPLY_BIN_SWAP)
 *   [ 4.. 7]: uint32_t op     (ZcExprTag for binary ops)
 *   [ 8..15]: int64_t  imm    (literal value for ZC_VM_PUSH_LIT)
 */
typedef enum {
    ZC_VM_PUSH_LIT       = 0u,
    ZC_VM_APPLY_BIN      = 1u,
    ZC_VM_APPLY_BIN_SWAP = 2u
} ZcVmOpcode;

/*
 * Strictly iterative Strahler bytecode compiler (zero C recursion!).
 * Emits exact post-order heavy-first instructions into `code_buf` (`len == e.nodes`).
 * Uses a caller-provided compile-time work stack `comp_stk` of 2*uint32_t pairs
 * (`node_idx`, `phase`: 0 = descend, 1 = emit op).
 */
static inline ZcRcStatus zc_expr_compile_strahler(const ZcExprArena *a, uint32_t root_idx,
                                                  uint8_t *code_buf, size_t code_bytes,
                                                  uint32_t code_cap,
                                                  uint32_t *comp_stk_nodes, uint8_t *comp_stk_phase,
                                                  uint32_t comp_cap, uint32_t *out_code_len) {
    if (!a || !code_buf || !comp_stk_nodes || !comp_stk_phase || !out_code_len) {
        return ZC_RC_ERR_INVALID_ARG;
    }
    if (a->count > 0u && !a->buf) return ZC_RC_ERR_INVALID_ARG;
    if (root_idx >= a->count) return ZC_RC_ERR_OUT_OF_BOUNDS;
    uint64_t need = 0u;
    if (!zc_rc_mul_u64((uint64_t)code_cap, (uint64_t)ZC_RC_VM_INSTR_BYTES, &need)) return ZC_RC_ERR_OVERFLOW;
    if ((uint64_t)code_bytes < need) return ZC_RC_ERR_BUFFER_TOO_SMALL;
    if (comp_cap == 0u) return ZC_RC_ERR_STACK_OVERFLOW;

    uint32_t sp = 0u;
    comp_stk_nodes[sp] = root_idx;
    comp_stk_phase[sp] = 0u;
    sp++;

    uint32_t pc = 0u;
    /* Every iteration either emits 1 instruction (pc <= code_cap) or expands a
     * binary node (net sp += 2, bounded by comp_cap + code_cap). Bounding by
     * `2*code_cap + comp_cap + 4` supports both trees and unfolded acyclic DAGs
     * up to `code_cap`, while corrupted cycles cleanly hit STACK_OVERFLOW. */
    uint64_t max_iters = (uint64_t)code_cap * 2ULL + (uint64_t)comp_cap + 4ULL;
    uint64_t iters = 0u;

    while (sp > 0u) {
        if (iters >= max_iters) return ZC_RC_ERR_CYCLE_OR_FUEL;
        iters++;

        sp--;
        uint32_t u = comp_stk_nodes[sp];
        uint8_t ph = comp_stk_phase[sp];
        if (u >= a->count) return ZC_RC_ERR_OUT_OF_BOUNDS;
        size_t noff = (size_t)u * (size_t)ZC_RC_EXPR_NODE_BYTES;
        uint32_t tag = zc_rc_load_u32(a->buf, noff + 0u);

        if (tag == ZC_RC_EXPR_LIT) {
            if (pc >= code_cap) return ZC_RC_ERR_BUFFER_TOO_SMALL;
            size_t ioff = (size_t)pc * (size_t)ZC_RC_VM_INSTR_BYTES;
            zc_rc_store_u32(code_buf, ioff + 0u, (uint32_t)ZC_VM_PUSH_LIT);
            zc_rc_store_u32(code_buf, ioff + 4u, 0u);
            zc_rc_store_i64(code_buf, ioff + 8u, zc_rc_load_i64(a->buf, noff + 8u));
            pc++;
        } else if (tag == ZC_RC_EXPR_ADD || tag == ZC_RC_EXPR_SUB || tag == ZC_RC_EXPR_MUL) {
            uint32_t l = zc_rc_load_u32(a->buf, noff + 16u);
            uint32_t r = zc_rc_load_u32(a->buf, noff + 20u);
            if (l >= a->count || r >= a->count) return ZC_RC_ERR_OUT_OF_BOUNDS;
            uint32_t sl = zc_expr_strahler(a, l);
            uint32_t sr = zc_expr_strahler(a, r);
            if (ph == 0u) {
                /* Push emit-op (bottom), then second child, then first (heavier) child (top) */
                if (comp_cap - sp < 3u) return ZC_RC_ERR_STACK_OVERFLOW;
                comp_stk_nodes[sp] = u;
                comp_stk_phase[sp] = 1u;
                sp++;
                if (sl < sr) {
                    /* Evaluate right FIRST, then left, then APPLY_BIN_SWAP */
                    comp_stk_nodes[sp] = l; comp_stk_phase[sp] = 0u; sp++;
                    comp_stk_nodes[sp] = r; comp_stk_phase[sp] = 0u; sp++;
                } else {
                    /* Evaluate left FIRST, then right, then APPLY_BIN */
                    comp_stk_nodes[sp] = r; comp_stk_phase[sp] = 0u; sp++;
                    comp_stk_nodes[sp] = l; comp_stk_phase[sp] = 0u; sp++;
                }
            } else {
                if (pc >= code_cap) return ZC_RC_ERR_BUFFER_TOO_SMALL;
                size_t ioff = (size_t)pc * (size_t)ZC_RC_VM_INSTR_BYTES;
                zc_rc_store_u32(code_buf, ioff + 0u,
                                (uint32_t)((sl < sr) ? ZC_VM_APPLY_BIN_SWAP : ZC_VM_APPLY_BIN));
                zc_rc_store_u32(code_buf, ioff + 4u, tag);
                zc_rc_store_i64(code_buf, ioff + 8u, 0);
                pc++;
            }
        } else {
            return ZC_RC_ERR_INVARIANT;
        }
    }

    *out_code_len = pc;
    return ZC_RC_OK;
}

/*
 * Single-stack Strahler VM executor:
 * Uses ZERO control stack and ONLY `val_stk[val_cap]` (`val_cap >= root.strahler`)!
 * Mirrors Lean `execStack` and `compileStrahler_sound_and_exact_peak` bit-for-bit.
 */
static inline ZcRcStatus zc_strahler_vm_exec(const uint8_t *code_buf, uint32_t code_len,
                                             int64_t *val_stk, uint32_t val_cap,
                                             int64_t *out_val, uint32_t *out_peak_stack) {
    if (!code_buf || !out_val) return ZC_RC_ERR_INVALID_ARG;
    if (val_cap > 0u && !val_stk) return ZC_RC_ERR_INVALID_ARG;

    uint32_t sp = 0u;
    uint32_t peak = 0u;

    for (uint32_t pc = 0u; pc < code_len; ++pc) {
        size_t ioff = (size_t)pc * (size_t)ZC_RC_VM_INSTR_BYTES;
        uint32_t opcode = zc_rc_load_u32(code_buf, ioff + 0u);
        uint32_t op     = zc_rc_load_u32(code_buf, ioff + 4u);
        int64_t  imm    = zc_rc_load_i64(code_buf, ioff + 8u);

        if (opcode == ZC_VM_PUSH_LIT) {
            if (sp >= val_cap) return ZC_RC_ERR_STACK_OVERFLOW;
            val_stk[sp++] = imm;
            if (sp > peak) peak = sp;
        } else if (opcode == ZC_VM_APPLY_BIN) {
            if (sp < 2u) return ZC_RC_ERR_INVARIANT;
            int64_t vR = val_stk[--sp];
            int64_t vL = val_stk[--sp];
            int64_t res = 0;
            ZcRcStatus st = zc_expr_apply_op(op, vL, vR, &res);
            if (st != ZC_RC_OK) return st;
            val_stk[sp++] = res;
            if (sp > peak) peak = sp;
        } else if (opcode == ZC_VM_APPLY_BIN_SWAP) {
            if (sp < 2u) return ZC_RC_ERR_INVARIANT;
            int64_t vL = val_stk[--sp];
            int64_t vR = val_stk[--sp];
            int64_t res = 0;
            ZcRcStatus st = zc_expr_apply_op(op, vL, vR, &res);
            if (st != ZC_RC_OK) return st;
            val_stk[sp++] = res;
            if (sp > peak) peak = sp;
        } else {
            return ZC_RC_ERR_INVARIANT;
        }
    }

    if (sp != 1u) return ZC_RC_ERR_INVARIANT;
    *out_val = val_stk[0];
    if (out_peak_stack) *out_peak_stack = peak;
    return ZC_RC_OK;
}

/* =========================================================================
 * 3. Schorr-Waite O(1)-Auxiliary-Stack Traversal over Packed `int32_t` Offsets
 * ========================================================================= */

#define ZC_SW_FLAG_MARK 1u
#define ZC_SW_FLAG_TAG  2u

/*
 * Packed 24-byte graph node layout in `ZcSwGraph.buf` (ZERO raw pointers!):
 *   [ 0.. 3]: int32_t  left_rel  (`child - u` or `ZC_RC_REL_NULL = INT32_MIN`)
 *   [ 4.. 7]: int32_t  right_rel (`child - u` or `ZC_RC_REL_NULL = INT32_MIN`)
 *   [ 8..15]: int64_t  val
 *   [16..19]: uint32_t flags     (bit 0 = mark, bit 1 = tag)
 *   [20..23]: uint32_t reserved  (0)
 */
typedef struct {
    uint8_t *buf;
    uint32_t cap;
    uint32_t count;
} ZcSwGraph;

static inline bool zc_sw_encode_rel(uint32_t u, uint32_t child, int32_t *out_rel) {
    if (!out_rel || u >= ZC_RC_MAX_GRAPH_NODES) return false;
    if (child == ZC_RC_NONE) {
        *out_rel = ZC_RC_REL_NULL;
        return true;
    }
    if (child >= ZC_RC_MAX_GRAPH_NODES) return false;
    int64_t diff = (int64_t)child - (int64_t)u;
    if (diff <= (int64_t)INT32_MIN || diff > (int64_t)INT32_MAX) return false;
    *out_rel = (int32_t)diff;
    return true;
}

static inline bool zc_sw_decode_rel(uint32_t u, int32_t rel, uint32_t bound, uint32_t *out_child) {
    if (!out_child || u >= ZC_RC_MAX_GRAPH_NODES || bound > ZC_RC_MAX_GRAPH_NODES) return false;
    if (rel == ZC_RC_REL_NULL) {
        *out_child = ZC_RC_NONE;
        return true;
    }
    int64_t target = (int64_t)u + (int64_t)rel;
    if (target < 0 || target >= (int64_t)bound) return false;
    *out_child = (uint32_t)target;
    return true;
}

static inline ZcRcStatus zc_sw_graph_init(ZcSwGraph *g, uint8_t *buf, size_t buf_bytes, uint32_t cap) {
    if (!g || (!buf && cap > 0u)) return ZC_RC_ERR_INVALID_ARG;
    if (cap > ZC_RC_MAX_GRAPH_NODES) return ZC_RC_ERR_INVALID_ARG;
    uint64_t need = 0u;
    if (!zc_rc_mul_u64((uint64_t)cap, (uint64_t)ZC_RC_SW_NODE_BYTES, &need)) return ZC_RC_ERR_OVERFLOW;
    if ((uint64_t)buf_bytes < need) return ZC_RC_ERR_BUFFER_TOO_SMALL;
    g->buf = buf;
    g->cap = cap;
    g->count = 0u;
    return ZC_RC_OK;
}

static inline ZcRcStatus zc_sw_add_node(ZcSwGraph *g, int64_t val, uint32_t *out_idx) {
    if (!g || !out_idx) return ZC_RC_ERR_INVALID_ARG;
    if (g->count >= g->cap) return ZC_RC_ERR_ARENA_FULL;
    if (!g->buf) return ZC_RC_ERR_INVALID_ARG;
    uint32_t idx = g->count;
    size_t off = (size_t)idx * (size_t)ZC_RC_SW_NODE_BYTES;
    zc_rc_store_i32(g->buf, off + 0u, ZC_RC_REL_NULL);
    zc_rc_store_i32(g->buf, off + 4u, ZC_RC_REL_NULL);
    zc_rc_store_i64(g->buf, off + 8u, val);
    zc_rc_store_u32(g->buf, off + 16u, 0u);
    zc_rc_store_u32(g->buf, off + 20u, 0u);
    g->count = idx + 1u;
    *out_idx = idx;
    return ZC_RC_OK;
}

static inline ZcRcStatus zc_sw_set_edges(ZcSwGraph *g, uint32_t u,
                                         uint32_t left, uint32_t right) {
    if (!g || (g->count > 0u && !g->buf)) return ZC_RC_ERR_INVALID_ARG;
    if (u >= g->count) return ZC_RC_ERR_OUT_OF_BOUNDS;
    if ((left != ZC_RC_NONE && left >= g->count) ||
        (right != ZC_RC_NONE && right >= g->count)) {
        return ZC_RC_ERR_OUT_OF_BOUNDS;
    }
    int32_t lrel = 0, rrel = 0;
    if (!zc_sw_encode_rel(u, left, &lrel) || !zc_sw_encode_rel(u, right, &rrel)) {
        return ZC_RC_ERR_OVERFLOW;
    }
    size_t off = (size_t)u * (size_t)ZC_RC_SW_NODE_BYTES;
    zc_rc_store_i32(g->buf, off + 0u, lrel);
    zc_rc_store_i32(g->buf, off + 4u, rrel);
    return ZC_RC_OK;
}

static inline int32_t zc_sw_left_rel(const ZcSwGraph *g, uint32_t u) {
    return zc_rc_load_i32(g->buf, (size_t)u * (size_t)ZC_RC_SW_NODE_BYTES + 0u);
}

static inline int32_t zc_sw_right_rel(const ZcSwGraph *g, uint32_t u) {
    return zc_rc_load_i32(g->buf, (size_t)u * (size_t)ZC_RC_SW_NODE_BYTES + 4u);
}

static inline int64_t zc_sw_val(const ZcSwGraph *g, uint32_t u) {
    return zc_rc_load_i64(g->buf, (size_t)u * (size_t)ZC_RC_SW_NODE_BYTES + 8u);
}

static inline bool zc_sw_is_marked(const ZcSwGraph *g, uint32_t u) {
    return (zc_rc_load_u32(g->buf, (size_t)u * (size_t)ZC_RC_SW_NODE_BYTES + 16u) & ZC_SW_FLAG_MARK) != 0u;
}

static inline bool zc_sw_is_tagged(const ZcSwGraph *g, uint32_t u) {
    return (zc_rc_load_u32(g->buf, (size_t)u * (size_t)ZC_RC_SW_NODE_BYTES + 16u) & ZC_SW_FLAG_TAG) != 0u;
}

static inline void zc_sw_clear_flags(ZcSwGraph *g) {
    if (!g || (g->count > 0u && !g->buf)) return;
    for (uint32_t i = 0u; i < g->count; ++i) {
        zc_rc_store_u32(g->buf, (size_t)i * (size_t)ZC_RC_SW_NODE_BYTES + 16u, 0u);
    }
}

/*
 * Zero-fixup relocation: moves/copies the entire packed relative-offset graph into
 * `dst_buf` with ZERO pointer fixups (`relOff_relocation_invariant`).
 * Uses `memmove` so overlapping/in-place region shifts are 100% UB-free!
 */
static inline ZcRcStatus zc_sw_relocate_copy(const ZcSwGraph *src, ZcSwGraph *dst,
                                             uint8_t *dst_buf, size_t dst_bytes) {
    if (!src || !dst || ((!src->buf || !dst_buf) && src->count > 0u)) return ZC_RC_ERR_INVALID_ARG;
    uint64_t used_bytes = 0u;
    if (!zc_rc_mul_u64((uint64_t)src->count, (uint64_t)ZC_RC_SW_NODE_BYTES, &used_bytes)) {
        return ZC_RC_ERR_OVERFLOW;
    }
    if ((uint64_t)dst_bytes < used_bytes) return ZC_RC_ERR_BUFFER_TOO_SMALL;
    if (used_bytes > 0u) {
        memmove(dst_buf, src->buf, (size_t)used_bytes);
    }
    dst->buf = dst_buf;
    dst->cap = src->count;
    dst->count = src->count;
    return ZC_RC_OK;
}

typedef bool (*ZcSwMapFn)(uint32_t node_idx, int64_t old_val, int64_t *new_val, void *ctx);

typedef struct {
    uint32_t reachable_count;
    uint32_t steps;
    int64_t  val_sum;
} ZcSwReport;

/*
 * Exact O(1)-auxiliary-stack 3-branch Schorr-Waite traversal over packed signed
 * `int32_t` relative offsets (Mehta-Nipkow / Knuth form matching `lean4/ZcvidRecursionClosures.lean`).
 *
 * Guarantees (proved in Lean 4):
 *   - Auxiliary stack space = strictly 2 `uint32_t` registers (`curr`, `prev`) = O(1),
 *     ZERO recursion, ZERO heap, ZERO auxiliary array!
 *   - Handles arbitrary directed graphs: trees, shared diamonds/DAGs, cycles, self-loops!
 *   - Terminates in EXACTLY `3 * reachable_count <= 3 * g->count` steps.
 *   - Invokes optional `map_fn` EXACTLY ONCE per reachable node (never double-maps!).
 *   - Restores 100% of signed `int32_t` relative offsets and clears all `tag` bits!
 */
/* Unwind the reversed parent chain `(prev, curr)` in O(depth) time & O(1) space
 * to restore 100% of original relative `int32_t` links and clear all `tag` bits
 * if a callback or sum overflows mid-traversal. */
static inline void zc_sw_unwind_links(ZcSwGraph *g, uint32_t curr, uint32_t prev) {
    uint32_t guard = g->count;
    while (prev != ZC_RC_NONE && guard > 0u) {
        guard--;
        uint32_t w = prev;
        if (w >= g->count) break;
        size_t woff = (size_t)w * (size_t)ZC_RC_SW_NODE_BYTES;
        uint32_t fl = zc_rc_load_u32(g->buf, woff + 16u);
        int32_t restored_rel = 0;
        if (!zc_sw_encode_rel(w, curr, &restored_rel)) break;
        if ((fl & ZC_SW_FLAG_TAG) == 0u) {
            int32_t parent_rel = zc_rc_load_i32(g->buf, woff + 0u);
            uint32_t parent = ZC_RC_NONE;
            if (!zc_sw_decode_rel(w, parent_rel, g->count, &parent)) break;
            zc_rc_store_i32(g->buf, woff + 0u, restored_rel);
            curr = w;
            prev = parent;
        } else {
            int32_t parent_rel = zc_rc_load_i32(g->buf, woff + 4u);
            uint32_t parent = ZC_RC_NONE;
            if (!zc_sw_decode_rel(w, parent_rel, g->count, &parent)) break;
            zc_rc_store_i32(g->buf, woff + 4u, restored_rel);
            zc_rc_store_u32(g->buf, woff + 16u, fl & (~ZC_SW_FLAG_TAG));
            curr = w;
            prev = parent;
        }
    }
}

static inline ZcRcStatus zc_sw_traverse(ZcSwGraph *g, uint32_t root,
                                        ZcSwMapFn map_fn, void *ctx,
                                        ZcSwReport *out_rep) {
    if (!g || !out_rep || (g->count > 0u && !g->buf)) return ZC_RC_ERR_INVALID_ARG;
    if (g->count > ZC_RC_MAX_GRAPH_NODES) return ZC_RC_ERR_INVALID_ARG;
    if (root >= g->count) return ZC_RC_ERR_OUT_OF_BOUNDS;

    /* Pre-check clean initial flags & valid relative offsets before mutating links.
     * On mid-traversal overflow:
     *   - links & tag bits are ALWAYS 100% restored via `zc_sw_unwind_links`,
     *   - when `map_fn == NULL` (read-only), mark bits are also cleared (100% atomic),
     *   - when `map_fn != NULL`, mark bits remain set on the exact prefix already
     *     transformed by `map_fn` (caller invokes `zc_sw_clear_flags` before retry). */
    for (uint32_t i = 0u; i < g->count; ++i) {
        size_t off = (size_t)i * (size_t)ZC_RC_SW_NODE_BYTES;
        uint32_t fl = zc_rc_load_u32(g->buf, off + 16u);
        if (fl != 0u) return ZC_RC_ERR_INVARIANT;
        uint32_t tmp = 0u;
        if (!zc_sw_decode_rel(i, zc_rc_load_i32(g->buf, off + 0u), g->count, &tmp) ||
            !zc_sw_decode_rel(i, zc_rc_load_i32(g->buf, off + 4u), g->count, &tmp)) {
            return ZC_RC_ERR_CORRUPT_OFFSET;
        }
    }

    /* Strictly O(1) auxiliary register state: ONLY `curr` and `prev`! */
    uint32_t curr = root;
    uint32_t prev = ZC_RC_NONE;

    uint32_t reachable = 0u;
    uint32_t steps = 0u;
    uint32_t max_steps = 3u * g->count;
    int64_t  sum = 0;

    for (;;) {
        bool curr_unmarked = false;
        if (curr != ZC_RC_NONE) {
            if (curr >= g->count) return ZC_RC_ERR_CORRUPT_OFFSET;
            curr_unmarked = !zc_sw_is_marked(g, curr);
        }
        if (prev == ZC_RC_NONE && !curr_unmarked) {
            break; /* swDone == true */
        }
        if (steps >= max_steps) return ZC_RC_ERR_CYCLE_OR_FUEL;
        steps++;

        if (curr_unmarked) {
            /* Branch A (Push): first visit to `curr` */
            uint32_t u = curr;
            size_t uoff = (size_t)u * (size_t)ZC_RC_SW_NODE_BYTES;
            int32_t old_lrel = zc_rc_load_i32(g->buf, uoff + 0u);
            uint32_t old_left = ZC_RC_NONE;
            if (!zc_sw_decode_rel(u, old_lrel, g->count, &old_left)) {
                return ZC_RC_ERR_CORRUPT_OFFSET;
            }
            int32_t rev_prev_rel = 0;
            if (!zc_sw_encode_rel(u, prev, &rev_prev_rel)) {
                return ZC_RC_ERR_OVERFLOW;
            }

            /* Apply optional single-visit payload transform; unwind links cleanly on error */
            int64_t val = zc_rc_load_i64(g->buf, uoff + 8u);
            int64_t next_val = val;
            if (map_fn) {
                if (!map_fn(u, val, &next_val, ctx)) {
                    zc_sw_unwind_links(g, curr, prev);
                    return ZC_RC_ERR_OVERFLOW;
                }
            }
            int64_t next_sum = 0;
            if (!zc_rc_add_i64(sum, next_val, &next_sum)) {
                zc_sw_unwind_links(g, curr, prev);
                if (!map_fn) zc_sw_clear_flags(g);
                return ZC_RC_ERR_OVERFLOW;
            }
            if (map_fn) {
                zc_rc_store_i64(g->buf, uoff + 8u, next_val);
            }
            sum = next_sum;
            reachable++;

            /* Mark u, clear tag, reverse left[u] := prev */
            zc_rc_store_u32(g->buf, uoff + 16u, ZC_SW_FLAG_MARK);
            zc_rc_store_i32(g->buf, uoff + 0u, rev_prev_rel);
            prev = u;
            curr = old_left;
        } else {
            /* `curr` is null or already marked; inspect `prev = w` */
            uint32_t w = prev;
            if (w >= g->count) return ZC_RC_ERR_CORRUPT_OFFSET;
            size_t woff = (size_t)w * (size_t)ZC_RC_SW_NODE_BYTES;
            uint32_t fl = zc_rc_load_u32(g->buf, woff + 16u);
            if ((fl & ZC_SW_FLAG_TAG) == 0u) {
                /* Branch B (Swing): restore left[w] := curr, move parent to right[w], descend right */
                int32_t saved_parent_rel = zc_rc_load_i32(g->buf, woff + 0u);
                int32_t old_rrel         = zc_rc_load_i32(g->buf, woff + 4u);
                uint32_t old_right = ZC_RC_NONE;
                if (!zc_sw_decode_rel(w, old_rrel, g->count, &old_right)) {
                    return ZC_RC_ERR_CORRUPT_OFFSET;
                }
                int32_t restored_lrel = 0;
                if (!zc_sw_encode_rel(w, curr, &restored_lrel)) {
                    return ZC_RC_ERR_OVERFLOW;
                }
                zc_rc_store_u32(g->buf, woff + 16u, fl | ZC_SW_FLAG_TAG);
                zc_rc_store_i32(g->buf, woff + 4u, saved_parent_rel);
                zc_rc_store_i32(g->buf, woff + 0u, restored_lrel);
                curr = old_right;
                /* prev stays w */
            } else {
                /* Branch C (Pop): restore right[w] := curr, clear tag[w], pop prev := old_parent */
                int32_t saved_parent_rel = zc_rc_load_i32(g->buf, woff + 4u);
                uint32_t parent = ZC_RC_NONE;
                if (!zc_sw_decode_rel(w, saved_parent_rel, g->count, &parent)) {
                    return ZC_RC_ERR_CORRUPT_OFFSET;
                }
                int32_t restored_rrel = 0;
                if (!zc_sw_encode_rel(w, curr, &restored_rrel)) {
                    return ZC_RC_ERR_OVERFLOW;
                }
                zc_rc_store_u32(g->buf, woff + 16u, fl & (~ZC_SW_FLAG_TAG));
                zc_rc_store_i32(g->buf, woff + 4u, restored_rrel);
                curr = w;
                prev = parent;
            }
        }
    }

    out_rep->reachable_count = reachable;
    out_rep->steps = steps;
    out_rep->val_sum = sum;
    return ZC_RC_OK;
}

/* =========================================================================
 * 3B. Unified Pillar 2 + Pillar 3: In-Place Schorr-Waite + Strahler Heavy-First
 *     Expression Tree Evaluator (TRUE O(log n) TOTAL Auxiliary Space, ZERO
 *     Bytecode Buffer, ZERO O(n) Control/Compiler Stack!)
 * ========================================================================= */

#define ZC_SWE_FLAG_TAG        1u
#define ZC_SWE_FLAG_SWAPPED    2u
#define ZC_SWE_FLAG_HAS_PARENT 4u

/*
 * Packed 32-byte expression tree node in `ZcSwExprArena.buf` (ZERO raw pointers!):
 *   [ 0.. 3]: int32_t  left_rel   (`child - u` or `ZC_RC_REL_NULL`)
 *   [ 4.. 7]: int32_t  right_rel  (`child - u` or `ZC_RC_REL_NULL`)
 *   [ 8..15]: int64_t  val        (literal value for ZC_RC_EXPR_LIT)
 *   [16..19]: uint32_t strahler   (>= 1)
 *   [20..23]: uint32_t tag_op     (ZcRcExprTag)
 *   [24..27]: uint32_t flags      (TAG | SWAPPED | HAS_PARENT)
 *   [28..31]: uint32_t reserved   (0)
 */
typedef struct {
    uint8_t *buf;
    uint32_t cap;
    uint32_t count;
} ZcSwExprArena;

typedef struct {
    int64_t  result;
    uint32_t steps;
    uint32_t peak_val_stack;
} ZcSwExprReport;

static inline ZcRcStatus zc_sw_expr_arena_init(ZcSwExprArena *a, uint8_t *buf,
                                               size_t buf_bytes, uint32_t cap) {
    if (!a || (!buf && cap > 0u)) return ZC_RC_ERR_INVALID_ARG;
    if (cap > ZC_RC_MAX_GRAPH_NODES) return ZC_RC_ERR_INVALID_ARG;
    uint64_t need = 0u;
    if (!zc_rc_mul_u64((uint64_t)cap, (uint64_t)ZC_RC_SW_EXPR_NODE_BYTES, &need)) {
        return ZC_RC_ERR_OVERFLOW;
    }
    if ((uint64_t)buf_bytes < need) return ZC_RC_ERR_BUFFER_TOO_SMALL;
    a->buf = buf;
    a->cap = cap;
    a->count = 0u;
    return ZC_RC_OK;
}

static inline uint32_t zc_sw_expr_strahler(const ZcSwExprArena *a, uint32_t u) {
    return zc_rc_load_u32(a->buf, (size_t)u * (size_t)ZC_RC_SW_EXPR_NODE_BYTES + 16u);
}

static inline int32_t zc_sw_expr_left_rel(const ZcSwExprArena *a, uint32_t u) {
    return zc_rc_load_i32(a->buf, (size_t)u * (size_t)ZC_RC_SW_EXPR_NODE_BYTES + 0u);
}

static inline int32_t zc_sw_expr_right_rel(const ZcSwExprArena *a, uint32_t u) {
    return zc_rc_load_i32(a->buf, (size_t)u * (size_t)ZC_RC_SW_EXPR_NODE_BYTES + 4u);
}

static inline ZcRcStatus zc_sw_expr_lit(ZcSwExprArena *a, int64_t val, uint32_t *out_idx) {
    if (!a || !out_idx) return ZC_RC_ERR_INVALID_ARG;
    if (a->count >= a->cap) return ZC_RC_ERR_ARENA_FULL;
    if (!a->buf) return ZC_RC_ERR_INVALID_ARG;
    uint32_t idx = a->count;
    size_t off = (size_t)idx * (size_t)ZC_RC_SW_EXPR_NODE_BYTES;
    zc_rc_store_i32(a->buf, off + 0u, ZC_RC_REL_NULL);
    zc_rc_store_i32(a->buf, off + 4u, ZC_RC_REL_NULL);
    zc_rc_store_i64(a->buf, off + 8u, val);
    zc_rc_store_u32(a->buf, off + 16u, 1u);
    zc_rc_store_u32(a->buf, off + 20u, (uint32_t)ZC_RC_EXPR_LIT);
    zc_rc_store_u32(a->buf, off + 24u, 0u);
    zc_rc_store_u32(a->buf, off + 28u, 0u);
    a->count = idx + 1u;
    *out_idx = idx;
    return ZC_RC_OK;
}

/* Enforces disjoint binary tree topology (rejects DAG sharing via HAS_PARENT). */
static inline ZcRcStatus zc_sw_expr_bin(ZcSwExprArena *a, ZcRcExprTag op,
                                        uint32_t left, uint32_t right, uint32_t *out_idx) {
    if (!a || !out_idx) return ZC_RC_ERR_INVALID_ARG;
    if (op != ZC_RC_EXPR_ADD && op != ZC_RC_EXPR_SUB && op != ZC_RC_EXPR_MUL) {
        return ZC_RC_ERR_INVALID_ARG;
    }
    if (left >= a->count || right >= a->count) return ZC_RC_ERR_OUT_OF_BOUNDS;
    if (a->count >= a->cap) return ZC_RC_ERR_ARENA_FULL;
    if (!a->buf) return ZC_RC_ERR_INVALID_ARG;
    if (left == right) return ZC_RC_ERR_INVARIANT;

    size_t loff = (size_t)left * (size_t)ZC_RC_SW_EXPR_NODE_BYTES;
    size_t roff = (size_t)right * (size_t)ZC_RC_SW_EXPR_NODE_BYTES;
    uint32_t lfl = zc_rc_load_u32(a->buf, loff + 24u);
    uint32_t rfl = zc_rc_load_u32(a->buf, roff + 24u);
    if ((lfl & ZC_SWE_FLAG_HAS_PARENT) != 0u || (rfl & ZC_SWE_FLAG_HAS_PARENT) != 0u) {
        return ZC_RC_ERR_INVARIANT;
    }

    uint32_t idx = a->count;
    int32_t lrel = 0, rrel = 0;
    if (!zc_sw_encode_rel(idx, left, &lrel) || !zc_sw_encode_rel(idx, right, &rrel)) {
        return ZC_RC_ERR_OVERFLOW;
    }
    uint32_t sl = zc_sw_expr_strahler(a, left);
    uint32_t sr = zc_sw_expr_strahler(a, right);
    uint32_t st = (sl == sr) ? (sl + 1u) : ((sl > sr) ? sl : sr);

    size_t off = (size_t)idx * (size_t)ZC_RC_SW_EXPR_NODE_BYTES;
    zc_rc_store_i32(a->buf, off + 0u, lrel);
    zc_rc_store_i32(a->buf, off + 4u, rrel);
    zc_rc_store_i64(a->buf, off + 8u, 0);
    zc_rc_store_u32(a->buf, off + 16u, st);
    zc_rc_store_u32(a->buf, off + 20u, (uint32_t)op);
    zc_rc_store_u32(a->buf, off + 24u, 0u);
    zc_rc_store_u32(a->buf, off + 28u, 0u);
    zc_rc_store_u32(a->buf, loff + 24u, lfl | ZC_SWE_FLAG_HAS_PARENT);
    zc_rc_store_u32(a->buf, roff + 24u, rfl | ZC_SWE_FLAG_HAS_PARENT);
    a->count = idx + 1u;
    *out_idx = idx;
    return ZC_RC_OK;
}

static inline ZcRcStatus zc_sw_expr_relocate_copy(const ZcSwExprArena *src, ZcSwExprArena *dst,
                                                  uint8_t *dst_buf, size_t dst_bytes) {
    if (!src || !dst || ((!src->buf || !dst_buf) && src->count > 0u)) return ZC_RC_ERR_INVALID_ARG;
    uint64_t used_bytes = 0u;
    if (!zc_rc_mul_u64((uint64_t)src->count, (uint64_t)ZC_RC_SW_EXPR_NODE_BYTES, &used_bytes)) {
        return ZC_RC_ERR_OVERFLOW;
    }
    if ((uint64_t)dst_bytes < used_bytes) return ZC_RC_ERR_BUFFER_TOO_SMALL;
    if (used_bytes > 0u) {
        memmove(dst_buf, src->buf, (size_t)used_bytes);
    }
    dst->buf = dst_buf;
    dst->cap = src->count;
    dst->count = src->count;
    return ZC_RC_OK;
}

/* Atomic O(1)-space link & runtime-flag unwind on arithmetic/stack overflow. */
static inline void zc_sw_expr_unwind(ZcSwExprArena *a, uint32_t curr, uint32_t prev) {
    uint32_t guard = a->count;
    while (prev != ZC_RC_NONE && guard > 0u) {
        guard--;
        uint32_t w = prev;
        if (w >= a->count) break;
        size_t woff = (size_t)w * (size_t)ZC_RC_SW_EXPR_NODE_BYTES;
        uint32_t fl = zc_rc_load_u32(a->buf, woff + 24u);
        bool tag_on = (fl & ZC_SWE_FLAG_TAG) != 0u;
        bool sw_on  = (fl & ZC_SWE_FLAG_SWAPPED) != 0u;
        bool use_right = (tag_on != sw_on);
        size_t link_off = use_right ? 4u : 0u;
        int32_t parent_rel = zc_rc_load_i32(a->buf, woff + link_off);
        uint32_t parent = ZC_RC_NONE;
        if (!zc_sw_decode_rel(w, parent_rel, a->count, &parent)) break;
        int32_t restored_rel = 0;
        if (!zc_sw_encode_rel(w, curr, &restored_rel)) break;
        zc_rc_store_i32(a->buf, woff + link_off, restored_rel);
        zc_rc_store_u32(a->buf, woff + 24u, fl & ~(ZC_SWE_FLAG_TAG | ZC_SWE_FLAG_SWAPPED));
        curr = w;
        prev = parent;
    }
}

/*
 * Unified Schorr-Waite + Strahler Heavy-First In-Place Expression Evaluator:
 *   - ZERO heap, ZERO C recursion, ZERO bytecode buffer, ZERO O(n) control stack!
 *   - Control state = strictly 2 `uint32_t` registers (`curr`, `prev`) = O(1) (8 B)!
 *   - Operand stack = strictly `root.strahler` slots (`<= floor(log2(leaves)) + 1`)!
 *   - Mirrors Lean `swExprRun` and `swExpr_strahler_sound_peak_and_restore` bit-for-bit!
 *   - 100% atomic restoration of all relative offsets & flags even on `int64_t` overflow!
 */
static inline ZcRcStatus zc_sw_expr_eval_strahler(ZcSwExprArena *a, uint32_t root_idx,
                                                  int64_t *val_stk, uint32_t val_cap,
                                                  ZcSwExprReport *out_rep) {
    if (!a || !out_rep || (a->count > 0u && !a->buf)) return ZC_RC_ERR_INVALID_ARG;
    if (a->count > ZC_RC_MAX_GRAPH_NODES) return ZC_RC_ERR_INVALID_ARG;
    if (root_idx >= a->count) return ZC_RC_ERR_OUT_OF_BOUNDS;
    if (val_cap > 0u && !val_stk) return ZC_RC_ERR_INVALID_ARG;

    /* Pre-check clean runtime flags & valid relative offsets */
    for (uint32_t i = 0u; i < a->count; ++i) {
        size_t off = (size_t)i * (size_t)ZC_RC_SW_EXPR_NODE_BYTES;
        uint32_t op = zc_rc_load_u32(a->buf, off + 20u);
        uint32_t fl = zc_rc_load_u32(a->buf, off + 24u);
        if ((fl & (ZC_SWE_FLAG_TAG | ZC_SWE_FLAG_SWAPPED)) != 0u) {
            return ZC_RC_ERR_INVARIANT;
        }
        int32_t lrel = zc_rc_load_i32(a->buf, off + 0u);
        int32_t rrel = zc_rc_load_i32(a->buf, off + 4u);
        if (op == ZC_RC_EXPR_LIT) {
            if (lrel != ZC_RC_REL_NULL || rrel != ZC_RC_REL_NULL) {
                return ZC_RC_ERR_CORRUPT_OFFSET;
            }
        } else if (op == ZC_RC_EXPR_ADD || op == ZC_RC_EXPR_SUB || op == ZC_RC_EXPR_MUL) {
            uint32_t lc = ZC_RC_NONE, rc = ZC_RC_NONE;
            if (!zc_sw_decode_rel(i, lrel, a->count, &lc) || lc == ZC_RC_NONE ||
                !zc_sw_decode_rel(i, rrel, a->count, &rc) || rc == ZC_RC_NONE) {
                return ZC_RC_ERR_CORRUPT_OFFSET;
            }
        } else {
            return ZC_RC_ERR_INVARIANT;
        }
    }

    bool down = true;
    uint32_t curr = root_idx;
    uint32_t prev = ZC_RC_NONE;
    uint32_t sp = 0u;
    uint32_t peak = 0u;
    uint32_t steps = 0u;
    uint32_t max_steps = 2u * a->count;

    for (;;) {
        if (sp > peak) peak = sp;
        if (!down && prev == ZC_RC_NONE) break;
        if (steps >= max_steps) {
            zc_sw_expr_unwind(a, curr, prev);
            return ZC_RC_ERR_CYCLE_OR_FUEL;
        }
        steps++;

        if (down) {
            if (curr >= a->count) {
                zc_sw_expr_unwind(a, curr, prev);
                return ZC_RC_ERR_CORRUPT_OFFSET;
            }
            size_t uoff = (size_t)curr * (size_t)ZC_RC_SW_EXPR_NODE_BYTES;
            uint32_t op = zc_rc_load_u32(a->buf, uoff + 20u);
            if (op == ZC_RC_EXPR_LIT) {
                if (sp >= val_cap) {
                    zc_sw_expr_unwind(a, curr, prev);
                    return ZC_RC_ERR_STACK_OVERFLOW;
                }
                val_stk[sp++] = zc_rc_load_i64(a->buf, uoff + 8u);
                down = false;
            } else {
                uint32_t ul = ZC_RC_NONE, ur = ZC_RC_NONE;
                if (!zc_sw_decode_rel(curr, zc_rc_load_i32(a->buf, uoff + 0u), a->count, &ul) ||
                    ul == ZC_RC_NONE ||
                    !zc_sw_decode_rel(curr, zc_rc_load_i32(a->buf, uoff + 4u), a->count, &ur) ||
                    ur == ZC_RC_NONE) {
                    zc_sw_expr_unwind(a, curr, prev);
                    return ZC_RC_ERR_CORRUPT_OFFSET;
                }
                int32_t rev_prev_rel = 0;
                if (!zc_sw_encode_rel(curr, prev, &rev_prev_rel)) {
                    zc_sw_expr_unwind(a, curr, prev);
                    return ZC_RC_ERR_OVERFLOW;
                }
                uint32_t sl = zc_sw_expr_strahler(a, ul);
                uint32_t sr = zc_sw_expr_strahler(a, ur);
                uint32_t fl = zc_rc_load_u32(a->buf, uoff + 24u) &
                              ~(ZC_SWE_FLAG_TAG | ZC_SWE_FLAG_SWAPPED);
                if (sl < sr) {
                    zc_rc_store_i32(a->buf, uoff + 4u, rev_prev_rel);
                    zc_rc_store_u32(a->buf, uoff + 24u, fl | ZC_SWE_FLAG_SWAPPED);
                    prev = curr;
                    curr = ur;
                } else {
                    zc_rc_store_i32(a->buf, uoff + 0u, rev_prev_rel);
                    zc_rc_store_u32(a->buf, uoff + 24u, fl);
                    prev = curr;
                    curr = ul;
                }
                down = true;
            }
        } else {
            uint32_t w = prev;
            if (w >= a->count) {
                zc_sw_expr_unwind(a, curr, prev);
                return ZC_RC_ERR_CORRUPT_OFFSET;
            }
            size_t woff = (size_t)w * (size_t)ZC_RC_SW_EXPR_NODE_BYTES;
            uint32_t fl = zc_rc_load_u32(a->buf, woff + 24u);
            bool tag_on = (fl & ZC_SWE_FLAG_TAG) != 0u;
            bool sw_on  = (fl & ZC_SWE_FLAG_SWAPPED) != 0u;

            if (!tag_on) {
                /* Swing from first child to second child */
                int32_t restored_first_rel = 0;
                if (!zc_sw_encode_rel(w, curr, &restored_first_rel)) {
                    zc_sw_expr_unwind(a, curr, prev);
                    return ZC_RC_ERR_OVERFLOW;
                }
                if (sw_on) {
                    int32_t saved_parent_rel = zc_rc_load_i32(a->buf, woff + 4u);
                    uint32_t ul = ZC_RC_NONE;
                    if (!zc_sw_decode_rel(w, zc_rc_load_i32(a->buf, woff + 0u), a->count, &ul) ||
                        ul == ZC_RC_NONE) {
                        zc_sw_expr_unwind(a, curr, prev);
                        return ZC_RC_ERR_CORRUPT_OFFSET;
                    }
                    zc_rc_store_i32(a->buf, woff + 4u, restored_first_rel);
                    zc_rc_store_i32(a->buf, woff + 0u, saved_parent_rel);
                    zc_rc_store_u32(a->buf, woff + 24u, fl | ZC_SWE_FLAG_TAG);
                    curr = ul;
                    down = true;
                } else {
                    int32_t saved_parent_rel = zc_rc_load_i32(a->buf, woff + 0u);
                    uint32_t ur = ZC_RC_NONE;
                    if (!zc_sw_decode_rel(w, zc_rc_load_i32(a->buf, woff + 4u), a->count, &ur) ||
                        ur == ZC_RC_NONE) {
                        zc_sw_expr_unwind(a, curr, prev);
                        return ZC_RC_ERR_CORRUPT_OFFSET;
                    }
                    zc_rc_store_i32(a->buf, woff + 0u, restored_first_rel);
                    zc_rc_store_i32(a->buf, woff + 4u, saved_parent_rel);
                    zc_rc_store_u32(a->buf, woff + 24u, fl | ZC_SWE_FLAG_TAG);
                    curr = ur;
                    down = true;
                }
            } else {
                /* Pop `w`: apply op, restore second link, clear TAG & SWAPPED */
                if (sp < 2u) {
                    zc_sw_expr_unwind(a, curr, prev);
                    return ZC_RC_ERR_INVARIANT;
                }
                uint32_t op = zc_rc_load_u32(a->buf, woff + 20u);
                int64_t v_top  = val_stk[sp - 1u];
                int64_t v_prev = val_stk[sp - 2u];
                int64_t res = 0;
                ZcRcStatus st = sw_on ? zc_expr_apply_op(op, v_top, v_prev, &res)
                                      : zc_expr_apply_op(op, v_prev, v_top, &res);
                if (st != ZC_RC_OK) {
                    zc_sw_expr_unwind(a, curr, prev);
                    return st;
                }
                size_t link_off = sw_on ? 0u : 4u;
                int32_t saved_parent_rel = zc_rc_load_i32(a->buf, woff + link_off);
                uint32_t parent = ZC_RC_NONE;
                if (!zc_sw_decode_rel(w, saved_parent_rel, a->count, &parent)) {
                    zc_sw_expr_unwind(a, curr, prev);
                    return ZC_RC_ERR_CORRUPT_OFFSET;
                }
                int32_t restored_second_rel = 0;
                if (!zc_sw_encode_rel(w, curr, &restored_second_rel)) {
                    zc_sw_expr_unwind(a, curr, prev);
                    return ZC_RC_ERR_OVERFLOW;
                }
                zc_rc_store_i32(a->buf, woff + link_off, restored_second_rel);
                zc_rc_store_u32(a->buf, woff + 24u, fl & ~(ZC_SWE_FLAG_TAG | ZC_SWE_FLAG_SWAPPED));
                sp--;
                val_stk[sp - 1u] = res;
                curr = w;
                prev = parent;
                down = false;
            }
        }
    }

    if (sp != 1u) return ZC_RC_ERR_INVARIANT;
    out_rep->result = val_stk[0];
    out_rep->steps = steps;
    out_rep->peak_val_stack = peak;
    return ZC_RC_OK;
}

/* =========================================================================
 * 4. Unified Briques 1 + 2 + 3 + 4 Static Fixed-Stack Reservation Calculator
 * ========================================================================= */

typedef struct {
    uint64_t closure_bytes;
    uint64_t vm_code_bytes;
    uint64_t strahler_val_stack_bytes;
    uint64_t sw_graph_bytes;
    uint64_t sw_aux_reg_bytes;
    uint64_t total_bytes;
} ZcBrique4Budget;

static inline ZcRcStatus zc_brique4_compute_budget(uint32_t num_closures,
                                                   uint32_t num_expr_nodes,
                                                   uint32_t strahler_k,
                                                   uint32_t num_graph_nodes,
                                                   ZcBrique4Budget *out) {
    if (!out) return ZC_RC_ERR_INVALID_ARG;
    uint64_t b_clo = 0u, b_code = 0u, b_val = 0u, b_sw = 0u;
    uint64_t b_reg = (uint64_t)ZC_RC_SW_AUX_SLOTS * (uint64_t)sizeof(uint32_t);
    if (!zc_rc_mul_u64((uint64_t)num_closures, (uint64_t)ZC_RC_CLO_REC_BYTES, &b_clo) ||
        !zc_rc_mul_u64((uint64_t)num_expr_nodes, (uint64_t)ZC_RC_VM_INSTR_BYTES, &b_code) ||
        !zc_rc_mul_u64((uint64_t)strahler_k, (uint64_t)sizeof(int64_t), &b_val) ||
        !zc_rc_mul_u64((uint64_t)num_graph_nodes, (uint64_t)ZC_RC_SW_NODE_BYTES, &b_sw)) {
        return ZC_RC_ERR_OVERFLOW;
    }
    uint64_t tot = 0u;
    if (!zc_rc_add_u64(b_clo, b_code, &tot) ||
        !zc_rc_add_u64(tot, b_val, &tot) ||
        !zc_rc_add_u64(tot, b_sw, &tot) ||
        !zc_rc_add_u64(tot, b_reg, &tot)) {
        return ZC_RC_ERR_OVERFLOW;
    }
    out->closure_bytes = b_clo;
    out->vm_code_bytes = b_code;
    out->strahler_val_stack_bytes = b_val;
    out->sw_graph_bytes = b_sw;
    out->sw_aux_reg_bytes = b_reg;
    out->total_bytes = tot;
    return ZC_RC_OK;
}

#ifdef __cplusplus
}
#endif

#endif /* ZCVID_RECURSION_CLOSURES_H */
