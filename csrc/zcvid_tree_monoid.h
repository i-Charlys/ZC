/*
 * zcvid_tree_monoid.h — ZC Wave 6 Pillar 2:
 *   Context-Monoid Dynamic RC-Trees, ZcFlatTape Heavy-Child-Last Compression,
 *   and Guarded Top-s-Level Catalytic TreeEval (Ben-Or-Cleve 2^s & Cook-Mertz BabyBear).
 *
 * Strict Portability & Zero-Allocation Guarantees:
 *   - 0 dynamic heap allocations (all buffers caller-provided)
 *   - 0 C stdlib/math/POSIX-only headers
 *   - 0 128-bit GNU extensions, 0 binary literals, 0 GNU type-query extensions, 0 VLAs
 *   - Strict-aliasing safe (memcpy / unsigned modular arithmetic; 0 signed-overflow UB)
 *   - Stack usage strictly bounded (<= 4 KiB per frame, -Wstack-usage=65536 safe)
 *   - Zero warnings under:
 *       -std=c11 -O3 -Wall -Wextra -Werror -Wpedantic -Wvla -Wshadow
 *       -Wstrict-prototypes -Wconversion -Wsign-conversion -UNDEBUG
 *   - Mathematical model checked in `lean4/ZcvidTreeCatCert.lean`;
 *     C11 implementation verified by tests & sanitizers.
 *
 * Four Engine Components:
 *   Part A — Closed 1-Hole Context Monoids:
 *     - ZcCtxRing      (16 B): f(y) = a*y + b (mod 2^64)
 *     - ZcCtxTropClamp ( 8 B): f(y) = min(max(y, alpha), beta)
 *     - ZcCtxFsm8      ( 8 B): 8-state packed transition table T2 o T1
 *   Part B — Heavy-Child-Last + Context Compression on ZcFlatTape:
 *     - Uses ZcFlatTape's O(1) `aux = close_idx` subtree size to descend into the
 *       smaller child first and tail-compress the heavy child via context monoid.
 *     - Evaluates skewed combs of depth 100,000+ (and 10^7) in <= 24 L1 stack frames.
 *   Part C — Zero-Malloc Dynamic RC-Trees (Acar-Blelloch-Vittes):
 *     - Fixed-slab Rake + Compress contraction producing O(log N)-height RC-Tree.
 *     - O(log N) incremental leaf-value and internal-operator updates.
 *   Part D — Guarded Top-s-Level Catalytic TreeEval (s in {1..3}):
 *     - Exact 2^s Ben-Or-Cleve bilinear catalytic evaluator (8x at s=3, NOT 27x)
 *       with 100% bit-exact restoration of all borrowed dirty cells.
 *     - Exact Cook-Mertz degree-D interpolation over BabyBear p = 2013265921
 *       ((D+1)^s strictly beats 2^(D*s) for D >= 3) with 100% dirty restoration.
 */

#ifndef ZCVID_TREE_MONOID_H
#define ZCVID_TREE_MONOID_H

#include <limits.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <string.h>

#if defined(__GNUC__) || defined(__clang__)
#pragma GCC diagnostic push
#pragma GCC diagnostic ignored "-Wconversion"
#pragma GCC diagnostic ignored "-Wsign-conversion"
#endif
#include "zcvid_ultra_mem.h"
#if defined(__GNUC__) || defined(__clang__)
#pragma GCC diagnostic pop
#endif

#ifdef __cplusplus
extern "C" {
#endif

/* ============================================================================
 * 0. Portable Exact Wrapping Arithmetic Helpers (Zero Signed-Overflow UB)
 * ============================================================================ */

static inline int64_t zc_tm_u64_to_i64_bits(uint64_t u) {
    int64_t s = 0;
    memcpy(&s, &u, sizeof(s));
    return s;
}

static inline uint64_t zc_tm_i64_to_u64_bits(int64_t s) {
    uint64_t u = 0ULL;
    memcpy(&u, &s, sizeof(u));
    return u;
}

static inline int64_t zc_tm_add_i64(int64_t a, int64_t b) {
    return zc_tm_u64_to_i64_bits(zc_tm_i64_to_u64_bits(a) + zc_tm_i64_to_u64_bits(b));
}

static inline int64_t zc_tm_sub_i64(int64_t a, int64_t b) {
    return zc_tm_u64_to_i64_bits(zc_tm_i64_to_u64_bits(a) - zc_tm_i64_to_u64_bits(b));
}

static inline int64_t zc_tm_neg_i64(int64_t a) {
    return zc_tm_u64_to_i64_bits(0ULL - zc_tm_i64_to_u64_bits(a));
}

static inline int64_t zc_tm_mul_i64(int64_t a, int64_t b) {
    return zc_tm_u64_to_i64_bits(zc_tm_i64_to_u64_bits(a) * zc_tm_i64_to_u64_bits(b));
}

static inline int32_t zc_tm_min_i32(int32_t a, int32_t b) {
    return (a < b) ? a : b;
}

static inline int32_t zc_tm_max_i32(int32_t a, int32_t b) {
    return (a > b) ? a : b;
}

/* ============================================================================
 * PART A — Closed 1-Hole Context Monoids
 * ============================================================================ */

/* ----------------------------------------------------------------------------
 * A1. ZcCtxRing (16 B): Affine Ring Context f(y) = a * y + b (mod 2^64)
 * ---------------------------------------------------------------------------- */

typedef enum ZcRingOp {
    ZC_RING_OP_ADD = 0u,
    ZC_RING_OP_SUB = 1u,
    ZC_RING_OP_MUL = 2u
} ZcRingOp;

typedef struct ZcCtxRing {
    int64_t a;
    int64_t b;
} ZcCtxRing;

_Static_assert(sizeof(ZcCtxRing) == 16u, "ZcCtxRing must be strictly 16 bytes");

static inline ZcCtxRing zc_ctx_ring_make(int64_t a, int64_t b) {
    ZcCtxRing c;
    c.a = a;
    c.b = b;
    return c;
}

static inline ZcCtxRing zc_ctx_ring_id(void) {
    return zc_ctx_ring_make(1, 0);
}

static inline int64_t zc_ctx_ring_apply(ZcCtxRing f, int64_t y) {
    return zc_tm_add_i64(zc_tm_mul_i64(f.a, y), f.b);
}

/* Exact composition (outer o inner)(y) = outer(inner(y)) = (a1*a2)*y + (a1*b2 + b1). */
static inline ZcCtxRing zc_ctx_ring_compose(ZcCtxRing outer, ZcCtxRing inner) {
    ZcCtxRing out;
    out.a = zc_tm_mul_i64(outer.a, inner.a);
    out.b = zc_tm_add_i64(zc_tm_mul_i64(outer.a, inner.b), outer.b);
    return out;
}

static inline int64_t zc_ctx_ring_eval_op(ZcRingOp op, int64_t lhs, int64_t rhs) {
    if (op == ZC_RING_OP_ADD) {
        return zc_tm_add_i64(lhs, rhs);
    }
    if (op == ZC_RING_OP_SUB) {
        return zc_tm_sub_i64(lhs, rhs);
    }
    return zc_tm_mul_i64(lhs, rhs);
}

/* Build 1-hole context for `op` when one operand `known_val` is evaluated.
 * If `hole_is_left` is true, returns f(y) = op(y, known_val);
 * otherwise returns f(y) = op(known_val, y). */
static inline ZcCtxRing zc_ctx_ring_from_op(ZcRingOp op, int64_t known_val, bool hole_is_left) {
    if (op == ZC_RING_OP_ADD) {
        return zc_ctx_ring_make(1, known_val);
    }
    if (op == ZC_RING_OP_SUB) {
        if (hole_is_left) {
            return zc_ctx_ring_make(1, zc_tm_neg_i64(known_val));
        }
        return zc_ctx_ring_make(-1, known_val);
    }
    return zc_ctx_ring_make(known_val, 0);
}

/* ----------------------------------------------------------------------------
 * A2. ZcCtxTropClamp (8 B): Tropical Clamp Context f(y) = min(max(y, alpha), beta)
 * ---------------------------------------------------------------------------- */

typedef enum ZcTropOp {
    ZC_TROP_OP_MIN = 0u,
    ZC_TROP_OP_MAX = 1u
} ZcTropOp;

typedef struct ZcCtxTropClamp {
    int32_t alpha;
    int32_t beta;
} ZcCtxTropClamp;

_Static_assert(sizeof(ZcCtxTropClamp) == 8u, "ZcCtxTropClamp must be strictly 8 bytes");

static inline ZcCtxTropClamp zc_ctx_trop_make(int32_t alpha, int32_t beta) {
    ZcCtxTropClamp c;
    c.alpha = alpha;
    c.beta = beta;
    return c;
}

static inline ZcCtxTropClamp zc_ctx_trop_id(void) {
    return zc_ctx_trop_make(INT32_MIN, INT32_MAX);
}

static inline int32_t zc_ctx_trop_apply(ZcCtxTropClamp f, int32_t y) {
    return zc_tm_min_i32(zc_tm_max_i32(y, f.alpha), f.beta);
}

/* Exact closed composition:
 *   outer(inner(y)) = min(max(min(max(y, a2), b2), a1), b1)
 *                   = min(max(y, max(a1, a2)), min(max(b2, a1), b1))
 * Holds unconditionally for ALL int32_t pairs (including constant clamps alpha > beta). */
static inline ZcCtxTropClamp zc_ctx_trop_compose(ZcCtxTropClamp outer, ZcCtxTropClamp inner) {
    ZcCtxTropClamp out;
    out.alpha = zc_tm_max_i32(outer.alpha, inner.alpha);
    out.beta  = zc_tm_min_i32(zc_tm_max_i32(inner.beta, outer.alpha), outer.beta);
    return out;
}

static inline int32_t zc_ctx_trop_eval_op(ZcTropOp op, int32_t lhs, int32_t rhs) {
    return (op == ZC_TROP_OP_MIN) ? zc_tm_min_i32(lhs, rhs) : zc_tm_max_i32(lhs, rhs);
}

static inline ZcCtxTropClamp zc_ctx_trop_from_op(ZcTropOp op, int32_t known_val) {
    if (op == ZC_TROP_OP_MIN) {
        return zc_ctx_trop_make(INT32_MIN, known_val);
    }
    return zc_ctx_trop_make(known_val, INT32_MAX);
}

/* ----------------------------------------------------------------------------
 * A3. ZcCtxFsm8 (8 B): Packed 8-State Finite-State Transition Monoid (T2 o T1)
 *     Byte s (0..7) holds next state T(s) in {0..7}.
 * ---------------------------------------------------------------------------- */

typedef struct ZcCtxFsm8 {
    uint64_t table;
} ZcCtxFsm8;

_Static_assert(sizeof(ZcCtxFsm8) == 8u, "ZcCtxFsm8 must be strictly 8 bytes");

static inline ZcCtxFsm8 zc_ctx_fsm8_id(void) {
    ZcCtxFsm8 c;
    c.table = 0x0706050403020100ULL;
    return c;
}

static inline ZcCtxFsm8 zc_ctx_fsm8_from_array(const uint8_t map[8]) {
    uint64_t t = 0ULL;
    for (uint32_t s = 0u; s < 8u; ++s) {
        t |= ((uint64_t)(map[s] & 7u)) << (s * 8u);
    }
    ZcCtxFsm8 c;
    c.table = t;
    return c;
}

static inline uint8_t zc_ctx_fsm8_apply(ZcCtxFsm8 f, uint8_t state) {
    uint32_t idx = (uint32_t)(state & 7u);
    return (uint8_t)((f.table >> (idx * 8u)) & 7u);
}

/* Exact composition (outer o inner)(s) = outer(inner(s)) for all s in {0..7}. */
static inline ZcCtxFsm8 zc_ctx_fsm8_compose(ZcCtxFsm8 outer, ZcCtxFsm8 inner) {
    uint64_t res = 0ULL;
    for (uint32_t s = 0u; s < 8u; ++s) {
        uint8_t mid = (uint8_t)((inner.table >> (s * 8u)) & 7u);
        uint8_t dst = (uint8_t)((outer.table >> ((uint32_t)mid * 8u)) & 7u);
        res |= ((uint64_t)dst) << (s * 8u);
    }
    ZcCtxFsm8 c;
    c.table = res;
    return c;
}

/* Binary 8-state combiner table: combine[lhs][rhs] in {0..7}. */
typedef struct ZcFsm8BinOp {
    uint8_t combine[8][8];
} ZcFsm8BinOp;

static inline ZcCtxFsm8 zc_ctx_fsm8_from_binop(
    const ZcFsm8BinOp *op,
    uint8_t            known_state,
    bool               hole_is_left
) {
    uint64_t t = 0ULL;
    uint8_t ks = (uint8_t)(known_state & 7u);
    for (uint32_t s = 0u; s < 8u; ++s) {
        uint8_t out_s = hole_is_left ? op->combine[s][ks] : op->combine[ks][s];
        t |= ((uint64_t)(out_s & 7u)) << (s * 8u);
    }
    ZcCtxFsm8 c;
    c.table = t;
    return c;
}

/* ============================================================================
 * PART B — Heavy-Child-Last + Context Compression on ZcFlatTape
 *
 * Canonical Binary Expression Encoding inside balanced ZcFlatTape:
 *   - Leaf:     scalar ZC_TAPE_INT64 node (payload = uint64_t bit-pattern of value)
 *   - Internal: ZC_TAPE_OPEN_OBJ (aux = close_idx)
 *                 [open_idx + 1]: ZC_TAPE_NULL scalar (aux = op_code)
 *                 [left_idx]    : left subtree  (starts at open_idx + 2)
 *                 [right_idx]   : right subtree (O(1) via zc_flattape_skip_subtree)
 *               ZC_TAPE_CLOSE_OBJ (aux = open_idx)
 *
 * Subtree size in O(1):
 *   - OPEN container: close_idx - open_idx + 1
 *   - Scalar leaf:    1
 *
 * Stack Depth Guarantee:
 *   - Always pushes the HEAVY child as a pending frame and descends into the
 *     LIGHT child (size <= floor(parent_size / 2)).
 *   - On leaf return, pops the heavy frame, tail-composes the 1-hole context
 *     `ctx = compose(saved_ctx, step_ctx)`, and jumps directly into the heavy child.
 *   - Guaranteed max_stack_depth <= floor(log2(N)) + 1 (<= 24 frames for N = 10^7,
 *     and literally 1 frame for a skewed comb tree of depth 100,000+!).
 * ============================================================================ */

#define ZC_TM_HCL_MAX_STACK 64u

typedef struct ZcTapeHclStats {
    uint32_t max_stack_depth;
    uint32_t nodes_visited;
} ZcTapeHclStats;

static inline bool zc_tape_expr_push_leaf_i64(
    ZcFlatTape *tape,
    int64_t     val,
    uint32_t   *out_idx
) {
    return zc_flattape_push_scalar(
        tape,
        ZC_TAPE_INT64,
        0u,
        zc_tm_i64_to_u64_bits(val),
        out_idx
    );
}

static inline bool zc_tape_expr_open_op(
    ZcFlatTape *tape,
    uint32_t    op_code,
    uint32_t   *out_open_idx
) {
    uint32_t oidx = 0u;
    if (!zc_flattape_open_container(tape, true, &oidx)) {
        return false;
    }
    if (!zc_flattape_push_scalar(tape, ZC_TAPE_NULL, op_code, 0ULL, NULL)) {
        return false;
    }
    if (out_open_idx != NULL) {
        *out_open_idx = oidx;
    }
    return true;
}

static inline bool zc_tape_expr_close_op(ZcFlatTape *tape, uint32_t *out_close_idx) {
    return zc_flattape_close_container(tape, true, out_close_idx);
}

/* O(1) subtree tape-node count directly from ZcFlatTape's `aux = close_idx`. */
static inline uint32_t zc_tape_expr_subtree_size(const ZcFlatTape *tape, uint32_t idx) {
    if (tape == NULL || tape->nodes == NULL || idx >= tape->len) {
        return 0u;
    }
    uint32_t k = tape->nodes[idx].kind;
    if (k == (uint32_t)ZC_TAPE_OPEN_OBJ || k == (uint32_t)ZC_TAPE_OPEN_ARR) {
        uint32_t close_idx = tape->nodes[idx].aux;
        if (close_idx <= idx || close_idx >= tape->len) {
            return 0u;
        }
        return (close_idx - idx) + 1u;
    }
    return 1u;
}

/* Extract internal binary node (op_code, left_idx, right_idx, left_size, right_size) in O(1). */
static inline bool zc_tape_expr_unpack_internal(
    const ZcFlatTape *tape,
    uint32_t          open_idx,
    uint32_t         *out_op,
    uint32_t         *out_left_idx,
    uint32_t         *out_right_idx,
    uint32_t         *out_left_size,
    uint32_t         *out_right_size
) {
    if (tape == NULL || tape->nodes == NULL || open_idx >= tape->len) {
        return false;
    }
    uint32_t k = tape->nodes[open_idx].kind;
    if (k != (uint32_t)ZC_TAPE_OPEN_OBJ && k != (uint32_t)ZC_TAPE_OPEN_ARR) {
        return false;
    }
    uint32_t close_idx = tape->nodes[open_idx].aux;
    if (open_idx > UINT32_MAX - 4u || close_idx < open_idx + 4u || close_idx >= tape->len) {
        return false;
    }
    uint32_t op_idx = open_idx + 1u;
    uint32_t left_idx = open_idx + 2u;
    uint32_t right_idx = 0u;
    if (!zc_flattape_skip_subtree(tape, left_idx, &right_idx)) {
        return false;
    }
    if (right_idx >= close_idx) {
        return false;
    }
    uint32_t after_right = 0u;
    if (!zc_flattape_skip_subtree(tape, right_idx, &after_right) || after_right != close_idx) {
        return false;
    }
    uint32_t lsz = zc_tape_expr_subtree_size(tape, left_idx);
    uint32_t rsz = zc_tape_expr_subtree_size(tape, right_idx);
    if (lsz == 0u || rsz == 0u) {
        return false;
    }
    *out_op = tape->nodes[op_idx].aux;
    *out_left_idx = left_idx;
    *out_right_idx = right_idx;
    *out_left_size = lsz;
    *out_right_size = rsz;
    return true;
}

typedef struct ZcTapeRingFrame {
    ZcCtxRing saved_ctx;
    uint32_t  heavy_idx;
    uint8_t   op;
    uint8_t   heavy_is_left;
    uint8_t   pad[2];
} ZcTapeRingFrame;

/* Heavy-Child-Last + Context-Monoid evaluator for ZcCtxRing on ZcFlatTape. */
static inline bool zc_flattape_eval_ring_hcl(
    const ZcFlatTape *tape,
    uint32_t          root_idx,
    int64_t          *out_val,
    ZcTapeHclStats   *out_stats
) {
    if (tape == NULL || tape->nodes == NULL || out_val == NULL || root_idx >= tape->len) {
        return false;
    }

    ZcTapeRingFrame stack[ZC_TM_HCL_MAX_STACK];
    uint32_t sp = 0u;
    uint32_t max_sp = 0u;
    uint32_t visited = 0u;

    uint32_t cur = root_idx;
    ZcCtxRing ctx = zc_ctx_ring_id();

    for (;;) {
        if (cur >= tape->len) {
            return false;
        }
        visited += 1u;
        uint32_t kind = tape->nodes[cur].kind;
        if (kind == (uint32_t)ZC_TAPE_INT64) {
            int64_t val = zc_ctx_ring_apply(ctx, zc_tm_u64_to_i64_bits(tape->nodes[cur].payload));
            if (sp == 0u) {
                *out_val = val;
                if (out_stats != NULL) {
                    out_stats->max_stack_depth = max_sp;
                    out_stats->nodes_visited = visited;
                }
                return true;
            }
            sp -= 1u;
            ZcTapeRingFrame fr = stack[sp];
            ZcCtxRing step_ctx = zc_ctx_ring_from_op(
                (ZcRingOp)fr.op,
                val,
                fr.heavy_is_left != 0u
            );
            /* Tail context compression: compose outer saved_ctx with step_ctx, NO stack push! */
            ctx = zc_ctx_ring_compose(fr.saved_ctx, step_ctx);
            cur = fr.heavy_idx;
        } else if (kind == (uint32_t)ZC_TAPE_OPEN_OBJ || kind == (uint32_t)ZC_TAPE_OPEN_ARR) {
            uint32_t op_code = 0u;
            uint32_t l_idx = 0u;
            uint32_t r_idx = 0u;
            uint32_t l_sz = 0u;
            uint32_t r_sz = 0u;
            if (!zc_tape_expr_unpack_internal(tape, cur, &op_code, &l_idx, &r_idx, &l_sz, &r_sz)) {
                return false;
            }
            if (op_code > (uint32_t)ZC_RING_OP_MUL || sp >= ZC_TM_HCL_MAX_STACK) {
                return false;
            }
            ZcTapeRingFrame fr;
            fr.saved_ctx = ctx;
            fr.op = (uint8_t)op_code;
            fr.pad[0] = 0u;
            fr.pad[1] = 0u;
            if (l_sz <= r_sz) {
                /* Left is light (<= total/2), right is heavy -> descend light first, compress heavy! */
                fr.heavy_idx = r_idx;
                fr.heavy_is_left = 0u;
                cur = l_idx;
            } else {
                /* Right is light (<= total/2), left is heavy -> descend light first, compress heavy! */
                fr.heavy_idx = l_idx;
                fr.heavy_is_left = 1u;
                cur = r_idx;
            }
            stack[sp] = fr;
            sp += 1u;
            if (sp > max_sp) {
                max_sp = sp;
            }
            ctx = zc_ctx_ring_id();
        } else {
            return false;
        }
    }
}

typedef struct ZcTapeTropFrame {
    ZcCtxTropClamp saved_ctx;
    uint32_t       heavy_idx;
    uint8_t        op;
    uint8_t        pad[3];
} ZcTapeTropFrame;

/* Heavy-Child-Last + Context-Monoid evaluator for ZcCtxTropClamp (min/max) on ZcFlatTape. */
static inline bool zc_flattape_eval_trop_hcl(
    const ZcFlatTape *tape,
    uint32_t          root_idx,
    int32_t          *out_val,
    ZcTapeHclStats   *out_stats
) {
    if (tape == NULL || tape->nodes == NULL || out_val == NULL || root_idx >= tape->len) {
        return false;
    }

    ZcTapeTropFrame stack[ZC_TM_HCL_MAX_STACK];
    uint32_t sp = 0u;
    uint32_t max_sp = 0u;
    uint32_t visited = 0u;

    uint32_t cur = root_idx;
    ZcCtxTropClamp ctx = zc_ctx_trop_id();

    for (;;) {
        if (cur >= tape->len) {
            return false;
        }
        visited += 1u;
        uint32_t kind = tape->nodes[cur].kind;
        if (kind == (uint32_t)ZC_TAPE_INT64) {
            uint32_t raw32 = (uint32_t)(tape->nodes[cur].payload & 0xFFFFFFFFULL);
            int32_t leaf_v = 0;
            memcpy(&leaf_v, &raw32, sizeof(leaf_v));
            int32_t val = zc_ctx_trop_apply(ctx, leaf_v);
            if (sp == 0u) {
                *out_val = val;
                if (out_stats != NULL) {
                    out_stats->max_stack_depth = max_sp;
                    out_stats->nodes_visited = visited;
                }
                return true;
            }
            sp -= 1u;
            ZcTapeTropFrame fr = stack[sp];
            ZcCtxTropClamp step_ctx = zc_ctx_trop_from_op((ZcTropOp)fr.op, val);
            ctx = zc_ctx_trop_compose(fr.saved_ctx, step_ctx);
            cur = fr.heavy_idx;
        } else if (kind == (uint32_t)ZC_TAPE_OPEN_OBJ || kind == (uint32_t)ZC_TAPE_OPEN_ARR) {
            uint32_t op_code = 0u;
            uint32_t l_idx = 0u;
            uint32_t r_idx = 0u;
            uint32_t l_sz = 0u;
            uint32_t r_sz = 0u;
            if (!zc_tape_expr_unpack_internal(tape, cur, &op_code, &l_idx, &r_idx, &l_sz, &r_sz)) {
                return false;
            }
            if (op_code > (uint32_t)ZC_TROP_OP_MAX || sp >= ZC_TM_HCL_MAX_STACK) {
                return false;
            }
            ZcTapeTropFrame fr;
            fr.saved_ctx = ctx;
            fr.op = (uint8_t)op_code;
            fr.pad[0] = 0u;
            fr.pad[1] = 0u;
            fr.pad[2] = 0u;
            if (l_sz <= r_sz) {
                fr.heavy_idx = r_idx;
                cur = l_idx;
            } else {
                fr.heavy_idx = l_idx;
                cur = r_idx;
            }
            stack[sp] = fr;
            sp += 1u;
            if (sp > max_sp) {
                max_sp = sp;
            }
            ctx = zc_ctx_trop_id();
        } else {
            return false;
        }
    }
}

typedef struct ZcTapeFsm8Frame {
    ZcCtxFsm8 saved_ctx;
    uint32_t  heavy_idx;
    uint32_t  op_idx;
    uint8_t   heavy_is_left;
    uint8_t   pad[3];
} ZcTapeFsm8Frame;

/* Heavy-Child-Last + Context-Monoid evaluator for ZcCtxFsm8 on ZcFlatTape. */
static inline bool zc_flattape_eval_fsm8_hcl(
    const ZcFlatTape  *tape,
    uint32_t           root_idx,
    const ZcFsm8BinOp *ops,
    uint32_t           n_ops,
    uint8_t           *out_state,
    ZcTapeHclStats    *out_stats
) {
    if (tape == NULL || tape->nodes == NULL || ops == NULL || n_ops == 0u ||
        out_state == NULL || root_idx >= tape->len) {
        return false;
    }

    ZcTapeFsm8Frame stack[ZC_TM_HCL_MAX_STACK];
    uint32_t sp = 0u;
    uint32_t max_sp = 0u;
    uint32_t visited = 0u;

    uint32_t cur = root_idx;
    ZcCtxFsm8 ctx = zc_ctx_fsm8_id();

    for (;;) {
        if (cur >= tape->len) {
            return false;
        }
        visited += 1u;
        uint32_t kind = tape->nodes[cur].kind;
        if (kind == (uint32_t)ZC_TAPE_INT64) {
            uint8_t leaf_st = (uint8_t)(tape->nodes[cur].payload & 7ULL);
            uint8_t val = zc_ctx_fsm8_apply(ctx, leaf_st);
            if (sp == 0u) {
                *out_state = val;
                if (out_stats != NULL) {
                    out_stats->max_stack_depth = max_sp;
                    out_stats->nodes_visited = visited;
                }
                return true;
            }
            sp -= 1u;
            ZcTapeFsm8Frame fr = stack[sp];
            ZcCtxFsm8 step_ctx = zc_ctx_fsm8_from_binop(
                &ops[fr.op_idx],
                val,
                fr.heavy_is_left != 0u
            );
            ctx = zc_ctx_fsm8_compose(fr.saved_ctx, step_ctx);
            cur = fr.heavy_idx;
        } else if (kind == (uint32_t)ZC_TAPE_OPEN_OBJ || kind == (uint32_t)ZC_TAPE_OPEN_ARR) {
            uint32_t op_code = 0u;
            uint32_t l_idx = 0u;
            uint32_t r_idx = 0u;
            uint32_t l_sz = 0u;
            uint32_t r_sz = 0u;
            if (!zc_tape_expr_unpack_internal(tape, cur, &op_code, &l_idx, &r_idx, &l_sz, &r_sz)) {
                return false;
            }
            if (op_code >= n_ops || sp >= ZC_TM_HCL_MAX_STACK) {
                return false;
            }
            ZcTapeFsm8Frame fr;
            fr.saved_ctx = ctx;
            fr.op_idx = op_code;
            fr.pad[0] = 0u;
            fr.pad[1] = 0u;
            fr.pad[2] = 0u;
            if (l_sz <= r_sz) {
                fr.heavy_idx = r_idx;
                fr.heavy_is_left = 0u;
                cur = l_idx;
            } else {
                fr.heavy_idx = l_idx;
                fr.heavy_is_left = 1u;
                cur = r_idx;
            }
            stack[sp] = fr;
            sp += 1u;
            if (sp > max_sp) {
                max_sp = sp;
            }
            ctx = zc_ctx_fsm8_id();
        } else {
            return false;
        }
    }
}

/* ============================================================================
 * PART C — Zero-Malloc Dynamic RC-Trees (Acar-Blelloch-Vittes)
 *
 * Fixed-slab binary expression tree representation supporting:
 *   - Rake (absorb leaf/point cluster into parent context)
 *   - Compress (merge adjacent unary path clusters via ZcCtxRing composition)
 *   - Apply (apply path cluster to bottom point cluster)
 *   - Guaranteed O(log N) contraction height for ANY binary tree shape
 *   - O(log N) incremental leaf-value AND internal-operator updates!
 * ============================================================================ */

#define ZC_RC_NONE ((uint32_t)0xFFFFFFFFu)

typedef struct ZcRcBaseNode {
    uint32_t left;     /* ZC_RC_NONE for leaf */
    uint32_t right;    /* ZC_RC_NONE for leaf */
    uint32_t parent;   /* ZC_RC_NONE for root (auto-filled during build) */
    uint8_t  is_leaf;  /* 1 = leaf, 0 = binary internal op */
    uint8_t  op;       /* ZcRingOp for internal nodes */
    uint8_t  pad[2];
    int64_t  leaf_val; /* value for leaf nodes */
} ZcRcBaseNode;

typedef enum ZcRcClusterKind {
    ZC_RC_CLUSTER_LEAF      = 0u, /* Base leaf point cluster */
    ZC_RC_CLUSTER_BIN_POINT = 1u, /* Internal node with two point children -> point */
    ZC_RC_CLUSTER_RAKE      = 2u, /* Internal node raking 1 point child -> path ctx */
    ZC_RC_CLUSTER_COMPRESS  = 3u, /* Merge upper path (child_a) o lower path (child_b) -> path */
    ZC_RC_CLUSTER_APPLY     = 4u  /* Apply path (child_a) to point (child_b) -> point */
} ZcRcClusterKind;

typedef struct ZcRcClusterNode {
    uint32_t  rc_parent;     /* Parent in RC contraction tree (ZC_RC_NONE for root) */
    uint32_t  child_a;       /* Primary child cluster */
    uint32_t  child_b;       /* Secondary child cluster (or ZC_RC_NONE) */
    uint32_t  orig_node;     /* Original tree node index for LEAF / BIN_POINT / RAKE */
    uint32_t  height;        /* Contraction height of this RC node */
    uint8_t   kind;          /* ZcRcClusterKind */
    uint8_t   raked_is_left; /* For RAKE: 1 if left child was raked, 0 if right child */
    uint8_t   pad[2];
    int64_t   val;           /* Valid for point clusters (LEAF, BIN_POINT, APPLY) */
    ZcCtxRing ctx;           /* Valid for path clusters (RAKE, COMPRESS) */
} ZcRcClusterNode;

typedef enum ZcRcActiveKind {
    ZC_RC_ACT_NONE     = 0u,
    ZC_RC_ACT_POINT    = 1u,
    ZC_RC_ACT_PATH     = 2u,
    ZC_RC_ACT_INTERNAL = 3u
} ZcRcActiveKind;

/* Caller-provided build scratch cell (zero malloc!). Capacity needed: 3 * n_nodes + 4. */
typedef struct ZcRcBuildScratch {
    uint32_t parent;
    uint32_t left;
    uint32_t right;
    uint32_t orig_node;
    uint8_t  kind;
    uint8_t  pad[3];
} ZcRcBuildScratch;

typedef struct ZcRcTree {
    ZcRcBaseNode    *base_nodes;   /* [n_nodes] caller-provided */
    ZcRcClusterNode *rc_nodes;     /* [rc_cap >= 3 * n_nodes + 4] caller-provided */
    uint32_t        *base_to_rc;   /* [n_nodes] maps original node -> its primary RC node */
    uint32_t         n_nodes;
    uint32_t         base_root;
    uint32_t         rc_len;
    uint32_t         rc_cap;
    uint32_t         rc_root;
    uint32_t         rc_height;
    uint32_t         build_rounds;
} ZcRcTree;

static inline uint32_t zc_rc_required_rc_cap(uint32_t n_nodes) {
    if (n_nodes > (UINT32_MAX - 4u) / 3u) {
        return 0u;
    }
    return (n_nodes * 3u) + 4u;
}

static inline void zc_rc_recompute_cluster(ZcRcTree *tree, uint32_t cid) {
    ZcRcClusterNode *nd = &tree->rc_nodes[cid];
    if (nd->kind == (uint8_t)ZC_RC_CLUSTER_LEAF) {
        nd->val = tree->base_nodes[nd->orig_node].leaf_val;
    } else if (nd->kind == (uint8_t)ZC_RC_CLUSTER_BIN_POINT) {
        int64_t lv = tree->rc_nodes[nd->child_a].val;
        int64_t rv = tree->rc_nodes[nd->child_b].val;
        ZcRingOp op = (ZcRingOp)tree->base_nodes[nd->orig_node].op;
        nd->val = zc_ctx_ring_eval_op(op, lv, rv);
    } else if (nd->kind == (uint8_t)ZC_RC_CLUSTER_RAKE) {
        int64_t raked_v = tree->rc_nodes[nd->child_a].val;
        ZcRingOp op = (ZcRingOp)tree->base_nodes[nd->orig_node].op;
        /* If left child was raked, the remaining hole is on the RIGHT (hole_is_left = false). */
        nd->ctx = zc_ctx_ring_from_op(op, raked_v, nd->raked_is_left == 0u);
    } else if (nd->kind == (uint8_t)ZC_RC_CLUSTER_COMPRESS) {
        nd->ctx = zc_ctx_ring_compose(
            tree->rc_nodes[nd->child_a].ctx,
            tree->rc_nodes[nd->child_b].ctx
        );
    } else if (nd->kind == (uint8_t)ZC_RC_CLUSTER_APPLY) {
        nd->val = zc_ctx_ring_apply(
            tree->rc_nodes[nd->child_a].ctx,
            tree->rc_nodes[nd->child_b].val
        );
    }
}

static inline void zc_rc_replace_active_child(
    ZcRcBuildScratch *act,
    uint32_t         *active_root,
    uint32_t          parent_cid,
    uint32_t          old_cid,
    uint32_t          new_cid
) {
    if (parent_cid == ZC_RC_NONE) {
        *active_root = new_cid;
    } else if (act[parent_cid].left == old_cid) {
        act[parent_cid].left = new_cid;
    } else if (act[parent_cid].right == old_cid) {
        act[parent_cid].right = new_cid;
    }
    act[new_cid].parent = parent_cid;
}

/* Build O(log N)-height Dynamic RC-Tree from a fixed-slab binary tree (0 malloc!).
 * Caller supplies:
 *   - base_nodes[n_nodes]
 *   - rc_nodes_buf[rc_cap]        (rc_cap >= 3 * n_nodes + 4)
 *   - base_to_rc_buf[n_nodes]
 *   - scratch_buf[rc_cap]
 *   - active_list_buf[rc_cap]     (temporary uint32_t list for round iteration)
 */
static inline bool zc_rc_tree_build(
    ZcRcTree         *tree,
    ZcRcBaseNode     *base_nodes,
    uint32_t          n_nodes,
    uint32_t          base_root,
    ZcRcClusterNode  *rc_nodes_buf,
    uint32_t          rc_cap,
    uint32_t         *base_to_rc_buf,
    ZcRcBuildScratch *scratch_buf,
    uint32_t         *active_list_buf
) {
    uint32_t req_cap = zc_rc_required_rc_cap(n_nodes);
    if (tree == NULL || base_nodes == NULL || rc_nodes_buf == NULL ||
        base_to_rc_buf == NULL || scratch_buf == NULL || active_list_buf == NULL ||
        n_nodes == 0u || base_root >= n_nodes || req_cap == 0u || rc_cap < req_cap) {
        return false;
    }

    /* Validate binary tree structure & fill parent links. */
    for (uint32_t i = 0u; i < n_nodes; ++i) {
        base_nodes[i].parent = ZC_RC_NONE;
        base_to_rc_buf[i] = ZC_RC_NONE;
    }
    for (uint32_t i = 0u; i < n_nodes; ++i) {
        if (base_nodes[i].is_leaf != 0u) {
            if (base_nodes[i].left != ZC_RC_NONE || base_nodes[i].right != ZC_RC_NONE) {
                return false;
            }
        } else {
            uint32_t l = base_nodes[i].left;
            uint32_t r = base_nodes[i].right;
            if (l >= n_nodes || r >= n_nodes || l == r || base_nodes[i].op > (uint8_t)ZC_RING_OP_MUL) {
                return false;
            }
            if (base_nodes[l].parent != ZC_RC_NONE || base_nodes[r].parent != ZC_RC_NONE) {
                return false;
            }
            base_nodes[l].parent = i;
            base_nodes[r].parent = i;
        }
    }
    if (base_nodes[base_root].parent != ZC_RC_NONE) {
        return false;
    }

    tree->base_nodes   = base_nodes;
    tree->rc_nodes     = rc_nodes_buf;
    tree->base_to_rc   = base_to_rc_buf;
    tree->n_nodes      = n_nodes;
    tree->base_root    = base_root;
    tree->rc_len       = n_nodes;
    tree->rc_cap       = rc_cap;
    tree->rc_root      = ZC_RC_NONE;
    tree->rc_height    = 0u;
    tree->build_rounds = 0u;

    /* Initialize active cluster indices 0..n_nodes-1 corresponding 1:1 to base nodes. */
    uint32_t active_len = 0u;
    for (uint32_t i = 0u; i < n_nodes; ++i) {
        memset(&rc_nodes_buf[i], 0, sizeof(rc_nodes_buf[i]));
        rc_nodes_buf[i].rc_parent = ZC_RC_NONE;
        rc_nodes_buf[i].child_a   = ZC_RC_NONE;
        rc_nodes_buf[i].child_b   = ZC_RC_NONE;
        rc_nodes_buf[i].orig_node = i;
        rc_nodes_buf[i].height    = 0u;
        rc_nodes_buf[i].ctx       = zc_ctx_ring_id();

        scratch_buf[i].parent    = base_nodes[i].parent;
        scratch_buf[i].left      = base_nodes[i].left;
        scratch_buf[i].right     = base_nodes[i].right;
        scratch_buf[i].orig_node = i;

        if (base_nodes[i].is_leaf != 0u) {
            rc_nodes_buf[i].kind = (uint8_t)ZC_RC_CLUSTER_LEAF;
            rc_nodes_buf[i].val  = base_nodes[i].leaf_val;
            base_to_rc_buf[i]    = i;
            scratch_buf[i].kind  = (uint8_t)ZC_RC_ACT_POINT;
        } else {
            scratch_buf[i].kind  = (uint8_t)ZC_RC_ACT_INTERNAL;
        }
        active_list_buf[active_len] = i;
        active_len += 1u;
    }

    uint32_t active_root = base_root;
    uint32_t rounds = 0u;

    /* Round-by-round Rake + Compress contraction until active_root is a single POINT cluster. */
    while (scratch_buf[active_root].kind != (uint8_t)ZC_RC_ACT_POINT) {
        uint32_t round_start_rc = tree->rc_len;
        bool progressed = false;

        /* Phase 1: Parallel Rake on all ACTIVE_INTERNAL nodes whose child(ren) are pre-round POINTs. */
        for (uint32_t idx = 0u; idx < active_len; ++idx) {
            uint32_t u = active_list_buf[idx];
            if (scratch_buf[u].kind != (uint8_t)ZC_RC_ACT_INTERNAL) {
                continue;
            }
            uint32_t l = scratch_buf[u].left;
            uint32_t r = scratch_buf[u].right;
            bool l_pt = (l < round_start_rc) && (scratch_buf[l].kind == (uint8_t)ZC_RC_ACT_POINT);
            bool r_pt = (r < round_start_rc) && (scratch_buf[r].kind == (uint8_t)ZC_RC_ACT_POINT);
            if (!l_pt && !r_pt) {
                continue;
            }
            if (tree->rc_len >= rc_cap) {
                return false;
            }
            uint32_t nid = tree->rc_len;
            tree->rc_len += 1u;
            memset(&rc_nodes_buf[nid], 0, sizeof(rc_nodes_buf[nid]));
            rc_nodes_buf[nid].rc_parent = ZC_RC_NONE;
            rc_nodes_buf[nid].orig_node = scratch_buf[u].orig_node;
            base_to_rc_buf[scratch_buf[u].orig_node] = nid;

            if (l_pt && r_pt) {
                uint32_t hl = rc_nodes_buf[l].height;
                uint32_t hr = rc_nodes_buf[r].height;
                rc_nodes_buf[nid].kind    = (uint8_t)ZC_RC_CLUSTER_BIN_POINT;
                rc_nodes_buf[nid].child_a = l;
                rc_nodes_buf[nid].child_b = r;
                rc_nodes_buf[nid].height  = ((hl > hr) ? hl : hr) + 1u;
                rc_nodes_buf[l].rc_parent = nid;
                rc_nodes_buf[r].rc_parent = nid;
                zc_rc_recompute_cluster(tree, nid);

                scratch_buf[nid].kind      = (uint8_t)ZC_RC_ACT_POINT;
                scratch_buf[nid].left      = ZC_RC_NONE;
                scratch_buf[nid].right     = ZC_RC_NONE;
                scratch_buf[nid].orig_node = scratch_buf[u].orig_node;
                zc_rc_replace_active_child(scratch_buf, &active_root, scratch_buf[u].parent, u, nid);

                scratch_buf[u].kind = (uint8_t)ZC_RC_ACT_NONE;
                scratch_buf[l].kind = (uint8_t)ZC_RC_ACT_NONE;
                scratch_buf[r].kind = (uint8_t)ZC_RC_ACT_NONE;
            } else {
                uint32_t raked = l_pt ? l : r;
                uint32_t other = l_pt ? r : l;
                rc_nodes_buf[nid].kind          = (uint8_t)ZC_RC_CLUSTER_RAKE;
                rc_nodes_buf[nid].child_a       = raked;
                rc_nodes_buf[nid].child_b       = ZC_RC_NONE;
                rc_nodes_buf[nid].raked_is_left = l_pt ? 1u : 0u;
                rc_nodes_buf[nid].height        = rc_nodes_buf[raked].height + 1u;
                rc_nodes_buf[raked].rc_parent   = nid;
                zc_rc_recompute_cluster(tree, nid);

                scratch_buf[nid].kind      = (uint8_t)ZC_RC_ACT_PATH;
                scratch_buf[nid].left      = other;
                scratch_buf[nid].right     = ZC_RC_NONE;
                scratch_buf[nid].orig_node = scratch_buf[u].orig_node;
                zc_rc_replace_active_child(scratch_buf, &active_root, scratch_buf[u].parent, u, nid);
                scratch_buf[other].parent = nid;

                scratch_buf[u].kind     = (uint8_t)ZC_RC_ACT_NONE;
                scratch_buf[raked].kind = (uint8_t)ZC_RC_ACT_NONE;
            }
            progressed = true;
        }

        /* Compact active list to include newly created nodes from Phase 1. */
        uint32_t mid_len = 0u;
        for (uint32_t idx = 0u; idx < active_len; ++idx) {
            uint32_t u = active_list_buf[idx];
            if (scratch_buf[u].kind != (uint8_t)ZC_RC_ACT_NONE) {
                active_list_buf[mid_len] = u;
                mid_len += 1u;
            }
        }
        for (uint32_t nid = round_start_rc; nid < tree->rc_len; ++nid) {
            if (scratch_buf[nid].kind != (uint8_t)ZC_RC_ACT_NONE) {
                active_list_buf[mid_len] = nid;
                mid_len += 1u;
            }
        }
        active_len = mid_len;

        /* Phase 2: Parallel Compress along all maximal chains of ACTIVE_PATH clusters
         *          + Apply trailing PATH cluster to POINT cluster. */
        uint32_t phase2_start_rc = tree->rc_len;
        for (uint32_t idx = 0u; idx < active_len; ++idx) {
            uint32_t h = active_list_buf[idx];
            if (h >= phase2_start_rc || scratch_buf[h].kind != (uint8_t)ZC_RC_ACT_PATH) {
                continue;
            }
            uint32_t par = scratch_buf[h].parent;
            if (par != ZC_RC_NONE && scratch_buf[par].kind == (uint8_t)ZC_RC_ACT_PATH) {
                continue; /* Not a chain head */
            }
            uint32_t cur = h;
            while (cur != ZC_RC_NONE && cur < phase2_start_rc &&
                   scratch_buf[cur].kind == (uint8_t)ZC_RC_ACT_PATH) {
                uint32_t nxt = scratch_buf[cur].left;
                if (nxt == ZC_RC_NONE || nxt >= phase2_start_rc) {
                    break;
                }
                if (scratch_buf[nxt].kind == (uint8_t)ZC_RC_ACT_PATH) {
                    if (tree->rc_len >= rc_cap) {
                        return false;
                    }
                    uint32_t nid = tree->rc_len;
                    tree->rc_len += 1u;
                    uint32_t hc = rc_nodes_buf[cur].height;
                    uint32_t hn = rc_nodes_buf[nxt].height;
                    memset(&rc_nodes_buf[nid], 0, sizeof(rc_nodes_buf[nid]));
                    rc_nodes_buf[nid].rc_parent = ZC_RC_NONE;
                    rc_nodes_buf[nid].kind      = (uint8_t)ZC_RC_CLUSTER_COMPRESS;
                    rc_nodes_buf[nid].child_a   = cur;
                    rc_nodes_buf[nid].child_b   = nxt;
                    rc_nodes_buf[nid].orig_node = ZC_RC_NONE;
                    rc_nodes_buf[nid].height    = ((hc > hn) ? hc : hn) + 1u;
                    rc_nodes_buf[cur].rc_parent = nid;
                    rc_nodes_buf[nxt].rc_parent = nid;
                    zc_rc_recompute_cluster(tree, nid);

                    uint32_t below = scratch_buf[nxt].left;
                    scratch_buf[nid].kind      = (uint8_t)ZC_RC_ACT_PATH;
                    scratch_buf[nid].left      = below;
                    scratch_buf[nid].right     = ZC_RC_NONE;
                    scratch_buf[nid].orig_node = ZC_RC_NONE;
                    zc_rc_replace_active_child(scratch_buf, &active_root, scratch_buf[cur].parent, cur, nid);
                    if (below != ZC_RC_NONE) {
                        scratch_buf[below].parent = nid;
                    }
                    scratch_buf[cur].kind = (uint8_t)ZC_RC_ACT_NONE;
                    scratch_buf[nxt].kind = (uint8_t)ZC_RC_ACT_NONE;
                    progressed = true;
                    cur = below;
                } else if (scratch_buf[nxt].kind == (uint8_t)ZC_RC_ACT_POINT) {
                    if (tree->rc_len >= rc_cap) {
                        return false;
                    }
                    uint32_t nid = tree->rc_len;
                    tree->rc_len += 1u;
                    uint32_t hc = rc_nodes_buf[cur].height;
                    uint32_t hn = rc_nodes_buf[nxt].height;
                    memset(&rc_nodes_buf[nid], 0, sizeof(rc_nodes_buf[nid]));
                    rc_nodes_buf[nid].rc_parent = ZC_RC_NONE;
                    rc_nodes_buf[nid].kind      = (uint8_t)ZC_RC_CLUSTER_APPLY;
                    rc_nodes_buf[nid].child_a   = cur;
                    rc_nodes_buf[nid].child_b   = nxt;
                    rc_nodes_buf[nid].orig_node = ZC_RC_NONE;
                    rc_nodes_buf[nid].height    = ((hc > hn) ? hc : hn) + 1u;
                    rc_nodes_buf[cur].rc_parent = nid;
                    rc_nodes_buf[nxt].rc_parent = nid;
                    zc_rc_recompute_cluster(tree, nid);

                    scratch_buf[nid].kind      = (uint8_t)ZC_RC_ACT_POINT;
                    scratch_buf[nid].left      = ZC_RC_NONE;
                    scratch_buf[nid].right     = ZC_RC_NONE;
                    scratch_buf[nid].orig_node = ZC_RC_NONE;
                    zc_rc_replace_active_child(scratch_buf, &active_root, scratch_buf[cur].parent, cur, nid);

                    scratch_buf[cur].kind = (uint8_t)ZC_RC_ACT_NONE;
                    scratch_buf[nxt].kind = (uint8_t)ZC_RC_ACT_NONE;
                    progressed = true;
                    break;
                } else {
                    break;
                }
            }
        }

        if (!progressed) {
            return false; /* Disconnected or cyclic input */
        }

        /* Compact active list for next round. */
        uint32_t next_len = 0u;
        for (uint32_t idx = 0u; idx < active_len; ++idx) {
            uint32_t u = active_list_buf[idx];
            if (scratch_buf[u].kind != (uint8_t)ZC_RC_ACT_NONE) {
                active_list_buf[next_len] = u;
                next_len += 1u;
            }
        }
        for (uint32_t nid = phase2_start_rc; nid < tree->rc_len; ++nid) {
            if (scratch_buf[nid].kind != (uint8_t)ZC_RC_ACT_NONE) {
                active_list_buf[next_len] = nid;
                next_len += 1u;
            }
        }
        active_len = next_len;
        rounds += 1u;
    }

    tree->rc_root      = active_root;
    tree->rc_height    = rc_nodes_buf[active_root].height;
    tree->build_rounds = rounds;
    return true;
}

static inline int64_t zc_rc_tree_root_value(const ZcRcTree *tree) {
    if (tree == NULL || tree->rc_nodes == NULL || tree->rc_root == ZC_RC_NONE) {
        return 0;
    }
    return tree->rc_nodes[tree->rc_root].val;
}

/* Propagate recomputation strictly up the O(log N)-length RC-Tree path to rc_root. */
static inline uint32_t zc_rc_tree_propagate_up(ZcRcTree *tree, uint32_t start_rc) {
    uint32_t touched = 0u;
    uint32_t cur = start_rc;
    while (cur != ZC_RC_NONE) {
        zc_rc_recompute_cluster(tree, cur);
        touched += 1u;
        cur = tree->rc_nodes[cur].rc_parent;
    }
    return touched;
}

/* O(log N) incremental leaf-value update. */
static inline bool zc_rc_tree_update_leaf(
    ZcRcTree *tree,
    uint32_t  node_idx,
    int64_t   new_val,
    uint32_t *out_touched
) {
    if (tree == NULL || tree->base_nodes == NULL || node_idx >= tree->n_nodes ||
        tree->base_nodes[node_idx].is_leaf == 0u) {
        return false;
    }
    uint32_t rc_id = tree->base_to_rc[node_idx];
    if (rc_id == ZC_RC_NONE) {
        return false;
    }
    tree->base_nodes[node_idx].leaf_val = new_val;
    uint32_t touched = zc_rc_tree_propagate_up(tree, rc_id);
    if (out_touched != NULL) {
        *out_touched = touched;
    }
    return true;
}

/* O(log N) incremental internal-operator update. */
static inline bool zc_rc_tree_update_op(
    ZcRcTree *tree,
    uint32_t  node_idx,
    ZcRingOp  new_op,
    uint32_t *out_touched
) {
    if (tree == NULL || tree->base_nodes == NULL || node_idx >= tree->n_nodes ||
        tree->base_nodes[node_idx].is_leaf != 0u || (uint32_t)new_op > (uint32_t)ZC_RING_OP_MUL) {
        return false;
    }
    uint32_t rc_id = tree->base_to_rc[node_idx];
    if (rc_id == ZC_RC_NONE) {
        return false;
    }
    tree->base_nodes[node_idx].op = (uint8_t)new_op;
    uint32_t touched = zc_rc_tree_propagate_up(tree, rc_id);
    if (out_touched != NULL) {
        *out_touched = touched;
    }
    return true;
}

/* ============================================================================
 * PART D — Guarded Top-s-Level Catalytic TreeEval (s in {1..3})
 * ============================================================================ */

#define ZC_CAT_MAX_TOP_LEVELS 3u

/* ----------------------------------------------------------------------------
 * D1. Exact 2^s Ben-Or-Cleve Bilinear Catalytic Evaluator (mod 2^64)
 *
 * Heap-indexed complete binary tree of height H (root = 1, children = 2*idx, 2*idx+1):
 *   - Internal nodes: indices 1 .. (2^H - 1), ops[idx] in {ADD, SUB, MUL}
 *   - Leaf nodes:     indices 2^H .. (2^(H+1) - 1), leaf_vals[idx - 2^H]
 *
 * Bilinear Identity for MUL at catalytic level:
 *   z += sign * ( (dL + u)*(dR + v) - (dL + u)*dR - dL*(dR + v) + dL*dR )
 *      = sign * ( u * v )
 *
 * Exact 8-step reversible sequence (2 calls to L, 2 calls to R):
 *   1. z += sign * (rL * rR)
 *   2. rL += L()                    [call 1 to L]
 *   3. z -= sign * (rL * rR)
 *   4. rR += R()                    [call 1 to R]
 *   5. z += sign * (rL * rR)
 *   6. rL -= L()                    [call 2 to L -> restores rL == dL!]
 *   7. z -= sign * (rL * rR)        [z == z0 + sign * (u * v)!]
 *   8. rR -= R()                    [call 2 to R -> restores rR == dR!]
 *
 * Leaf evaluation count for all-MUL top-s tree of height H:
 *   EXACTLY 2^s * 2^H (2x at s=1, 4x at s=2, 8x at s=3 — NOT 27x!).
 * ---------------------------------------------------------------------------- */

typedef struct ZcCatTreeStats {
    uint64_t leaf_evals;
    uint64_t internal_evals;
} ZcCatTreeStats;

typedef struct ZcBocTreeView {
    const uint8_t  *ops;       /* [1 .. (1 << height) - 1], ZcRingOp */
    const uint64_t *leaves;    /* [0 .. (1 << height) - 1] */
    uint32_t        height;    /* Total tree height H (<= 20) */
} ZcBocTreeView;

/* Clean iterative/recursive bottom-tier evaluator for subtrees below depth s. */
static inline uint64_t zc_boc_eval_clean_subtree(
    const ZcBocTreeView *tree,
    uint32_t             node_idx,
    uint32_t             rem_height,
    ZcCatTreeStats      *stats
) {
    if (rem_height == 0u) {
        uint32_t leaf_base = 1u << tree->height;
        if (stats != NULL) {
            stats->leaf_evals += 1ULL;
        }
        return tree->leaves[node_idx - leaf_base];
    }
    uint64_t lv = zc_boc_eval_clean_subtree(tree, node_idx * 2u, rem_height - 1u, stats);
    uint64_t rv = zc_boc_eval_clean_subtree(tree, node_idx * 2u + 1u, rem_height - 1u, stats);
    if (stats != NULL) {
        stats->internal_evals += 1ULL;
    }
    uint8_t op = tree->ops[node_idx];
    if (op == (uint8_t)ZC_RING_OP_ADD) {
        return lv + rv;
    }
    if (op == (uint8_t)ZC_RING_OP_SUB) {
        return lv - rv;
    }
    return lv * rv;
}

/* Internal recursive catalytic worker:
 *   *target += (negate ? -1 : +1) * val(node_idx)   (mod 2^64)
 * Uses dirty_regs[2*level] and dirty_regs[2*level + 1] without EVER saving them
 * in clean storage, restoring them 100% bit-exact before returning. */
static inline void zc_boc_cat_accum(
    const ZcBocTreeView *tree,
    uint32_t             node_idx,
    uint32_t             rem_height,
    uint32_t             cat_rem,
    uint64_t            *dirty_regs,
    uint32_t             reg_offset,
    uint64_t            *target,
    bool                 negate,
    ZcCatTreeStats      *stats
) {
    if (cat_rem == 0u || rem_height == 0u) {
        uint64_t v = zc_boc_eval_clean_subtree(tree, node_idx, rem_height, stats);
        if (negate) {
            *target -= v;
        } else {
            *target += v;
        }
        return;
    }

    uint8_t op = tree->ops[node_idx];
    uint32_t left_idx  = node_idx * 2u;
    uint32_t right_idx = node_idx * 2u + 1u;

    if (op == (uint8_t)ZC_RING_OP_ADD) {
        if (stats != NULL) {
            stats->internal_evals += 1ULL;
        }
        zc_boc_cat_accum(tree, left_idx,  rem_height - 1u, cat_rem - 1u, dirty_regs, reg_offset + 2u, target, negate, stats);
        zc_boc_cat_accum(tree, right_idx, rem_height - 1u, cat_rem - 1u, dirty_regs, reg_offset + 2u, target, negate, stats);
        return;
    }
    if (op == (uint8_t)ZC_RING_OP_SUB) {
        if (stats != NULL) {
            stats->internal_evals += 1ULL;
        }
        zc_boc_cat_accum(tree, left_idx,  rem_height - 1u, cat_rem - 1u, dirty_regs, reg_offset + 2u, target, negate,  stats);
        zc_boc_cat_accum(tree, right_idx, rem_height - 1u, cat_rem - 1u, dirty_regs, reg_offset + 2u, target, !negate, stats);
        return;
    }

    /* Exact 8-step Ben-Or-Cleve bilinear catalytic multiplication (2x per child -> 2^s total!). */
    uint64_t *rL = &dirty_regs[reg_offset];
    uint64_t *rR = &dirty_regs[reg_offset + 1u];

    if (stats != NULL) {
        stats->internal_evals += 1ULL;
    }

    /* Step 1: z += sign * (dL * dR) */
    uint64_t p0 = (*rL) * (*rR);
    *target = negate ? (*target - p0) : (*target + p0);

    /* Step 2: rL += u  (call 1 to L) */
    zc_boc_cat_accum(tree, left_idx, rem_height - 1u, cat_rem - 1u, dirty_regs, reg_offset + 2u, rL, false, stats);

    /* Step 3: z -= sign * ((dL + u) * dR) */
    uint64_t p1 = (*rL) * (*rR);
    *target = negate ? (*target + p1) : (*target - p1);

    /* Step 4: rR += v  (call 1 to R) */
    zc_boc_cat_accum(tree, right_idx, rem_height - 1u, cat_rem - 1u, dirty_regs, reg_offset + 2u, rR, false, stats);

    /* Step 5: z += sign * ((dL + u) * (dR + v)) */
    uint64_t p2 = (*rL) * (*rR);
    *target = negate ? (*target - p2) : (*target + p2);

    /* Step 6: rL -= u  (call 2 to L -> restores rL == dL!) */
    zc_boc_cat_accum(tree, left_idx, rem_height - 1u, cat_rem - 1u, dirty_regs, reg_offset + 2u, rL, true, stats);

    /* Step 7: z -= sign * (dL * (dR + v)) -> z == z0 + sign * (u * v)! */
    uint64_t p3 = (*rL) * (*rR);
    *target = negate ? (*target + p3) : (*target - p3);

    /* Step 8: rR -= v  (call 2 to R -> restores rR == dR!) */
    zc_boc_cat_accum(tree, right_idx, rem_height - 1u, cat_rem - 1u, dirty_regs, reg_offset + 2u, rR, true, stats);
}

/* Guarded Top-s-Level Ben-Or-Cleve Catalytic Evaluator (`s in {1..3}`).
 * Enforces:
 *   - 1 <= top_s <= ZC_CAT_MAX_TOP_LEVELS (3) and top_s <= tree->height <= 20
 *   - dirty_reg_count >= 2 * top_s
 *   - Strict non-aliasing between `dirty_regs[0..2*top_s)` and `out_val`
 * Restores 100% of `dirty_regs[0..2*top_s)` bit-exact! */
static inline bool zc_cat_eval_boc_u64(
    const ZcBocTreeView *tree,
    uint32_t             top_s,
    uint64_t            *dirty_regs,
    size_t               dirty_reg_count,
    uint64_t            *out_val,
    ZcCatTreeStats      *out_stats
) {
    if (tree == NULL || tree->ops == NULL || tree->leaves == NULL ||
        dirty_regs == NULL || out_val == NULL) {
        return false;
    }
    if (top_s == 0u || top_s > ZC_CAT_MAX_TOP_LEVELS || tree->height < top_s || tree->height > 20u) {
        return false;
    }
    size_t need = (size_t)top_s * 2u;
    if (dirty_reg_count < need) {
        return false;
    }
    /* Lock 3: strict non-aliasing check between out_val and dirty_regs[0..need). */
    uintptr_t d_lo = (uintptr_t)dirty_regs;
    uintptr_t d_hi = (uintptr_t)(dirty_regs + need);
    uintptr_t o_lo = (uintptr_t)out_val;
    uintptr_t o_hi = (uintptr_t)(out_val + 1u);
    if (o_lo < d_hi && d_lo < o_hi) {
        return false;
    }

    ZcCatTreeStats st;
    st.leaf_evals = 0ULL;
    st.internal_evals = 0ULL;

    uint64_t acc = 0ULL;
    zc_boc_cat_accum(tree, 1u, tree->height, top_s, dirty_regs, 0u, &acc, false, &st);

    *out_val = acc;
    if (out_stats != NULL) {
        *out_stats = st;
    }
    return true;
}

/* ----------------------------------------------------------------------------
 * D2. Exact Cook-Mertz Degree-D Interpolation over BabyBear (p = 2013265921)
 *
 * BabyBear prime: p = 15 * 2^27 + 1 = 2013265921 (< 2^31, 0 __int128 needed!).
 *
 * For a complete D-ary product tree (D in {2..8}, D >= 3 beats 2^(D*s)):
 *   Each internal node computes prod_{j=0}^{D-1} child_j (mod p).
 *   At each catalytic level, given D dirty registers r[0..D-1] holding d[0..D-1]:
 *     P(t) = prod_{j=0}^{D-1} (d[j] + t * u[j])  (mod p),  deg(P) = D.
 *     Leading coeff [t^D] P(t) = prod_{j=0}^{D-1} u[j] = sum_{t=0}^{D} lambda_t * P(t) (mod p),
 *     where lambda_t = (-1)^(D - t) / (t! * (D - t)!) (mod p).
 *   Evaluation steps:
 *     - t = 0: accumulate lambda_0 * prod(r[0..D-1])          (0 child calls)
 *     - t = 1..D: add +1 * child_j to r[j], accumulate        (D calls per child)
 *     - restore: add (-D mod p) * child_j to r[j]             (1 call per child)
 *   Total calls per child per catalytic level = EXACTLY (D + 1)!
 *   Total leaf evaluations = (D + 1)^s * N_leaves!
 *   Dirty cells r[0..D-1] restored 100% bit-exact (mod p) when d[j] < p!
 *   (Note: arbitrary uint32_t dirty words are stored as `q = d / p` untouched +
 *    residue `d % p` restored verbatim? Even cleaner: store dirty BabyBear field
 *    elements in [0, p-1], or operate in Z/pZ on BabyBear dirty buffers!)
 * ---------------------------------------------------------------------------- */

#define ZC_BABYBEAR_P     2013265921u
#define ZC_CM_MAX_DEGREE  8u

static inline uint32_t zc_bb_add(uint32_t a, uint32_t b) {
    uint32_t s = a + b;
    return (s >= ZC_BABYBEAR_P) ? (s - ZC_BABYBEAR_P) : s;
}

static inline uint32_t zc_bb_sub(uint32_t a, uint32_t b) {
    return (a >= b) ? (a - b) : (a + (ZC_BABYBEAR_P - b));
}

static inline uint32_t zc_bb_mul(uint32_t a, uint32_t b) {
    return (uint32_t)(((uint64_t)a * (uint64_t)b) % (uint64_t)ZC_BABYBEAR_P);
}

static inline uint32_t zc_bb_pow(uint32_t base, uint32_t exp) {
    uint32_t res = 1u;
    uint32_t cur = base % ZC_BABYBEAR_P;
    uint32_t e = exp;
    while (e > 0u) {
        if ((e & 1u) != 0u) {
            res = zc_bb_mul(res, cur);
        }
        cur = zc_bb_mul(cur, cur);
        e >>= 1u;
    }
    return res;
}

static inline uint32_t zc_bb_inv(uint32_t a) {
    /* BabyBear p is prime: a^(p-2) mod p is the exact multiplicative inverse. */
    return zc_bb_pow(a, ZC_BABYBEAR_P - 2u);
}

/* Compute exact Lagrange leading-coefficient weights lambda[0..degree] in BabyBear:
 *   lambda[t] = (-1)^(degree - t) * (t! * (degree - t)!)^(-1) mod p. */
static inline void zc_cm_lagrange_weights(uint32_t degree, uint32_t lambda_out[ZC_CM_MAX_DEGREE + 1u]) {
    uint32_t fact[ZC_CM_MAX_DEGREE + 1u];
    if (lambda_out == NULL || degree > ZC_CM_MAX_DEGREE) {
        return;
    }
    fact[0] = 1u;
    for (uint32_t i = 1u; i <= degree; ++i) {
        fact[i] = zc_bb_mul(fact[i - 1u], i);
    }
    for (uint32_t t = 0u; t <= degree; ++t) {
        uint32_t denom = zc_bb_mul(fact[t], fact[degree - t]);
        uint32_t inv_d = zc_bb_inv(denom);
        if (((degree - t) & 1u) != 0u) {
            lambda_out[t] = (inv_d == 0u) ? 0u : (ZC_BABYBEAR_P - inv_d);
        } else {
            lambda_out[t] = inv_d;
        }
    }
}

/* Complete D-ary product tree of height H over BabyBear (leaves[0 .. D^H - 1]). */
typedef struct ZcCmTreeView {
    const uint32_t *leaves;   /* All values in [0, ZC_BABYBEAR_P - 1] */
    uint32_t        degree;   /* D in {2 .. ZC_CM_MAX_DEGREE} */
    uint32_t        height;   /* H >= top_s */
    uint32_t        n_leaves; /* Exact D^H */
} ZcCmTreeView;

/* Clean bottom-tier D-ary product evaluator over BabyBear. */
static inline uint32_t zc_cm_eval_clean_subtree(
    const ZcCmTreeView *tree,
    uint32_t            leaf_start,
    uint32_t            subtree_leaves,
    uint32_t            rem_height,
    ZcCatTreeStats     *stats
) {
    if (rem_height == 0u) {
        if (stats != NULL) {
            stats->leaf_evals += 1ULL;
        }
        return tree->leaves[leaf_start] % ZC_BABYBEAR_P;
    }
    uint32_t child_leaves = subtree_leaves / tree->degree;
    uint32_t prod = 1u;
    for (uint32_t j = 0u; j < tree->degree; ++j) {
        uint32_t cv = zc_cm_eval_clean_subtree(
            tree,
            leaf_start + (j * child_leaves),
            child_leaves,
            rem_height - 1u,
            stats
        );
        prod = zc_bb_mul(prod, cv);
    }
    if (stats != NULL) {
        stats->internal_evals += 1ULL;
    }
    return prod;
}

/* Internal recursive Cook-Mertz catalytic worker over BabyBear:
 *   *target = (*target + scale * val(subtree)) mod p
 * Uses dirty_regs[reg_offset .. reg_offset + D - 1] (all < p) and restores them 100% bit-exact! */
static inline void zc_cm_cat_accum(
    const ZcCmTreeView *tree,
    uint32_t            leaf_start,
    uint32_t            subtree_leaves,
    uint32_t            rem_height,
    uint32_t            cat_rem,
    const uint32_t      lambda[ZC_CM_MAX_DEGREE + 1u],
    uint32_t           *dirty_regs,
    uint32_t            reg_offset,
    uint32_t           *target,
    uint32_t            scale,
    ZcCatTreeStats     *stats
) {
    if (cat_rem == 0u || rem_height == 0u) {
        uint32_t v = zc_cm_eval_clean_subtree(tree, leaf_start, subtree_leaves, rem_height, stats);
        *target = zc_bb_add(*target, zc_bb_mul(scale, v));
        return;
    }

    uint32_t d = tree->degree;
    uint32_t child_leaves = subtree_leaves / d;
    uint32_t *regs = &dirty_regs[reg_offset];

    if (stats != NULL) {
        stats->internal_evals += 1ULL;
    }

    /* t = 0: P(0) = prod(d_j) with 0 child calls. */
    uint32_t p0 = 1u;
    for (uint32_t j = 0u; j < d; ++j) {
        p0 = zc_bb_mul(p0, regs[j]);
    }
    uint32_t w0 = zc_bb_mul(scale, lambda[0]);
    *target = zc_bb_add(*target, zc_bb_mul(w0, p0));

    /* t = 1 .. D: step each dirty register r[j] += u[j] (1 call per child per t) and accumulate. */
    for (uint32_t t = 1u; t <= d; ++t) {
        for (uint32_t j = 0u; j < d; ++j) {
            zc_cm_cat_accum(
                tree,
                leaf_start + (j * child_leaves),
                child_leaves,
                rem_height - 1u,
                cat_rem - 1u,
                lambda,
                dirty_regs,
                reg_offset + d,
                &regs[j],
                1u,
                stats
            );
        }
        uint32_t pt = 1u;
        for (uint32_t j = 0u; j < d; ++j) {
            pt = zc_bb_mul(pt, regs[j]);
        }
        uint32_t wt = zc_bb_mul(scale, lambda[t]);
        *target = zc_bb_add(*target, zc_bb_mul(wt, pt));
    }

    /* Restore step: r[j] += (-D mod p) * u[j] -> restores r[j] == d[j] verbatim! (1 call/child) */
    uint32_t neg_d = ZC_BABYBEAR_P - d;
    for (uint32_t j = 0u; j < d; ++j) {
        zc_cm_cat_accum(
            tree,
            leaf_start + (j * child_leaves),
            child_leaves,
            rem_height - 1u,
            cat_rem - 1u,
            lambda,
            dirty_regs,
            reg_offset + d,
            &regs[j],
            neg_d,
            stats
        );
    }
}

/* Guarded Top-s-Level Cook-Mertz Catalytic Evaluator over BabyBear (`s in {1..3}`, `D in {2..8}`).
 * Precondition: dirty_regs[0 .. D*top_s - 1] contain arbitrary BabyBear elements in [0, p - 1].
 * Guarantees:
 *   - 100% bit-exact product modulo p = 2013265921
 *   - 100% bit-exact restoration of every borrowed dirty cell
 *   - Exact leaf evaluation count == (D + 1)^top_s * D^height (beats 2^(D*s) for all D >= 3!). */
static inline bool zc_cat_eval_cook_mertz_bb(
    const ZcCmTreeView *tree,
    uint32_t            top_s,
    uint32_t           *dirty_regs,
    size_t              dirty_reg_count,
    uint32_t           *out_val,
    ZcCatTreeStats     *out_stats
) {
    if (tree == NULL || tree->leaves == NULL || dirty_regs == NULL || out_val == NULL) {
        return false;
    }
    if (tree->degree < 2u || tree->degree > ZC_CM_MAX_DEGREE) {
        return false;
    }
    if (top_s == 0u || top_s > ZC_CAT_MAX_TOP_LEVELS || tree->height < top_s) {
        return false;
    }
    /* Verify n_leaves == degree^height without overflow. */
    uint64_t expected_leaves = 1ULL;
    for (uint32_t k = 0u; k < tree->height; ++k) {
        expected_leaves *= (uint64_t)tree->degree;
        if (expected_leaves > 0x1000000ULL) {
            return false;
        }
    }
    if ((uint64_t)tree->n_leaves != expected_leaves) {
        return false;
    }
    size_t need = (size_t)tree->degree * (size_t)top_s;
    if (dirty_reg_count < need) {
        return false;
    }
    /* Lock 3: strict non-aliasing check between out_val and dirty_regs[0..need). */
    uintptr_t d_lo = (uintptr_t)dirty_regs;
    uintptr_t d_hi = (uintptr_t)(dirty_regs + need);
    uintptr_t o_lo = (uintptr_t)out_val;
    uintptr_t o_hi = (uintptr_t)(out_val + 1u);
    if (o_lo < d_hi && d_lo < o_hi) {
        return false;
    }
    /* All borrowed dirty field registers must be canonical BabyBear elements < p. */
    for (size_t i = 0u; i < need; ++i) {
        if (dirty_regs[i] >= ZC_BABYBEAR_P) {
            return false;
        }
    }

    uint32_t lambda[ZC_CM_MAX_DEGREE + 1u];
    memset(lambda, 0, sizeof(lambda));
    zc_cm_lagrange_weights(tree->degree, lambda);

    ZcCatTreeStats st;
    st.leaf_evals = 0ULL;
    st.internal_evals = 0ULL;

    uint32_t acc = 0u;
    zc_cm_cat_accum(
        tree,
        0u,
        tree->n_leaves,
        tree->height,
        top_s,
        lambda,
        dirty_regs,
        0u,
        &acc,
        1u,
        &st
    );

    *out_val = acc;
    if (out_stats != NULL) {
        *out_stats = st;
    }
    return true;
}

#ifdef __cplusplus
}
#endif

#endif /* ZCVID_TREE_MONOID_H */
