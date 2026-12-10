/*
 * zcvid_trop_lens.h — Wave 6 Pillar 3:
 *   - Part A: 8-Byte Tropical-Clamp CSG Monoid (`ZcTropClamp`), O(1) Absorption
 *             Culling, Localized `smin` Blend-Shell Guard, & Zero-Malloc Flat
 *             Segment Tree (`ZcTropClampSegTree`)
 *   - Part B: 1-Lipschitz Multi-Frame 512-Voxel Brick Chamber Certificates
 *             (`ZcBrickChamberCert`)
 *   - Part C: Ramalingam-Reps `(d_min, winner_id, d_second)` + Static Dirty-Bit
 *             Ring & Priority Queue for Polyhedral Tropical DBSP
 *   - Part D: Unified Change-Action & Parametric Lens Runtime (`ZcLensStep`)
 *             with Zero-Malloc Treeverse Binomial Adjoint Checkpointing
 *
 * Strict Portability & Zero-Allocation Guarantees (ISO C11 Header-Only):
 *   - ZERO malloc / calloc / realloc / free / <stdlib.h> / <math.h>
 *   - ZERO POSIX-only headers (Linux GCC/Clang, macOS ARM64, Windows MSVC/MinGW)
 *   - ZERO __int128, ZERO 0b binary literals, ZERO GNU typeof, ZERO VLAs
 *   - Strict-aliasing safe, -Wstack-usage=65536 safe
 *   - Zero warnings under:
 *       -std=c11 -O3 -Wall -Wextra -Werror -Wpedantic -Wvla -Wshadow
 *       -Wstrict-prototypes -Wconversion -Wsign-conversion -UNDEBUG
 *
 * Mathematical model checked in `lean4/ZcvidChangeLensCert.lean` (18 theorems);
 * C11 implementation verified by tests & sanitizers.
 */

#ifndef ZCVID_TROP_LENS_H
#define ZCVID_TROP_LENS_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <string.h>

#ifdef __cplusplus
extern "C" {
#endif

/* ============================================================================
 * 0. Exact Fixed-Point Constants & Deterministic Zero-<math.h> Helpers
 * ============================================================================ */

/* Symmetric bounded infinities: 2^30 - 1 = 1073741823.
 * Strictly symmetric (-ZC_TROP_INF == ZC_TROP_NEG_INF) so negation never
 * overflows int32_t, and ZC_TROP_INF - ZC_TROP_NEG_INF fits in int32_t. */
#define ZC_TROP_INF            ((int32_t)1073741823)
#define ZC_TROP_NEG_INF        ((int32_t)(-1073741823))

#define ZC_TROP_Q16_SHIFT      16
#define ZC_TROP_Q16_ONE        ((int32_t)65536)

#define ZC_TROP_BRICK_DIM      8u
#define ZC_TROP_BRICK_VOXELS   512u
#define ZC_TROP_INVALID_ID     0xFFFFFFFFu
#define ZC_TROP_TERM_EXTERNAL  0xFFFFFFFFu
#define ZC_TROP_POLY_MAX_DIM   4u
#define ZC_TROP_LENS_MAX_BR    4u

#define ZC_TROP_OK             0
#define ZC_TROP_ERR_ARG        (-1)
#define ZC_TROP_ERR_CAP        (-2)
#define ZC_TROP_ERR_BOUNDS     (-3)

static inline int32_t zc_trop_min_i32(int32_t a, int32_t b) {
    return (a <= b) ? a : b;
}

static inline int32_t zc_trop_max_i32(int32_t a, int32_t b) {
    return (a >= b) ? a : b;
}

static inline int64_t zc_trop_min_i64(int64_t a, int64_t b) {
    return (a <= b) ? a : b;
}

static inline int64_t zc_trop_max_i64(int64_t a, int64_t b) {
    return (a >= b) ? a : b;
}

static inline int64_t zc_trop_abs_i64(int64_t v) {
    if (v == INT64_MIN) {
        return INT64_MAX;
    }
    return (v < 0) ? -v : v;
}

static inline uint64_t zc_trop_uabs_i64(int64_t v) {
    return (v < 0) ? (UINT64_C(0) - (uint64_t)v) : (uint64_t)v;
}

static inline uint64_t zc_trop_sat_add_u64(uint64_t a, uint64_t b) {
    return (a > UINT64_MAX - b) ? UINT64_MAX : (a + b);
}

static inline int32_t zc_trop_sat_i32(int64_t v) {
    if (v > (int64_t)ZC_TROP_INF) {
        return ZC_TROP_INF;
    }
    if (v < (int64_t)ZC_TROP_NEG_INF) {
        return ZC_TROP_NEG_INF;
    }
    return (int32_t)v;
}

/* Exact floor(sqrt(n)) for uint64_t (zero <math.h>, zero floating point). */
static inline uint64_t zc_trop_isqrt64(uint64_t n) {
    uint64_t res = 0u;
    uint64_t bit = UINT64_C(1) << 62u;
    while (bit > n) {
        bit >>= 2u;
    }
    while (bit != 0u) {
        if (n >= res + bit) {
            n -= res + bit;
            res = (res >> 1u) + bit;
        } else {
            res >>= 1u;
        }
        bit >>= 2u;
    }
    return res;
}

/* Exact ceil(sqrt(n)) for uint64_t (never overflows since floor(sqrt(n)) < 2^32). */
static inline uint64_t zc_trop_isqrt64_ceil(uint64_t n) {
    uint64_t r = zc_trop_isqrt64(n);
    return (r * r < n) ? (r + 1u) : r;
}

static inline uint32_t zc_trop_next_pow2_u32(uint32_t n) {
    uint32_t p = 1u;
    if (n == 0u) {
        return 1u;
    }
    if (n > 0x40000000u) {
        return 0u;
    }
    while (p < n) {
        p <<= 1u;
    }
    return p;
}

/* ============================================================================
 * PART A: 8-Byte Tropical-Clamp CSG Monoid, Blend-Shell Guard & Segment Tree
 * ============================================================================ */

typedef struct ZcTropClamp {
    int32_t alpha;
    int32_t beta;
} ZcTropClamp;

#if defined(__STDC_VERSION__) && (__STDC_VERSION__ >= 201112L)
_Static_assert(sizeof(ZcTropClamp) == 8u, "ZcTropClamp must be exactly 8 bytes");
#endif

typedef enum ZcTropCsgOp {
    ZC_TROP_OP_IDENTITY  = 0,
    ZC_TROP_OP_UNION     = 1, /* min(x, c)  = (-INF, c)    */
    ZC_TROP_OP_INTERSECT = 2, /* max(x, c)  = (c, +INF)    */
    ZC_TROP_OP_SUBTRACT  = 3, /* max(x, -c) = (-c, +INF)   */
    ZC_TROP_OP_CONST     = 4  /* c          = (c, c)       */
} ZcTropCsgOp;

static inline ZcTropClamp zc_trop_clamp_identity(void) {
    ZcTropClamp t;
    t.alpha = ZC_TROP_NEG_INF;
    t.beta  = ZC_TROP_INF;
    return t;
}

static inline ZcTropClamp zc_trop_clamp_make(int32_t alpha, int32_t beta) {
    ZcTropClamp t;
    int32_t a = zc_trop_sat_i32((int64_t)alpha);
    int32_t b = zc_trop_sat_i32((int64_t)beta);
    if (a > b) {
        b = a;
    }
    t.alpha = a;
    t.beta  = b;
    return t;
}

static inline ZcTropClamp zc_trop_clamp_union(int32_t c) {
    ZcTropClamp t;
    t.alpha = ZC_TROP_NEG_INF;
    t.beta  = zc_trop_sat_i32((int64_t)c);
    return t;
}

static inline ZcTropClamp zc_trop_clamp_intersect(int32_t c) {
    ZcTropClamp t;
    t.alpha = zc_trop_sat_i32((int64_t)c);
    t.beta  = ZC_TROP_INF;
    return t;
}

static inline ZcTropClamp zc_trop_clamp_subtract(int32_t c) {
    ZcTropClamp t;
    int32_t cs = zc_trop_sat_i32((int64_t)c);
    t.alpha = -cs;
    t.beta  = ZC_TROP_INF;
    return t;
}

static inline ZcTropClamp zc_trop_clamp_const(int32_t c) {
    ZcTropClamp t;
    int32_t cs = zc_trop_sat_i32((int64_t)c);
    t.alpha = cs;
    t.beta  = cs;
    return t;
}

static inline ZcTropClamp zc_trop_clamp_from_op(ZcTropCsgOp op, int32_t c) {
    switch (op) {
        case ZC_TROP_OP_UNION:     return zc_trop_clamp_union(c);
        case ZC_TROP_OP_INTERSECT: return zc_trop_clamp_intersect(c);
        case ZC_TROP_OP_SUBTRACT:  return zc_trop_clamp_subtract(c);
        case ZC_TROP_OP_CONST:     return zc_trop_clamp_const(c);
        case ZC_TROP_OP_IDENTITY:
        default:                   return zc_trop_clamp_identity();
    }
}

static inline bool zc_trop_clamp_is_valid(ZcTropClamp t) {
    return (t.alpha >= ZC_TROP_NEG_INF) &&
           (t.alpha <= t.beta) &&
           (t.beta <= ZC_TROP_INF);
}

static inline bool zc_trop_clamp_is_absorbed(ZcTropClamp t) {
    return t.alpha == t.beta;
}

static inline bool zc_trop_clamp_eq(ZcTropClamp a, ZcTropClamp b) {
    return (a.alpha == b.alpha) && (a.beta == b.beta);
}

/* Exact evaluation: T_{alpha,beta}(x) = min(max(x, alpha), beta). */
static inline int32_t zc_trop_clamp_eval(ZcTropClamp t, int32_t x) {
    return zc_trop_min_i32(zc_trop_max_i32(x, t.alpha), t.beta);
}

/* Exact associative composition t2 o t1 (apply t1 first, then t2).
 * Lean Theorem 1-3 & 7: (t2 o t1) = (t2(a1), t2(b1)), with O(1) left-zero
 * absorption when t2.alpha == t2.beta. */
static inline ZcTropClamp zc_trop_clamp_comp(ZcTropClamp t2, ZcTropClamp t1) {
    if (t2.alpha == t2.beta) {
        return t2;
    }
    ZcTropClamp out;
    out.alpha = zc_trop_clamp_eval(t2, t1.alpha);
    out.beta  = zc_trop_clamp_eval(t2, t1.beta);
    return out;
}

/* Localized quadratic smooth-min (`smin`) blend-shell guard (Lean Theorem 8):
 *   |a - b| >= k  ==>  smin(a, b, k) == min(a, b) EXACTLY! */
static inline bool zc_trop_smin_outside_shell(int32_t a, int32_t b, int32_t k) {
    if (k <= 0) {
        return true;
    }
    return zc_trop_abs_i64((int64_t)a - (int64_t)b) >= (int64_t)k;
}

static inline int32_t zc_trop_smin_i32(int32_t a, int32_t b, int32_t k) {
    int32_t m = zc_trop_min_i32(a, b);
    if (k <= 0) {
        return m;
    }
    int64_t d = zc_trop_abs_i64((int64_t)a - (int64_t)b);
    if (d >= (int64_t)k) {
        return m;
    }
    int64_t h = (int64_t)k - d;
    int64_t pen = (h * h) / (4 * (int64_t)k);
    return zc_trop_sat_i32((int64_t)m - pen);
}

/* Reference naive sequential replay of CSG edits (oracle). */
static inline int32_t zc_trop_eval_naive_seq(
    const ZcTropCsgOp *ops,
    const int32_t     *vals,
    uint32_t           count,
    int32_t            x0
) {
    int32_t acc = zc_trop_sat_i32((int64_t)x0);
    for (uint32_t i = 0u; i < count; ++i) {
        int32_t c = zc_trop_sat_i32((int64_t)vals[i]);
        switch (ops[i]) {
            case ZC_TROP_OP_UNION:
                acc = zc_trop_min_i32(acc, c);
                break;
            case ZC_TROP_OP_INTERSECT:
                acc = zc_trop_max_i32(acc, c);
                break;
            case ZC_TROP_OP_SUBTRACT:
                acc = zc_trop_max_i32(acc, -c);
                break;
            case ZC_TROP_OP_CONST:
                acc = c;
                break;
            case ZC_TROP_OP_IDENTITY:
            default:
                break;
        }
    }
    return acc;
}

/* Right-to-left suffix evaluation with O(1) absorption culling:
 * stops immediately as soon as suffix transform collapses to alpha == beta! */
static inline int32_t zc_trop_eval_suffix_cull(
    const ZcTropClamp *edits,
    uint32_t           count,
    int32_t            x0,
    uint32_t          *out_evaluated,
    uint32_t          *out_skipped
) {
    ZcTropClamp acc = zc_trop_clamp_identity();
    uint32_t evaluated = 0u;
    for (uint32_t rev = count; rev > 0u; --rev) {
        uint32_t idx = rev - 1u;
        acc = zc_trop_clamp_comp(acc, edits[idx]);
        evaluated++;
        if (zc_trop_clamp_is_absorbed(acc)) {
            break;
        }
    }
    if (out_evaluated != NULL) {
        *out_evaluated = evaluated;
    }
    if (out_skipped != NULL) {
        *out_skipped = count - evaluated;
    }
    return zc_trop_clamp_eval(acc, zc_trop_sat_i32((int64_t)x0));
}

/* Zero-Malloc Flat Iterative Segment Tree over K non-commutative CSG edits.
 * Internal node p stores comp(nodes[2*p + 1], nodes[2*p]) (right after left). */
typedef struct ZcTropClampSegTree {
    ZcTropClamp *nodes;                  /* Caller buffer of >= 2 * cap entries */
    uint32_t     cap;                    /* Power-of-2 leaf capacity */
    uint32_t     count;                  /* Active edit count K <= cap */
    uint64_t     updates_total;
    uint64_t     absorption_early_exits;
    uint64_t     unchanged_early_exits;
    uint64_t     nodes_recomputed;
} ZcTropClampSegTree;

static inline uint32_t zc_trop_segtree_required_nodes(uint32_t count) {
    return 2u * zc_trop_next_pow2_u32(count);
}

static inline int zc_trop_segtree_init(
    ZcTropClampSegTree *st,
    ZcTropClamp        *nodes_buf,
    uint32_t            nodes_cap,
    uint32_t            count
) {
    if (st == NULL || nodes_buf == NULL) {
        return ZC_TROP_ERR_ARG;
    }
    if (count > 0x40000000u) {
        return ZC_TROP_ERR_CAP;
    }
    uint32_t cap = zc_trop_next_pow2_u32(count);
    if (cap == 0u || nodes_cap < 2u * cap) {
        return ZC_TROP_ERR_CAP;
    }
    st->nodes                  = nodes_buf;
    st->cap                    = cap;
    st->count                  = count;
    st->updates_total          = 0u;
    st->absorption_early_exits = 0u;
    st->unchanged_early_exits  = 0u;
    st->nodes_recomputed       = 0u;

    ZcTropClamp id = zc_trop_clamp_identity();
    for (uint32_t i = 0u; i < 2u * cap; ++i) {
        st->nodes[i] = id;
    }
    return ZC_TROP_OK;
}

static inline int zc_trop_segtree_build(
    ZcTropClampSegTree *st,
    const ZcTropClamp  *leaves,
    uint32_t            count
) {
    if (st == NULL || (count > 0u && leaves == NULL)) {
        return ZC_TROP_ERR_ARG;
    }
    if (count > st->cap) {
        return ZC_TROP_ERR_BOUNDS;
    }
    st->count = count;
    ZcTropClamp id = zc_trop_clamp_identity();
    for (uint32_t i = 0u; i < count; ++i) {
        st->nodes[st->cap + i] = leaves[i];
    }
    for (uint32_t i = count; i < st->cap; ++i) {
        st->nodes[st->cap + i] = id;
    }
    for (uint32_t p = st->cap - 1u; p >= 1u; --p) {
        st->nodes[p] = zc_trop_clamp_comp(
            st->nodes[(p << 1u) | 1u],
            st->nodes[p << 1u]
        );
    }
    return ZC_TROP_OK;
}

/* O(log K) single-edit update (supports move / op-change / delete / re-insert)
 * with exact O(1) absorption & unchanged-node early climb termination. */
static inline int zc_trop_segtree_update(
    ZcTropClampSegTree *st,
    uint32_t            idx,
    ZcTropClamp         new_val
) {
    if (st == NULL || idx >= st->count) {
        return ZC_TROP_ERR_BOUNDS;
    }
    st->updates_total++;
    uint32_t p = st->cap + idx;
    if (zc_trop_clamp_eq(st->nodes[p], new_val)) {
        st->unchanged_early_exits++;
        return ZC_TROP_OK;
    }
    st->nodes[p] = new_val;
    while (p > 1u) {
        uint32_t parent = p >> 1u;
        uint32_t left_i = parent << 1u;
        uint32_t right_i = left_i | 1u;
        /* If we came from the LEFT child and the RIGHT sibling is absorbed,
         * comp(right, left) == right regardless of left -> early exit! */
        if (p == left_i && zc_trop_clamp_is_absorbed(st->nodes[right_i])) {
            st->absorption_early_exits++;
            break;
        }
        ZcTropClamp combined = zc_trop_clamp_comp(st->nodes[right_i], st->nodes[left_i]);
        st->nodes_recomputed++;
        if (zc_trop_clamp_eq(combined, st->nodes[parent])) {
            st->unchanged_early_exits++;
            break;
        }
        st->nodes[parent] = combined;
        p = parent;
    }
    return ZC_TROP_OK;
}

static inline int zc_trop_segtree_delete(ZcTropClampSegTree *st, uint32_t idx) {
    return zc_trop_segtree_update(st, idx, zc_trop_clamp_identity());
}

static inline ZcTropClamp zc_trop_segtree_root(const ZcTropClampSegTree *st) {
    if (st == NULL || st->nodes == NULL || st->cap == 0u) {
        return zc_trop_clamp_identity();
    }
    return st->nodes[1u];
}

static inline int32_t zc_trop_segtree_eval_root(const ZcTropClampSegTree *st, int32_t x0) {
    if (st == NULL || st->nodes == NULL || st->cap == 0u) {
        return zc_trop_sat_i32((int64_t)x0);
    }
    return zc_trop_clamp_eval(st->nodes[1u], zc_trop_sat_i32((int64_t)x0));
}

/* Exact O(log K) non-commutative range composition T_{r-1} o ... o T_l
 * with right-to-left absorption short-circuit. */
static inline ZcTropClamp zc_trop_segtree_query_range(
    const ZcTropClampSegTree *st,
    uint32_t                  l,
    uint32_t                  r,
    bool                     *out_absorbed_early
) {
    if (out_absorbed_early != NULL) {
        *out_absorbed_early = false;
    }
    if (st == NULL || l >= r || l >= st->count) {
        return zc_trop_clamp_identity();
    }
    if (r > st->count) {
        r = st->count;
    }
    uint32_t li = l + st->cap;
    uint32_t ri = r + st->cap;
    ZcTropClamp acc_left  = zc_trop_clamp_identity();
    ZcTropClamp acc_right = zc_trop_clamp_identity();

    while (li < ri) {
        if ((ri & 1u) != 0u) {
            --ri;
            acc_right = zc_trop_clamp_comp(acc_right, st->nodes[ri]);
            if (zc_trop_clamp_is_absorbed(acc_right)) {
                if (out_absorbed_early != NULL) {
                    *out_absorbed_early = true;
                }
                return acc_right;
            }
        }
        if ((li & 1u) != 0u) {
            acc_left = zc_trop_clamp_comp(st->nodes[li], acc_left);
            ++li;
        }
        li >>= 1u;
        ri >>= 1u;
    }
    return zc_trop_clamp_comp(acc_right, acc_left);
}

/* Hybrid exact-monoid + localized smin evaluator over a sequence of edits:
 * uses exact 8-byte ZcTropClamp everywhere outside the blend shell (|acc-d| >= k),
 * falling back to quadratic smin ONLY inside the blend shell. */
typedef struct ZcTropHybridEdit {
    ZcTropCsgOp op;
    int32_t     dist;
    int32_t     smooth_k; /* > 0 enables localized smin for UNION */
} ZcTropHybridEdit;

static inline int32_t zc_trop_eval_hybrid_smin(
    const ZcTropHybridEdit *edits,
    uint32_t                count,
    int32_t                 x0,
    uint32_t               *out_monoid_hits,
    uint32_t               *out_blend_shell_hits
) {
    int32_t acc = zc_trop_sat_i32((int64_t)x0);
    uint32_t monoid_hits = 0u;
    uint32_t shell_hits  = 0u;
    for (uint32_t i = 0u; i < count; ++i) {
        if (edits[i].op == ZC_TROP_OP_UNION && edits[i].smooth_k > 0) {
            if (zc_trop_smin_outside_shell(acc, edits[i].dist, edits[i].smooth_k)) {
                ZcTropClamp t = zc_trop_clamp_union(edits[i].dist);
                acc = zc_trop_clamp_eval(t, acc);
                monoid_hits++;
            } else {
                acc = zc_trop_smin_i32(acc, edits[i].dist, edits[i].smooth_k);
                shell_hits++;
            }
        } else {
            ZcTropClamp t = zc_trop_clamp_from_op(edits[i].op, edits[i].dist);
            acc = zc_trop_clamp_eval(t, acc);
            monoid_hits++;
        }
    }
    if (out_monoid_hits != NULL) {
        *out_monoid_hits = monoid_hits;
    }
    if (out_blend_shell_hits != NULL) {
        *out_blend_shell_hits = shell_hits;
    }
    return acc;
}

/* ============================================================================
 * PART B: 1-Lipschitz Multi-Frame 512-Voxel Brick Chamber Certificates
 * ============================================================================ */

typedef enum ZcTropPrimKind {
    ZC_TROP_PRIM_SPHERE = 0,
    ZC_TROP_PRIM_BOX    = 1,
    ZC_TROP_PRIM_PLANE  = 2
} ZcTropPrimKind;

typedef struct ZcTropPrim {
    ZcTropPrimKind kind;
    int32_t        px;     /* Center / origin X (Q16) */
    int32_t        py;     /* Center / origin Y (Q16) */
    int32_t        pz;     /* Center / origin Z (Q16) */
    int32_t        hx;     /* Box half-extent X or Plane unit normal X (Q16) */
    int32_t        hy;     /* Box half-extent Y or Plane unit normal Y (Q16) */
    int32_t        hz;     /* Box half-extent Z or Plane unit normal Z (Q16) */
    int32_t        radius; /* Sphere radius (Q16) */
} ZcTropPrim;

/* Exact Q16 integer 1-Lipschitz primitive SDF (<= 1 LSB discretization from
 * floor(isqrt64), absorbed cleanly into r_brick and motion bounds). */
static inline int32_t zc_trop_prim_eval_q16(
    const ZcTropPrim *p,
    int32_t           x,
    int32_t           y,
    int32_t           z
) {
    if (p == NULL) {
        return ZC_TROP_INF;
    }
    int64_t dx = (int64_t)x - (int64_t)p->px;
    int64_t dy = (int64_t)y - (int64_t)p->py;
    int64_t dz = (int64_t)z - (int64_t)p->pz;

    if (p->kind == ZC_TROP_PRIM_SPHERE) {
        uint64_t ax = zc_trop_uabs_i64(dx);
        uint64_t ay = zc_trop_uabs_i64(dy);
        uint64_t az = zc_trop_uabs_i64(dz);
        uint64_t sq = zc_trop_sat_add_u64(zc_trop_sat_add_u64(ax * ax, ay * ay), az * az);
        int64_t dist = (int64_t)zc_trop_isqrt64(sq) - (int64_t)p->radius;
        return zc_trop_sat_i32(dist);
    }
    if (p->kind == ZC_TROP_PRIM_BOX) {
        int64_t qx = zc_trop_abs_i64(dx) - (int64_t)p->hx;
        int64_t qy = zc_trop_abs_i64(dy) - (int64_t)p->hy;
        int64_t qz = zc_trop_abs_i64(dz) - (int64_t)p->hz;
        uint64_t ox = (qx > 0) ? (uint64_t)qx : UINT64_C(0);
        uint64_t oy = (qy > 0) ? (uint64_t)qy : UINT64_C(0);
        uint64_t oz = (qz > 0) ? (uint64_t)qz : UINT64_C(0);
        uint64_t sx = (ox > UINT64_C(0xFFFFFFFF)) ? UINT64_MAX : (ox * ox);
        uint64_t sy = (oy > UINT64_C(0xFFFFFFFF)) ? UINT64_MAX : (oy * oy);
        uint64_t sz = (oz > UINT64_C(0xFFFFFFFF)) ? UINT64_MAX : (oz * oz);
        uint64_t out_sq = zc_trop_sat_add_u64(zc_trop_sat_add_u64(sx, sy), sz);
        int64_t out_d = (int64_t)zc_trop_isqrt64(out_sq);
        int64_t in_d  = zc_trop_min_i64(zc_trop_max_i64(qx, zc_trop_max_i64(qy, qz)), 0);
        return zc_trop_sat_i32(out_d + in_d);
    }
    /* ZC_TROP_PRIM_PLANE: normal (hx, hy, hz) with ||n||_2 <= 65536 (Q16). */
    int64_t dot = (int64_t)p->hx * dx + (int64_t)p->hy * dy + (int64_t)p->hz * dz;
    /* Exact arithmetic division toward zero (<= 1 LSB from real dot / 65536). */
    int64_t d = dot / (int64_t)ZC_TROP_Q16_ONE;
    return zc_trop_sat_i32(d);
}

/* Exact brick half-diagonal upper bound covering all 512 voxel centers in an
 * 8x8x8 brick with spacing `voxel_step` (Q16), including +1 LSB for isqrt64. */
static inline int32_t zc_chamber_r_brick_q16(int32_t voxel_step) {
    uint64_t step = (voxel_step > 0) ? (uint64_t)voxel_step : UINT64_C(0);
    uint64_t max_axis = (UINT64_C(7) * step + UINT64_C(1)) / UINT64_C(2);
    uint64_t sq = (max_axis > UINT64_C(0xFFFFFFFF)) ? UINT64_MAX : (max_axis * max_axis);
    uint64_t sq3 = (sq > UINT64_MAX / UINT64_C(3)) ? UINT64_MAX : (UINT64_C(3) * sq);
    int64_t r = (int64_t)zc_trop_isqrt64_ceil(sq3) + 1;
    return zc_trop_sat_i32(r);
}

/* Exact motion displacement upper bound for moving a primitive by (dx, dy, dz)
 * (Q16), including +1 LSB discretization safety when nonzero. */
static inline int32_t zc_chamber_motion_step_q16(int32_t dx, int32_t dy, int32_t dz) {
    if (dx == 0 && dy == 0 && dz == 0) {
        return 0;
    }
    uint64_t ax = zc_trop_uabs_i64((int64_t)dx);
    uint64_t ay = zc_trop_uabs_i64((int64_t)dy);
    uint64_t az = zc_trop_uabs_i64((int64_t)dz);
    uint64_t sq = zc_trop_sat_add_u64(zc_trop_sat_add_u64(ax * ax, ay * ay), az * az);
    int64_t m = (int64_t)zc_trop_isqrt64_ceil(sq) + 1;
    return zc_trop_sat_i32(m);
}

typedef struct ZcBrickChamberCert {
    int32_t  center_x;
    int32_t  center_y;
    int32_t  center_z;
    int32_t  r_brick;      /* Half-diagonal bound (Q16) */
    uint32_t winner_id;    /* Certified unique winner across all 512 voxels */
    uint32_t runner_up_id; /* Runner-up primitive at build time */
    int32_t  d_min_center; /* d_{w*}(c) at cert build */
    int32_t  d_sec_center; /* d_second(c) at cert build */
    int32_t  slack_center; /* d_sec_center - d_min_center (>= 0) */
    int32_t  smooth_k;     /* Blend radius k >= 0 (Q16) */
    int32_t  cum_motion;   /* Cumulative max primitive motion since build */
    uint32_t valid;        /* 1 if certified, 0 if expired/uncertified */
    uint32_t cert_epoch;   /* Frame/epoch when built */
    uint32_t prim_count;   /* K at build time */
} ZcBrickChamberCert;

typedef struct ZcBrickChamberStats {
    uint64_t bricks_certified;
    uint64_t bricks_fallback;
    uint64_t prim_evals_done;
    uint64_t prim_evals_skipped;
} ZcBrickChamberStats;

/* Lean Theorem 10 & 11 condition:
 *   slack_center > 2 * r_brick + 2 * cum_motion + smooth_k */
static inline bool zc_chamber_cert_is_valid(const ZcBrickChamberCert *cert) {
    if (cert == NULL || cert->valid == 0u || cert->prim_count == 0u) {
        return false;
    }
    int64_t margin = 2 * (int64_t)cert->r_brick +
                     2 * (int64_t)cert->cum_motion +
                     (int64_t)cert->smooth_k;
    return (int64_t)cert->slack_center > margin;
}

static inline int32_t zc_chamber_cert_remaining_motion(const ZcBrickChamberCert *cert) {
    if (!zc_chamber_cert_is_valid(cert)) {
        return 0;
    }
    int64_t excess = (int64_t)cert->slack_center -
                     2 * (int64_t)cert->r_brick -
                     (int64_t)cert->smooth_k -
                     2 * (int64_t)cert->cum_motion - 1;
    if (excess <= 0) {
        return 0;
    }
    return zc_trop_sat_i32(excess / 2);
}

static inline int zc_chamber_cert_build(
    ZcBrickChamberCert *cert,
    int32_t             cx,
    int32_t             cy,
    int32_t             cz,
    int32_t             r_brick,
    int32_t             smooth_k,
    const ZcTropPrim   *prims,
    uint32_t            prim_count,
    uint32_t            epoch
) {
    if (cert == NULL || prims == NULL || prim_count == 0u || r_brick < 0 || smooth_k < 0) {
        return ZC_TROP_ERR_ARG;
    }
    int32_t d_min = ZC_TROP_INF;
    int32_t d_sec = ZC_TROP_INF;
    uint32_t w_id = ZC_TROP_INVALID_ID;
    uint32_t s_id = ZC_TROP_INVALID_ID;

    for (uint32_t k = 0u; k < prim_count; ++k) {
        int32_t d = zc_trop_prim_eval_q16(&prims[k], cx, cy, cz);
        if (d < d_min) {
            d_sec = d_min;
            s_id  = w_id;
            d_min = d;
            w_id  = k;
        } else if (d < d_sec) {
            d_sec = d;
            s_id  = k;
        }
    }

    int64_t slack = (prim_count == 1u)
        ? (int64_t)ZC_TROP_INF
        : ((int64_t)d_sec - (int64_t)d_min);

    cert->center_x     = cx;
    cert->center_y     = cy;
    cert->center_z     = cz;
    cert->r_brick      = r_brick;
    cert->winner_id    = w_id;
    cert->runner_up_id = s_id;
    cert->d_min_center = d_min;
    cert->d_sec_center = d_sec;
    cert->slack_center = zc_trop_sat_i32(slack);
    cert->smooth_k     = smooth_k;
    cert->cum_motion   = 0;
    cert->cert_epoch   = epoch;
    cert->prim_count   = prim_count;
    cert->valid        = 1u;
    cert->valid        = zc_chamber_cert_is_valid(cert) ? 1u : 0u;
    return ZC_TROP_OK;
}

/* Advance certificate across a frame with maximum single-primitive displacement
 * `max_motion_step` (Q16). Returns true if certificate remains valid (0 rescans!). */
static inline bool zc_chamber_cert_advance_frame(
    ZcBrickChamberCert *cert,
    int32_t             max_motion_step
) {
    if (cert == NULL || cert->valid == 0u) {
        return false;
    }
    int64_t step = (max_motion_step > 0) ? (int64_t)max_motion_step : 0;
    cert->cum_motion = zc_trop_sat_i32((int64_t)cert->cum_motion + step);
    if (!zc_chamber_cert_is_valid(cert)) {
        cert->valid = 0u;
        return false;
    }
    return true;
}

static inline int32_t zc_chamber_voxel_coord(
    int32_t  center_axis,
    uint32_t idx_0_7,
    int32_t  voxel_step
) {
    int64_t offset_half = (int64_t)((int32_t)(2u * idx_0_7) - 7);
    int64_t delta = (offset_half * (int64_t)voxel_step) / 2;
    return zc_trop_sat_i32((int64_t)center_axis + delta);
}

/* Evaluate all 512 voxels (8x8x8) of a brick:
 *   - Certified fast-path: evaluates ONLY prims[cert->winner_id] (512 evals,
 *     skipping 512 * (K - 1) primitive evaluations!)
 *   - Fallback path: evaluates all K primitives with exact min / smin. */
static inline int zc_chamber_eval_brick_512(
    const ZcBrickChamberCert *cert,
    const ZcTropPrim         *prims,
    uint32_t                  prim_count,
    int32_t                   voxel_step,
    int32_t                   out_voxels[ZC_TROP_BRICK_VOXELS],
    ZcBrickChamberStats      *stats
) {
    if (cert == NULL || prims == NULL || prim_count == 0u || out_voxels == NULL) {
        return ZC_TROP_ERR_ARG;
    }
    if (zc_chamber_cert_is_valid(cert) && cert->winner_id < prim_count) {
        const ZcTropPrim *win = &prims[cert->winner_id];
        uint32_t v = 0u;
        for (uint32_t iz = 0u; iz < ZC_TROP_BRICK_DIM; ++iz) {
            int32_t vz = zc_chamber_voxel_coord(cert->center_z, iz, voxel_step);
            for (uint32_t iy = 0u; iy < ZC_TROP_BRICK_DIM; ++iy) {
                int32_t vy = zc_chamber_voxel_coord(cert->center_y, iy, voxel_step);
                for (uint32_t ix = 0u; ix < ZC_TROP_BRICK_DIM; ++ix) {
                    int32_t vx = zc_chamber_voxel_coord(cert->center_x, ix, voxel_step);
                    out_voxels[v++] = zc_trop_prim_eval_q16(win, vx, vy, vz);
                }
            }
        }
        if (stats != NULL) {
            stats->bricks_certified++;
            stats->prim_evals_done    += (uint64_t)ZC_TROP_BRICK_VOXELS;
            stats->prim_evals_skipped += (uint64_t)ZC_TROP_BRICK_VOXELS * (uint64_t)(prim_count - 1u);
        }
        return ZC_TROP_OK;
    }

    uint32_t v = 0u;
    for (uint32_t iz = 0u; iz < ZC_TROP_BRICK_DIM; ++iz) {
        int32_t vz = zc_chamber_voxel_coord(cert->center_z, iz, voxel_step);
        for (uint32_t iy = 0u; iy < ZC_TROP_BRICK_DIM; ++iy) {
            int32_t vy = zc_chamber_voxel_coord(cert->center_y, iy, voxel_step);
            for (uint32_t ix = 0u; ix < ZC_TROP_BRICK_DIM; ++ix) {
                int32_t vx = zc_chamber_voxel_coord(cert->center_x, ix, voxel_step);
                int32_t acc = zc_trop_prim_eval_q16(&prims[0u], vx, vy, vz);
                for (uint32_t k = 1u; k < prim_count; ++k) {
                    int32_t d = zc_trop_prim_eval_q16(&prims[k], vx, vy, vz);
                    acc = (cert->smooth_k > 0)
                        ? zc_trop_smin_i32(acc, d, cert->smooth_k)
                        : zc_trop_min_i32(acc, d);
                }
                out_voxels[v++] = acc;
            }
        }
    }
    if (stats != NULL) {
        stats->bricks_fallback++;
        stats->prim_evals_done += (uint64_t)ZC_TROP_BRICK_VOXELS * (uint64_t)prim_count;
    }
    return ZC_TROP_OK;
}

/* Exhaustive 512-voxel x K-primitive reference oracle (for zero-FP verification). */
static inline int zc_chamber_eval_brick_512_bruteforce(
    int32_t           cx,
    int32_t           cy,
    int32_t           cz,
    int32_t           voxel_step,
    int32_t           smooth_k,
    const ZcTropPrim *prims,
    uint32_t          prim_count,
    int32_t           out_voxels[ZC_TROP_BRICK_VOXELS]
) {
    if (prims == NULL || prim_count == 0u || out_voxels == NULL) {
        return ZC_TROP_ERR_ARG;
    }
    uint32_t v = 0u;
    for (uint32_t iz = 0u; iz < ZC_TROP_BRICK_DIM; ++iz) {
        int32_t vz = zc_chamber_voxel_coord(cz, iz, voxel_step);
        for (uint32_t iy = 0u; iy < ZC_TROP_BRICK_DIM; ++iy) {
            int32_t vy = zc_chamber_voxel_coord(cy, iy, voxel_step);
            for (uint32_t ix = 0u; ix < ZC_TROP_BRICK_DIM; ++ix) {
                int32_t vx = zc_chamber_voxel_coord(cx, ix, voxel_step);
                int32_t acc = zc_trop_prim_eval_q16(&prims[0u], vx, vy, vz);
                for (uint32_t k = 1u; k < prim_count; ++k) {
                    int32_t d = zc_trop_prim_eval_q16(&prims[k], vx, vy, vz);
                    acc = (smooth_k > 0)
                        ? zc_trop_smin_i32(acc, d, smooth_k)
                        : zc_trop_min_i32(acc, d);
                }
                out_voxels[v++] = acc;
            }
        }
    }
    return ZC_TROP_OK;
}

/* ============================================================================
 * PART C: Ramalingam-Reps (d_min, winner_id, d_second) + Static Dirty-Bit Ring
 *         for Polyhedral Tropical DBSP
 * ============================================================================ */

/* Zero-Malloc Static Dirty-Bit Ring Queue (O(1) deduplicated push/pop). */
typedef struct ZcDirtyBitRing {
    uint32_t *queue;      /* Caller-provided ring buffer of size cap (power of 2) */
    uint64_t *dirty_bits; /* Caller-provided bitset of >= (max_nodes + 63) / 64 words */
    uint32_t  cap;        /* Power-of-2 ring capacity >= max_nodes */
    uint32_t  cap_mask;   /* cap - 1 */
    uint32_t  head;
    uint32_t  tail;
    uint32_t  count;
    uint32_t  max_nodes;
} ZcDirtyBitRing;

static inline uint32_t zc_dirty_bitset_words(uint32_t max_nodes) {
    if (max_nodes == 0u) {
        return 0u;
    }
    return ((max_nodes - 1u) >> 6u) + 1u;
}

static inline int zc_dirty_ring_init(
    ZcDirtyBitRing *ring,
    uint32_t       *queue_buf,
    uint32_t        queue_cap,
    uint64_t       *dirty_bits,
    uint32_t        max_nodes
) {
    if (ring == NULL || queue_buf == NULL || dirty_bits == NULL || max_nodes == 0u) {
        return ZC_TROP_ERR_ARG;
    }
    if (queue_cap < 2u || (queue_cap & (queue_cap - 1u)) != 0u || queue_cap < max_nodes) {
        return ZC_TROP_ERR_CAP;
    }
    ring->queue      = queue_buf;
    ring->dirty_bits = dirty_bits;
    ring->cap        = queue_cap;
    ring->cap_mask   = queue_cap - 1u;
    ring->head       = 0u;
    ring->tail       = 0u;
    ring->count      = 0u;
    ring->max_nodes  = max_nodes;
    uint32_t words = zc_dirty_bitset_words(max_nodes);
    for (uint32_t w = 0u; w < words; ++w) {
        ring->dirty_bits[w] = 0u;
    }
    return ZC_TROP_OK;
}

static inline bool zc_dirty_ring_is_dirty(const ZcDirtyBitRing *ring, uint32_t node_id) {
    if (ring == NULL || ring->dirty_bits == NULL || node_id >= ring->max_nodes) {
        return false;
    }
    uint64_t mask = UINT64_C(1) << (node_id & 63u);
    return (ring->dirty_bits[node_id >> 6u] & mask) != 0u;
}

static inline bool zc_dirty_ring_push(ZcDirtyBitRing *ring, uint32_t node_id) {
    if (ring == NULL || ring->queue == NULL || ring->dirty_bits == NULL ||
        node_id >= ring->max_nodes || ring->count >= ring->cap) {
        return false;
    }
    uint32_t word = node_id >> 6u;
    uint64_t mask = UINT64_C(1) << (node_id & 63u);
    if ((ring->dirty_bits[word] & mask) != 0u) {
        return false; /* Already queued (deduplicated in O(1)) */
    }
    ring->dirty_bits[word] |= mask;
    ring->queue[ring->tail] = node_id;
    ring->tail = (ring->tail + 1u) & ring->cap_mask;
    ring->count++;
    return true;
}

static inline bool zc_dirty_ring_pop(ZcDirtyBitRing *ring, uint32_t *out_node_id) {
    if (ring == NULL || ring->queue == NULL || ring->dirty_bits == NULL || ring->count == 0u) {
        return false;
    }
    uint32_t id = ring->queue[ring->head];
    ring->head = (ring->head + 1u) & ring->cap_mask;
    ring->count--;
    uint32_t word = id >> 6u;
    uint64_t mask = UINT64_C(1) << (id & 63u);
    ring->dirty_bits[word] &= ~mask;
    if (out_node_id != NULL) {
        *out_node_id = id;
    }
    return true;
}

/* Zero-Malloc Static Dirty-Bit Min-Heap (O(|AFF| log |AFF|) priority order
 * keyed by topological rank so every affected DAG node fires at most once). */
typedef struct ZcDirtyMinHeap {
    uint32_t *heap_nodes; /* Caller-provided array of size >= max_nodes */
    uint32_t *heap_keys;  /* Caller-provided array of size >= max_nodes */
    uint64_t *dirty_bits; /* Caller-provided bitset of >= (max_nodes + 63) / 64 words */
    uint32_t  size;
    uint32_t  max_nodes;
} ZcDirtyMinHeap;

static inline int zc_dirty_heap_init(
    ZcDirtyMinHeap *h,
    uint32_t       *heap_nodes,
    uint32_t       *heap_keys,
    uint64_t       *dirty_bits,
    uint32_t        max_nodes
) {
    if (h == NULL || heap_nodes == NULL || heap_keys == NULL ||
        dirty_bits == NULL || max_nodes == 0u) {
        return ZC_TROP_ERR_ARG;
    }
    h->heap_nodes = heap_nodes;
    h->heap_keys  = heap_keys;
    h->dirty_bits = dirty_bits;
    h->size       = 0u;
    h->max_nodes  = max_nodes;
    uint32_t words = zc_dirty_bitset_words(max_nodes);
    for (uint32_t w = 0u; w < words; ++w) {
        h->dirty_bits[w] = 0u;
    }
    return ZC_TROP_OK;
}

static inline bool zc_dirty_heap_push(ZcDirtyMinHeap *h, uint32_t node_id, uint32_t key) {
    if (h == NULL || h->heap_nodes == NULL || h->heap_keys == NULL || h->dirty_bits == NULL ||
        node_id >= h->max_nodes || h->size >= h->max_nodes) {
        return false;
    }
    uint32_t word = node_id >> 6u;
    uint64_t mask = UINT64_C(1) << (node_id & 63u);
    if ((h->dirty_bits[word] & mask) != 0u) {
        return false;
    }
    h->dirty_bits[word] |= mask;
    uint32_t i = h->size++;
    h->heap_nodes[i] = node_id;
    h->heap_keys[i]  = key;
    while (i > 0u) {
        uint32_t p = (i - 1u) >> 1u;
        if (h->heap_keys[p] <= h->heap_keys[i]) {
            break;
        }
        uint32_t tn = h->heap_nodes[p];
        uint32_t tk = h->heap_keys[p];
        h->heap_nodes[p] = h->heap_nodes[i];
        h->heap_keys[p]  = h->heap_keys[i];
        h->heap_nodes[i] = tn;
        h->heap_keys[i]  = tk;
        i = p;
    }
    return true;
}

static inline bool zc_dirty_heap_pop(ZcDirtyMinHeap *h, uint32_t *out_node_id) {
    if (h == NULL || h->heap_nodes == NULL || h->heap_keys == NULL || h->dirty_bits == NULL ||
        h->size == 0u) {
        return false;
    }
    uint32_t top_id = h->heap_nodes[0u];
    uint32_t word = top_id >> 6u;
    uint64_t mask = UINT64_C(1) << (top_id & 63u);
    h->dirty_bits[word] &= ~mask;

    h->size--;
    if (h->size > 0u) {
        h->heap_nodes[0u] = h->heap_nodes[h->size];
        h->heap_keys[0u]  = h->heap_keys[h->size];
        uint32_t i = 0u;
        for (;;) {
            uint32_t l = (i << 1u) + 1u;
            uint32_t r = l + 1u;
            uint32_t sm = i;
            if (l < h->size && h->heap_keys[l] < h->heap_keys[sm]) {
                sm = l;
            }
            if (r < h->size && h->heap_keys[r] < h->heap_keys[sm]) {
                sm = r;
            }
            if (sm == i) {
                break;
            }
            uint32_t tn = h->heap_nodes[i];
            uint32_t tk = h->heap_keys[i];
            h->heap_nodes[i]  = h->heap_nodes[sm];
            h->heap_keys[i]   = h->heap_keys[sm];
            h->heap_nodes[sm] = tn;
            h->heap_keys[sm]  = tk;
            i = sm;
        }
    }
    if (out_node_id != NULL) {
        *out_node_id = top_id;
    }
    return true;
}

/* Polyhedral / Bellman Tropical DBSP Node & Term structures. */
typedef struct ZcTropDbspTerm {
    uint32_t src_node;                  /* Upstream node ID or ZC_TROP_TERM_EXTERNAL */
    int32_t  bias;                      /* Constant b_k or Bellman edge weight w_e */
    int32_t  coeff[ZC_TROP_POLY_MAX_DIM]; /* Affine coeffs a_k for external x[0..3] */
    int32_t  cached_val;                /* Current evaluated term value */
} ZcTropDbspTerm;

typedef struct ZcTropDbspOutEdge {
    uint32_t dst_node;
    uint32_t dst_local_term;
} ZcTropDbspOutEdge;

typedef struct ZcTropRrNode {
    int32_t  d_min;
    int32_t  d_second;
    uint32_t winner_id;
    uint32_t second_id;
    uint32_t term_offset;
    uint32_t term_count;
    uint32_t out_offset;
    uint32_t out_count;
    uint32_t topo_rank;
} ZcTropRrNode;

static inline void zc_rr_node_recompute_full(
    ZcTropRrNode         *node,
    const ZcTropDbspTerm *all_terms
) {
    int32_t  best1 = ZC_TROP_INF;
    int32_t  best2 = ZC_TROP_INF;
    uint32_t id1   = ZC_TROP_INVALID_ID;
    uint32_t id2   = ZC_TROP_INVALID_ID;

    for (uint32_t k = 0u; k < node->term_count; ++k) {
        int32_t v = all_terms[node->term_offset + k].cached_val;
        if (v < best1) {
            best2 = best1;
            id2   = id1;
            best1 = v;
            id1   = k;
        } else if (v < best2) {
            best2 = v;
            id2   = k;
        }
    }
    node->d_min     = best1;
    node->winner_id = id1;
    node->d_second  = best2;
    node->second_id = id2;
}

static inline void zc_rr_node_refresh_second_only(
    ZcTropRrNode         *node,
    const ZcTropDbspTerm *all_terms
) {
    int32_t  best2 = ZC_TROP_INF;
    uint32_t id2   = ZC_TROP_INVALID_ID;
    for (uint32_t k = 0u; k < node->term_count; ++k) {
        if (k == node->winner_id) {
            continue;
        }
        int32_t v = all_terms[node->term_offset + k].cached_val;
        if (v < best2) {
            best2 = v;
            id2   = k;
        }
    }
    node->d_second  = best2;
    node->second_id = id2;
}

/* Ramalingam-Reps O(1) fast-path single-term update (Lean Theorems 13-15):
 *   - Non-winner update (k != winner_id): O(1) exact update of d_min!
 *   - Winner update with new_val <= d_second: O(1) exact update (0 rescans)!
 *   - Winner retraction past d_second: localized rescan of node's terms ONLY!
 * Returns true iff node->d_min changed. */
static inline bool zc_rr_node_update_term(
    ZcTropRrNode   *node,
    ZcTropDbspTerm *all_terms,
    uint32_t        local_k,
    int32_t         new_val,
    bool           *out_used_rescan
) {
    if (out_used_rescan != NULL) {
        *out_used_rescan = false;
    }
    int32_t old_min = node->d_min;
    all_terms[node->term_offset + local_k].cached_val = new_val;

    if (local_k == node->winner_id) {
        if (new_val <= node->d_second) {
            /* Lean Theorem 15: winner decreases OR stays <= d_second -> O(1)! */
            node->d_min = new_val;
            return (node->d_min != old_min);
        }
        /* Winner retracted strictly past d_second -> localized rescan. */
        zc_rr_node_recompute_full(node, all_terms);
        if (out_used_rescan != NULL) {
            *out_used_rescan = true;
        }
        return (node->d_min != old_min);
    }

    /* Non-winner term updated (local_k != node->winner_id). */
    if (new_val < node->d_min) {
        /* Lean Theorem 14: new_val strictly beats d_min -> O(1) promotion! */
        node->d_second  = node->d_min;
        node->second_id = node->winner_id;
        node->d_min     = new_val;
        node->winner_id = local_k;
        return true;
    }

    /* Lean Theorem 13: new_val >= d_min -> d_min and winner_id UNCHANGED! */
    if (local_k == node->second_id) {
        if (new_val <= node->d_second) {
            node->d_second = new_val;
        } else {
            /* Maintain tight runner-up bound for future winner retractions. */
            zc_rr_node_refresh_second_only(node, all_terms);
            if (out_used_rescan != NULL) {
                *out_used_rescan = true;
            }
        }
    } else if (new_val < node->d_second) {
        node->d_second  = new_val;
        node->second_id = local_k;
    }
    return false;
}

typedef struct ZcTropDbspGraph {
    ZcTropRrNode      *nodes;
    ZcTropDbspTerm    *terms;
    ZcTropDbspOutEdge *out_edges;
    uint32_t           num_nodes;
    uint32_t           num_terms;
    uint32_t           num_out_edges;
    int32_t            x_vec[ZC_TROP_POLY_MAX_DIM];
    ZcDirtyBitRing    *ring;      /* Optional static dirty-bit ring */
    ZcDirtyMinHeap    *heap;      /* Optional static dirty-bit priority queue */
    uint64_t           fast_path_updates;
    uint64_t           rescan_updates;
    uint64_t           nodes_propagated;
    uint64_t           edges_relaxed;
} ZcTropDbspGraph;

static inline int32_t zc_trop_dbsp_eval_term(
    const ZcTropDbspGraph *g,
    const ZcTropDbspTerm  *t
) {
    if (t->src_node == ZC_TROP_TERM_EXTERNAL) {
        int64_t acc = (int64_t)t->bias;
        for (uint32_t d = 0u; d < ZC_TROP_POLY_MAX_DIM; ++d) {
            acc += (int64_t)t->coeff[d] * (int64_t)g->x_vec[d];
        }
        return zc_trop_sat_i32(acc);
    }
    int64_t src_v = (int64_t)g->nodes[t->src_node].d_min;
    return zc_trop_sat_i32(src_v + (int64_t)t->bias);
}

/* Full topological evaluation from scratch (assuming nodes are ordered by
 * non-decreasing topo_rank, or call after initializing graph). */
static inline void zc_trop_dbsp_eval_full(ZcTropDbspGraph *g) {
    for (uint32_t u = 0u; u < g->num_nodes; ++u) {
        ZcTropRrNode *nd = &g->nodes[u];
        for (uint32_t k = 0u; k < nd->term_count; ++k) {
            ZcTropDbspTerm *tm = &g->terms[nd->term_offset + k];
            tm->cached_val = zc_trop_dbsp_eval_term(g, tm);
        }
        zc_rr_node_recompute_full(nd, g->terms);
    }
}

static inline void zc_trop_dbsp_enqueue_node(ZcTropDbspGraph *g, uint32_t u) {
    if (g->heap != NULL) {
        (void)zc_dirty_heap_push(g->heap, u, g->nodes[u].topo_rank);
    } else if (g->ring != NULL) {
        (void)zc_dirty_ring_push(g->ring, u);
    }
}

/* Edge-driven Ramalingam-Reps propagation: pops each dirty node u whose d_min
 * changed, relaxes ONLY its outgoing edges (dst, dst_local_term) in O(1) via
 * zc_rr_node_update_term, and enqueues dst ONLY if dst->d_min actually changes.
 * Runs in O(|AFF| log |AFF|) with the static min-heap! */
static inline uint32_t zc_trop_dbsp_propagate(ZcTropDbspGraph *g) {
    if (g == NULL || g->nodes == NULL) {
        return 0u;
    }
    uint32_t processed = 0u;
    uint32_t u = 0u;
    /* Hard iteration cap prevents non-termination if caller introduces a negative cycle. */
    uint64_t max_iters_u64 = (uint64_t)g->num_nodes * ((uint64_t)g->num_nodes + UINT64_C(1));
    if (max_iters_u64 < UINT64_C(64)) {
        max_iters_u64 = UINT64_C(64);
    }
    uint32_t max_iters = (max_iters_u64 > (uint64_t)UINT32_MAX)
        ? UINT32_MAX
        : (uint32_t)max_iters_u64;
    while (processed < max_iters) {
        bool has_next = false;
        if (g->heap != NULL) {
            has_next = zc_dirty_heap_pop(g->heap, &u);
        } else if (g->ring != NULL) {
            has_next = zc_dirty_ring_pop(g->ring, &u);
        }
        if (!has_next) {
            break;
        }
        processed++;
        g->nodes_propagated++;

        const ZcTropRrNode *nd = &g->nodes[u];
        for (uint32_t e = 0u; e < nd->out_count; ++e) {
            uint32_t dst     = g->out_edges[nd->out_offset + e].dst_node;
            uint32_t local_k = g->out_edges[nd->out_offset + e].dst_local_term;
            ZcTropRrNode   *dst_nd = &g->nodes[dst];
            ZcTropDbspTerm *tm     = &g->terms[dst_nd->term_offset + local_k];
            int32_t nv = zc_trop_dbsp_eval_term(g, tm);
            if (nv != tm->cached_val) {
                bool rescanned = false;
                bool changed = zc_rr_node_update_term(dst_nd, g->terms, local_k, nv, &rescanned);
                g->edges_relaxed++;
                if (rescanned) {
                    g->rescan_updates++;
                } else {
                    g->fast_path_updates++;
                }
                if (changed) {
                    zc_trop_dbsp_enqueue_node(g, dst);
                }
            }
        }
    }
    return processed;
}

/* Incremental single-term bias/weight mutation + O(|AFF| log |AFF|) propagation. */
static inline uint32_t zc_trop_dbsp_mutate_term_bias(
    ZcTropDbspGraph *g,
    uint32_t         node_id,
    uint32_t         local_k,
    int32_t          new_bias
) {
    ZcTropRrNode *nd = &g->nodes[node_id];
    ZcTropDbspTerm *tm = &g->terms[nd->term_offset + local_k];
    tm->bias = new_bias;
    int32_t nv = zc_trop_dbsp_eval_term(g, tm);
    if (nv == tm->cached_val) {
        return 0u;
    }
    bool rescanned = false;
    bool changed = zc_rr_node_update_term(nd, g->terms, local_k, nv, &rescanned);
    if (rescanned) {
        g->rescan_updates++;
    } else {
        g->fast_path_updates++;
    }
    if (!changed) {
        return 0u;
    }
    zc_trop_dbsp_enqueue_node(g, node_id);
    return zc_trop_dbsp_propagate(g);
}

/* Incremental polyhedral input feature mutation x_vec[dim] = new_x_val +
 * O(|AFF| log |AFF|) propagation through the tropical DAG. */
static inline uint32_t zc_trop_dbsp_mutate_x(
    ZcTropDbspGraph *g,
    uint32_t         dim,
    int32_t          new_x_val
) {
    if (dim >= ZC_TROP_POLY_MAX_DIM || g->x_vec[dim] == new_x_val) {
        return 0u;
    }
    g->x_vec[dim] = new_x_val;
    for (uint32_t u = 0u; u < g->num_nodes; ++u) {
        ZcTropRrNode *nd = &g->nodes[u];
        bool node_changed = false;
        for (uint32_t k = 0u; k < nd->term_count; ++k) {
            ZcTropDbspTerm *tm = &g->terms[nd->term_offset + k];
            if (tm->src_node == ZC_TROP_TERM_EXTERNAL && tm->coeff[dim] != 0) {
                int32_t nv = zc_trop_dbsp_eval_term(g, tm);
                if (nv != tm->cached_val) {
                    bool rescanned = false;
                    if (zc_rr_node_update_term(nd, g->terms, k, nv, &rescanned)) {
                        node_changed = true;
                    }
                    if (rescanned) {
                        g->rescan_updates++;
                    } else {
                        g->fast_path_updates++;
                    }
                }
            }
        }
        if (node_changed) {
            zc_trop_dbsp_enqueue_node(g, u);
        }
    }
    return zc_trop_dbsp_propagate(g);
}

/* ============================================================================
 * PART D: Unified Change-Action & Parametric Lens Runtime (`ZcLensStep`)
 *         + Zero-Malloc Treeverse Binomial Checkpointing
 * ============================================================================ */

typedef enum ZcLensKind {
    ZC_LENS_IDENTITY = 0, /* y = x */
    ZC_LENS_AFFINE   = 1, /* y = w * x + b */
    ZC_LENS_CLAMP    = 2, /* y = min(max(x, alpha), beta) */
    ZC_LENS_TROP_MIN = 3  /* y = min_{k < br} (a[k] * x + b[k]) */
} ZcLensKind;

typedef struct ZcLensStep {
    ZcLensKind  kind;
    /* Parameters */
    int64_t     w;
    int64_t     b;
    ZcTropClamp clamp;
    uint32_t    branch_count;
    int64_t     br_a[ZC_TROP_LENS_MAX_BR];
    int64_t     br_b[ZC_TROP_LENS_MAX_BR];
    /* Cached primal + Ramalingam-Reps winner state */
    int64_t     last_x;
    int64_t     last_y;
    uint32_t    winner_id;
    int64_t     d_second;
    /* Accumulated reverse adjoints (cotangents) */
    int64_t     grad_w;
    int64_t     grad_b;
    int64_t     grad_alpha;
    int64_t     grad_beta;
    int64_t     grad_br_a[ZC_TROP_LENS_MAX_BR];
    int64_t     grad_br_b[ZC_TROP_LENS_MAX_BR];
} ZcLensStep;

static inline void zc_lens_step_zero_grads(ZcLensStep *st) {
    st->grad_w     = 0;
    st->grad_b     = 0;
    st->grad_alpha = 0;
    st->grad_beta  = 0;
    for (uint32_t k = 0u; k < ZC_TROP_LENS_MAX_BR; ++k) {
        st->grad_br_a[k] = 0;
        st->grad_br_b[k] = 0;
    }
}

static inline ZcLensStep zc_lens_make_identity(void) {
    ZcLensStep st;
    memset(&st, 0, sizeof(st));
    st.kind = ZC_LENS_IDENTITY;
    return st;
}

static inline ZcLensStep zc_lens_make_affine(int64_t w, int64_t b) {
    ZcLensStep st;
    memset(&st, 0, sizeof(st));
    st.kind = ZC_LENS_AFFINE;
    st.w    = w;
    st.b    = b;
    return st;
}

static inline ZcLensStep zc_lens_make_clamp(int32_t alpha, int32_t beta) {
    ZcLensStep st;
    memset(&st, 0, sizeof(st));
    st.kind  = ZC_LENS_CLAMP;
    st.clamp = zc_trop_clamp_make(alpha, beta);
    return st;
}

static inline ZcLensStep zc_lens_make_trop_min(
    const int64_t *a,
    const int64_t *b,
    uint32_t       branch_count
) {
    ZcLensStep st;
    memset(&st, 0, sizeof(st));
    st.kind = ZC_LENS_TROP_MIN;
    if (a == NULL || b == NULL) {
        st.branch_count = 0u;
        return st;
    }
    st.branch_count = (branch_count > ZC_TROP_LENS_MAX_BR) ? ZC_TROP_LENS_MAX_BR : branch_count;
    for (uint32_t k = 0u; k < st.branch_count; ++k) {
        st.br_a[k] = a[k];
        st.br_b[k] = b[k];
    }
    return st;
}

/* Forward primal evaluation (`get`) + caching state for delta & reverse pullback. */
static inline int64_t zc_lens_step_get(ZcLensStep *st, int64_t x) {
    st->last_x = x;
    if (st->kind == ZC_LENS_IDENTITY) {
        st->last_y = x;
        return x;
    }
    if (st->kind == ZC_LENS_AFFINE) {
        st->last_y = st->w * x + st->b;
        return st->last_y;
    }
    if (st->kind == ZC_LENS_CLAMP) {
        int64_t lo = (int64_t)st->clamp.alpha;
        int64_t hi = (int64_t)st->clamp.beta;
        int64_t y  = zc_trop_min_i64(zc_trop_max_i64(x, lo), hi);
        st->last_y = y;
        return y;
    }
    /* ZC_LENS_TROP_MIN */
    int64_t  best1 = INT64_MAX;
    int64_t  best2 = INT64_MAX;
    uint32_t w_id  = 0u;
    for (uint32_t k = 0u; k < st->branch_count; ++k) {
        int64_t v = st->br_a[k] * x + st->br_b[k];
        if (v < best1) {
            best2 = best1;
            best1 = v;
            w_id  = k;
        } else if (v < best2) {
            best2 = v;
        }
    }
    st->winner_id = w_id;
    st->d_second  = best2;
    st->last_y    = best1;
    return best1;
}

/* Exact forward Change-Action / DBSP incremental step:
 * Given current state (st->last_x, st->last_y) and delta (dx, dw, db),
 * mutates parameters by (dw, db), updates primal cache, and returns exact
 * output change `dy` satisfying `old_y + dy == new_y` (Lean Theorem 16). */
static inline int64_t zc_lens_step_delta(
    ZcLensStep *st,
    int64_t     dx,
    int64_t     dw,
    int64_t     db
) {
    int64_t old_x = st->last_x;
    int64_t old_y = st->last_y;
    int64_t new_x = old_x + dx;

    if (st->kind == ZC_LENS_IDENTITY) {
        st->last_x = new_x;
        st->last_y = new_x;
        return dx;
    }
    if (st->kind == ZC_LENS_AFFINE) {
        /* Exact Leibniz bilinear delta:
         * dy = w * dx + dw * old_x + dw * dx + db. */
        int64_t dy = st->w * dx + dw * old_x + dw * dx + db;
        st->w += dw;
        st->b += db;
        st->last_x = new_x;
        st->last_y = old_y + dy;
        return dy;
    }
    if (st->kind == ZC_LENS_CLAMP) {
        st->clamp = zc_trop_clamp_make(
            zc_trop_sat_i32((int64_t)st->clamp.alpha + dw),
            zc_trop_sat_i32((int64_t)st->clamp.beta  + db)
        );
        int64_t new_y = zc_lens_step_get(st, new_x);
        return new_y - old_y;
    }
    /* ZC_LENS_TROP_MIN: apply (dw, db) to active winner branch (winner_id). */
    if (st->branch_count > 0u) {
        uint32_t active = (st->winner_id < st->branch_count) ? st->winner_id : 0u;
        st->br_a[active] += dw;
        st->br_b[active] += db;
    }
    int64_t new_y = zc_lens_step_get(st, new_x);
    return new_y - old_y;
}

/* Reverse-mode adjoint pullback (`put`, Lean Theorems 17 & 18):
 * Accumulates parameter adjoints into `st->grad_*` and returns input adjoint `gx`. */
static inline int64_t zc_lens_step_pullback(ZcLensStep *st, int64_t gy) {
    if (st->kind == ZC_LENS_IDENTITY) {
        return gy;
    }
    if (st->kind == ZC_LENS_AFFINE) {
        st->grad_w += gy * st->last_x;
        st->grad_b += gy;
        return gy * st->w;
    }
    if (st->kind == ZC_LENS_CLAMP) {
        int64_t lo = (int64_t)st->clamp.alpha;
        int64_t hi = (int64_t)st->clamp.beta;
        if (st->last_x <= lo) {
            st->grad_alpha += gy;
            return 0;
        }
        if (st->last_x >= hi) {
            st->grad_beta += gy;
            return 0;
        }
        return gy;
    }
    /* ZC_LENS_TROP_MIN: winner-routed subgradient pullback! */
    if (st->branch_count == 0u || st->winner_id >= st->branch_count) {
        return 0;
    }
    uint32_t w = st->winner_id;
    st->grad_br_a[w] += gy * st->last_x;
    st->grad_br_b[w] += gy;
    return gy * st->br_a[w];
}

typedef struct ZcLensPipeline {
    ZcLensStep *steps;
    uint32_t    count;
} ZcLensPipeline;

static inline int64_t zc_lens_pipeline_forward(ZcLensPipeline *pipe, int64_t x0) {
    int64_t cur = x0;
    for (uint32_t i = 0u; i < pipe->count; ++i) {
        cur = zc_lens_step_get(&pipe->steps[i], cur);
    }
    return cur;
}

static inline int64_t zc_lens_pipeline_delta(
    ZcLensPipeline *pipe,
    int64_t         dx0,
    const int64_t  *dw_arr,
    const int64_t  *db_arr
) {
    int64_t dcur = dx0;
    for (uint32_t i = 0u; i < pipe->count; ++i) {
        int64_t dw = (dw_arr != NULL) ? dw_arr[i] : 0;
        int64_t db = (db_arr != NULL) ? db_arr[i] : 0;
        dcur = zc_lens_step_delta(&pipe->steps[i], dcur, dw, db);
    }
    return dcur;
}

static inline int64_t zc_lens_pipeline_pullback(ZcLensPipeline *pipe, int64_t gy_final) {
    int64_t gcur = gy_final;
    for (uint32_t rev = pipe->count; rev > 0u; --rev) {
        gcur = zc_lens_step_pullback(&pipe->steps[rev - 1u], gcur);
    }
    return gcur;
}

/* Exact binomial coefficient C(s + r, s) = max steps reversible by Treeverse
 * with `s` checkpoint slots and `r` forward recomputations (saturates at UINT32_MAX). */
static inline uint32_t zc_treeverse_binom_max_steps(uint32_t s, uint32_t r) {
    uint32_t n = s + r;
    uint32_t k = (s < r) ? s : r;
    uint64_t acc = 1u;
    for (uint32_t i = 1u; i <= k; ++i) {
        acc = (acc * (uint64_t)(n - k + i)) / (uint64_t)i;
        if (acc >= (uint64_t)UINT32_MAX) {
            return UINT32_MAX;
        }
    }
    return (uint32_t)acc;
}

/* Optimal Treeverse checkpoint split offset for a segment of `len` steps using
 * `slots` available checkpoint slots (Griewank-Walther binomial schedule). */
static inline uint32_t zc_treeverse_split_len(uint32_t len, uint32_t slots) {
    if (len <= 1u) {
        return 0u;
    }
    if (slots == 0u) {
        return 1u;
    }
    uint32_t r = 0u;
    while (r < 32u && zc_treeverse_binom_max_steps(slots, r) < len) {
        r++;
    }
    if (r == 0u) {
        return 1u;
    }
    uint32_t split = zc_treeverse_binom_max_steps(slots, r - 1u);
    if (split >= len) {
        split = len - 1u;
    }
    if (split == 0u) {
        split = 1u;
    }
    return split;
}

typedef struct ZcTreeverseStats {
    uint64_t fwd_evals;
    uint64_t rev_evals;
    uint32_t max_slots_used;
} ZcTreeverseStats;

/* Zero-malloc iterative Treeverse reverse-mode adjoint pullback over `T` lens
 * steps using ONLY `ckpt_cap` (`S << T`) caller-provided checkpoint slots.
 * Stack-frame bounded (fixed explicit frame stack, zero recursion, -Wstack-usage safe). */
typedef struct ZcTvFrame {
    uint32_t start;
    uint32_t end;        /* exclusive; len = end - start */
    uint32_t slot_base;  /* first free slot index */
    uint32_t slots_avail;
    uint32_t split_mid;
    uint8_t  phase;      /* 0 = enter, 1 = after right half */
} ZcTvFrame;

static inline int zc_treeverse_pullback(
    ZcLensStep       *steps,
    uint32_t          count,
    int64_t           x0,
    int64_t           gy_final,
    int64_t          *ckpt_buf,
    uint32_t          ckpt_cap,
    int64_t          *out_gx0,
    ZcTreeverseStats *stats
) {
    if (steps == NULL || ckpt_buf == NULL || ckpt_cap < 1u) {
        return ZC_TROP_ERR_ARG;
    }
    if (stats != NULL) {
        stats->fwd_evals      = 0u;
        stats->rev_evals      = 0u;
        stats->max_slots_used = 0u;
    }
    for (uint32_t i = 0u; i < count; ++i) {
        zc_lens_step_zero_grads(&steps[i]);
    }
    if (count == 0u) {
        if (out_gx0 != NULL) {
            *out_gx0 = gy_final;
        }
        return ZC_TROP_OK;
    }

    /* Slot 0 always holds the segment start state `x0`. */
    ckpt_buf[0u] = x0;
    if (stats != NULL) {
        stats->max_slots_used = 1u;
    }

    ZcTvFrame stack[64u];
    uint32_t sp = 0u;
    stack[sp].start       = 0u;
    stack[sp].end         = count;
    stack[sp].slot_base   = 0u;
    stack[sp].slots_avail = ckpt_cap - 1u;
    stack[sp].split_mid   = 0u;
    stack[sp].phase       = 0u;
    sp++;

    int64_t gcur = gy_final;

    while (sp > 0u) {
        ZcTvFrame *fr = &stack[sp - 1u];
        uint32_t len = fr->end - fr->start;

        if (len == 1u) {
            /* Base case: 1 step [start, start+1) starting from ckpt_buf[slot_base]. */
            (void)zc_lens_step_get(&steps[fr->start], ckpt_buf[fr->slot_base]);
            gcur = zc_lens_step_pullback(&steps[fr->start], gcur);
            if (stats != NULL) {
                stats->fwd_evals++;
                stats->rev_evals++;
            }
            sp--;
            continue;
        }

        if (fr->slots_avail == 0u) {
            /* Zero extra slots: recompute from start up to end-1, pull back end-1,
             * shrink end by 1 (O(len^2) fallback with O(1) memory). */
            int64_t cur = ckpt_buf[fr->slot_base];
            for (uint32_t i = fr->start; i + 1u < fr->end; ++i) {
                cur = zc_lens_step_get(&steps[i], cur);
                if (stats != NULL) {
                    stats->fwd_evals++;
                }
            }
            (void)zc_lens_step_get(&steps[fr->end - 1u], cur);
            gcur = zc_lens_step_pullback(&steps[fr->end - 1u], gcur);
            if (stats != NULL) {
                stats->fwd_evals++;
                stats->rev_evals++;
            }
            fr->end--;
            continue;
        }

        if (fr->phase == 0u) {
            /* Binomial split: advance forward from start to mid, save checkpoint
             * at slot_base + 1, then recurse on RIGHT half [mid, end) first! */
            uint32_t split = zc_treeverse_split_len(len, fr->slots_avail);
            uint32_t mid = fr->start + split;
            int64_t cur = ckpt_buf[fr->slot_base];
            for (uint32_t i = fr->start; i < mid; ++i) {
                cur = zc_lens_step_get(&steps[i], cur);
                if (stats != NULL) {
                    stats->fwd_evals++;
                }
            }
            uint32_t next_slot = fr->slot_base + 1u;
            ckpt_buf[next_slot] = cur;
            if (stats != NULL && (next_slot + 1u) > stats->max_slots_used) {
                stats->max_slots_used = next_slot + 1u;
            }
            fr->split_mid = mid;
            fr->phase     = 1u;

            if (sp >= 64u) {
                return ZC_TROP_ERR_CAP;
            }
            stack[sp].start       = mid;
            stack[sp].end         = fr->end;
            stack[sp].slot_base   = next_slot;
            stack[sp].slots_avail = fr->slots_avail - 1u;
            stack[sp].split_mid   = 0u;
            stack[sp].phase       = 0u;
            sp++;
        } else {
            /* Right half [mid, end) finished! Now tail-replace with left half
             * [start, mid) reusing the SAME slot_base and ALL slots_avail! */
            fr->end   = fr->split_mid;
            fr->phase = 0u;
        }
    }

    if (out_gx0 != NULL) {
        *out_gx0 = gcur;
    }
    return ZC_TROP_OK;
}

#ifdef __cplusplus
}
#endif

#endif /* ZCVID_TROP_LENS_H */
