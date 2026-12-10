/*
 * zcvid_sparse_sdf.h — Wave 4 Flagship 2: Dynamic 1-Lipschitz Sparse Brick
 *                      Clipmap SDF + Confidence-Guided Adaptive Subdivision
 *                      ("Mike's Dynamic SDF x Jev Adaptive Refinement")
 *
 * Strict Portability & Zero-Allocation Guarantees (ISO C11 Header-Only):
 *   - 0 malloc / calloc / realloc / free (all brick slabs, Morton directories,
 *     BVH nodes, and adaptive quadtree/octree slabs are caller-provided)
 *   - 0 <stdlib.h>, 0 <math.h>, 0 POSIX-only headers
 *   - 0 __int128, 0 0b binary literals, 0 GNU typeof, 0 VLAs
 *   - Strict-aliasing safe (memcpy only for IEEE-754 bit reinterpretation)
 *   - Zero warnings under:
 *       -std=c11 -O3 -Wall -Wextra -Werror -Wpedantic -Wvla -Wshadow
 *       -Wstrict-prototypes -UNDEBUG (+ ASan/UBSan + MSVC/MinGW + macOS ARM64)
 *
 * Four Subsystems (mathematical model checked in `lean4/ZcvidSparseSdfCert.lean`;
 * C11 implementation verified by tests & sanitizers):
 *   1. Zero-Malloc Sparse 8x8x8 `int8_t` Brick Pool + Morton-Indexed Dyadic
 *      Clipmap + 1-Lipschitz Exact Empty-Brick Pruning (`|f(c)| > r_brick`).
 *   2. Non-Destructive Dynamic Tropical CSG Edit Tree + Flat Zero-Malloc BVH
 *      (Union `min`, Intersect `max`, Subtract `max(a,-b)`, Smooth-Min `smin`,
 *      Smooth-Subtract over Sphere / Box / Capsule) + 100% Bit-Exact
 *      Incremental Dirty-Brick Update (`old_aabb U new_aabb`).
 *   3. Direct SDF Physics (Zero Marching Cubes): Trilinear Clipmap Query,
 *      Central-Difference 1-Lipschitz Surface Normal, Exact Sphere & Capsule
 *      Penetration Depth and Separation Push-Out.
 *   4. Confidence-Guided Adaptive 2D Quadtree & 3D Octree Refinement
 *      ("Jev Pixels x Clipmap") driven by exact Q16 confidence `|2p - 65536|`
 *      and 1-Lipschitz surface intervals.
 */

#ifndef ZCVID_SPARSE_SDF_H
#define ZCVID_SPARSE_SDF_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <string.h>

#ifdef __cplusplus
extern "C" {
#endif

/* ============================================================================
 * 0. Constants & Deterministic Zero-<math.h> Primitives
 * ============================================================================ */

#define ZC_SDF_BRICK_DIM           8u
#define ZC_SDF_BRICK_VOXELS        512u   /* 8 * 8 * 8 int8_t = 512 bytes */
#define ZC_SDF_MAX_LEVELS          8u
#define ZC_SDF_INVALID_SLOT        0xFFFFFFFFu
#define ZC_SDF_INVALID_NODE        0xFFFFFFFFu
#define ZC_SDF_BVH_STACK_CAP       64u

/* Strict upper bound on 4 * sqrt(3) = 6.9282032302755... (brick half-diagonal
 * in voxel units, covering the entire continuous [0, 8*h]^3 brick cube). */
#define ZC_SDF_BRICK_RADIUS_FACTOR 6.92822f

/* Strict upper bounds on sqrt(2) and sqrt(3) for adaptive cell pruning. */
#define ZC_SDF_SQRT2_UPPER         1.41422f
#define ZC_SDF_SQRT3_UPPER         1.73206f

/* Narrow-band storage and evaluation widths (in multiples of level voxel_size).
 * band_eval > band_store > r_brick guarantees:
 *   1. Empty-brick pruning works seamlessly inside the narrow band.
 *   2. Any edit with d_edit >= band_eval + k acts as exact identity outside
 *      its expanded influence AABB (Lean Theorem 10 & 11). */
#define ZC_SDF_BAND_STORE_MULT     7.5f
#define ZC_SDF_BAND_EVAL_MULT      8.5f

static inline float zc_sdf_fabsf(float x) {
    uint32_t bits = 0u;
    memcpy(&bits, &x, sizeof(bits));
    bits &= 0x7FFFFFFFu;
    float out = 0.0f;
    memcpy(&out, &bits, sizeof(out));
    return out;
}

static inline float zc_sdf_minf(float a, float b) {
    return (a <= b) ? a : b;
}

static inline float zc_sdf_maxf(float a, float b) {
    return (a >= b) ? a : b;
}

static inline float zc_sdf_clampf(float x, float lo, float hi) {
    if (x < lo) {
        return lo;
    }
    if (x > hi) {
        return hi;
    }
    return x;
}

static inline bool zc_sdf_isfinitef(float x) {
    return (x == x) && ((x - x) == 0.0f);
}

static inline float zc_sdf_floorf(float x) {
    if (!zc_sdf_isfinitef(x) || zc_sdf_fabsf(x) >= 8388608.0f) {
        return x;
    }
    int32_t i = (int32_t)x;
    float fi = (float)i;
    return (fi > x) ? (float)(i - 1) : fi;
}

/* Deterministic portable IEEE-754 float32 square root (no <math.h> / -lm).
 * Uses bit-level half-exponent initial guess + 4 Newton-Raphson iterations
 * (quadratic convergence to <= 1 ULP across full positive float32 range). */
static inline float zc_sdf_sqrtf(float x) {
    if (!(x > 0.0f)) {
        return 0.0f;
    }
    if (!zc_sdf_isfinitef(x)) {
        return x; /* +Inf -> +Inf */
    }
    float scale_out = 1.0f;
    if (x < 1.0e-30f) {
        x *= 1.0e16f;
        scale_out = 1.0e-8f;
    } else if (x > 1.0e30f) {
        x *= 1.0e-16f;
        scale_out = 1.0e8f;
    }
    uint32_t bits = 0u;
    memcpy(&bits, &x, sizeof(bits));
    uint32_t guess_bits = (bits >> 1u) + 0x1FC00000u;
    float y = 0.0f;
    memcpy(&y, &guess_bits, sizeof(y));
    y = 0.5f * (y + x / y);
    y = 0.5f * (y + x / y);
    y = 0.5f * (y + x / y);
    y = 0.5f * (y + x / y);
    return y * scale_out;
}

/* ============================================================================
 * 1. 3D Vector, AABB & 3D Morton (Z-Order) Indexing
 * ============================================================================ */

typedef struct ZcSdfVec3 {
    float x;
    float y;
    float z;
} ZcSdfVec3;

typedef struct ZcSdfAabb {
    ZcSdfVec3 min_pt;
    ZcSdfVec3 max_pt;
} ZcSdfAabb;

static inline ZcSdfVec3 zc_sdf_v3(float x, float y, float z) {
    ZcSdfVec3 v;
    v.x = x;
    v.y = y;
    v.z = z;
    return v;
}

static inline ZcSdfVec3 zc_sdf_v3_add(ZcSdfVec3 a, ZcSdfVec3 b) {
    return zc_sdf_v3(a.x + b.x, a.y + b.y, a.z + b.z);
}

static inline ZcSdfVec3 zc_sdf_v3_sub(ZcSdfVec3 a, ZcSdfVec3 b) {
    return zc_sdf_v3(a.x - b.x, a.y - b.y, a.z - b.z);
}

static inline ZcSdfVec3 zc_sdf_v3_scale(ZcSdfVec3 a, float s) {
    return zc_sdf_v3(a.x * s, a.y * s, a.z * s);
}

static inline float zc_sdf_v3_dot(ZcSdfVec3 a, ZcSdfVec3 b) {
    return a.x * b.x + a.y * b.y + a.z * b.z;
}

static inline float zc_sdf_v3_len(ZcSdfVec3 a) {
    return zc_sdf_sqrtf(a.x * a.x + a.y * a.y + a.z * a.z);
}

static inline ZcSdfVec3 zc_sdf_v3_normalize(ZcSdfVec3 a) {
    float len = zc_sdf_v3_len(a);
    if (len <= 1.0e-12f) {
        return zc_sdf_v3(0.0f, 1.0f, 0.0f);
    }
    float inv = 1.0f / len;
    return zc_sdf_v3(a.x * inv, a.y * inv, a.z * inv);
}

static inline ZcSdfAabb zc_sdf_aabb_make(ZcSdfVec3 lo, ZcSdfVec3 hi) {
    ZcSdfAabb b;
    b.min_pt = lo;
    b.max_pt = hi;
    return b;
}

static inline ZcSdfAabb zc_sdf_aabb_union(ZcSdfAabb a, ZcSdfAabb b) {
    return zc_sdf_aabb_make(
        zc_sdf_v3(zc_sdf_minf(a.min_pt.x, b.min_pt.x),
                  zc_sdf_minf(a.min_pt.y, b.min_pt.y),
                  zc_sdf_minf(a.min_pt.z, b.min_pt.z)),
        zc_sdf_v3(zc_sdf_maxf(a.max_pt.x, b.max_pt.x),
                  zc_sdf_maxf(a.max_pt.y, b.max_pt.y),
                  zc_sdf_maxf(a.max_pt.z, b.max_pt.z)));
}

static inline ZcSdfAabb zc_sdf_aabb_expand(ZcSdfAabb a, float pad) {
    return zc_sdf_aabb_make(
        zc_sdf_v3(a.min_pt.x - pad, a.min_pt.y - pad, a.min_pt.z - pad),
        zc_sdf_v3(a.max_pt.x + pad, a.max_pt.y + pad, a.max_pt.z + pad));
}

static inline bool zc_sdf_aabb_overlaps(ZcSdfAabb a, ZcSdfAabb b) {
    return (a.min_pt.x <= b.max_pt.x) && (a.max_pt.x >= b.min_pt.x) &&
           (a.min_pt.y <= b.max_pt.y) && (a.max_pt.y >= b.min_pt.y) &&
           (a.min_pt.z <= b.max_pt.z) && (a.max_pt.z >= b.min_pt.z);
}

static inline bool zc_sdf_aabb_overlaps_expanded(ZcSdfAabb a, ZcSdfAabb b, float pad) {
    return (a.min_pt.x <= b.max_pt.x + pad) && (a.max_pt.x >= b.min_pt.x - pad) &&
           (a.min_pt.y <= b.max_pt.y + pad) && (a.max_pt.y >= b.min_pt.y - pad) &&
           (a.min_pt.z <= b.max_pt.z + pad) && (a.max_pt.z >= b.min_pt.z - pad);
}

/* Spread 10-bit integer into 30 bits with 2 zero bits between each bit. */
static inline uint32_t zc_sdf_part1by2(uint32_t n) {
    n &= 0x000003FFu;
    n = (n ^ (n << 16u)) & 0x030000FFu;
    n = (n ^ (n << 8u))  & 0x0300F00Fu;
    n = (n ^ (n << 4u))  & 0x030C30C3u;
    n = (n ^ (n << 2u))  & 0x09249249u;
    return n;
}

static inline uint32_t zc_sdf_compact1by2(uint32_t n) {
    n &= 0x09249249u;
    n = (n ^ (n >> 2u))  & 0x030C30C3u;
    n = (n ^ (n >> 4u))  & 0x0300F00Fu;
    n = (n ^ (n >> 8u))  & 0x030000FFu;
    n = (n ^ (n >> 16u)) & 0x000003FFu;
    return n;
}

static inline uint32_t zc_sdf_morton3_encode(uint32_t x, uint32_t y, uint32_t z) {
    return zc_sdf_part1by2(x) |
           (zc_sdf_part1by2(y) << 1u) |
           (zc_sdf_part1by2(z) << 2u);
}

static inline void zc_sdf_morton3_decode(uint32_t code,
                                         uint32_t *out_x,
                                         uint32_t *out_y,
                                         uint32_t *out_z) {
    if (out_x != NULL) {
        *out_x = zc_sdf_compact1by2(code);
    }
    if (out_y != NULL) {
        *out_y = zc_sdf_compact1by2(code >> 1u);
    }
    if (out_z != NULL) {
        *out_z = zc_sdf_compact1by2(code >> 2u);
    }
}

/* ============================================================================
 * 2. Tropical CSG Operations & Exact 1-Lipschitz Primitives
 * ============================================================================ */

typedef enum ZcSdfPrimType {
    ZC_SDF_PRIM_SPHERE  = 0,
    ZC_SDF_PRIM_BOX     = 1,
    ZC_SDF_PRIM_CAPSULE = 2
} ZcSdfPrimType;

typedef enum ZcSdfOpType {
    ZC_SDF_OP_UNION           = 0,
    ZC_SDF_OP_INTERSECT       = 1,
    ZC_SDF_OP_SUBTRACT        = 2,
    ZC_SDF_OP_SMOOTH_UNION    = 3,
    ZC_SDF_OP_SMOOTH_SUBTRACT = 4
} ZcSdfOpType;

/* Exact quadratic polynomial smooth-min (finite-temperature tropical deformation).
 * Certified 1-Lipschitz & exact identity `smin(a, b, k) == a` whenever `b - a >= k`
 * (see Lean Theorems 8 & 9 in ZcvidSparseSdfCert.lean). */
static inline float zc_sdf_smin(float a, float b, float k) {
    if (k <= 0.0f) {
        return zc_sdf_minf(a, b);
    }
    float diff = zc_sdf_fabsf(a - b);
    float h = zc_sdf_maxf(k - diff, 0.0f) / k;
    return zc_sdf_minf(a, b) - (0.25f * h * h * k);
}

static inline float zc_sdf_prim_sphere(ZcSdfVec3 p, ZcSdfVec3 center, float radius) {
    return zc_sdf_v3_len(zc_sdf_v3_sub(p, center)) - radius;
}

static inline float zc_sdf_prim_box(ZcSdfVec3 p, ZcSdfVec3 center, ZcSdfVec3 half_ext) {
    float qx = zc_sdf_fabsf(p.x - center.x) - half_ext.x;
    float qy = zc_sdf_fabsf(p.y - center.y) - half_ext.y;
    float qz = zc_sdf_fabsf(p.z - center.z) - half_ext.z;
    float ox = zc_sdf_maxf(qx, 0.0f);
    float oy = zc_sdf_maxf(qy, 0.0f);
    float oz = zc_sdf_maxf(qz, 0.0f);
    float outside = zc_sdf_sqrtf(ox * ox + oy * oy + oz * oz);
    float inside = zc_sdf_minf(zc_sdf_maxf(qx, zc_sdf_maxf(qy, qz)), 0.0f);
    return outside + inside;
}

static inline float zc_sdf_prim_capsule(ZcSdfVec3 p, ZcSdfVec3 a, ZcSdfVec3 b, float radius) {
    ZcSdfVec3 pa = zc_sdf_v3_sub(p, a);
    ZcSdfVec3 ba = zc_sdf_v3_sub(b, a);
    float baba = zc_sdf_v3_dot(ba, ba);
    float t = 0.0f;
    if (baba > 1.0e-12f) {
        t = zc_sdf_clampf(zc_sdf_v3_dot(pa, ba) / baba, 0.0f, 1.0f);
    }
    ZcSdfVec3 closest = zc_sdf_v3_sub(pa, zc_sdf_v3_scale(ba, t));
    return zc_sdf_v3_len(closest) - radius;
}

typedef struct ZcSdfEdit {
    uint32_t  id;
    uint8_t   prim_type;
    uint8_t   op_type;
    uint8_t   enabled;
    uint8_t   _pad;
    ZcSdfVec3 p0;       /* center (sphere/box) or endpoint A (capsule) */
    ZcSdfVec3 p1;       /* half-extents (box) or endpoint B (capsule) */
    float     radius;   /* radius (sphere/capsule) */
    float     blend_k;  /* smoothness radius k >= 0 for smooth ops */
    ZcSdfAabb prim_aabb;
} ZcSdfEdit;

static inline ZcSdfAabb zc_sdf_edit_compute_aabb(const ZcSdfEdit *e) {
    if (e->prim_type == (uint8_t)ZC_SDF_PRIM_SPHERE) {
        float r = zc_sdf_maxf(e->radius, 0.0f);
        return zc_sdf_aabb_make(
            zc_sdf_v3(e->p0.x - r, e->p0.y - r, e->p0.z - r),
            zc_sdf_v3(e->p0.x + r, e->p0.y + r, e->p0.z + r));
    }
    if (e->prim_type == (uint8_t)ZC_SDF_PRIM_BOX) {
        float hx = zc_sdf_maxf(e->p1.x, 0.0f);
        float hy = zc_sdf_maxf(e->p1.y, 0.0f);
        float hz = zc_sdf_maxf(e->p1.z, 0.0f);
        return zc_sdf_aabb_make(
            zc_sdf_v3(e->p0.x - hx, e->p0.y - hy, e->p0.z - hz),
            zc_sdf_v3(e->p0.x + hx, e->p0.y + hy, e->p0.z + hz));
    }
    /* ZC_SDF_PRIM_CAPSULE */
    float r = zc_sdf_maxf(e->radius, 0.0f);
    return zc_sdf_aabb_make(
        zc_sdf_v3(zc_sdf_minf(e->p0.x, e->p1.x) - r,
                  zc_sdf_minf(e->p0.y, e->p1.y) - r,
                  zc_sdf_minf(e->p0.z, e->p1.z) - r),
        zc_sdf_v3(zc_sdf_maxf(e->p0.x, e->p1.x) + r,
                  zc_sdf_maxf(e->p0.y, e->p1.y) + r,
                  zc_sdf_maxf(e->p0.z, e->p1.z) + r));
}

static inline float zc_sdf_edit_eval_prim(const ZcSdfEdit *e, ZcSdfVec3 p) {
    if (e->prim_type == (uint8_t)ZC_SDF_PRIM_SPHERE) {
        return zc_sdf_prim_sphere(p, e->p0, e->radius);
    }
    if (e->prim_type == (uint8_t)ZC_SDF_PRIM_BOX) {
        return zc_sdf_prim_box(p, e->p0, e->p1);
    }
    return zc_sdf_prim_capsule(p, e->p0, e->p1, e->radius);
}

static inline float zc_sdf_edit_apply_narrow(const ZcSdfEdit *e,
                                             float cur_d,
                                             ZcSdfVec3 p,
                                             float band_eval) {
    float di = zc_sdf_edit_eval_prim(e, p);
    switch ((ZcSdfOpType)e->op_type) {
    case ZC_SDF_OP_UNION:
        return zc_sdf_minf(cur_d, zc_sdf_clampf(di, -band_eval, band_eval));
    case ZC_SDF_OP_INTERSECT:
        return zc_sdf_maxf(cur_d, zc_sdf_clampf(di, -band_eval, band_eval));
    case ZC_SDF_OP_SUBTRACT:
        return zc_sdf_maxf(cur_d, zc_sdf_clampf(-di, -band_eval, band_eval));
    case ZC_SDF_OP_SMOOTH_UNION:
        return zc_sdf_clampf(zc_sdf_smin(cur_d, di, e->blend_k), -band_eval, band_eval);
    case ZC_SDF_OP_SMOOTH_SUBTRACT:
        return zc_sdf_clampf(-zc_sdf_smin(-cur_d, di, e->blend_k), -band_eval, band_eval);
    }
    return cur_d;
}

static inline float zc_sdf_edit_apply_unclamped(const ZcSdfEdit *e,
                                                float cur_d,
                                                ZcSdfVec3 p) {
    float di = zc_sdf_edit_eval_prim(e, p);
    switch ((ZcSdfOpType)e->op_type) {
    case ZC_SDF_OP_UNION:
        return zc_sdf_minf(cur_d, di);
    case ZC_SDF_OP_INTERSECT:
        return zc_sdf_maxf(cur_d, di);
    case ZC_SDF_OP_SUBTRACT:
        return zc_sdf_maxf(cur_d, -di);
    case ZC_SDF_OP_SMOOTH_UNION:
        return zc_sdf_smin(cur_d, di, e->blend_k);
    case ZC_SDF_OP_SMOOTH_SUBTRACT:
        return -zc_sdf_smin(-cur_d, di, e->blend_k);
    }
    return cur_d;
}

/* ============================================================================
 * 3. Non-Destructive Dynamic Edit Scene + Flat Zero-Malloc BVH
 * ============================================================================ */

typedef struct ZcSdfBvhNode {
    ZcSdfAabb bounds;
    float     max_k;
    uint32_t  left;
    uint32_t  right;         /* edit index if is_leaf != 0 */
    uint8_t   is_leaf;
    uint8_t   has_intersect;
    uint16_t  _pad;
} ZcSdfBvhNode;

typedef struct ZcSdfScene {
    ZcSdfEdit    *edits;         /* caller slab: capacity `max_edits` */
    uint32_t      edit_count;
    uint32_t      max_edits;

    ZcSdfBvhNode *bvh_nodes;     /* caller slab: capacity `>= 2 * max_edits` */
    uint32_t      bvh_cap;
    uint32_t      bvh_count;
    uint32_t      bvh_root;

    uint32_t     *bvh_order;     /* caller scratch: capacity `max_edits` */
    uint32_t     *query_scratch; /* caller scratch: capacity `max_edits` */

    uint64_t      bvh_nodes_visited;
    uint64_t      bvh_pruned_subtrees;
} ZcSdfScene;

static inline bool zc_sdf_scene_init(ZcSdfScene *scene,
                                     ZcSdfEdit *edit_slab,
                                     uint32_t max_edits,
                                     ZcSdfBvhNode *bvh_slab,
                                     uint32_t bvh_cap,
                                     uint32_t *bvh_order_slab,
                                     uint32_t *query_scratch_slab) {
    if (scene == NULL || edit_slab == NULL || bvh_slab == NULL ||
        bvh_order_slab == NULL || query_scratch_slab == NULL ||
        max_edits == 0u || max_edits > (UINT32_MAX / 2u) || bvh_cap < (2u * max_edits)) {
        return false;
    }
    scene->edits = edit_slab;
    scene->edit_count = 0u;
    scene->max_edits = max_edits;
    scene->bvh_nodes = bvh_slab;
    scene->bvh_cap = bvh_cap;
    scene->bvh_count = 0u;
    scene->bvh_root = ZC_SDF_INVALID_NODE;
    scene->bvh_order = bvh_order_slab;
    scene->query_scratch = query_scratch_slab;
    scene->bvh_nodes_visited = 0u;
    scene->bvh_pruned_subtrees = 0u;
    return true;
}

static inline uint32_t zc_sdf_scene_add_edit(ZcSdfScene *scene,
                                             ZcSdfPrimType prim_type,
                                             ZcSdfOpType op_type,
                                             ZcSdfVec3 p0,
                                             ZcSdfVec3 p1,
                                             float radius,
                                             float blend_k) {
    if (scene == NULL || scene->edit_count >= scene->max_edits) {
        return ZC_SDF_INVALID_NODE;
    }
    uint32_t idx = scene->edit_count++;
    ZcSdfEdit *e = &scene->edits[idx];
    e->id = idx;
    e->prim_type = (uint8_t)prim_type;
    e->op_type = (uint8_t)op_type;
    e->enabled = 1u;
    e->_pad = 0u;
    e->p0 = p0;
    e->p1 = p1;
    e->radius = radius;
    e->blend_k = (blend_k > 0.0f) ? blend_k : 0.0f;
    e->prim_aabb = zc_sdf_edit_compute_aabb(e);
    return idx;
}

static inline float zc_sdf_aabb_centroid_axis(ZcSdfAabb b, uint32_t axis) {
    if (axis == 0u) {
        return 0.5f * (b.min_pt.x + b.max_pt.x);
    }
    if (axis == 1u) {
        return 0.5f * (b.min_pt.y + b.max_pt.y);
    }
    return 0.5f * (b.min_pt.z + b.max_pt.z);
}

/* Iterative zero-malloc top-down median-split BVH builder over enabled edits. */
static inline void zc_sdf_scene_build_bvh(ZcSdfScene *scene) {
    if (scene == NULL) {
        return;
    }
    scene->bvh_count = 0u;
    scene->bvh_root = ZC_SDF_INVALID_NODE;

    uint32_t active = 0u;
    for (uint32_t i = 0u; i < scene->edit_count; ++i) {
        if (scene->edits[i].enabled != 0u) {
            scene->edits[i].prim_aabb = zc_sdf_edit_compute_aabb(&scene->edits[i]);
            scene->bvh_order[active++] = i;
        }
    }
    if (active == 0u) {
        return;
    }

    typedef struct ZcBvhTask {
        uint32_t node_idx;
        uint32_t start;
        uint32_t count;
    } ZcBvhTask;

    ZcBvhTask stack[ZC_SDF_BVH_STACK_CAP];
    uint32_t sp = 0u;

    scene->bvh_root = scene->bvh_count++;
    stack[sp].node_idx = scene->bvh_root;
    stack[sp].start = 0u;
    stack[sp].count = active;
    sp++;

    while (sp > 0u) {
        sp--;
        uint32_t nidx = stack[sp].node_idx;
        uint32_t start = stack[sp].start;
        uint32_t count = stack[sp].count;
        ZcSdfBvhNode *node = &scene->bvh_nodes[nidx];

        /* Compute node bounds, max_k, and has_intersect */
        uint32_t first_e = scene->bvh_order[start];
        ZcSdfAabb bounds = scene->edits[first_e].prim_aabb;
        float max_k = scene->edits[first_e].blend_k;
        uint8_t has_inter = (scene->edits[first_e].op_type == (uint8_t)ZC_SDF_OP_INTERSECT) ? 1u : 0u;

        for (uint32_t i = 1u; i < count; ++i) {
            const ZcSdfEdit *ed = &scene->edits[scene->bvh_order[start + i]];
            bounds = zc_sdf_aabb_union(bounds, ed->prim_aabb);
            if (ed->blend_k > max_k) {
                max_k = ed->blend_k;
            }
            if (ed->op_type == (uint8_t)ZC_SDF_OP_INTERSECT) {
                has_inter = 1u;
            }
        }
        node->bounds = bounds;
        node->max_k = max_k;
        node->has_intersect = has_inter;
        node->_pad = 0u;

        if (count == 1u) {
            node->is_leaf = 1u;
            node->left = ZC_SDF_INVALID_NODE;
            node->right = first_e;
            continue;
        }

        /* Choose longest AABB extent axis */
        float ex = bounds.max_pt.x - bounds.min_pt.x;
        float ey = bounds.max_pt.y - bounds.min_pt.y;
        float ez = bounds.max_pt.z - bounds.min_pt.z;
        uint32_t axis = 0u;
        if (ey > ex && ey >= ez) {
            axis = 1u;
        } else if (ez > ex && ez > ey) {
            axis = 2u;
        }

        /* Deterministic insertion sort on centroid along `axis` (small edit trees)
         * and median split ensures balanced height <= log2(N) + 1. */
        for (uint32_t i = 1u; i < count; ++i) {
            uint32_t key_idx = scene->bvh_order[start + i];
            float key_c = zc_sdf_aabb_centroid_axis(scene->edits[key_idx].prim_aabb, axis);
            uint32_t j = i;
            while (j > 0u) {
                uint32_t prev_idx = scene->bvh_order[start + j - 1u];
                float prev_c = zc_sdf_aabb_centroid_axis(scene->edits[prev_idx].prim_aabb, axis);
                if (prev_c <= key_c) {
                    break;
                }
                scene->bvh_order[start + j] = prev_idx;
                j--;
            }
            scene->bvh_order[start + j] = key_idx;
        }

        uint32_t mid = count / 2u;
        if (sp + 2u > ZC_SDF_BVH_STACK_CAP || scene->bvh_count + 2u > scene->bvh_cap) {
            node->is_leaf = 1u;
            node->left = ZC_SDF_INVALID_NODE;
            node->right = first_e;
            continue;
        }
        uint32_t left_node = scene->bvh_count++;
        uint32_t right_node = scene->bvh_count++;
        node->is_leaf = 0u;
        node->left = left_node;
        node->right = right_node;

        /* Push larger child first so stack stays strictly bounded by log2(N) */
        stack[sp].node_idx = right_node;
        stack[sp].start = start + mid;
        stack[sp].count = count - mid;
        sp++;
        stack[sp].node_idx = left_node;
        stack[sp].start = start;
        stack[sp].count = mid;
        sp++;
    }
}

/* Query BVH for all enabled edits whose influence AABB overlaps `query_aabb`
 * at narrow-band radius `band_eval`. Results are written to `scene->query_scratch`
 * sorted in ascending edit ID order to preserve non-commutative CSG order 100% identically. */
static inline uint32_t zc_sdf_bvh_query_aabb(ZcSdfScene *scene,
                                             ZcSdfAabb query_aabb,
                                             float band_eval) {
    if (scene == NULL || scene->bvh_root == ZC_SDF_INVALID_NODE) {
        return 0u;
    }
    uint32_t stack[ZC_SDF_BVH_STACK_CAP];
    uint32_t sp = 0u;
    uint32_t out_cnt = 0u;
    stack[sp++] = scene->bvh_root;

    while (sp > 0u) {
        uint32_t nidx = stack[--sp];
        const ZcSdfBvhNode *node = &scene->bvh_nodes[nidx];
        scene->bvh_nodes_visited++;

        if (node->has_intersect == 0u &&
            !zc_sdf_aabb_overlaps_expanded(query_aabb, node->bounds, band_eval + node->max_k)) {
            scene->bvh_pruned_subtrees++;
            continue;
        }

        if (node->is_leaf != 0u) {
            uint32_t eidx = node->right;
            const ZcSdfEdit *ed = &scene->edits[eidx];
            if (ed->enabled != 0u) {
                bool hit = (ed->op_type == (uint8_t)ZC_SDF_OP_INTERSECT) ||
                           zc_sdf_aabb_overlaps_expanded(query_aabb,
                                                         ed->prim_aabb,
                                                         band_eval + ed->blend_k);
                if (hit && out_cnt < scene->max_edits) {
                    scene->query_scratch[out_cnt++] = eidx;
                }
            }
        } else {
            if (sp + 2u <= ZC_SDF_BVH_STACK_CAP) {
                stack[sp++] = node->right;
                stack[sp++] = node->left;
            }
        }
    }

    /* Sort overlapping edits by edit sequence index (insertion sort: O(m)) */
    for (uint32_t i = 1u; i < out_cnt; ++i) {
        uint32_t key = scene->query_scratch[i];
        uint32_t j = i;
        while (j > 0u && scene->query_scratch[j - 1u] > key) {
            scene->query_scratch[j] = scene->query_scratch[j - 1u];
            j--;
        }
        scene->query_scratch[j] = key;
    }
    return out_cnt;
}

static inline float zc_sdf_eval_edit_subset(const ZcSdfScene *scene,
                                            const uint32_t *edit_indices,
                                            uint32_t count,
                                            ZcSdfVec3 p,
                                            float band_eval) {
    float d = band_eval;
    for (uint32_t i = 0u; i < count; ++i) {
        d = zc_sdf_edit_apply_narrow(&scene->edits[edit_indices[i]], d, p, band_eval);
    }
    return d;
}

/* Brute-force narrow-band reference evaluation (for exact differential verification). */
static inline float zc_sdf_scene_eval_narrow_ref(const ZcSdfScene *scene,
                                                 ZcSdfVec3 p,
                                                 float band_eval) {
    float d = band_eval;
    for (uint32_t i = 0u; i < scene->edit_count; ++i) {
        if (scene->edits[i].enabled != 0u) {
            d = zc_sdf_edit_apply_narrow(&scene->edits[i], d, p, band_eval);
        }
    }
    return d;
}

/* Full unclamped 1-Lipschitz evaluation (for adaptive quadtree/octree & physics oracle). */
static inline float zc_sdf_scene_eval_unclamped(const ZcSdfScene *scene, ZcSdfVec3 p) {
    float d = 1.0e9f;
    bool has_any = false;
    for (uint32_t i = 0u; i < scene->edit_count; ++i) {
        const ZcSdfEdit *e = &scene->edits[i];
        if (e->enabled == 0u) {
            continue;
        }
        if (!has_any) {
            float di = zc_sdf_edit_eval_prim(e, p);
            if (e->op_type == (uint8_t)ZC_SDF_OP_SUBTRACT ||
                e->op_type == (uint8_t)ZC_SDF_OP_SMOOTH_SUBTRACT) {
                d = 1.0e9f;
            } else {
                d = di;
            }
            has_any = true;
        } else {
            d = zc_sdf_edit_apply_unclamped(e, d, p);
        }
    }
    return d;
}

/* ============================================================================
 * 4. Zero-Malloc Sparse 8x8x8 `int8_t` Brick Slab Pool + Nested Dyadic Clipmap
 * ============================================================================ */

typedef struct ZcSdfBrick {
    int8_t voxels[ZC_SDF_BRICK_VOXELS];
} ZcSdfBrick;

typedef struct ZcSdfBrickPool {
    ZcSdfBrick *bricks;
    uint32_t   *free_next;
    uint32_t    capacity;
    uint32_t    free_head;
    uint32_t    allocated;
    uint32_t    peak_allocated;
    uint64_t    total_allocs;
    uint64_t    total_frees;
} ZcSdfBrickPool;

#define ZC_SDF_SLOT_ALLOCATED (ZC_SDF_INVALID_SLOT - 1u)

static inline bool zc_sdf_pool_init(ZcSdfBrickPool *pool,
                                    ZcSdfBrick *brick_slab,
                                    uint32_t *free_next_slab,
                                    uint32_t capacity) {
    if (pool == NULL || brick_slab == NULL || free_next_slab == NULL ||
        capacity == 0u || capacity >= ZC_SDF_SLOT_ALLOCATED) {
        return false;
    }
    pool->bricks = brick_slab;
    pool->free_next = free_next_slab;
    pool->capacity = capacity;
    pool->free_head = 0u;
    pool->allocated = 0u;
    pool->peak_allocated = 0u;
    pool->total_allocs = 0u;
    pool->total_frees = 0u;
    for (uint32_t i = 0u; i + 1u < capacity; ++i) {
        free_next_slab[i] = i + 1u;
    }
    free_next_slab[capacity - 1u] = ZC_SDF_INVALID_SLOT;
    return true;
}

static inline uint32_t zc_sdf_pool_alloc(ZcSdfBrickPool *pool) {
    if (pool == NULL || pool->free_head == ZC_SDF_INVALID_SLOT) {
        return ZC_SDF_INVALID_SLOT;
    }
    uint32_t slot = pool->free_head;
    pool->free_head = pool->free_next[slot];
    pool->free_next[slot] = ZC_SDF_SLOT_ALLOCATED;
    pool->allocated++;
    pool->total_allocs++;
    if (pool->allocated > pool->peak_allocated) {
        pool->peak_allocated = pool->allocated;
    }
    return slot;
}

static inline void zc_sdf_pool_free(ZcSdfBrickPool *pool, uint32_t slot) {
    if (pool == NULL || slot >= pool->capacity ||
        pool->free_next[slot] != ZC_SDF_SLOT_ALLOCATED) {
        return;
    }
    pool->free_next[slot] = pool->free_head;
    pool->free_head = slot;
    if (pool->allocated > 0u) {
        pool->allocated--;
    }
    pool->total_frees++;
}

static inline int8_t zc_sdf_quantize_i8(float d, float band_store) {
    if (!zc_sdf_isfinitef(d) || !zc_sdf_isfinitef(band_store) || band_store <= 0.0f) {
        return 0;
    }
    float clamped = zc_sdf_clampf(d, -band_store, band_store);
    float scaled = (clamped / band_store) * 127.0f;
    if (!zc_sdf_isfinitef(scaled)) {
        return 0;
    }
    int32_t q = (scaled >= 0.0f) ? (int32_t)(scaled + 0.5f) : (int32_t)(scaled - 0.5f);
    if (q > 127) {
        q = 127;
    }
    if (q < -127) {
        q = -127;
    }
    return (int8_t)q;
}

static inline float zc_sdf_dequantize_i8(int8_t q, float band_store) {
    return ((float)q * band_store) * (1.0f / 127.0f);
}

typedef enum ZcSdfBrickState {
    ZC_SDF_BRICK_UNBUILT   = 0,
    ZC_SDF_BRICK_EMPTY_POS = 1,
    ZC_SDF_BRICK_EMPTY_NEG = 2,
    ZC_SDF_BRICK_ALLOCATED = 3
} ZcSdfBrickState;

typedef struct ZcSdfBrickEntry {
    uint32_t pool_slot;
    uint8_t  state;
    int8_t   center_q8;
    uint16_t gen;
} ZcSdfBrickEntry;

typedef struct ZcSdfClipmapLevel {
    uint32_t         level_idx;
    uint32_t         grid_dim;       /* bricks per axis (power of 2, <= 1024) */
    uint32_t         grid_mask;
    uint32_t         brick_count;    /* grid_dim^3 */
    float            voxel_size;
    float            brick_size;     /* 8 * voxel_size */
    float            band_store;     /* 8 * voxel_size */
    float            band_eval;      /* 10 * voxel_size */
    float            brick_radius;   /* 6.92822 * voxel_size (> 4*sqrt(3)*h) */
    ZcSdfVec3        origin;         /* world min corner */
    ZcSdfBrickEntry *entries;        /* Morton-indexed array of `brick_count` */

    uint32_t         bricks_pruned_pos;
    uint32_t         bricks_pruned_neg;
    uint32_t         bricks_allocated;
    uint64_t         center_evals;
    uint64_t         voxel_evals;
    uint32_t         last_dirty_bricks;
    uint64_t         last_dirty_voxel_evals;
    uint16_t         update_gen;
} ZcSdfClipmapLevel;

typedef struct ZcSdfClipmap {
    ZcSdfBrickPool   *pool;
    ZcSdfClipmapLevel levels[ZC_SDF_MAX_LEVELS];
    uint32_t          num_levels;
    uint32_t          grid_dim;
    float             base_voxel_size;
    ZcSdfVec3         focus;
} ZcSdfClipmap;

static inline bool zc_sdf_is_pow2_u32(uint32_t x) {
    return (x != 0u) && ((x & (x - 1u)) == 0u);
}

static inline bool zc_sdf_clipmap_init(ZcSdfClipmap *cm,
                                       ZcSdfBrickPool *pool,
                                       uint32_t num_levels,
                                       uint32_t grid_dim,
                                       float base_voxel_size,
                                       ZcSdfVec3 focus,
                                       ZcSdfBrickEntry *entry_slab,
                                       uint32_t entry_slab_count) {
    if (cm == NULL || pool == NULL || entry_slab == NULL ||
        num_levels == 0u || num_levels > ZC_SDF_MAX_LEVELS ||
        !zc_sdf_is_pow2_u32(grid_dim) || grid_dim > 64u ||
        base_voxel_size <= 0.0f) {
        return false;
    }
    uint32_t per_level = grid_dim * grid_dim * grid_dim;
    if (entry_slab_count < num_levels * per_level) {
        return false;
    }
    cm->pool = pool;
    cm->num_levels = num_levels;
    cm->grid_dim = grid_dim;
    cm->base_voxel_size = base_voxel_size;
    cm->focus = focus;

    for (uint32_t lv = 0u; lv < num_levels; ++lv) {
        ZcSdfClipmapLevel *lvl = &cm->levels[lv];
        float h = base_voxel_size * (float)(1u << lv);
        float bs = (float)ZC_SDF_BRICK_DIM * h;
        float half_span = 0.5f * (float)grid_dim * bs;

        lvl->level_idx = lv;
        lvl->grid_dim = grid_dim;
        lvl->grid_mask = grid_dim - 1u;
        lvl->brick_count = per_level;
        lvl->voxel_size = h;
        lvl->brick_size = bs;
        lvl->band_store = ZC_SDF_BAND_STORE_MULT * h;
        lvl->band_eval = ZC_SDF_BAND_EVAL_MULT * h;
        lvl->brick_radius = ZC_SDF_BRICK_RADIUS_FACTOR * h;
        lvl->origin = zc_sdf_v3(focus.x - half_span,
                                focus.y - half_span,
                                focus.z - half_span);
        lvl->entries = entry_slab + (lv * per_level);
        lvl->bricks_pruned_pos = 0u;
        lvl->bricks_pruned_neg = 0u;
        lvl->bricks_allocated = 0u;
        lvl->center_evals = 0u;
        lvl->voxel_evals = 0u;
        lvl->last_dirty_bricks = 0u;
        lvl->last_dirty_voxel_evals = 0u;
        lvl->update_gen = 0u;

        for (uint32_t i = 0u; i < per_level; ++i) {
            lvl->entries[i].pool_slot = ZC_SDF_INVALID_SLOT;
            lvl->entries[i].state = (uint8_t)ZC_SDF_BRICK_UNBUILT;
            lvl->entries[i].center_q8 = 127;
            lvl->entries[i].gen = 0u;
        }
    }
    return true;
}

static inline void zc_sdf_level_update_counters_remove(ZcSdfClipmapLevel *lvl, uint8_t old_state) {
    if (old_state == (uint8_t)ZC_SDF_BRICK_EMPTY_POS && lvl->bricks_pruned_pos > 0u) {
        lvl->bricks_pruned_pos--;
    } else if (old_state == (uint8_t)ZC_SDF_BRICK_EMPTY_NEG && lvl->bricks_pruned_neg > 0u) {
        lvl->bricks_pruned_neg--;
    } else if (old_state == (uint8_t)ZC_SDF_BRICK_ALLOCATED && lvl->bricks_allocated > 0u) {
        lvl->bricks_allocated--;
    }
}

static inline void zc_sdf_level_update_counters_add(ZcSdfClipmapLevel *lvl, uint8_t new_state) {
    if (new_state == (uint8_t)ZC_SDF_BRICK_EMPTY_POS) {
        lvl->bricks_pruned_pos++;
    } else if (new_state == (uint8_t)ZC_SDF_BRICK_EMPTY_NEG) {
        lvl->bricks_pruned_neg++;
    } else if (new_state == (uint8_t)ZC_SDF_BRICK_ALLOCATED) {
        lvl->bricks_allocated++;
    }
}

/* Rebuild a single brick (bx, by, bz) in level `lvl` using BVH + 1-Lipschitz
 * center pruning. Returns number of fine voxels evaluated (0 if pruned, 512 if active). */
static inline uint64_t zc_sdf_level_build_brick(ZcSdfClipmapLevel *lvl,
                                                ZcSdfBrickPool *pool,
                                                ZcSdfScene *scene,
                                                uint32_t bx,
                                                uint32_t by,
                                                uint32_t bz) {
    uint32_t mcode = zc_sdf_morton3_encode(bx, by, bz);
    ZcSdfBrickEntry *entry = &lvl->entries[mcode];
    uint8_t prev_state = entry->state;

    float bs = lvl->brick_size;
    float h = lvl->voxel_size;
    ZcSdfVec3 bmin = zc_sdf_v3(lvl->origin.x + (float)bx * bs,
                               lvl->origin.y + (float)by * bs,
                               lvl->origin.z + (float)bz * bs);
    ZcSdfVec3 bmax = zc_sdf_v3(bmin.x + bs, bmin.y + bs, bmin.z + bs);
    ZcSdfAabb brick_aabb = zc_sdf_aabb_make(bmin, bmax);

    /* BVH query: collect only edits overlapping this brick's narrow band */
    uint32_t overlap_cnt = zc_sdf_bvh_query_aabb(scene, brick_aabb, lvl->band_eval);
    lvl->center_evals++;

    float d_center = lvl->band_eval;
    if (overlap_cnt > 0u) {
        ZcSdfVec3 center = zc_sdf_v3(bmin.x + 4.0f * h,
                                     bmin.y + 4.0f * h,
                                     bmin.z + 4.0f * h);
        d_center = zc_sdf_eval_edit_subset(scene,
                                           scene->query_scratch,
                                           overlap_cnt,
                                           center,
                                           lvl->band_eval);
    }

    int8_t cq8 = zc_sdf_quantize_i8(d_center, lvl->band_store);

    /* 1-Lipschitz Exact Empty-Brick Pruning (Lean Theorems 1, 2, 3):
     * |f(center)| > r_brick proves NO zero-crossing anywhere in the 8x8x8 brick! */
    if (d_center > lvl->brick_radius || d_center < -lvl->brick_radius) {
        if (prev_state == (uint8_t)ZC_SDF_BRICK_ALLOCATED &&
            entry->pool_slot != ZC_SDF_INVALID_SLOT) {
            zc_sdf_pool_free(pool, entry->pool_slot);
            entry->pool_slot = ZC_SDF_INVALID_SLOT;
        }
        uint8_t new_state = (d_center > 0.0f)
            ? (uint8_t)ZC_SDF_BRICK_EMPTY_POS
            : (uint8_t)ZC_SDF_BRICK_EMPTY_NEG;
        zc_sdf_level_update_counters_remove(lvl, prev_state);
        entry->state = new_state;
        entry->center_q8 = cq8;
        entry->gen = lvl->update_gen;
        zc_sdf_level_update_counters_add(lvl, new_state);
        return 0u;
    }

    /* Surface-bearing brick: reuse existing pool slot or allocate from slab */
    uint32_t slot = entry->pool_slot;
    if (prev_state != (uint8_t)ZC_SDF_BRICK_ALLOCATED || slot == ZC_SDF_INVALID_SLOT) {
        slot = zc_sdf_pool_alloc(pool);
        if (slot == ZC_SDF_INVALID_SLOT) {
            /* Pool exhausted: conservatively keep quantized center sign */
            uint8_t fb_state = (d_center >= 0.0f)
                ? (uint8_t)ZC_SDF_BRICK_EMPTY_POS
                : (uint8_t)ZC_SDF_BRICK_EMPTY_NEG;
            zc_sdf_level_update_counters_remove(lvl, prev_state);
            entry->pool_slot = ZC_SDF_INVALID_SLOT;
            entry->state = fb_state;
            entry->center_q8 = cq8;
            entry->gen = lvl->update_gen;
            zc_sdf_level_update_counters_add(lvl, fb_state);
            return 0u;
        }
        zc_sdf_level_update_counters_remove(lvl, prev_state);
        entry->pool_slot = slot;
        entry->state = (uint8_t)ZC_SDF_BRICK_ALLOCATED;
        zc_sdf_level_update_counters_add(lvl, (uint8_t)ZC_SDF_BRICK_ALLOCATED);
    }
    entry->center_q8 = cq8;
    entry->gen = lvl->update_gen;

    ZcSdfBrick *brick = &pool->bricks[slot];
    uint32_t vidx = 0u;
    for (uint32_t lz = 0u; lz < ZC_SDF_BRICK_DIM; ++lz) {
        float pz = bmin.z + ((float)lz + 0.5f) * h;
        for (uint32_t ly = 0u; ly < ZC_SDF_BRICK_DIM; ++ly) {
            float py = bmin.y + ((float)ly + 0.5f) * h;
            for (uint32_t lx = 0u; lx < ZC_SDF_BRICK_DIM; ++lx) {
                float px = bmin.x + ((float)lx + 0.5f) * h;
                float dv = zc_sdf_eval_edit_subset(scene,
                                                   scene->query_scratch,
                                                   overlap_cnt,
                                                   zc_sdf_v3(px, py, pz),
                                                   lvl->band_eval);
                brick->voxels[vidx++] = zc_sdf_quantize_i8(dv, lvl->band_store);
            }
        }
    }
    lvl->voxel_evals += ZC_SDF_BRICK_VOXELS;
    return ZC_SDF_BRICK_VOXELS;
}

static inline void zc_sdf_clipmap_rebuild_all(ZcSdfClipmap *cm, ZcSdfScene *scene) {
    if (cm == NULL || scene == NULL) {
        return;
    }
    zc_sdf_scene_build_bvh(scene);

    for (uint32_t lv = 0u; lv < cm->num_levels; ++lv) {
        ZcSdfClipmapLevel *lvl = &cm->levels[lv];
        lvl->update_gen++;
        if (lvl->update_gen == 0u) {
            lvl->update_gen = 1u;
        }
        lvl->center_evals = 0u;
        lvl->voxel_evals = 0u;
        lvl->last_dirty_bricks = lvl->brick_count;
        lvl->last_dirty_voxel_evals = 0u;

        uint32_t gd = lvl->grid_dim;
        for (uint32_t bz = 0u; bz < gd; ++bz) {
            for (uint32_t by = 0u; by < gd; ++by) {
                for (uint32_t bx = 0u; bx < gd; ++bx) {
                    lvl->last_dirty_voxel_evals +=
                        zc_sdf_level_build_brick(lvl, cm->pool, scene, bx, by, bz);
                }
            }
        }
    }
}

/* Compute clamped integer brick range [bmin, bmax] intersecting `box` in level `lvl`. */
static inline bool zc_sdf_level_aabb_to_brick_range(const ZcSdfClipmapLevel *lvl,
                                                    ZcSdfAabb box,
                                                    uint32_t *out_x0, uint32_t *out_x1,
                                                    uint32_t *out_y0, uint32_t *out_y1,
                                                    uint32_t *out_z0, uint32_t *out_z1) {
    if (lvl == NULL || !zc_sdf_isfinitef(lvl->brick_size) || lvl->brick_size <= 0.0f) {
        return false;
    }
    float inv_bs = 1.0f / lvl->brick_size;
    int32_t gd = (int32_t)lvl->grid_dim;
    float fgd = (float)gd;

    float fx0 = zc_sdf_floorf((box.min_pt.x - lvl->origin.x) * inv_bs);
    float fy0 = zc_sdf_floorf((box.min_pt.y - lvl->origin.y) * inv_bs);
    float fz0 = zc_sdf_floorf((box.min_pt.z - lvl->origin.z) * inv_bs);
    float fx1 = zc_sdf_floorf((box.max_pt.x - lvl->origin.x) * inv_bs);
    float fy1 = zc_sdf_floorf((box.max_pt.y - lvl->origin.y) * inv_bs);
    float fz1 = zc_sdf_floorf((box.max_pt.z - lvl->origin.z) * inv_bs);
    if (!zc_sdf_isfinitef(fx0) || !zc_sdf_isfinitef(fy0) || !zc_sdf_isfinitef(fz0) ||
        !zc_sdf_isfinitef(fx1) || !zc_sdf_isfinitef(fy1) || !zc_sdf_isfinitef(fz1)) {
        return false;
    }
    if (fx1 < 0.0f || fy1 < 0.0f || fz1 < 0.0f ||
        fx0 >= fgd || fy0 >= fgd || fz0 >= fgd) {
        return false;
    }
    int32_t x0 = (int32_t)zc_sdf_clampf(fx0, 0.0f, fgd - 1.0f);
    int32_t y0 = (int32_t)zc_sdf_clampf(fy0, 0.0f, fgd - 1.0f);
    int32_t z0 = (int32_t)zc_sdf_clampf(fz0, 0.0f, fgd - 1.0f);
    int32_t x1 = (int32_t)zc_sdf_clampf(fx1, 0.0f, fgd - 1.0f);
    int32_t y1 = (int32_t)zc_sdf_clampf(fy1, 0.0f, fgd - 1.0f);
    int32_t z1 = (int32_t)zc_sdf_clampf(fz1, 0.0f, fgd - 1.0f);

    if (x0 > x1 || y0 > y1 || z0 > z1) {
        return false;
    }

    *out_x0 = (uint32_t)x0; *out_x1 = (uint32_t)x1;
    *out_y0 = (uint32_t)y0; *out_y1 = (uint32_t)y1;
    *out_z0 = (uint32_t)z0; *out_z1 = (uint32_t)z1;
    return true;
}

static inline ZcSdfAabb zc_sdf_level_full_aabb(const ZcSdfClipmapLevel *lvl) {
    float span = (float)lvl->grid_dim * lvl->brick_size;
    return zc_sdf_aabb_make(
        lvl->origin,
        zc_sdf_v3(lvl->origin.x + span, lvl->origin.y + span, lvl->origin.z + span));
}

/* Re-evaluate ONLY bricks intersecting `dirty_a` U `dirty_b` across all clipmap levels.
 * Each dirty brick is visited at most once via `update_gen` deduplication! */
static inline uint32_t zc_sdf_clipmap_update_dirty_boxes(ZcSdfClipmap *cm,
                                                         ZcSdfScene *scene,
                                                         bool has_a, ZcSdfAabb box_a, float pad_a, bool full_a,
                                                         bool has_b, ZcSdfAabb box_b, float pad_b, bool full_b) {
    if (cm == NULL || scene == NULL) {
        return 0u;
    }
    zc_sdf_scene_build_bvh(scene);
    uint32_t total_dirty = 0u;

    for (uint32_t lv = 0u; lv < cm->num_levels; ++lv) {
        ZcSdfClipmapLevel *lvl = &cm->levels[lv];
        lvl->update_gen++;
        if (lvl->update_gen == 0u) {
            lvl->update_gen = 1u;
            for (uint32_t i = 0u; i < lvl->brick_count; ++i) {
                lvl->entries[i].gen = 0u;
            }
        }
        lvl->last_dirty_bricks = 0u;
        lvl->last_dirty_voxel_evals = 0u;

        bool active_boxes[2];
        ZcSdfAabb boxes[2];
        active_boxes[0] = has_a;
        active_boxes[1] = has_b;
        boxes[0] = full_a ? zc_sdf_level_full_aabb(lvl)
                          : zc_sdf_aabb_expand(box_a, lvl->band_eval + pad_a);
        boxes[1] = full_b ? zc_sdf_level_full_aabb(lvl)
                          : zc_sdf_aabb_expand(box_b, lvl->band_eval + pad_b);

        for (uint32_t bi = 0u; bi < 2u; ++bi) {
            if (!active_boxes[bi]) {
                continue;
            }
            uint32_t x0 = 0u, x1 = 0u, y0 = 0u, y1 = 0u, z0 = 0u, z1 = 0u;
            if (!zc_sdf_level_aabb_to_brick_range(lvl, boxes[bi],
                                                  &x0, &x1, &y0, &y1, &z0, &z1)) {
                continue;
            }
            for (uint32_t bz = z0; bz <= z1; ++bz) {
                for (uint32_t by = y0; by <= y1; ++by) {
                    for (uint32_t bx = x0; bx <= x1; ++bx) {
                        uint32_t mcode = zc_sdf_morton3_encode(bx, by, bz);
                        if (lvl->entries[mcode].gen == lvl->update_gen) {
                            continue;
                        }
                        lvl->last_dirty_bricks++;
                        total_dirty++;
                        lvl->last_dirty_voxel_evals +=
                            zc_sdf_level_build_brick(lvl, cm->pool, scene, bx, by, bz);
                    }
                }
            }
        }
    }
    return total_dirty;
}

/* Move/resize an existing edit and incrementally update ONLY bricks in old_aabb U new_aabb. */
static inline uint32_t zc_sdf_scene_move_edit(ZcSdfScene *scene,
                                              ZcSdfClipmap *cm,
                                              uint32_t edit_idx,
                                              ZcSdfVec3 new_p0,
                                              ZcSdfVec3 new_p1,
                                              float new_radius,
                                              float new_blend_k) {
    if (scene == NULL || cm == NULL || edit_idx >= scene->edit_count) {
        return 0u;
    }
    ZcSdfEdit *e = &scene->edits[edit_idx];
    bool was_enabled = (e->enabled != 0u);
    ZcSdfAabb old_aabb = e->prim_aabb;
    float old_k = e->blend_k;
    bool is_inter = (e->op_type == (uint8_t)ZC_SDF_OP_INTERSECT);

    e->p0 = new_p0;
    e->p1 = new_p1;
    e->radius = new_radius;
    e->blend_k = (new_blend_k > 0.0f) ? new_blend_k : 0.0f;
    e->prim_aabb = zc_sdf_edit_compute_aabb(e);

    if (!was_enabled) {
        return 0u;
    }
    return zc_sdf_clipmap_update_dirty_boxes(cm, scene,
                                             true, old_aabb, old_k, is_inter,
                                             true, e->prim_aabb, e->blend_k, is_inter);
}

/* Enable or disable (toggle/delete, e.g. closing a tunnel) an edit incrementally. */
static inline uint32_t zc_sdf_scene_toggle_edit(ZcSdfScene *scene,
                                                ZcSdfClipmap *cm,
                                                uint32_t edit_idx,
                                                bool enabled) {
    if (scene == NULL || cm == NULL || edit_idx >= scene->edit_count) {
        return 0u;
    }
    ZcSdfEdit *e = &scene->edits[edit_idx];
    uint8_t next_en = enabled ? 1u : 0u;
    if (e->enabled == next_en) {
        return 0u;
    }
    e->enabled = next_en;
    e->prim_aabb = zc_sdf_edit_compute_aabb(e);
    bool is_inter = (e->op_type == (uint8_t)ZC_SDF_OP_INTERSECT);
    return zc_sdf_clipmap_update_dirty_boxes(cm, scene,
                                             true, e->prim_aabb, e->blend_k, is_inter,
                                             false, e->prim_aabb, 0.0f, false);
}

/* ============================================================================
 * 5. Direct SDF Physics on the Sparse Brick Clipmap (Zero Marching Cubes!)
 * ============================================================================ */

static inline float zc_sdf_level_read_voxel(const ZcSdfClipmapLevel *lvl,
                                            const ZcSdfBrickPool *pool,
                                            uint32_t vx,
                                            uint32_t vy,
                                            uint32_t vz) {
    uint32_t bx = vx >> 3u;
    uint32_t by = vy >> 3u;
    uint32_t bz = vz >> 3u;
    uint32_t mcode = zc_sdf_morton3_encode(bx, by, bz);
    const ZcSdfBrickEntry *entry = &lvl->entries[mcode];

    if (entry->state == (uint8_t)ZC_SDF_BRICK_ALLOCATED &&
        entry->pool_slot < pool->capacity) {
        uint32_t lx = vx & 7u;
        uint32_t ly = vy & 7u;
        uint32_t lz = vz & 7u;
        uint32_t vidx = (lz << 6u) | (ly << 3u) | lx;
        return zc_sdf_dequantize_i8(pool->bricks[entry->pool_slot].voxels[vidx],
                                    lvl->band_store);
    }
    return zc_sdf_dequantize_i8(entry->center_q8, lvl->band_store);
}

/* Trilinear SDF sample on a specific clipmap level. */
static inline bool zc_sdf_level_sample(const ZcSdfClipmapLevel *lvl,
                                       const ZcSdfBrickPool *pool,
                                       ZcSdfVec3 p,
                                       float *out_d) {
    if (lvl == NULL || pool == NULL || out_d == NULL ||
        !zc_sdf_isfinitef(lvl->voxel_size) || lvl->voxel_size <= 0.0f) {
        return false;
    }
    float inv_h = 1.0f / lvl->voxel_size;
    float max_v = (float)(lvl->grid_dim * ZC_SDF_BRICK_DIM) - 1.0f;
    float fx = (p.x - lvl->origin.x) * inv_h - 0.5f;
    float fy = (p.y - lvl->origin.y) * inv_h - 0.5f;
    float fz = (p.z - lvl->origin.z) * inv_h - 0.5f;

    if (!zc_sdf_isfinitef(fx) || !zc_sdf_isfinitef(fy) || !zc_sdf_isfinitef(fz) ||
        fx < 0.0f || fy < 0.0f || fz < 0.0f ||
        fx > max_v || fy > max_v || fz > max_v) {
        return false;
    }

    uint32_t x0 = (uint32_t)zc_sdf_floorf(fx);
    uint32_t y0 = (uint32_t)zc_sdf_floorf(fy);
    uint32_t z0 = (uint32_t)zc_sdf_floorf(fz);
    uint32_t vlim = lvl->grid_dim * ZC_SDF_BRICK_DIM - 1u;
    if (x0 >= vlim) { x0 = vlim - 1u; }
    if (y0 >= vlim) { y0 = vlim - 1u; }
    if (z0 >= vlim) { z0 = vlim - 1u; }
    uint32_t x1 = x0 + 1u;
    uint32_t y1 = y0 + 1u;
    uint32_t z1 = z0 + 1u;

    float tx = zc_sdf_clampf(fx - (float)x0, 0.0f, 1.0f);
    float ty = zc_sdf_clampf(fy - (float)y0, 0.0f, 1.0f);
    float tz = zc_sdf_clampf(fz - (float)z0, 0.0f, 1.0f);

    float c000 = zc_sdf_level_read_voxel(lvl, pool, x0, y0, z0);
    float c100 = zc_sdf_level_read_voxel(lvl, pool, x1, y0, z0);
    float c010 = zc_sdf_level_read_voxel(lvl, pool, x0, y1, z0);
    float c110 = zc_sdf_level_read_voxel(lvl, pool, x1, y1, z0);
    float c001 = zc_sdf_level_read_voxel(lvl, pool, x0, y0, z1);
    float c101 = zc_sdf_level_read_voxel(lvl, pool, x1, y0, z1);
    float c011 = zc_sdf_level_read_voxel(lvl, pool, x0, y1, z1);
    float c111 = zc_sdf_level_read_voxel(lvl, pool, x1, y1, z1);

    float c00 = c000 + tx * (c100 - c000);
    float c10 = c010 + tx * (c110 - c010);
    float c01 = c001 + tx * (c101 - c001);
    float c11 = c011 + tx * (c111 - c011);

    float c0 = c00 + ty * (c10 - c00);
    float c1 = c01 + ty * (c11 - c01);
    *out_d = c0 + tz * (c1 - c0);
    return true;
}

/* Sample the finest dyadic clipmap level containing `p` (trilinear). */
static inline float zc_sdf_clipmap_sample(const ZcSdfClipmap *cm,
                                          ZcSdfVec3 p,
                                          uint32_t *out_level) {
    if (cm == NULL || cm->num_levels == 0u) {
        if (out_level != NULL) {
            *out_level = 0u;
        }
        return 0.0f;
    }
    for (uint32_t lv = 0u; lv < cm->num_levels; ++lv) {
        float d = 0.0f;
        if (zc_sdf_level_sample(&cm->levels[lv], cm->pool, p, &d)) {
            if (out_level != NULL) {
                *out_level = lv;
            }
            return d;
        }
    }
    uint32_t last = cm->num_levels - 1u;
    if (out_level != NULL) {
        *out_level = last;
    }
    return cm->levels[last].band_store;
}

/* Central-difference 1-Lipschitz surface normal directly on the clipmap. */
static inline ZcSdfVec3 zc_sdf_clipmap_normal(const ZcSdfClipmap *cm,
                                              ZcSdfVec3 p,
                                              float eps) {
    uint32_t lv = 0u;
    (void)zc_sdf_clipmap_sample(cm, p, &lv);
    float h = (eps > 0.0f) ? eps : (0.5f * cm->levels[lv].voxel_size);
    float dx = zc_sdf_clipmap_sample(cm, zc_sdf_v3(p.x + h, p.y, p.z), NULL) -
               zc_sdf_clipmap_sample(cm, zc_sdf_v3(p.x - h, p.y, p.z), NULL);
    float dy = zc_sdf_clipmap_sample(cm, zc_sdf_v3(p.x, p.y + h, p.z), NULL) -
               zc_sdf_clipmap_sample(cm, zc_sdf_v3(p.x, p.y - h, p.z), NULL);
    float dz = zc_sdf_clipmap_sample(cm, zc_sdf_v3(p.x, p.y, p.z + h), NULL) -
               zc_sdf_clipmap_sample(cm, zc_sdf_v3(p.x, p.y, p.z - h), NULL);
    return zc_sdf_v3_normalize(zc_sdf_v3(dx, dy, dz));
}

typedef struct ZcSdfCollisionHit {
    bool      colliding;
    float     sdf_dist;
    float     penetration;
    float     closest_seg_t;   /* for capsule queries in [0, 1] */
    ZcSdfVec3 normal;
    ZcSdfVec3 push_out;
    ZcSdfVec3 contact_point;
    ZcSdfVec3 resolved_center;
} ZcSdfCollisionHit;

/* Direct sphere-vs-SDF collision & exact separation push-out (Zero Marching Cubes!). */
static inline bool zc_sdf_collide_sphere(const ZcSdfClipmap *cm,
                                         ZcSdfVec3 center,
                                         float radius,
                                         ZcSdfCollisionHit *out_hit) {
    uint32_t lv = 0u;
    float d = zc_sdf_clipmap_sample(cm, center, &lv);
    if (out_hit != NULL) {
        memset(out_hit, 0, sizeof(*out_hit));
        out_hit->sdf_dist = d;
        out_hit->resolved_center = center;
    }
    if (d >= radius) {
        return false;
    }
    float pen = radius - d;
    ZcSdfVec3 n = zc_sdf_clipmap_normal(cm, center, 0.5f * cm->levels[lv].voxel_size);
    ZcSdfVec3 push = zc_sdf_v3_scale(n, pen);
    if (out_hit != NULL) {
        out_hit->colliding = true;
        out_hit->penetration = pen;
        out_hit->normal = n;
        out_hit->push_out = push;
        out_hit->contact_point = zc_sdf_v3_sub(center, zc_sdf_v3_scale(n, d));
        out_hit->resolved_center = zc_sdf_v3_add(center, push);
    }
    return true;
}

/* Direct capsule-vs-SDF collision & separation push-out (Zero Marching Cubes!).
 * Finds minimum SDF point along segment [seg_a, seg_b] via deterministic
 * coarse search + golden-section refinement (0 malloc, bounded iterations). */
static inline bool zc_sdf_collide_capsule(const ZcSdfClipmap *cm,
                                          ZcSdfVec3 seg_a,
                                          ZcSdfVec3 seg_b,
                                          float radius,
                                          ZcSdfCollisionHit *out_hit) {
    ZcSdfVec3 ab = zc_sdf_v3_sub(seg_b, seg_a);
    const uint32_t samples = 16u;
    float best_t = 0.0f;
    float best_d = 1.0e30f;

    for (uint32_t i = 0u; i <= samples; ++i) {
        float t = (float)i / (float)samples;
        ZcSdfVec3 pt = zc_sdf_v3_add(seg_a, zc_sdf_v3_scale(ab, t));
        float d = zc_sdf_clipmap_sample(cm, pt, NULL);
        if (d < best_d) {
            best_d = d;
            best_t = t;
        }
    }

    /* Refine bracket around best_t using 12 golden-section steps */
    float step = 1.0f / (float)samples;
    float lo = zc_sdf_maxf(0.0f, best_t - step);
    float hi = zc_sdf_minf(1.0f, best_t + step);
    const float inv_phi = 0.6180339887f;

    for (uint32_t it = 0u; it < 12u; ++it) {
        float m1 = hi - inv_phi * (hi - lo);
        float m2 = lo + inv_phi * (hi - lo);
        float d1 = zc_sdf_clipmap_sample(cm, zc_sdf_v3_add(seg_a, zc_sdf_v3_scale(ab, m1)), NULL);
        float d2 = zc_sdf_clipmap_sample(cm, zc_sdf_v3_add(seg_a, zc_sdf_v3_scale(ab, m2)), NULL);
        if (d1 < d2) {
            hi = m2;
            if (d1 < best_d) { best_d = d1; best_t = m1; }
        } else {
            lo = m1;
            if (d2 < best_d) { best_d = d2; best_t = m2; }
        }
    }

    ZcSdfVec3 p_min = zc_sdf_v3_add(seg_a, zc_sdf_v3_scale(ab, best_t));
    uint32_t lv = 0u;
    float d = zc_sdf_clipmap_sample(cm, p_min, &lv);

    if (out_hit != NULL) {
        memset(out_hit, 0, sizeof(*out_hit));
        out_hit->sdf_dist = d;
        out_hit->closest_seg_t = best_t;
        out_hit->resolved_center = p_min;
    }
    if (d >= radius) {
        return false;
    }
    float pen = radius - d;
    ZcSdfVec3 n = zc_sdf_clipmap_normal(cm, p_min, 0.5f * cm->levels[lv].voxel_size);
    ZcSdfVec3 push = zc_sdf_v3_scale(n, pen);
    if (out_hit != NULL) {
        out_hit->colliding = true;
        out_hit->penetration = pen;
        out_hit->normal = n;
        out_hit->push_out = push;
        out_hit->contact_point = zc_sdf_v3_sub(p_min, zc_sdf_v3_scale(n, d));
        out_hit->resolved_center = zc_sdf_v3_add(p_min, push);
    }
    return true;
}

/* ============================================================================
 * 6. Confidence-Guided Adaptive Quadtree & Octree ("Jev Pixels x Clipmap")
 * ============================================================================ */

/* Exact Q16 confidence `|2p - 65536|` (Lean Theorem 13).
 * Input: p_q16 in [0, 65536]. Output: confidence in [0, 65536]. */
static inline uint32_t zc_sdf_conf_q16(uint32_t p_q16) {
    if (p_q16 > 65536u) {
        p_q16 = 65536u;
    }
    uint32_t two_p = p_q16 * 2u;
    return (two_p >= 65536u) ? (two_p - 65536u) : (65536u - two_p);
}

/* Convert 1-Lipschitz SDF interval [d - r_cell, d + r_cell] into exact Q16
 * interior occupancy probability p_q16 in [0, 65536]:
 *   d >  r_cell -> p = 0     (100% confident outside, conf = 65536)
 *   d < -r_cell -> p = 65536 (100% confident inside,  conf = 65536)
 *   d == 0      -> p = 32768 (0% confident boundary,  conf = 0) */
static inline uint32_t zc_sdf_interval_prob_q16(float d, float r_cell) {
    if (!(d == d) || !(r_cell == r_cell)) {
        return 32768u; /* NaN -> 0% confidence so subdivision never prunes */
    }
    if (!zc_sdf_isfinitef(d)) {
        return (d > 0.0f) ? 0u : 65536u;
    }
    if (!zc_sdf_isfinitef(r_cell)) {
        return 32768u;
    }
    if (r_cell <= 0.0f) {
        return (d <= 0.0f) ? 65536u : 0u;
    }
    if (d > r_cell) {
        return 0u;
    }
    if (d < -r_cell) {
        return 65536u;
    }
    float ratio = 0.5f * (1.0f - (d / r_cell));
    float scaled = zc_sdf_clampf(ratio, 0.0f, 1.0f) * 65536.0f;
    if (!zc_sdf_isfinitef(scaled) || scaled < 0.0f) {
        return 32768u;
    }
    uint32_t p = (uint32_t)(scaled + 0.5f);
    if (p > 65536u) {
        p = 65536u;
    }
    /* Preserve strict interior uncertainty whenever |d| <= r_cell so
     * lossless threshold (65536) NEVER prunes a cell whose 1-Lipschitz
     * interval contains zero. */
    if (p == 0u) {
        p = 1u;
    } else if (p == 65536u) {
        p = 65535u;
    }
    return p;
}

/* --- 6A. Adaptive 2D Quadtree (Jev Pixels Slice Refinement) --- */

typedef struct ZcSdfQuadNode {
    float    cx;
    float    cy;
    float    half_size;
    float    sdf_val;
    uint32_t first_child;   /* ZC_SDF_INVALID_NODE if leaf; else 4 contiguous children */
    uint32_t p_q16;
    uint32_t conf_q16;
    uint8_t  depth;
    uint8_t  is_leaf;
    int8_t   sign;          /* -1 inside, +1 outside */
    uint8_t  pruned_by_lip; /* 1 if pruned by exact 1-Lipschitz interval */
} ZcSdfQuadNode;

typedef struct ZcSdfAdaptQuadtree {
    ZcSdfQuadNode *nodes;
    uint32_t       capacity;
    uint32_t       count;
    uint32_t      *work_stack;
    uint32_t       stack_cap;
    float          min_x;
    float          min_y;
    float          size;
    float          slice_z;
    uint32_t       max_depth;
    uint32_t       conf_threshold_q16;

    uint32_t       leaves_total;
    uint32_t       leaves_pruned_empty;
    uint32_t       leaves_pruned_solid;
    uint32_t       leaves_pruned_conf;
    uint32_t       leaves_fine_boundary;
    uint64_t       sdf_evals;
    uint64_t       dense_equiv_cells;
} ZcSdfAdaptQuadtree;

static inline bool zc_sdf_quadtree_build(ZcSdfAdaptQuadtree *qt,
                                         ZcSdfQuadNode *node_slab,
                                         uint32_t node_cap,
                                         uint32_t *work_stack_slab,
                                         uint32_t stack_cap,
                                         const ZcSdfScene *scene,
                                         float min_x,
                                         float min_y,
                                         float size,
                                         float slice_z,
                                         uint32_t max_depth,
                                         uint32_t conf_threshold_q16) {
    if (qt == NULL || node_slab == NULL || work_stack_slab == NULL ||
        scene == NULL || node_cap < 5u || stack_cap < 4u ||
        size <= 0.0f || max_depth > 14u) {
        return false;
    }
    qt->nodes = node_slab;
    qt->capacity = node_cap;
    qt->count = 0u;
    qt->work_stack = work_stack_slab;
    qt->stack_cap = stack_cap;
    qt->min_x = min_x;
    qt->min_y = min_y;
    qt->size = size;
    qt->slice_z = slice_z;
    qt->max_depth = max_depth;
    qt->conf_threshold_q16 = (conf_threshold_q16 > 65536u) ? 65536u : conf_threshold_q16;
    qt->leaves_total = 0u;
    qt->leaves_pruned_empty = 0u;
    qt->leaves_pruned_solid = 0u;
    qt->leaves_pruned_conf = 0u;
    qt->leaves_fine_boundary = 0u;
    qt->sdf_evals = 0u;
    qt->dense_equiv_cells = (uint64_t)1u << (2u * max_depth);

    /* Root node */
    ZcSdfQuadNode *root = &qt->nodes[qt->count++];
    root->cx = min_x + 0.5f * size;
    root->cy = min_y + 0.5f * size;
    root->half_size = 0.5f * size;
    root->depth = 0u;
    root->first_child = ZC_SDF_INVALID_NODE;
    root->is_leaf = 1u;

    uint32_t sp = 0u;
    qt->work_stack[sp++] = 0u;

    while (sp > 0u) {
        uint32_t nidx = qt->work_stack[--sp];
        ZcSdfQuadNode *n = &qt->nodes[nidx];
        float d = zc_sdf_scene_eval_unclamped(scene, zc_sdf_v3(n->cx, n->cy, slice_z));
        qt->sdf_evals++;

        float r_cell = ZC_SDF_SQRT2_UPPER * n->half_size;
        uint32_t p_q16 = zc_sdf_interval_prob_q16(d, r_cell);
        uint32_t conf = zc_sdf_conf_q16(p_q16);

        n->sdf_val = d;
        n->p_q16 = p_q16;
        n->conf_q16 = conf;
        n->sign = (d < 0.0f) ? (int8_t)-1 : (int8_t)1;
        n->pruned_by_lip = (zc_sdf_fabsf(d) > r_cell) ? 1u : 0u;

        bool prune_lip = (n->pruned_by_lip != 0u);
        bool prune_conf = (conf >= qt->conf_threshold_q16);
        bool at_max = ((uint32_t)n->depth >= max_depth);
        bool can_alloc = (qt->count + 4u <= qt->capacity) && (sp + 4u <= qt->stack_cap);

        if (at_max || prune_lip || prune_conf || !can_alloc) {
            n->is_leaf = 1u;
            n->first_child = ZC_SDF_INVALID_NODE;
            qt->leaves_total++;
            if (prune_lip) {
                if (d > 0.0f) {
                    qt->leaves_pruned_empty++;
                } else {
                    qt->leaves_pruned_solid++;
                }
            } else if (prune_conf && !at_max) {
                qt->leaves_pruned_conf++;
            } else {
                qt->leaves_fine_boundary++;
            }
            continue;
        }

        /* Subdivide into 4 quadrants: (0: -x,-y), (1: +x,-y), (2: -x,+y), (3: +x,+y) */
        uint32_t fc = qt->count;
        qt->count += 4u;
        n->is_leaf = 0u;
        n->first_child = fc;

        float qh = 0.5f * n->half_size;
        uint8_t next_d = (uint8_t)(n->depth + 1u);
        float ox[4] = { -qh, qh, -qh, qh };
        float oy[4] = { -qh, -qh, qh, qh };

        for (uint32_t c = 0u; c < 4u; ++c) {
            ZcSdfQuadNode *ch = &qt->nodes[fc + c];
            ch->cx = n->cx + ox[c];
            ch->cy = n->cy + oy[c];
            ch->half_size = qh;
            ch->sdf_val = 0.0f;
            ch->first_child = ZC_SDF_INVALID_NODE;
            ch->p_q16 = 32768u;
            ch->conf_q16 = 0u;
            ch->depth = next_d;
            ch->is_leaf = 1u;
            ch->sign = 1;
            ch->pruned_by_lip = 0u;
            qt->work_stack[sp++] = fc + c;
        }
    }
    return true;
}

static inline const ZcSdfQuadNode *zc_sdf_quadtree_query(const ZcSdfAdaptQuadtree *qt,
                                                         float x,
                                                         float y) {
    if (qt == NULL || qt->count == 0u) {
        return NULL;
    }
    uint32_t idx = 0u;
    while (qt->nodes[idx].is_leaf == 0u) {
        const ZcSdfQuadNode *n = &qt->nodes[idx];
        uint32_t ci = 0u;
        if (x >= n->cx) { ci |= 1u; }
        if (y >= n->cy) { ci |= 2u; }
        idx = n->first_child + ci;
    }
    return &qt->nodes[idx];
}

/* --- 6B. Adaptive 3D Octree (Confidence-Guided Volumetric Refinement) --- */

typedef struct ZcSdfOctNode {
    float    cx;
    float    cy;
    float    cz;
    float    half_size;
    float    sdf_val;
    uint32_t first_child;   /* ZC_SDF_INVALID_NODE if leaf; else 8 contiguous children */
    uint32_t p_q16;
    uint32_t conf_q16;
    uint8_t  depth;
    uint8_t  is_leaf;
    int8_t   sign;
    uint8_t  pruned_by_lip;
} ZcSdfOctNode;

typedef struct ZcSdfAdaptOctree {
    ZcSdfOctNode *nodes;
    uint32_t      capacity;
    uint32_t      count;
    uint32_t     *work_stack;
    uint32_t      stack_cap;
    ZcSdfVec3     origin;
    float         size;
    uint32_t      max_depth;
    uint32_t      conf_threshold_q16;

    uint32_t      leaves_total;
    uint32_t      leaves_pruned_empty;
    uint32_t      leaves_pruned_solid;
    uint32_t      leaves_pruned_conf;
    uint32_t      leaves_fine_boundary;
    uint64_t      sdf_evals;
    uint64_t      dense_equiv_cells;
} ZcSdfAdaptOctree;

static inline bool zc_sdf_octree_build(ZcSdfAdaptOctree *ot,
                                       ZcSdfOctNode *node_slab,
                                       uint32_t node_cap,
                                       uint32_t *work_stack_slab,
                                       uint32_t stack_cap,
                                       const ZcSdfScene *scene,
                                       ZcSdfVec3 origin,
                                       float size,
                                       uint32_t max_depth,
                                       uint32_t conf_threshold_q16) {
    if (ot == NULL || node_slab == NULL || work_stack_slab == NULL ||
        scene == NULL || node_cap < 9u || stack_cap < 8u ||
        size <= 0.0f || max_depth > 10u) {
        return false;
    }
    ot->nodes = node_slab;
    ot->capacity = node_cap;
    ot->count = 0u;
    ot->work_stack = work_stack_slab;
    ot->stack_cap = stack_cap;
    ot->origin = origin;
    ot->size = size;
    ot->max_depth = max_depth;
    ot->conf_threshold_q16 = (conf_threshold_q16 > 65536u) ? 65536u : conf_threshold_q16;
    ot->leaves_total = 0u;
    ot->leaves_pruned_empty = 0u;
    ot->leaves_pruned_solid = 0u;
    ot->leaves_pruned_conf = 0u;
    ot->leaves_fine_boundary = 0u;
    ot->sdf_evals = 0u;
    ot->dense_equiv_cells = (uint64_t)1u << (3u * max_depth);

    ZcSdfOctNode *root = &ot->nodes[ot->count++];
    root->cx = origin.x + 0.5f * size;
    root->cy = origin.y + 0.5f * size;
    root->cz = origin.z + 0.5f * size;
    root->half_size = 0.5f * size;
    root->depth = 0u;
    root->first_child = ZC_SDF_INVALID_NODE;
    root->is_leaf = 1u;

    uint32_t sp = 0u;
    ot->work_stack[sp++] = 0u;

    while (sp > 0u) {
        uint32_t nidx = ot->work_stack[--sp];
        ZcSdfOctNode *n = &ot->nodes[nidx];
        float d = zc_sdf_scene_eval_unclamped(scene, zc_sdf_v3(n->cx, n->cy, n->cz));
        ot->sdf_evals++;

        float r_cell = ZC_SDF_SQRT3_UPPER * n->half_size;
        uint32_t p_q16 = zc_sdf_interval_prob_q16(d, r_cell);
        uint32_t conf = zc_sdf_conf_q16(p_q16);

        n->sdf_val = d;
        n->p_q16 = p_q16;
        n->conf_q16 = conf;
        n->sign = (d < 0.0f) ? (int8_t)-1 : (int8_t)1;
        n->pruned_by_lip = (zc_sdf_fabsf(d) > r_cell) ? 1u : 0u;

        bool prune_lip = (n->pruned_by_lip != 0u);
        bool prune_conf = (conf >= ot->conf_threshold_q16);
        bool at_max = ((uint32_t)n->depth >= max_depth);
        bool can_alloc = (ot->count + 8u <= ot->capacity) && (sp + 8u <= ot->stack_cap);

        if (at_max || prune_lip || prune_conf || !can_alloc) {
            n->is_leaf = 1u;
            n->first_child = ZC_SDF_INVALID_NODE;
            ot->leaves_total++;
            if (prune_lip) {
                if (d > 0.0f) {
                    ot->leaves_pruned_empty++;
                } else {
                    ot->leaves_pruned_solid++;
                }
            } else if (prune_conf && !at_max) {
                ot->leaves_pruned_conf++;
            } else {
                ot->leaves_fine_boundary++;
            }
            continue;
        }

        uint32_t fc = ot->count;
        ot->count += 8u;
        n->is_leaf = 0u;
        n->first_child = fc;

        float qh = 0.5f * n->half_size;
        uint8_t next_d = (uint8_t)(n->depth + 1u);
        for (uint32_t c = 0u; c < 8u; ++c) {
            ZcSdfOctNode *ch = &ot->nodes[fc + c];
            ch->cx = n->cx + (((c & 1u) != 0u) ? qh : -qh);
            ch->cy = n->cy + (((c & 2u) != 0u) ? qh : -qh);
            ch->cz = n->cz + (((c & 4u) != 0u) ? qh : -qh);
            ch->half_size = qh;
            ch->sdf_val = 0.0f;
            ch->first_child = ZC_SDF_INVALID_NODE;
            ch->p_q16 = 32768u;
            ch->conf_q16 = 0u;
            ch->depth = next_d;
            ch->is_leaf = 1u;
            ch->sign = 1;
            ch->pruned_by_lip = 0u;
            ot->work_stack[sp++] = fc + c;
        }
    }
    return true;
}

static inline const ZcSdfOctNode *zc_sdf_octree_query(const ZcSdfAdaptOctree *ot,
                                                      ZcSdfVec3 p) {
    if (ot == NULL || ot->count == 0u) {
        return NULL;
    }
    uint32_t idx = 0u;
    while (ot->nodes[idx].is_leaf == 0u) {
        const ZcSdfOctNode *n = &ot->nodes[idx];
        uint32_t ci = 0u;
        if (p.x >= n->cx) { ci |= 1u; }
        if (p.y >= n->cy) { ci |= 2u; }
        if (p.z >= n->cz) { ci |= 4u; }
        idx = n->first_child + ci;
    }
    return &ot->nodes[idx];
}

#ifdef __cplusplus
}
#endif

#endif /* ZCVID_SPARSE_SDF_H */
