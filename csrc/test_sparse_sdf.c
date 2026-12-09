/*
 * test_sparse_sdf.c — End-to-End Verification & Real Benchmarks for ZC Wave 4
 *                     Flagship 2 (`csrc/zcvid_sparse_sdf.h`: Dynamic 1-Lipschitz
 *                     Sparse Brick Clipmap SDF + Confidence-Guided Adaptive
 *                     Quadtree/Octree Refinement)
 *
 * Strict ISO C11 Guarantees:
 *   - ZERO malloc/calloc/realloc/free (verified via -Wl,--wrap=malloc,...)
 *   - Compiles cleanly with:
 *       -std=c11 -O3 -Wall -Wextra -Werror -Wpedantic -Wvla -Wshadow
 *       -Wstrict-prototypes -UNDEBUG
 *   - Portable across Linux GCC/Clang, macOS ARM64 Clang, Windows MSVC & MinGW
 */

#if !defined(_WIN32) && !defined(_POSIX_C_SOURCE)
#define _POSIX_C_SOURCE 200809L
#endif

#include "zcvid_sparse_sdf.h"

#include <assert.h>
#include <stdio.h>
#include <time.h>

#if defined(_WIN32)
#ifndef WIN32_LEAN_AND_MEAN
#define WIN32_LEAN_AND_MEAN
#endif
#include <windows.h>
#endif

/* ============================================================================
 * Portable High-Resolution Monotonic Timer (Linux / macOS / Windows)
 * ============================================================================ */

static double zc_test_now_ns(void) {
#if defined(_WIN32)
    LARGE_INTEGER freq;
    LARGE_INTEGER cnt;
    QueryPerformanceFrequency(&freq);
    QueryPerformanceCounter(&cnt);
    return ((double)cnt.QuadPart * 1e9) / (double)freq.QuadPart;
#elif defined(CLOCK_MONOTONIC)
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return ((double)ts.tv_sec * 1e9) + (double)ts.tv_nsec;
#else
    return ((double)clock() / (double)CLOCKS_PER_SEC) * 1e9;
#endif
}

/* ============================================================================
 * Static Zero-Malloc Arenas (BSS — keeps stack tiny for Windows 1 MB stack)
 * ============================================================================ */

#define TEST_MAX_EDITS      64u
#define TEST_BVH_CAP        (2u * TEST_MAX_EDITS)
#define TEST_NUM_LEVELS     4u
#define TEST_GRID_DIM       16u
#define TEST_LEVEL_BRICKS   (TEST_GRID_DIM * TEST_GRID_DIM * TEST_GRID_DIM)
#define TEST_TOTAL_ENTRIES  (TEST_NUM_LEVELS * TEST_LEVEL_BRICKS)
#define TEST_POOL_CAP       4096u

#define TEST_QT_NODE_CAP    32768u
#define TEST_QT_STACK_CAP   4096u
#define TEST_OT_NODE_CAP    131072u
#define TEST_OT_STACK_CAP   16384u

static ZcSdfEdit       g_edits[TEST_MAX_EDITS];
static ZcSdfBvhNode    g_bvh_nodes[TEST_BVH_CAP];
static uint32_t        g_bvh_order[TEST_MAX_EDITS];
static uint32_t        g_query_scratch[TEST_MAX_EDITS];

static ZcSdfBrick      g_pool_a_bricks[TEST_POOL_CAP];
static uint32_t        g_pool_a_free[TEST_POOL_CAP];
static ZcSdfBrickEntry g_entries_a[TEST_TOTAL_ENTRIES];

static ZcSdfBrick      g_pool_b_bricks[TEST_POOL_CAP];
static uint32_t        g_pool_b_free[TEST_POOL_CAP];
static ZcSdfBrickEntry g_entries_b[TEST_TOTAL_ENTRIES];

static ZcSdfQuadNode   g_qt_nodes[TEST_QT_NODE_CAP];
static uint32_t        g_qt_stack[TEST_QT_STACK_CAP];

static ZcSdfOctNode    g_ot_nodes[TEST_OT_NODE_CAP];
static uint32_t        g_ot_stack[TEST_OT_STACK_CAP];

static ZcSdfScene      g_scene;
static ZcSdfBrickPool  g_pool_a;
static ZcSdfBrickPool  g_pool_b;
static ZcSdfClipmap    g_cm_inc;
static ZcSdfClipmap    g_cm_ref;
static ZcSdfAdaptQuadtree g_qt;
static ZcSdfAdaptOctree   g_ot;

/* ============================================================================
 * Helper: Build Representative Dynamic Tropical CSG Scene
 * ============================================================================ */

static void build_test_scene(ZcSdfScene *sc,
                             uint32_t *out_tunnel_edit,
                             uint32_t *out_mover_edit,
                             uint32_t *out_crater_edit) {
    bool ok = zc_sdf_scene_init(sc, g_edits, TEST_MAX_EDITS,
                                g_bvh_nodes, TEST_BVH_CAP,
                                g_bvh_order, g_query_scratch);
    assert(ok);

    /* Base terrain/structure: central box + spheres + smooth-unioned organic arches */
    (void)zc_sdf_scene_add_edit(sc, ZC_SDF_PRIM_BOX, ZC_SDF_OP_UNION,
                                zc_sdf_v3(0.0f, -2.0f, 0.0f),
                                zc_sdf_v3(8.0f, 1.5f, 8.0f), 0.0f, 0.0f);
    (void)zc_sdf_scene_add_edit(sc, ZC_SDF_PRIM_SPHERE, ZC_SDF_OP_UNION,
                                zc_sdf_v3(-3.0f, 1.2f, -2.5f),
                                zc_sdf_v3(0.0f, 0.0f, 0.0f), 2.4f, 0.0f);
    (void)zc_sdf_scene_add_edit(sc, ZC_SDF_PRIM_SPHERE, ZC_SDF_OP_SMOOTH_UNION,
                                zc_sdf_v3(-0.6f, 1.5f, -2.0f),
                                zc_sdf_v3(0.0f, 0.0f, 0.0f), 1.8f, 0.8f);
    (void)zc_sdf_scene_add_edit(sc, ZC_SDF_PRIM_BOX, ZC_SDF_OP_UNION,
                                zc_sdf_v3(4.2f, 1.0f, 3.0f),
                                zc_sdf_v3(2.2f, 2.5f, 2.2f), 0.0f, 0.0f);
    (void)zc_sdf_scene_add_edit(sc, ZC_SDF_PRIM_CAPSULE, ZC_SDF_OP_SMOOTH_UNION,
                                zc_sdf_v3(-3.0f, 2.0f, 3.5f),
                                zc_sdf_v3(3.5f, 2.5f, 3.0f), 0.9f, 0.6f);

    /* Additional distant landmarks visible in coarser clipmap levels (L1..L3) */
    (void)zc_sdf_scene_add_edit(sc, ZC_SDF_PRIM_SPHERE, ZC_SDF_OP_UNION,
                                zc_sdf_v3(22.0f, 4.0f, -18.0f),
                                zc_sdf_v3(0.0f, 0.0f, 0.0f), 6.0f, 0.0f);
    (void)zc_sdf_scene_add_edit(sc, ZC_SDF_PRIM_BOX, ZC_SDF_OP_UNION,
                                zc_sdf_v3(-26.0f, -4.0f, 20.0f),
                                zc_sdf_v3(5.0f, 7.0f, 5.0f), 0.0f, 0.0f);
    (void)zc_sdf_scene_add_edit(sc, ZC_SDF_PRIM_CAPSULE, ZC_SDF_OP_UNION,
                                zc_sdf_v3(-45.0f, -10.0f, -40.0f),
                                zc_sdf_v3(-35.0f, 12.0f, -35.0f), 4.5f, 0.0f);
    (void)zc_sdf_scene_add_edit(sc, ZC_SDF_PRIM_SPHERE, ZC_SDF_OP_UNION,
                                zc_sdf_v3(60.0f, 8.0f, 55.0f),
                                zc_sdf_v3(0.0f, 0.0f, 0.0f), 11.0f, 0.0f);

    /* Dynamic edit A: Subtracted capsule tunnel bored through the box */
    uint32_t tunnel_id = zc_sdf_scene_add_edit(
        sc, ZC_SDF_PRIM_CAPSULE, ZC_SDF_OP_SUBTRACT,
        zc_sdf_v3(1.5f, 0.5f, 3.0f),
        zc_sdf_v3(7.0f, 0.5f, 3.0f), 1.15f, 0.0f);

    /* Dynamic edit B: Movable smooth-unioned orb */
    uint32_t mover_id = zc_sdf_scene_add_edit(
        sc, ZC_SDF_PRIM_SPHERE, ZC_SDF_OP_SMOOTH_UNION,
        zc_sdf_v3(-5.0f, 0.5f, 4.0f),
        zc_sdf_v3(0.0f, 0.0f, 0.0f), 1.35f, 0.65f);

    /* Dynamic edit C: Smooth-subtracted crater in the floor */
    uint32_t crater_id = zc_sdf_scene_add_edit(
        sc, ZC_SDF_PRIM_SPHERE, ZC_SDF_OP_SMOOTH_SUBTRACT,
        zc_sdf_v3(0.0f, -0.5f, 0.0f),
        zc_sdf_v3(0.0f, 0.0f, 0.0f), 1.6f, 0.5f);

    /* Extra static pillars to make BVH pruning work across 20 edits */
    for (uint32_t i = 0u; i < 8u; ++i) {
        float px = -7.0f + (float)i * 2.0f;
        float pz = -6.5f;
        (void)zc_sdf_scene_add_edit(sc, ZC_SDF_PRIM_SPHERE, ZC_SDF_OP_UNION,
                                    zc_sdf_v3(px, -0.4f, pz),
                                    zc_sdf_v3(0.0f, 0.0f, 0.0f), 0.7f, 0.0f);
    }

    if (out_tunnel_edit != NULL) { *out_tunnel_edit = tunnel_id; }
    if (out_mover_edit != NULL)  { *out_mover_edit  = mover_id;  }
    if (out_crater_edit != NULL) { *out_crater_edit = crater_id; }
}

/* Assert 100% bit-exact parity across ALL levels and ALL bricks of two clipmaps. */
static void assert_clipmaps_bit_exact(const ZcSdfClipmap *a, const ZcSdfClipmap *b) {
    assert(a->num_levels == b->num_levels);
    assert(a->grid_dim == b->grid_dim);
    assert(a->pool->allocated == b->pool->allocated);

    for (uint32_t lv = 0u; lv < a->num_levels; ++lv) {
        const ZcSdfClipmapLevel *la = &a->levels[lv];
        const ZcSdfClipmapLevel *lb = &b->levels[lv];
        assert(la->bricks_allocated == lb->bricks_allocated);
        assert(la->bricks_pruned_pos == lb->bricks_pruned_pos);
        assert(la->bricks_pruned_neg == lb->bricks_pruned_neg);

        for (uint32_t i = 0u; i < la->brick_count; ++i) {
            const ZcSdfBrickEntry *ea = &la->entries[i];
            const ZcSdfBrickEntry *eb = &lb->entries[i];
            assert(ea->state == eb->state);
            assert(ea->center_q8 == eb->center_q8);
            if (ea->state == (uint8_t)ZC_SDF_BRICK_ALLOCATED) {
                assert(ea->pool_slot < a->pool->capacity);
                assert(eb->pool_slot < b->pool->capacity);
                int cmp = memcmp(a->pool->bricks[ea->pool_slot].voxels,
                                 b->pool->bricks[eb->pool_slot].voxels,
                                 ZC_SDF_BRICK_VOXELS);
                assert(cmp == 0);
            }
        }
    }
}

/* ============================================================================
 * Test 1: Zero-<math.h> Primitives, 3D Morton Bijection & Tropical CSG Laws
 * ============================================================================ */

static void test_math_morton_and_tropical_csg(void) {
    /* Deterministic sqrt accuracy without <math.h> */
    const float vals[] = { 0.0f, 1.0e-34f, 1.0e-6f, 0.25f, 1.0f, 2.0f, 3.0f, 144.0f, 1.0e12f, 1.0e32f };
    const float refs[] = { 0.0f, 1.0e-17f, 1.0e-3f, 0.5f,  1.0f, 1.41421356f, 1.73205081f, 12.0f, 1.0e6f, 1.0e16f };
    for (uint32_t i = 0u; i < (uint32_t)(sizeof(vals) / sizeof(vals[0])); ++i) {
        float got = zc_sdf_sqrtf(vals[i]);
        float err = zc_sdf_fabsf(got - refs[i]);
        float tol = (refs[i] > 0.0f) ? (refs[i] * 1.0e-5f) : 0.0f;
        assert(err <= tol);
    }

    /* 3D Morton encode/decode bijection on full 16^3 grid + 10-bit extremes */
    for (uint32_t z = 0u; z < 16u; ++z) {
        for (uint32_t y = 0u; y < 16u; ++y) {
            for (uint32_t x = 0u; x < 16u; ++x) {
                uint32_t code = zc_sdf_morton3_encode(x, y, z);
                assert(code < 4096u);
                uint32_t dx = 0u, dy = 0u, dz = 0u;
                zc_sdf_morton3_decode(code, &dx, &dy, &dz);
                assert(dx == x && dy == y && dz == z);
            }
        }
    }
    {
        uint32_t code = zc_sdf_morton3_encode(1023u, 511u, 777u);
        uint32_t dx = 0u, dy = 0u, dz = 0u;
        zc_sdf_morton3_decode(code, &dx, &dy, &dz);
        assert(dx == 1023u && dy == 511u && dz == 777u);
    }

    /* Tropical smin exact far-field identity & tight deformation band */
    for (int32_t ia = -20; ia <= 20; ++ia) {
        for (int32_t ib = -20; ib <= 20; ++ib) {
            float a = (float)ia * 0.25f;
            float b = (float)ib * 0.25f;
            float k = 1.2f;
            float sm = zc_sdf_smin(a, b, k);
            float mn = zc_sdf_minf(a, b);
            assert(sm <= mn + 1.0e-6f);
            assert(sm >= mn - 0.25f * k - 1.0e-6f);
            if (b - a >= k) {
                assert(sm == a);
            }
            if (a - b >= k) {
                assert(sm == b);
            }
        }
    }

    /* Exact Q16 confidence properties matching Lean Theorem 13 */
    assert(zc_sdf_conf_q16(0u) == 65536u);
    assert(zc_sdf_conf_q16(65536u) == 65536u);
    assert(zc_sdf_conf_q16(32768u) == 0u);
    for (uint32_t p = 0u; p <= 65536u; p += 257u) {
        uint32_t c = zc_sdf_conf_q16(p);
        assert(c <= 65536u);
        assert(zc_sdf_conf_q16(65536u - p) == c);
    }

    printf("[PASS] Test 1 — Zero-<math.h> primitives, 3D Morton bijection & tropical CSG laws\n");
}

/* ============================================================================
 * Test 2: 1-Lipschitz Exact Empty-Brick Pruning vs Exhaustive 512-Voxel Scan
 * ============================================================================ */

static void test_lipschitz_empty_brick_pruning(void) {
    uint32_t tunnel_id = 0u, mover_id = 0u, crater_id = 0u;
    build_test_scene(&g_scene, &tunnel_id, &mover_id, &crater_id);

    assert(zc_sdf_pool_init(&g_pool_a, g_pool_a_bricks, g_pool_a_free, TEST_POOL_CAP));
    assert(zc_sdf_clipmap_init(&g_cm_inc, &g_pool_a, TEST_NUM_LEVELS, TEST_GRID_DIM,
                               0.1875f, zc_sdf_v3(0.0f, 0.0f, 0.0f),
                               g_entries_a, TEST_TOTAL_ENTRIES));

    double t0 = zc_test_now_ns();
    zc_sdf_clipmap_rebuild_all(&g_cm_inc, &g_scene);
    double t1 = zc_test_now_ns();
    double rebuild_ms = (t1 - t0) * 1.0e-6;

    /* Exhaustively scan ALL 4096 bricks (2,097,152 voxels!) on Level 0 against
     * brute-force `zc_sdf_scene_eval_narrow_ref`:
     *   - Every EMPTY_POS brick MUST have 100% voxels strictly > 0
     *   - Every EMPTY_NEG brick MUST have 100% voxels strictly < 0
     *   - Every ALLOCATED brick MUST match brute-force int8_t bit-for-bit! */
    const ZcSdfClipmapLevel *l0 = &g_cm_inc.levels[0];
    uint64_t verified_pruned_voxels = 0u;
    uint64_t verified_active_voxels = 0u;

    for (uint32_t bz = 0u; bz < l0->grid_dim; ++bz) {
        for (uint32_t by = 0u; by < l0->grid_dim; ++by) {
            for (uint32_t bx = 0u; bx < l0->grid_dim; ++bx) {
                uint32_t mcode = zc_sdf_morton3_encode(bx, by, bz);
                const ZcSdfBrickEntry *e = &l0->entries[mcode];
                float h = l0->voxel_size;
                ZcSdfVec3 bmin = zc_sdf_v3(l0->origin.x + (float)bx * l0->brick_size,
                                           l0->origin.y + (float)by * l0->brick_size,
                                           l0->origin.z + (float)bz * l0->brick_size);

                uint32_t vidx = 0u;
                for (uint32_t lz = 0u; lz < ZC_SDF_BRICK_DIM; ++lz) {
                    float pz = bmin.z + ((float)lz + 0.5f) * h;
                    for (uint32_t ly = 0u; ly < ZC_SDF_BRICK_DIM; ++ly) {
                        float py = bmin.y + ((float)ly + 0.5f) * h;
                        for (uint32_t lx = 0u; lx < ZC_SDF_BRICK_DIM; ++lx) {
                            float px = bmin.x + ((float)lx + 0.5f) * h;
                            float ref_d = zc_sdf_scene_eval_narrow_ref(
                                &g_scene, zc_sdf_v3(px, py, pz), l0->band_eval);
                            if (e->state == (uint8_t)ZC_SDF_BRICK_EMPTY_POS) {
                                assert(ref_d > 0.0f);
                                verified_pruned_voxels++;
                            } else if (e->state == (uint8_t)ZC_SDF_BRICK_EMPTY_NEG) {
                                assert(ref_d < 0.0f);
                                verified_pruned_voxels++;
                            } else {
                                assert(e->state == (uint8_t)ZC_SDF_BRICK_ALLOCATED);
                                int8_t ref_q = zc_sdf_quantize_i8(ref_d, l0->band_store);
                                int8_t got_q = g_pool_a.bricks[e->pool_slot].voxels[vidx];
                                assert(got_q == ref_q);
                                verified_active_voxels++;
                            }
                            vidx++;
                        }
                    }
                }
            }
        }
    }

    assert(verified_pruned_voxels + verified_active_voxels ==
           (uint64_t)TEST_LEVEL_BRICKS * ZC_SDF_BRICK_VOXELS);

    uint32_t total_bricks = TEST_NUM_LEVELS * TEST_LEVEL_BRICKS;
    uint32_t total_alloc = g_pool_a.allocated;
    uint32_t total_pruned = total_bricks - total_alloc;
    double pruned_pct = (100.0 * (double)total_pruned) / (double)total_bricks;
    uint64_t virtual_voxels = (uint64_t)1024u * 1024u * 1024u;
    uint64_t pool_bytes = (uint64_t)total_alloc * ZC_SDF_BRICK_VOXELS;
    double virtual_mem_reduction = (double)virtual_voxels / (double)(pool_bytes > 0u ? pool_bytes : 1u);

    assert(total_alloc > 50u);
    assert(pruned_pct > 75.0);

    printf("BENCH_W4|sparse_clipmap_build|levels=%u|total_bricks=%u|alloc_bricks=%u|"
           "pruned_pct=%.2f|pool_kb=%.1f|virtual_1024_3_savings=%.1fx|rebuild_ms=%.3f\n",
           TEST_NUM_LEVELS, total_bricks, total_alloc, pruned_pct,
           (double)pool_bytes / 1024.0, virtual_mem_reduction, rebuild_ms);
    printf("[PASS] Test 2 — 1-Lipschitz empty-brick pruning verified 100%% identical to "
           "exhaustive 2,097,152-voxel scan (0 false prunes, %.2f%% bricks pruned)\n",
           pruned_pct);
}

/* ============================================================================
 * Test 3: Non-Destructive Dynamic Edit Tree + Bit-Exact Incremental Updates
 * ============================================================================ */

static void test_incremental_dirty_brick_updates(void) {
    uint32_t tunnel_id = 0u, mover_id = 0u, crater_id = 0u;
    build_test_scene(&g_scene, &tunnel_id, &mover_id, &crater_id);

    assert(zc_sdf_pool_init(&g_pool_a, g_pool_a_bricks, g_pool_a_free, TEST_POOL_CAP));
    assert(zc_sdf_clipmap_init(&g_cm_inc, &g_pool_a, TEST_NUM_LEVELS, TEST_GRID_DIM,
                               0.1875f, zc_sdf_v3(0.0f, 0.0f, 0.0f),
                               g_entries_a, TEST_TOTAL_ENTRIES));
    zc_sdf_clipmap_rebuild_all(&g_cm_inc, &g_scene);

    /* Measure full rebuild baseline */
    double t_full0 = zc_test_now_ns();
    assert(zc_sdf_pool_init(&g_pool_b, g_pool_b_bricks, g_pool_b_free, TEST_POOL_CAP));
    assert(zc_sdf_clipmap_init(&g_cm_ref, &g_pool_b, TEST_NUM_LEVELS, TEST_GRID_DIM,
                               0.1875f, zc_sdf_v3(0.0f, 0.0f, 0.0f),
                               g_entries_b, TEST_TOTAL_ENTRIES));
    zc_sdf_clipmap_rebuild_all(&g_cm_ref, &g_scene);
    double t_full1 = zc_test_now_ns();
    double full_rebuild_ms = (t_full1 - t_full0) * 1.0e-6;
    assert_clipmaps_bit_exact(&g_cm_inc, &g_cm_ref);

    /* Op 1: Move the subtracted capsule tunnel across the box */
    double t_inc0 = zc_test_now_ns();
    uint32_t dirty1 = zc_sdf_scene_move_edit(
        &g_scene, &g_cm_inc, tunnel_id,
        zc_sdf_v3(1.5f, 1.8f, 2.2f),
        zc_sdf_v3(7.0f, 1.8f, 3.6f), 1.05f, 0.0f);
    double t_inc1 = zc_test_now_ns();
    double inc_move_tunnel_ms = (t_inc1 - t_inc0) * 1.0e-6;

    assert(zc_sdf_pool_init(&g_pool_b, g_pool_b_bricks, g_pool_b_free, TEST_POOL_CAP));
    assert(zc_sdf_clipmap_init(&g_cm_ref, &g_pool_b, TEST_NUM_LEVELS, TEST_GRID_DIM,
                               0.1875f, zc_sdf_v3(0.0f, 0.0f, 0.0f),
                               g_entries_b, TEST_TOTAL_ENTRIES));
    zc_sdf_clipmap_rebuild_all(&g_cm_ref, &g_scene);
    assert_clipmaps_bit_exact(&g_cm_inc, &g_cm_ref);

    /* Op 2: Move the localized smooth-union orb to a new location (timed) */
    double t_orb0 = zc_test_now_ns();
    uint32_t dirty2 = zc_sdf_scene_move_edit(
        &g_scene, &g_cm_inc, mover_id,
        zc_sdf_v3(2.5f, 2.2f, -4.5f),
        zc_sdf_v3(0.0f, 0.0f, 0.0f), 1.25f, 0.7f);
    double t_orb1 = zc_test_now_ns();
    double inc_move_orb_ms = (t_orb1 - t_orb0) * 1.0e-6;

    assert(zc_sdf_pool_init(&g_pool_b, g_pool_b_bricks, g_pool_b_free, TEST_POOL_CAP));
    assert(zc_sdf_clipmap_init(&g_cm_ref, &g_pool_b, TEST_NUM_LEVELS, TEST_GRID_DIM,
                               0.1875f, zc_sdf_v3(0.0f, 0.0f, 0.0f),
                               g_entries_b, TEST_TOTAL_ENTRIES));
    zc_sdf_clipmap_rebuild_all(&g_cm_ref, &g_scene);
    assert_clipmaps_bit_exact(&g_cm_inc, &g_cm_ref);

    /* Op 3: Close the tunnel completely (non-destructive soft-delete, timed!) */
    double t_cls0 = zc_test_now_ns();
    uint32_t dirty3 = zc_sdf_scene_toggle_edit(&g_scene, &g_cm_inc, tunnel_id, false);
    double t_cls1 = zc_test_now_ns();
    double inc_close_ms = (t_cls1 - t_cls0) * 1.0e-6;
    assert(zc_sdf_pool_init(&g_pool_b, g_pool_b_bricks, g_pool_b_free, TEST_POOL_CAP));
    assert(zc_sdf_clipmap_init(&g_cm_ref, &g_pool_b, TEST_NUM_LEVELS, TEST_GRID_DIM,
                               0.1875f, zc_sdf_v3(0.0f, 0.0f, 0.0f),
                               g_entries_b, TEST_TOTAL_ENTRIES));
    zc_sdf_clipmap_rebuild_all(&g_cm_ref, &g_scene);
    assert_clipmaps_bit_exact(&g_cm_inc, &g_cm_ref);

    /* Op 4: Re-open the tunnel & resize smooth-subtract crater */
    uint32_t dirty4 = zc_sdf_scene_toggle_edit(&g_scene, &g_cm_inc, tunnel_id, true);
    uint32_t dirty5 = zc_sdf_scene_move_edit(
        &g_scene, &g_cm_inc, crater_id,
        zc_sdf_v3(1.2f, -0.4f, -1.0f),
        zc_sdf_v3(0.0f, 0.0f, 0.0f), 1.9f, 0.6f);

    assert(zc_sdf_pool_init(&g_pool_b, g_pool_b_bricks, g_pool_b_free, TEST_POOL_CAP));
    assert(zc_sdf_clipmap_init(&g_cm_ref, &g_pool_b, TEST_NUM_LEVELS, TEST_GRID_DIM,
                               0.1875f, zc_sdf_v3(0.0f, 0.0f, 0.0f),
                               g_entries_b, TEST_TOTAL_ENTRIES));
    zc_sdf_clipmap_rebuild_all(&g_cm_ref, &g_scene);
    assert_clipmaps_bit_exact(&g_cm_inc, &g_cm_ref);

    /* Op 5: Add a Tropical INTERSECT clipping volume & verify bit-exactness */
    uint32_t clip_id = zc_sdf_scene_add_edit(
        &g_scene, ZC_SDF_PRIM_BOX, ZC_SDF_OP_INTERSECT,
        zc_sdf_v3(0.0f, 0.0f, 0.0f),
        zc_sdf_v3(18.0f, 10.0f, 18.0f), 0.0f, 0.0f);
    assert(clip_id != ZC_SDF_INVALID_NODE);
    (void)zc_sdf_scene_move_edit(
        &g_scene, &g_cm_inc, clip_id,
        zc_sdf_v3(0.5f, 0.0f, -0.5f),
        zc_sdf_v3(16.0f, 9.0f, 16.0f), 0.0f, 0.0f);
    assert(zc_sdf_pool_init(&g_pool_b, g_pool_b_bricks, g_pool_b_free, TEST_POOL_CAP));
    assert(zc_sdf_clipmap_init(&g_cm_ref, &g_pool_b, TEST_NUM_LEVELS, TEST_GRID_DIM,
                               0.1875f, zc_sdf_v3(0.0f, 0.0f, 0.0f),
                               g_entries_b, TEST_TOTAL_ENTRIES));
    zc_sdf_clipmap_rebuild_all(&g_cm_ref, &g_scene);
    assert_clipmaps_bit_exact(&g_cm_inc, &g_cm_ref);

    /* Verify dirty brick fraction is tiny compared to full 16,384 bricks */
    uint32_t total_bricks = TEST_NUM_LEVELS * TEST_LEVEL_BRICKS;
    assert(dirty1 > 0u && dirty1 < total_bricks / 10u);
    assert(dirty2 > 0u && dirty2 < total_bricks / 10u);
    assert(dirty3 > 0u && dirty3 < total_bricks / 10u);
    assert(dirty4 > 0u && dirty4 < total_bricks / 10u);
    assert(dirty5 > 0u && dirty5 < total_bricks / 10u);

    double dirty_pct = (100.0 * (double)dirty3) / (double)total_bricks;
    double speedup_cls = full_rebuild_ms / (inc_close_ms > 1.0e-6 ? inc_close_ms : 1.0e-6);
    double speedup_tun = full_rebuild_ms / (inc_move_tunnel_ms > 1.0e-6 ? inc_move_tunnel_ms : 1.0e-6);

    printf("BENCH_W4|incremental_update|total_bricks=%u|dirty_close=%u|dirty_tunnel=%u|"
           "dirty_orb=%u|dirty_close_pct=%.2f|full_ms=%.3f|inc_close_ms=%.3f|"
           "inc_tunnel_ms=%.3f|inc_orb_ms=%.3f|speedup_close=%.1fx|speedup_tunnel=%.1fx\n",
           total_bricks, dirty3, dirty1, dirty2, dirty_pct,
           full_rebuild_ms, inc_close_ms, inc_move_tunnel_ms, inc_move_orb_ms,
           speedup_cls, speedup_tun);
    printf("[PASS] Test 3 — Incremental dirty-brick updates (move/smooth/close/reopen/intersect) "
           "verified 100%% BIT-EXACT vs full rebuild (close touched %u/%u bricks = %.2f%%, %.1fx speedup)\n",
           dirty3, total_bricks, dirty_pct, speedup_cls);
}

/* ============================================================================
 * Test 4: Direct SDF Physics (Zero Marching Cubes!)
 * ============================================================================ */

static void test_direct_sdf_physics(void) {
    /* Clean analytic physics scene: floor box (top at y = 0.0) + sphere at (0, 3.0, 0) r = 2.0 */
    assert(zc_sdf_scene_init(&g_scene, g_edits, TEST_MAX_EDITS,
                             g_bvh_nodes, TEST_BVH_CAP,
                             g_bvh_order, g_query_scratch));
    (void)zc_sdf_scene_add_edit(&g_scene, ZC_SDF_PRIM_BOX, ZC_SDF_OP_UNION,
                                zc_sdf_v3(0.0f, -2.0f, 0.0f),
                                zc_sdf_v3(10.0f, 2.0f, 10.0f), 0.0f, 0.0f);
    (void)zc_sdf_scene_add_edit(&g_scene, ZC_SDF_PRIM_SPHERE, ZC_SDF_OP_UNION,
                                zc_sdf_v3(4.0f, 3.0f, 0.0f),
                                zc_sdf_v3(0.0f, 0.0f, 0.0f), 2.0f, 0.0f);

    assert(zc_sdf_pool_init(&g_pool_a, g_pool_a_bricks, g_pool_a_free, TEST_POOL_CAP));
    assert(zc_sdf_clipmap_init(&g_cm_inc, &g_pool_a, TEST_NUM_LEVELS, TEST_GRID_DIM,
                               0.125f, zc_sdf_v3(0.0f, 0.0f, 0.0f),
                               g_entries_a, TEST_TOTAL_ENTRIES));
    zc_sdf_clipmap_rebuild_all(&g_cm_inc, &g_scene);

    /* 1. Floor normal & trilinear accuracy */
    uint32_t lv = 99u;
    float d_floor = zc_sdf_clipmap_sample(&g_cm_inc, zc_sdf_v3(-3.0f, 0.45f, 1.2f), &lv);
    assert(lv == 0u);
    assert(zc_sdf_fabsf(d_floor - 0.45f) < 0.03f);
    ZcSdfVec3 n_floor = zc_sdf_clipmap_normal(&g_cm_inc, zc_sdf_v3(-3.0f, 0.45f, 1.2f), 0.0f);
    assert(zc_sdf_fabsf(zc_sdf_v3_len(n_floor) - 1.0f) < 1.0e-4f);
    assert(n_floor.y > 0.995f);

    /* 2. Sphere surface normal accuracy */
    ZcSdfVec3 probe = zc_sdf_v3(4.0f + 1.5f, 3.0f + 1.5f, 0.0f);
    ZcSdfVec3 n_sph = zc_sdf_clipmap_normal(&g_cm_inc, probe, 0.0f);
    ZcSdfVec3 n_exp = zc_sdf_v3_normalize(zc_sdf_v3(1.5f, 1.5f, 0.0f));
    assert(zc_sdf_v3_dot(n_sph, n_exp) > 0.995f);

    /* 3. Direct sphere penetration & separation push-out on floor */
    ZcSdfCollisionHit hit;
    bool col = zc_sdf_collide_sphere(&g_cm_inc, zc_sdf_v3(-2.0f, 0.35f, 0.5f), 0.75f, &hit);
    assert(col && hit.colliding);
    assert(zc_sdf_fabsf(hit.penetration - 0.40f) < 0.03f);
    assert(hit.normal.y > 0.995f);
    float d_after = zc_sdf_clipmap_sample(&g_cm_inc, hit.resolved_center, NULL);
    assert(zc_sdf_fabsf(d_after - 0.75f) < 0.03f);

    /* 4. Direct sphere collision on curved sphere obstacle */
    bool col_sph = zc_sdf_collide_sphere(&g_cm_inc, zc_sdf_v3(4.0f + 2.2f, 3.0f, 0.0f), 0.5f, &hit);
    assert(col_sph && hit.colliding);
    assert(zc_sdf_fabsf(hit.penetration - 0.30f) < 0.03f);
    assert(hit.normal.x > 0.99f);
    float d_sph_after = zc_sdf_clipmap_sample(&g_cm_inc, hit.resolved_center, NULL);
    assert(zc_sdf_fabsf(d_sph_after - 0.5f) < 0.03f);

    /* 5. Non-colliding sphere returns false */
    assert(!zc_sdf_collide_sphere(&g_cm_inc, zc_sdf_v3(-2.0f, 2.0f, 0.0f), 0.5f, &hit));

    /* 6. Direct capsule penetration & push-out (tilted capsule hitting floor) */
    ZcSdfVec3 cap_a = zc_sdf_v3(-4.0f, 0.20f, 0.0f);
    ZcSdfVec3 cap_b = zc_sdf_v3(-2.5f, 1.80f, 0.0f);
    bool col_cap = zc_sdf_collide_capsule(&g_cm_inc, cap_a, cap_b, 0.50f, &hit);
    assert(col_cap && hit.colliding);
    assert(hit.closest_seg_t < 0.05f);
    assert(zc_sdf_fabsf(hit.penetration - 0.30f) < 0.03f);
    assert(hit.normal.y > 0.99f);
    ZcSdfVec3 cap_a_res = zc_sdf_v3_add(cap_a, hit.push_out);
    ZcSdfVec3 cap_b_res = zc_sdf_v3_add(cap_b, hit.push_out);
    ZcSdfCollisionHit hit2;
    (void)zc_sdf_collide_capsule(&g_cm_inc, cap_a_res, cap_b_res, 0.50f, &hit2);
    assert(hit2.sdf_dist >= 0.50f - 0.03f);

    /* 7. Benchmark direct SDF sphere collision throughput */
#if defined(ZC_SDF_FAST_SAN)
    const uint32_t iters = 20000u;
#else
    const uint32_t iters = 200000u;
#endif
    uint32_t hits = 0u;
    double tp0 = zc_test_now_ns();
    for (uint32_t i = 0u; i < iters; ++i) {
        float t = (float)(i & 1023u) * 0.005f - 2.5f;
        ZcSdfCollisionHit bh;
        if (zc_sdf_collide_sphere(&g_cm_inc, zc_sdf_v3(t, 0.35f, 0.25f), 0.6f, &bh)) {
            hits++;
        }
    }
    double tp1 = zc_test_now_ns();
    assert(hits == iters);
    double ns_per_query = (tp1 - tp0) / (double)iters;
    double m_qps = 1000.0 / (ns_per_query > 1.0e-6 ? ns_per_query : 1.0e-6);

    printf("BENCH_W4|direct_physics|sphere_queries=%u|ns_per_query=%.1f|m_queries_per_sec=%.2f\n",
           iters, ns_per_query, m_qps);
    printf("[PASS] Test 4 — Direct SDF physics (Zero Marching Cubes): trilinear query, "
           "normal, sphere & capsule push-out verified (%.1f ns/query, %.2f M/s)\n",
           ns_per_query, m_qps);
}

/* ============================================================================
 * Test 5: Confidence-Guided Adaptive Quadtree & Octree ("Jev Pixels x Clipmap")
 * ============================================================================ */

static void test_confidence_guided_adaptive_subdivision(void) {
    uint32_t tunnel_id = 0u, mover_id = 0u, crater_id = 0u;
    build_test_scene(&g_scene, &tunnel_id, &mover_id, &crater_id);

    /* --- 5A. Adaptive 2D Quadtree (max_depth = 8 -> 256x256 = 65,536 dense cells) --- */
    const float dom_min = -10.0f;
    const float dom_size = 20.0f;
    const float slice_z = 2.5f;
    const uint32_t qt_depth = 8u;

    double tq0 = zc_test_now_ns();
    bool ok_qt = zc_sdf_quadtree_build(&g_qt, g_qt_nodes, TEST_QT_NODE_CAP,
                                       g_qt_stack, TEST_QT_STACK_CAP,
                                       &g_scene, dom_min, dom_min, dom_size, slice_z,
                                       qt_depth, 65536u);
    double tq1 = zc_test_now_ns();
    assert(ok_qt);
    assert(g_qt.count < TEST_QT_NODE_CAP);

    /* Verify 100.00% sign & boundary fidelity against flat 256x256 dense scan */
    uint32_t res2d = 1u << qt_depth;
    float step2d = dom_size / (float)res2d;
    uint32_t matched_2d = 0u;
    for (uint32_t iy = 0u; iy < res2d; ++iy) {
        float py = dom_min + ((float)iy + 0.5f) * step2d;
        for (uint32_t ix = 0u; ix < res2d; ++ix) {
            float px = dom_min + ((float)ix + 0.5f) * step2d;
            float exact_d = zc_sdf_scene_eval_unclamped(&g_scene, zc_sdf_v3(px, py, slice_z));
            int8_t exact_sign = (exact_d < 0.0f) ? (int8_t)-1 : (int8_t)1;
            const ZcSdfQuadNode *leaf = zc_sdf_quadtree_query(&g_qt, px, py);
            assert(leaf != NULL);
            assert(leaf->sign == exact_sign);
            matched_2d++;
        }
    }
    assert(matched_2d == 65536u);

    double qt_savings = (double)g_qt.dense_equiv_cells / (double)g_qt.sdf_evals;
    assert(qt_savings > 8.0);

    /* Monotonicity sweep over Q16 confidence thresholds (matching Lean Theorem 13) */
    uint32_t qt_evals_65536 = (uint32_t)g_qt.sdf_evals;
    assert(zc_sdf_quadtree_build(&g_qt, g_qt_nodes, TEST_QT_NODE_CAP,
                                 g_qt_stack, TEST_QT_STACK_CAP,
                                 &g_scene, dom_min, dom_min, dom_size, slice_z,
                                 qt_depth, 49152u));
    uint32_t qt_evals_49152 = (uint32_t)g_qt.sdf_evals;
    assert(zc_sdf_quadtree_build(&g_qt, g_qt_nodes, TEST_QT_NODE_CAP,
                                 g_qt_stack, TEST_QT_STACK_CAP,
                                 &g_scene, dom_min, dom_min, dom_size, slice_z,
                                 qt_depth, 32768u));
    uint32_t qt_evals_32768 = (uint32_t)g_qt.sdf_evals;
    assert(zc_sdf_quadtree_build(&g_qt, g_qt_nodes, TEST_QT_NODE_CAP,
                                 g_qt_stack, TEST_QT_STACK_CAP,
                                 &g_scene, dom_min, dom_min, dom_size, slice_z,
                                 qt_depth, 16384u));
    uint32_t qt_evals_16384 = (uint32_t)g_qt.sdf_evals;

    assert(qt_evals_16384 <= qt_evals_32768);
    assert(qt_evals_32768 <= qt_evals_49152);
    assert(qt_evals_49152 <= qt_evals_65536);

    printf("BENCH_W4|adaptive_quadtree|dense_cells=%u|adaptive_evals=%u|savings=%.2fx|"
           "fidelity_pct=100.00|mono_sweep=%u/%u/%u/%u|build_ms=%.3f\n",
           65536u, qt_evals_65536, qt_savings,
           qt_evals_16384, qt_evals_32768, qt_evals_49152, qt_evals_65536,
           (tq1 - tq0) * 1.0e-6);

    /* --- 5B. Adaptive 3D Octree (max_depth = 6 -> 64^3 = 262,144 dense cells) --- */
    const uint32_t ot_depth = 6u;
    double to0 = zc_test_now_ns();
    bool ok_ot = zc_sdf_octree_build(&g_ot, g_ot_nodes, TEST_OT_NODE_CAP,
                                     g_ot_stack, TEST_OT_STACK_CAP,
                                     &g_scene,
                                     zc_sdf_v3(dom_min, dom_min, dom_min),
                                     dom_size, ot_depth, 65536u);
    double to1 = zc_test_now_ns();
    assert(ok_ot);
    assert(g_ot.count < TEST_OT_NODE_CAP);

    /* Verify 100.00% sign & boundary fidelity against flat 64^3 = 262,144 dense scan */
    uint32_t res3d = 1u << ot_depth;
    float step3d = dom_size / (float)res3d;
    uint32_t matched_3d = 0u;
    for (uint32_t iz = 0u; iz < res3d; ++iz) {
        float pz = dom_min + ((float)iz + 0.5f) * step3d;
        for (uint32_t iy = 0u; iy < res3d; ++iy) {
            float py = dom_min + ((float)iy + 0.5f) * step3d;
            for (uint32_t ix = 0u; ix < res3d; ++ix) {
                float px = dom_min + ((float)ix + 0.5f) * step3d;
                float exact_d = zc_sdf_scene_eval_unclamped(&g_scene, zc_sdf_v3(px, py, pz));
                int8_t exact_sign = (exact_d < 0.0f) ? (int8_t)-1 : (int8_t)1;
                const ZcSdfOctNode *leaf = zc_sdf_octree_query(&g_ot, zc_sdf_v3(px, py, pz));
                assert(leaf != NULL);
                assert(leaf->sign == exact_sign);
                matched_3d++;
            }
        }
    }
    assert(matched_3d == 262144u);

    double ot_savings = (double)g_ot.dense_equiv_cells / (double)g_ot.sdf_evals;
    assert(ot_savings > 5.0);

    uint32_t ot_evals_65536 = (uint32_t)g_ot.sdf_evals;
    assert(zc_sdf_octree_build(&g_ot, g_ot_nodes, TEST_OT_NODE_CAP,
                               g_ot_stack, TEST_OT_STACK_CAP,
                               &g_scene, zc_sdf_v3(dom_min, dom_min, dom_min),
                               dom_size, ot_depth, 32768u));
    uint32_t ot_evals_32768 = (uint32_t)g_ot.sdf_evals;
    assert(ot_evals_32768 <= ot_evals_65536);

    printf("BENCH_W4|adaptive_octree|dense_cells=%u|adaptive_evals=%u|savings=%.2fx|"
           "fidelity_pct=100.00|build_ms=%.3f\n",
           262144u, ot_evals_65536, ot_savings, (to1 - to0) * 1.0e-6);
    printf("[PASS] Test 5 — Confidence-guided adaptive Quadtree (%.2fx savings, 65,536/65,536 "
           "100%% fidelity) & Octree (%.2fx savings, 262,144/262,144 100%% fidelity)\n",
           qt_savings, ot_savings);
}

int main(void) {
    test_math_morton_and_tropical_csg();
    test_lipschitz_empty_brick_pruning();
    test_incremental_dirty_brick_updates();
    test_direct_sdf_physics();
    test_confidence_guided_adaptive_subdivision();
    printf("[ALL PASS] test_sparse_sdf.c verified 100%%.\n");
    return 0;
}
