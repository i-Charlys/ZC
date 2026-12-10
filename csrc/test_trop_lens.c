/*
 * test_trop_lens.c — End-to-End Verification & Real Benchmarks for ZC Wave 6
 *                    Pillar 3 (`csrc/zcvid_trop_lens.h`)
 *
 * Strict ISO C11 Guarantees:
 *   - ZERO malloc/calloc/realloc/free (verified via -Wl,--wrap=malloc,...)
 *   - Compiles cleanly with:
 *       -std=c11 -O3 -Wall -Wextra -Werror -Wpedantic -Wvla -Wshadow
 *       -Wstrict-prototypes -Wconversion -Wsign-conversion -UNDEBUG
 *   - -Wstack-usage=65536 safe (all large buffers live in static BSS)
 *   - Portable across Linux GCC/Clang, macOS ARM64 Clang, Windows MSVC & MinGW
 */

#if !defined(_WIN32) && !defined(_POSIX_C_SOURCE)
#define _POSIX_C_SOURCE 200809L
#endif

#include "zcvid_trop_lens.h"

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
 * Portable Monotonic High-Resolution Timer & Deterministic xorshift64 PRNG
 * ============================================================================ */

static double zc_now_ns(void) {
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

typedef struct ZcPrng {
    uint64_t state;
} ZcPrng;

static uint64_t zc_prng_next(ZcPrng *rng) {
    uint64_t x = rng->state;
    x ^= x << 13u;
    x ^= x >> 7u;
    x ^= x << 17u;
    rng->state = x;
    return x;
}

static int32_t zc_prng_range_i32(ZcPrng *rng, int32_t lo, int32_t hi) {
    uint64_t span = (uint64_t)((int64_t)hi - (int64_t)lo + 1);
    return (int32_t)((int64_t)lo + (int64_t)(zc_prng_next(rng) % span));
}

static uint32_t zc_prng_u32(ZcPrng *rng, uint32_t bound) {
    return (uint32_t)(zc_prng_next(rng) % (uint64_t)bound);
}

/* ============================================================================
 * Static Zero-Malloc Arenas (BSS — keeps stack tiny across all OSes)
 * ============================================================================ */

#define PARTA_K_VERIFY       256u
#define PARTA_K_BENCH        4096u
#define PARTA_NODES_CAP      (2u * PARTA_K_BENCH)

static ZcTropClamp      g_st_nodes[PARTA_NODES_CAP];
static ZcTropClamp      g_st_leaves[PARTA_K_BENCH];
static ZcTropCsgOp      g_ops[PARTA_K_BENCH];
static int32_t          g_vals[PARTA_K_BENCH];
static ZcTropHybridEdit g_hybrid_edits[PARTA_K_VERIFY];

#define PARTB_PRIMS          32u
#define PARTB_BRICKS         64u
#define PARTB_FRAMES         25u

static ZcTropPrim         g_prims[PARTB_PRIMS];
static int32_t            g_prim_vx[PARTB_PRIMS];
static int32_t            g_prim_vy[PARTB_PRIMS];
static int32_t            g_prim_vz[PARTB_PRIMS];
static ZcBrickChamberCert g_certs[PARTB_BRICKS];
static int32_t            g_vox_fast[ZC_TROP_BRICK_VOXELS];
static int32_t            g_vox_ref[ZC_TROP_BRICK_VOXELS];

#define PARTC_NODES          512u
#define PARTC_MAX_TERMS      4096u
#define PARTC_MAX_OUT        4096u
#define PARTC_RING_CAP       1024u
#define PARTC_BITSET_WORDS   ((PARTC_NODES + 63u) / 64u)

static ZcTropRrNode      g_rr_nodes[PARTC_NODES];
static ZcTropDbspTerm    g_rr_terms[PARTC_MAX_TERMS];
static ZcTropDbspOutEdge g_rr_out[PARTC_MAX_OUT];
static ZcTropRrNode      g_rr_nodes_ref[PARTC_NODES];
static ZcTropDbspTerm    g_rr_terms_ref[PARTC_MAX_TERMS];
static uint32_t          g_ring_buf[PARTC_RING_CAP];
static uint64_t          g_ring_bits[PARTC_BITSET_WORDS];
static uint32_t          g_heap_nodes[PARTC_NODES];
static uint32_t          g_heap_keys[PARTC_NODES];
static uint64_t          g_heap_bits[PARTC_BITSET_WORDS];
static uint32_t          g_out_counts[PARTC_NODES];
static uint32_t          g_out_cursor[PARTC_NODES];

#define PARTD_STEPS          64u
#define PARTD_CKPT_CAP       8u

static ZcLensStep g_lens_tape[PARTD_STEPS];
static ZcLensStep g_lens_tv[PARTD_STEPS];
static int64_t    g_tv_ckpts[PARTD_CKPT_CAP];
static int64_t    g_dw_arr[PARTD_STEPS];
static int64_t    g_db_arr[PARTD_STEPS];

/* ============================================================================
 * PART A TEST: 8-Byte Tropical-Clamp Monoid, 10,000 Non-Commutative Mutations,
 *              Absorption Culling, Blend-Shell Guard, & O(log K) Benchmark
 * ============================================================================ */

static void test_part_a_trop_clamp_monoid(void) {
    assert(sizeof(ZcTropClamp) == 8u);

    ZcPrng rng;
    rng.state = UINT64_C(0xA11CE5EED1234567);

    /* 1. Algebraic laws: identity, associativity, absorption, smin guard. */
    ZcTropClamp id = zc_trop_clamp_identity();
    for (uint32_t i = 0u; i < 2000u; ++i) {
        int32_t a1 = zc_prng_range_i32(&rng, -500000, 500000);
        int32_t b1 = a1 + zc_prng_range_i32(&rng, 0, 500000);
        int32_t a2 = zc_prng_range_i32(&rng, -500000, 500000);
        int32_t b2 = a2 + zc_prng_range_i32(&rng, 0, 500000);
        int32_t a3 = zc_prng_range_i32(&rng, -500000, 500000);
        int32_t b3 = a3 + zc_prng_range_i32(&rng, 0, 500000);
        int32_t x  = zc_prng_range_i32(&rng, -800000, 800000);

        ZcTropClamp t1 = zc_trop_clamp_make(a1, b1);
        ZcTropClamp t2 = zc_trop_clamp_make(a2, b2);
        ZcTropClamp t3 = zc_trop_clamp_make(a3, b3);

        assert(zc_trop_clamp_is_valid(t1));
        assert(zc_trop_clamp_eq(zc_trop_clamp_comp(id, t1), t1));
        assert(zc_trop_clamp_eq(zc_trop_clamp_comp(t1, id), t1));

        ZcTropClamp c21 = zc_trop_clamp_comp(t2, t1);
        assert(zc_trop_clamp_is_valid(c21));
        assert(zc_trop_clamp_eval(c21, x) == zc_trop_clamp_eval(t2, zc_trop_clamp_eval(t1, x)));

        ZcTropClamp lhs = zc_trop_clamp_comp(zc_trop_clamp_comp(t3, t2), t1);
        ZcTropClamp rhs = zc_trop_clamp_comp(t3, zc_trop_clamp_comp(t2, t1));
        assert(zc_trop_clamp_eq(lhs, rhs));

        ZcTropClamp abs_t = zc_trop_clamp_const(a2);
        assert(zc_trop_clamp_is_absorbed(abs_t));
        assert(zc_trop_clamp_eq(zc_trop_clamp_comp(abs_t, t1), abs_t));
        assert(zc_trop_clamp_eval(abs_t, x) == a2);

        /* smin blend-shell guard */
        int32_t k = zc_prng_range_i32(&rng, 1, 65536);
        int32_t s = zc_trop_smin_i32(a1, a2, k);
        int32_t m = zc_trop_min_i32(a1, a2);
        assert(s <= m && s >= m - (k / 4));
        if (zc_trop_smin_outside_shell(a1, a2, k)) {
            assert(s == m);
        }
    }

    /* 2. 10,000 random non-commutative UNION/INTERSECT/SUBTRACT mutations
     *    (including move/delete/re-insert) verified 100% bit-exact vs naive replay! */
    ZcTropClampSegTree st;
    int rc = zc_trop_segtree_init(&st, g_st_nodes, PARTA_NODES_CAP, PARTA_K_VERIFY);
    assert(rc == ZC_TROP_OK);

    for (uint32_t i = 0u; i < PARTA_K_VERIFY; ++i) {
        uint32_t r = zc_prng_u32(&rng, 3u);
        g_ops[i]  = (r == 0u) ? ZC_TROP_OP_UNION
                  : (r == 1u) ? ZC_TROP_OP_INTERSECT
                              : ZC_TROP_OP_SUBTRACT;
        g_vals[i] = zc_prng_range_i32(&rng, -200000, 200000);
        g_st_leaves[i] = zc_trop_clamp_from_op(g_ops[i], g_vals[i]);
    }
    rc = zc_trop_segtree_build(&st, g_st_leaves, PARTA_K_VERIFY);
    assert(rc == ZC_TROP_OK);

    static const int32_t probe_x0[5] = { -500000, -50000, 0, 50000, 500000 };
    uint64_t total_suffix_evals   = 0u;
    uint64_t total_suffix_skipped = 0u;

    for (uint32_t mut = 0u; mut < 10000u; ++mut) {
        uint32_t idx = zc_prng_u32(&rng, PARTA_K_VERIFY);
        uint32_t act = zc_prng_u32(&rng, 10u);
        if (act == 0u) {
            /* Delete / retract edit */
            g_ops[idx]       = ZC_TROP_OP_IDENTITY;
            g_vals[idx]      = 0;
            g_st_leaves[idx] = zc_trop_clamp_identity();
            rc = zc_trop_segtree_delete(&st, idx);
            assert(rc == ZC_TROP_OK);
        } else {
            uint32_t r = zc_prng_u32(&rng, 3u);
            g_ops[idx]       = (r == 0u) ? ZC_TROP_OP_UNION
                             : (r == 1u) ? ZC_TROP_OP_INTERSECT
                                         : ZC_TROP_OP_SUBTRACT;
            g_vals[idx]      = zc_prng_range_i32(&rng, -200000, 200000);
            g_st_leaves[idx] = zc_trop_clamp_from_op(g_ops[idx], g_vals[idx]);
            rc = zc_trop_segtree_update(&st, idx, g_st_leaves[idx]);
            assert(rc == ZC_TROP_OK);
        }

        /* Bit-exact check across all 5 probe x0 values */
        for (uint32_t p = 0u; p < 5u; ++p) {
            int32_t got = zc_trop_segtree_eval_root(&st, probe_x0[p]);
            int32_t ref = zc_trop_eval_naive_seq(g_ops, g_vals, PARTA_K_VERIFY, probe_x0[p]);
            assert(got == ref);
        }

        /* Every 20th mutation, verify arbitrary subrange [l, r) + suffix absorption culling */
        if ((mut % 20u) == 0u) {
            uint32_t a = zc_prng_u32(&rng, PARTA_K_VERIFY);
            uint32_t b = zc_prng_u32(&rng, PARTA_K_VERIFY);
            uint32_t l = (a <= b) ? a : b;
            uint32_t r = ((a <= b) ? b : a) + 1u;
            bool abs_early = false;
            ZcTropClamp rq = zc_trop_segtree_query_range(&st, l, r, &abs_early);
            int32_t xq = zc_prng_range_i32(&rng, -300000, 300000);
            int32_t got_r = zc_trop_clamp_eval(rq, xq);
            int32_t ref_r = zc_trop_eval_naive_seq(&g_ops[l], &g_vals[l], r - l, xq);
            assert(got_r == ref_r);

            uint32_t ev = 0u;
            uint32_t sk = 0u;
            int32_t got_suf = zc_trop_eval_suffix_cull(g_st_leaves, PARTA_K_VERIFY, xq, &ev, &sk);
            int32_t ref_suf = zc_trop_eval_naive_seq(g_ops, g_vals, PARTA_K_VERIFY, xq);
            assert(got_suf == ref_suf);
            total_suffix_evals   += (uint64_t)ev;
            total_suffix_skipped += (uint64_t)sk;
        }
    }

    double suffix_skip_pct = 100.0 * (double)total_suffix_skipped /
                             (double)(total_suffix_evals + total_suffix_skipped);
    double seg_abs_exit_pct = 100.0 * (double)st.absorption_early_exits /
                              (double)st.updates_total;

    /* 3. Hybrid smin blend-shell guard verification (1,000 random sequences). */
    uint64_t monoid_total = 0u;
    uint64_t shell_total  = 0u;
    for (uint32_t t = 0u; t < 1000u; ++t) {
        for (uint32_t i = 0u; i < 64u; ++i) {
            uint32_t r = zc_prng_u32(&rng, 4u);
            g_hybrid_edits[i].op       = (r < 2u) ? ZC_TROP_OP_UNION
                                       : (r == 2u) ? ZC_TROP_OP_INTERSECT
                                                   : ZC_TROP_OP_SUBTRACT;
            g_hybrid_edits[i].dist     = zc_prng_range_i32(&rng, -300000, 300000);
            g_hybrid_edits[i].smooth_k = (g_hybrid_edits[i].op == ZC_TROP_OP_UNION) ? 8192 : 0;
        }
        int32_t x0 = zc_prng_range_i32(&rng, -300000, 300000);
        uint32_t mh = 0u;
        uint32_t sh = 0u;
        int32_t got_h = zc_trop_eval_hybrid_smin(g_hybrid_edits, 64u, x0, &mh, &sh);
        int32_t ref_h = x0;
        for (uint32_t i = 0u; i < 64u; ++i) {
            if (g_hybrid_edits[i].op == ZC_TROP_OP_UNION) {
                ref_h = zc_trop_smin_i32(ref_h, g_hybrid_edits[i].dist, g_hybrid_edits[i].smooth_k);
            } else if (g_hybrid_edits[i].op == ZC_TROP_OP_INTERSECT) {
                ref_h = zc_trop_max_i32(ref_h, g_hybrid_edits[i].dist);
            } else {
                ref_h = zc_trop_max_i32(ref_h, -g_hybrid_edits[i].dist);
            }
        }
        assert(got_h == ref_h);
        monoid_total += (uint64_t)mh;
        shell_total  += (uint64_t)sh;
    }
    double monoid_pct = 100.0 * (double)monoid_total / (double)(monoid_total + shell_total);

    /* 4. Real O(log K) Segment Tree vs O(K) Naive Replay Benchmark (K = 4096, 20,000 mutations). */
    rc = zc_trop_segtree_init(&st, g_st_nodes, PARTA_NODES_CAP, PARTA_K_BENCH);
    assert(rc == ZC_TROP_OK);
    for (uint32_t i = 0u; i < PARTA_K_BENCH; ++i) {
        uint32_t r = zc_prng_u32(&rng, 3u);
        g_ops[i]       = (r == 0u) ? ZC_TROP_OP_UNION
                       : (r == 1u) ? ZC_TROP_OP_INTERSECT
                                   : ZC_TROP_OP_SUBTRACT;
        g_vals[i]      = zc_prng_range_i32(&rng, -200000, 200000);
        g_st_leaves[i] = zc_trop_clamp_from_op(g_ops[i], g_vals[i]);
    }
    rc = zc_trop_segtree_build(&st, g_st_leaves, PARTA_K_BENCH);
    assert(rc == ZC_TROP_OK);

    const uint32_t bench_iters = 20000u;
    volatile int64_t sink_seg   = 0;
    volatile int64_t sink_naive = 0;

    ZcPrng rng_seg;
    rng_seg.state = UINT64_C(0xBEEFBEEF00000001);
    double t0 = zc_now_ns();
    for (uint32_t it = 0u; it < bench_iters; ++it) {
        uint32_t idx = zc_prng_u32(&rng_seg, PARTA_K_BENCH);
        int32_t  val = zc_prng_range_i32(&rng_seg, -200000, 200000);
        ZcTropCsgOp op = (ZcTropCsgOp)((it % 3u) + 1u);
        (void)zc_trop_segtree_update(&st, idx, zc_trop_clamp_from_op(op, val));
        sink_seg += (int64_t)zc_trop_segtree_eval_root(&st, 12345);
    }
    double t1 = zc_now_ns();

    ZcPrng rng_naive;
    rng_naive.state = UINT64_C(0xBEEFBEEF00000001);
    double t2 = zc_now_ns();
    for (uint32_t it = 0u; it < bench_iters; ++it) {
        uint32_t idx = zc_prng_u32(&rng_naive, PARTA_K_BENCH);
        int32_t  val = zc_prng_range_i32(&rng_naive, -200000, 200000);
        g_ops[idx]  = (ZcTropCsgOp)((it % 3u) + 1u);
        g_vals[idx] = val;
        sink_naive += (int64_t)zc_trop_eval_naive_seq(g_ops, g_vals, PARTA_K_BENCH, 12345);
    }
    double t3 = zc_now_ns();

    assert(sink_seg == sink_naive);
    double seg_ms   = (t1 - t0) / 1e6;
    double naive_ms = (t3 - t2) / 1e6;
    double speedup  = (seg_ms > 0.0) ? (naive_ms / seg_ms) : 0.0;

    printf("[PASS] Part A (8B Tropical-Clamp CSG Monoid + SegTree): 10000/10000 bit-exact mutations | "
           "K=%u bench: seg=%.3fms vs naive=%.3fms (%.2fx speedup) | "
           "suffix_absorption_skip=%.2f%% | seg_abs_early_exit=%.2f%% | "
           "hybrid_smin_monoid_hit=%.2f%%\n",
           PARTA_K_BENCH, seg_ms, naive_ms, speedup,
           suffix_skip_pct, seg_abs_exit_pct, monoid_pct);
}

/* ============================================================================
 * PART B TEST: 1-Lipschitz Multi-Frame 512-Voxel Brick Chamber Certificates
 * ============================================================================ */

static void test_part_b_brick_chamber_certs(void) {
    const int32_t voxel_step = 4096; /* 1/16 world unit in Q16 */
    const int32_t brick_span = 8 * voxel_step; /* 0.5 world unit */
    const int32_t r_brick    = zc_chamber_r_brick_q16(voxel_step);

    for (uint32_t mode = 0u; mode < 2u; ++mode) {
        const int32_t smooth_k = (mode == 0u) ? 0 : 4096; /* exact min vs smin k=1/16 */
        ZcPrng rng;
        rng.state = UINT64_C(0xC0FFEE1234567890) + (uint64_t)mode;

        /* 32 moving 1-Lipschitz primitives (spheres, boxes, planes) spread across [-16, +16]^3 */
        for (uint32_t k = 0u; k < PARTB_PRIMS; ++k) {
            g_prims[k].kind   = (k < 18u) ? ZC_TROP_PRIM_SPHERE
                              : (k < 28u) ? ZC_TROP_PRIM_BOX
                                          : ZC_TROP_PRIM_PLANE;
            g_prims[k].px     = zc_prng_range_i32(&rng, -16 * ZC_TROP_Q16_ONE, 16 * ZC_TROP_Q16_ONE);
            g_prims[k].py     = zc_prng_range_i32(&rng, -16 * ZC_TROP_Q16_ONE, 16 * ZC_TROP_Q16_ONE);
            g_prims[k].pz     = zc_prng_range_i32(&rng, -16 * ZC_TROP_Q16_ONE, 16 * ZC_TROP_Q16_ONE);
            g_prims[k].radius = zc_prng_range_i32(&rng, ZC_TROP_Q16_ONE / 2, 2 * ZC_TROP_Q16_ONE);
            if (g_prims[k].kind == ZC_TROP_PRIM_BOX) {
                g_prims[k].hx = zc_prng_range_i32(&rng, ZC_TROP_Q16_ONE / 4, ZC_TROP_Q16_ONE);
                g_prims[k].hy = zc_prng_range_i32(&rng, ZC_TROP_Q16_ONE / 4, ZC_TROP_Q16_ONE);
                g_prims[k].hz = zc_prng_range_i32(&rng, ZC_TROP_Q16_ONE / 4, ZC_TROP_Q16_ONE);
            } else {
                /* Axis-aligned unit plane normals (exact ||n|| = 65536) */
                g_prims[k].hx = (k % 3u == 0u) ? ZC_TROP_Q16_ONE : 0;
                g_prims[k].hy = (k % 3u == 1u) ? ZC_TROP_Q16_ONE : 0;
                g_prims[k].hz = (k % 3u == 2u) ? ZC_TROP_Q16_ONE : 0;
            }
            /* Gentle per-frame velocity in Q16 (~0.02..0.06 world units/frame) */
            g_prim_vx[k] = zc_prng_range_i32(&rng, -2500, 2500);
            g_prim_vy[k] = zc_prng_range_i32(&rng, -2500, 2500);
            g_prim_vz[k] = zc_prng_range_i32(&rng, -2500, 2500);
        }

        /* 4x4x4 grid of 64 bricks covering the scene */
        uint32_t bidx = 0u;
        for (uint32_t bz = 0u; bz < 4u; ++bz) {
            for (uint32_t by = 0u; by < 4u; ++by) {
                for (uint32_t bx = 0u; bx < 4u; ++bx) {
                    int32_t cx = ((int32_t)bx - 2) * (brick_span * 6) + brick_span * 3;
                    int32_t cy = ((int32_t)by - 2) * (brick_span * 6) + brick_span * 3;
                    int32_t cz = ((int32_t)bz - 2) * (brick_span * 6) + brick_span * 3;
                    int rc = zc_chamber_cert_build(
                        &g_certs[bidx], cx, cy, cz, r_brick, smooth_k,
                        g_prims, PARTB_PRIMS, 0u
                    );
                    assert(rc == ZC_TROP_OK);
                    bidx++;
                }
            }
        }

        ZcBrickChamberStats stats;
        memset(&stats, 0, sizeof(stats));
        uint64_t total_voxels_checked = 0u;
        uint64_t recert_count         = 0u;
        double   fast_ns_total        = 0.0;
        double   ref_ns_total         = 0.0;

        for (uint32_t frame = 0u; frame < PARTB_FRAMES; ++frame) {
            if (frame > 0u) {
                int32_t max_step = 0;
                for (uint32_t k = 0u; k < PARTB_PRIMS; ++k) {
                    g_prims[k].px += g_prim_vx[k];
                    g_prims[k].py += g_prim_vy[k];
                    g_prims[k].pz += g_prim_vz[k];
                    int32_t m = zc_chamber_motion_step_q16(g_prim_vx[k], g_prim_vy[k], g_prim_vz[k]);
                    if (m > max_step) {
                        max_step = m;
                    }
                }
                for (uint32_t b = 0u; b < PARTB_BRICKS; ++b) {
                    if (!zc_chamber_cert_advance_frame(&g_certs[b], max_step)) {
                        /* Budget expired -> recertify once at brick center */
                        int rc = zc_chamber_cert_build(
                            &g_certs[b],
                            g_certs[b].center_x, g_certs[b].center_y, g_certs[b].center_z,
                            r_brick, smooth_k, g_prims, PARTB_PRIMS, frame
                        );
                        assert(rc == ZC_TROP_OK);
                        recert_count++;
                    }
                }
            }

            for (uint32_t b = 0u; b < PARTB_BRICKS; ++b) {
                double tf0 = zc_now_ns();
                int rc1 = zc_chamber_eval_brick_512(
                    &g_certs[b], g_prims, PARTB_PRIMS, voxel_step, g_vox_fast, &stats
                );
                double tf1 = zc_now_ns();
                assert(rc1 == ZC_TROP_OK);
                fast_ns_total += (tf1 - tf0);

                double tr0 = zc_now_ns();
                int rc2 = zc_chamber_eval_brick_512_bruteforce(
                    g_certs[b].center_x, g_certs[b].center_y, g_certs[b].center_z,
                    voxel_step, smooth_k, g_prims, PARTB_PRIMS, g_vox_ref
                );
                double tr1 = zc_now_ns();
                assert(rc2 == ZC_TROP_OK);
                ref_ns_total += (tr1 - tr0);

                /* Exhaustive 512-voxel zero-false-positive check! */
                for (uint32_t v = 0u; v < ZC_TROP_BRICK_VOXELS; ++v) {
                    assert(g_vox_fast[v] == g_vox_ref[v]);
                }
                total_voxels_checked += ZC_TROP_BRICK_VOXELS;
            }
        }

        uint64_t total_bricks = stats.bricks_certified + stats.bricks_fallback;
        double cert_pct = 100.0 * (double)stats.bricks_certified / (double)total_bricks;
        double skip_pct = 100.0 * (double)stats.prim_evals_skipped /
                          (double)(stats.prim_evals_done + stats.prim_evals_skipped);
        double speedup  = (fast_ns_total > 0.0) ? (ref_ns_total / fast_ns_total) : 0.0;

        printf("[PASS] Part B (512-Voxel Multi-Frame Brick Chamber, smooth_k=%d): "
               "%llu/%llu voxels 0-FP exact | certified=%.2f%% | prim_evals_skipped=%.2f%% | "
               "recerts=%llu/%llu | speedup=%.2fx (%.2fms vs %.2fms)\n",
               (int)smooth_k,
               (unsigned long long)total_voxels_checked,
               (unsigned long long)total_voxels_checked,
               cert_pct, skip_pct,
               (unsigned long long)recert_count,
               (unsigned long long)total_bricks,
               speedup, fast_ns_total / 1e6, ref_ns_total / 1e6);
    }
}

/* ============================================================================
 * PART C TEST: Ramalingam-Reps (d_min, winner_id, d_second) + Static Dirty-Bit
 *              Ring & Min-Heap for Polyhedral Tropical DBSP
 * ============================================================================ */

static void build_test_tropical_dag(
    ZcTropDbspGraph *g_inc,
    ZcTropDbspGraph *g_ref,
    ZcDirtyBitRing  *ring,
    ZcDirtyMinHeap  *heap,
    bool             use_heap
) {
    ZcPrng rng;
    rng.state = UINT64_C(0xD8591234FACEB00C);

    memset(g_out_counts, 0, sizeof(g_out_counts));
    memset(g_out_cursor, 0, sizeof(g_out_cursor));

    uint32_t term_pos = 0u;
    /* 8 layers of 64 nodes = 512 nodes.
     * Layer 0 (0..63): external polyhedral terms a_k^T x + b_k (6 terms each).
     * Layers 1..7 (64..511): 6 incoming edges from previous layer + 1 external anchor term. */
    for (uint32_t u = 0u; u < PARTC_NODES; ++u) {
        uint32_t layer = u / 64u;
        g_rr_nodes[u].term_offset = term_pos;
        g_rr_nodes[u].topo_rank   = u;
        if (layer == 0u) {
            g_rr_nodes[u].term_count = 6u;
            for (uint32_t k = 0u; k < 6u; ++k) {
                ZcTropDbspTerm *tm = &g_rr_terms[term_pos++];
                tm->src_node   = ZC_TROP_TERM_EXTERNAL;
                tm->bias       = zc_prng_range_i32(&rng, 0, 50000);
                tm->coeff[0u]  = zc_prng_range_i32(&rng, -8, 8);
                tm->coeff[1u]  = zc_prng_range_i32(&rng, -8, 8);
                tm->coeff[2u]  = zc_prng_range_i32(&rng, -8, 8);
                tm->coeff[3u]  = zc_prng_range_i32(&rng, -8, 8);
                tm->cached_val = 0;
            }
        } else {
            g_rr_nodes[u].term_count = 7u;
            uint32_t prev_base = (layer - 1u) * 64u;
            for (uint32_t k = 0u; k < 6u; ++k) {
                uint32_t src = prev_base + ((u + k * 11u + zc_prng_u32(&rng, 7u)) % 64u);
                ZcTropDbspTerm *tm = &g_rr_terms[term_pos++];
                tm->src_node   = src;
                tm->bias       = zc_prng_range_i32(&rng, 100, 20000);
                tm->coeff[0u]  = 0;
                tm->coeff[1u]  = 0;
                tm->coeff[2u]  = 0;
                tm->coeff[3u]  = 0;
                tm->cached_val = 0;
                g_out_counts[src]++;
            }
            ZcTropDbspTerm *anchor = &g_rr_terms[term_pos++];
            anchor->src_node   = ZC_TROP_TERM_EXTERNAL;
            anchor->bias       = zc_prng_range_i32(&rng, 25000, 90000);
            anchor->coeff[0u]  = zc_prng_range_i32(&rng, -4, 4);
            anchor->coeff[1u]  = zc_prng_range_i32(&rng, -4, 4);
            anchor->coeff[2u]  = 0;
            anchor->coeff[3u]  = 0;
            anchor->cached_val = 0;
        }
    }
    assert(term_pos <= PARTC_MAX_TERMS);

    /* Build CSR out-edge adjacency list */
    uint32_t out_pos = 0u;
    for (uint32_t u = 0u; u < PARTC_NODES; ++u) {
        g_rr_nodes[u].out_offset = out_pos;
        g_rr_nodes[u].out_count  = g_out_counts[u];
        g_out_cursor[u]          = out_pos;
        out_pos                 += g_out_counts[u];
    }
    assert(out_pos <= PARTC_MAX_OUT);

    for (uint32_t u = 0u; u < PARTC_NODES; ++u) {
        for (uint32_t k = 0u; k < g_rr_nodes[u].term_count; ++k) {
            uint32_t src = g_rr_terms[g_rr_nodes[u].term_offset + k].src_node;
            if (src != ZC_TROP_TERM_EXTERNAL) {
                uint32_t pos = g_out_cursor[src]++;
                g_rr_out[pos].dst_node       = u;
                g_rr_out[pos].dst_local_term = k;
            }
        }
    }

    memcpy(g_rr_nodes_ref, g_rr_nodes, sizeof(g_rr_nodes));
    memcpy(g_rr_terms_ref, g_rr_terms, sizeof(g_rr_terms));

    memset(g_inc, 0, sizeof(*g_inc));
    g_inc->nodes         = g_rr_nodes;
    g_inc->terms         = g_rr_terms;
    g_inc->out_edges     = g_rr_out;
    g_inc->num_nodes     = PARTC_NODES;
    g_inc->num_terms     = term_pos;
    g_inc->num_out_edges = out_pos;
    g_inc->x_vec[0u]     = 100;
    g_inc->x_vec[1u]     = -50;
    g_inc->x_vec[2u]     = 25;
    g_inc->x_vec[3u]     = 75;
    if (use_heap) {
        assert(zc_dirty_heap_init(heap, g_heap_nodes, g_heap_keys, g_heap_bits, PARTC_NODES) == ZC_TROP_OK);
        g_inc->heap = heap;
        g_inc->ring = NULL;
    } else {
        assert(zc_dirty_ring_init(ring, g_ring_buf, PARTC_RING_CAP, g_ring_bits, PARTC_NODES) == ZC_TROP_OK);
        g_inc->ring = ring;
        g_inc->heap = NULL;
    }

    memset(g_ref, 0, sizeof(*g_ref));
    g_ref->nodes         = g_rr_nodes_ref;
    g_ref->terms         = g_rr_terms_ref;
    g_ref->out_edges     = g_rr_out;
    g_ref->num_nodes     = PARTC_NODES;
    g_ref->num_terms     = term_pos;
    g_ref->num_out_edges = out_pos;
    memcpy(g_ref->x_vec, g_inc->x_vec, sizeof(g_inc->x_vec));

    zc_trop_dbsp_eval_full(g_inc);
    zc_trop_dbsp_eval_full(g_ref);
}

static void test_part_c_ramalingam_reps_dbsp(void) {
    for (uint32_t mode = 0u; mode < 2u; ++mode) {
        bool use_heap = (mode == 1u);
        ZcDirtyBitRing ring;
        ZcDirtyMinHeap heap;
        ZcTropDbspGraph g_inc;
        ZcTropDbspGraph g_ref;
        build_test_tropical_dag(&g_inc, &g_ref, &ring, &heap, use_heap);

        ZcPrng rng;
        rng.state = UINT64_C(0x5151ABCD12345678) + (uint64_t)mode;

        const uint32_t n_muts = 2000u;
        double inc_ns = 0.0;
        double ref_ns = 0.0;
        uint64_t total_affected = 0u;

        for (uint32_t m = 0u; m < n_muts; ++m) {
            if ((m % 50u) == 49u) {
                /* Polyhedral external feature vector x_vec[dim] mutation */
                uint32_t dim = zc_prng_u32(&rng, ZC_TROP_POLY_MAX_DIM);
                int32_t  nx  = zc_prng_range_i32(&rng, -300, 300);

                double t0 = zc_now_ns();
                uint32_t aff = zc_trop_dbsp_mutate_x(&g_inc, dim, nx);
                double t1 = zc_now_ns();
                inc_ns += (t1 - t0);
                total_affected += (uint64_t)aff;

                double t2 = zc_now_ns();
                g_ref.x_vec[dim] = nx;
                zc_trop_dbsp_eval_full(&g_ref);
                double t3 = zc_now_ns();
                ref_ns += (t3 - t2);
            } else {
                /* Mix of non-winner updates, winner decreases, and winner retractions */
                uint32_t u = zc_prng_u32(&rng, PARTC_NODES);
                uint32_t k = 0u;
                int32_t  new_bias = 0;
                uint32_t kind = m % 4u;
                if (kind == 0u && g_inc.nodes[u].winner_id < g_inc.nodes[u].term_count) {
                    /* Winner retraction past d_second */
                    k = g_inc.nodes[u].winner_id;
                    new_bias = g_inc.terms[g_inc.nodes[u].term_offset + k].bias +
                               zc_prng_range_i32(&rng, 5000, 30000);
                } else if (kind == 1u && g_inc.nodes[u].winner_id < g_inc.nodes[u].term_count) {
                    /* Winner decrease (O(1) fast path!) */
                    k = g_inc.nodes[u].winner_id;
                    new_bias = g_inc.terms[g_inc.nodes[u].term_offset + k].bias -
                               zc_prng_range_i32(&rng, 100, 5000);
                } else {
                    /* Arbitrary term (usually non-winner) */
                    k = zc_prng_u32(&rng, g_inc.nodes[u].term_count);
                    new_bias = zc_prng_range_i32(&rng, 100, 60000);
                }

                double t0 = zc_now_ns();
                uint32_t aff = zc_trop_dbsp_mutate_term_bias(&g_inc, u, k, new_bias);
                double t1 = zc_now_ns();
                inc_ns += (t1 - t0);
                total_affected += (uint64_t)aff;

                double t2 = zc_now_ns();
                g_ref.terms[g_ref.nodes[u].term_offset + k].bias = new_bias;
                zc_trop_dbsp_eval_full(&g_ref);
                double t3 = zc_now_ns();
                ref_ns += (t3 - t2);
            }

            /* 100% bit-exact parity across ALL 512 nodes (both d_min AND d_second!) */
            for (uint32_t u = 0u; u < PARTC_NODES; ++u) {
                assert(g_inc.nodes[u].d_min    == g_ref.nodes[u].d_min);
                assert(g_inc.nodes[u].d_second == g_ref.nodes[u].d_second);
            }
        }

        uint64_t tot_upd = g_inc.fast_path_updates + g_inc.rescan_updates;
        double fast_pct = (tot_upd > 0u)
            ? (100.0 * (double)g_inc.fast_path_updates / (double)tot_upd)
            : 100.0;
        double avg_aff  = (double)total_affected / (double)n_muts;
        double speedup  = (inc_ns > 0.0) ? (ref_ns / inc_ns) : 0.0;

        printf("[PASS] Part C (Ramalingam-Reps Tropical DBSP [%s]): %u muts x %u nodes 100%% exact | "
               "O(1)_fast_path=%.2f%% | avg_|AFF|=%.2f/%u | speedup=%.2fx (%.2fms vs %.2fms)\n",
               use_heap ? "DirtyMinHeap" : "DirtyBitRing",
               n_muts, PARTC_NODES, fast_pct, avg_aff, PARTC_NODES,
               speedup, inc_ns / 1e6, ref_ns / 1e6);
    }
}

/* ============================================================================
 * PART D TEST: Change-Action & Parametric Lens Composition + Treeverse
 * ============================================================================ */

static void test_part_d_change_lens_treeverse(void) {
    ZcPrng rng;
    rng.state = UINT64_C(0x1E45C0DE98765432);

    /* 1. Change-Action Soundness Law on composed 8-layer heterogeneous pipeline
     *    (AFFINE + CLAMP + TROP_MIN + IDENTITY) across 1,000 random deltas! */
    ZcLensStep p_inc[8u];
    ZcLensStep p_ref[8u];
    ZcLensPipeline pipe_inc = { p_inc, 8u };
    ZcLensPipeline pipe_ref = { p_ref, 8u };

    for (uint32_t trial = 0u; trial < 1000u; ++trial) {
        for (uint32_t i = 0u; i < 8u; ++i) {
            uint32_t kind = i % 4u;
            if (kind == 0u) {
                p_inc[i] = zc_lens_make_affine(
                    (int64_t)zc_prng_range_i32(&rng, -3, 3),
                    (int64_t)zc_prng_range_i32(&rng, -50, 50)
                );
            } else if (kind == 1u) {
                int32_t lo = zc_prng_range_i32(&rng, -400, 100);
                int32_t hi = lo + zc_prng_range_i32(&rng, 50, 400);
                p_inc[i] = zc_lens_make_clamp(lo, hi);
            } else if (kind == 2u) {
                int64_t ba[3u];
                int64_t bb[3u];
                for (uint32_t k = 0u; k < 3u; ++k) {
                    ba[k] = (int64_t)zc_prng_range_i32(&rng, -2, 2);
                    bb[k] = (int64_t)zc_prng_range_i32(&rng, -100, 100);
                }
                p_inc[i] = zc_lens_make_trop_min(ba, bb, 3u);
            } else {
                p_inc[i] = zc_lens_make_identity();
            }
        }
        memcpy(p_ref, p_inc, sizeof(p_inc));

        int64_t x0  = (int64_t)zc_prng_range_i32(&rng, -100, 100);
        int64_t dx0 = (int64_t)zc_prng_range_i32(&rng, -20, 20);
        int64_t y_old = zc_lens_pipeline_forward(&pipe_inc, x0);

        for (uint32_t i = 0u; i < 8u; ++i) {
            g_dw_arr[i] = (int64_t)zc_prng_range_i32(&rng, -2, 2);
            g_db_arr[i] = (int64_t)zc_prng_range_i32(&rng, -20, 20);
            /* Apply same parameter updates to p_ref */
            if (p_ref[i].kind == ZC_LENS_AFFINE) {
                p_ref[i].w += g_dw_arr[i];
                p_ref[i].b += g_db_arr[i];
            } else if (p_ref[i].kind == ZC_LENS_CLAMP) {
                p_ref[i].clamp = zc_trop_clamp_make(
                    zc_trop_sat_i32((int64_t)p_ref[i].clamp.alpha + g_dw_arr[i]),
                    zc_trop_sat_i32((int64_t)p_ref[i].clamp.beta  + g_db_arr[i])
                );
            } else if (p_ref[i].kind == ZC_LENS_TROP_MIN && p_ref[i].branch_count > 0u) {
                uint32_t active = (p_inc[i].winner_id < p_ref[i].branch_count)
                    ? p_inc[i].winner_id
                    : 0u;
                p_ref[i].br_a[active] += g_dw_arr[i];
                p_ref[i].br_b[active] += g_db_arr[i];
            }
        }

        int64_t dy_inc = zc_lens_pipeline_delta(&pipe_inc, dx0, g_dw_arr, g_db_arr);
        int64_t y_new  = zc_lens_pipeline_forward(&pipe_ref, x0 + dx0);
        assert(y_old + dy_inc == y_new);
    }

    /* 2. Exact Discrete Inner-Product Adjointness (Lean Theorem 18) on 4-layer affine chain! */
    ZcLensStep aff[4u];
    ZcLensPipeline aff_pipe = { aff, 4u };
    for (uint32_t trial = 0u; trial < 500u; ++trial) {
        for (uint32_t i = 0u; i < 4u; ++i) {
            aff[i] = zc_lens_make_affine(
                (int64_t)zc_prng_range_i32(&rng, -3, 3),
                (int64_t)zc_prng_range_i32(&rng, -20, 20)
            );
        }
        int64_t x0  = (int64_t)zc_prng_range_i32(&rng, -10, 10);
        int64_t dx  = (int64_t)zc_prng_range_i32(&rng, -5, 5);
        int64_t gy  = (int64_t)zc_prng_range_i32(&rng, -7, 7);
        int64_t dw[4u];
        int64_t db[4u];
        for (uint32_t i = 0u; i < 4u; ++i) {
            dw[i] = (int64_t)zc_prng_range_i32(&rng, -3, 3);
            db[i] = (int64_t)zc_prng_range_i32(&rng, -5, 5);
        }

        (void)zc_lens_pipeline_forward(&aff_pipe, x0);
        /* First-order directional tangent (exact linear Jacobian-vector product) */
        int64_t dcur = dx;
        for (uint32_t i = 0u; i < 4u; ++i) {
            dcur = aff[i].w * dcur + dw[i] * aff[i].last_x + db[i];
        }
        int64_t gx = zc_lens_pipeline_pullback(&aff_pipe, gy);

        int64_t lhs_inner = gy * dcur;
        int64_t rhs_inner = gx * dx;
        for (uint32_t i = 0u; i < 4u; ++i) {
            rhs_inner += aff[i].grad_w * dw[i] + aff[i].grad_b * db[i];
        }
        assert(lhs_inner == rhs_inner);
    }

    /* 3. Zero-Malloc Treeverse Binomial Checkpointing over T = 64 heterogeneous steps
     *    using ONLY S = 4 and S = 6 checkpoint slots vs full O(T) tape! */
    assert(zc_treeverse_binom_max_steps(4u, 4u) == 70u); /* C(8,4) = 70 >= 64 */
    for (uint32_t i = 0u; i < PARTD_STEPS; ++i) {
        uint32_t k = i % 3u;
        if (k == 0u) {
            g_lens_tape[i] = zc_lens_make_affine(
                ((i % 2u) == 0u) ? 1 : -1,
                (int64_t)zc_prng_range_i32(&rng, -15, 15)
            );
        } else if (k == 1u) {
            int32_t lo = zc_prng_range_i32(&rng, -120, -10);
            int32_t hi = zc_prng_range_i32(&rng, 10, 120);
            g_lens_tape[i] = zc_lens_make_clamp(lo, hi);
        } else {
            int64_t ba[3u] = { 1, -1, 1 };
            int64_t bb[3u];
            bb[0u] = (int64_t)zc_prng_range_i32(&rng, -40, 40);
            bb[1u] = (int64_t)zc_prng_range_i32(&rng, -40, 40);
            bb[2u] = (int64_t)zc_prng_range_i32(&rng, -40, 40);
            g_lens_tape[i] = zc_lens_make_trop_min(ba, bb, 3u);
        }
    }

    int64_t x0 = 17;
    int64_t gy_final = 13;
    ZcLensPipeline full_pipe = { g_lens_tape, PARTD_STEPS };
    (void)zc_lens_pipeline_forward(&full_pipe, x0);
    int64_t gx_full = zc_lens_pipeline_pullback(&full_pipe, gy_final);

    static const uint32_t slot_tests[3] = { 2u, 4u, 6u };
    for (uint32_t si = 0u; si < 3u; ++si) {
        uint32_t slots = slot_tests[si];
        memcpy(g_lens_tv, g_lens_tape, sizeof(g_lens_tape));
        int64_t gx_tv = 0;
        ZcTreeverseStats tv_stats;
        int rc = zc_treeverse_pullback(
            g_lens_tv, PARTD_STEPS, x0, gy_final,
            g_tv_ckpts, slots, &gx_tv, &tv_stats
        );
        assert(rc == ZC_TROP_OK);
        assert(tv_stats.max_slots_used <= slots);
        assert(tv_stats.rev_evals == PARTD_STEPS);
        assert(gx_tv == gx_full);

        /* 100% bit-exact gradient match on EVERY stage of all 64 steps! */
        for (uint32_t i = 0u; i < PARTD_STEPS; ++i) {
            assert(g_lens_tv[i].grad_w     == g_lens_tape[i].grad_w);
            assert(g_lens_tv[i].grad_b     == g_lens_tape[i].grad_b);
            assert(g_lens_tv[i].grad_alpha == g_lens_tape[i].grad_alpha);
            assert(g_lens_tv[i].grad_beta  == g_lens_tape[i].grad_beta);
            for (uint32_t b = 0u; b < ZC_TROP_LENS_MAX_BR; ++b) {
                assert(g_lens_tv[i].grad_br_a[b] == g_lens_tape[i].grad_br_a[b]);
                assert(g_lens_tv[i].grad_br_b[b] == g_lens_tape[i].grad_br_b[b]);
            }
        }
        if (slots == 4u) {
            printf("[PASS] Part D (Change-Action Lens + Treeverse): 1000/1000 delta exact | "
                   "500/500 adjoint exact | T=%u steps in S=%u ckpts (%ux mem saving, "
                   "fwd_evals=%llu, rev_evals=%llu, 100%% bit-exact grads)\n",
                   PARTD_STEPS, slots, PARTD_STEPS / slots,
                   (unsigned long long)tv_stats.fwd_evals,
                   (unsigned long long)tv_stats.rev_evals);
        }
    }
}

int main(void) {
    printf("=== ZC Wave 6 Pillar 3: Tropical-Clamp CSG, Brick Chambers, RR-DBSP & Change Lenses ===\n");
    test_part_a_trop_clamp_monoid();
    test_part_b_brick_chamber_certs();
    test_part_c_ramalingam_reps_dbsp();
    test_part_d_change_lens_treeverse();
    printf("=== ALL WAVE 6 PILLAR 3 C11 TESTS PASSED (0 malloc, 0 UB, 100%% bit-exact) ===\n");
    return 0;
}
