/*
 * test_tree_monoid.c — Exhaustive Verification Suite for Wave 6 Pillar 2
 *                      (`csrc/zcvid_tree_monoid.h`).
 *
 * Strict ISO C11, ZERO malloc/calloc/realloc/free, ZERO <stdlib.h>, ZERO __int128,
 * ZERO VLAs, -Wstack-usage=65536 safe (all bulk storage in static BSS).
 *
 * Verified Suites:
 *   1. Part A — Closed 1-Hole Context Monoids (ZcCtxRing 16 B, ZcCtxTropClamp 8 B,
 *      ZcCtxFsm8 8 B): identity, associativity, composition soundness across 10,000+ trials.
 *   2. Part B — Heavy-Child-Last + Context Compression on ZcFlatTape:
 *      - Random asymmetric trees (Ring, TropClamp, FSM8) 100% bit-exact vs naive recursion.
 *      - Skewed comb trees of depth 100,000 (right-skewed, left-skewed, alternating zigzag)
 *        evaluated in <= 2 stack frames in L1 (verified exact vs direct iterative reference).
 *      - Balanced binary tree (N = 65,535 tree nodes) asserting max_stack_depth <= ceil(log2(N)) + 2.
 *   3. Part C — Zero-Malloc Dynamic RC-Trees (Acar-Blelloch-Vittes):
 *      - Balanced (N=1023), Skewed Comb (N=4097, depth 2048), and Random (N=2047) trees.
 *      - O(log N) RC contraction height verified on all shapes.
 *      - 1,000 random incremental leaf-value & internal-operator edits per tree verified
 *        100% bit-exact against full tree re-evaluation, touching strictly O(log N) nodes!
 *   4. Part D — Guarded Top-s-Level Catalytic TreeEval (s in {1..3}):
 *      - Exact 2^s Ben-Or-Cleve bilinear catalytic evaluator (2x, 4x, 8x at s=1..3, NOT 27x!)
 *        with 100% bit-exact output & 100% bit-exact dirty memory restoration (memcmp == 0).
 *      - Exact Cook-Mertz degree-D interpolation over BabyBear p = 2013265921 (D=3,4, s=1..3)
 *        proving exact (D+1)^s < 2^(D*s) call counts & 100% bit-exact dirty restoration.
 *      - Negative controls: s > 3 rejected, pointer aliasing rejected, capacity checks.
 */

#include <assert.h>
#include <inttypes.h>
#include <limits.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

#include "zcvid_tree_monoid.h"

/* ============================================================================
 * Deterministic SplitMix64 PRNG
 * ============================================================================ */

typedef struct TestRng {
    uint64_t state;
} TestRng;

static uint64_t rng_u64(TestRng *rng) {
    uint64_t z = (rng->state += 0x9E3779B97F4A7C15ULL);
    z = (z ^ (z >> 30u)) * 0xBF58476D1CE4E5B9ULL;
    z = (z ^ (z >> 27u)) * 0x94D049BB133111EBULL;
    return z ^ (z >> 31u);
}

static int64_t rng_i64(TestRng *rng) {
    return zc_tm_u64_to_i64_bits(rng_u64(rng));
}

static uint32_t ceil_log2_u32(uint32_t n) {
    if (n <= 1u) {
        return 0u;
    }
    uint32_t x = n - 1u;
    uint32_t bits = 0u;
    while (x > 0u) {
        x >>= 1u;
        bits += 1u;
    }
    return bits;
}

/* ============================================================================
 * Static BSS Buffers (Zero Malloc, Zero Large Stack Frames)
 * ============================================================================ */

#define COMB_DEPTH     100000u
#define TAPE_NODE_CAP  ((COMB_DEPTH * 4u) + 32u)
#define TAPE_OPEN_CAP  (COMB_DEPTH + 16u)

static ZcFlatTapeNode g_tape_nodes[TAPE_NODE_CAP];
static uint32_t       g_tape_open_stack[TAPE_OPEN_CAP];
static uint8_t        g_comb_ops[COMB_DEPTH];
static int64_t        g_comb_leaves[COMB_DEPTH + 1u];

#define RC_MAX_N       4097u
#define RC_CAP_MAX     ((RC_MAX_N * 3u) + 8u)

static ZcRcBaseNode     g_rc_base[RC_MAX_N];
static ZcRcClusterNode  g_rc_clusters[RC_CAP_MAX];
static uint32_t         g_rc_base_to_rc[RC_MAX_N];
static ZcRcBuildScratch g_rc_scratch[RC_CAP_MAX];
static uint32_t         g_rc_active_list[RC_CAP_MAX];
static uint32_t         g_rc_eval_stack_node[RC_MAX_N];
static uint8_t          g_rc_eval_stack_state[RC_MAX_N];
static int64_t          g_rc_eval_vals[RC_MAX_N];

/* Part D static tree buffers */
#define BOC_H_MAX      8u
#define BOC_LEAVES_MAX (1u << BOC_H_MAX)
static uint8_t  g_boc_ops[BOC_LEAVES_MAX];
static uint64_t g_boc_leaves[BOC_LEAVES_MAX];

#define CM_LEAVES_MAX  1024u /* covers 3^6=729 and 4^5=1024 */
static uint32_t g_cm_leaves[CM_LEAVES_MAX];

/* ============================================================================
 * TEST 1 — Part A: Closed 1-Hole Context Monoids
 * ============================================================================ */

static void test_part_a_context_monoids(void) {
    TestRng rng = { 0xA11CE5EED1234567ULL };

    /* 1. ZcCtxRing (16 B) */
    ZcCtxRing rid = zc_ctx_ring_id();
    for (uint32_t i = 0u; i < 10000u; ++i) {
        ZcCtxRing f = zc_ctx_ring_make(rng_i64(&rng), rng_i64(&rng));
        ZcCtxRing g = zc_ctx_ring_make(rng_i64(&rng), rng_i64(&rng));
        ZcCtxRing h = zc_ctx_ring_make(rng_i64(&rng), rng_i64(&rng));
        int64_t y = rng_i64(&rng);

        /* Identity */
        assert(zc_ctx_ring_apply(rid, y) == y);
        ZcCtxRing id_f = zc_ctx_ring_compose(rid, f);
        ZcCtxRing f_id = zc_ctx_ring_compose(f, rid);
        assert(id_f.a == f.a && id_f.b == f.b);
        assert(f_id.a == f.a && f_id.b == f.b);

        /* Composition soundness: (f o g)(y) == f(g(y)) */
        ZcCtxRing fg = zc_ctx_ring_compose(f, g);
        assert(zc_ctx_ring_apply(fg, y) == zc_ctx_ring_apply(f, zc_ctx_ring_apply(g, y)));

        /* Associativity: (f o g) o h == f o (g o h) */
        ZcCtxRing lhs = zc_ctx_ring_compose(fg, h);
        ZcCtxRing rhs = zc_ctx_ring_compose(f, zc_ctx_ring_compose(g, h));
        assert(lhs.a == rhs.a && lhs.b == rhs.b);

        /* Binary operator 1-hole exactness (ADD, SUB, MUL, both left/right holes) */
        int64_t k = rng_i64(&rng);
        for (uint32_t op = 0u; op < 3u; ++op) {
            ZcCtxRing cl = zc_ctx_ring_from_op((ZcRingOp)op, k, true);
            ZcCtxRing cr = zc_ctx_ring_from_op((ZcRingOp)op, k, false);
            assert(zc_ctx_ring_apply(cl, y) == zc_ctx_ring_eval_op((ZcRingOp)op, y, k));
            assert(zc_ctx_ring_apply(cr, y) == zc_ctx_ring_eval_op((ZcRingOp)op, k, y));
        }
    }

    /* 2. ZcCtxTropClamp (8 B) — including inverted clamps (alpha > beta) and INT32 extremes */
    ZcCtxTropClamp tid = zc_ctx_trop_id();
    const int32_t extremes[6] = { INT32_MIN, -1000, -1, 0, 1000, INT32_MAX };
    for (uint32_t i = 0u; i < 10000u; ++i) {
        int32_t a1 = (i < 36u) ? extremes[i % 6u] : (int32_t)(uint32_t)rng_u64(&rng);
        int32_t b1 = (i < 36u) ? extremes[(i / 6u) % 6u] : (int32_t)(uint32_t)rng_u64(&rng);
        int32_t a2 = (int32_t)(uint32_t)rng_u64(&rng);
        int32_t b2 = (int32_t)(uint32_t)rng_u64(&rng);
        int32_t a3 = (int32_t)(uint32_t)rng_u64(&rng);
        int32_t b3 = (int32_t)(uint32_t)rng_u64(&rng);
        int32_t y  = (i < 6u) ? extremes[i] : (int32_t)(uint32_t)rng_u64(&rng);

        ZcCtxTropClamp f = zc_ctx_trop_make(a1, b1);
        ZcCtxTropClamp g = zc_ctx_trop_make(a2, b2);
        ZcCtxTropClamp h = zc_ctx_trop_make(a3, b3);

        assert(zc_ctx_trop_apply(tid, y) == y);
        ZcCtxTropClamp id_f = zc_ctx_trop_compose(tid, f);
        ZcCtxTropClamp f_id = zc_ctx_trop_compose(f, tid);
        assert(zc_ctx_trop_apply(id_f, y) == zc_ctx_trop_apply(f, y));
        assert(zc_ctx_trop_apply(f_id, y) == zc_ctx_trop_apply(f, y));

        ZcCtxTropClamp fg = zc_ctx_trop_compose(f, g);
        assert(zc_ctx_trop_apply(fg, y) == zc_ctx_trop_apply(f, zc_ctx_trop_apply(g, y)));

        ZcCtxTropClamp lhs = zc_ctx_trop_compose(fg, h);
        ZcCtxTropClamp rhs = zc_ctx_trop_compose(f, zc_ctx_trop_compose(g, h));
        assert(zc_ctx_trop_apply(lhs, y) == zc_ctx_trop_apply(rhs, y));
    }

    /* 3. ZcCtxFsm8 (8 B) */
    ZcCtxFsm8 fid = zc_ctx_fsm8_id();
    for (uint32_t i = 0u; i < 4000u; ++i) {
        uint8_t m1[8], m2[8], m3[8];
        uint64_t r1 = rng_u64(&rng);
        uint64_t r2 = rng_u64(&rng);
        uint64_t r3 = rng_u64(&rng);
        for (uint32_t s = 0u; s < 8u; ++s) {
            m1[s] = (uint8_t)((r1 >> (s * 8u)) & 7u);
            m2[s] = (uint8_t)((r2 >> (s * 8u)) & 7u);
            m3[s] = (uint8_t)((r3 >> (s * 8u)) & 7u);
        }
        ZcCtxFsm8 f = zc_ctx_fsm8_from_array(m1);
        ZcCtxFsm8 g = zc_ctx_fsm8_from_array(m2);
        ZcCtxFsm8 h = zc_ctx_fsm8_from_array(m3);

        assert(zc_ctx_fsm8_compose(fid, f).table == f.table);
        assert(zc_ctx_fsm8_compose(f, fid).table == f.table);

        ZcCtxFsm8 fg = zc_ctx_fsm8_compose(f, g);
        ZcCtxFsm8 lhs = zc_ctx_fsm8_compose(fg, h);
        ZcCtxFsm8 rhs = zc_ctx_fsm8_compose(f, zc_ctx_fsm8_compose(g, h));
        assert(lhs.table == rhs.table);

        for (uint8_t s = 0u; s < 8u; ++s) {
            assert(zc_ctx_fsm8_apply(fid, s) == s);
            assert(zc_ctx_fsm8_apply(fg, s) == zc_ctx_fsm8_apply(f, zc_ctx_fsm8_apply(g, s)));
        }
    }

    printf("[PASS] Part A: Context Monoids (ZcCtxRing=%zu B, ZcCtxTropClamp=%zu B, ZcCtxFsm8=%zu B; 24,000 exact checks)\n",
           sizeof(ZcCtxRing), sizeof(ZcCtxTropClamp), sizeof(ZcCtxFsm8));
}

/* ============================================================================
 * TEST 2 — Part B: Heavy-Child-Last + Context Compression on ZcFlatTape
 * ============================================================================ */

static int64_t naive_eval_tape_ring(const ZcFlatTape *tape, uint32_t idx) {
    if (tape->nodes[idx].kind == (uint32_t)ZC_TAPE_INT64) {
        return zc_tm_u64_to_i64_bits(tape->nodes[idx].payload);
    }
    uint32_t op = 0u, li = 0u, ri = 0u, ls = 0u, rs = 0u;
    bool ok = zc_tape_expr_unpack_internal(tape, idx, &op, &li, &ri, &ls, &rs);
    assert(ok);
    (void)ok;
    int64_t lv = naive_eval_tape_ring(tape, li);
    int64_t rv = naive_eval_tape_ring(tape, ri);
    return zc_ctx_ring_eval_op((ZcRingOp)op, lv, rv);
}

static int32_t naive_eval_tape_trop(const ZcFlatTape *tape, uint32_t idx) {
    if (tape->nodes[idx].kind == (uint32_t)ZC_TAPE_INT64) {
        uint32_t raw32 = (uint32_t)(tape->nodes[idx].payload & 0xFFFFFFFFULL);
        int32_t v = 0;
        memcpy(&v, &raw32, sizeof(v));
        return v;
    }
    uint32_t op = 0u, li = 0u, ri = 0u, ls = 0u, rs = 0u;
    bool ok = zc_tape_expr_unpack_internal(tape, idx, &op, &li, &ri, &ls, &rs);
    assert(ok);
    (void)ok;
    int32_t lv = naive_eval_tape_trop(tape, li);
    int32_t rv = naive_eval_tape_trop(tape, ri);
    return zc_ctx_trop_eval_op((ZcTropOp)op, lv, rv);
}

static uint8_t naive_eval_tape_fsm8(const ZcFlatTape *tape, uint32_t idx, const ZcFsm8BinOp *ops) {
    if (tape->nodes[idx].kind == (uint32_t)ZC_TAPE_INT64) {
        return (uint8_t)(tape->nodes[idx].payload & 7ULL);
    }
    uint32_t op = 0u, li = 0u, ri = 0u, ls = 0u, rs = 0u;
    bool ok = zc_tape_expr_unpack_internal(tape, idx, &op, &li, &ri, &ls, &rs);
    assert(ok);
    (void)ok;
    uint8_t lv = naive_eval_tape_fsm8(tape, li, ops);
    uint8_t rv = naive_eval_tape_fsm8(tape, ri, ops);
    return ops[op].combine[lv][rv];
}

static void build_random_tape_tree(
    ZcFlatTape *tape,
    uint32_t    n_leaves,
    uint32_t    n_ops,
    TestRng    *rng
) {
    if (n_leaves == 1u) {
        bool ok = zc_tape_expr_push_leaf_i64(tape, rng_i64(rng), NULL);
        assert(ok);
        (void)ok;
        return;
    }
    uint32_t op = (uint32_t)(rng_u64(rng) % (uint64_t)n_ops);
    /* Skew split intentionally to create varied asymmetric shapes. */
    uint32_t left_leaves = 1u + (uint32_t)(rng_u64(rng) % (uint64_t)(n_leaves - 1u));
    uint32_t right_leaves = n_leaves - left_leaves;
    bool ok = zc_tape_expr_open_op(tape, op, NULL);
    assert(ok);
    build_random_tape_tree(tape, left_leaves, n_ops, rng);
    build_random_tape_tree(tape, right_leaves, n_ops, rng);
    ok = zc_tape_expr_close_op(tape, NULL);
    assert(ok);
    (void)ok;
}

static void build_balanced_tape_tree(
    ZcFlatTape *tape,
    uint32_t    height,
    TestRng    *rng
) {
    if (height == 0u) {
        bool ok = zc_tape_expr_push_leaf_i64(tape, rng_i64(rng), NULL);
        assert(ok);
        (void)ok;
        return;
    }
    uint32_t op = (uint32_t)(rng_u64(rng) % 3ULL);
    bool ok = zc_tape_expr_open_op(tape, op, NULL);
    assert(ok);
    build_balanced_tape_tree(tape, height - 1u, rng);
    build_balanced_tape_tree(tape, height - 1u, rng);
    ok = zc_tape_expr_close_op(tape, NULL);
    assert(ok);
    (void)ok;
}

static void test_part_b_flattape_hcl(void) {
    TestRng rng = { 0xB00BFACE13579BDFULL };
    ZcFlatTape tape;

    /* 1. 100 random asymmetric trees (Ring, TropClamp, FSM8) exact vs naive recursion */
    ZcFsm8BinOp fsm_ops[3];
    for (uint32_t op = 0u; op < 3u; ++op) {
        for (uint32_t a = 0u; a < 8u; ++a) {
            for (uint32_t b = 0u; b < 8u; ++b) {
                fsm_ops[op].combine[a][b] = (uint8_t)(rng_u64(&rng) & 7ULL);
            }
        }
    }

    uint32_t max_rand_stack = 0u;
    for (uint32_t trial = 0u; trial < 100u; ++trial) {
        uint32_t n_leaves = 2u + (uint32_t)(rng_u64(&rng) % 400u);
        uint32_t n_tree_nodes = (2u * n_leaves) - 1u;
        uint32_t stack_limit = ceil_log2_u32(n_tree_nodes) + 2u;

        /* Ring */
        assert(zc_flattape_init(&tape, g_tape_nodes, TAPE_NODE_CAP, g_tape_open_stack, TAPE_OPEN_CAP));
        build_random_tape_tree(&tape, n_leaves, 3u, &rng);
        assert(zc_flattape_is_balanced(&tape));
        int64_t got_ring = 0;
        ZcTapeHclStats st;
        assert(zc_flattape_eval_ring_hcl(&tape, 0u, &got_ring, &st));
        int64_t ref_ring = naive_eval_tape_ring(&tape, 0u);
        assert(got_ring == ref_ring);
        assert(st.max_stack_depth <= stack_limit);
        if (st.max_stack_depth > max_rand_stack) {
            max_rand_stack = st.max_stack_depth;
        }

        /* TropClamp */
        assert(zc_flattape_init(&tape, g_tape_nodes, TAPE_NODE_CAP, g_tape_open_stack, TAPE_OPEN_CAP));
        build_random_tape_tree(&tape, n_leaves, 2u, &rng);
        assert(zc_flattape_is_balanced(&tape));
        int32_t got_trop = 0;
        assert(zc_flattape_eval_trop_hcl(&tape, 0u, &got_trop, &st));
        int32_t ref_trop = naive_eval_tape_trop(&tape, 0u);
        assert(got_trop == ref_trop);
        assert(st.max_stack_depth <= stack_limit);

        /* FSM8 */
        assert(zc_flattape_init(&tape, g_tape_nodes, TAPE_NODE_CAP, g_tape_open_stack, TAPE_OPEN_CAP));
        build_random_tape_tree(&tape, n_leaves, 3u, &rng);
        assert(zc_flattape_is_balanced(&tape));
        uint8_t got_fsm = 0u;
        assert(zc_flattape_eval_fsm8_hcl(&tape, 0u, fsm_ops, 3u, &got_fsm, &st));
        uint8_t ref_fsm = naive_eval_tape_fsm8(&tape, 0u, fsm_ops);
        assert(got_fsm == ref_fsm);
        assert(st.max_stack_depth <= stack_limit);
    }

    /* 2. Balanced binary tree of height 15 (32,768 leaves, 65,535 tree nodes) */
    assert(zc_flattape_init(&tape, g_tape_nodes, TAPE_NODE_CAP, g_tape_open_stack, TAPE_OPEN_CAP));
    build_balanced_tape_tree(&tape, 15u, &rng);
    assert(zc_flattape_is_balanced(&tape));
    int64_t bal_got = 0;
    ZcTapeHclStats bal_st;
    assert(zc_flattape_eval_ring_hcl(&tape, 0u, &bal_got, &bal_st));
    int64_t bal_ref = naive_eval_tape_ring(&tape, 0u);
    assert(bal_got == bal_ref);
    uint32_t bal_limit = ceil_log2_u32(65535u) + 2u; /* 18 */
    assert(bal_st.max_stack_depth <= bal_limit);
    assert(bal_st.max_stack_depth <= 24u);

    /* 3. Skewed comb tree of depth 100,000 (right-skewed, left-skewed, and alternating zigzag!) */
    uint32_t comb_max_stack_all = 0u;
    for (uint32_t mode = 0u; mode < 3u; ++mode) {
        /* mode 0: right-skewed, mode 1: left-skewed, mode 2: alternating zigzag */
        for (uint32_t i = 0u; i < COMB_DEPTH; ++i) {
            g_comb_ops[i] = (uint8_t)(rng_u64(&rng) % 3ULL);
            g_comb_leaves[i] = rng_i64(&rng);
        }
        g_comb_leaves[COMB_DEPTH] = rng_i64(&rng);

        /* Build iteratively in ZcFlatTape (zero C recursion!). */
        assert(zc_flattape_init(&tape, g_tape_nodes, TAPE_NODE_CAP, g_tape_open_stack, TAPE_OPEN_CAP));
        /* Open COMB_DEPTH nested containers; when heavy is right, push left leaf BEFORE descending;
         * when heavy is left, push right leaf AFTER closing inner subtree! */
        for (uint32_t i = 0u; i < COMB_DEPTH; ++i) {
            bool heavy_right = (mode == 0u) || ((mode == 2u) && ((i & 1u) == 0u));
            assert(zc_tape_expr_open_op(&tape, (uint32_t)g_comb_ops[i], NULL));
            if (heavy_right) {
                assert(zc_tape_expr_push_leaf_i64(&tape, g_comb_leaves[i], NULL));
            }
        }
        /* Deepest leaf at depth COMB_DEPTH */
        assert(zc_tape_expr_push_leaf_i64(&tape, g_comb_leaves[COMB_DEPTH], NULL));
        /* Close from bottom up; if heavy was left, push right leaf just before closing. */
        for (uint32_t rev = COMB_DEPTH; rev > 0u; --rev) {
            uint32_t i = rev - 1u;
            bool heavy_right = (mode == 0u) || ((mode == 2u) && ((i & 1u) == 0u));
            if (!heavy_right) {
                assert(zc_tape_expr_push_leaf_i64(&tape, g_comb_leaves[i], NULL));
            }
            assert(zc_tape_expr_close_op(&tape, NULL));
        }
        assert(zc_flattape_is_balanced(&tape));

        /* Evaluate with HCL + Context Compression! */
        int64_t comb_got = 0;
        ZcTapeHclStats comb_st;
        assert(zc_flattape_eval_ring_hcl(&tape, 0u, &comb_got, &comb_st));

        /* Independent bottom-up exact iterative reference! */
        int64_t comb_ref = g_comb_leaves[COMB_DEPTH];
        for (uint32_t rev = COMB_DEPTH; rev > 0u; --rev) {
            uint32_t i = rev - 1u;
            bool heavy_right = (mode == 0u) || ((mode == 2u) && ((i & 1u) == 0u));
            if (heavy_right) {
                comb_ref = zc_ctx_ring_eval_op((ZcRingOp)g_comb_ops[i], g_comb_leaves[i], comb_ref);
            } else {
                comb_ref = zc_ctx_ring_eval_op((ZcRingOp)g_comb_ops[i], comb_ref, g_comb_leaves[i]);
            }
        }
        assert(comb_got == comb_ref);
        assert(comb_st.max_stack_depth <= 2u); /* Literally 1 frame for depth-100,000 comb! */
        if (comb_st.max_stack_depth > comb_max_stack_all) {
            comb_max_stack_all = comb_st.max_stack_depth;
        }
    }

    printf("[PASS] Part B: ZcFlatTape Heavy-Child-Last (comb depth=%u -> max_stack=%u frame, "
           "balanced N=65535 -> max_stack=%u frames <= 24, random max=%u)\n",
           COMB_DEPTH, comb_max_stack_all, bal_st.max_stack_depth, max_rand_stack);
}

/* ============================================================================
 * TEST 3 — Part C: Zero-Malloc Dynamic RC-Trees (Acar-Blelloch-Vittes)
 * ============================================================================ */

/* Non-recursive post-order full tree evaluator (zero C stack recursion risk on 2048-deep comb). */
static int64_t ref_eval_rc_base_full(const ZcRcBaseNode *nodes, uint32_t root) {
    uint32_t sp = 0u;
    g_rc_eval_stack_node[0]  = root;
    g_rc_eval_stack_state[0] = 0u;
    sp = 1u;

    while (sp > 0u) {
        uint32_t top = sp - 1u;
        uint32_t u = g_rc_eval_stack_node[top];
        uint8_t  st = g_rc_eval_stack_state[top];
        if (nodes[u].is_leaf != 0u) {
            g_rc_eval_vals[u] = nodes[u].leaf_val;
            sp -= 1u;
        } else if (st == 0u) {
            g_rc_eval_stack_state[top] = 1u;
            g_rc_eval_stack_node[sp]   = nodes[u].left;
            g_rc_eval_stack_state[sp]  = 0u;
            sp += 1u;
        } else if (st == 1u) {
            g_rc_eval_stack_state[top] = 2u;
            g_rc_eval_stack_node[sp]   = nodes[u].right;
            g_rc_eval_stack_state[sp]  = 0u;
            sp += 1u;
        } else {
            int64_t lv = g_rc_eval_vals[nodes[u].left];
            int64_t rv = g_rc_eval_vals[nodes[u].right];
            g_rc_eval_vals[u] = zc_ctx_ring_eval_op((ZcRingOp)nodes[u].op, lv, rv);
            sp -= 1u;
        }
    }
    return g_rc_eval_vals[root];
}

static void verify_rc_tree_with_1000_updates(
    const char *label,
    uint32_t    n_nodes,
    uint32_t    root,
    TestRng    *rng,
    uint32_t   *out_height,
    uint32_t   *out_max_touched
) {
    ZcRcTree rc;
    bool ok = zc_rc_tree_build(
        &rc,
        g_rc_base,
        n_nodes,
        root,
        g_rc_clusters,
        RC_CAP_MAX,
        g_rc_base_to_rc,
        g_rc_scratch,
        g_rc_active_list
    );
    assert(ok);
    (void)ok;

    /* Assert strictly O(log N) contraction height! */
    uint32_t height_cap = (3u * ceil_log2_u32(n_nodes)) + 4u;
    assert(rc.rc_height <= height_cap);

    /* Initial root value matches full evaluation. */
    int64_t init_ref = ref_eval_rc_base_full(g_rc_base, root);
    assert(zc_rc_tree_root_value(&rc) == init_ref);

    /* 1,000 random incremental leaf-value AND internal-operator edits! */
    uint32_t max_touched = 0u;
    for (uint32_t edit = 0u; edit < 1000u; ++edit) {
        uint32_t idx = (uint32_t)(rng_u64(rng) % (uint64_t)n_nodes);
        uint32_t touched = 0u;
        if (g_rc_base[idx].is_leaf != 0u) {
            int64_t new_val = rng_i64(rng);
            assert(zc_rc_tree_update_leaf(&rc, idx, new_val, &touched));
        } else {
            ZcRingOp new_op = (ZcRingOp)(rng_u64(rng) % 3ULL);
            assert(zc_rc_tree_update_op(&rc, idx, new_op, &touched));
        }
        assert(touched <= rc.rc_height + 1u);
        if (touched > max_touched) {
            max_touched = touched;
        }
        int64_t got = zc_rc_tree_root_value(&rc);
        int64_t ref = ref_eval_rc_base_full(g_rc_base, root);
        assert(got == ref);
    }

    *out_height = rc.rc_height;
    *out_max_touched = max_touched;
    (void)label;
}

static uint32_t build_random_rc_subtree(uint32_t n_leaves, uint32_t *cursor, TestRng *rng) {
    uint32_t id = *cursor;
    *cursor += 1u;
    memset(&g_rc_base[id], 0, sizeof(g_rc_base[id]));
    g_rc_base[id].parent = ZC_RC_NONE;
    if (n_leaves == 1u) {
        g_rc_base[id].left     = ZC_RC_NONE;
        g_rc_base[id].right    = ZC_RC_NONE;
        g_rc_base[id].is_leaf  = 1u;
        g_rc_base[id].leaf_val = rng_i64(rng);
        return id;
    }
    uint32_t left_leaves = 1u + (uint32_t)(rng_u64(rng) % (uint64_t)(n_leaves - 1u));
    uint32_t right_leaves = n_leaves - left_leaves;
    g_rc_base[id].is_leaf = 0u;
    g_rc_base[id].op      = (uint8_t)(rng_u64(rng) % 3ULL);
    g_rc_base[id].left    = build_random_rc_subtree(left_leaves, cursor, rng);
    g_rc_base[id].right   = build_random_rc_subtree(right_leaves, cursor, rng);
    return id;
}

static void test_part_c_dynamic_rc_trees(void) {
    TestRng rng = { 0xC0FFEE123456789BULL };

    /* 1. Balanced binary tree (N = 1023, height 9) */
    uint32_t bal_n = 1023u;
    for (uint32_t i = 0u; i < bal_n; ++i) {
        memset(&g_rc_base[i], 0, sizeof(g_rc_base[i]));
        g_rc_base[i].parent = ZC_RC_NONE;
        if ((2u * i) + 2u < bal_n) {
            g_rc_base[i].is_leaf = 0u;
            g_rc_base[i].op      = (uint8_t)(rng_u64(&rng) % 3ULL);
            g_rc_base[i].left    = (2u * i) + 1u;
            g_rc_base[i].right   = (2u * i) + 2u;
        } else {
            g_rc_base[i].is_leaf  = 1u;
            g_rc_base[i].left     = ZC_RC_NONE;
            g_rc_base[i].right    = ZC_RC_NONE;
            g_rc_base[i].leaf_val = rng_i64(&rng);
        }
    }
    uint32_t bal_h = 0u, bal_t = 0u;
    verify_rc_tree_with_1000_updates("balanced", bal_n, 0u, &rng, &bal_h, &bal_t);

    /* 2. Skewed comb tree (N = 4097 = 2048 internal + 2049 leaves, original depth = 2048!) */
    uint32_t comb_internal = 2048u;
    uint32_t comb_n = (2u * comb_internal) + 1u; /* 4097 */
    for (uint32_t i = 0u; i < comb_internal; ++i) {
        uint32_t int_id  = 2u * i;
        uint32_t leaf_id = (2u * i) + 1u;
        uint32_t next_id = (i + 1u < comb_internal) ? (2u * (i + 1u)) : (2u * comb_internal);

        memset(&g_rc_base[int_id], 0, sizeof(g_rc_base[int_id]));
        g_rc_base[int_id].parent  = ZC_RC_NONE;
        g_rc_base[int_id].is_leaf = 0u;
        g_rc_base[int_id].op      = (uint8_t)(rng_u64(&rng) % 3ULL);
        /* Alternate left/right skew to exercise both rake directions! */
        if ((i & 1u) == 0u) {
            g_rc_base[int_id].left  = leaf_id;
            g_rc_base[int_id].right = next_id;
        } else {
            g_rc_base[int_id].left  = next_id;
            g_rc_base[int_id].right = leaf_id;
        }

        memset(&g_rc_base[leaf_id], 0, sizeof(g_rc_base[leaf_id]));
        g_rc_base[leaf_id].parent   = ZC_RC_NONE;
        g_rc_base[leaf_id].left     = ZC_RC_NONE;
        g_rc_base[leaf_id].right    = ZC_RC_NONE;
        g_rc_base[leaf_id].is_leaf  = 1u;
        g_rc_base[leaf_id].leaf_val = rng_i64(&rng);
    }
    uint32_t deep_leaf = 2u * comb_internal;
    memset(&g_rc_base[deep_leaf], 0, sizeof(g_rc_base[deep_leaf]));
    g_rc_base[deep_leaf].parent   = ZC_RC_NONE;
    g_rc_base[deep_leaf].left     = ZC_RC_NONE;
    g_rc_base[deep_leaf].right    = ZC_RC_NONE;
    g_rc_base[deep_leaf].is_leaf  = 1u;
    g_rc_base[deep_leaf].leaf_val = rng_i64(&rng);

    uint32_t comb_h = 0u, comb_t = 0u;
    verify_rc_tree_with_1000_updates("comb_4097", comb_n, 0u, &rng, &comb_h, &comb_t);

    /* 3. Random asymmetric binary tree (N = 2047) */
    uint32_t rand_cursor = 0u;
    uint32_t rand_root = build_random_rc_subtree(1024u, &rand_cursor, &rng);
    assert(rand_cursor == 2047u);
    uint32_t rand_h = 0u, rand_t = 0u;
    verify_rc_tree_with_1000_updates("random_2047", rand_cursor, rand_root, &rng, &rand_h, &rand_t);

    printf("[PASS] Part C: Dynamic RC-Trees (bal1023 h=%u touch<=%u; comb4097[depth 2048] h=%u touch<=%u; "
           "rand2047 h=%u touch<=%u; 3,000/3,000 edits bit-exact)\n",
           bal_h, bal_t, comb_h, comb_t, rand_h, rand_t);
}

/* ============================================================================
 * TEST 4 — Part D: Guarded Top-s-Level Catalytic TreeEval (Ben-Or-Cleve & Cook-Mertz)
 * ============================================================================ */

static void test_part_d_catalytic_treeeval(void) {
    TestRng rng = { 0xDA7ACA7A98765432ULL };

    /* ------------------------------------------------------------------------
     * D1. Exact 2^s Ben-Or-Cleve Bilinear Catalytic Evaluator (s = 1, 2, 3)
     * ------------------------------------------------------------------------ */
    uint32_t h = 8u; /* 256 leaves */
    uint32_t n_leaves = 1u << h;
    for (uint32_t i = 1u; i < n_leaves; ++i) {
        g_boc_ops[i] = (uint8_t)ZC_RING_OP_MUL; /* All MUL -> exact worst-case 2^s multiplier! */
    }
    for (uint32_t i = 0u; i < n_leaves; ++i) {
        g_boc_leaves[i] = rng_u64(&rng) | 1ULL;
    }

    ZcBocTreeView boc_view;
    boc_view.ops    = g_boc_ops;
    boc_view.leaves = g_boc_leaves;
    boc_view.height = h;

    ZcCatTreeStats ref_st = { 0ULL, 0ULL };
    uint64_t ref_all_mul = zc_boc_eval_clean_subtree(&boc_view, 1u, h, &ref_st);
    assert(ref_st.leaf_evals == (uint64_t)n_leaves);

    uint64_t dirty_boc[6];
    uint64_t snap_boc[6];
    uint64_t boc_mults[4] = { 0ULL, 0ULL, 0ULL, 0ULL };

    for (uint32_t s = 1u; s <= 3u; ++s) {
        for (uint32_t k = 0u; k < 6u; ++k) {
            dirty_boc[k] = rng_u64(&rng);
            snap_boc[k]  = dirty_boc[k];
        }
        uint64_t got = 0ULL;
        ZcCatTreeStats st = { 0ULL, 0ULL };
        assert(zc_cat_eval_boc_u64(&boc_view, s, dirty_boc, 6u, &got, &st));
        assert(got == ref_all_mul);
        /* 100% bit-exact restoration of EVERY dirty byte! */
        assert(memcmp(dirty_boc, snap_boc, sizeof(dirty_boc)) == 0);
        /* Exact leaf eval count == 2^s * 2^H (2x, 4x, 8x — NOT 27x at s=3!) */
        uint64_t expected_evals = (1ULL << s) * (uint64_t)n_leaves;
        assert(st.leaf_evals == expected_evals);
        boc_mults[s] = st.leaf_evals / (uint64_t)n_leaves;
    }
    assert(boc_mults[1] == 2ULL && boc_mults[2] == 4ULL && boc_mults[3] == 8ULL);

    /* Mixed ADD/SUB/MUL tree at s = 3 (verify exactness + dirty restoration across 20 random trees) */
    for (uint32_t t = 0u; t < 20u; ++t) {
        for (uint32_t i = 1u; i < n_leaves; ++i) {
            g_boc_ops[i] = (uint8_t)(rng_u64(&rng) % 3ULL);
        }
        for (uint32_t i = 0u; i < n_leaves; ++i) {
            g_boc_leaves[i] = rng_u64(&rng);
        }
        for (uint32_t k = 0u; k < 6u; ++k) {
            dirty_boc[k] = rng_u64(&rng);
            snap_boc[k]  = dirty_boc[k];
        }
        uint64_t ref_mix = zc_boc_eval_clean_subtree(&boc_view, 1u, h, NULL);
        uint64_t got_mix = 0ULL;
        ZcCatTreeStats st_mix = { 0ULL, 0ULL };
        assert(zc_cat_eval_boc_u64(&boc_view, 3u, dirty_boc, 6u, &got_mix, &st_mix));
        assert(got_mix == ref_mix);
        assert(memcmp(dirty_boc, snap_boc, sizeof(dirty_boc)) == 0);
        assert(st_mix.leaf_evals <= 8ULL * (uint64_t)n_leaves);
    }

    /* Negative controls for Ben-Or-Cleve: s=4 (blowup), s=0, aliasing, short dirty buffer */
    uint64_t dummy_out = 0ULL;
    assert(!zc_cat_eval_boc_u64(&boc_view, 4u, dirty_boc, 6u, &dummy_out, NULL));
    assert(!zc_cat_eval_boc_u64(&boc_view, 0u, dirty_boc, 6u, &dummy_out, NULL));
    assert(!zc_cat_eval_boc_u64(&boc_view, 3u, dirty_boc, 5u, &dummy_out, NULL));
    assert(!zc_cat_eval_boc_u64(&boc_view, 3u, dirty_boc, 6u, &dirty_boc[2], NULL));

    /* ------------------------------------------------------------------------
     * D2. Exact Cook-Mertz Degree-D Interpolation over BabyBear (p = 2013265921)
     * ------------------------------------------------------------------------ */
    uint32_t dirty_cm[16];
    uint32_t snap_cm[16];
    uint64_t cm_d3_s3_mult = 0ULL;
    uint64_t cm_d4_s3_mult = 0ULL;

    for (uint32_t deg = 3u; deg <= 4u; ++deg) {
        uint32_t cm_h = 4u; /* D=3 -> 81 leaves; D=4 -> 256 leaves */
        uint32_t cm_n = 1u;
        for (uint32_t k = 0u; k < cm_h; ++k) {
            cm_n *= deg;
        }
        for (uint32_t i = 0u; i < cm_n; ++i) {
            g_cm_leaves[i] = (uint32_t)(rng_u64(&rng) % (uint64_t)ZC_BABYBEAR_P);
        }

        ZcCmTreeView cm_view;
        cm_view.leaves   = g_cm_leaves;
        cm_view.degree   = deg;
        cm_view.height   = cm_h;
        cm_view.n_leaves = cm_n;

        uint32_t ref_bb = zc_cm_eval_clean_subtree(&cm_view, 0u, cm_n, cm_h, NULL);

        for (uint32_t s = 1u; s <= 3u; ++s) {
            for (uint32_t k = 0u; k < 16u; ++k) {
                dirty_cm[k] = (uint32_t)(rng_u64(&rng) % (uint64_t)ZC_BABYBEAR_P);
                snap_cm[k]  = dirty_cm[k];
            }
            uint32_t got_bb = 0u;
            ZcCatTreeStats st = { 0ULL, 0ULL };
            assert(zc_cat_eval_cook_mertz_bb(&cm_view, s, dirty_cm, 16u, &got_bb, &st));
            assert(got_bb == ref_bb);
            /* 100% bit-exact restoration of EVERY dirty BabyBear register! */
            assert(memcmp(dirty_cm, snap_cm, sizeof(dirty_cm)) == 0);

            /* Verify exact (D + 1)^s multiplier AND strict dominance over 2^(D * s)! */
            uint64_t expected_mult = 1ULL;
            for (uint32_t k = 0u; k < s; ++k) {
                expected_mult *= (uint64_t)(deg + 1u);
            }
            uint64_t naive_mult = 1ULL << (deg * s);
            assert(expected_mult < naive_mult);
            assert(st.leaf_evals == expected_mult * (uint64_t)cm_n);

            if (deg == 3u && s == 3u) {
                cm_d3_s3_mult = expected_mult;
            }
            if (deg == 4u && s == 3u) {
                cm_d4_s3_mult = expected_mult;
            }
        }

        /* Negative controls for Cook-Mertz: s=4, aliasing, non-canonical dirty >= p */
        uint32_t bad_out = 0u;
        assert(!zc_cat_eval_cook_mertz_bb(&cm_view, 4u, dirty_cm, 16u, &bad_out, NULL));
        assert(!zc_cat_eval_cook_mertz_bb(&cm_view, 2u, dirty_cm, 16u, &dirty_cm[1], NULL));
        dirty_cm[0] = ZC_BABYBEAR_P;
        assert(!zc_cat_eval_cook_mertz_bb(&cm_view, 1u, dirty_cm, 16u, &bad_out, NULL));
    }

    printf("[PASS] Part D: Catalytic TreeEval (Ben-Or-Cleve 2^s = %" PRIu64 "x/%" PRIu64 "x/%" PRIu64 "x "
           "[NOT 27x!]; Cook-Mertz BabyBear D=3 s=3: %" PRIu64 "x < 512x, D=4 s=3: %" PRIu64 "x < 4096x; "
           "100%% bit-exact dirty restoration)\n",
           boc_mults[1], boc_mults[2], boc_mults[3], cm_d3_s3_mult, cm_d4_s3_mult);
}

int main(void) {
    test_part_a_context_monoids();
    test_part_b_flattape_hcl();
    test_part_c_dynamic_rc_trees();
    test_part_d_catalytic_treeeval();
    printf("\nALL WAVE 6 PILLAR 2 C11 TESTS PASSED (4/4)!\n");
    return 0;
}
