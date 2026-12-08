/*
 * test_certified_flat_comp.c - Comprehensive C11 Verification Suite for Brique 5
 *                              (Certified Compilation: Layout -> Flat Byte-Array Machine)
 *
 * Zero heap allocation (`malloc`/`calloc`/`realloc`/`free` completely absent).
 * Verified under `-std=c11 -O3 -Wall -Wextra -Werror -Wpedantic -UNDEBUG`
 * AND `-fsanitize=undefined,address -fno-sanitize-recover=all`.
 */

#include <assert.h>
#include <inttypes.h>
#include <limits.h>
#include <stdalign.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

#include "zcvid_certified_flat_comp.h"
#include "zcvid_region_dps.h"
#include "zcvid_aara_stack.h"
#include "zcvid_inplace_mutation.h"
#include "zcvid_recursion_closures.h"

/* =========================================================================
 * Helper: Exact Lean 4 Witness Fixtures (mirroring ZcvidCertifiedFlatComp.lean)
 * ========================================================================= */

/* witnessTree = node 10 (node 3 (leaf 1) (leaf 2)) (leaf 4) -> 5 nodes = 120 B
 *   eval = 44, mapEval(witnessClos) = 168 */
static const ZcFcSrcTreeNode k_witness_tree_nodes[5] = {
    { 0u,  1, 0u, 0u }, /* 0: leaf 1 */
    { 0u,  2, 0u, 0u }, /* 1: leaf 2 */
    { 1u,  3, 0u, 1u }, /* 2: node 3 (leaf 1) (leaf 2) */
    { 0u,  4, 0u, 0u }, /* 3: leaf 4 */
    { 1u, 10, 2u, 3u }  /* 4: node 10 (2) (3) */
};
static const ZcFcSrcTree k_witness_tree = { k_witness_tree_nodes, 5u, 4u };

/* witnessClos = comp (addK 5) (condPos (mulK 2) (subFrom 10)) -> 5 records = 120 B
 *   f(x) = (x > 0) ? (2*x + 5) : ((10 - x) + 5) */
static const ZcFcSrcCloNode k_witness_clos_nodes[5] = {
    { ZC_FC_CLO_ADD_K,    5, 0u, 0u }, /* 0: addK 5 */
    { ZC_FC_CLO_MUL_K,    2, 0u, 0u }, /* 1: mulK 2 */
    { ZC_FC_CLO_SUB_FROM, 10, 0u, 0u },/* 2: subFrom 10 */
    { ZC_FC_CLO_COND_POS, 0, 1u, 2u }, /* 3: condPos (mulK 2) (subFrom 10) */
    { ZC_FC_CLO_COMP,     0, 0u, 3u }  /* 4: comp (addK 5) (3) */
};
static const ZcFcSrcClos k_witness_clos = { k_witness_clos_nodes, 5u, 4u };

/* witnessCyclicGraph: 5 nodes = 120 B
 *   0(10) -> (1, 2)
 *   1(20) -> (3, 2)
 *   2(-5) -> (3, 0)
 *   3(7)  -> (3, none)   (self-loop!)
 *   4(999)-> (4, none)   (unreachable self-loop!)
 *   Reachable from 0: {0, 1, 2, 3} -> reachSum = 32, mapReachSum = 109 */
static const ZcFcSrcGraphNode k_witness_graph_nodes[5] = {
    {  10, 1u, 2u },
    {  20, 3u, 2u },
    {  -5, 3u, 0u },
    {   7, 3u, ZC_FC_NONE },
    { 999, 4u, ZC_FC_NONE }
};
static const ZcFcSrcGraph k_witness_graph = { k_witness_graph_nodes, 5u };

static void helper_init_src_node(ZcFcSrcNode *n, ZcFcSrcKind kind) {
    memset(n, 0, sizeof(*n));
    n->kind = kind;
}

/* =========================================================================
 * Suite 1: Byte Codec & Signed `int32_t` Relative Byte Offset Algebra
 * ========================================================================= */

static void suite_1_byte_codec_and_rel_offsets(void) {
    _Alignas(16) uint8_t buf[64];
    memset(buf, 0xAA, sizeof(buf));

    /* 1a. u32 little-endian exactness */
    const uint32_t u32_vals[] = { 0u, 1u, 0x12345678u, 0x80000000u, UINT32_MAX };
    for (size_t i = 0u; i < sizeof(u32_vals) / sizeof(u32_vals[0]); ++i) {
        zc_fc_store_u32_le(buf, 8u, u32_vals[i]);
        assert(zc_fc_load_u32_le(buf, 8u) == u32_vals[i]);
    }
    zc_fc_store_u32_le(buf, 0u, 0x11223344u);
    assert(buf[0] == 0x44u && buf[1] == 0x33u && buf[2] == 0x22u && buf[3] == 0x11u);

    /* 1b. i32 little-endian exactness (including INT32_MIN, -1, INT32_MAX) */
    const int32_t i32_vals[] = { 0, 1, -1, -24, 24, INT32_MIN, INT32_MIN + 1, INT32_MAX };
    for (size_t i = 0u; i < sizeof(i32_vals) / sizeof(i32_vals[0]); ++i) {
        zc_fc_store_i32_le(buf, 16u, i32_vals[i]);
        assert(zc_fc_load_i32_le(buf, 16u) == i32_vals[i]);
    }

    /* 1c. i64 little-endian exactness (including INT64_MIN, -1, INT64_MAX) */
    const int64_t i64_vals[] = {
        0, 1, -1, -5, 42,
        INT64_MIN, INT64_MIN + 1, INT64_MAX - 1, INT64_MAX,
        (int64_t)0x0102030405060708LL
    };
    for (size_t i = 0u; i < sizeof(i64_vals) / sizeof(i64_vals[0]); ++i) {
        zc_fc_store_i64_le(buf, 24u, i64_vals[i]);
        assert(zc_fc_load_i64_le(buf, 24u) == i64_vals[i]);
    }
    zc_fc_store_i64_le(buf, 32u, (int64_t)0x0102030405060708LL);
    assert(buf[32] == 0x08u && buf[33] == 0x07u && buf[39] == 0x01u);

    /* 1d. Signed byte-relative offsets: self-loop (0 != INT32_MIN), null, bounds & relocation */
    int32_t rel = 0;
    uint32_t dst = 0u;
    bool is_null = false;

    /* Null sentinel */
    assert(zc_fc_encode_byte_rel(16u, 0u, true, &rel) && rel == ZC_FC_REL_NULL);
    assert(zc_fc_decode_byte_rel(16u, rel, 1024u, &dst, &is_null) && is_null);

    /* Self-loop: rel == 0 != INT32_MIN */
    assert(zc_fc_encode_byte_rel(88u, 88u, false, &rel) && rel == 0 && rel != ZC_FC_REL_NULL);
    assert(zc_fc_decode_byte_rel(88u, rel, 1024u, &dst, &is_null) && !is_null && dst == 88u);

    /* Extreme valid forward & backward offsets within MAX_FLAT_CAP */
    assert(zc_fc_encode_byte_rel(0u, ZC_FC_MAX_FLAT_CAP, false, &rel));
    assert(rel == (int32_t)ZC_FC_MAX_FLAT_CAP);
    assert(zc_fc_decode_byte_rel(0u, rel, ZC_FC_MAX_FLAT_CAP, &dst, &is_null) && !is_null && dst == ZC_FC_MAX_FLAT_CAP);

    assert(zc_fc_encode_byte_rel(ZC_FC_MAX_FLAT_CAP, 0u, false, &rel));
    assert(rel == -(int32_t)ZC_FC_MAX_FLAT_CAP && rel != ZC_FC_REL_NULL);
    assert(zc_fc_decode_byte_rel(ZC_FC_MAX_FLAT_CAP, rel, ZC_FC_MAX_FLAT_CAP, &dst, &is_null) && !is_null && dst == 0u);

    /* Relocation shift invariance: encode(src+delta, dst+delta) == encode(src, dst) */
    const uint32_t deltas[] = { 8u, 24u, 256u, 65536u };
    for (size_t i = 0u; i < sizeof(deltas) / sizeof(deltas[0]); ++i) {
        int32_t r0 = 0, r1 = 0;
        assert(zc_fc_encode_byte_rel(120u, 48u, false, &r0));
        assert(zc_fc_encode_byte_rel(120u + deltas[i], 48u + deltas[i], false, &r1));
        assert(r0 == r1 && r0 == -72);
        assert(zc_fc_decode_byte_rel(120u + deltas[i], r0, 100000u, &dst, &is_null) &&
               !is_null && dst == 48u + deltas[i]);
    }

    /* Out-of-bounds rejection */
    assert(!zc_fc_encode_byte_rel(ZC_FC_MAX_FLAT_CAP + 8u, 0u, false, &rel));
    assert(!zc_fc_decode_byte_rel(16u, -24, 1024u, &dst, &is_null));
    assert(!zc_fc_decode_byte_rel(1000u, 40, 1024u, &dst, &is_null));

    printf("  [PASS] Suite 1: Exact Little-Endian Byte Codec & Signed int32_t Relative Offset Algebra\n");
}

/* =========================================================================
 * Suite 2: FlatMem Safety & Adversarial Rejection (UAF, Strict-Aliasing, Align, OOM)
 * ========================================================================= */

static void suite_2_flatmem_adversarial_safety(void) {
    _Alignas(16) uint8_t buf[256];
    ZcFcShadowCell shadow[256u / ZC_FC_ALIGN];
    ZcFcMem m;

    /* Invalid init arguments */
    assert(zc_fc_mem_init(NULL, buf, 256u, shadow, 32u) == ZC_FC_ERR_INVALID_ARG);
    assert(zc_fc_mem_init(&m, buf, 250u, shadow, 32u) == ZC_FC_ERR_INVALID_ARG); /* misaligned cap */
    assert(zc_fc_mem_init(&m, buf, 256u, shadow, 16u) == ZC_FC_ERR_INVALID_ARG); /* shadow too small */
    assert(zc_fc_mem_init(&m, buf, 256u, shadow, 32u) == ZC_FC_OK);

    /* Allocation outside any live region -> ZC_FC_ERR_REGION_ESCAPE */
    uint32_t off = 0u;
    assert(zc_fc_alloc_obj(&m, ZC_FC_EFF_TREE_NODE, 24u, &off) == ZC_FC_ERR_REGION_ESCAPE);
    /* Even an empty graph cannot be emitted at frame depth 0 */
    ZcFcSrcGraph empty_g = { NULL, 0u };
    uint32_t gbase = 0u;
    assert(zc_fc_emit_graph_flat(&m, &empty_g, &gbase) == ZC_FC_ERR_REGION_ESCAPE);

    /* Push frame 0 (16 B), allocate TreeNode (24 B) at offset 16 */
    assert(zc_fc_push_frame(&m) == ZC_FC_OK);
    assert(m.sp == 16u && m.frame_depth == 1u);
    assert(zc_fc_alloc_obj(&m, ZC_FC_EFF_TREE_NODE, 24u, &off) == ZC_FC_OK && off == 16u);
    assert(zc_fc_check_safe_access(&m, 16u, 24u, ZC_FC_EFF_TREE_NODE) == ZC_FC_OK);

    /* Negative 1: Misaligned offset or size -> ZC_FC_ERR_MISALIGNED */
    assert(zc_fc_check_safe_access(&m, 17u, 24u, ZC_FC_EFF_TREE_NODE) == ZC_FC_ERR_MISALIGNED);
    assert(zc_fc_check_safe_access(&m, 16u, 20u, ZC_FC_EFF_TREE_NODE) == ZC_FC_ERR_MISALIGNED);
    assert(zc_fc_alloc_obj(&m, ZC_FC_EFF_TREE_NODE, 12u, &off) == ZC_FC_ERR_MISALIGNED);

    /* Negative 2: Strict-aliasing punning (wrong EffTag OR partial sub-span!) -> ZC_FC_ERR_STRICT_ALIAS */
    assert(zc_fc_check_safe_access(&m, 16u, 24u, ZC_FC_EFF_GRAPH_NODE) == ZC_FC_ERR_STRICT_ALIAS);
    assert(zc_fc_check_safe_access(&m, 16u, 24u, ZC_FC_EFF_CLO_REC) == ZC_FC_ERR_STRICT_ALIAS);
    assert(zc_fc_check_safe_access(&m, 16u, 16u, ZC_FC_EFF_TREE_NODE) == ZC_FC_ERR_STRICT_ALIAS);
    assert(zc_fc_check_safe_access(&m, 24u, 16u, ZC_FC_EFF_TREE_NODE) == ZC_FC_ERR_STRICT_ALIAS);
    assert(zc_fc_check_safe_access(&m, 0u, 16u, ZC_FC_EFF_TREE_NODE) == ZC_FC_ERR_STRICT_ALIAS);

    /* Negative 3: Stack overflow -> ZC_FC_ERR_STACK_OVERFLOW */
    assert(zc_fc_alloc_obj(&m, ZC_FC_EFF_TREE_NODE, 224u, &off) == ZC_FC_ERR_STACK_OVERFLOW);
    assert(zc_fc_check_safe_access(&m, 240u, 24u, ZC_FC_EFF_TREE_NODE) == ZC_FC_ERR_STACK_OVERFLOW);

    /* Push inner frame 1, alloc CloRec at offset 56, pop frame 1 -> UAF on offset 56, outer 16 still alive! */
    assert(zc_fc_push_frame(&m) == ZC_FC_OK); /* base=40, sp=56 */
    uint32_t clo_off = 0u;
    assert(zc_fc_alloc_obj(&m, ZC_FC_EFF_CLO_REC, 24u, &clo_off) == ZC_FC_OK && clo_off == 56u);
    assert(zc_fc_check_safe_access(&m, clo_off, 24u, ZC_FC_EFF_CLO_REC) == ZC_FC_OK);
    assert(zc_fc_pop_frame(&m) == ZC_FC_OK);
    assert(m.sp == 40u && m.frame_depth == 1u);

    /* Negative 4: Use-after-free immediately rejected after pop! */
    assert(zc_fc_check_safe_access(&m, clo_off, 24u, ZC_FC_EFF_CLO_REC) == ZC_FC_ERR_UAF);
    /* Outer object at 16 is still 100% live and valid */
    assert(zc_fc_check_safe_access(&m, 16u, 24u, ZC_FC_EFF_TREE_NODE) == ZC_FC_OK);

    /* Push new frame 1 and allocate GraphNode at the recycled offset 56 -> stale CloRec read is STRICT_ALIAS! */
    assert(zc_fc_push_frame(&m) == ZC_FC_OK);
    uint32_t g_off = 0u;
    assert(zc_fc_alloc_obj(&m, ZC_FC_EFF_GRAPH_NODE, 24u, &g_off) == ZC_FC_OK && g_off == 56u);
    assert(zc_fc_check_safe_access(&m, clo_off, 24u, ZC_FC_EFF_CLO_REC) == ZC_FC_ERR_STRICT_ALIAS);
    assert(zc_fc_check_safe_access(&m, g_off, 24u, ZC_FC_EFF_GRAPH_NODE) == ZC_FC_OK);

    /* Corrupt frame magic -> pop_frame rejects with ZC_FC_ERR_CORRUPT_OFFSET */
    zc_fc_store_u32_le(m.bytes, 40u + 8u, 0xDEADBEEFu);
    assert(zc_fc_pop_frame(&m) == ZC_FC_ERR_CORRUPT_OFFSET);
    zc_fc_store_u32_le(m.bytes, 40u + 8u, ZC_FC_FRAME_MAGIC);
    assert(zc_fc_pop_frame(&m) == ZC_FC_OK);
    assert(zc_fc_pop_frame(&m) == ZC_FC_OK);
    assert(m.sp == 0u && m.frame_depth == 0u);
    assert(zc_fc_check_safe_access(&m, 16u, 24u, ZC_FC_EFF_TREE_NODE) == ZC_FC_ERR_UAF);
    assert(zc_fc_pop_frame(&m) == ZC_FC_ERR_INVALID_ARG);

    /* Arithmetic overflow checks */
    int64_t r64 = 0;
    assert(!zc_fc_add_i64(INT64_MAX, 1, &r64));
    assert(!zc_fc_add_i64(INT64_MIN, -1, &r64));
    assert(!zc_fc_sub_i64(INT64_MIN, 1, &r64));
    assert(!zc_fc_sub_i64(INT64_MAX, -1, &r64));
    assert(!zc_fc_mul_i64(INT64_MIN, -1, &r64));
    assert(!zc_fc_mul_i64(INT64_MAX, 2, &r64));

    printf("  [PASS] Suite 2: FlatMem Safety & Adversarial Rejection (UAF, Strict-Aliasing, Alignment, OOM, Magic, Overflow)\n");
}

/* =========================================================================
 * Suite 3: Trees, Closures & Zero-Fixup `memmove` Relocation Invariance
 * ========================================================================= */

static void suite_3_trees_closures_and_relocation(void) {
    /* 3a. Exact Lean 4 Witness Tree (44, 168) + Witness Closure + Overlapping Relocation */
    {
        _Alignas(16) uint8_t buf[512];
        ZcFcShadowCell shadow[512u / ZC_FC_ALIGN];
        ZcFcMem m;
        assert(zc_fc_mem_init(&m, buf, sizeof(buf), shadow, 64u) == ZC_FC_OK);
        assert(zc_fc_push_frame(&m) == ZC_FC_OK);

        uint32_t t_root = 0u, t_cnt = 0u, c_root = 0u, c_cnt = 0u;
        assert(zc_fc_emit_tree_flat(&m, &k_witness_tree, &t_root, &t_cnt) == ZC_FC_OK);
        assert(t_cnt == 5u && m.sp == 16u + 120u && t_root == 16u + 96u);

        assert(zc_fc_emit_clos_flat(&m, &k_witness_clos, &c_root, &c_cnt) == ZC_FC_OK);
        assert(c_cnt == 5u && m.sp == 16u + 240u && c_root == 136u + 96u);

        int64_t eval_plain = 0, eval_mapped = 0, c_pos = 0, c_neg = 0, c_zero = 0;
        assert(zc_fc_eval_tree_flat(&m, t_root, false, 0u, &eval_plain) == ZC_FC_OK);
        assert(eval_plain == 44);
        assert(zc_fc_eval_tree_flat(&m, t_root, true, c_root, &eval_mapped) == ZC_FC_OK);
        assert(eval_mapped == 168);

        assert(zc_fc_eval_clos_flat(&m, c_root, 10, &c_pos) == ZC_FC_OK && c_pos == 25);
        assert(zc_fc_eval_clos_flat(&m, c_root, -5, &c_neg) == ZC_FC_OK && c_neg == 20);
        assert(zc_fc_eval_clos_flat(&m, c_root, 0, &c_zero) == ZC_FC_OK && c_zero == 15);

        /* Zero-fixup `memmove` relocation of the serialized tree+closure payload (240 B)
         * by +64 bytes (overlapping!) inside a fresh buffer with 0 pointer fixups! */
        const uint32_t delta = 64u;
        memmove(buf + 16u + delta, buf + 16u, 240u);
        /* Update sp and re-stamp relocated spans in shadow table (pure metadata mirror) */
        m.sp = 16u + delta + 240u;
        for (uint32_t i = 0u; i < 5u; ++i) {
            zc_fc_shadow_stamp(&m, 16u + delta + i * 24u, 24u, ZC_FC_EFF_TREE_NODE, 0u);
            zc_fc_shadow_stamp(&m, 136u + delta + i * 24u, 24u, ZC_FC_EFF_CLO_REC, 0u);
        }
        int64_t rel_plain = 0, rel_mapped = 0;
        assert(zc_fc_eval_tree_flat(&m, t_root + delta, false, 0u, &rel_plain) == ZC_FC_OK);
        assert(zc_fc_eval_tree_flat(&m, t_root + delta, true, c_root + delta, &rel_mapped) == ZC_FC_OK);
        assert(rel_plain == 44 && rel_mapped == 168);
    }

    /* 3b. Single-leaf tree & single-record closure */
    {
        _Alignas(16) uint8_t buf[128];
        ZcFcShadowCell shadow[128u / ZC_FC_ALIGN];
        ZcFcMem m;
        assert(zc_fc_mem_init(&m, buf, sizeof(buf), shadow, 16u) == ZC_FC_OK);
        assert(zc_fc_push_frame(&m) == ZC_FC_OK);

        const ZcFcSrcTreeNode single_t[1] = { { 0u, -42, 0u, 0u } };
        const ZcFcSrcTree st = { single_t, 1u, 0u };
        const ZcFcSrcCloNode single_c[1] = { { ZC_FC_CLO_ID, 0, 0u, 0u } };
        const ZcFcSrcClos sc = { single_c, 1u, 0u };

        uint32_t tr = 0u, tc = 0u, cr = 0u, cc = 0u;
        assert(zc_fc_emit_tree_flat(&m, &st, &tr, &tc) == ZC_FC_OK && tc == 1u);
        assert(zc_fc_emit_clos_flat(&m, &sc, &cr, &cc) == ZC_FC_OK && cc == 1u);
        int64_t v1 = 0, v2 = 0;
        assert(zc_fc_eval_tree_flat(&m, tr, false, 0u, &v1) == ZC_FC_OK && v1 == -42);
        assert(zc_fc_eval_tree_flat(&m, tr, true, cr, &v2) == ZC_FC_OK && v2 == -42);
    }

    /* 3c. Deep right-skewed tree (depth 200 -> 401 nodes = 9624 B, zero C recursion!) */
    {
        enum { DEPTH = 200, NNODES = 2 * DEPTH + 1 };
        static ZcFcSrcTreeNode spine[NNODES];
        /* Build spine where node 2*i = leaf(1), node 2*i+1 = node(1, left=leaf(1), right=prev)
         * Wait: 3^200 overflows int64! Keep values 0 except deepest leaves so exact i64 fits! */
        spine[0].tag = 0u; spine[0].val = 7; spine[0].left = 0u; spine[0].right = 0u;
        for (uint32_t i = 0u; i < DEPTH; ++i) {
            uint32_t leaf_idx = 2u * i + 1u;
            uint32_t node_idx = 2u * i + 2u;
            spine[leaf_idx].tag = 0u; spine[leaf_idx].val = 0; spine[leaf_idx].left = 0u; spine[leaf_idx].right = 0u;
            /* Left-skewed with val=0 except root=1 and deepest leaf=0 -> tests deep iterative stack without i64 overflow */
            spine[node_idx].tag = 1u;
            spine[node_idx].val = (i == DEPTH - 1u) ? 99 : 0;
            spine[node_idx].left = (i == 0u) ? 0u : (2u * i);
            spine[node_idx].right = leaf_idx;
        }
        /* Zero out deepest leaf so 2^200 doesn't overflow; put 1 at depth 10 instead */
        spine[0].val = 0;
        spine[2u * (DEPTH - 10u) + 2u].val = 1; /* contributes 1 * 2^9 = 512! */

        ZcFcSrcTree deep_t = { spine, NNODES, NNODES - 1u };
        static _Alignas(16) uint8_t dbuf[16u + NNODES * ZC_FC_TREE_NODE_BYTES];
        static ZcFcShadowCell dshadow[sizeof(dbuf) / ZC_FC_ALIGN];
        ZcFcMem dm;
        assert(zc_fc_mem_init(&dm, dbuf, (uint32_t)sizeof(dbuf), dshadow, (uint32_t)(sizeof(dbuf) / ZC_FC_ALIGN)) == ZC_FC_OK);
        assert(zc_fc_push_frame(&dm) == ZC_FC_OK);

        uint32_t root_off = 0u, cnt = 0u;
        assert(zc_fc_emit_tree_flat(&dm, &deep_t, &root_off, &cnt) == ZC_FC_OK);
        assert(cnt == NNODES && dm.sp == (uint32_t)sizeof(dbuf));
        int64_t out = 0;
        assert(zc_fc_eval_tree_flat(&dm, root_off, false, 0u, &out) == ZC_FC_OK);
        assert(out == 99 + 512);
    }

    printf("  [PASS] Suite 3: Trees, Closures, Deep 401-Node Iterative Spine & Overlapping Zero-Fixup memmove Relocation\n");
}

/* =========================================================================
 * Suite 4: Arbitrary Directed Graphs, O(1)-Stack Schorr-Waite & Bit-Exact Restoration
 * ========================================================================= */

static void suite_4_graphs_schorr_waite_and_restoration(void) {
    /* 4a. Exact Lean 4 Witness Cyclic Graph (reach=32, mapReach=109) + Bit-Exact memcmp + Relocation */
    {
        _Alignas(16) uint8_t buf[512];
        _Alignas(16) uint8_t snap[512];
        ZcFcShadowCell shadow[512u / ZC_FC_ALIGN];
        ZcFcMem m;
        assert(zc_fc_mem_init(&m, buf, sizeof(buf), shadow, 64u) == ZC_FC_OK);
        assert(zc_fc_push_frame(&m) == ZC_FC_OK);

        uint32_t gbase = 0u, croot = 0u, ccnt = 0u;
        assert(zc_fc_emit_graph_flat(&m, &k_witness_graph, &gbase) == ZC_FC_OK);
        assert(gbase == 16u && m.sp == 136u);
        assert(zc_fc_emit_clos_flat(&m, &k_witness_clos, &croot, &ccnt) == ZC_FC_OK);
        assert(m.sp == 256u);

        memcpy(snap, buf, sizeof(buf));

        int64_t r_plain = 0, r_mapped = 0, r_unreach = 0, r_oob = 0;
        assert(zc_fc_eval_graph_flat(&m, gbase, 5u, 0u, false, 0u, &r_plain) == ZC_FC_OK);
        assert(r_plain == 32);
        /* 100% BIT-EXACT RESTORATION of the entire 512-byte buffer! */
        assert(memcmp(buf, snap, sizeof(buf)) == 0);

        assert(zc_fc_eval_graph_flat(&m, gbase, 5u, 0u, true, croot, &r_mapped) == ZC_FC_OK);
        assert(r_mapped == 109);
        assert(memcmp(buf, snap, sizeof(buf)) == 0);

        /* Start from disconnected self-loop node 4 (val=999) */
        assert(zc_fc_eval_graph_flat(&m, gbase, 5u, 4u, false, 0u, &r_unreach) == ZC_FC_OK);
        assert(r_unreach == 999);
        assert(memcmp(buf, snap, sizeof(buf)) == 0);

        /* Out-of-range root -> sum = 0, buffer untouched */
        assert(zc_fc_eval_graph_flat(&m, gbase, 5u, 99u, false, 0u, &r_oob) == ZC_FC_OK);
        assert(r_oob == 0);
        assert(memcmp(buf, snap, sizeof(buf)) == 0);

        /* Relocate serialized cyclic graph by +256 B with 0 fixup and re-traverse! */
        memcpy(buf + 256u, buf + 16u, 120u);
        m.sp = 256u + 120u;
        for (uint32_t u = 0u; u < 5u; ++u) {
            zc_fc_shadow_stamp(&m, 256u + u * 24u, 24u, ZC_FC_EFF_GRAPH_NODE, 0u);
        }
        int64_t r_rel = 0;
        assert(zc_fc_eval_graph_flat(&m, 256u, 5u, 0u, true, croot, &r_rel) == ZC_FC_OK);
        assert(r_rel == 109);
        assert(memcmp(buf + 256u, snap + 16u, 120u) == 0);
    }

    /* 4b. Atomic Byte-for-Byte Rollback on Mid-Traversal int64_t Overflow & Corrupted Mark Defense */
    {
        const ZcFcSrcGraphNode ov_nodes[4] = {
            { INT64_MAX - 5, 1u, 2u },
            { 2,             3u, 2u },
            { 10,            0u, 3u }, /* causes overflow on node 2 (after node 1 swung/popped)! */
            { 1,             3u, ZC_FC_NONE }
        };
        const ZcFcSrcGraph ov_g = { ov_nodes, 4u };
        _Alignas(16) uint8_t buf[256];
        _Alignas(16) uint8_t snap[256];
        ZcFcShadowCell shadow[256u / ZC_FC_ALIGN];
        ZcFcMem m;
        assert(zc_fc_mem_init(&m, buf, sizeof(buf), shadow, 32u) == ZC_FC_OK);
        assert(zc_fc_push_frame(&m) == ZC_FC_OK);

        uint32_t gbase = 0u;
        assert(zc_fc_emit_graph_flat(&m, &ov_g, &gbase) == ZC_FC_OK);
        memcpy(snap, buf, sizeof(buf));

        int64_t out = 0;
        assert(zc_fc_eval_graph_flat(&m, gbase, 4u, 0u, false, 0u, &out) == ZC_FC_ERR_OVERFLOW);
        /* Every single link AND every single mark/tag bit MUST be restored identically! */
        assert(memcmp(buf, snap, sizeof(buf)) == 0);

        /* Fix node 0 payload to 5 and verify immediate clean traversal without manual reset */
        zc_fc_store_i64_le(buf, gbase + 16u, 5);
        assert(zc_fc_eval_graph_flat(&m, gbase, 4u, 0u, false, 0u, &out) == ZC_FC_OK);
        assert(out == 5 + 2 + 10 + 1);

        /* Dirty mark bit on node 2 rejected immediately before traversal */
        zc_fc_store_u32_le(buf, gbase + 2u * 24u + 8u, 1u);
        assert(zc_fc_eval_graph_flat(&m, gbase, 4u, 0u, false, 0u, &out) == ZC_FC_ERR_CORRUPT_OFFSET);
        zc_fc_store_u32_le(buf, gbase + 2u * 24u + 8u, 0u);

        /* Cross-type edge pointing from GraphNode to a TreeNode -> ZC_FC_ERR_STRICT_ALIAS + unwind */
        uint32_t t_off = 0u;
        assert(zc_fc_alloc_obj(&m, ZC_FC_EFF_TREE_NODE, 24u, &t_off) == ZC_FC_OK);
        int32_t bad_rel = 0;
        assert(zc_fc_encode_byte_rel(gbase + 24u, t_off, false, &bad_rel));
        int32_t saved_rel = zc_fc_load_i32_le(buf, gbase + 24u + 0u);
        zc_fc_store_i32_le(buf, gbase + 24u + 0u, bad_rel);
        assert(zc_fc_eval_graph_flat(&m, gbase, 4u, 0u, false, 0u, &out) == ZC_FC_ERR_STRICT_ALIAS);
        zc_fc_store_i32_le(buf, gbase + 24u + 0u, saved_rel);
        /* Verify graph is still cleanly traversable after unwind */
        assert(zc_fc_eval_graph_flat(&m, gbase, 4u, 0u, false, 0u, &out) == ZC_FC_OK);
        assert(out == 5 + 2 + 10 + 1);
    }

    /* 4c. Empty graph (N=0) & 1024-Node Cyclic Chain + Cross-Edges in O(1) Auxiliary Stack! */
    {
        enum { N_CHAIN = 1024 };
        static ZcFcSrcGraphNode chain_nodes[N_CHAIN];
        int64_t expected_sum = 0;
        for (uint32_t i = 0u; i < N_CHAIN; ++i) {
            int64_t v = (int64_t)(i + 1u);
            expected_sum += v;
            chain_nodes[i].val = v;
            chain_nodes[i].left = (i + 1u) % N_CHAIN;          /* full Hamiltonian cycle */
            chain_nodes[i].right = (i * 7u + 3u) % N_CHAIN;    /* dense DAG/cyclic cross-edges */
        }
        ZcFcSrcGraph chain_g = { chain_nodes, N_CHAIN };
        static _Alignas(16) uint8_t cbuf[16u + N_CHAIN * ZC_FC_GRAPH_NODE_BYTES];
        static _Alignas(16) uint8_t csnap[16u + N_CHAIN * ZC_FC_GRAPH_NODE_BYTES];
        static ZcFcShadowCell cshadow[sizeof(cbuf) / ZC_FC_ALIGN];
        ZcFcMem cm;
        assert(zc_fc_mem_init(&cm, cbuf, (uint32_t)sizeof(cbuf), cshadow, (uint32_t)(sizeof(cbuf) / ZC_FC_ALIGN)) == ZC_FC_OK);
        assert(zc_fc_push_frame(&cm) == ZC_FC_OK);

        /* Empty graph inside live frame */
        ZcFcSrcGraph eg = { NULL, 0u };
        uint32_t ebase = 0u;
        int64_t esum = -1;
        assert(zc_fc_emit_graph_flat(&cm, &eg, &ebase) == ZC_FC_OK);
        assert(zc_fc_eval_graph_flat(&cm, ebase, 0u, 0u, false, 0u, &esum) == ZC_FC_OK && esum == 0);

        uint32_t gbase = 0u;
        assert(zc_fc_emit_graph_flat(&cm, &chain_g, &gbase) == ZC_FC_OK);
        memcpy(csnap, cbuf, sizeof(cbuf));
        int64_t csum = 0;
        assert(zc_fc_eval_graph_flat(&cm, gbase, N_CHAIN, 0u, false, 0u, &csum) == ZC_FC_OK);
        assert(csum == expected_sum);
        assert(memcmp(cbuf, csnap, sizeof(cbuf)) == 0);
    }

    printf("  [PASS] Suite 4: Arbitrary Directed Graphs, O(1)-Stack Schorr-Waite (1024-Node Cycle), Bit-Exact Restoration & Atomic Overflow Rollback\n");
}

/* =========================================================================
 * Suite 5: Certified Compiler, Non-Monotone Stack Reuse, Conditionals & Negative WF
 * ========================================================================= */

static void suite_5_certified_compiler_and_vm(void) {
    /* 5a. Exact Lean 4 `witnessProgReuse`:
     *   Region 1 (256 B): witnessTree + witnessClos -> r0=44, r1=168, r2=212 -> POP (sp -> 0!)
     *   Region 2 (256 B): witnessCyclicGraph + witnessClos -> r3=109          -> POP (sp -> 0!)
     *   r4 = r2 + r3 = 321
     *   Static budget = 256 B (< 512 B naive sum!) and sharp OOM at 248 B! */
    {
        ZcFcSrcNode n[20];
        /* Region 1 body: allocTree(0), allocClos(0), evalTree(r0,0), evalTreeMap(r1,0,0), add(r2,r0,r1) */
        helper_init_src_node(&n[0], ZC_FC_SRC_ALLOC_TREE); n[0].a = 0u; n[0].tree = &k_witness_tree;
        helper_init_src_node(&n[1], ZC_FC_SRC_ALLOC_CLOS); n[1].a = 0u; n[1].clos = &k_witness_clos;
        helper_init_src_node(&n[2], ZC_FC_SRC_EVAL_TREE);  n[2].a = 0u; n[2].b = 0u;
        helper_init_src_node(&n[3], ZC_FC_SRC_EVAL_TREE_MAP); n[3].a = 1u; n[3].b = 0u; n[3].c = 0u;
        helper_init_src_node(&n[4], ZC_FC_SRC_ADD_REG);    n[4].a = 2u; n[4].b = 0u; n[4].c = 1u;
        helper_init_src_node(&n[5], ZC_FC_SRC_SEQ);        n[5].a = 3u; n[5].b = 4u;
        helper_init_src_node(&n[6], ZC_FC_SRC_SEQ);        n[6].a = 2u; n[6].b = 5u;
        helper_init_src_node(&n[7], ZC_FC_SRC_SEQ);        n[7].a = 1u; n[7].b = 6u;
        helper_init_src_node(&n[8], ZC_FC_SRC_SEQ);        n[8].a = 0u; n[8].b = 7u;
        helper_init_src_node(&n[9], ZC_FC_SRC_LET_REGION); n[9].b = 8u; /* witnessProgTreeClos */

        /* Region 2 body: allocGraph(0), allocClos(0), evalGraphReach(r5,0,0), evalGraphMap(r3,0,0), add(r6,r5,r3) */
        helper_init_src_node(&n[10], ZC_FC_SRC_ALLOC_GRAPH); n[10].a = 0u; n[10].graph = &k_witness_graph;
        helper_init_src_node(&n[11], ZC_FC_SRC_ALLOC_CLOS);  n[11].a = 0u; n[11].clos = &k_witness_clos;
        helper_init_src_node(&n[12], ZC_FC_SRC_EVAL_GRAPH_REACH); n[12].a = 5u; n[12].b = 0u; n[12].d = 0u;
        helper_init_src_node(&n[13], ZC_FC_SRC_EVAL_GRAPH_MAP);   n[13].a = 3u; n[13].b = 0u; n[13].c = 0u; n[13].d = 0u;
        helper_init_src_node(&n[14], ZC_FC_SRC_ADD_REG);     n[14].a = 6u; n[14].b = 5u; n[14].c = 3u;
        helper_init_src_node(&n[15], ZC_FC_SRC_SEQ);         n[15].a = 13u; n[15].b = 14u;
        helper_init_src_node(&n[16], ZC_FC_SRC_SEQ);         n[16].a = 12u; n[16].b = 15u;
        helper_init_src_node(&n[17], ZC_FC_SRC_SEQ);         n[17].a = 11u; n[17].b = 16u;
        helper_init_src_node(&n[18], ZC_FC_SRC_SEQ);         n[18].a = 10u; n[18].b = 17u;
        helper_init_src_node(&n[19], ZC_FC_SRC_LET_REGION);  n[19].b = 18u; /* witnessProgCyclicGraph */

        ZcFcSrcNode top[23];
        memcpy(top, n, sizeof(n));
        helper_init_src_node(&top[20], ZC_FC_SRC_ADD_REG); top[20].a = 4u; top[20].b = 2u; top[20].c = 3u;
        helper_init_src_node(&top[21], ZC_FC_SRC_SEQ);     top[21].a = 19u; top[21].b = 20u;
        helper_init_src_node(&top[22], ZC_FC_SRC_SEQ);     top[22].a = 9u;  top[22].b = 21u;

        ZcFcSrcProg prog = { top, 23u, 22u };
        ZcFcCompiledProg compiled;
        assert(zc_fc_check_and_compile(&prog, &compiled) == ZC_FC_OK);
        assert(compiled.static_hwm_bytes == 256u);
        assert(compiled.static_net_bytes == 0u);

        /* Execute in EXACT 256-byte flat buffer -> 0 OOM, exact Lean 4 witness outputs! */
        _Alignas(16) uint8_t buf[256];
        ZcFcShadowCell shadow[256u / ZC_FC_ALIGN];
        ZcFcVm vm;
        assert(zc_fc_vm_init(&vm, buf, 256u, shadow, 32u) == ZC_FC_OK);
        assert(zc_fc_vm_run(&vm, &compiled, 1024u) == ZC_FC_OK);
        assert(vm.mem.sp == 0u && vm.mem.frame_depth == 0u);
        assert(vm.mem.peak_sp == 256u);
        assert(vm.regs[0] == 44 && vm.regs[1] == 168 && vm.regs[2] == 212);
        assert(vm.regs[5] == 32 && vm.regs[3] == 109 && vm.regs[6] == 141);
        assert(vm.regs[4] == 321);

        /* Sharpness witness: 248 bytes (-8 B) deterministically hits ZC_FC_ERR_STACK_OVERFLOW! */
        ZcFcVm vm_tight;
        assert(zc_fc_vm_init(&vm_tight, buf, 248u, shadow, 31u) == ZC_FC_OK);
        assert(zc_fc_vm_run(&vm_tight, &compiled, 1024u) == ZC_FC_ERR_STACK_OVERFLOW);

        /* Production zero-overhead mode (`shadow == NULL`): identical exact results! */
        ZcFcVm vm_noshadow;
        assert(zc_fc_vm_init(&vm_noshadow, buf, 256u, NULL, 0u) == ZC_FC_OK);
        assert(zc_fc_vm_run(&vm_noshadow, &compiled, 1024u) == ZC_FC_OK);
        assert(vm_noshadow.regs[4] == 321 && vm_noshadow.mem.peak_sp == 256u);
    }

    /* 5b. Conditionals (`ifPos` both true & false), nested regions (outer handle read across inner region),
     *     `evalClosApply`, and `subReg` */
    {
        for (int branch = 0; branch < 2; ++branch) {
            ZcFcSrcNode nd[16];
            /* Outer region:
             *   r0 = (branch == 0 ? 5 : -3)
             *   allocClos(0, witnessClos)  [120 B]
             *   ifPos r0:
             *     then: letRegion { allocTree(0, witnessTree) [120 B]; evalTreeMap(r1, 0, 0) } -> 168
             *     else: evalClosApply(r1, 0, r0) -> f(-3) = 18
             *   subReg r2 = r1 - r0 */
            helper_init_src_node(&nd[0], ZC_FC_SRC_RET_CONST); nd[0].a = 0u; nd[0].imm = (branch == 0) ? 5 : -3;
            helper_init_src_node(&nd[1], ZC_FC_SRC_ALLOC_CLOS); nd[1].a = 0u; nd[1].clos = &k_witness_clos;
            helper_init_src_node(&nd[2], ZC_FC_SRC_ALLOC_TREE); nd[2].a = 0u; nd[2].tree = &k_witness_tree;
            helper_init_src_node(&nd[3], ZC_FC_SRC_EVAL_TREE_MAP); nd[3].a = 1u; nd[3].b = 0u; nd[3].c = 0u;
            helper_init_src_node(&nd[4], ZC_FC_SRC_SEQ);        nd[4].a = 2u; nd[4].b = 3u;
            helper_init_src_node(&nd[5], ZC_FC_SRC_LET_REGION); nd[5].b = 4u; /* inner region: 16 + 120 = 136 B */
            helper_init_src_node(&nd[6], ZC_FC_SRC_EVAL_CLOS_APPLY); nd[6].a = 1u; nd[6].b = 0u; nd[6].c = 0u;
            helper_init_src_node(&nd[7], ZC_FC_SRC_IF_POS);     nd[7].a = 0u; nd[7].b = 5u; nd[7].c = 6u;
            helper_init_src_node(&nd[8], ZC_FC_SRC_SUB_REG);    nd[8].a = 2u; nd[8].b = 1u; nd[8].c = 0u;
            helper_init_src_node(&nd[9], ZC_FC_SRC_SEQ);        nd[9].a = 7u; nd[9].b = 8u;
            helper_init_src_node(&nd[10], ZC_FC_SRC_SEQ);       nd[10].a = 1u; nd[10].b = 9u;
            helper_init_src_node(&nd[11], ZC_FC_SRC_SEQ);       nd[11].a = 0u; nd[11].b = 10u;
            helper_init_src_node(&nd[12], ZC_FC_SRC_LET_REGION); nd[12].b = 11u;

            ZcFcSrcProg p = { nd, 13u, 12u };
            ZcFcCompiledProg cp;
            assert(zc_fc_check_and_compile(&p, &cp) == ZC_FC_OK);
            /* Budget = outer_hdr(16) + clos(120) + max(inner_hdr(16)+tree(120), 0) = 272 B! */
            assert(cp.static_hwm_bytes == 272u && cp.static_net_bytes == 0u);

            _Alignas(16) uint8_t buf[272];
            ZcFcShadowCell shadow[272u / ZC_FC_ALIGN];
            ZcFcVm vm;
            assert(zc_fc_vm_init(&vm, buf, 272u, shadow, 34u) == ZC_FC_OK);
            assert(zc_fc_vm_run(&vm, &cp, 256u) == ZC_FC_OK);
            assert(vm.mem.sp == 0u && vm.mem.frame_depth == 0u);
            if (branch == 0) {
                assert(vm.regs[1] == 168 && vm.regs[2] == 163 && vm.mem.peak_sp == 272u);
            } else {
                assert(vm.regs[1] == 18 && vm.regs[2] == 21 && vm.mem.peak_sp == 136u);
            }
        }
    }

    /* 5c. Negative Static WF Rejection Tests (Region Escape, Slot Collision, Bad Graph, Cycle AST) */
    {
        ZcFcCompiledProg cp;

        /* Alloc at depth 0 -> ZC_FC_ERR_REGION_ESCAPE */
        ZcFcSrcNode n_esc[1];
        helper_init_src_node(&n_esc[0], ZC_FC_SRC_ALLOC_TREE); n_esc[0].a = 0u; n_esc[0].tree = &k_witness_tree;
        ZcFcSrcProg p_esc = { n_esc, 1u, 0u };
        assert(zc_fc_check_and_compile(&p_esc, &cp) == ZC_FC_ERR_REGION_ESCAPE);

        /* Escaping tree handle out of inner `letRegion` -> ZC_FC_ERR_UNBOUND_SLOT */
        ZcFcSrcNode n_leak[4];
        helper_init_src_node(&n_leak[0], ZC_FC_SRC_ALLOC_TREE); n_leak[0].a = 0u; n_leak[0].tree = &k_witness_tree;
        helper_init_src_node(&n_leak[1], ZC_FC_SRC_LET_REGION); n_leak[1].b = 0u;
        helper_init_src_node(&n_leak[2], ZC_FC_SRC_EVAL_TREE);  n_leak[2].a = 0u; n_leak[2].b = 0u;
        helper_init_src_node(&n_leak[3], ZC_FC_SRC_SEQ);        n_leak[3].a = 1u; n_leak[3].b = 2u;
        ZcFcSrcProg p_leak = { n_leak, 4u, 3u };
        assert(zc_fc_check_and_compile(&p_leak, &cp) == ZC_FC_ERR_UNBOUND_SLOT);

        /* Double allocation into same live slot -> ZC_FC_ERR_SLOT_IN_USE */
        ZcFcSrcNode n_dup[4];
        helper_init_src_node(&n_dup[0], ZC_FC_SRC_ALLOC_TREE); n_dup[0].a = 0u; n_dup[0].tree = &k_witness_tree;
        helper_init_src_node(&n_dup[1], ZC_FC_SRC_ALLOC_TREE); n_dup[1].a = 0u; n_dup[1].tree = &k_witness_tree;
        helper_init_src_node(&n_dup[2], ZC_FC_SRC_SEQ);        n_dup[2].a = 0u; n_dup[2].b = 1u;
        helper_init_src_node(&n_dup[3], ZC_FC_SRC_LET_REGION); n_dup[3].b = 2u;
        ZcFcSrcProg p_dup = { n_dup, 4u, 3u };
        assert(zc_fc_check_and_compile(&p_dup, &cp) == ZC_FC_ERR_SLOT_IN_USE);

        /* Graph with OOB edge -> ZC_FC_ERR_BAD_GRAPH */
        const ZcFcSrcGraphNode bad_gn[1] = { { 1, 5u, ZC_FC_NONE } };
        const ZcFcSrcGraph bad_g = { bad_gn, 1u };
        ZcFcSrcNode n_bg[2];
        helper_init_src_node(&n_bg[0], ZC_FC_SRC_ALLOC_GRAPH); n_bg[0].a = 0u; n_bg[0].graph = &bad_g;
        helper_init_src_node(&n_bg[1], ZC_FC_SRC_LET_REGION);  n_bg[1].b = 0u;
        ZcFcSrcProg p_bg = { n_bg, 2u, 1u };
        assert(zc_fc_check_and_compile(&p_bg, &cp) == ZC_FC_ERR_BAD_GRAPH);

        /* Cyclic source AST -> ZC_FC_ERR_CYCLE_OR_FUEL or ZC_FC_ERR_WORK_OVERFLOW */
        ZcFcSrcNode n_cyc[1];
        helper_init_src_node(&n_cyc[0], ZC_FC_SRC_SEQ); n_cyc[0].a = 0u; n_cyc[0].b = 0u;
        ZcFcSrcProg p_cyc = { n_cyc, 1u, 0u };
        ZcFcStatus st_cyc = zc_fc_check_and_compile(&p_cyc, &cp);
        assert(st_cyc == ZC_FC_ERR_CYCLE_OR_FUEL || st_cyc == ZC_FC_ERR_WORK_OVERFLOW);
    }

    printf("  [PASS] Suite 5: Certified Compiler, Non-Monotone Stack Reuse (256 B exact, OOM at 248 B), Conditionals & Negative WF\n");
}

/* =========================================================================
 * Suite 6: Unified End-to-End Integration of Briques 1 + 2 + 3 + 4 + 5
 *          (Single Fixed `_Alignas(16) uint8_t[]` Stack Buffer, ZERO Heap!)
 * ========================================================================= */

static void suite_6_unified_briques_1_to_5(void) {
    /* 1. Brique 2 (AARA + Sized Types): certify balanced tree budget (N=15, H=4) */
    uint32_t b2_h = zc_aara_log2_floor(15u) + 1u;
    uint64_t b2_hwm = 0u, b2_net = 0u;
    assert(zc_aara_balanced_tree_budget(15u, 24u, 16u, &b2_hwm, &b2_net) == ZC_AARA_OK);
    assert(b2_h == 4u && b2_hwm > 0u);

    /* 2. Brique 5 (Certified Compiler): compile witnessProgReuse -> 256 B static HWM */
    ZcFcSrcNode pnodes[10];
    helper_init_src_node(&pnodes[0], ZC_FC_SRC_ALLOC_TREE); pnodes[0].a = 0u; pnodes[0].tree = &k_witness_tree;
    helper_init_src_node(&pnodes[1], ZC_FC_SRC_ALLOC_CLOS); pnodes[1].a = 0u; pnodes[1].clos = &k_witness_clos;
    helper_init_src_node(&pnodes[2], ZC_FC_SRC_EVAL_TREE_MAP); pnodes[2].a = 0u; pnodes[2].b = 0u; pnodes[2].c = 0u;
    helper_init_src_node(&pnodes[3], ZC_FC_SRC_SEQ);        pnodes[3].a = 1u; pnodes[3].b = 2u;
    helper_init_src_node(&pnodes[4], ZC_FC_SRC_SEQ);        pnodes[4].a = 0u; pnodes[4].b = 3u;
    helper_init_src_node(&pnodes[5], ZC_FC_SRC_LET_REGION); pnodes[5].b = 4u;
    ZcFcSrcProg b5_prog = { pnodes, 6u, 5u };
    ZcFcCompiledProg b5_compiled;
    assert(zc_fc_check_and_compile(&b5_prog, &b5_compiled) == ZC_FC_OK);
    assert(b5_compiled.static_hwm_bytes == 256u);

    /* 3. Exact combined stack reservation across ALL FIVE BRIQUES:
     *    - Brique 3 PMA(L=8, H=2 -> 32 slots * 16 B = 512 B)
     *    - Brique 4 SW+Strahler Expr Arena (8 nodes * 32 B = 256 B)
     *    - Brique 5 Flat Byte-Array VM (256 B exact!)
     *    Total = 1024 B exact inside ONE Brique 1 `ZcRegionStack`! */
    const uint32_t sz_b3 = 512u;
    const uint32_t sz_b4 = 8u * ZC_RC_SW_EXPR_NODE_BYTES;
    const uint32_t sz_b5 = b5_compiled.static_hwm_bytes;
    const uint32_t total = sz_b3 + sz_b4 + sz_b5;
    assert(total == 1024u);

    _Alignas(16) uint8_t unified_stack[1024];
    ZcFcShadowCell b5_shadow[256u / ZC_FC_ALIGN];
    ZcRegionStack rs;
    assert(zc_rstack_init(&rs, unified_stack, total) == ZC_RD_OK);

    uint32_t r_b3 = 0u, r_b4 = 0u, r_b5 = 0u;
    assert(zc_rstack_push(&rs, sz_b3, &r_b3) == ZC_RD_OK);
    assert(zc_rstack_push(&rs, sz_b4, &r_b4) == ZC_RD_OK);
    assert(zc_rstack_push(&rs, sz_b5, &r_b5) == ZC_RD_OK);
    assert(rs.peak_reserved_bytes == total);

    /* Execute Brique 3 (In-Place PMA) inside frame r_b3 */
    ZcPma pma;
    assert(zc_pma_init(&pma, rs.buf + rs.frames[r_b3].base_off, sz_b3, 8u, 2u, false) == ZC_IM_OK);
    for (int64_t i = 0; i < 16; ++i) {
        assert(zc_pma_insert(&pma, 100 - i * 5, (int32_t)i) == ZC_IM_OK);
    }
    assert(zc_pma_verify_invariants(&pma) == ZC_IM_OK);

    /* Execute Brique 4 (Unified Schorr-Waite + Strahler O(log n) Evaluator) inside frame r_b4 */
    ZcSwExprArena b4_arena;
    assert(zc_sw_expr_arena_init(&b4_arena, rs.buf + rs.frames[r_b4].base_off, sz_b4, 8u) == ZC_RC_OK);
    uint32_t e10 = 0u, e4 = 0u, e2 = 0u, e1 = 0u, s1 = 0u, s2 = 0u, eroot = 0u;
    assert(zc_sw_expr_lit(&b4_arena, 10, &e10) == ZC_RC_OK);
    assert(zc_sw_expr_lit(&b4_arena, 4, &e4) == ZC_RC_OK);
    assert(zc_sw_expr_lit(&b4_arena, 2, &e2) == ZC_RC_OK);
    assert(zc_sw_expr_lit(&b4_arena, 1, &e1) == ZC_RC_OK);
    assert(zc_sw_expr_bin(&b4_arena, ZC_RC_EXPR_SUB, e2, e1, &s1) == ZC_RC_OK);
    assert(zc_sw_expr_bin(&b4_arena, ZC_RC_EXPR_SUB, e4, s1, &s2) == ZC_RC_OK);
    assert(zc_sw_expr_bin(&b4_arena, ZC_RC_EXPR_SUB, e10, s2, &eroot) == ZC_RC_OK);
    int64_t vstk[2];
    ZcSwExprReport b4_rep;
    assert(zc_sw_expr_eval_strahler(&b4_arena, eroot, vstk, 2u, &b4_rep) == ZC_RC_OK);
    assert(b4_rep.result == 7 && b4_rep.peak_val_stack == 2u);

    /* Execute Brique 5 (Certified Flat Byte-Array VM + Shadow Strict-Aliasing) inside frame r_b5 */
    ZcFcVm vm;
    assert(zc_fc_vm_init(&vm, rs.buf + rs.frames[r_b5].base_off, sz_b5, b5_shadow, 32u) == ZC_FC_OK);
    assert(zc_fc_vm_run(&vm, &b5_compiled, 256u) == ZC_FC_OK);
    assert(vm.regs[0] == 168 && vm.mem.peak_sp == 256u && vm.mem.sp == 0u);

    /* Pop all LIFO frames in O(1) — zero leaks! */
    assert(zc_rstack_pop(&rs, r_b5) == ZC_RD_OK);
    assert(zc_rstack_pop(&rs, r_b4) == ZC_RD_OK);
    assert(zc_rstack_pop(&rs, r_b3) == ZC_RD_OK);
    assert(rs.depth == 0u && rs.reserved_bytes == 0u);

    /* Sharpness check: -8 B triggers deterministic OOM at frame r_b5! */
    ZcRegionStack rs_tight;
    assert(zc_rstack_init(&rs_tight, unified_stack, total - 8u) == ZC_RD_OK);
    assert(zc_rstack_push(&rs_tight, sz_b3, &r_b3) == ZC_RD_OK);
    assert(zc_rstack_push(&rs_tight, sz_b4, &r_b4) == ZC_RD_OK);
    assert(zc_rstack_push(&rs_tight, sz_b5, &r_b5) == ZC_RD_ERR_OOM);

    printf("  [PASS] Suite 6: Unified Briques 1+2+3+4+5 End-to-End Execution (1024 B exact, 0 heap, 0 OOM, sharp at -8 B)\n");
}

/* =========================================================================
 * Suite 7: Adversarial Regressions & Edge Cases
 *          (Cross-Graph Isolation, ABA UAF w/ & w/o Shadow, Atomic Emit OOM,
 *           Full Frame-Header Check, Raw Cyclic Offsets, Unbalanced ifPos)
 * ========================================================================= */

static void suite_7_adversarial_edge_cases(void) {
    /* 7a. Cross-graph corrupted edge isolation + invalid span/num_nodes checks */
    {
        _Alignas(16) uint8_t buf[256];
        _Alignas(16) uint8_t snap[256];
        ZcFcShadowCell shadow[32];
        ZcFcMem m;
        assert(zc_fc_mem_init(&m, buf, 256u, shadow, 32u) == ZC_FC_OK);
        assert(zc_fc_push_frame(&m) == ZC_FC_OK);

        const ZcFcSrcGraphNode ga_n[2] = { { 10, 1u, ZC_FC_NONE }, { 20, ZC_FC_NONE, ZC_FC_NONE } };
        const ZcFcSrcGraphNode gb1_n[1] = { { 777, ZC_FC_NONE, ZC_FC_NONE } };
        const ZcFcSrcGraphNode gb2_n[2] = { { 555, 1u, ZC_FC_NONE }, { 666, ZC_FC_NONE, ZC_FC_NONE } };
        const ZcFcSrcGraph ga = { ga_n, 2u };
        const ZcFcSrcGraph gb1 = { gb1_n, 1u };
        const ZcFcSrcGraph gb2 = { gb2_n, 2u };

        uint32_t baseA = 0u, baseB1 = 0u, baseB2 = 0u;
        assert(zc_fc_emit_graph_flat(&m, &ga, &baseA) == ZC_FC_OK);
        assert(zc_fc_emit_graph_flat(&m, &gb1, &baseB1) == ZC_FC_OK);
        assert(zc_fc_emit_graph_flat(&m, &gb2, &baseB2) == ZC_FC_OK);

        /* Corrupt Graph A node 0 left_rel to point into 1-node Graph B1, then 2-node Graph B2 */
        int32_t saved_lrel = zc_fc_load_i32_le(buf, baseA + 0u);
        const uint32_t targets[2] = { baseB1, baseB2 };
        for (size_t i = 0u; i < 2u; ++i) {
            int32_t bad_rel = 0;
            assert(zc_fc_encode_byte_rel(baseA, targets[i], false, &bad_rel));
            zc_fc_store_i32_le(buf, baseA + 0u, bad_rel);
            memcpy(snap, buf, sizeof(buf));

            int64_t outA = 0;
            assert(zc_fc_eval_graph_flat(&m, baseA, 2u, 0u, false, 0u, &outA) == ZC_FC_ERR_CORRUPT_OFFSET);
            /* BOTH Graph A and adjacent Graph B1/B2 MUST be preserved 100% bit-for-bit! */
            assert(memcmp(buf, snap, sizeof(buf)) == 0);
        }
        zc_fc_store_i32_le(buf, baseA + 0u, saved_lrel);

        int64_t outA = 0, outB1 = 0, outB2 = 0;
        assert(zc_fc_eval_graph_flat(&m, baseA, 2u, 0u, false, 0u, &outA) == ZC_FC_OK && outA == 30);
        assert(zc_fc_eval_graph_flat(&m, baseB1, 1u, 0u, false, 0u, &outB1) == ZC_FC_OK && outB1 == 777);
        assert(zc_fc_eval_graph_flat(&m, baseB2, 2u, 0u, false, 0u, &outB2) == ZC_FC_OK && outB2 == 1221);

        /* Invalid num_nodes / base / overflow checks */
        int64_t dummy = 0;
        assert(zc_fc_eval_graph_flat(&m, baseA, ZC_FC_MAX_GRAPH_NODES + 1u, 0u, false, 0u, &dummy) == ZC_FC_ERR_BAD_GRAPH);
        assert(zc_fc_eval_graph_flat(&m, 999u, 0u, 0u, false, 0u, &dummy) == ZC_FC_ERR_MISALIGNED);
        assert(zc_fc_eval_graph_flat(&m, 248u, 0u, 0u, false, 0u, &dummy) == ZC_FC_ERR_UAF);
        assert(zc_fc_eval_graph_flat(&m, 0xFFFFFFE8u, 2u, 0u, false, 0u, &dummy) == ZC_FC_ERR_STACK_OVERFLOW);
    }

    /* 7b. ABA Use-After-Free rejected in VM BOTH with shadow != NULL AND shadow == NULL,
     *     plus prog->len > ZC_FC_MAX_CODE OOB rejection */
    {
        const ZcFcSrcTreeNode tA_n[1] = { { 0u, 111, 0u, 0u } };
        const ZcFcSrcTreeNode tB_n[1] = { { 0u, 999, 0u, 0u } };
        const ZcFcSrcTree tA = { tA_n, 1u, 0u };
        const ZcFcSrcTree tB = { tB_n, 1u, 0u };
        const ZcFcSrcGraphNode gA_n[1] = { { 11, ZC_FC_NONE, ZC_FC_NONE } };
        const ZcFcSrcGraphNode gB_n[1] = { { 22, ZC_FC_NONE, ZC_FC_NONE } };
        const ZcFcSrcGraph gA = { gA_n, 1u };
        const ZcFcSrcGraph gB = { gB_n, 1u };
        const ZcFcSrcCloNode cA_n[1] = { { ZC_FC_CLO_ADD_K, 1, 0u, 0u } };
        const ZcFcSrcCloNode cB_n[1] = { { ZC_FC_CLO_ADD_K, 9, 0u, 0u } };
        const ZcFcSrcClos cA = { cA_n, 1u, 0u };
        const ZcFcSrcClos cB = { cB_n, 1u, 0u };

        for (int use_shadow = 0; use_shadow < 2; ++use_shadow) {
            _Alignas(16) uint8_t buf[256];
            ZcFcShadowCell shadow[32];
            ZcFcShadowCell *sh = use_shadow ? shadow : NULL;
            uint32_t sh_len = use_shadow ? 32u : 0u;

            /* Tree ABA UAF */
            ZcFcVm vm;
            assert(zc_fc_vm_init(&vm, buf, 256u, sh, sh_len) == ZC_FC_OK);
            ZcFcCompiledProg cp;
            memset(&cp, 0, sizeof(cp));
            cp.code[0].op = ZC_FC_OP_PUSH_FRAME;
            cp.code[1].op = ZC_FC_OP_EMIT_TREE; cp.code[1].a = 0u; cp.code[1].tree = &tA;
            cp.code[2].op = ZC_FC_OP_POP_FRAME;
            cp.code[3].op = ZC_FC_OP_PUSH_FRAME;
            cp.code[4].op = ZC_FC_OP_EMIT_TREE; cp.code[4].a = 1u; cp.code[4].tree = &tB;
            cp.code[5].op = ZC_FC_OP_TREE_EVAL; cp.code[5].a = 0u; cp.code[5].b = 0u; /* DEAD slot 0 */
            cp.len = 6u;
            assert(zc_fc_vm_run(&vm, &cp, 64u) == ZC_FC_ERR_UAF);

            /* Graph ABA UAF */
            assert(zc_fc_vm_init(&vm, buf, 256u, sh, sh_len) == ZC_FC_OK);
            memset(&cp, 0, sizeof(cp));
            cp.code[0].op = ZC_FC_OP_PUSH_FRAME;
            cp.code[1].op = ZC_FC_OP_EMIT_GRAPH; cp.code[1].a = 0u; cp.code[1].graph = &gA;
            cp.code[2].op = ZC_FC_OP_POP_FRAME;
            cp.code[3].op = ZC_FC_OP_PUSH_FRAME;
            cp.code[4].op = ZC_FC_OP_EMIT_GRAPH; cp.code[4].a = 1u; cp.code[4].graph = &gB;
            cp.code[5].op = ZC_FC_OP_GRAPH_REACH_SUM; cp.code[5].a = 0u; cp.code[5].b = 0u; cp.code[5].d = 0u;
            cp.len = 6u;
            assert(zc_fc_vm_run(&vm, &cp, 64u) == ZC_FC_ERR_UAF);

            /* Closure ABA UAF */
            assert(zc_fc_vm_init(&vm, buf, 256u, sh, sh_len) == ZC_FC_OK);
            memset(&cp, 0, sizeof(cp));
            cp.code[0].op = ZC_FC_OP_PUSH_FRAME;
            cp.code[1].op = ZC_FC_OP_EMIT_CLOS; cp.code[1].a = 0u; cp.code[1].clos = &cA;
            cp.code[2].op = ZC_FC_OP_POP_FRAME;
            cp.code[3].op = ZC_FC_OP_PUSH_FRAME;
            cp.code[4].op = ZC_FC_OP_EMIT_CLOS; cp.code[4].a = 1u; cp.code[4].clos = &cB;
            cp.code[5].op = ZC_FC_OP_CLOS_APPLY; cp.code[5].a = 0u; cp.code[5].b = 0u; cp.code[5].c = 0u;
            cp.len = 6u;
            assert(zc_fc_vm_run(&vm, &cp, 64u) == ZC_FC_ERR_UAF);

            /* Malformed prog->len > ZC_FC_MAX_CODE rejected safely */
            cp.len = ZC_FC_MAX_CODE + 1u;
            assert(zc_fc_vm_run(&vm, &cp, 64u) == ZC_FC_ERR_INVALID_ARG);
        }
    }

    /* 7c. Atomic partial emit OOM rollback & clean recovery for tree, closure & graph */
    {
        _Alignas(16) uint8_t buf[64];
        _Alignas(16) uint8_t snap[64];
        ZcFcShadowCell shadow[8];
        ZcFcMem m;
        assert(zc_fc_mem_init(&m, buf, 64u, shadow, 8u) == ZC_FC_OK);
        assert(zc_fc_push_frame(&m) == ZC_FC_OK); /* sp=16, 48 B remaining */
        memcpy(snap, buf, sizeof(buf));

        uint32_t ro = 0u, cnt = 0u, gbase = 0u;
        assert(zc_fc_emit_tree_flat(&m, &k_witness_tree, &ro, &cnt) == ZC_FC_ERR_STACK_OVERFLOW);
        assert(m.sp == 16u && m.peak_sp == 16u && shadow[2].tag == (uint8_t)ZC_FC_EFF_UNINIT);
        assert(memcmp(buf, snap, sizeof(buf)) == 0);

        assert(zc_fc_emit_clos_flat(&m, &k_witness_clos, &ro, &cnt) == ZC_FC_ERR_STACK_OVERFLOW);
        assert(m.sp == 16u && m.peak_sp == 16u && shadow[2].tag == (uint8_t)ZC_FC_EFF_UNINIT);
        assert(memcmp(buf, snap, sizeof(buf)) == 0);

        assert(zc_fc_emit_graph_flat(&m, &k_witness_graph, &gbase) == ZC_FC_ERR_STACK_OVERFLOW);
        assert(m.sp == 16u && m.peak_sp == 16u && shadow[2].tag == (uint8_t)ZC_FC_EFF_UNINIT);
        assert(memcmp(buf, snap, sizeof(buf)) == 0);

        /* Because rollback was atomic, a 1-node (24 B) allocation STILL succeeds in the same frame! */
        const ZcFcSrcTreeNode leaf_n[1] = { { 0u, 77, 0u, 0u } };
        const ZcFcSrcTree leaf_t = { leaf_n, 1u, 0u };
        assert(zc_fc_emit_tree_flat(&m, &leaf_t, &ro, &cnt) == ZC_FC_OK && ro == 16u && m.sp == 40u);
        int64_t val = 0;
        assert(zc_fc_eval_tree_flat(&m, ro, false, 0u, &val) == ZC_FC_OK && val == 77);
        assert(zc_fc_pop_frame(&m) == ZC_FC_OK && m.sp == 0u && m.frame_depth == 0u);
        assert(shadow[0].tag == (uint8_t)ZC_FC_EFF_UNINIT && shadow[2].tag == (uint8_t)ZC_FC_EFF_UNINIT);
    }

    /* 7d. Full 16-byte frame header integrity check (prev_sp, rid, magic, reserved) */
    {
        _Alignas(16) uint8_t buf[64];
        ZcFcShadowCell shadow[8];
        ZcFcMem m;
        assert(zc_fc_mem_init(&m, buf, 64u, shadow, 8u) == ZC_FC_OK);
        assert(zc_fc_push_frame(&m) == ZC_FC_OK);

        const uint32_t offsets[4] = { 0u, 4u, 8u, 12u };
        for (size_t i = 0u; i < 4u; ++i) {
            uint32_t orig = zc_fc_load_u32_le(buf, offsets[i]);
            zc_fc_store_u32_le(buf, offsets[i], orig ^ 1u);
            assert(zc_fc_pop_frame(&m) == ZC_FC_ERR_CORRUPT_OFFSET);
            zc_fc_store_u32_le(buf, offsets[i], orig);
        }
        assert(zc_fc_pop_frame(&m) == ZC_FC_OK);
    }

    /* 7e. Malicious hand-crafted cyclic relative offsets in raw bytes + bad tree tag with closure */
    {
        _Alignas(16) uint8_t buf[256];
        ZcFcShadowCell shadow[32];
        ZcFcMem m;
        assert(zc_fc_mem_init(&m, buf, 256u, shadow, 32u) == ZC_FC_OK);
        assert(zc_fc_push_frame(&m) == ZC_FC_OK);

        /* Cyclic raw tree node (tag=1, left_rel=0 self-loop, right_rel=0) */
        uint32_t cyc_t = 0u;
        assert(zc_fc_alloc_obj(&m, ZC_FC_EFF_TREE_NODE, ZC_FC_TREE_NODE_BYTES, &cyc_t) == ZC_FC_OK);
        zc_fc_store_u32_le(buf, cyc_t + 0u, 1u);
        zc_fc_store_i32_le(buf, cyc_t + 4u, 0);
        zc_fc_store_i32_le(buf, cyc_t + 8u, 0);
        zc_fc_store_u32_le(buf, cyc_t + 12u, 0u);
        zc_fc_store_i64_le(buf, cyc_t + 16u, 1);
        int64_t out = 0;
        ZcFcStatus st_t = zc_fc_eval_tree_flat(&m, cyc_t, false, 0u, &out);
        assert(st_t == ZC_FC_ERR_WORK_OVERFLOW || st_t == ZC_FC_ERR_CYCLE_OR_FUEL);

        /* Cyclic raw COMP closure (tag=COMP, c0_rel=0, c1_rel=0) */
        uint32_t cyc_c1 = 0u;
        assert(zc_fc_alloc_obj(&m, ZC_FC_EFF_CLO_REC, ZC_FC_CLO_REC_BYTES, &cyc_c1) == ZC_FC_OK);
        zc_fc_store_u32_le(buf, cyc_c1 + 0u, ZC_FC_CLO_COMP);
        zc_fc_store_i32_le(buf, cyc_c1 + 4u, 0);
        zc_fc_store_i32_le(buf, cyc_c1 + 8u, 0);
        assert(zc_fc_eval_clos_flat(&m, cyc_c1, 5, &out) == ZC_FC_ERR_WORK_OVERFLOW);

        /* Cyclic raw COND_POS closure (tag=COND_POS, c0_rel=0, c1_rel=0) -> hits fuel cap */
        uint32_t cyc_c2 = 0u;
        assert(zc_fc_alloc_obj(&m, ZC_FC_EFF_CLO_REC, ZC_FC_CLO_REC_BYTES, &cyc_c2) == ZC_FC_OK);
        zc_fc_store_u32_le(buf, cyc_c2 + 0u, ZC_FC_CLO_COND_POS);
        zc_fc_store_i32_le(buf, cyc_c2 + 4u, 0);
        zc_fc_store_i32_le(buf, cyc_c2 + 8u, 0);
        assert(zc_fc_eval_clos_flat(&m, cyc_c2, 5, &out) == ZC_FC_ERR_CYCLE_OR_FUEL);

        /* Bad tree tag=99 with val=INT64_MAX and addK(1) closure -> MUST return CORRUPT_OFFSET, NOT OVERFLOW! */
        uint32_t bad_t = 0u, add1_c = 0u;
        assert(zc_fc_alloc_obj(&m, ZC_FC_EFF_TREE_NODE, ZC_FC_TREE_NODE_BYTES, &bad_t) == ZC_FC_OK);
        zc_fc_store_u32_le(buf, bad_t + 0u, 99u);
        zc_fc_store_i64_le(buf, bad_t + 16u, INT64_MAX);
        assert(zc_fc_alloc_obj(&m, ZC_FC_EFF_CLO_REC, ZC_FC_CLO_REC_BYTES, &add1_c) == ZC_FC_OK);
        zc_fc_store_u32_le(buf, add1_c + 0u, ZC_FC_CLO_ADD_K);
        zc_fc_store_i32_le(buf, add1_c + 4u, ZC_FC_REL_NULL);
        zc_fc_store_i32_le(buf, add1_c + 8u, ZC_FC_REL_NULL);
        zc_fc_store_i64_le(buf, add1_c + 16u, 1);
        assert(zc_fc_eval_tree_flat(&m, bad_t, true, add1_c, &out) == ZC_FC_ERR_CORRUPT_OFFSET);
    }

    /* 7f. Unbalanced ifPos directly in outer region + slot reuse after ifPos (exact Lean 4 Witness 4!) */
    {
        const ZcFcSrcTreeNode leaf7_n[1] = { { 0u, 7, 0u, 0u } };
        const ZcFcSrcTree leaf7_t = { leaf7_n, 1u, 0u };
        const int64_t conds[2] = { 5, -3 };

        for (size_t b = 0u; b < 2u; ++b) {
            ZcFcSrcNode nd[18];
            helper_init_src_node(&nd[0], ZC_FC_SRC_RET_CONST);      nd[0].a = 0u; nd[0].imm = conds[b];
            helper_init_src_node(&nd[1], ZC_FC_SRC_ALLOC_TREE);     nd[1].a = 0u; nd[1].tree = &k_witness_tree; /* 120 B */
            helper_init_src_node(&nd[2], ZC_FC_SRC_EVAL_TREE);      nd[2].a = 1u; nd[2].b = 0u;
            helper_init_src_node(&nd[3], ZC_FC_SRC_SEQ);            nd[3].a = 1u; nd[3].b = 2u; /* then: 120 B net */
            helper_init_src_node(&nd[4], ZC_FC_SRC_RET_CONST);      nd[4].a = 1u; nd[4].imm = 11; /* else: 0 B net */
            helper_init_src_node(&nd[5], ZC_FC_SRC_IF_POS);         nd[5].a = 0u; nd[5].b = 3u; nd[5].c = 4u;
            helper_init_src_node(&nd[6], ZC_FC_SRC_ALLOC_TREE);     nd[6].a = 0u; nd[6].tree = &leaf7_t; /* reuse slot 0: 24 B */
            helper_init_src_node(&nd[7], ZC_FC_SRC_ALLOC_CLOS);     nd[7].a = 0u; nd[7].clos = &k_witness_clos; /* 120 B */
            helper_init_src_node(&nd[8], ZC_FC_SRC_EVAL_TREE);      nd[8].a = 2u; nd[8].b = 0u;
            helper_init_src_node(&nd[9], ZC_FC_SRC_EVAL_CLOS_APPLY); nd[9].a = 3u; nd[9].b = 0u; nd[9].c = 2u;
            helper_init_src_node(&nd[10], ZC_FC_SRC_SUB_REG);       nd[10].a = 4u; nd[10].b = 1u; nd[10].c = 3u;
            helper_init_src_node(&nd[11], ZC_FC_SRC_SEQ);           nd[11].a = 9u; nd[11].b = 10u;
            helper_init_src_node(&nd[12], ZC_FC_SRC_SEQ);           nd[12].a = 8u; nd[12].b = 11u;
            helper_init_src_node(&nd[13], ZC_FC_SRC_SEQ);           nd[13].a = 7u; nd[13].b = 12u;
            helper_init_src_node(&nd[14], ZC_FC_SRC_SEQ);           nd[14].a = 6u; nd[14].b = 13u;
            helper_init_src_node(&nd[15], ZC_FC_SRC_SEQ);           nd[15].a = 5u; nd[15].b = 14u;
            helper_init_src_node(&nd[16], ZC_FC_SRC_SEQ);           nd[16].a = 0u; nd[16].b = 15u;
            helper_init_src_node(&nd[17], ZC_FC_SRC_LET_REGION);    nd[17].b = 16u;

            ZcFcSrcProg p = { nd, 18u, 17u };
            ZcFcCompiledProg cp;
            assert(zc_fc_check_and_compile(&p, &cp) == ZC_FC_OK);
            assert(cp.static_hwm_bytes == 280u && cp.static_net_bytes == 0u);

            _Alignas(16) uint8_t buf[280];
            ZcFcShadowCell shadow[280u / ZC_FC_ALIGN];
            ZcFcVm vm;
            assert(zc_fc_vm_init(&vm, buf, 280u, shadow, 35u) == ZC_FC_OK);
            assert(zc_fc_vm_run(&vm, &cp, 256u) == ZC_FC_OK);
            assert(vm.mem.sp == 0u && vm.mem.frame_depth == 0u);
            assert(vm.mem.peak_sp <= cp.static_hwm_bytes);
            if (b == 0u) {
                assert(vm.regs[1] == 44 && vm.regs[2] == 7 && vm.regs[3] == 19 && vm.regs[4] == 25);
                assert(vm.mem.peak_sp == 280u);
                /* Sharp OOM at 272 B on the heavy then branch */
                ZcFcVm vm_oom;
                assert(zc_fc_vm_init(&vm_oom, buf, 272u, shadow, 34u) == ZC_FC_OK);
                assert(zc_fc_vm_run(&vm_oom, &cp, 256u) == ZC_FC_ERR_STACK_OVERFLOW);
            } else {
                assert(vm.regs[1] == 11 && vm.regs[2] == 7 && vm.regs[3] == 19 && vm.regs[4] == -8);
                assert(vm.mem.peak_sp == 160u);
            }
        }

        /* Static rejection: reading branch-local slot after ifPos -> ZC_FC_ERR_UNBOUND_SLOT */
        ZcFcSrcNode esc[6];
        helper_init_src_node(&esc[0], ZC_FC_SRC_ALLOC_TREE); esc[0].a = 0u; esc[0].tree = &leaf7_t;
        helper_init_src_node(&esc[1], ZC_FC_SRC_RET_CONST);  esc[1].a = 1u; esc[1].imm = 0;
        helper_init_src_node(&esc[2], ZC_FC_SRC_IF_POS);     esc[2].a = 0u; esc[2].b = 0u; esc[2].c = 1u;
        helper_init_src_node(&esc[3], ZC_FC_SRC_EVAL_TREE);  esc[3].a = 2u; esc[3].b = 0u;
        helper_init_src_node(&esc[4], ZC_FC_SRC_SEQ);        esc[4].a = 2u; esc[4].b = 3u;
        helper_init_src_node(&esc[5], ZC_FC_SRC_LET_REGION); esc[5].b = 4u;
        ZcFcSrcProg p_esc = { esc, 6u, 5u };
        ZcFcCompiledProg cp_bad;
        assert(zc_fc_check_and_compile(&p_esc, &cp_bad) == ZC_FC_ERR_UNBOUND_SLOT);

        /* Static rejection: clobbering outer live slot inside ifPos branch -> ZC_FC_ERR_SLOT_IN_USE */
        ZcFcSrcNode clob[6];
        helper_init_src_node(&clob[0], ZC_FC_SRC_ALLOC_TREE); clob[0].a = 0u; clob[0].tree = &leaf7_t;
        helper_init_src_node(&clob[1], ZC_FC_SRC_ALLOC_TREE); clob[1].a = 0u; clob[1].tree = &leaf7_t;
        helper_init_src_node(&clob[2], ZC_FC_SRC_RET_CONST);  clob[2].a = 1u; clob[2].imm = 0;
        helper_init_src_node(&clob[3], ZC_FC_SRC_IF_POS);     clob[3].a = 0u; clob[3].b = 1u; clob[3].c = 2u;
        helper_init_src_node(&clob[4], ZC_FC_SRC_SEQ);        clob[4].a = 0u; clob[4].b = 3u;
        helper_init_src_node(&clob[5], ZC_FC_SRC_LET_REGION); clob[5].b = 4u;
        ZcFcSrcProg p_clob = { clob, 6u, 5u };
        assert(zc_fc_check_and_compile(&p_clob, &cp_bad) == ZC_FC_ERR_SLOT_IN_USE);
    }

    printf("  [PASS] Suite 7: Adversarial Edge Cases (Cross-Graph Isolation, ABA UAF w/ & w/o Shadow, Atomic Emit OOM, Full Header, Cyclic Raw Offsets, Unbalanced ifPos)\n");
}

int main(void) {
    printf("=== Brique 5: Certified Compilation (Layout -> Flat Byte-Array Machine) C11 Verification ===\n");
    suite_1_byte_codec_and_rel_offsets();
    suite_2_flatmem_adversarial_safety();
    suite_3_trees_closures_and_relocation();
    suite_4_graphs_schorr_waite_and_restoration();
    suite_5_certified_compiler_and_vm();
    suite_6_unified_briques_1_to_5();
    suite_7_adversarial_edge_cases();
    printf("ALL BRIQUE 5 C11 SUITES PASSED!\n");
    return 0;
}
