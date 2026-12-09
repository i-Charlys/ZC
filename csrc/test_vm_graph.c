/*
 * test_vm_graph.c - Standalone strict C11 verification for
 *                   zcvid_vm_graph.h (zero-malloc two-tier virtual memory graph).
 */

#include <assert.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

#include "zcvid_vm_graph.h"

static void test_tier0_promotion_tier1_and_subtree(void) {
    static ZcVmGraph g;
    ZcVmGraphConfig cfg = zc_vm_graph_default_config();
    cfg.max_nodes           = 2048u;
    cfg.tier0_va_bytes      = 2u * 1024u * 1024u;
    cfg.max_tier1_lanes     = 16u;
    cfg.tier1_lane_va_bytes = 256u * 1024u;
    cfg.pim_block_bytes     = 64u * 1024u;

    assert(zc_vm_graph_init(&g, &cfg));

    /* 1. Pack 512 small-degree Tier-0 vertices (zero 4 KiB per-node page waste). */
    ZcVmRef nodes[512];
    for (uint32_t i = 0u; i < 512u; ++i) {
        nodes[i] = zc_vm_graph_add_node(&g, 1000u + i);
        assert(!zc_vm_ref_is_null(nodes[i]));
    }
    for (uint32_t i = 0u; i < 512u; ++i) {
        for (uint32_t e = 0u; e < 6u; ++e) {
            ZcVmRef dst = nodes[(i + e + 1u) % 512u];
            assert(zc_vm_graph_add_edge(&g, nodes[i], dst, i * 10u + e, NULL));
        }
    }

    ZcVmNode n0;
    assert(zc_vm_graph_get_node_info(&g, nodes[0], &n0));
    assert(n0.tier == (uint8_t)ZC_VM_TIER_0);
    assert(n0.degree == 6u);

    /* 2. Grow hub node[0] across Tier-0 (<=32) -> Tier-1 (>32) -> multi-PIM-block (10,000 edges). */
    for (uint32_t e = 6u; e < 10000u; ++e) {
        ZcVmRef dst = nodes[e % 512u];
        assert(zc_vm_graph_add_edge(&g, nodes[0], dst, e, NULL));
    }
    assert(zc_vm_graph_get_node_info(&g, nodes[0], &n0));
    assert(n0.tier == (uint8_t)ZC_VM_TIER_1);
    assert(n0.degree == 10000u);

    /* Verify exact relative-offset edge resolution after multi-chunk Tier-1 growth. */
    for (uint32_t idx = 0u; idx < 10000u; idx += 333u) {
        ZcVmRef got_dst = zc_vm_ref_null();
        uint32_t got_w = 0u;
        assert(zc_vm_graph_get_edge(&g, nodes[0], idx, &got_dst, &got_w));
        if (idx < 6u) {
            assert(zc_vm_ref_eq(got_dst, nodes[(idx + 1u) % 512u]));
            assert(got_w == idx);
        } else {
            assert(zc_vm_ref_eq(got_dst, nodes[idx % 512u]));
            assert(got_w == idx);
        }
    }

    /* 3. Shrink Tier-1 adjacency list back down and verify PIM chunk decommit. */
    assert(zc_vm_graph_shrink_edges(&g, nodes[0], 100u));
    ZcVmGraphStats st = zc_vm_graph_stats(&g);
    assert(st.tier1_growth_copies_bytes == 0u);
    assert(st.node_table_growth_copies_bytes == 0u);
    assert(st.pim_decommitted_chunks >= 1u);
    assert(st.vma_count == 1u);

    /* 4. Dynamic Tier-1 subtree lane with relative parent/child/sibling offsets. */
    ZcVmRef tree_owner = zc_vm_graph_add_node_tier1(&g, 777u, true);
    assert(!zc_vm_ref_is_null(tree_owner));
    ZcVmRef root = zc_vm_graph_subtree_push(&g, tree_owner, zc_vm_ref_null(), 42u);
    assert(!zc_vm_ref_is_null(root));
    for (uint32_t c = 0u; c < 128u; ++c) {
        ZcVmRef ch = zc_vm_graph_subtree_push(&g, tree_owner, root, 100u + c);
        assert(!zc_vm_ref_is_null(ch));
    }

    ZcVmSubtreeNode root_sn;
    zc_vm_load_subtree(g.base, root, &root_sn);
    assert(root_sn.payload == 42u);
    assert(root_sn.rel_first_child != 0);

    uint32_t child_count = 0u;
    ZcVmRef cur = zc_vm_ref_resolve(root, root_sn.rel_first_child);
    while (true) {
        ZcVmSubtreeNode sn;
        zc_vm_load_subtree(g.base, cur, &sn);
        ZcVmRef p = zc_vm_ref_resolve(cur, sn.rel_parent_off);
        assert(zc_vm_ref_eq(p, root));
        child_count += 1u;
        if (sn.rel_next_sibling == 0) break;
        cur = zc_vm_ref_resolve(cur, sn.rel_next_sibling);
    }
    assert(child_count == 128u);

    ZcVmCudaVmmDescriptor desc = zc_vm_graph_cuda_vmm_descriptor(&g);
    assert(desc.active_tier1_lanes == 2u);
    assert(desc.gpu_direct_pim_aligned);

    zc_vm_graph_destroy(&g);
}

static void test_external_and_large_os_lanes(void) {
    static ZcVmGraph g;
    static uint32_t ext_lanes[32];

    ZcVmGraphConfig cfg = zc_vm_graph_default_config();
    cfg.max_nodes           = 64u;
    cfg.tier0_va_bytes      = 256u * 1024u;
    cfg.max_tier1_lanes     = 32u;
    cfg.tier1_lane_va_bytes = 64u * 1024u;
    cfg.pim_block_bytes     = 64u * 1024u;

    /* Undersized external lane buffer must fail cleanly. */
    assert(!zc_vm_graph_init_with_lanes(&g, &cfg, ext_lanes, 16u));
    /* Exact caller-owned lane buffer succeeds with 0 OS lane mapping & 0 heap. */
    assert(zc_vm_graph_init_with_lanes(&g, &cfg, ext_lanes, 32u));
    assert(g.tier1_free_lanes == ext_lanes);
    assert(g.tier1_free_lanes_os_bytes == 0u);
    ZcVmRef lane_node = zc_vm_graph_add_node_tier1(&g, 1u, false);
    assert(!zc_vm_ref_is_null(lane_node));
    zc_vm_graph_destroy(&g);

    /* Large Tier-1 lane count (> ZC_VM_INLINE_TIER1_LANES) uses OS VM reserve/commit (0 malloc). */
    cfg.max_tier1_lanes     = ZC_VM_INLINE_TIER1_LANES + 64u;
    cfg.tier1_lane_va_bytes = 64u * 1024u;
    assert(zc_vm_graph_init(&g, &cfg));
    assert(g.tier1_free_lanes_os_bytes > 0u);
    ZcVmRef big_node = zc_vm_graph_add_node_tier1(&g, 2u, false);
    assert(!zc_vm_ref_is_null(big_node));
    zc_vm_graph_destroy(&g);
}

int main(void) {
    test_tier0_promotion_tier1_and_subtree();
    test_external_and_large_os_lanes();
    printf("test_vm_graph: ALL PASSED (0 malloc, Tier-0/Tier-1/Subtree verified)\n");
    return 0;
}
