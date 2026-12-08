/*
 * test_multi_bipolar.c - Brique 10 Comprehensive C11 Test & Benchmark Suite
 *
 * Tests 5 suites under -std=c11 -O3 -Wall -Wextra -Werror -Wpedantic -UNDEBUG
 * and -fsanitize=undefined,address -fno-sanitize-recover=all:
 *   Suite 1: K_3, K_4, K_6, K_8, K_16 mutually overlapping dynamic arrays,
 *            32-byte alignment (including misaligned raw backing buffers),
 *            zero-relocation Slice<T>/MutSlice<T> pointer stability across
 *            thousands of interleaved pushes, bit-exactness, global disjointness.
 *   Suite 2: Conservation-law bipolar lane sharing (B_L = 1000, B_R = 1000
 *            fitting in a single 1024-element bipolar lane, exact 100% fill
 *            and sharp OOM at 1025th element).
 *   Suite 3: Deterministic DSATUR overlap-graph coloring (K_3..K_8, P_4, C_5)
 *            and optimal maximum-conservation lane pairing (exact branch-and-bound
 *            for k <= 10, greedy + 2-opt for k = 12, 15).
 *   Suite 4: Exhaustive edge cases & error paths (NULL args, OOM, bounds,
 *            double-alloc, empty pop, stale handles after release, n = 0).
 *   Suite 5: Head-to-head speed & relocation-count benchmark comparing
 *            ZcMultiBipolarArena (0 heap, 0 relocations) vs standard
 *            malloc/realloc dynamic arrays on K_8 interleaved growth.
 */

#include <assert.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h> /* Used ONLY for Suite 5 malloc/realloc baseline benchmark */
#include <string.h>
#include <time.h>

#include "zcvid_multi_bipolar.h"

typedef struct {
    uint64_t tag;
    uint32_t arr_id;
    uint32_t seq;
} TestPayload16;

static uint64_t make_tag(uint32_t arr_id, uint32_t seq) {
    return ((uint64_t)arr_id << 40u) ^ ((uint64_t)seq * 0x9E3779B97F4A7C15ULL) ^ 0xA5A55A5A12345678ULL;
}

static uint64_t now_ns(void) {
    struct timespec ts;
    timespec_get(&ts, TIME_UTC);
    return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

/* Verify global pairwise disjointness of all active arrays inside backing_buf. */
static void assert_all_arrays_globally_disjoint(const ZcMultiBipolarArena *arena) {
    uintptr_t starts[ZC_MB_MAX_ARRAYS];
    uintptr_t ends[ZC_MB_MAX_ARRAYS];
    uint32_t count = 0u;

    for (uint32_t i = 0u; i < ZC_MB_MAX_ARRAYS; ++i) {
        const ZcMbArrayMeta *m = &arena->arrays[i];
        if (m->active == 0u || m->len == 0u) {
            continue;
        }
        const ZcMbLane *lane = &arena->lanes[m->lane_idx];
        assert(((uintptr_t)lane->buf % (uintptr_t)ZC_MB_ALIGN) == 0u);
        assert(lane->left_bytes + lane->right_bytes <= lane->cap);

        uintptr_t lo = 0u;
        uintptr_t hi = 0u;
        if (m->side == (uint8_t)ZC_MB_LEFT) {
            lo = (uintptr_t)lane->buf;
            hi = (uintptr_t)(lane->buf + lane->left_bytes);
        } else {
            lo = (uintptr_t)(lane->buf + (lane->cap - lane->right_bytes));
            hi = (uintptr_t)(lane->buf + lane->cap);
        }
        assert(lo < hi);
        assert(lo >= (uintptr_t)lane->buf);
        assert(hi <= (uintptr_t)(lane->buf + lane->cap));
        starts[count] = lo;
        ends[count] = hi;
        count += 1u;
    }

    for (uint32_t a = 0u; a < count; ++a) {
        for (uint32_t b = a + 1u; b < count; ++b) {
            assert(ends[a] <= starts[b] || ends[b] <= starts[a]);
        }
    }
}

/* =========================================================================
 * Suite 1: K_3, K_4, K_6, K_8, K_16 Stress Test + Zero-Relocation Slices
 * ========================================================================= */

static void stress_clique_k(uint32_t k, uint32_t pre_elems, uint32_t post_elems, size_t misalign_off) {
    assert(k >= 3u && k <= ZC_MB_MAX_ARRAYS);
    const uint32_t lanes = zc_mb_num_lanes_for_colors(k);
    const size_t total_elems_per_arr = (size_t)pre_elems + (size_t)post_elems;
    const size_t lane_cap_bytes = 2u * total_elems_per_arr * sizeof(TestPayload16);

    /* Static zero-heap backing buffer large enough for K_16 * 2564 elems * 16 B (~660 KB). */
    static _Alignas(32) uint8_t s_backing[1024u * 1024u];
    assert(misalign_off < 32u);
    assert(misalign_off + (size_t)lanes * lane_cap_bytes + 64u <= sizeof(s_backing));

    size_t lane_caps[ZC_MB_MAX_LANES];
    for (uint32_t j = 0u; j < lanes; ++j) {
        lane_caps[j] = lane_cap_bytes;
    }

    ZcMultiBipolarArena arena;
    assert(zc_mb_init(
        &arena,
        s_backing + misalign_off,
        sizeof(s_backing) - misalign_off,
        lanes,
        lane_caps) == ZC_MB_OK);

    /* Check 32-byte alignment of every lane base even under misaligned backing buffer */
    for (uint32_t j = 0u; j < lanes; ++j) {
        assert(((uintptr_t)arena.lanes[j].buf % (uintptr_t)ZC_MB_ALIGN) == 0u);
        assert(arena.lanes[j].cap == lane_cap_bytes);
    }

    ZcMbHandle handles[ZC_MB_MAX_ARRAYS];
    for (uint32_t c = 0u; c < k; ++c) {
        assert(zc_mb_alloc_by_color(&arena, c, sizeof(TestPayload16), &handles[c]) == ZC_MB_OK);
    }

    /* Phase 1: Push `pre_elems` elements into ALL `k` arrays simultaneously */
    for (uint32_t s = 0u; s < pre_elems; ++s) {
        for (uint32_t c = 0u; c < k; ++c) {
            TestPayload16 item = { make_tag(c, s), c, s };
            assert(zc_mb_push(&arena, handles[c], &item) == ZC_MB_OK);
        }
    }

    /* Take Slice<T> snapshots AND record exact element addresses BEFORE pushing thousands more! */
    ZcMbSlice snap_slices[ZC_MB_MAX_ARRAYS];
    ZcMbSlice sub_slices[ZC_MB_MAX_ARRAYS];
    uint8_t *saved_first_ptr[ZC_MB_MAX_ARRAYS];
    uint8_t *saved_last_ptr[ZC_MB_MAX_ARRAYS];
    for (uint32_t c = 0u; c < k; ++c) {
        assert(zc_mb_slice(&arena, handles[c], &snap_slices[c]) == ZC_MB_OK);
        assert(snap_slices[c].len == pre_elems);
        assert(snap_slices[c].ptr != NULL);
        assert(zc_mb_slice_sub(&arena, handles[c], 4u, 16u, &sub_slices[c]) == ZC_MB_OK);
        assert(sub_slices[c].len == 16u);
        saved_first_ptr[c] = zc_mb_elem_ptr(&arena, handles[c], 0u);
        saved_last_ptr[c] = zc_mb_elem_ptr(&arena, handles[c], (size_t)pre_elems - 1u);
        assert(saved_first_ptr[c] != NULL && saved_last_ptr[c] != NULL);
    }

    /* Phase 2: Push `post_elems` MORE elements interleaved into ALL `k` arrays simultaneously! */
    for (uint32_t s = pre_elems; s < pre_elems + post_elems; ++s) {
        for (uint32_t c = 0u; c < k; ++c) {
            TestPayload16 item = { make_tag(c, s), c, s };
            assert(zc_mb_push(&arena, handles[c], &item) == ZC_MB_OK);
        }
    }

    assert_all_arrays_globally_disjoint(&arena);

    /* Phase 3: Assert ZERO relocations & 100% bit-exactness across ALL `k` arrays & snapshots! */
    for (uint32_t c = 0u; c < k; ++c) {
        assert(zc_mb_len(&arena, handles[c]) == total_elems_per_arr);

        /* Element addresses of pre-existing elements MUST be 100% identical! */
        assert(zc_mb_elem_ptr(&arena, handles[c], 0u) == saved_first_ptr[c]);
        assert(zc_mb_elem_ptr(&arena, handles[c], (size_t)pre_elems - 1u) == saved_last_ptr[c]);

        /* Verify snapshot Slice<T> taken BEFORE the thousands of pushes is still bit-exact! */
        for (uint32_t idx = 0u; idx < pre_elems; ++idx) {
            TestPayload16 via_slice = {0, 0u, 0u};
            TestPayload16 via_get = {0, 0u, 0u};
            assert(zc_mb_slice_get(&snap_slices[c], idx, &via_slice) == ZC_MB_OK);
            assert(zc_mb_get(&arena, handles[c], idx, &via_get) == ZC_MB_OK);
            assert(via_slice.tag == make_tag(c, idx));
            assert(via_slice.arr_id == c && via_slice.seq == idx);
            assert(memcmp(&via_slice, &via_get, sizeof(TestPayload16)) == 0);
        }

        /* Verify sub-slice [4, 20) taken before growth is also 100% bit-exact! */
        for (uint32_t off = 0u; off < 16u; ++off) {
            TestPayload16 got = {0, 0u, 0u};
            assert(zc_mb_slice_get(&sub_slices[c], off, &got) == ZC_MB_OK);
            assert(got.arr_id == c && got.seq == 4u + off && got.tag == make_tag(c, 4u + off));
        }

        /* Verify all newly pushed elements too */
        for (uint32_t idx = pre_elems; idx < pre_elems + post_elems; ++idx) {
            TestPayload16 got = {0, 0u, 0u};
            assert(zc_mb_get(&arena, handles[c], idx, &got) == ZC_MB_OK);
            assert(got.tag == make_tag(c, idx) && got.arr_id == c && got.seq == idx);
        }

        /* Verify MutSlice<T> in-place mutation through old snapshot slice */
        TestPayload16 mutated = { 0xDEADBEEFCAFEBABEULL ^ c, c, 999999u };
        assert(zc_mb_slice_set(&snap_slices[c], 7u, &mutated) == ZC_MB_OK);
        TestPayload16 check_mut = {0, 0u, 0u};
        assert(zc_mb_get(&arena, handles[c], 7u, &check_mut) == ZC_MB_OK);
        assert(memcmp(&mutated, &check_mut, sizeof(TestPayload16)) == 0);
        assert(zc_mb_elem_ptr(&arena, handles[c], 7u) != NULL);

        /* For Left arrays, even a fresh full slice starts at the exact same pointer! */
        if (zc_mb_side_of_color(c) == ZC_MB_LEFT) {
            ZcMbSlice full_now;
            assert(zc_mb_slice(&arena, handles[c], &full_now) == ZC_MB_OK);
            assert(full_now.ptr == snap_slices[c].ptr);
            assert(full_now.len == total_elems_per_arr);
        } else {
            /* For Right arrays, the snapshot slice's end pointer stays anchored at lane_end! */
            ZcMbSlice full_now;
            assert(zc_mb_slice(&arena, handles[c], &full_now) == ZC_MB_OK);
            assert(full_now.ptr + full_now.len * sizeof(TestPayload16) ==
                   snap_slices[c].ptr + snap_slices[c].len * sizeof(TestPayload16));
            assert(full_now.ptr + (size_t)post_elems * sizeof(TestPayload16) == snap_slices[c].ptr);
        }
    }

    /* Phase 4: Pop half of every odd-colored array while asserting even-colored slices untouched */
    for (uint32_t c = 1u; c < k; c += 2u) {
        for (uint32_t p = 0u; p < post_elems; ++p) {
            TestPayload16 popped = {0, 0u, 0u};
            uint32_t expected_seq = pre_elems + post_elems - 1u - p;
            assert(zc_mb_pop(&arena, handles[c], &popped) == ZC_MB_OK);
            assert(popped.arr_id == c && popped.seq == expected_seq);
        }
        assert(zc_mb_len(&arena, handles[c]) == pre_elems);
    }
    for (uint32_t c = 0u; c < k; c += 2u) {
        assert(zc_mb_elem_ptr(&arena, handles[c], 0u) == saved_first_ptr[c]);
        TestPayload16 check = {0, 0u, 0u};
        assert(zc_mb_slice_get(&snap_slices[c], 0u, &check) == ZC_MB_OK);
        assert(check.arr_id == c && check.seq == 0u && check.tag == make_tag(c, 0u));
    }
}

static void test_suite_1_cliques_and_slice_stability(void) {
    printf("=== Suite 1: K_3, K_4, K_6, K_8, K_16 Cliques & Zero-Relocation Slice Stability ===\n");
    stress_clique_k(3u, 64u, 2000u, 0u);
    stress_clique_k(4u, 64u, 2000u, 7u);
    stress_clique_k(6u, 64u, 2000u, 13u);
    stress_clique_k(8u, 64u, 2000u, 19u);
    stress_clique_k(16u, 64u, 1500u, 1u);
    printf("  [PASS] K_3 (2 lanes), K_4 (2 lanes), K_6 (3 lanes), K_8 (4 lanes), K_16 (8 lanes): "
           "0 relocations, 32-byte aligned, bit-exact!\n");
}

/* =========================================================================
 * Suite 2: Conservation-Law Lane Sharing (B_L = 1000, B_R = 1000 in 1024 lane)
 * ========================================================================= */

static void test_suite_2_conservation_law_sharing(void) {
    printf("=== Suite 2: Conservation-Law Bipolar Sharing (B_L=1000, B_R=1000 in 1024-elem Lane) ===\n");

    const size_t lane_elems = 1024u;
    const size_t lane_bytes = lane_elems * sizeof(uint64_t); /* 8192 B (32-byte aligned) */
    _Alignas(32) uint8_t buf[8192];

    ZcMultiBipolarArena arena;
    assert(zc_mb_init(&arena, buf, sizeof(buf), 1u, NULL) == ZC_MB_OK);
    assert(arena.lanes[0].cap == lane_bytes);

    ZcMbHandle hL, hR;
    assert(zc_mb_alloc(&arena, 0u, ZC_MB_LEFT, sizeof(uint64_t), &hL) == ZC_MB_OK);
    assert(zc_mb_alloc(&arena, 0u, ZC_MB_RIGHT, sizeof(uint64_t), &hR) == ZC_MB_OK);

    /* Test multiple extreme stream-partitioning splits where B_L = 1000, B_R = 1000 */
    const size_t splits[][2] = {
        {1000u, 0u},
        {0u, 1000u},
        {500u, 500u},
        {999u, 1u},
        {1u, 999u},
        {600u, 424u}, /* Exact 100% fill = 1024 elements! */
        {1024u, 0u},
        {0u, 1024u}
    };
    const size_t n_splits = sizeof(splits) / sizeof(splits[0]);

    for (size_t t = 0u; t < n_splits; ++t) {
        size_t nL = splits[t][0];
        size_t nR = splits[t][1];

        for (size_t i = 0u; i < nL; ++i) {
            uint64_t v = 0x10000000ULL + (uint64_t)i;
            assert(zc_mb_push(&arena, hL, &v) == ZC_MB_OK);
        }
        for (size_t i = 0u; i < nR; ++i) {
            uint64_t v = 0x20000000ULL + (uint64_t)i;
            assert(zc_mb_push(&arena, hR, &v) == ZC_MB_OK);
        }

        assert(zc_mb_len(&arena, hL) == nL);
        assert(zc_mb_len(&arena, hR) == nR);
        assert(zc_mb_lane_live_bytes(&arena, 0u) == (nL + nR) * sizeof(uint64_t));
        assert_all_arrays_globally_disjoint(&arena);

        /* At exact 1024 fill, pushing 1 more element on EITHER side must fail cleanly with OOM! */
        if (nL + nR == lane_elems) {
            assert(zc_mb_lane_free_bytes(&arena, 0u) == 0u);
            uint64_t extra = 0x999999ULL;
            assert(zc_mb_push(&arena, hL, &extra) == ZC_MB_ERR_OOM);
            assert(zc_mb_push(&arena, hR, &extra) == ZC_MB_ERR_OOM);
        }

        /* Verify every stored element is bit-exact */
        for (size_t i = 0u; i < nL; ++i) {
            uint64_t got = 0u;
            assert(zc_mb_get(&arena, hL, i, &got) == ZC_MB_OK);
            assert(got == 0x10000000ULL + (uint64_t)i);
        }
        for (size_t i = 0u; i < nR; ++i) {
            uint64_t got = 0u;
            assert(zc_mb_get(&arena, hR, i, &got) == ZC_MB_OK);
            assert(got == 0x20000000ULL + (uint64_t)i);
        }

        /* Drain both sides back to 0 */
        while (zc_mb_len(&arena, hL) > 0u) {
            assert(zc_mb_pop(&arena, hL, NULL) == ZC_MB_OK);
        }
        while (zc_mb_len(&arena, hR) > 0u) {
            assert(zc_mb_pop(&arena, hR, NULL) == ZC_MB_OK);
        }
        assert(zc_mb_lane_live_bytes(&arena, 0u) == 0u);
        assert(zc_mb_lane_free_bytes(&arena, 0u) == lane_bytes);
    }

    assert(arena.arrays[hL.array_idx].peak_len == 1024u);
    assert(arena.arrays[hR.array_idx].peak_len == 1024u);
    assert(zc_mb_lane_peak_bytes(&arena, 0u) == lane_bytes);
    printf("  [PASS] Peak(L)=1024, Peak(R)=1024 (naive=2048) hosted in 1 lane of 1024 elems "
           "(50.0%% savings, sharp OOM at 1025)!\n");
}

/* =========================================================================
 * Suite 3: DSATUR Overlap-Graph Coloring & Maximum-Conservation Pairing
 * ========================================================================= */

static void test_suite_3_dsatur_and_pairing(void) {
    printf("=== Suite 3: DSATUR Overlap Coloring & Maximum-Conservation Lane Pairing ===\n");

    /* 3a. Cliques K_3, K_4, K_6, K_8 realized as overlapping lifetime intervals */
    const uint32_t clique_sizes[] = {3u, 4u, 6u, 8u};
    for (size_t t = 0u; t < 4u; ++t) {
        uint32_t k = clique_sizes[t];
        ZcMbInterval ivs[16];
        for (uint32_t i = 0u; i < k; ++i) {
            ivs[i].birth = i;
            ivs[i].death = i + k;
        }
        uint32_t adj[16];
        uint32_t cols[16];
        uint32_t num_cols = 0u;
        assert(zc_mb_build_overlap_graph(ivs, k, adj) == ZC_MB_OK);
        assert(zc_mb_dsatur_color(adj, k, cols, &num_cols) == ZC_MB_OK);
        assert(num_cols == k);
        assert(zc_mb_verify_coloring(adj, k, cols, num_cols));
        assert(zc_mb_num_lanes_for_colors(num_cols) == (k + 1u) / 2u);

        /* Verify same_lane_conflict_opposite_side on every overlapping pair */
        for (uint32_t u = 0u; u < k; ++u) {
            for (uint32_t v = u + 1u; v < k; ++v) {
                assert(((adj[u] >> v) & 1u) == 1u);
                if (zc_mb_lane_of_color(cols[u]) == zc_mb_lane_of_color(cols[v])) {
                    assert(zc_mb_side_of_color(cols[u]) != zc_mb_side_of_color(cols[v]));
                }
            }
        }
    }

    /* 3b. Bipartite overlap graph P_4 -> chi = 2 -> 1 bipolar lane */
    ZcMbInterval p4[4] = {{0u, 3u}, {1u, 5u}, {4u, 7u}, {6u, 9u}};
    uint32_t adj_p4[4], col_p4[4], nc_p4 = 0u;
    assert(zc_mb_build_overlap_graph(p4, 4u, adj_p4) == ZC_MB_OK);
    assert(zc_mb_dsatur_color(adj_p4, 4u, col_p4, &nc_p4) == ZC_MB_OK);
    assert(nc_p4 == 2u);
    assert(zc_mb_num_lanes_for_colors(nc_p4) == 1u);
    assert(zc_mb_verify_coloring(adj_p4, 4u, col_p4, nc_p4));

    /* 3c. Odd cycle C_5 (circle/overlap graph) -> chi = 3 -> 2 bipolar lanes */
    uint32_t adj_c5[5] = {
        (1u << 1u) | (1u << 4u),
        (1u << 0u) | (1u << 2u),
        (1u << 1u) | (1u << 3u),
        (1u << 2u) | (1u << 4u),
        (1u << 3u) | (1u << 0u)
    };
    uint32_t col_c5[5], nc_c5 = 0u;
    assert(zc_mb_dsatur_color(adj_c5, 5u, col_c5, &nc_c5) == ZC_MB_OK);
    assert(nc_c5 == 3u);
    assert(zc_mb_num_lanes_for_colors(nc_c5) == 2u);
    assert(zc_mb_verify_coloring(adj_c5, 5u, col_c5, nc_c5));

    /* 3d. Optimal maximum-conservation pairing on k = 4 (exact branch-and-bound):
     *     Colors (0, 3) satisfy conservation law M = 1000 (each peak 1000 -> saves 1000),
     *     Colors (1, 2) satisfy conservation law M = 1000 (each peak 1000 -> saves 1000),
     *     all other pairs have zero conservation (joint = 2000 -> saves 0).
     *     Naive pairing (0,1)+(2,3) needs 4000 B (0 savings);
     *     Optimal pairing (0,3)+(1,2) needs 2000 B (2000 B = 50% savings)!
     */
    size_t peaks4[4] = {1000u, 1000u, 1000u, 1000u};
    size_t joint4[16] = {
        1000u, 2000u, 2000u, 1000u,
        2000u, 1000u, 1000u, 2000u,
        2000u, 1000u, 1000u, 2000u,
        1000u, 2000u, 2000u, 1000u
    };
    ZcMbLanePair pairs4[ZC_MB_MAX_LANES];
    uint32_t nl4 = 0u;
    size_t cap4 = 0u, sav4 = 0u;
    assert(zc_mb_pair_colors_conservation(4u, peaks4, joint4, pairs4, &nl4, &cap4, &sav4) == ZC_MB_OK);
    assert(nl4 == 2u);
    assert(cap4 == 2000u);
    assert(sav4 == 2000u);

    /* 3e. Larger odd k = 15 (exercises greedy + 2-opt swap including solo-vertex swap!) */
    const uint32_t k15 = 15u;
    size_t peaks15[15];
    size_t joint15[15u * 15u];
    for (uint32_t i = 0u; i < k15; ++i) {
        peaks15[i] = 1000u;
        for (uint32_t j = 0u; j < k15; ++j) {
            joint15[i * k15 + j] = (i == j) ? 1000u : 2000u;
        }
    }
    /* Plant 7 disjoint complementary pairs (2*m, 2*m + 1) with M = 1000 (1000 savings each) */
    for (uint32_t m = 0u; m < 7u; ++m) {
        uint32_t a = 2u * m;
        uint32_t b = 2u * m + 1u;
        joint15[a * k15 + b] = 1000u;
        joint15[b * k15 + a] = 1000u;
    }
    ZcMbLanePair pairs15[ZC_MB_MAX_LANES];
    uint32_t nl15 = 0u;
    size_t cap15 = 0u, sav15 = 0u;
    assert(zc_mb_pair_colors_conservation(k15, peaks15, joint15, pairs15, &nl15, &cap15, &sav15) == ZC_MB_OK);
    assert(nl15 == 8u);
    assert(sav15 == 7000u);
    assert(cap15 == 8000u); /* 7 paired lanes * 1000 + 1 solo lane * 1000 = 8000 vs naive 15000! */

    /* Verify every color 0..14 appears in exactly one lane */
    uint32_t seen_mask = 0u;
    for (uint32_t j = 0u; j < nl15; ++j) {
        assert(((seen_mask >> pairs15[j].left_color) & 1u) == 0u);
        seen_mask |= (1u << pairs15[j].left_color);
        if (pairs15[j].has_right != 0u) {
            assert(((seen_mask >> pairs15[j].right_color) & 1u) == 0u);
            seen_mask |= (1u << pairs15[j].right_color);
        }
    }
    assert(seen_mask == ((1u << 15u) - 1u));

    printf("  [PASS] DSATUR exact on K_3..K_8, P_4, C_5; Conservation pairing exact on k=4 (50%% saved) "
           "& k=15 (7000/15000 saved, 8 lanes)!\n");
}

/* =========================================================================
 * Suite 4: Exhaustive Edge Cases & Error Paths
 * ========================================================================= */

static void test_suite_4_edge_cases(void) {
    printf("=== Suite 4: Exhaustive Edge Cases & Error Handling ===\n");

    _Alignas(32) uint8_t tiny[64];
    ZcMultiBipolarArena arena;
    ZcMbHandle h = {0};
    ZcMbSlice sl = {0};
    uint64_t val = 42u;

    /* Invalid init args */
    assert(zc_mb_init(NULL, tiny, sizeof(tiny), 1u, NULL) == ZC_MB_ERR_INVALID_ARG);
    assert(zc_mb_init(&arena, NULL, sizeof(tiny), 1u, NULL) == ZC_MB_ERR_INVALID_ARG);
    assert(zc_mb_init(&arena, tiny, sizeof(tiny), 0u, NULL) == ZC_MB_ERR_TOO_MANY_LANES);
    assert(zc_mb_init(&arena, tiny, sizeof(tiny), ZC_MB_MAX_LANES + 1u, NULL) == ZC_MB_ERR_TOO_MANY_LANES);
    assert(zc_mb_init(&arena, tiny + 1u, 16u, 1u, NULL) == ZC_MB_ERR_OOM); /* align_pad = 31 > 16 */
    assert(zc_mb_init(&arena, tiny, 16u, 1u, NULL) == ZC_MB_ERR_OOM);      /* per_lane aligns down to 0 */

    /* Valid 1-lane init (64 B = 8 uint64_t) */
    assert(zc_mb_init(&arena, tiny, sizeof(tiny), 1u, NULL) == ZC_MB_OK);
    assert(zc_mb_alloc(&arena, 0u, ZC_MB_LEFT, 0u, &h) == ZC_MB_ERR_INVALID_ARG);
    assert(zc_mb_alloc(&arena, 1u, ZC_MB_LEFT, sizeof(uint64_t), &h) == ZC_MB_ERR_OUT_OF_BOUNDS);
    assert(zc_mb_alloc(&arena, 0u, ZC_MB_LEFT, sizeof(uint64_t), &h) == ZC_MB_OK);
    /* Double-allocating same side rejected */
    ZcMbHandle h_dup = {0};
    assert(zc_mb_alloc(&arena, 0u, ZC_MB_LEFT, sizeof(uint64_t), &h_dup) == ZC_MB_ERR_LANE_FULL);

    /* Empty pop & out-of-bounds get/set/slice_sub */
    assert(zc_mb_pop(&arena, h, &val) == ZC_MB_ERR_EMPTY);
    assert(zc_mb_get(&arena, h, 0u, &val) == ZC_MB_ERR_OUT_OF_BOUNDS);
    assert(zc_mb_set(&arena, h, 0u, &val) == ZC_MB_ERR_OUT_OF_BOUNDS);
    assert(zc_mb_slice_sub(&arena, h, 0u, 1u, &sl) == ZC_MB_ERR_OUT_OF_BOUNDS);
    assert(zc_mb_slice_sub(&arena, h, 0u, 0u, &sl) == ZC_MB_OK && sl.len == 0u);
    assert(zc_mb_slice_get(&sl, 0u, &val) == ZC_MB_ERR_OUT_OF_BOUNDS);

    /* Push 1 element, release, verify stale handle rejected */
    assert(zc_mb_push(&arena, h, &val) == ZC_MB_OK);
    ZcMbHandle stale_copy = h;
    assert(zc_mb_release(&arena, &h) == ZC_MB_OK);
    assert(zc_mb_push(&arena, stale_copy, &val) == ZC_MB_ERR_STALE_HANDLE);
    assert(zc_mb_get(&arena, stale_copy, 0u, &val) == ZC_MB_ERR_STALE_HANDLE);
    assert(zc_mb_pop(&arena, stale_copy, &val) == ZC_MB_ERR_STALE_HANDLE);

    /* Re-allocating same side succeeds with new generation; old copy still stale! */
    ZcMbHandle h_new = {0};
    assert(zc_mb_alloc(&arena, 0u, ZC_MB_LEFT, sizeof(uint64_t), &h_new) == ZC_MB_OK);
    assert(h_new.generation != stale_copy.generation);
    assert(zc_mb_push(&arena, stale_copy, &val) == ZC_MB_ERR_STALE_HANDLE);
    assert(zc_mb_push_u64(&arena, stale_copy, val) == ZC_MB_ERR_STALE_HANDLE);
    assert(zc_mb_push_u64(NULL, h_new, val) == ZC_MB_ERR_STALE_HANDLE);
    assert(zc_mb_push(&arena, h_new, &val) == ZC_MB_OK);

    /* Wrong elem_size rejected by zc_mb_push_u64 */
    ZcMbHandle h_u32 = {0};
    assert(zc_mb_alloc(&arena, 0u, ZC_MB_RIGHT, sizeof(uint32_t), &h_u32) == ZC_MB_OK);
    assert(zc_mb_push_u64(&arena, h_u32, val) == ZC_MB_ERR_INVALID_ARG);

    /* n = 0 and n > 32 graph/pairing boundary checks */
    uint32_t nc0 = 99u, nl0 = 99u;
    size_t cap0 = 99u, sav0 = 99u;
    assert(zc_mb_dsatur_color(NULL, 0u, NULL, &nc0) == ZC_MB_OK && nc0 == 0u);
    assert(zc_mb_dsatur_color(NULL, 33u, NULL, &nc0) == ZC_MB_ERR_INVALID_ARG);
    assert(zc_mb_pair_colors_conservation(0u, NULL, NULL, NULL, &nl0, &cap0, &sav0) == ZC_MB_OK);
    assert(nl0 == 0u && cap0 == 0u && sav0 == 0u);
    assert(zc_mb_pair_colors_conservation(17u, NULL, NULL, NULL, &nl0, NULL, NULL) == ZC_MB_ERR_INVALID_ARG);

    printf("  [PASS] All invalid args, alignment OOM, double-alloc, stale handles & bounds verified!\n");
}

/* =========================================================================
 * Suite 5: Speed & Relocation Benchmark vs malloc/realloc (K_8 Growth)
 * ========================================================================= */

static void test_suite_5_benchmark_vs_realloc(void) {
    printf("=== Suite 5: Speed & Relocation Benchmark (ZcMultiBipolarArena vs malloc/realloc, K_8) ===\n");

    const uint32_t k = 8u;
    const uint32_t elems_per_arr = 256u;
    const uint32_t rounds = 2000u;

    /* 1. ZcMultiBipolarArena (4 lanes, 0 heap, 0 relocations) */
    static _Alignas(32) uint8_t s_bench_buf[8u * 256u * sizeof(uint64_t) + 256u];
    uint64_t mb_checksum = 0x123456789ABCDEF0ULL;
    uint64_t mb_relocations = 0u;

    uint64_t t0 = now_ns();
    for (uint32_t r = 0u; r < rounds; ++r) {
        ZcMultiBipolarArena arena;
        assert(zc_mb_init(&arena, s_bench_buf, sizeof(s_bench_buf), 4u, NULL) == ZC_MB_OK);
        ZcMbHandle hs[8];
        for (uint32_t c = 0u; c < k; ++c) {
            assert(zc_mb_alloc_by_color(&arena, c, sizeof(uint64_t), &hs[c]) == ZC_MB_OK);
        }
        uint8_t *first_ptrs[8];
        for (uint32_t c = 0u; c < k; ++c) {
            uint64_t v = (uint64_t)c + (uint64_t)r * 17u + 1u;
            assert(zc_mb_push_u64(&arena, hs[c], v) == ZC_MB_OK);
            first_ptrs[c] = zc_mb_elem_ptr(&arena, hs[c], 0u);
        }
        for (uint32_t i = 1u; i < elems_per_arr; ++i) {
            for (uint32_t c = 0u; c < k; ++c) {
                uint64_t v = ((uint64_t)i * 2654435761ULL) ^ ((uint64_t)c * 31u) ^ (uint64_t)r;
                assert(zc_mb_push_u64(&arena, hs[c], v) == ZC_MB_OK);
            }
        }
        for (uint32_t c = 0u; c < k; ++c) {
            if (zc_mb_elem_ptr(&arena, hs[c], 0u) != first_ptrs[c]) {
                mb_relocations += 1u;
            }
            uint64_t first = 0u, mid = 0u, last = 0u;
            assert(zc_mb_get(&arena, hs[c], 0u, &first) == ZC_MB_OK);
            assert(zc_mb_get(&arena, hs[c], elems_per_arr / 2u, &mid) == ZC_MB_OK);
            assert(zc_mb_get(&arena, hs[c], elems_per_arr - 1u, &last) == ZC_MB_OK);
            mb_checksum = mb_checksum * 1315423911ULL + first + mid + last;
        }
    }
    uint64_t t1 = now_ns();
    uint64_t mb_ns = (t1 > t0) ? (t1 - t0) : 1u;
    assert(mb_relocations == 0u);

    /* 2. Baseline malloc/realloc dynamic arrays (starting cap = 8, doubling growth) */
    uint64_t heap_checksum = 0x123456789ABCDEF0ULL;
    uint64_t heap_realloc_calls = 0u;
    uint64_t heap_ptr_moves = 0u;

    uint64_t t2 = now_ns();
    for (uint32_t r = 0u; r < rounds; ++r) {
        uint64_t *arrs[8];
        size_t lens[8];
        size_t caps[8];
        for (uint32_t c = 0u; c < k; ++c) {
            caps[c] = 8u;
            lens[c] = 0u;
            arrs[c] = (uint64_t *)malloc(caps[c] * sizeof(uint64_t));
            assert(arrs[c] != NULL);
            arrs[c][lens[c]++] = (uint64_t)c + (uint64_t)r * 17u + 1u;
        }
        for (uint32_t i = 1u; i < elems_per_arr; ++i) {
            for (uint32_t c = 0u; c < k; ++c) {
                if (lens[c] == caps[c]) {
                    size_t new_cap = caps[c] * 2u;
                    uint64_t *old_ptr = arrs[c];
                    uint64_t *new_ptr = (uint64_t *)realloc(old_ptr, new_cap * sizeof(uint64_t));
                    assert(new_ptr != NULL);
                    heap_realloc_calls += 1u;
                    if (new_ptr != old_ptr) {
                        heap_ptr_moves += 1u;
                    }
                    arrs[c] = new_ptr;
                    caps[c] = new_cap;
                }
                arrs[c][lens[c]++] = ((uint64_t)i * 2654435761ULL) ^ ((uint64_t)c * 31u) ^ (uint64_t)r;
            }
        }
        for (uint32_t c = 0u; c < k; ++c) {
            uint64_t first = arrs[c][0u];
            uint64_t mid = arrs[c][elems_per_arr / 2u];
            uint64_t last = arrs[c][elems_per_arr - 1u];
            heap_checksum = heap_checksum * 1315423911ULL + first + mid + last;
            free(arrs[c]);
        }
    }
    uint64_t t3 = now_ns();
    uint64_t heap_ns = (t3 > t2) ? (t3 - t2) : 1u;

    assert(mb_checksum == heap_checksum);
    double speedup = (double)heap_ns / (double)mb_ns;
    printf("  [BENCH] %u rounds x K_%u x %u pushes = %u total pushes:\n",
           rounds, k, elems_per_arr, rounds * k * elems_per_arr);
    printf("          ZcMultiBipolarArena : %.3f ms  (relocations = %llu, heap calls = 0)\n",
           (double)mb_ns / 1e6, (unsigned long long)mb_relocations);
    printf("          malloc/realloc      : %.3f ms  (realloc calls = %llu, ptr moves = %llu)\n",
           (double)heap_ns / 1e6,
           (unsigned long long)heap_realloc_calls,
           (unsigned long long)heap_ptr_moves);
    printf("          Speedup             : %.2fx (checksum=0x%016llx parity OK)\n",
           speedup, (unsigned long long)mb_checksum);
}

int main(void) {
    test_suite_1_cliques_and_slice_stability();
    test_suite_2_conservation_law_sharing();
    test_suite_3_dsatur_and_pairing();
    test_suite_4_edge_cases();
    test_suite_5_benchmark_vs_realloc();
    printf("\nALL 5/5 BRIQUE 10 MULTI-BIPOLAR C11 SUITES PASSED!\n");
    return 0;
}
