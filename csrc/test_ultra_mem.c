/*
 * test_ultra_mem.c — Exhaustive Correctness Suite & Real Memory/Latency Benchmarks
 *                    for `csrc/zcvid_ultra_mem.h` (0.01% Ultra-Memory Engine).
 *
 * Strict ISO C11, ZERO malloc/free, ZERO <stdlib.h>, ZERO <math.h>, ZERO __int128.
 * Compiles cleanly with:
 *   -std=c11 -O3 -Wall -Wextra -Werror -Wpedantic -Wvla -Wshadow -Wunused-function -Wstrict-prototypes -UNDEBUG
 *   -std=c11 -O3 -DZC_UMEM_FORCE_SWAR ...
 *   -std=c11 -O1 -g -DZC_UMEM_FAST_SAN -fsanitize=address,undefined -fno-sanitize-recover=all -Wpedantic
 */

#include <assert.h>
#include <inttypes.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <time.h>

#include "zcvid_ultra_mem.h"

/* ============================================================================
 * Deterministic SplitMix64 PRNG & Portable ISO C11 Timer
 * ============================================================================ */

typedef struct TestRng {
    uint64_t state;
} TestRng;

static uint64_t rng_next_u64(TestRng *rng) {
    uint64_t z = (rng->state += 0x9E3779B97F4A7C15ULL);
    z = (z ^ (z >> 30u)) * 0xBF58476D1CE4E5B9ULL;
    z = (z ^ (z >> 27u)) * 0x94D049BB133111EBULL;
    return z ^ (z >> 31u);
}

static double now_sec(void) {
    struct timespec ts;
    int ok = timespec_get(&ts, TIME_UTC);
    assert(ok == TIME_UTC);
    (void)ok;
    return (double)ts.tv_sec + ((double)ts.tv_nsec * 1e-9);
}

static volatile uint64_t g_bench_sink = 0ULL;

/* ============================================================================
 * Static BSS Working Storage (0 heap / 0 malloc!)
 * ============================================================================ */

#define LOUDS_MAX_N 100000u
#define FOR64_N     65536u
#define SW_MAX_N    100000u
#define CAT_DAG_N   4096u
#define CAT_DAG_E   24576u
#define CAT_FOLD_N  10000u

/* Pillar 1 static buffers */
static uint8_t  g_dirty_buf[8192];
static uint8_t  g_dirty_snap[8192];
static uint32_t g_dag_src[CAT_DAG_E];
static uint32_t g_dag_dst[CAT_DAG_E];
static uint8_t  g_dag_w[CAT_DAG_E];
static uint8_t  g_dag_ref_dp[CAT_DAG_N];
static uint64_t g_fold_input[CAT_FOLD_N];
static uint64_t g_fold_ref_lanes[512];

/* Pillar 2 static buffers (LOUDS N = 100,000) */
static uint32_t g_louds_deg[LOUDS_MAX_N];
static int32_t  g_louds_ref_parent[LOUDS_MAX_N];
static int32_t  g_louds_ref_first_child[LOUDS_MAX_N];
static uint64_t g_louds_bits[(2u * LOUDS_MAX_N + 1u + 63u) / 64u];
static uint32_t g_louds_sb[(2u * LOUDS_MAX_N + 1u + 511u) / 512u];
static uint8_t  g_louds_blk[(2u * LOUDS_MAX_N + 1u + 63u) / 64u];

/* Pillar 3 static buffers (For64 N = 65,536) */
static uint32_t         g_for_raw[FOR64_N];
static ZcFor64BlockMeta g_for_meta[(FOR64_N + 63u) / 64u];
static uint64_t         g_for_stream[((FOR64_N + 63u) / 64u) * 32u];

/* Pillar 4 static buffers (Schorr-Waite N = 100,000 + Bipolar Arena) */
static int32_t  g_sw_left[SW_MAX_N];
static int32_t  g_sw_right[SW_MAX_N];
static int32_t  g_sw_left_orig[SW_MAX_N];
static int32_t  g_sw_right_orig[SW_MAX_N];
static int64_t  g_sw_val[SW_MAX_N];
static uint8_t  g_sw_tag[SW_MAX_N];
static uint8_t  g_sw_tag_zero[SW_MAX_N];
static int32_t  g_sw_ref_stack[SW_MAX_N];
static uint8_t  g_bipolar_mem[65536];

/* Unpacked baseline struct for entity comparison (16 bytes). */
typedef struct UnpackedEntity16 {
    uint32_t flags_and_hp;
    uint32_t state;
    float    x;
    float    y;
} UnpackedEntity16;

_Static_assert(sizeof(UnpackedEntity16) == 16u, "Baseline entity must be 16 bytes");

/* ============================================================================
 * TEST 0 — Portable Bitwise Primitives (popcount64, select1/0, bit_width)
 * ============================================================================ */

static void test_bitwise_primitives(void) {
    TestRng rng = { 0x123456789ABCDEF0ULL };
    const uint64_t edge_words[] = {
        0ULL,
        1ULL,
        1ULL << 63u,
        0xFFFFFFFFFFFFFFFFULL,
        0x5555555555555555ULL,
        0xAAAAAAAAAAAAAAAAULL,
        0x8000000000000001ULL,
        0x0000000100000000ULL,
        0x00FF00FF00FF00FFULL,
        0xFF00FF00FF00FF00ULL
    };
    for (size_t i = 0u; i < sizeof(edge_words) / sizeof(edge_words[0]); ++i) {
        uint64_t w = edge_words[i];
        uint32_t pc = zc_umem_popcount64(w);
        assert(pc == zc_umem_popcount64_swar(w));
        uint32_t seen1 = 0u;
        uint32_t seen0 = 0u;
        for (uint32_t b = 0u; b < 64u; ++b) {
            if (((w >> b) & 1ULL) != 0ULL) {
                assert(zc_umem_select1_u64(w, seen1) == b);
                seen1 += 1u;
            } else {
                assert(zc_umem_select0_u64(w, seen0) == b);
                seen0 += 1u;
            }
        }
        assert(seen1 == pc);
        assert(seen0 == 64u - pc);
        assert(zc_umem_select1_u64(w, seen1) == 64u);
    }

    for (size_t iter = 0u; iter < 1000u; ++iter) {
        uint64_t w = rng_next_u64(&rng);
        uint32_t pc = zc_umem_popcount64(w);
        assert(pc == zc_umem_popcount64_swar(w));
        uint32_t seen = 0u;
        for (uint32_t b = 0u; b < 64u; ++b) {
            if (((w >> b) & 1ULL) != 0ULL) {
                assert(zc_umem_select1_u64(w, seen) == b);
                seen += 1u;
            }
        }
        assert(seen == pc);
    }

    assert(zc_umem_bit_width_u32(0u) == 0u);
    assert(zc_umem_bit_width_u32(1u) == 1u);
    assert(zc_umem_bit_width_u32(2u) == 2u);
    assert(zc_umem_bit_width_u32(3u) == 2u);
    assert(zc_umem_bit_width_u32(255u) == 8u);
    assert(zc_umem_bit_width_u32(256u) == 9u);
    assert(zc_umem_bit_width_u32(100000u) == 17u);
    assert(zc_umem_bit_width_u32(0x7FFFFFFFu) == 31u);
    assert(zc_umem_bit_width_u32(0x80000000u) == 32u);
    assert(zc_umem_bit_width_u32(0xFFFFFFFFu) == 32u);
    printf("[PASS] Test 0 — Portable popcount64/SWAR, select1/0, bit_width_u32\n");
}

/* ============================================================================
 * TEST 1 — Pillar 1: Catalytic Memory (`borrow_dirty`, DAG GF(256), Prefix Fold)
 * ============================================================================ */

static void fill_dirty(uint8_t *buf, size_t n, uint64_t seed) {
    TestRng rng = { seed };
    for (size_t i = 0u; i < n; ++i) {
        uint8_t v = (uint8_t)(rng_next_u64(&rng) & 0xFFu);
        buf[i] = (v == 0u) ? 0xA5u : v; /* strictly non-zero dirty bytes! */
    }
}

static uint8_t ref_dag_reach_gf256(
    size_t n_nodes,
    const uint32_t *edge_src,
    const uint32_t *edge_dst,
    const uint8_t *edge_w,
    size_t n_edges,
    uint32_t src,
    uint32_t dst)
{
    memset(g_dag_ref_dp, 0, n_nodes);
    g_dag_ref_dp[src] = 1u;
    for (size_t e = 0u; e < n_edges; ++e) {
        uint8_t prod = zc_cat_gf256_mul(g_dag_ref_dp[edge_src[e]], edge_w[e]);
        g_dag_ref_dp[edge_dst[e]] = (uint8_t)(g_dag_ref_dp[edge_dst[e]] ^ prod);
    }
    return g_dag_ref_dp[dst];
}

static void test_pillar1_catalytic(void) {
    /* 1A. GF(256) AES field test vectors + algebraic laws */
    assert(zc_cat_gf256_mul(0x57u, 0x83u) == 0xC1u);
    assert(zc_cat_gf256_mul(0x57u, 0x13u) == 0xFEu);
    assert(zc_cat_gf256_mul(0x00u, 0xFFu) == 0x00u);
    assert(zc_cat_gf256_mul(0x01u, 0xABu) == 0xABu);
    for (uint32_t a = 0u; a < 256u; a += 17u) {
        for (uint32_t b = 0u; b < 256u; b += 19u) {
            assert(zc_cat_gf256_mul((uint8_t)a, (uint8_t)b) ==
                   zc_cat_gf256_mul((uint8_t)b, (uint8_t)a));
            uint8_t c = (uint8_t)((a ^ b) + 3u);
            uint8_t lhs = zc_cat_gf256_mul((uint8_t)a, (uint8_t)(b ^ c));
            uint8_t rhs = (uint8_t)(zc_cat_gf256_mul((uint8_t)a, (uint8_t)b) ^
                                    zc_cat_gf256_mul((uint8_t)a, c));
            assert(lhs == rhs);
        }
    }

    /* 1B. Primitive catalytic gates restore dirty buffer verbatim */
    fill_dirty(g_dirty_buf, sizeof(g_dirty_buf), 0xCAFEBABE11112222ULL);
    memcpy(g_dirty_snap, g_dirty_buf, sizeof(g_dirty_buf));
    ZcCatalyticBorrow cat = zc_cat_borrow_dirty(g_dirty_buf, sizeof(g_dirty_buf));

    assert(zc_cat_xor_byte(&cat, 7u, 0x5Au));
    assert(zc_cat_add_u64(&cat, 16u, 0xDEADBEEFCAFEBABEULL));
    assert(zc_cat_gf256_madd(&cat, 33u, 0x57u, 0x83u));
    assert(zc_cat_gf256_madd_reg(&cat, 40u, 33u, 0x13u));
    assert(!zc_cat_gf256_madd_reg(&cat, 40u, 40u, 0x13u)); /* self-target rejected */
    assert(memcmp(g_dirty_buf, g_dirty_snap, sizeof(g_dirty_buf)) != 0);

    /* Reverse order uncompute */
    assert(zc_cat_gf256_madd_reg(&cat, 40u, 33u, 0x13u));
    assert(zc_cat_gf256_madd(&cat, 33u, 0x57u, 0x83u));
    assert(zc_cat_sub_u64(&cat, 16u, 0xDEADBEEFCAFEBABEULL));
    assert(zc_cat_xor_byte(&cat, 7u, 0x5Au));
    assert(memcmp(g_dirty_buf, g_dirty_snap, sizeof(g_dirty_buf)) == 0);

    /* 1C. Hand-crafted diamond DAG over GF(256) */
    {
        /* 0 -> 1 (w=3), 0 -> 2 (w=5), 1 -> 3 (w=7), 2 -> 3 (w=11)
         * Path sum 0 -> 3 = (3*7) ^ (5*11) in GF(256). */
        const uint32_t es[4] = { 0u, 0u, 1u, 2u };
        const uint32_t ed[4] = { 1u, 2u, 3u, 3u };
        const uint8_t  ew[4] = { 3u, 5u, 7u, 11u };
        uint8_t out = 0u;
        assert(zc_cat_dag_reach_gf256(&cat, 4u, es, ed, ew, 4u, 0u, 3u, &out));
        uint8_t expected = (uint8_t)(zc_cat_gf256_mul(3u, 7u) ^ zc_cat_gf256_mul(5u, 11u));
        assert(out == expected);
        assert(memcmp(g_dirty_buf, g_dirty_snap, sizeof(g_dirty_buf)) == 0);

        /* Self-query src == dst -> always 1 */
        assert(zc_cat_dag_reach_gf256(&cat, 4u, es, ed, ew, 4u, 2u, 2u, &out));
        assert(out == 1u);
        assert(memcmp(g_dirty_buf, g_dirty_snap, sizeof(g_dirty_buf)) == 0);

        /* Reverse query dst < src -> always 0 */
        assert(zc_cat_dag_reach_gf256(&cat, 4u, es, ed, ew, 4u, 3u, 0u, &out));
        assert(out == 0u);
        assert(memcmp(g_dirty_buf, g_dirty_snap, sizeof(g_dirty_buf)) == 0);
    }

    /* 1D. Large random DAG (N = 4096 nodes, ~24,000 edges) in full dirty buffer */
    {
        TestRng rng = { 0x9988776655443322ULL };
        size_t n_edges = 0u;
        for (uint32_t v = 1u; v < CAT_DAG_N && n_edges < CAT_DAG_E; ++v) {
            uint32_t indeg = (uint32_t)(1u + (rng_next_u64(&rng) % 6u));
            for (uint32_t k = 0u; k < indeg && n_edges < CAT_DAG_E; ++k) {
                uint32_t span = (v < 64u) ? v : 64u;
                uint32_t u = v - 1u - (uint32_t)(rng_next_u64(&rng) % span);
                uint8_t  w = (uint8_t)(1u + (rng_next_u64(&rng) % 255u));
                g_dag_src[n_edges] = u;
                g_dag_dst[n_edges] = v;
                g_dag_w[n_edges] = w;
                n_edges += 1u;
            }
        }
        /* Test 16 distinct (src, dst) pairs including 0 -> N-1 */
        const uint32_t queries[8][2] = {
            { 0u, CAT_DAG_N - 1u },
            { 0u, 1024u },
            { 17u, 2048u },
            { 500u, 4095u },
            { 1234u, 1234u },
            { 3000u, 100u },
            { 42u, 4000u },
            { 1000u, 3999u }
        };
        for (size_t q = 0u; q < 8u; ++q) {
            uint32_t src = queries[q][0];
            uint32_t dst = queries[q][1];
            uint8_t got = 0u;
            assert(zc_cat_dag_reach_gf256(&cat, CAT_DAG_N, g_dag_src, g_dag_dst, g_dag_w,
                                          n_edges, src, dst, &got));
            uint8_t ref = ref_dag_reach_gf256(CAT_DAG_N, g_dag_src, g_dag_dst, g_dag_w,
                                              n_edges, src, dst);
            assert(got == ref);
            /* Every single one of the 8192 dirty bytes MUST be restored verbatim! */
            assert(memcmp(g_dirty_buf, g_dirty_snap, sizeof(g_dirty_buf)) == 0);
        }

        /* Invalid unsorted edge rejected without modifying dirty buffer */
        uint32_t bad_src[2] = { 0u, 0u };
        uint32_t bad_dst[2] = { 2u, 1u };
        uint8_t  bad_w[2]   = { 1u, 1u };
        uint8_t  dummy = 0u;
        assert(!zc_cat_dag_reach_gf256(&cat, 4u, bad_src, bad_dst, bad_w, 2u, 0u, 2u, &dummy));
        assert(memcmp(g_dirty_buf, g_dirty_snap, sizeof(g_dirty_buf)) == 0);
    }

    /* 1E. Catalytic multi-lane prefix fold (`zc_cat_prefix_fold_dirty`) */
    {
        TestRng rng = { 0xFEEDFACECAFE0001ULL };
        for (size_t i = 0u; i < CAT_FOLD_N; ++i) {
            g_fold_input[i] = rng_next_u64(&rng);
        }
        const size_t lane_counts[] = { 1u, 7u, 64u, 512u };
        const size_t lens[] = { 0u, 1u, 13u, CAT_FOLD_N };
        for (size_t li = 0u; li < sizeof(lane_counts) / sizeof(lane_counts[0]); ++li) {
            size_t n_lanes = lane_counts[li];
            for (size_t ni = 0u; ni < sizeof(lens) / sizeof(lens[0]); ++ni) {
                size_t len = lens[ni];
                uint64_t got = 0u;
                assert(zc_cat_prefix_fold_dirty(&cat, n_lanes, g_fold_input, len, &got));
                assert(memcmp(g_dirty_buf, g_dirty_snap, sizeof(g_dirty_buf)) == 0);

                memset(g_fold_ref_lanes, 0, n_lanes * sizeof(uint64_t));
                uint64_t ref = 0u;
                for (size_t i = 0u; i < len; ++i) {
                    size_t lane = i % n_lanes;
                    g_fold_ref_lanes[lane] += g_fold_input[i];
                    ref += g_fold_ref_lanes[lane];
                }
                assert(got == ref);
            }
        }
    }

    printf("[PASS] Test 1 — Pillar 1 Catalytic Memory (borrow_dirty, GF(256) DAG N=4096, "
           "Prefix Fold 512 lanes, 100%% memcmp==0 restoration)\n");
}

/* ============================================================================
 * TEST 2 — Pillar 2: Execute-Without-Decompressing Succinct LOUDS Tree
 * ============================================================================ */

static void build_reference_tree_from_degrees(const uint32_t *deg, size_t n_nodes) {
    g_louds_ref_parent[0] = ZC_LOUDS_NONE;
    uint32_t next_child_id = 1u;
    for (size_t u = 0u; u < n_nodes; ++u) {
        if (deg[u] == 0u) {
            g_louds_ref_first_child[u] = ZC_LOUDS_NONE;
        } else {
            g_louds_ref_first_child[u] = (int32_t)next_child_id;
            for (uint32_t c = 0u; c < deg[u]; ++c) {
                g_louds_ref_parent[next_child_id] = (int32_t)u;
                next_child_id += 1u;
            }
        }
    }
    assert(next_child_id == (uint32_t)n_nodes);
}

static void verify_louds_exact(const uint32_t *deg, size_t n_nodes, const char *label) {
    build_reference_tree_from_degrees(deg, n_nodes);
    ZcLoudsTree tree;
    assert(zc_louds_build_from_degrees(&tree, deg, n_nodes,
                                       g_louds_bits, g_louds_sb, g_louds_blk));

    /* Verify rank1 / select1 / select0 identities at sampled & boundary positions */
    size_t step = (n_nodes > 5000u) ? (n_nodes / 2000u) : 1u;
    for (size_t k = 0u; k < n_nodes; k += step) {
        size_t p1 = zc_louds_select1(&tree, k);
        assert(p1 < tree.n_bits);
        assert(zc_louds_bit_get(&tree, p1));
        assert(zc_louds_rank1(&tree, p1) == k);

        size_t p0 = zc_louds_select0(&tree, k);
        assert(p0 < tree.n_bits);
        assert(!zc_louds_bit_get(&tree, p0));
        assert(p0 - zc_louds_rank1(&tree, p0) == k);
    }
    /* Last zero is always at bit 2*n_nodes */
    assert(zc_louds_select0(&tree, n_nodes) == 2u * n_nodes);
    assert(zc_louds_rank1(&tree, tree.n_bits) == n_nodes);

    /* Exhaustively check degree, first_child, and parent for EVERY node 0..n_nodes-1 */
    for (size_t u = 0u; u < n_nodes; ++u) {
        assert(zc_louds_degree(&tree, (uint32_t)u) == deg[u]);
        assert(zc_louds_first_child(&tree, (uint32_t)u) == g_louds_ref_first_child[u]);
        assert(zc_louds_parent(&tree, (uint32_t)u) == g_louds_ref_parent[u]);
    }
    (void)label;
}

static void gen_random_louds_degrees(uint32_t *deg, size_t n_nodes, uint64_t seed) {
    TestRng rng = { seed };
    memset(deg, 0, n_nodes * sizeof(uint32_t));
    size_t remaining = n_nodes - 1u;
    size_t allocated = 1u; /* root is already discovered */
    for (size_t u = 0u; u < n_nodes; ++u) {
        if (remaining == 0u) {
            deg[u] = 0u;
            continue;
        }
        /* Must keep at least 1 child if u is the last currently discovered node */
        size_t min_d = (allocated == u + 1u) ? 1u : 0u;
        size_t max_d = (remaining < 7u) ? remaining : 7u;
        size_t span = (max_d >= min_d) ? (max_d - min_d + 1u) : 1u;
        uint32_t d = (uint32_t)(min_d + (size_t)(rng_next_u64(&rng) % span));
        deg[u] = d;
        remaining -= (size_t)d;
        allocated += (size_t)d;
    }
    /* If any remaining children, attach them to the last node? No, BFS puts children after u.
     * In fact if remaining > 0 at u == n_nodes - 1 that would violate tree; ensure it never happens:
     * whenever we're at the last node with remaining > 0, actually just distribute remaining to u=0
     * or finish early. Better: assign remaining to last internal node by adjusting loop! */
    if (remaining > 0u) {
        /* Attach any leftover children to root (BFS order invariant always holds since u=0 is first). */
        deg[0] += (uint32_t)remaining;
    }
}

static void test_pillar2_louds(void) {
    /* 2A. Single node */
    g_louds_deg[0] = 0u;
    verify_louds_exact(g_louds_deg, 1u, "single");

    /* 2B. Hand-crafted 4-node tree: [2, 1, 0, 0] */
    g_louds_deg[0] = 2u; g_louds_deg[1] = 1u; g_louds_deg[2] = 0u; g_louds_deg[3] = 0u;
    verify_louds_exact(g_louds_deg, 4u, "small4");

    /* 2C. Deep chain N = 100,000 (depth 99,999!) */
    for (size_t i = 0u; i + 1u < LOUDS_MAX_N; ++i) { g_louds_deg[i] = 1u; }
    g_louds_deg[LOUDS_MAX_N - 1u] = 0u;
    verify_louds_exact(g_louds_deg, LOUDS_MAX_N, "chain100k");

    /* 2D. Wide star N = 100,000 */
    g_louds_deg[0] = LOUDS_MAX_N - 1u;
    memset(g_louds_deg + 1u, 0, (LOUDS_MAX_N - 1u) * sizeof(uint32_t));
    verify_louds_exact(g_louds_deg, LOUDS_MAX_N, "star100k");

    /* 2E. Random general tree N = 100,000 */
    gen_random_louds_degrees(g_louds_deg, LOUDS_MAX_N, 0x0102030405060708ULL);
    verify_louds_exact(g_louds_deg, LOUDS_MAX_N, "random100k");

    /* 2F. Invalid degree sequences rejected */
    {
        ZcLoudsTree bad;
        uint32_t bad1[3] = { 0u, 1u, 1u }; /* frontier starves at node 0 */
        uint32_t bad2[3] = { 1u, 0u, 0u }; /* sum != n - 1 */
        assert(!zc_louds_build_from_degrees(&bad, bad1, 3u, g_louds_bits, g_louds_sb, g_louds_blk));
        assert(!zc_louds_build_from_degrees(&bad, bad2, 3u, g_louds_bits, g_louds_sb, g_louds_blk));
    }

    /* Check space footprint for N = 100,000 */
    ZcLoudsTree t100k;
    assert(zc_louds_build_from_degrees(&t100k, g_louds_deg, LOUDS_MAX_N,
                                       g_louds_bits, g_louds_sb, g_louds_blk));
    size_t louds_bytes = zc_louds_bytes_used(&t100k);
    size_t ptr_tree_bytes = (size_t)LOUDS_MAX_N * 32u;
    double bits_per_node = ((double)louds_bytes * 8.0) / (double)LOUDS_MAX_N;
    double ratio = (double)ptr_tree_bytes / (double)louds_bytes;
    assert(bits_per_node < 2.5);
    assert(ratio > 105.0);

    printf("[PASS] Test 2 — Pillar 2 Succinct LOUDS Tree (N=100k chain/star/random 100%% exact: "
           "%zu B = %.3f bits/node, %.2fx smaller than 32B/node)\n",
           louds_bytes, bits_per_node, ratio);
}

/* ============================================================================
 * TEST 3 — Pillar 3: Adaptive Block Frame-of-Reference (`ZcFor64Array`)
 * ============================================================================ */

static void test_pillar3_for64(void) {
    /* 3A. Edge cases: empty, single, constant (width=0), full 32-bit, partial tails */
    {
        ZcFor64Array arr;
        assert(zc_for64_build(&arr, NULL, 0u, g_for_meta, g_for_stream,
                              sizeof(g_for_stream) / sizeof(g_for_stream[0])));
        assert(arr.len == 0u && arr.used_words == 0u);

        uint32_t const_vals[70];
        for (size_t i = 0u; i < 70u; ++i) { const_vals[i] = 424242u; }
        assert(zc_for64_build(&arr, const_vals, 70u, g_for_meta, g_for_stream,
                              sizeof(g_for_stream) / sizeof(g_for_stream[0])));
        assert(arr.used_words == 0u);
        assert(zc_for64_meta_bit_width(arr.blocks[0]) == 0u);
        for (size_t i = 0u; i < 70u; ++i) {
            assert(zc_for64_get(&arr, i) == 424242u);
        }

        uint32_t extremes[65];
        for (size_t i = 0u; i < 65u; ++i) {
            extremes[i] = ((i & 1u) == 0u) ? 0u : 0xFFFFFFFFu;
        }
        extremes[64] = 0x12345678u;
        assert(zc_for64_build(&arr, extremes, 65u, g_for_meta, g_for_stream,
                              sizeof(g_for_stream) / sizeof(g_for_stream[0])));
        assert(zc_for64_meta_bit_width(arr.blocks[0]) == 32u);
        assert(zc_for64_meta_bit_width(arr.blocks[1]) == 0u);
        for (size_t i = 0u; i < 65u; ++i) {
            assert(zc_for64_get(&arr, i) == extremes[i]);
        }
    }

    /* 3B. Skewed 65,536-element entity array: spatially clustered 0..255 + rare 100,000 bosses */
    {
        TestRng rng = { 0xAABBCCDDEEFF0011ULL };
        size_t n_blocks = zc_for64_block_count(FOR64_N);
        for (size_t b = 0u; b < n_blocks; ++b) {
            /* Each 64-entity chunk has a local base_min in 0..240 and spread 0..15 (4 bits). */
            uint32_t base = (uint32_t)(rng_next_u64(&rng) % 241u);
            uint32_t spread = ((b & 1u) == 0u) ? 8u : 16u; /* 3 bits or 4 bits */
            for (size_t j = 0u; j < 64u; ++j) {
                g_for_raw[b * 64u + j] = base + (uint32_t)(rng_next_u64(&rng) % spread);
            }
        }
        /* Inject 16 rare 100,000 boss outliers (one every 64 blocks) */
        size_t boss_count = 0u;
        for (size_t b = 31u; b < n_blocks; b += 64u) {
            g_for_raw[b * 64u + 17u] = 100000u;
            boss_count += 1u;
        }

        ZcFor64Array arr;
        assert(zc_for64_build(&arr, g_for_raw, FOR64_N, g_for_meta, g_for_stream,
                              sizeof(g_for_stream) / sizeof(g_for_stream[0])));

        /* Verify outlier isolation: ONLY the 16 boss blocks widened to 17 bits! */
        size_t wide_blocks = 0u;
        size_t narrow_blocks = 0u;
        for (size_t b = 0u; b < n_blocks; ++b) {
            uint8_t w = zc_for64_meta_bit_width(arr.blocks[b]);
            if (w > 4u) {
                assert(w == 17u);
                wide_blocks += 1u;
            } else {
                narrow_blocks += 1u;
            }
        }
        assert(wide_blocks == boss_count);
        assert(narrow_blocks == n_blocks - boss_count);

        /* Verify 100% bit-exact O(1) random read for ALL 65,536 elements */
        for (size_t i = 0u; i < FOR64_N; ++i) {
            assert(zc_for64_get(&arr, i) == g_for_raw[i]);
        }

        size_t raw_bytes = (size_t)FOR64_N * sizeof(uint32_t);
        size_t comp_bytes = zc_for64_bytes_used(&arr);
        double ratio = (double)raw_bytes / (double)comp_bytes;
        assert(ratio >= 5.5 && ratio <= 8.5);

        printf("[PASS] Test 3 — Pillar 3 Adaptive ZcFor64Array (N=65536, %zu boss outliers isolated: "
               "%zu B vs %zu B = %.2fx smaller, 100%% bit-exact)\n",
               boss_count, comp_bytes, raw_bytes, ratio);
    }
}

/* ============================================================================
 * TEST 4 — Pillar 4: BitBuffer (1..63b), q8.4/q12.4, Entity5, Bipolar, Schorr-Waite
 * ============================================================================ */

static int64_t ref_tree_sum_iterative_stack(
    const int32_t *left,
    const int32_t *right,
    const int64_t *val,
    int32_t root)
{
    if (root == ZC_SW_NONE) {
        return 0;
    }
    size_t sp = 0u;
    g_sw_ref_stack[sp++] = root;
    uint64_t sum = 0u;
    while (sp > 0u) {
        int32_t u = g_sw_ref_stack[--sp];
        sum += (uint64_t)val[u];
        if (right[u] != ZC_SW_NONE) {
            g_sw_ref_stack[sp++] = right[u];
        }
        if (left[u] != ZC_SW_NONE) {
            g_sw_ref_stack[sp++] = left[u];
        }
    }
    return (int64_t)sum;
}

static void verify_schorr_waite_case(size_t n, int32_t root) {
    memcpy(g_sw_left_orig, g_sw_left, n * sizeof(int32_t));
    memcpy(g_sw_right_orig, g_sw_right, n * sizeof(int32_t));
    memset(g_sw_tag, 0, n);
    memset(g_sw_tag_zero, 0, n);

    int64_t expected = ref_tree_sum_iterative_stack(g_sw_left, g_sw_right, g_sw_val, root);
    int64_t got = zc_schorr_waite_tree_sum(g_sw_left, g_sw_right, g_sw_val, g_sw_tag, n, root);
    assert(got == expected);
    assert(memcmp(g_sw_left, g_sw_left_orig, n * sizeof(int32_t)) == 0);
    assert(memcmp(g_sw_right, g_sw_right_orig, n * sizeof(int32_t)) == 0);
    assert(memcmp(g_sw_tag, g_sw_tag_zero, n) == 0);
}

static void test_pillar4_all(void) {
    TestRng rng = { 0x55AA55AA12349876ULL };

    /* 4A. Arbitrary 1..63-bit unaligned BitBuffer */
    {
        uint8_t buf[32];
        for (uint32_t w = 1u; w <= 63u; ++w) {
            uint64_t mask = (1ULL << w) - 1ULL;
            for (size_t bit_off = 0u; bit_off < 16u; ++bit_off) {
                /* Fill with sentinel pattern 0xA5 so we catch any corruption outside [bit_off, bit_off+w) */
                memset(buf, 0xA5, sizeof(buf));
                uint64_t val = rng_next_u64(&rng) & mask;
                uint64_t before_lo = (bit_off > 0u)
                    ? zc_bitbuf_get_u64(buf, sizeof(buf), 0u, (uint32_t)bit_off) : 0u;
                uint64_t before_hi = zc_bitbuf_get_u64(buf, sizeof(buf), bit_off + w, 17u);

                assert(zc_bitbuf_set_u64(buf, sizeof(buf), bit_off, w, val));
                assert(zc_bitbuf_get_u64(buf, sizeof(buf), bit_off, w) == val);
                if (bit_off > 0u) {
                    assert(zc_bitbuf_get_u64(buf, sizeof(buf), 0u, (uint32_t)bit_off) == before_lo);
                }
                assert(zc_bitbuf_get_u64(buf, sizeof(buf), bit_off + w, 17u) == before_hi);
            }
        }
        /* Reject invalid widths & OOB */
        assert(!zc_bitbuf_set_u64(buf, sizeof(buf), 0u, 0u, 1u));
        assert(!zc_bitbuf_set_u64(buf, sizeof(buf), 0u, 64u, 1u));
        assert(!zc_bitbuf_set_u64(buf, 4u, 25u, 8u, 0xFFu));
    }

    /* 4B. Fixed-point q8.4 / q12.4 & 5-byte ZcPackedEntity5 */
    {
        ZcQ8_4 a = zc_q8_4_from_parts(12u, 8u);  /* 12.5 */
        ZcQ8_4 b = zc_q8_4_from_parts(3u, 4u);   /* 3.25 */
        ZcQ8_4 s = zc_q8_4_add(a, b);            /* 15.75 */
        assert(zc_q8_4_int_part(s) == 15u && zc_q8_4_frac_part(s) == 12u);
        ZcQ8_4 p = zc_q8_4_mul(a, b);            /* 40.625 = 40 + 10/16 */
        assert(zc_q8_4_int_part(p) == 40u && zc_q8_4_frac_part(p) == 10u);
        ZcQ8_4 sat = zc_q8_4_add(zc_q8_4_from_parts(200u, 0u), zc_q8_4_from_parts(100u, 0u));
        assert(sat.raw == ZC_Q8_4_MAX);
        assert(zc_q8_4_sub(b, a).raw == 0u);

        ZcQ12_4 q1 = zc_q12_4_from_parts(1000u, 8u); /* 1000.5 */
        ZcQ12_4 q2 = zc_q12_4_from_parts(2u, 0u);    /* 2.0 */
        assert(zc_q12_4_mul(q1, q2).raw == zc_q12_4_from_parts(2001u, 0u).raw);

        /* 5-byte Nintendo ZcPackedEntity5 roundtrip */
        assert(sizeof(ZcPackedEntity5) == 5u);
        assert(sizeof(UnpackedEntity16) == 16u);
        for (size_t i = 0u; i < 4096u; ++i) {
            uint64_t r = rng_next_u64(&rng);
            ZcEntityFields in;
            in.alive = (uint8_t)(r & 1u);
            in.team  = (uint8_t)((r >> 1u) & 3u);
            in.hp    = (uint16_t)((r >> 3u) & 0x3FFu);
            in.state = (uint8_t)((r >> 13u) & 7u);
            in.x     = zc_q8_4_from_raw((uint16_t)((r >> 16u) & 0xFFFu));
            in.y     = zc_q8_4_from_raw((uint16_t)((r >> 28u) & 0xFFFu));
            ZcPackedEntity5 packed = zc_entity5_pack(in);
            ZcEntityFields out = zc_entity5_unpack(packed);
            assert(out.alive == in.alive);
            assert(out.team  == in.team);
            assert(out.hp    == in.hp);
            assert(out.state == in.state);
            assert(out.x.raw == in.x.raw);
            assert(out.y.raw == in.y.raw);
        }
    }

    /* 4C. Bipolar Opposing Arena (`ZcBipolarArena`) */
    {
        ZcBipolarArena arena;
        assert(zc_bipolar_init(&arena, g_bipolar_mem, sizeof(g_bipolar_mem)));
        assert(zc_bipolar_free_bytes(&arena) == sizeof(g_bipolar_mem));

        uint8_t *l1 = zc_bipolar_alloc_left(&arena, 1000u, 8u);
        uint8_t *r1 = zc_bipolar_alloc_right(&arena, 2000u, 16u);
        uint8_t *l2 = zc_bipolar_alloc_left(&arena, 30000u, 64u);
        uint8_t *r2 = zc_bipolar_alloc_right(&arena, 30000u, 64u);
        assert(l1 != NULL && r1 != NULL && l2 != NULL && r2 != NULL);
        /* Strictly disjoint */
        assert(arena.left_used + arena.right_used <= arena.cap);
        assert((size_t)(l2 - g_bipolar_mem) + 30000u <= (size_t)(r2 - g_bipolar_mem));
        memset(l2, 0x11, 30000u);
        memset(r2, 0x22, 30000u);
        /* Collision rejected */
        assert(zc_bipolar_alloc_left(&arena, 4000u, 8u) == NULL);
        assert(zc_bipolar_alloc_right(&arena, 4000u, 8u) == NULL);
        /* Independent side reset preserves opposite side! */
        zc_bipolar_reset_right(&arena);
        for (size_t i = 0u; i < 30000u; ++i) {
            assert(l2[i] == 0x11u);
        }
        uint8_t *r3 = zc_bipolar_alloc_right(&arena, 32000u, 8u);
        assert(r3 != NULL);
        zc_bipolar_reset_all(&arena);
        assert(zc_bipolar_free_bytes(&arena) == sizeof(g_bipolar_mem));
    }

    /* 4D. Zero-Stack O(1) Schorr-Waite Binary Tree Traversal (depth up to 100,000!) */
    {
        for (size_t i = 0u; i < SW_MAX_N; ++i) {
            g_sw_val[i] = (int64_t)((int64_t)(rng_next_u64(&rng) & 0xFFFFu) - 32768);
        }

        /* Case 1: Left-skewed chain of depth 100,000 */
        for (size_t i = 0u; i < SW_MAX_N; ++i) {
            g_sw_left[i] = (i + 1u < SW_MAX_N) ? (int32_t)(i + 1u) : ZC_SW_NONE;
            g_sw_right[i] = ZC_SW_NONE;
        }
        verify_schorr_waite_case(SW_MAX_N, 0);

        /* Case 2: Right-skewed chain of depth 100,000 */
        for (size_t i = 0u; i < SW_MAX_N; ++i) {
            g_sw_left[i] = ZC_SW_NONE;
            g_sw_right[i] = (i + 1u < SW_MAX_N) ? (int32_t)(i + 1u) : ZC_SW_NONE;
        }
        verify_schorr_waite_case(SW_MAX_N, 0);

        /* Case 3: Zig-zag chain of depth 100,000 */
        for (size_t i = 0u; i < SW_MAX_N; ++i) {
            int32_t nxt = (i + 1u < SW_MAX_N) ? (int32_t)(i + 1u) : ZC_SW_NONE;
            g_sw_left[i]  = ((i & 1u) == 0u) ? nxt : ZC_SW_NONE;
            g_sw_right[i] = ((i & 1u) != 0u) ? nxt : ZC_SW_NONE;
        }
        verify_schorr_waite_case(SW_MAX_N, 0);

        /* Case 4: Random binary tree of 100,000 nodes */
        for (size_t i = 0u; i < SW_MAX_N; ++i) {
            g_sw_left[i] = ZC_SW_NONE;
            g_sw_right[i] = ZC_SW_NONE;
        }
        size_t frontier_head = 0u;
        size_t next_id = 1u;
        while (next_id < SW_MAX_N) {
            size_t p = frontier_head++;
            uint64_t r = rng_next_u64(&rng);
            if ((r & 1u) != 0u || next_id == frontier_head) {
                g_sw_left[p] = (int32_t)next_id++;
            }
            if (next_id < SW_MAX_N && (((r >> 1u) & 1u) != 0u || next_id == frontier_head)) {
                g_sw_right[p] = (int32_t)next_id++;
            }
        }
        verify_schorr_waite_case(SW_MAX_N, 0);
    }

    printf("[PASS] Test 4 — Pillar 4 BitBuffer(1..63b), q8.4/q12.4, Entity5(5B vs 16B = 3.2x), "
           "BipolarArena, Schorr-Waite(depth=100k, 0 stack, 100%% restored)\n");
}

/* ============================================================================
 * BENCHMARKS — Real ARM64 / x86-64 Footprints & Latencies
 * ============================================================================ */

static void run_benchmarks(void) {
#ifdef ZC_UMEM_FAST_SAN
    const uint64_t louds_iters = 50000ULL;
    const uint64_t for64_iters = 100000ULL;
    const uint64_t ent5_iters  = 100000ULL;
    const uint64_t cat_iters   = 10ULL;
    const uint64_t sw_iters    = 2ULL;
#else
    const uint64_t louds_iters = 2000000ULL;
    const uint64_t for64_iters = 10000000ULL;
    const uint64_t ent5_iters  = 10000000ULL;
    const uint64_t cat_iters   = 200ULL;
    const uint64_t sw_iters    = 20ULL;
#endif
    uint64_t acc = 0ULL;

    /* 1. Catalytic GF(256) DAG Reachability (N=4096, E=24k, 0 clean bytes!) */
    {
        fill_dirty(g_dirty_buf, sizeof(g_dirty_buf), 0x1122334455667788ULL);
        memcpy(g_dirty_snap, g_dirty_buf, sizeof(g_dirty_buf));
        ZcCatalyticBorrow cat = zc_cat_borrow_dirty(g_dirty_buf, sizeof(g_dirty_buf));
        TestRng rng = { 0x9988776655443322ULL };
        size_t n_edges = 0u;
        for (uint32_t v = 1u; v < CAT_DAG_N && n_edges < CAT_DAG_E; ++v) {
            uint32_t indeg = (uint32_t)(1u + (rng_next_u64(&rng) % 6u));
            for (uint32_t k = 0u; k < indeg && n_edges < CAT_DAG_E; ++k) {
                uint32_t span = (v < 64u) ? v : 64u;
                g_dag_src[n_edges] = v - 1u - (uint32_t)(rng_next_u64(&rng) % span);
                g_dag_dst[n_edges] = v;
                g_dag_w[n_edges] = (uint8_t)(1u + (rng_next_u64(&rng) % 255u));
                n_edges += 1u;
            }
        }
        double t0 = now_sec();
        for (uint64_t it = 0u; it < cat_iters; ++it) {
            uint8_t out = 0u;
            bool ok = zc_cat_dag_reach_gf256(&cat, CAT_DAG_N, g_dag_src, g_dag_dst, g_dag_w,
                                             n_edges, 0u, CAT_DAG_N - 1u, &out);
            assert(ok);
            acc += out;
        }
        double dt = now_sec() - t0;
        assert(memcmp(g_dirty_buf, g_dirty_snap, sizeof(g_dirty_buf)) == 0);
        double us_per_dag = (dt * 1e6) / (double)cat_iters;
        printf("BENCH|Catalytic DAG GF(256)|0 B clean (4096 B dirty)|%.1f us/DAG|"
               "N=4096 E=%zu, 100%% memcmp==0\n", us_per_dag, n_edges);
    }

    /* 2. Succinct LOUDS Tree (N=100,000) rank1 + first_child + parent */
    {
        gen_random_louds_degrees(g_louds_deg, LOUDS_MAX_N, 0x0102030405060708ULL);
        ZcLoudsTree tree;
        assert(zc_louds_build_from_degrees(&tree, g_louds_deg, LOUDS_MAX_N,
                                           g_louds_bits, g_louds_sb, g_louds_blk));
        size_t bytes = zc_louds_bytes_used(&tree);
        double ratio = (double)((size_t)LOUDS_MAX_N * 32u) / (double)bytes;
        double bpn = ((double)bytes * 8.0) / (double)LOUDS_MAX_N;

        /* rank1 benchmark */
        double t0 = now_sec();
        size_t pos = 17u;
        for (uint64_t i = 0u; i < louds_iters; ++i) {
            acc += (uint64_t)zc_louds_rank1(&tree, pos);
            pos += 997u;
            if (pos >= tree.n_bits) { pos -= tree.n_bits; }
        }
        double dt_rank = now_sec() - t0;
        printf("BENCH|LOUDS rank1 (N=100k)|%zu B (%.2fx, %.2f b/n)|%.2f ns/op|"
               "vs 3.2 MB pointer tree\n",
               bytes, ratio, bpn, (dt_rank * 1e9) / (double)louds_iters);

        /* first_child + parent navigate benchmark */
        t0 = now_sec();
        uint32_t u = 1u;
        for (uint64_t i = 0u; i < louds_iters; ++i) {
            int32_t fc = zc_louds_first_child(&tree, u);
            int32_t p  = zc_louds_parent(&tree, u);
            acc += (uint64_t)(uint32_t)(fc ^ p);
            u += 997u;
            if (u >= LOUDS_MAX_N) { u -= (LOUDS_MAX_N - 1u); }
        }
        double dt_nav = now_sec() - t0;
        printf("BENCH|LOUDS first_child+parent|%zu B (%.2fx, %.2f b/n)|%.2f ns/pair|"
               "0-decompress direct nav\n",
               bytes, ratio, bpn, (dt_nav * 1e9) / (double)louds_iters);
    }

    /* 3. Adaptive ZcFor64Array (N=65,536 skewed + 16 boss outliers) random read */
    {
        TestRng rng = { 0xAABBCCDDEEFF0011ULL };
        size_t n_blocks = zc_for64_block_count(FOR64_N);
        for (size_t b = 0u; b < n_blocks; ++b) {
            uint32_t base = (uint32_t)(rng_next_u64(&rng) % 241u);
            uint32_t spread = ((b & 1u) == 0u) ? 8u : 16u;
            for (size_t j = 0u; j < 64u; ++j) {
                g_for_raw[b * 64u + j] = base + (uint32_t)(rng_next_u64(&rng) % spread);
            }
        }
        for (size_t b = 31u; b < n_blocks; b += 64u) {
            g_for_raw[b * 64u + 17u] = 100000u;
        }
        ZcFor64Array arr;
        assert(zc_for64_build(&arr, g_for_raw, FOR64_N, g_for_meta, g_for_stream,
                              sizeof(g_for_stream) / sizeof(g_for_stream[0])));
        size_t comp_b = zc_for64_bytes_used(&arr);
        double ratio = (double)((size_t)FOR64_N * sizeof(uint32_t)) / (double)comp_b;

        double t0 = now_sec();
        size_t idx = 3u;
        for (uint64_t i = 0u; i < for64_iters; ++i) {
            acc += (uint64_t)zc_for64_get(&arr, idx);
            idx = (idx + 7919u) & (FOR64_N - 1u);
        }
        double dt = now_sec() - t0;
        printf("BENCH|ZcFor64Array get (65k)|%zu B (%.2fx vs 256 KiB)|%.2f ns/read|"
               "O(1) random read, 0 decompress\n",
               comp_b, ratio, (dt * 1e9) / (double)for64_iters);
    }

    /* 4. 5-Byte ZcPackedEntity5 pack + unpack */
    {
        ZcEntityFields f;
        f.alive = 1u; f.team = 2u; f.hp = 777u; f.state = 5u;
        f.x = zc_q8_4_from_parts(120u, 11u);
        f.y = zc_q8_4_from_parts(85u, 4u);
        double t0 = now_sec();
        for (uint64_t i = 0u; i < ent5_iters; ++i) {
            f.hp = (uint16_t)((f.hp + 1u) & 0x3FFu);
            ZcPackedEntity5 e = zc_entity5_pack(f);
            ZcEntityFields u = zc_entity5_unpack(e);
            acc += u.hp + u.x.raw + u.y.raw;
        }
        double dt = now_sec() - t0;
        printf("BENCH|ZcPackedEntity5 pack+unp|5 B/ent (3.20x vs 16 B)|%.2f ns/op|"
               "u1+u2+u10+u3+q8.4x2 = 40b\n", (dt * 1e9) / (double)ent5_iters);
    }

    /* 5. Zero-Stack O(1) Schorr-Waite Tree Traversal (depth=100,000!) */
    {
        for (size_t i = 0u; i < SW_MAX_N; ++i) {
            g_sw_left[i] = (i + 1u < SW_MAX_N) ? (int32_t)(i + 1u) : ZC_SW_NONE;
            g_sw_right[i] = ZC_SW_NONE;
            g_sw_val[i] = (int64_t)(i & 1023u);
            g_sw_tag[i] = 0u;
        }
        double t0 = now_sec();
        for (uint64_t it = 0u; it < sw_iters; ++it) {
            acc += (uint64_t)zc_schorr_waite_tree_sum(g_sw_left, g_sw_right, g_sw_val,
                                                      g_sw_tag, SW_MAX_N, 0);
        }
        double dt = now_sec() - t0;
        double ns_per_node = (dt * 1e9) / ((double)sw_iters * (double)SW_MAX_N);
        printf("BENCH|Schorr-Waite (depth 100k)|0 B stack (O(1) regs)|%.2f ns/node|"
               "100k depth, 100%% links restored\n", ns_per_node);
    }

    g_bench_sink = acc;
}

/* ============================================================================
 * WAVE 2 TESTS & BENCHMARKS (Pillars 5, 6, 7):
 *   - PGM-Index (PVLDB 2020) exact integer Q32.32 PLA index
 *   - FlatTape contiguous O(1) open <-> close jump array
 *   - 1-Lipschitz Continuous Proxy SDF (Galin 2025)
 * ============================================================================ */

#define PGM_TEST_N      65536u
#define PGM_MAX_SEGS    8192u
#define TAPE_MAX_NODES  8192u
#define TAPE_MAX_DEPTH  256u

static uint64_t       g_pgm_keys[PGM_TEST_N];
static ZcPgmSegment   g_pgm_segs[PGM_MAX_SEGS];
static ZcFlatTapeNode g_tape_nodes[TAPE_MAX_NODES];
static uint32_t       g_tape_stack[TAPE_MAX_DEPTH];

static size_t ref_lower_bound_u64(const uint64_t *arr, size_t n, uint64_t key) {
    size_t lo = 0u;
    size_t hi = n;
    while (lo < hi) {
        size_t mid = lo + ((hi - lo) >> 1u);
        if (arr[mid] < key) {
            lo = mid + 1u;
        } else {
            hi = mid;
        }
    }
    return lo;
}

static void test_wave2_pgm_index(void) {
    TestRng rng = { 0xCAFE1234ABCD5678ULL };

    /* 1. Reject unsorted input */
    {
        uint64_t bad[3] = { 10ULL, 5ULL, 20ULL };
        ZcPgmIndex bad_idx = zc_pgm_empty();
        assert(!zc_pgm_build(&bad_idx, bad, 3u, 4u, g_pgm_segs, PGM_MAX_SEGS));
    }

    /* 2. Build non-linear clustered 65,536-key sorted array with wide 40-bit gaps */
    uint64_t cur = 1000ULL;
    for (size_t i = 0u; i < PGM_TEST_N; ++i) {
        uint64_t step = 1ULL + (rng_next_u64(&rng) % 17ULL);
        if ((i & 1023u) == 0u) {
            step += (1ULL << 20u); /* non-linear regime jump */
        }
        if ((i & 8191u) == 4096u) {
            step += (1ULL << 34u); /* huge 34-bit gap testing overflow-free mul_shr32 */
        }
        cur += step;
        g_pgm_keys[i] = cur;
    }

    const uint32_t eps_vals[2] = { 16u, 64u };
    for (size_t ei = 0u; ei < 2u; ++ei) {
        uint32_t eps = eps_vals[ei];
        ZcPgmIndex idx = zc_pgm_empty();
        assert(zc_pgm_build(&idx, g_pgm_keys, PGM_TEST_N, eps, g_pgm_segs, PGM_MAX_SEGS));
        assert(idx.num_segments > 0u && idx.num_segments < 4096u);

        /* Exhaustive exact [pos - eps, pos + eps] window containment over ALL 65,536 keys! */
        for (size_t i = 0u; i < PGM_TEST_N; ++i) {
            size_t w_lo = 0u, w_hi = 0u, pos = 0u;
            assert(zc_pgm_query(&idx, g_pgm_keys[i], &w_lo, &w_hi, &pos));
            assert(i >= w_lo && i <= w_hi);
            assert(w_hi - w_lo <= ((size_t)2u * (size_t)eps));
            assert(zc_pgm_lower_bound(&idx, g_pgm_keys, g_pgm_keys[i]) == i);
        }

        /* Absent keys + extreme boundary queries (0, key0-1, key_last+1, UINT64_MAX) */
        assert(zc_pgm_lower_bound(&idx, g_pgm_keys, 0ULL) == 0u);
        assert(zc_pgm_lower_bound(&idx, g_pgm_keys, g_pgm_keys[0] - 1ULL) == 0u);
        assert(zc_pgm_lower_bound(&idx, g_pgm_keys, g_pgm_keys[PGM_TEST_N - 1u] + 1ULL) == PGM_TEST_N);
        assert(zc_pgm_lower_bound(&idx, g_pgm_keys, UINT64_MAX) == PGM_TEST_N);
        for (size_t q = 0u; q < 4096u; ++q) {
            size_t ref_i = (size_t)(rng_next_u64(&rng) % (PGM_TEST_N - 1u));
            uint64_t mid_k = g_pgm_keys[ref_i] + ((g_pgm_keys[ref_i + 1u] - g_pgm_keys[ref_i]) >> 1u);
            assert(zc_pgm_lower_bound(&idx, g_pgm_keys, mid_k) ==
                   ref_lower_bound_u64(g_pgm_keys, PGM_TEST_N, mid_k));
        }

        if (eps == 32u || eps == 16u) {
#ifdef ZC_UMEM_FAST_SAN
            const uint64_t q_iters = 20000ULL;
#else
            const uint64_t q_iters = 500000ULL;
#endif
            uint64_t q_acc = 0ULL;
            double t0 = now_sec();
            for (uint64_t qi = 0u; qi < q_iters; ++qi) {
                uint64_t k = g_pgm_keys[(qi * 7919ULL) & (PGM_TEST_N - 1u)];
                q_acc += (uint64_t)zc_pgm_lower_bound(&idx, g_pgm_keys, k);
            }
            double dt_pgm = now_sec() - t0;

            t0 = now_sec();
            for (uint64_t qi = 0u; qi < q_iters; ++qi) {
                uint64_t k = g_pgm_keys[(qi * 7919ULL) & (PGM_TEST_N - 1u)];
                q_acc += (uint64_t)ref_lower_bound_u64(g_pgm_keys, PGM_TEST_N, k);
            }
            double dt_bs = now_sec() - t0;
            g_bench_sink ^= q_acc;
            printf("BENCH_W2|PGM-Index (N=65k, eps=%u)|%zu segs (%zu B)|%.2f ns/q|vs %.2f ns bsearch (0 float, 0 heap)\n",
                   eps, idx.num_segments, idx.num_segments * sizeof(ZcPgmSegment),
                   (dt_pgm * 1e9) / (double)q_iters, (dt_bs * 1e9) / (double)q_iters);
        }
    }

    printf("[PASS] Test 5 (Wave 2) — PGM-Index (PVLDB 2020): 65,536/65,536 exact [pos-eps, pos+eps] + 4096 absent keys\n");
}

static void test_wave2_flattape(void) {
    ZcFlatTape tape;
    assert(zc_flattape_init(&tape, g_tape_nodes, TAPE_MAX_NODES, g_tape_stack, TAPE_MAX_DEPTH));

    /* Build root object containing:
     *   child 0: scalar int64(42)
     *   child 1: huge nested subtree (depth 64 chain + 2048-element array)
     *   child 2: trailing sentinel scalar int64(9999) */
    uint32_t root_open = 0u, scalar0 = 0u, sub_open = 0u, sub_close = 0u, sentinel_idx = 0u, root_close = 0u;
    assert(zc_flattape_open_container(&tape, true, &root_open));
    assert(zc_flattape_push_scalar(&tape, ZC_TAPE_INT64, 0u, 42ULL, &scalar0));

    assert(zc_flattape_open_container(&tape, true, &sub_open));
    /* Nest 64 alternating obj/arr containers */
    for (uint32_t d = 0u; d < 64u; ++d) {
        assert(zc_flattape_open_container(&tape, (d & 1u) == 0u, NULL));
    }
    /* Push 2048 scalars at depth 66 */
    for (uint32_t k = 0u; k < 2048u; ++k) {
        assert(zc_flattape_push_scalar(&tape, ZC_TAPE_INT64, k, (uint64_t)k * 3ULL, NULL));
    }
    /* Mismatched close must fail cleanly without corrupting depth */
    assert(!zc_flattape_close_container(&tape, true, NULL)); /* innermost d=63 is ARR! */
    for (uint32_t d = 64u; d > 0u; --d) {
        assert(zc_flattape_close_container(&tape, ((d - 1u) & 1u) == 0u, NULL));
    }
    assert(zc_flattape_close_container(&tape, true, &sub_close));

    assert(zc_flattape_push_scalar(&tape, ZC_TAPE_INT64, 0u, 9999ULL, &sentinel_idx));
    assert(zc_flattape_close_container(&tape, true, &root_close));

    assert(zc_flattape_is_balanced(&tape));
    assert(tape.nodes[root_open].aux == root_close && tape.nodes[root_close].aux == root_open);
    assert(tape.nodes[sub_open].aux == sub_close && tape.nodes[sub_close].aux == sub_open);

    /* O(1) subtree skip jumps directly over all 2,178 nested nodes straight to sentinel_idx! */
    uint32_t after_scalar = 0u;
    uint32_t after_sub    = 0u;
    uint32_t after_root   = 0u;
    assert(zc_flattape_skip_subtree(&tape, scalar0, &after_scalar));
    assert(after_scalar == sub_open);
    assert(zc_flattape_skip_subtree(&tape, sub_open, &after_sub));
    assert(after_sub == sentinel_idx);
    assert(tape.nodes[after_sub].payload == 9999ULL);
    assert(zc_flattape_skip_subtree(&tape, root_open, &after_root));
    assert(after_root == tape.len);

    printf("[PASS] Test 6 (Wave 2) — FlatTape (%u nodes, depth=66, O(1) skip_subtree %u -> %u, 100%% balanced)\n",
           tape.len, sub_open, after_sub);
}

typedef struct TestCsgCtx {
    uint64_t subtree_evals;
} TestCsgCtx;

/* Cheap 1-Lipschitz bounding sphere V: radius = 2.0 centered at origin. */
static float test_sdf_bounds_sphere(float x, float y, float z, void *ctx) {
    (void)ctx;
    return zc_sdf_sphere(x, y, z, 0.0f, 0.0f, 0.0f, 2.0f);
}

/* Complex 16-sphere CSG union subtree strictly contained inside V (max center+r <= 1.75 <= 2.0). */
static float test_sdf_complex_csg(float x, float y, float z, void *raw_ctx) {
    TestCsgCtx *ctx = (TestCsgCtx *)raw_ctx;
    if (ctx != NULL) {
        ctx->subtree_evals += 1ULL;
    }
    static const float offsets[16][3] = {
        { 0.9f,  0.0f,  0.0f}, {-0.9f,  0.0f,  0.0f}, { 0.0f,  0.9f,  0.0f}, { 0.0f, -0.9f,  0.0f},
        { 0.0f,  0.0f,  0.9f}, { 0.0f,  0.0f, -0.9f}, { 0.6f,  0.6f,  0.6f}, {-0.6f,  0.6f,  0.6f},
        { 0.6f, -0.6f,  0.6f}, {-0.6f, -0.6f,  0.6f}, { 0.6f,  0.6f, -0.6f}, {-0.6f,  0.6f, -0.6f},
        { 0.6f, -0.6f, -0.6f}, {-0.6f, -0.6f, -0.6f}, { 0.3f, -0.4f,  0.5f}, {-0.3f,  0.4f, -0.5f}
    };
    float best = zc_sdf_sphere(x, y, z, offsets[0][0], offsets[0][1], offsets[0][2], 0.55f);
    for (uint32_t i = 1u; i < 16u; ++i) {
        float d = zc_sdf_sphere(x, y, z, offsets[i][0], offsets[i][1], offsets[i][2], 0.55f);
        if (d < best) {
            best = d;
        }
    }
    return best;
}

static void test_wave2_sdf_proxy(void) {
    TestCsgCtx ctx = { 0ULL };
    ZcSdfProxyNode node;
    node.bounds_fn  = test_sdf_bounds_sphere;
    node.proxy_fn   = NULL; /* Use d_V(p) directly as 1-Lipschitz outer proxy */
    node.subtree_fn = test_sdf_complex_csg;
    node.delta      = 0.5f;
    node.ctx        = &ctx;

    /* 1. Points strictly outside d_V >= delta (radius >= 2.5): ZERO subtree evaluations! */
    TestRng rng = { 0x5DF02025AABBCCDDULL };
    for (uint32_t i = 0u; i < 1000u; ++i) {
        float r = 2.6f + (float)(rng_next_u64(&rng) % 1000u) * 0.01f;
        bool evaluated = true;
        float d = zc_sdf_proxy_eval(&node, r, 0.0f, 0.0f, &evaluated);
        assert(!evaluated);
        float expected = r - 2.0f;
        float diff = d - expected;
        if (diff < 0.0f) { diff = -diff; }
        assert(diff < 1e-5f);
    }
    assert(ctx.subtree_evals == 0ULL);

    /* 2. Exact surface & interior match (f_sub <= 0) */
    {
        bool evaluated = false;
        float d_in = zc_sdf_proxy_eval(&node, 0.9f, 0.0f, 0.0f, &evaluated);
        assert(evaluated);
        float d_sub = test_sdf_complex_csg(0.9f, 0.0f, 0.0f, NULL);
        assert(d_in == d_sub);
        assert(d_in < 0.0f);
    }

    /* 3. Global 1-Lipschitz verification: |F(p) - F(q)| <= ||p - q|| across 20,000 random pairs! */
    float max_lip = 0.0f;
    for (uint32_t i = 0u; i < 20000u; ++i) {
        float px = ((float)(rng_next_u64(&rng) & 0xFFFFu) / 65535.0f) * 8.0f - 4.0f;
        float py = ((float)(rng_next_u64(&rng) & 0xFFFFu) / 65535.0f) * 8.0f - 4.0f;
        float pz = ((float)(rng_next_u64(&rng) & 0xFFFFu) / 65535.0f) * 8.0f - 4.0f;
        float qx = ((float)(rng_next_u64(&rng) & 0xFFFFu) / 65535.0f) * 8.0f - 4.0f;
        float qy = ((float)(rng_next_u64(&rng) & 0xFFFFu) / 65535.0f) * 8.0f - 4.0f;
        float qz = ((float)(rng_next_u64(&rng) & 0xFFFFu) / 65535.0f) * 8.0f - 4.0f;
        float dist = zc_sdf_sqrtf((px - qx) * (px - qx) + (py - qy) * (py - qy) + (pz - qz) * (pz - qz));
        if (dist < 1e-4f) {
            continue;
        }
        float fp = zc_sdf_proxy_eval(&node, px, py, pz, NULL);
        float fq = zc_sdf_proxy_eval(&node, qx, qy, qz, NULL);
        float df = fp - fq;
        if (df < 0.0f) { df = -df; }
        float lip = df / dist;
        if (lip > max_lip) { max_lip = lip; }
        assert(df <= dist + 1e-3f);
    }
    assert(max_lip <= 1.001f);

    /* 4. Sphere tracing from (10, 0, 0) along (-1, 0, 0) hits exact CSG surface x = 1.45 */
    {
        ctx.subtree_evals = 0ULL;
        float t = 0.0f;
        uint32_t total_steps = 0u;
        for (uint32_t step = 0u; step < 64u; ++step) {
            float x = 10.0f - t;
            float d = zc_sdf_proxy_eval(&node, x, 0.0f, 0.0f, NULL);
            total_steps += 1u;
            if (d < 1e-4f) {
                break;
            }
            t += d;
        }
        float hit_x = 10.0f - t;
        float err = hit_x - 1.45f;
        if (err < 0.0f) { err = -err; }
        assert(err < 1e-3f);
        assert(ctx.subtree_evals < total_steps); /* Outer step skipped CSG subtree! */

        /* Grazing ray at y = 2.75 passing outside shell: 16 steps with ZERO subtree evals! */
        ctx.subtree_evals = 0ULL;
        for (uint32_t step = 0u; step < 16u; ++step) {
            float x = -8.0f + (float)step;
            float d = zc_sdf_proxy_eval(&node, x, 2.75f, 0.0f, NULL);
            assert(d >= 0.75f - 1e-4f);
        }
        assert(ctx.subtree_evals == 0ULL);
    }

    printf("[PASS] Test 7 (Wave 2) — 1-Lipschitz Continuous Proxy SDF (Galin 2025: 0 outer evals, max_lip=%.4f <= 1.0)\n",
           (double)max_lip);
}

int main(void) {
    test_bitwise_primitives();
    test_pillar1_catalytic();
    test_pillar2_louds();
    test_pillar3_for64();
    test_pillar4_all();
    test_wave2_pgm_index();
    test_wave2_flattape();
    test_wave2_sdf_proxy();
    run_benchmarks();
    printf("[ALL C11 TESTS PASSED] g_bench_sink=%" PRIu64 "\n", (uint64_t)g_bench_sink);
    return 0;
}
