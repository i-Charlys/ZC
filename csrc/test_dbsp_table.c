/*
 * ZC 2.0 — Comprehensive C11 Verification & Benchmark Suite for:
 *   - `csrc/zc_dbsp.h` (Zero-Malloc Algebraic DBSP Engine)
 *   - `csrc/zc_table_state.h` (State-Partitioned SoA Table + First-Class Time)
 *
 * Compiles strictly with:
 *   -std=c11 -O3 -Wall -Wextra -Werror -Wpedantic -UNDEBUG
 *   -std=c11 -O1 -g -fsanitize=undefined,address -fno-sanitize-recover=all -Wall -Wextra -Werror -Wpedantic -UNDEBUG
 *
 * ZERO malloc/calloc/realloc/free anywhere in this file!
 */

#include "zc_dbsp.h"
#include "zc_table_state.h"

#include <assert.h>
#include <inttypes.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <time.h>

_Static_assert(sizeof(ZcRowHandle) == 8u, "ZcRowHandle must be exactly 8 bytes");

/* =========================================================================
 * Deterministic SplitMix64 PRNG & Portable C11 Monotonic/UTC Nanosecond Clock
 * ========================================================================= */

static uint64_t g_rng = UINT64_C(0xD85B2026C11FACE5);

static uint64_t rng_next(void) {
    uint64_t z = (g_rng += UINT64_C(0x9E3779B97F4A7C15));
    z = (z ^ (z >> 30u)) * UINT64_C(0xBF58476D1CE4E5B9);
    z = (z ^ (z >> 27u)) * UINT64_C(0x94D049BB133111EB);
    return z ^ (z >> 31u);
}

static uint32_t rng_u32(uint32_t bound) {
    return (uint32_t)(rng_next() % (uint64_t)bound);
}

static uint64_t now_ns(void) {
    struct timespec ts;
    (void)timespec_get(&ts, TIME_UTC);
    return (uint64_t)ts.tv_sec * UINT64_C(1000000000) + (uint64_t)ts.tv_nsec;
}

/* =========================================================================
 * Test 1: Z-Set Abelian Group Laws + Stream Operators (I(D(s))=s, D(I(d))=d)
 * ========================================================================= */

static void test_zset_and_streams(void) {
    static ZcZSetEntry b_a[256], b_b[256], b_c[256], b_out[256], b_out2[256];
    static ZcZSetEntry b_diff[256], b_integ[256], b_delay[256];
    static ZcZSetEntry b_s[256], b_d[256], b_rec[256], b_prev[256];
    ZcZSet a, b, c, out, out2, s, d, rec, prev;
    ZcDbspDiff diff_op;
    ZcDbspInteg integ_op;
    ZcDbspDelay delay_op;
    uint32_t tick;

    assert(zc_zset_init(&a, b_a, 256u) == ZC_DBSP_OK);
    assert(zc_zset_init(&b, b_b, 256u) == ZC_DBSP_OK);
    assert(zc_zset_init(&c, b_c, 256u) == ZC_DBSP_OK);
    assert(zc_zset_init(&out, b_out, 256u) == ZC_DBSP_OK);
    assert(zc_zset_init(&out2, b_out2, 256u) == ZC_DBSP_OK);
    assert(zc_zset_init(&s, b_s, 256u) == ZC_DBSP_OK);
    assert(zc_zset_init(&d, b_d, 256u) == ZC_DBSP_OK);
    assert(zc_zset_init(&rec, b_rec, 256u) == ZC_DBSP_OK);
    assert(zc_zset_init(&prev, b_prev, 256u) == ZC_DBSP_OK);

    /* Reject non-power-of-2 capacity */
    assert(zc_zset_init(&a, b_a, 100u) == ZC_DBSP_ERR_ARG);
    assert(zc_zset_init(&a, b_a, 256u) == ZC_DBSP_OK);

    /* Heavy churn verifying zero-weight deletion & backward-shift compaction */
    for (uint32_t round = 0u; round < 50u; ++round) {
        for (uint64_t k = 0u; k < 120u; ++k) {
            assert(zc_zset_insert(&a, k + round * 17u, 3) == ZC_DBSP_OK);
        }
        assert(zc_zset_nnz(&a) == 120u);
        for (uint64_t k = 0u; k < 120u; ++k) {
            assert(zc_zset_insert(&a, k + round * 17u, -3) == ZC_DBSP_OK);
        }
        assert(zc_zset_nnz(&a) == 0u);
    }

    /* Abelian group axioms: commutativity, associativity, inverse, aliasing */
    for (uint64_t k = 1u; k <= 40u; ++k) {
        assert(zc_zset_insert(&a, k, (int32_t)(k % 5u) - 2) == ZC_DBSP_OK);
        assert(zc_zset_insert(&b, k + 10u, (int32_t)(k % 7u) - 3) == ZC_DBSP_OK);
        assert(zc_zset_insert(&c, k * 2u, (int32_t)(k % 3u) - 1) == ZC_DBSP_OK);
    }
    assert(zc_zset_add(&out, &a, &b) == ZC_DBSP_OK);
    assert(zc_zset_add(&out2, &b, &a) == ZC_DBSP_OK);
    assert(zc_zset_equal(&out, &out2));

    /* (a + b) + c == a + (b + c) */
    assert(zc_zset_add(&out, &out, &c) == ZC_DBSP_OK);
    assert(zc_zset_add(&out2, &b, &c) == ZC_DBSP_OK);
    assert(zc_zset_add(&out2, &a, &out2) == ZC_DBSP_OK);
    assert(zc_zset_equal(&out, &out2));

    /* a + (-a) == 0 and a - a == 0 */
    assert(zc_zset_neg(&out, &a) == ZC_DBSP_OK);
    assert(zc_zset_add(&out2, &a, &out) == ZC_DBSP_OK);
    assert(zc_zset_nnz(&out2) == 0u);
    assert(zc_zset_sub(&out, &a, &a) == ZC_DBSP_OK);
    assert(zc_zset_nnz(&out) == 0u);

    /* Stream Fundamental Theorems over 100 random ticks:
       1. I(D(s)) == s
       2. D(I(d)) == d
       3. z^-1(s)_t == s_{t-1} (with s_{-1} = 0) */
    assert(zc_dbsp_diff_init(&diff_op, b_diff, 256u) == ZC_DBSP_OK);
    assert(zc_dbsp_integ_init(&integ_op, b_integ, 256u) == ZC_DBSP_OK);
    assert(zc_dbsp_delay_init(&delay_op, b_delay, 256u) == ZC_DBSP_OK);

    zc_zset_clear(&s);
    zc_zset_clear(&out2); /* tracks expected s_{t-1} */

    for (tick = 0u; tick < 100u; ++tick) {
        /* Mutate s randomly */
        for (uint32_t m = 0u; m < 8u; ++m) {
            uint64_t k  = (uint64_t)rng_u32(48u);
            int32_t  dw = (int32_t)rng_u32(7u) - 3;
            assert(zc_zset_insert(&s, k, dw) == ZC_DBSP_OK);
        }

        /* Delay check */
        assert(zc_dbsp_delay_step(&delay_op, &s, &prev) == ZC_DBSP_OK);
        assert(zc_zset_equal(&prev, &out2));
        assert(zc_zset_copy(&out2, &s) == ZC_DBSP_OK);

        /* I(D(s)) == s */
        assert(zc_dbsp_diff_step(&diff_op, &s, &d) == ZC_DBSP_OK);
        assert(zc_dbsp_integ_step(&integ_op, &d, &rec) == ZC_DBSP_OK);
        assert(zc_zset_equal(&rec, &s));
    }

    /* D(I(d)) == d */
    zc_dbsp_diff_reset(&diff_op);
    zc_dbsp_integ_reset(&integ_op);
    for (tick = 0u; tick < 100u; ++tick) {
        zc_zset_clear(&d);
        for (uint32_t m = 0u; m < 10u; ++m) {
            uint64_t k  = (uint64_t)rng_u32(48u);
            int32_t  dw = (int32_t)rng_u32(5u) - 2;
            assert(zc_zset_insert(&d, k, dw) == ZC_DBSP_OK);
        }
        assert(zc_dbsp_integ_step(&integ_op, &d, &s) == ZC_DBSP_OK);
        assert(zc_dbsp_diff_step(&diff_op, &s, &rec) == ZC_DBSP_OK);
        assert(zc_zset_equal(&rec, &d));
    }

    printf("[PASS] Test 1: Z-Set Abelian Group + DBSP Stream Laws (100 ticks)\n");
}

/* =========================================================================
 * Test 2: 100-Tick Exact Oracle — Filter, Map, and GroupBy+Sum/Count
 * ========================================================================= */

static bool oracle_pred_even(uint64_t key, int64_t payload, void *ctx) {
    (void)payload;
    (void)ctx;
    return (key & UINT64_C(1)) == 0u;
}

static void oracle_map_mod16(
    uint64_t in_key,
    int64_t in_payload,
    void *ctx,
    uint64_t *out_key,
    int64_t *out_payload
) {
    (void)ctx;
    *out_key     = in_key & UINT64_C(15);
    *out_payload = in_payload;
}

static void test_linear_operators_100tick_oracle(void) {
    /* Full state vs incremental filter & map */
    static ZcZSetEntry b_full[256], b_delta[256], b_fd[256], b_md[256];
    static ZcZSetEntry b_fi[256], b_mi[256], b_ref_f[256], b_ref_m[256];
    ZcZSet full, delta, fd, md, ref_f, ref_m;
    ZcDbspInteg fi, mi;

    /* GroupBy + Sum/Count: 256 rows with (active, group_key, value) */
    static uint8_t  row_active[256];
    static uint64_t row_group[256];
    static int64_t  row_val[256];
    static ZcDbspGroupAggEntry b_gs_inc[128], b_gs_ref[128];
    ZcDbspGroupSum gs_inc, gs_ref;
    ZcDbspGroupDelta gdeltas[64];

    assert(zc_zset_init(&full, b_full, 256u) == ZC_DBSP_OK);
    assert(zc_zset_init(&delta, b_delta, 256u) == ZC_DBSP_OK);
    assert(zc_zset_init(&fd, b_fd, 256u) == ZC_DBSP_OK);
    assert(zc_zset_init(&md, b_md, 256u) == ZC_DBSP_OK);
    assert(zc_zset_init(&ref_f, b_ref_f, 256u) == ZC_DBSP_OK);
    assert(zc_zset_init(&ref_m, b_ref_m, 256u) == ZC_DBSP_OK);
    assert(zc_dbsp_integ_init(&fi, b_fi, 256u) == ZC_DBSP_OK);
    assert(zc_dbsp_integ_init(&mi, b_mi, 256u) == ZC_DBSP_OK);
    assert(zc_dbsp_group_sum_init(&gs_inc, b_gs_inc, 128u) == ZC_DBSP_OK);
    assert(zc_dbsp_group_sum_init(&gs_ref, b_gs_ref, 128u) == ZC_DBSP_OK);

    memset(row_active, 0, sizeof(row_active));
    memset(row_group, 0, sizeof(row_group));
    memset(row_val, 0, sizeof(row_val));

    for (uint32_t tick = 0u; tick < 100u; ++tick) {
        /* 2a. Filter + Map delta vs full recompute */
        zc_zset_clear(&delta);
        for (uint32_t m = 0u; m < 12u; ++m) {
            uint64_t k  = (uint64_t)rng_u32(96u);
            int32_t  dw = (int32_t)rng_u32(7u) - 3;
            assert(zc_zset_insert(&delta, k, dw) == ZC_DBSP_OK);
        }
        assert(zc_zset_add_inplace(&full, &delta) == ZC_DBSP_OK);

        /* Incremental filter & map */
        assert(zc_dbsp_filter_delta(&delta, oracle_pred_even, NULL, &fd) == ZC_DBSP_OK);
        assert(zc_dbsp_integ_step(&fi, &fd, NULL) == ZC_DBSP_OK);

        assert(zc_dbsp_map_delta(&delta, oracle_map_mod16, NULL, &md) == ZC_DBSP_OK);
        assert(zc_dbsp_integ_step(&mi, &md, NULL) == ZC_DBSP_OK);

        /* Full from-scratch filter & map */
        assert(zc_dbsp_filter_delta(&full, oracle_pred_even, NULL, &ref_f) == ZC_DBSP_OK);
        assert(zc_dbsp_map_delta(&full, oracle_map_mod16, NULL, &ref_m) == ZC_DBSP_OK);

        assert(zc_zset_equal(&fi.acc, &ref_f));
        assert(zc_zset_equal(&mi.acc, &ref_m));

        /* 2b. GroupSum: random inserts, updates (-old/+new), and deletes (-1) */
        uint32_t gd_len = 0u;
        for (uint32_t m = 0u; m < 16u; ++m) {
            uint32_t rid = rng_u32(256u);
            uint32_t op  = rng_u32(3u); /* 0=insert/update, 1=update, 2=delete */
            if (!row_active[rid] && op != 2u) {
                uint64_t g = (uint64_t)rng_u32(24u);
                int64_t  v = (int64_t)rng_u32(2001u) - 1000;
                row_active[rid]      = 1u;
                row_group[rid]       = g;
                row_val[rid]         = v;
                gdeltas[gd_len].group_key = g;
                gdeltas[gd_len].value     = v;
                gdeltas[gd_len].weight    = 1;
                gd_len++;
            } else if (row_active[rid] && op == 2u) {
                gdeltas[gd_len].group_key = row_group[rid];
                gdeltas[gd_len].value     = row_val[rid];
                gdeltas[gd_len].weight    = -1;
                gd_len++;
                row_active[rid] = 0u;
            } else if (row_active[rid]) {
                uint64_t ng = (uint64_t)rng_u32(24u);
                int64_t  nv = (int64_t)rng_u32(2001u) - 1000;
                /* Update = retract old (-1) + insert new (+1) */
                gdeltas[gd_len].group_key = row_group[rid];
                gdeltas[gd_len].value     = row_val[rid];
                gdeltas[gd_len].weight    = -1;
                gd_len++;
                gdeltas[gd_len].group_key = ng;
                gdeltas[gd_len].value     = nv;
                gdeltas[gd_len].weight    = 1;
                gd_len++;
                row_group[rid] = ng;
                row_val[rid]   = nv;
            }
        }

        assert(zc_dbsp_group_sum_step(&gs_inc, gdeltas, gd_len) == ZC_DBSP_OK);

        /* Full from-scratch recompute of GroupSum */
        zc_dbsp_group_sum_clear(&gs_ref);
        for (uint32_t r = 0u; r < 256u; ++r) {
            if (row_active[r]) {
                assert(zc_dbsp_group_sum_apply_one(&gs_ref, row_group[r], row_val[r], 1) == ZC_DBSP_OK);
            }
        }
        assert(zc_dbsp_group_sum_equal(&gs_inc, &gs_ref));
    }

    printf("[PASS] Test 2: 100-Tick Exact Oracle — Filter, Map, GroupBy+Sum/Count\n");
}

/* =========================================================================
 * Test 3: 100-Tick Exact Oracle — Bilinear Leibniz Equi-Join
 * ========================================================================= */

static void test_leibniz_join_100tick_oracle(void) {
    /* Maintain ground truth A[key][row] and B[key][row] weights for 16 keys x 16 rows */
    static int32_t true_a[16][16];
    static int32_t true_b[16][16];
    static uint32_t buckets_a[64], buckets_b[64];
    static ZcDbspJoinNode nodes_a[512], nodes_b[512];
    static ZcDbspJoinOutEntry b_delta[2048], b_acc[4096], b_ref[4096];

    ZcDbspJoinState jst;
    ZcDbspJoinOut   jdelta, jacc, jref;
    ZcDbspJoinTuple da[16], db[16];

    memset(true_a, 0, sizeof(true_a));
    memset(true_b, 0, sizeof(true_b));

    assert(zc_dbsp_join_state_init(
        &jst, buckets_a, 64u, nodes_a, 512u, buckets_b, 64u, nodes_b, 512u
    ) == ZC_DBSP_OK);
    assert(zc_dbsp_join_out_init(&jdelta, b_delta, 2048u) == ZC_DBSP_OK);
    assert(zc_dbsp_join_out_init(&jacc, b_acc, 4096u) == ZC_DBSP_OK);
    assert(zc_dbsp_join_out_init(&jref, b_ref, 4096u) == ZC_DBSP_OK);

    for (uint32_t tick = 0u; tick < 100u; ++tick) {
        uint32_t na = rng_u32(10u) + 1u;
        uint32_t nb = rng_u32(10u) + 1u;

        for (uint32_t i = 0u; i < na; ++i) {
            uint32_t k  = rng_u32(16u);
            uint32_t r  = rng_u32(16u);
            int32_t  dw = (int32_t)rng_u32(5u) - 2;
            da[i].join_key = (uint64_t)k;
            da[i].row_id   = (uint64_t)r;
            da[i].weight   = dw;
            da[i].pad      = 0u;
            true_a[k][r]  += dw;
        }
        /* Intentionally inject same-tick canceling pair into da on every 5th tick */
        if ((tick % 5u) == 0u && na + 2u <= 16u) {
            uint32_t k = rng_u32(16u);
            uint32_t r = rng_u32(16u);
            da[na].join_key     = (uint64_t)k;
            da[na].row_id       = (uint64_t)r;
            da[na].weight       = 2;
            da[na + 1u].join_key = (uint64_t)k;
            da[na + 1u].row_id   = (uint64_t)r;
            da[na + 1u].weight   = -2;
            na += 2u;
        }
        for (uint32_t i = 0u; i < nb; ++i) {
            uint32_t k  = rng_u32(16u);
            uint32_t r  = rng_u32(16u);
            int32_t  dw = (int32_t)rng_u32(5u) - 2;
            db[i].join_key = (uint64_t)k;
            db[i].row_id   = (uint64_t)r;
            db[i].weight   = dw;
            db[i].pad      = 0u;
            true_b[k][r]  += dw;
        }

        /* Incremental Leibniz join step */
        assert(zc_dbsp_join_step(&jst, da, na, db, nb, &jdelta) == ZC_DBSP_OK);
        assert(zc_dbsp_join_out_apply(&jacc, &jdelta) == ZC_DBSP_OK);

        /* Full from-scratch join recompute */
        zc_dbsp_join_out_clear(&jref);
        for (uint32_t k = 0u; k < 16u; ++k) {
            for (uint32_t ra = 0u; ra < 16u; ++ra) {
                if (true_a[k][ra] == 0) {
                    continue;
                }
                for (uint32_t rb = 0u; rb < 16u; ++rb) {
                    if (true_b[k][rb] == 0) {
                        continue;
                    }
                    int32_t w = true_a[k][ra] * true_b[k][rb];
                    assert(zc_dbsp_join_out_insert(&jref, k, ra, rb, w) == ZC_DBSP_OK);
                }
            }
        }
        assert(zc_dbsp_join_out_equal(&jacc, &jref));
    }

    printf("[PASS] Test 3: 100-Tick Exact Oracle — Bilinear Leibniz Equi-Join (AMAC)\n");
}

/* =========================================================================
 * Test 4: Recursive Fixpoint Reachability — Cyclic Retraction + 100-Tick Oracle
 * ========================================================================= */

static void full_bfs_oracle(
    uint32_t num_nodes,
    const uint8_t *roots,
    const int32_t *adj_flat,
    uint8_t *out_reach
) {
    uint32_t q[128];
    uint32_t qh = 0u, qt = 0u;
    memset(out_reach, 0, num_nodes);
    for (uint32_t i = 0u; i < num_nodes; ++i) {
        if (roots[i]) {
            out_reach[i] = 1u;
            q[qt++]      = i;
        }
    }
    while (qh < qt) {
        uint32_t u = q[qh++];
        for (uint32_t v = 0u; v < num_nodes; ++v) {
            if (adj_flat[u * num_nodes + v] > 0 && !out_reach[v]) {
                out_reach[v] = 1u;
                q[qt++]      = v;
            }
        }
    }
}

static void test_recursive_reachability_oracle(void) {
    static uint8_t     reach_buf[262144];
    static ZcZSetEntry b_delta[256], b_acc[256];
    static int32_t     adj[128][128];
    static uint8_t     roots[128];
    static uint8_t     bfs_ref[128];

    ZcDbspReachState st;
    ZcZSet           delta, acc;

    /* 4a. Adversarial self-supporting cycle trap: 0 -> 1 -> 2 -> 3 -> 1, cut 0 -> 1 */
    assert(zc_dbsp_reach_init(&st, 16u, 64u, reach_buf, sizeof(reach_buf)) == ZC_DBSP_OK);
    assert(zc_zset_init(&delta, b_delta, 256u) == ZC_DBSP_OK);

    assert(zc_dbsp_reach_set_root(&st, 0u, true, &delta) == ZC_DBSP_OK);
    assert(zc_dbsp_reach_add_edge(&st, 0u, 1u, &delta) == ZC_DBSP_OK);
    assert(zc_dbsp_reach_add_edge(&st, 1u, 2u, &delta) == ZC_DBSP_OK);
    assert(zc_dbsp_reach_add_edge(&st, 2u, 3u, &delta) == ZC_DBSP_OK);
    assert(zc_dbsp_reach_add_edge(&st, 3u, 1u, &delta) == ZC_DBSP_OK);
    assert(zc_dbsp_reach_count(&st) == 4u);

    zc_zset_clear(&delta);
    assert(zc_dbsp_reach_remove_edge(&st, 0u, 1u, &delta) == ZC_DBSP_OK);
    assert(zc_dbsp_reach_count(&st) == 1u);
    assert(zc_dbsp_reach_is_reachable(&st, 0u));
    assert(!zc_dbsp_reach_is_reachable(&st, 1u));
    assert(!zc_dbsp_reach_is_reachable(&st, 2u));
    assert(!zc_dbsp_reach_is_reachable(&st, 3u));
    assert(zc_zset_get_weight(&delta, 1u) == -1);
    assert(zc_zset_get_weight(&delta, 2u) == -1);
    assert(zc_zset_get_weight(&delta, 3u) == -1);
    assert(zc_zset_nnz(&delta) == 3u);

    /* 4b. Diamond alternate path: 0->1->2->3 and 0->4->2; cut 0->1 leaves 2,3 alive! */
    assert(zc_dbsp_reach_add_edge(&st, 0u, 1u, NULL) == ZC_DBSP_OK);
    assert(zc_dbsp_reach_add_edge(&st, 0u, 4u, NULL) == ZC_DBSP_OK);
    assert(zc_dbsp_reach_add_edge(&st, 4u, 2u, NULL) == ZC_DBSP_OK);
    assert(zc_dbsp_reach_count(&st) == 5u);
    zc_zset_clear(&delta);
    assert(zc_dbsp_reach_remove_edge(&st, 0u, 1u, &delta) == ZC_DBSP_OK);
    /* Wait: 3 -> 1 still exists! So 0 -> 4 -> 2 -> 3 -> 1 STILL reaches 1! */
    assert(zc_dbsp_reach_count(&st) == 5u);
    assert(zc_zset_nnz(&delta) == 0u);
    /* Now cut 3 -> 1 as well: 1 must retract while 0, 4, 2, 3 remain reachable! */
    assert(zc_dbsp_reach_remove_edge(&st, 3u, 1u, &delta) == ZC_DBSP_OK);
    assert(zc_dbsp_reach_count(&st) == 4u);
    assert(!zc_dbsp_reach_is_reachable(&st, 1u));
    assert(zc_dbsp_reach_is_reachable(&st, 2u));
    assert(zc_dbsp_reach_is_reachable(&st, 3u));
    assert(zc_dbsp_reach_is_reachable(&st, 4u));
    assert(zc_zset_get_weight(&delta, 1u) == -1);
    assert(zc_zset_nnz(&delta) == 1u);

    /* 4c. 100-tick randomized dynamic cyclic graph oracle (128 nodes) */
    memset(adj, 0, sizeof(adj));
    memset(roots, 0, sizeof(roots));
    assert(zc_dbsp_reach_init(&st, 128u, 2048u, reach_buf, sizeof(reach_buf)) == ZC_DBSP_OK);
    assert(zc_zset_init(&delta, b_delta, 256u) == ZC_DBSP_OK);
    assert(zc_zset_init(&acc, b_acc, 256u) == ZC_DBSP_OK);

    /* Seed initial roots & cyclic edges */
    for (uint32_t r = 0u; r < 4u; ++r) {
        roots[r] = 1u;
        assert(zc_dbsp_reach_set_root(&st, r, true, &delta) == ZC_DBSP_OK);
    }
    assert(zc_zset_add_inplace(&acc, &delta) == ZC_DBSP_OK);

    for (uint32_t tick = 0u; tick < 100u; ++tick) {
        zc_zset_clear(&delta);

        for (uint32_t op_i = 0u; op_i < 16u; ++op_i) {
            uint32_t kind = rng_u32(10u);
            if (kind < 5u) {
                /* Add edge (may create cycles or parallel edges) */
                uint32_t u = rng_u32(128u);
                uint32_t v = rng_u32(128u);
                adj[u][v]++;
                assert(zc_dbsp_reach_add_edge(&st, u, v, &delta) == ZC_DBSP_OK);
            } else if (kind < 9u) {
                /* Remove an existing edge if we find one */
                uint32_t u = rng_u32(128u);
                uint32_t v = rng_u32(128u);
                for (uint32_t scan = 0u; scan < 128u; ++scan) {
                    uint32_t cand = (v + scan) & 127u;
                    if (adj[u][cand] > 0) {
                        adj[u][cand]--;
                        assert(zc_dbsp_reach_remove_edge(&st, u, cand, &delta) == ZC_DBSP_OK);
                        break;
                    }
                }
            } else {
                /* Toggle root */
                uint32_t r = rng_u32(12u);
                roots[r]   = (uint8_t)(1u - roots[r]);
                assert(zc_dbsp_reach_set_root(&st, r, roots[r] != 0u, &delta) == ZC_DBSP_OK);
            }
        }

        assert(zc_zset_add_inplace(&acc, &delta) == ZC_DBSP_OK);
        full_bfs_oracle(128u, roots, &adj[0][0], bfs_ref);

        uint32_t ref_cnt = 0u;
        for (uint32_t v = 0u; v < 128u; ++v) {
            bool inc_r = zc_dbsp_reach_is_reachable(&st, v);
            bool ref_r = (bfs_ref[v] != 0u);
            assert(inc_r == ref_r);
            assert(zc_zset_get_weight(&acc, (uint64_t)v) == (ref_r ? 1 : 0));
            if (ref_r) {
                ref_cnt++;
            }
        }
        assert(zc_dbsp_reach_count(&st) == ref_cnt);
        assert(zc_zset_nnz(&acc) == ref_cnt);
    }

    printf("[PASS] Test 4: Recursive Fixpoint Reachability — Cycles + 100-Tick BFS Oracle\n");
}

/* =========================================================================
 * Test 5: Honest Non-Invertible ZcDbspMinMax — 100-Tick Exact Oracle
 * ========================================================================= */

static void test_minmax_100tick_oracle(void) {
    static uint8_t mm_buf[65536];
    static uint8_t present[128];
    static int64_t values[128];
    ZcDbspMinMax   mm;

    assert(zc_dbsp_minmax_required_bytes(256u) <= sizeof(mm_buf));
    assert(zc_dbsp_minmax_init(&mm, 256u, mm_buf, sizeof(mm_buf)) == ZC_DBSP_OK);
    memset(present, 0, sizeof(present));
    memset(values, 0, sizeof(values));

    for (uint32_t tick = 0u; tick < 100u; ++tick) {
        for (uint32_t m = 0u; m < 10u; ++m) {
            uint32_t k  = rng_u32(128u);
            uint32_t op = rng_u32(4u);
            if (op == 0u && present[k]) {
                /* Delete arbitrary key */
                assert(zc_dbsp_minmax_delete(&mm, (uint64_t)k) == ZC_DBSP_OK);
                present[k] = 0u;
            } else if (op == 1u && zc_dbsp_minmax_count(&mm) > 0u) {
                /* Adversarial: explicitly delete current MIN or MAX! */
                int64_t  v = 0;
                uint64_t target_k = 0u;
                if ((tick & 1u) == 0u) {
                    assert(zc_dbsp_minmax_get_min(&mm, &v, &target_k));
                } else {
                    assert(zc_dbsp_minmax_get_max(&mm, &v, &target_k));
                }
                assert(zc_dbsp_minmax_delete(&mm, target_k) == ZC_DBSP_OK);
                present[target_k] = 0u;
            } else {
                /* Insert or update value (with intentional duplicates!) */
                int64_t v = (int64_t)rng_u32(64u) - 32;
                assert(zc_dbsp_minmax_upsert(&mm, (uint64_t)k, v) == ZC_DBSP_OK);
                present[k] = 1u;
                values[k]  = v;
            }
        }

        /* Full linear scan oracle */
        uint32_t ref_cnt = 0u;
        int64_t  ref_min = INT64_MAX;
        int64_t  ref_max = INT64_MIN;
        for (uint32_t k = 0u; k < 128u; ++k) {
            if (present[k]) {
                ref_cnt++;
                if (values[k] < ref_min) {
                    ref_min = values[k];
                }
                if (values[k] > ref_max) {
                    ref_max = values[k];
                }
            }
        }
        assert(zc_dbsp_minmax_count(&mm) == ref_cnt);
        int64_t got_min = 0, got_max = 0;
        if (ref_cnt == 0u) {
            assert(!zc_dbsp_minmax_get_min(&mm, &got_min, NULL));
            assert(!zc_dbsp_minmax_get_max(&mm, &got_max, NULL));
        } else {
            assert(zc_dbsp_minmax_get_min(&mm, &got_min, NULL));
            assert(zc_dbsp_minmax_get_max(&mm, &got_max, NULL));
            assert(got_min == ref_min);
            assert(got_max == ref_max);
        }
    }

    printf("[PASS] Test 5: 100-Tick Exact Oracle — Non-Invertible ZcDbspMinMax O(log N) Heap\n");
}

/* =========================================================================
 * Test 6: State-Partitioned Table, Generational Handles, Dirty Masks,
 *         Snapshot / Restore / Diff / ApplyPatch / Fork
 * ========================================================================= */

typedef struct DirtyCountCtx {
    uint32_t visited;
    int64_t  sum_vals;
    const ZcStateTable *tbl;
} DirtyCountCtx;

static void dirty_visitor_sum(
    uint32_t state,
    uint32_t col,
    uint32_t dense_idx,
    ZcRowHandle handle,
    void *ctx
) {
    DirtyCountCtx *dc = (DirtyCountCtx *)ctx;
    int64_t        v  = 0;
    assert(zc_table_is_valid(dc->tbl, handle));
    assert(zc_table_get_dense_col(dc->tbl, state, col, dense_idx, &v) == ZC_TABLE_OK);
    dc->visited++;
    dc->sum_vals += v;
}

static void test_state_table_and_first_class_time(void) {
    static uint8_t tbl_buf[262144];
    static uint8_t fork_buf[262144];
    static uint8_t snap_buf[262144];
    static uint8_t patch_buf[262144];

    const ZcColDesc cols[3] = {
        { sizeof(int64_t), 8u }, /* col 0: hp */
        { sizeof(int64_t), 8u }, /* col 1: x */
        { sizeof(int32_t), 4u }, /* col 2: team */
    };

    ZcStateTable    tbl, forked, before, replica;
    static uint8_t  before_buf[sizeof(fork_buf)];
    static uint8_t  replica_buf[sizeof(fork_buf)];
    ZcTableSnapshot snap;
    ZcTablePatch    patch;

    assert(zc_table_required_bytes(256u, 3u, 3u, cols) <= sizeof(tbl_buf));
    assert(zc_table_patch_required_bytes(256u, 3u, 1024u) <= sizeof(patch_buf));

    assert(zc_table_init(&tbl, 256u, 3u, 3u, cols, tbl_buf, sizeof(tbl_buf)) == ZC_TABLE_OK);
    assert(zc_table_init(&forked, 256u, 3u, 3u, cols, fork_buf, sizeof(fork_buf)) == ZC_TABLE_OK);
    assert(zc_table_patch_init(&patch, 256u, 3u, 1024u, patch_buf, sizeof(patch_buf)) == ZC_TABLE_OK);

    /* 6a. Generational handle safety (0 use-after-free on slot reuse) */
    ZcRowHandle h0, h1, h2;
    assert(zc_table_spawn(&tbl, 0u, &h0) == ZC_TABLE_OK);
    assert(zc_table_spawn(&tbl, 0u, &h1) == ZC_TABLE_OK);
    assert(zc_table_set_i64(&tbl, h0, 0u, 100) == ZC_TABLE_OK);
    assert(zc_table_despawn(&tbl, h0) == ZC_TABLE_OK);
    assert(!zc_table_is_valid(&tbl, h0));
    assert(zc_table_set_i64(&tbl, h0, 0u, 50) == ZC_TABLE_ERR_INVALID_HANDLE);

    /* Re-spawn reuses slot of h0 with incremented gen -> h0 STILL invalid! */
    assert(zc_table_spawn(&tbl, 0u, &h2) == ZC_TABLE_OK);
    assert(h2.slot == h0.slot);
    assert(h2.gen != h0.gen);
    assert(!zc_table_is_valid(&tbl, h0));
    assert(zc_table_is_valid(&tbl, h2));
    assert(zc_table_despawn(&tbl, h1) == ZC_TABLE_OK);
    assert(zc_table_despawn(&tbl, h2) == ZC_TABLE_OK);
    assert(tbl.total_live == 0u);

    /* 6b. Dirty mask sparse ctz64 (<= 35%) vs automatic dense fallback (> 35%) */
    ZcRowHandle handles[100];
    for (uint32_t i = 0u; i < 100u; ++i) {
        assert(zc_table_spawn(&tbl, 0u, &handles[i]) == ZC_TABLE_OK);
        assert(zc_table_set_i64(&tbl, handles[i], 0u, (int64_t)(i + 1u)) == ZC_TABLE_OK);
    }
    zc_table_clear_all_dirty(&tbl);
    /* Mark 10 rows dirty (10% <= 35% -> SPARSE ctz64 scan) */
    int64_t expected_sparse = 0;
    for (uint32_t i = 0u; i < 10u; ++i) {
        int64_t v = (int64_t)(1000u + i);
        assert(zc_table_set_i64(&tbl, handles[i * 9u], 0u, v) == ZC_TABLE_OK);
        expected_sparse += v;
    }
    assert(!zc_table_should_dense_scan(&tbl, 0u, 0u));
    DirtyCountCtx dctx = { 0u, 0, &tbl };
    assert(zc_table_for_each_dirty(&tbl, 0u, 0u, dirty_visitor_sum, &dctx) == ZC_TABLE_SCAN_SPARSE);
    assert(dctx.visited == 10u);
    assert(dctx.sum_vals == expected_sparse);

    /* Mark 40 rows dirty (40% > 35% -> automatic DENSE scan fallback) */
    for (uint32_t i = 0u; i < 40u; ++i) {
        assert(zc_table_set_i64(&tbl, handles[i], 0u, (int64_t)(2000u + i)) == ZC_TABLE_OK);
    }
    assert(zc_table_should_dense_scan(&tbl, 0u, 0u));
    dctx.visited  = 0u;
    dctx.sum_vals = 0;
    assert(zc_table_for_each_dirty(&tbl, 0u, 0u, dirty_visitor_sum, &dctx) == ZC_TABLE_SCAN_DENSE);
    assert(dctx.visited == 100u);

    assert(zc_table_init(&before, 256u, 3u, 3u, cols, before_buf, sizeof(before_buf)) == ZC_TABLE_OK);
    assert(zc_table_init(&replica, 256u, 3u, 3u, cols, replica_buf, sizeof(replica_buf)) == ZC_TABLE_OK);
    assert(zc_table_fork(&tbl, &replica) == ZC_TABLE_OK);

    /* 6c. 100-tick randomized state transitions, spawns, despawns, snapshot/diff/patch/fork */
    ZcRowHandle tracked[256];
    uint8_t     tracked_alive[256];
    int64_t     tracked_hp[256];
    uint32_t    tracked_state[256];
    memset(tracked_alive, 0, sizeof(tracked_alive));

    for (uint32_t i = 0u; i < 100u; ++i) {
        tracked[i]       = handles[i];
        tracked_alive[i] = 1u;
        tracked_state[i] = 0u;
        assert(zc_table_get_i64(&tbl, handles[i], 0u, &tracked_hp[i]) == ZC_TABLE_OK);
    }

    for (uint32_t tick = 0u; tick < 50u; ++tick) {
        /* Take checkpoint (alternating snapshot vs snapshot_and_clear_dirty to exercise both paths) */
        if ((tick & 1u) == 0u) {
            assert(zc_table_snapshot_and_clear_dirty(&tbl, &snap, snap_buf, sizeof(snap_buf)) == ZC_TABLE_OK);
        } else {
            assert(zc_table_snapshot(&tbl, &snap, snap_buf, sizeof(snap_buf)) == ZC_TABLE_OK);
        }

        /* Fork into isolated parallel world */
        assert(zc_table_fork(&tbl, &forked) == ZC_TABLE_OK);
        assert(zc_table_equal(&tbl, &forked));

        /* Apply mixed mutations to `tbl` */
        for (uint32_t op_i = 0u; op_i < 12u; ++op_i) {
            uint32_t idx = rng_u32(140u);
            uint32_t op  = rng_u32(4u);
            if (!tracked_alive[idx] && op != 3u) {
                uint32_t st = rng_u32(3u);
                int64_t  hp = (int64_t)rng_u32(500u) + 1;
                if (zc_table_spawn(&tbl, st, &tracked[idx]) == ZC_TABLE_OK) {
                    assert(zc_table_set_i64(&tbl, tracked[idx], 0u, hp) == ZC_TABLE_OK);
                    assert(zc_table_set_i32(&tbl, tracked[idx], 2u, (int32_t)(idx % 4u)) == ZC_TABLE_OK);
                    tracked_alive[idx] = 1u;
                    tracked_hp[idx]    = hp;
                    tracked_state[idx] = st;
                }
            } else if (tracked_alive[idx] && op == 0u) {
                /* O(1) swap-remove state partition transition! */
                uint32_t nst = rng_u32(3u);
                uint32_t before_total = tbl.total_live;
                assert(zc_table_move_state(&tbl, tracked[idx], nst) == ZC_TABLE_OK);
                assert(tbl.total_live == before_total); /* conservation! */
                tracked_state[idx] = nst;
            } else if (tracked_alive[idx] && op == 1u) {
                /* Column update */
                int64_t nhp = (int64_t)rng_u32(999u) + 1;
                assert(zc_table_set_i64(&tbl, tracked[idx], 0u, nhp) == ZC_TABLE_OK);
                tracked_hp[idx] = nhp;
            } else if (tracked_alive[idx] && op == 3u) {
                /* Despawn */
                assert(zc_table_despawn(&tbl, tracked[idx]) == ZC_TABLE_OK);
                assert(!zc_table_is_valid(&tbl, tracked[idx]));
                tracked_alive[idx] = 0u;
            }
        }

        /* Verify conservation & every live handle's integrity */
        uint32_t sum_states = zc_table_state_count(&tbl, 0u) +
                              zc_table_state_count(&tbl, 1u) +
                              zc_table_state_count(&tbl, 2u);
        assert(sum_states == tbl.total_live);
        for (uint32_t i = 0u; i < 140u; ++i) {
            if (tracked_alive[i]) {
                int64_t got_hp = 0;
                assert(zc_table_is_valid(&tbl, tracked[i]));
                assert(zc_table_get_state(&tbl, tracked[i]) == (int32_t)tracked_state[i]);
                assert(zc_table_get_i64(&tbl, tracked[i], 0u, &got_hp) == ZC_TABLE_OK);
                assert(got_hp == tracked_hp[i]);
            }
        }

        /* Verify diff + apply_patch exact roundtrip onto `forked` (which still holds base snap!) */
        assert(zc_table_diff(&snap, &tbl, &patch) == ZC_TABLE_OK);
        assert(zc_table_apply_patch(&forked, &patch) == ZC_TABLE_OK);
        assert(zc_table_equal(&forked, &tbl));

        /* Verify fork isolation: mutating `forked` does NOT affect `tbl` */
        ZcRowHandle f_extra;
        if (zc_table_spawn(&forked, 2u, &f_extra) == ZC_TABLE_OK) {
            assert(!zc_table_equal(&forked, &tbl));
        }

        /* Verify restore onto `forked` recovers exact snapshot state */
        assert(zc_table_restore(&forked, &snap) == ZC_TABLE_OK);
        assert(zc_table_apply_patch(&forked, &patch) == ZC_TABLE_OK);
        assert(zc_table_equal(&forked, &tbl));

        /* On other rows than the patch's own: refused, and nothing is written. */
        assert(zc_table_restore(&forked, &snap) == ZC_TABLE_OK);
        if (forked.states[0].count > 0u) {
            ZcRowHandle gone = zc_table_dense_handle(&forked, 0u, 0u);
            assert(zc_table_despawn(&forked, gone) == ZC_TABLE_OK);
            assert(zc_table_fork(&forked, &before) == ZC_TABLE_OK);
            assert(zc_table_apply_patch(&forked, &patch) == ZC_TABLE_ERR_WRONG_BASE);
            assert(zc_table_equal(&forked, &before));
        }
        assert(zc_table_restore(&forked, &snap) == ZC_TABLE_OK);
        if (forked.states[0].count > 0u) {
            /* Same rows, one value apart. */
            ZcRowHandle h = zc_table_dense_handle(&forked, 0u, 0u);
            assert(zc_table_set_i64(&forked, h, 0u, INT64_C(-7)) == ZC_TABLE_OK);
            assert(zc_table_fork(&forked, &before) == ZC_TABLE_OK);
            assert(zc_table_apply_patch(&forked, &patch) == ZC_TABLE_ERR_WRONG_BASE);
            assert(zc_table_equal(&forked, &before));
        }

        /* Patches chain: `replica` only ever receives them, and stays in step. */
        assert(zc_table_apply_patch(&replica, &patch) == ZC_TABLE_OK);
        assert(zc_table_equal(&replica, &tbl));
    }

    printf("[PASS] Test 6: ZcStateTable (Handles, MoveState Conservation, Dirty Masks, Snapshot/Diff/Patch/Fork)\n");
}

/* =========================================================================
 * Test 7 (Wave 3): DBSP + Exact Fixed-Radix Kulisch/ReproBLAS Abelian Integrator
 *   - Catastrophic cancellation: (+1e16 + 1.0) - 1e16 == 1.0 (bit-exact!)
 *   - 64-tick DBSP D(I(d)) == d & I(D(s)) == s over extreme IEEE 754 binary64 bits
 *   - 3 simulated BFT replicas receiving shuffled deltas -> bit-identical finalize_f64 & hash64
 * ========================================================================= */

static void test_kulisch_abelian_dbsp_and_bft_consensus(void) {
    /* Exact IEEE 754 binary64 bit patterns (zero hardware FP ops in this TU) */
    const uint64_t F64_ZERO       = UINT64_C(0x0000000000000000); /* +0.0 */
    const uint64_t F64_ONE        = UINT64_C(0x3FF0000000000000); /* +1.0 */
    const uint64_t F64_NEG_ONE    = UINT64_C(0xBFF0000000000000); /* -1.0 */
    const uint64_t F64_HALF       = UINT64_C(0x3FE0000000000000); /* +0.5 */
    const uint64_t F64_POS_1E16   = UINT64_C(0x4341C37937E08000); /* +1e16 */
    const uint64_t F64_NEG_1E16   = UINT64_C(0xC341C37937E08000); /* -1e16 */
    const uint64_t F64_POS_1E100  = UINT64_C(0x54B249AD2594C37D); /* +1e100 */
    const uint64_t F64_NEG_1E100  = UINT64_C(0xD4B249AD2594C37D); /* -1e100 */
    const uint64_t F64_POS_1EM16  = UINT64_C(0x3C9CD2B297D889BC); /* +1e-16 */
    const uint64_t F64_MIN_SUBN   = UINT64_C(0x0000000000000001); /* +2^-1074 */
    const uint64_t F64_POS_INF    = UINT64_C(0x7FF0000000000000);
    const uint64_t F64_NEG_INF    = UINT64_C(0xFFF0000000000000);
    const uint64_t F64_QNAN       = UINT64_C(0x7FF8000000000000);

    /* 7a. Catastrophic cancellation: insert(+1e16), insert(+1.0), retract(+1e16) == +1.0 */
    {
        ZcDbspKulischAcc acc;
        ZcDbspKulischAcc acc_ref;
        uint64_t out_bits = UINT64_C(0);

        zc_dbsp_kulisch_init(&acc);
        zc_dbsp_kulisch_insert_f64(&acc, F64_POS_1E16);
        zc_dbsp_kulisch_insert_f64(&acc, F64_ONE);
        zc_dbsp_kulisch_retract_f64(&acc, F64_POS_1E16);
        assert(zc_dbsp_kulisch_finalize_f64(&acc) == F64_ONE);

        /* Also verify insert(+1e16), insert(+1.0), insert(-1e16) via strict-aliasing ptr API */
        zc_dbsp_kulisch_init(&acc);
        zc_dbsp_kulisch_insert_f64_ptr(&acc, &F64_POS_1E16);
        zc_dbsp_kulisch_insert_f64_ptr(&acc, &F64_ONE);
        zc_dbsp_kulisch_insert_f64_ptr(&acc, &F64_NEG_1E16);
        zc_dbsp_kulisch_finalize_f64_ptr(&acc, &out_bits);
        assert(out_bits == F64_ONE);

        /* Canonical hash must match a direct single insert(+1.0) despite different op count! */
        zc_dbsp_kulisch_init(&acc_ref);
        zc_dbsp_kulisch_insert_f64(&acc_ref, F64_ONE);
        assert(zc_dbsp_kulisch_equal(&acc, &acc_ref));
        assert(zc_dbsp_kulisch_hash64(&acc) == zc_dbsp_kulisch_hash64(&acc_ref));

        /* Extreme 200-order-of-magnitude span: +1e100 + 2^-1074 - 1e100 == 2^-1074! */
        zc_dbsp_kulisch_init(&acc);
        zc_dbsp_kulisch_insert_f64(&acc, F64_POS_1E100);
        zc_dbsp_kulisch_insert_f64(&acc, F64_MIN_SUBN);
        zc_dbsp_kulisch_insert_f64(&acc, F64_NEG_1E100);
        assert(zc_dbsp_kulisch_finalize_f64(&acc) == F64_MIN_SUBN);

        /* Weighted delta cancellation including INT32_MIN + INT32_MAX + 1 == 0 */
        zc_dbsp_kulisch_init(&acc);
        zc_dbsp_kulisch_add_delta(&acc, F64_HALF, INT32_MIN);
        zc_dbsp_kulisch_add_delta(&acc, F64_HALF, INT32_MAX);
        zc_dbsp_kulisch_add_delta(&acc, F64_HALF, 1);
        assert(zc_dbsp_kulisch_finalize_f64(&acc) == F64_ZERO);
    }

    /* 7b. DBSP Stream Laws D(I(d)) == d & I(D(s)) == s BIT-EXACTLY over 64 ticks */
    {
        static const uint64_t palette[8] = {
            UINT64_C(0x4341C37937E08000), /* +1e16 */
            UINT64_C(0xC341C37937E08000), /* -1e16 */
            UINT64_C(0x3FF0000000000000), /* +1.0 */
            UINT64_C(0xBFF0000000000000), /* -1.0 */
            UINT64_C(0x3FE0000000000000), /* +0.5 */
            UINT64_C(0x3C9CD2B297D889BC), /* +1e-16 */
            UINT64_C(0x54B249AD2594C37D), /* +1e100 */
            UINT64_C(0x0000000000000001)  /* +2^-1074 */
        };
        ZcDbspKulischAcc integ;
        ZcDbspKulischAcc prev_state;
        ZcDbspKulischAcc diff_out;
        ZcDbspKulischAcc rec_integ;
        uint32_t tick;

        zc_dbsp_kulisch_init(&integ);
        zc_dbsp_kulisch_init(&prev_state);
        zc_dbsp_kulisch_init(&rec_integ);

        for (tick = 0u; tick < 64u; ++tick) {
            uint64_t x = palette[tick & 7u];
            int32_t  w = (int32_t)((tick % 5u) + 1u) * ((tick & 1u) ? -1 : 1);
            ZcDbspKulischAcc expected_d;

            zc_dbsp_kulisch_init(&expected_d);
            zc_dbsp_kulisch_add_delta(&expected_d, x, w);

            /* Integrate: I(d)_t = I(d)_{t-1} + d_t */
            zc_dbsp_kulisch_add_delta(&integ, x, w);

            /* Differentiate: D(I(d))_t = I(d)_t - I(d)_{t-1} == d_t BIT-EXACTLY! */
            zc_dbsp_kulisch_sub(&diff_out, &integ, &prev_state);
            assert(zc_dbsp_kulisch_equal(&diff_out, &expected_d));
            assert(zc_dbsp_kulisch_hash64(&diff_out) == zc_dbsp_kulisch_hash64(&expected_d));
            assert(zc_dbsp_kulisch_finalize_f64(&diff_out) == zc_dbsp_kulisch_finalize_f64(&expected_d));

            /* Re-integrate: I(D(s))_t == s_t BIT-EXACTLY! */
            zc_dbsp_kulisch_merge(&rec_integ, &rec_integ, &diff_out);
            assert(zc_dbsp_kulisch_equal(&rec_integ, &integ));
            assert(zc_dbsp_kulisch_hash64(&rec_integ) == zc_dbsp_kulisch_hash64(&integ));

            prev_state = integ;
        }
    }

    /* 7c. 3 Simulated BFT Replicas Receiving Shuffled Deltas -> Bit-Identical Consensus! */
    {
        typedef struct BftDelta {
            uint64_t bits;
            int32_t  weight;
        } BftDelta;
        static const BftDelta deltas[16] = {
            { UINT64_C(0x4341C37937E08000),  1 }, /* +1e16 */
            { UINT64_C(0x3FF0000000000000),  1 }, /* +1.0 */
            { UINT64_C(0x4341C37937E08000), -1 }, /* -1e16 */
            { UINT64_C(0x54B249AD2594C37D),  3 }, /* +3 * 1e100 */
            { UINT64_C(0x3C9CD2B297D889BC),  7 }, /* +7 * 1e-16 */
            { UINT64_C(0x54B249AD2594C37D), -3 }, /* -3 * 1e100 */
            { UINT64_C(0x3FE0000000000000),  5 }, /* +2.5 */
            { UINT64_C(0x3FD0000000000000), -2 }, /* -0.5 */
            { UINT64_C(0x0000000000000001),  4 }, /* +4 * 2^-1074 */
            { UINT64_C(0x4341C37937E08000),  2 }, /* +2e16 */
            { UINT64_C(0xC341C37937E08000),  2 }, /* -2e16 */
            { UINT64_C(0x3FF0000000000000), -1 }, /* -1.0 */
            { UINT64_C(0x3C9CD2B297D889BC), -7 }, /* -7 * 1e-16 */
            { UINT64_C(0x0000000000000001), -4 }, /* -4 * 2^-1074 */
            { UINT64_C(0xBFF0000000000000),  1 }, /* -1.0 */
            { UINT64_C(0x3FF0000000000000),  2 }  /* +2.0 -> total = 3.0! */
        };
        /* Three distinct permutations for Replica 0, Replica 1, Replica 2 */
        static const uint32_t perm0[16] = {
            0u, 1u, 2u, 3u, 4u, 5u, 6u, 7u, 8u, 9u, 10u, 11u, 12u, 13u, 14u, 15u
        };
        static const uint32_t perm1[16] = {
            15u, 14u, 13u, 12u, 11u, 10u, 9u, 8u, 7u, 6u, 5u, 4u, 3u, 2u, 1u, 0u
        };
        static const uint32_t perm2[16] = {
            3u, 11u, 0u, 8u, 15u, 5u, 2u, 13u, 6u, 1u, 10u, 4u, 14u, 7u, 9u, 12u
        };
        ZcDbspKulischAcc rep0, rep1, rep2_a, rep2_b, rep2;
        uint32_t i;
        uint64_t f0, f1, f2, h0, h1, h2;
        const uint64_t F64_THREE = UINT64_C(0x4008000000000000); /* +3.0 */

        zc_dbsp_kulisch_init(&rep0);
        zc_dbsp_kulisch_init(&rep1);
        zc_dbsp_kulisch_init(&rep2_a);
        zc_dbsp_kulisch_init(&rep2_b);

        for (i = 0u; i < 16u; ++i) {
            zc_dbsp_kulisch_add_delta(&rep0, deltas[perm0[i]].bits, deltas[perm0[i]].weight);
            zc_dbsp_kulisch_add_delta(&rep1, deltas[perm1[i]].bits, deltas[perm1[i]].weight);
            if (i < 8u) {
                zc_dbsp_kulisch_add_delta(&rep2_a, deltas[perm2[i]].bits, deltas[perm2[i]].weight);
            } else {
                zc_dbsp_kulisch_add_delta(&rep2_b, deltas[perm2[i]].bits, deltas[perm2[i]].weight);
            }
        }
        /* Replica 2 reduces via parallel tree merge! */
        zc_dbsp_kulisch_merge(&rep2, &rep2_a, &rep2_b);

        f0 = zc_dbsp_kulisch_finalize_f64(&rep0);
        f1 = zc_dbsp_kulisch_finalize_f64(&rep1);
        f2 = zc_dbsp_kulisch_finalize_f64(&rep2);
        h0 = zc_dbsp_kulisch_hash64(&rep0);
        h1 = zc_dbsp_kulisch_hash64(&rep1);
        h2 = zc_dbsp_kulisch_hash64(&rep2);

        assert(f0 == F64_THREE && f1 == F64_THREE && f2 == F64_THREE);
        assert(h0 == h1 && h1 == h2);
        assert(zc_dbsp_kulisch_equal(&rep0, &rep1));
        assert(zc_dbsp_kulisch_equal(&rep1, &rep2));
    }

    /* 7d. Negative values & IEEE 754 special values (+Inf, -Inf, +Inf + -Inf = qNaN) */
    {
        ZcDbspKulischAcc acc;
        zc_dbsp_kulisch_init(&acc);
        zc_dbsp_kulisch_insert_f64(&acc, F64_NEG_ONE);
        assert(zc_dbsp_kulisch_finalize_f64(&acc) == F64_NEG_ONE);

        zc_dbsp_kulisch_init(&acc);
        zc_dbsp_kulisch_insert_f64(&acc, F64_POS_INF);
        assert(zc_dbsp_kulisch_finalize_f64(&acc) == F64_POS_INF);
        zc_dbsp_kulisch_insert_f64(&acc, F64_NEG_INF);
        assert(zc_dbsp_kulisch_finalize_f64(&acc) == F64_QNAN);

        zc_dbsp_kulisch_init(&acc);
        zc_dbsp_kulisch_insert_f64(&acc, F64_NEG_INF);
        assert(zc_dbsp_kulisch_finalize_f64(&acc) == F64_NEG_INF);

        zc_dbsp_kulisch_init(&acc);
        zc_dbsp_kulisch_insert_f64(&acc, F64_POS_1EM16);
        zc_dbsp_kulisch_retract_f64(&acc, F64_POS_1EM16);
        assert(zc_dbsp_kulisch_finalize_f64(&acc) == F64_ZERO);
    }

    printf("[PASS] Test 7: DBSP Kulisch 54-Bin Exact Abelian Integrator (+1e16+1-1e16=1, D(I(s))=s, 3-Replica BFT Consensus)\n");
}

/* =========================================================================
 * Test 8 (Wave 3): Static Anti-Run-Away DBSP Recursion Guard
 *   - Stratified acyclic DAG with negation -> SAFE (max_stratum == 1)
 *   - Cyclic positive recursion WITH DISTINCT -> SAFE
 *   - Cyclic positive recursion WITHOUT DISTINCT -> REJECTED (MISSING_DISTINCT)
 *   - Mutual cycle A<->B with extra unguarded self-loop A->A -> REJECTED
 *   - Unstratified non-monotone cycle without finite rank -> REJECTED (UNSTRATIFIED_NEG)
 *   - Non-monotone cycle WITH finite decreasing rank bound -> SAFE
 * ========================================================================= */

static void test_anti_runaway_recursion_guard(void) {
    ZcDbspRecQuerySpec spec;
    ZcDbspRecVerifyReport rep;

    /* 8a. Stratified acyclic query: 0 -neg-> 1 -pos-> 2 -neg-> 3 (max_stratum == 2) */
    zc_dbsp_rec_spec_init(&spec, 4u);
    assert(zc_dbsp_rec_spec_add_edge(&spec, 0u, 1u, ZC_DBSP_EDGE_NON_MONOTONE) == ZC_DBSP_OK);
    assert(zc_dbsp_rec_spec_add_edge(&spec, 1u, 2u, ZC_DBSP_EDGE_POSITIVE) == ZC_DBSP_OK);
    assert(zc_dbsp_rec_spec_add_edge(&spec, 2u, 3u, ZC_DBSP_EDGE_NON_MONOTONE) == ZC_DBSP_OK);
    assert(zc_dbsp_verify_recursion_safe(&spec, &rep) == ZC_DBSP_REC_SAFE);
    assert(rep.scc_count == 4u && rep.cyclic_scc_count == 0u && rep.max_stratum == 2u);
    assert(rep.node_stratum[0] == 0u && rep.node_stratum[1] == 1u &&
           rep.node_stratum[2] == 1u && rep.node_stratum[3] == 2u);

    /* 8b. Transitive closure Reach -> Reach WITHOUT DISTINCT -> REJECTED! */
    zc_dbsp_rec_spec_init(&spec, 2u);
    assert(zc_dbsp_rec_spec_add_edge(&spec, 0u, 1u, ZC_DBSP_EDGE_POSITIVE) == ZC_DBSP_OK);
    assert(zc_dbsp_rec_spec_add_edge(&spec, 1u, 1u, ZC_DBSP_EDGE_POSITIVE) == ZC_DBSP_OK);
    assert(zc_dbsp_verify_recursion_safe(&spec, &rep) == ZC_DBSP_REC_ERR_MISSING_DISTINCT);
    assert(rep.offending_node == 1u);

    /* 8c. Adding DISTINCT on node 1 makes Reach -> Reach SAFE! */
    spec.node_has_distinct[1] = true;
    assert(zc_dbsp_verify_recursion_safe(&spec, &rep) == ZC_DBSP_REC_SAFE);
    assert(rep.cyclic_scc_count == 1u && rep.max_stratum == 0u);

    /* 8d. Mutual recursion 0 <-> 1: DISTINCT on 1 breaks 0<->1 -> SAFE;
     *     adding unguarded self-loop 0->0 -> REJECTED on node 0! */
    zc_dbsp_rec_spec_init(&spec, 2u);
    assert(zc_dbsp_rec_spec_add_edge(&spec, 0u, 1u, ZC_DBSP_EDGE_POSITIVE) == ZC_DBSP_OK);
    assert(zc_dbsp_rec_spec_add_edge(&spec, 1u, 0u, ZC_DBSP_EDGE_POSITIVE) == ZC_DBSP_OK);
    spec.node_has_distinct[1] = true;
    assert(zc_dbsp_verify_recursion_safe(&spec, &rep) == ZC_DBSP_REC_SAFE);

    assert(zc_dbsp_rec_spec_add_edge(&spec, 0u, 0u, ZC_DBSP_EDGE_POSITIVE) == ZC_DBSP_OK);
    assert(zc_dbsp_verify_recursion_safe(&spec, &rep) == ZC_DBSP_REC_ERR_MISSING_DISTINCT);
    assert(rep.offending_node == 0u);

    /* 8e. Unstratified non-monotone cycle 0 -neg-> 1 -pos-> 0 WITHOUT finite rank -> REJECTED! */
    zc_dbsp_rec_spec_init(&spec, 2u);
    assert(zc_dbsp_rec_spec_add_edge(&spec, 0u, 1u, ZC_DBSP_EDGE_NON_MONOTONE) == ZC_DBSP_OK);
    assert(zc_dbsp_rec_spec_add_edge(&spec, 1u, 0u, ZC_DBSP_EDGE_POSITIVE) == ZC_DBSP_OK);
    spec.node_has_distinct[0] = true;
    spec.node_has_distinct[1] = true;
    assert(zc_dbsp_verify_recursion_safe(&spec, &rep) == ZC_DBSP_REC_ERR_UNSTRATIFIED_NEG);

    /* 8f. Same non-monotone cycle WITH explicit finite decreasing rank bound on SCC -> SAFE! */
    spec.node_has_finite_rank[0] = true;
    spec.node_rank_bound[0]      = 16u;
    spec.node_has_finite_rank[1] = true;
    spec.node_rank_bound[1]      = 16u;
    assert(zc_dbsp_verify_recursion_safe(&spec, &rep) == ZC_DBSP_REC_SAFE);
    assert(rep.cyclic_scc_count == 1u);

    /* 8g. Invalid spec fail-closed */
    assert(zc_dbsp_verify_recursion_safe(NULL, &rep) == ZC_DBSP_REC_ERR_INVALID_SPEC);
    zc_dbsp_rec_spec_init(&spec, 0u);
    assert(zc_dbsp_verify_recursion_safe(&spec, &rep) == ZC_DBSP_REC_ERR_INVALID_SPEC);

    printf("[PASS] Test 8: Static Anti-Run-Away DBSP Recursion Guard (SCC Stratification, DISTINCT Cut, Non-Monotone Rank)\n");
}

/* =========================================================================
 * Real Honest C11 -O3 Benchmarks vs Full From-Scratch Recomputation
 * ========================================================================= */

/* Static zero-malloc backing arrays for all 4 benchmarks */
#define BENCH_GS_ROWS      100000u
#define BENCH_GS_GROUPS    1024u
#define BENCH_JOIN_N       8192u
#define BENCH_JOIN_BUCKETS 16384u
#define BENCH_JOIN_OUT_CAP 65536u
#define BENCH_REACH_NODES  16384u
#define BENCH_REACH_EDGES  65536u
#define BENCH_TBL_ROWS     65536u

static uint64_t            g_gs_keys[BENCH_GS_ROWS];
static int64_t             g_gs_vals[BENCH_GS_ROWS];
static ZcDbspGroupAggEntry g_gs_inc_buf[2048];
static ZcDbspGroupAggEntry g_gs_ref_buf[2048];

static ZcDbspJoinTuple     g_join_a[BENCH_JOIN_N];
static ZcDbspJoinTuple     g_join_b[BENCH_JOIN_N];
static uint32_t            g_jb_a[BENCH_JOIN_BUCKETS];
static uint32_t            g_jb_b[BENCH_JOIN_BUCKETS];
static ZcDbspJoinNode      g_jn_a[BENCH_JOIN_N * 2u];
static ZcDbspJoinNode      g_jn_b[BENCH_JOIN_N * 2u];
static ZcDbspJoinOutEntry  g_jout_delta[1024];
static uint32_t            g_jref_buckets[BENCH_JOIN_BUCKETS];
static ZcDbspJoinNode      g_jref_nodes[BENCH_JOIN_N * 2u];

static uint8_t             g_reach_backing[4u * 1024u * 1024u];
static uint8_t             g_bfs_vis[BENCH_REACH_NODES];
static uint32_t            g_bfs_q[BENCH_REACH_NODES];

typedef struct AoSEntity {
    int64_t  hp;
    int64_t  vx;
    int64_t  x;
    uint32_t is_alive;
    uint32_t pad;
} AoSEntity;

static AoSEntity           g_aos_entities[BENCH_TBL_ROWS];
static uint8_t             g_tbl_backing[6u * 1024u * 1024u];
static uint8_t             g_snap_backing[6u * 1024u * 1024u];
static uint8_t             g_patch_backing[4u * 1024u * 1024u];
static ZcRowHandle         g_tbl_handles[BENCH_TBL_ROWS];

static volatile int64_t    g_bench_sink = 0;

static void run_benchmarks(void) {
    printf("\n=== ZC 2.0 Real Honest Benchmarks (C11 -O3, 0 malloc) ===\n");

    /* ---------------------------------------------------------------------
     * Benchmark 1: group_by + sum on 100,000 rows, |Δ| = 16 updates/tick
     * --------------------------------------------------------------------- */
    {
        ZcDbspGroupSum gs_inc, gs_ref;
        ZcDbspGroupDelta deltas[32];
        const uint32_t TICKS = 200u;

        assert(zc_dbsp_group_sum_init(&gs_inc, g_gs_inc_buf, 2048u) == ZC_DBSP_OK);
        assert(zc_dbsp_group_sum_init(&gs_ref, g_gs_ref_buf, 2048u) == ZC_DBSP_OK);

        for (uint32_t i = 0u; i < BENCH_GS_ROWS; ++i) {
            g_gs_keys[i] = (uint64_t)(i % BENCH_GS_GROUPS);
            g_gs_vals[i] = (int64_t)((i * 17u) % 1000u);
            assert(zc_dbsp_group_sum_apply_one(&gs_inc, g_gs_keys[i], g_gs_vals[i], 1) == ZC_DBSP_OK);
        }

        uint64_t t0 = now_ns();
        for (uint32_t t = 0u; t < TICKS; ++t) {
            for (uint32_t u = 0u; u < 16u; ++u) {
                uint32_t rid = (t * 997u + u * 6131u) % BENCH_GS_ROWS;
                int64_t  nv  = g_gs_vals[rid] + 3;
                deltas[u * 2u].group_key     = g_gs_keys[rid];
                deltas[u * 2u].value         = g_gs_vals[rid];
                deltas[u * 2u].weight        = -1;
                deltas[u * 2u + 1u].group_key = g_gs_keys[rid];
                deltas[u * 2u + 1u].value     = nv;
                deltas[u * 2u + 1u].weight    = 1;
                g_gs_vals[rid] = nv;
            }
            assert(zc_dbsp_group_sum_step(&gs_inc, deltas, 32u) == ZC_DBSP_OK);
            g_bench_sink += zc_dbsp_group_sum_get_sum(&gs_inc, t % BENCH_GS_GROUPS);
        }
        uint64_t t1 = now_ns();

        /* Full C11 recomputation baseline (exact same 100,000 rows x TICKS) */
        uint64_t t2 = now_ns();
        for (uint32_t t = 0u; t < TICKS; ++t) {
            static int64_t full_sums[BENCH_GS_GROUPS];
            memset(full_sums, 0, sizeof(full_sums));
            for (uint32_t i = 0u; i < BENCH_GS_ROWS; ++i) {
                full_sums[g_gs_keys[i]] += g_gs_vals[i];
            }
            g_bench_sink += full_sums[t % BENCH_GS_GROUPS];
        }
        uint64_t t3 = now_ns();

        /* Spot-check exactness against full recompute after all 200 ticks */
        zc_dbsp_group_sum_clear(&gs_ref);
        for (uint32_t i = 0u; i < BENCH_GS_ROWS; ++i) {
            assert(zc_dbsp_group_sum_apply_one(&gs_ref, g_gs_keys[i], g_gs_vals[i], 1) == ZC_DBSP_OK);
        }
        assert(zc_dbsp_group_sum_equal(&gs_inc, &gs_ref));

        uint64_t inc_ns  = (t1 > t0) ? (t1 - t0) : 1u;
        uint64_t full_ns = (t3 > t2) ? (t3 - t2) : 1u;
        uint64_t sx10    = (full_ns * 10u) / inc_ns;
        printf(
            "  [BENCH 1] group_by+sum (100k rows, |d|=16, 200 ticks): "
            "DBSP=%" PRIu64 " us vs Full=%" PRIu64 " us => %" PRIu64 ".%" PRIu64 "x speedup (exact)\n",
            inc_ns / 1000u, full_ns / 1000u, sx10 / 10u, sx10 % 10u
        );
    }

    /* ---------------------------------------------------------------------
     * Benchmark 2: Equi-Join A(8,192) ⋈ B(8,192) with |Δ| = 8 updates/tick
     * --------------------------------------------------------------------- */
    {
        ZcDbspJoinState jst;
        ZcDbspJoinOut   jdelta;
        ZcDbspJoinTuple da[8], db[8];
        const uint32_t TICKS = 100u;

        assert(zc_dbsp_join_state_init(
            &jst, g_jb_a, BENCH_JOIN_BUCKETS, g_jn_a, BENCH_JOIN_N * 2u,
            g_jb_b, BENCH_JOIN_BUCKETS, g_jn_b, BENCH_JOIN_N * 2u
        ) == ZC_DBSP_OK);
        assert(zc_dbsp_join_out_init(&jdelta, g_jout_delta, 1024u) == ZC_DBSP_OK);

        for (uint32_t i = 0u; i < BENCH_JOIN_N; ++i) {
            g_join_a[i].join_key = (uint64_t)(i % 4096u);
            g_join_a[i].row_id   = (uint64_t)i;
            g_join_a[i].weight   = 1;
            g_join_b[i].join_key = (uint64_t)(i % 4096u);
            g_join_b[i].row_id   = (uint64_t)(100000u + i);
            g_join_b[i].weight   = 1;
            assert(zc_dbsp_join_index_apply(&jst.idx_a, g_join_a[i].join_key, g_join_a[i].row_id, 1) == ZC_DBSP_OK);
            assert(zc_dbsp_join_index_apply(&jst.idx_b, g_join_b[i].join_key, g_join_b[i].row_id, 1) == ZC_DBSP_OK);
        }

        uint64_t t0 = now_ns();
        for (uint32_t t = 0u; t < TICKS; ++t) {
            for (uint32_t u = 0u; u < 4u; ++u) {
                uint32_t ia = (t * 73u + u * 251u) % BENCH_JOIN_N;
                uint32_t ib = (t * 97u + u * 317u) % BENCH_JOIN_N;
                uint64_t nk = (uint64_t)((t * 13u + u * 59u) % 4096u);
                da[u * 2u]          = g_join_a[ia];
                da[u * 2u].weight   = -1;
                g_join_a[ia].join_key = nk;
                da[u * 2u + 1u]     = g_join_a[ia];
                da[u * 2u + 1u].weight = 1;

                db[u * 2u]          = g_join_b[ib];
                db[u * 2u].weight   = -1;
                g_join_b[ib].join_key = nk;
                db[u * 2u + 1u]     = g_join_b[ib];
                db[u * 2u + 1u].weight = 1;
            }
            assert(zc_dbsp_join_step(&jst, da, 8u, db, 8u, &jdelta) == ZC_DBSP_OK);
            g_bench_sink += (int64_t)zc_dbsp_join_out_nnz(&jdelta);
        }
        uint64_t t1 = now_ns();

        /* Full C11 hash-join recomputation baseline (rebuild hash on B + probe all A) */
        uint64_t t2 = now_ns();
        for (uint32_t t = 0u; t < TICKS; ++t) {
            ZcDbspJoinIndex ref_b;
            uint64_t matches = 0u;
            assert(zc_dbsp_join_index_init(
                &ref_b, g_jref_buckets, BENCH_JOIN_BUCKETS, g_jref_nodes, BENCH_JOIN_N * 2u
            ) == ZC_DBSP_OK);
            for (uint32_t i = 0u; i < BENCH_JOIN_N; ++i) {
                assert(zc_dbsp_join_index_apply(&ref_b, g_join_b[i].join_key, g_join_b[i].row_id, 1) == ZC_DBSP_OK);
            }
            for (uint32_t i = 0u; i < BENCH_JOIN_N; ++i) {
                uint32_t hb  = (uint32_t)(zc_dbsp_hash64(g_join_a[i].join_key) & ref_b.bucket_mask);
                uint32_t cur = ref_b.buckets[hb];
                while (cur != ZC_DBSP_NULL_IDX) {
                    if (ref_b.nodes[cur].join_key == g_join_a[i].join_key) {
                        matches++;
                    }
                    cur = ref_b.nodes[cur].next;
                }
            }
            g_bench_sink += (int64_t)matches;
        }
        uint64_t t3 = now_ns();

        uint64_t inc_ns  = (t1 > t0) ? (t1 - t0) : 1u;
        uint64_t full_ns = (t3 > t2) ? (t3 - t2) : 1u;
        uint64_t sx10    = (full_ns * 10u) / inc_ns;
        printf(
            "  [BENCH 2] Leibniz Join (8192x8192, |d|=8, 100 ticks): "
            "DBSP=%" PRIu64 " us vs Full=%" PRIu64 " us => %" PRIu64 ".%" PRIu64 "x speedup (exact)\n",
            inc_ns / 1000u, full_ns / 1000u, sx10 / 10u, sx10 % 10u
        );
    }

    /* ---------------------------------------------------------------------
     * Benchmark 3: Recursive Reachability on 16,384-node graph, 1 edge toggle
     * --------------------------------------------------------------------- */
    {
        ZcDbspReachState st;
        const uint32_t TICKS = 200u;

        assert(zc_dbsp_reach_required_bytes(BENCH_REACH_NODES, BENCH_REACH_EDGES) <= sizeof(g_reach_backing));
        assert(zc_dbsp_reach_init(&st, BENCH_REACH_NODES, BENCH_REACH_EDGES, g_reach_backing, sizeof(g_reach_backing)) == ZC_DBSP_OK);
        assert(zc_dbsp_reach_set_root(&st, 0u, true, NULL) == ZC_DBSP_OK);

        /* Build a 16,384-node binary tree + cross edges (32,766 edges) */
        for (uint32_t i = 0u; i < BENCH_REACH_NODES; ++i) {
            uint32_t l = i * 2u + 1u;
            uint32_t r = i * 2u + 2u;
            if (l < BENCH_REACH_NODES) {
                assert(zc_dbsp_reach_add_edge(&st, i, l, NULL) == ZC_DBSP_OK);
            }
            if (r < BENCH_REACH_NODES) {
                assert(zc_dbsp_reach_add_edge(&st, i, r, NULL) == ZC_DBSP_OK);
            }
            if (i + 37u < BENCH_REACH_NODES && (i & 3u) == 0u) {
                assert(zc_dbsp_reach_add_edge(&st, i, i + 37u, NULL) == ZC_DBSP_OK);
            }
        }
        assert(zc_dbsp_reach_count(&st) == BENCH_REACH_NODES);

        /* Benchmark incremental remove + re-insert of a subtree bridge edge (depth ~10, cone ~15 nodes) */
        uint64_t t0 = now_ns();
        for (uint32_t t = 0u; t < TICKS; ++t) {
            uint32_t parent = 1024u + (t % 512u);
            uint32_t child  = parent * 2u + 1u;
            assert(zc_dbsp_reach_remove_edge(&st, parent, child, NULL) == ZC_DBSP_OK);
            g_bench_sink += (int64_t)zc_dbsp_reach_count(&st);
            assert(zc_dbsp_reach_add_edge(&st, parent, child, NULL) == ZC_DBSP_OK);
            g_bench_sink += (int64_t)zc_dbsp_reach_count(&st);
        }
        uint64_t t1 = now_ns();

        /* Full C11 BFS from scratch over the exact same graph (2 * TICKS recomputes) */
        uint64_t t2 = now_ns();
        for (uint32_t t = 0u; t < TICKS * 2u; ++t) {
            uint32_t qh = 0u, qt = 0u, cnt = 0u;
            memset(g_bfs_vis, 0, BENCH_REACH_NODES);
            g_bfs_vis[0] = 1u;
            g_bfs_q[qt++] = 0u;
            cnt = 1u;
            while (qh < qt) {
                uint32_t u  = g_bfs_q[qh++];
                uint32_t ei = st.out_head[u];
                while (ei != ZC_DBSP_NULL_IDX) {
                    uint32_t v = st.edges[ei].dst;
                    if (!g_bfs_vis[v]) {
                        g_bfs_vis[v] = 1u;
                        g_bfs_q[qt++] = v;
                        cnt++;
                    }
                    ei = st.edges[ei].out_next;
                }
            }
            g_bench_sink += (int64_t)cnt;
        }
        uint64_t t3 = now_ns();

        uint64_t inc_ns  = (t1 > t0) ? (t1 - t0) : 1u;
        uint64_t full_ns = (t3 > t2) ? (t3 - t2) : 1u;
        uint64_t sx10    = (full_ns * 10u) / inc_ns;
        printf(
            "  [BENCH 3] Recursive Reach (16k nodes, 1 edge toggle, 200x2 ops): "
            "DBSP=%" PRIu64 " us vs FullBFS=%" PRIu64 " us => %" PRIu64 ".%" PRIu64 "x speedup (exact)\n",
            inc_ns / 1000u, full_ns / 1000u, sx10 / 10u, sx10 % 10u
        );
    }

    /* ---------------------------------------------------------------------
     * Benchmark 4: ZcStateTable Partitioned Alive Scan vs AoS if(is_alive)
     *              + Snapshot / Diff / Restore Timing
     * --------------------------------------------------------------------- */
    {
        const ZcColDesc cols[3] = {
            { sizeof(int64_t), 8u }, /* hp */
            { sizeof(int64_t), 8u }, /* vx */
            { sizeof(int64_t), 8u }, /* x */
        };
        ZcStateTable    tbl;
        ZcTableSnapshot snap;
        ZcTablePatch    patch;
        const uint32_t  SCAN_ITERS = 200u;

        assert(zc_table_required_bytes(BENCH_TBL_ROWS, 2u, 3u, cols) <= sizeof(g_tbl_backing));
        assert(zc_table_patch_required_bytes(BENCH_TBL_ROWS, 2u, 2048u) <= sizeof(g_patch_backing));
        assert(zc_table_init(&tbl, BENCH_TBL_ROWS, 2u, 3u, cols, g_tbl_backing, sizeof(g_tbl_backing)) == ZC_TABLE_OK);
        assert(zc_table_patch_init(&patch, BENCH_TBL_ROWS, 2u, 2048u, g_patch_backing, sizeof(g_patch_backing)) == ZC_TABLE_OK);

        /* 25% Alive (16,384), 75% Dead (49,152) scattered across AoS vs contiguous in ZcStateTable */
        for (uint32_t i = 0u; i < BENCH_TBL_ROWS; ++i) {
            uint32_t is_alive = ((i & 3u) == 0u) ? 1u : 0u;
            uint32_t st       = is_alive ? 0u : 1u;
            int64_t  hp       = is_alive ? 100 : 0;
            int64_t  vx       = (int64_t)(i & 15u) + 1;
            int64_t  x        = (int64_t)i;

            g_aos_entities[i].hp       = hp;
            g_aos_entities[i].vx       = vx;
            g_aos_entities[i].x        = x;
            g_aos_entities[i].is_alive = is_alive;
            g_aos_entities[i].pad      = 0u;

            assert(zc_table_spawn(&tbl, st, &g_tbl_handles[i]) == ZC_TABLE_OK);
            assert(zc_table_set_i64(&tbl, g_tbl_handles[i], 0u, hp) == ZC_TABLE_OK);
            assert(zc_table_set_i64(&tbl, g_tbl_handles[i], 1u, vx) == ZC_TABLE_OK);
            assert(zc_table_set_i64(&tbl, g_tbl_handles[i], 2u, x) == ZC_TABLE_OK);
        }

        /* Partitioned branchless SoA scan over Alive (state 0, 16,384 contiguous rows) */
        uint32_t alive_n = zc_table_state_count(&tbl, 0u);
        int64_t *vx_arr  = (int64_t *)zc_table_col_ptr(&tbl, 0u, 1u);
        int64_t *x_arr   = (int64_t *)zc_table_col_ptr(&tbl, 0u, 2u);

        uint64_t t0 = now_ns();
        for (uint32_t it = 0u; it < SCAN_ITERS; ++it) {
            for (uint32_t i = 0u; i < alive_n; ++i) {
                x_arr[i] += vx_arr[i];
            }
        }
        uint64_t t1 = now_ns();
        g_bench_sink += x_arr[alive_n - 1u];

        /* Traditional AoS scan with `if (is_alive)` over all 65,536 rows */
        uint64_t t2 = now_ns();
        for (uint32_t it = 0u; it < SCAN_ITERS; ++it) {
            for (uint32_t i = 0u; i < BENCH_TBL_ROWS; ++i) {
                if (g_aos_entities[i].is_alive) {
                    g_aos_entities[i].x += g_aos_entities[i].vx;
                }
            }
        }
        uint64_t t3 = now_ns();
        g_bench_sink += g_aos_entities[BENCH_TBL_ROWS - 4u].x;

        uint64_t soa_ns = (t1 > t0) ? (t1 - t0) : 1u;
        uint64_t aos_ns = (t3 > t2) ? (t3 - t2) : 1u;
        uint64_t sx10   = (aos_ns * 10u) / soa_ns;
        printf(
            "  [BENCH 4a] ZcStateTable Alive Scan (16k/65k, 200 iters): "
            "PartitionedSoA=%" PRIu64 " us vs AoS(if is_alive)=%" PRIu64 " us => %" PRIu64 ".%" PRIu64 "x speedup\n",
            soa_ns / 1000u, aos_ns / 1000u, sx10 / 10u, sx10 % 10u
        );

        /* Snapshot / Diff (16 mutated rows) / Restore timing */
        uint64_t ts0 = now_ns();
        assert(zc_table_snapshot_and_clear_dirty(&tbl, &snap, g_snap_backing, sizeof(g_snap_backing)) == ZC_TABLE_OK);
        uint64_t ts1 = now_ns();

        for (uint32_t u = 0u; u < 16u; ++u) {
            assert(zc_table_set_i64(&tbl, g_tbl_handles[u * 4u], 0u, 777) == ZC_TABLE_OK);
        }
        uint64_t td0 = now_ns();
        assert(zc_table_diff(&snap, &tbl, &patch) == ZC_TABLE_OK);
        uint64_t td1 = now_ns();

        uint64_t tr0 = now_ns();
        assert(zc_table_restore(&tbl, &snap) == ZC_TABLE_OK);
        uint64_t tr1 = now_ns();

        assert(patch.cell_delta_count == 16u);
        printf(
            "  [BENCH 4b] First-Class Time (65k rows, %" PRIu64 " KB arena): "
            "snapshot=%" PRIu64 " us, sparse_diff(16)=%" PRIu64 " us (cells=%u), restore=%" PRIu64 " us\n",
            (uint64_t)(tbl.arena_bytes / 1024u),
            (ts1 - ts0) / 1000u,
            (td1 - td0) / 1000u,
            patch.cell_delta_count,
            (tr1 - tr0) / 1000u
        );
    }
}

int main(int argc, char **argv) {
    bool do_bench = false;
    for (int i = 1; i < argc; ++i) {
        if (strcmp(argv[i], "--bench") == 0) {
            do_bench = true;
        }
    }

    test_zset_and_streams();
    test_linear_operators_100tick_oracle();
    test_leibniz_join_100tick_oracle();
    test_recursive_reachability_oracle();
    test_minmax_100tick_oracle();
    test_state_table_and_first_class_time();
    test_kulisch_abelian_dbsp_and_bft_consensus();
    test_anti_runaway_recursion_guard();

    if (do_bench) {
        run_benchmarks();
    }

    printf("ALL ZC 2.0 DBSP & StateTable C11 tests PASSED.\n");
    return 0;
}
