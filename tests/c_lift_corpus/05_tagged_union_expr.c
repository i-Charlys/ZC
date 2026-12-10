/*
 * 05_tagged_union_expr.c
 *
 * Real-world C11 library benchmark:
 *   - Discriminant-tagged union AST evaluator (ExprKind enum + Expr tagged union)
 *   - Structured `goto cleanup;` resource/state finalization on normal & error paths
 *   - Type-erased `void *ctx` callback filter (`FilterFn`, `count_matching`) with
 *     3 distinct context structs (range filter, modulo filter, stateful accumulator)
 *
 * Verifies:
 *   - Complex multi-level AST/DAG evaluation (K_INT, K_ADD, K_MUL, K_NEG)
 *   - Error paths via `goto cleanup;`: negative root, OOB child, invalid tag, cycle/depth
 *   - Verified cleanup execution count on EVERY normal and error invocation
 *   - 4,096-expression batch evaluation + callback filtering + multi-pass stress benchmark
 */

#include <stdint.h>
#include <stddef.h>
#include <stdio.h>

#define EXPR_MAX_DEPTH   64
#define EXPR_BATCH_COUNT 4096u
#define EXPR_STRESS_PASS 64u

typedef enum {
    K_INT = 0,
    K_ADD = 1,
    K_MUL = 2,
    K_NEG = 3
} ExprKind;

typedef struct {
    ExprKind kind;
    union {
        int64_t imm;
        struct {
            int32_t lhs;
            int32_t rhs;
        } bin;
        int32_t child;
    } u;
} Expr;

typedef int (*FilterFn)(int64_t, void *);

typedef struct {
    int64_t lo;
    int64_t hi;
} RangeCtx;

typedef struct {
    int64_t divisor;
    int64_t rem;
} ModCtx;

typedef struct {
    int64_t threshold;
    int64_t sum_matching;
    int64_t max_seen;
} AccumCtx;

typedef struct {
    int32_t total_evals;
    int32_t total_cleanups;
    int32_t total_nodes_visited;
} EvalStats;

static int64_t g_batch_results[EXPR_BATCH_COUNT];

static int eval_expr_rec(
    const Expr *nodes,
    int32_t count,
    int32_t idx,
    int32_t depth,
    int64_t *out_val,
    int32_t *visited
) {
    if (idx < 0 || idx >= count) {
        return -1;
    }
    if (depth > EXPR_MAX_DEPTH) {
        return -2;
    }
    (*visited)++;

    const Expr *e = &nodes[idx];
    switch (e->kind) {
        case K_INT:
            *out_val = e->u.imm;
            return 0;
        case K_NEG: {
            int64_t child_val = 0;
            int rc = eval_expr_rec(nodes, count, e->u.child, depth + 1, &child_val, visited);
            if (rc != 0) {
                return rc;
            }
            *out_val = -child_val;
            return 0;
        }
        case K_ADD: {
            int64_t lv = 0;
            int64_t rv = 0;
            int rc = eval_expr_rec(nodes, count, e->u.bin.lhs, depth + 1, &lv, visited);
            if (rc != 0) {
                return rc;
            }
            rc = eval_expr_rec(nodes, count, e->u.bin.rhs, depth + 1, &rv, visited);
            if (rc != 0) {
                return rc;
            }
            *out_val = lv + rv;
            return 0;
        }
        case K_MUL: {
            int64_t lv = 0;
            int64_t rv = 0;
            int rc = eval_expr_rec(nodes, count, e->u.bin.lhs, depth + 1, &lv, visited);
            if (rc != 0) {
                return rc;
            }
            rc = eval_expr_rec(nodes, count, e->u.bin.rhs, depth + 1, &rv, visited);
            if (rc != 0) {
                return rc;
            }
            *out_val = lv * rv;
            return 0;
        }
        default:
            return -3;
    }
}

static int eval_expr_pool(
    const Expr *nodes,
    int32_t count,
    int32_t root_idx,
    int64_t *out_val,
    EvalStats *stats
) {
    int rc = 0;
    int32_t visited = 0;
    int64_t result = 0;

    stats->total_evals++;

    if (nodes == NULL || out_val == NULL || count <= 0) {
        rc = -4;
        goto cleanup;
    }
    if (root_idx < 0 || root_idx >= count) {
        rc = -1;
        goto cleanup;
    }

    rc = eval_expr_rec(nodes, count, root_idx, 0, &result, &visited);
    if (rc != 0) {
        goto cleanup;
    }

    *out_val = result;

cleanup:
    if (rc != 0 && out_val != NULL) {
        *out_val = 0;
    }
    stats->total_nodes_visited += visited;
    stats->total_cleanups++;
    return rc;
}

static size_t count_matching(const int64_t *arr, size_t n, FilterFn pred, void *ctx) {
    size_t matched = 0u;
    for (size_t i = 0u; i < n; i++) {
        if (pred(arr[i], ctx) != 0) {
            matched++;
        }
    }
    return matched;
}

static int pred_in_range(int64_t x, void *ctx) {
    const RangeCtx *r = (const RangeCtx *)ctx;
    return (x >= r->lo && x <= r->hi) ? 1 : 0;
}

static int pred_mod_eq(int64_t x, void *ctx) {
    const ModCtx *m = (const ModCtx *)ctx;
    int64_t r = x % m->divisor;
    if (r < 0) {
        r += m->divisor;
    }
    return (r == m->rem) ? 1 : 0;
}

static int pred_above_and_accum(int64_t x, void *ctx) {
    AccumCtx *a = (AccumCtx *)ctx;
    if (x > a->threshold) {
        a->sum_matching += x;
        if (x > a->max_seen) {
            a->max_seen = x;
        }
        return 1;
    }
    return 0;
}

static Expr make_int(int64_t imm) {
    Expr e;
    e.kind = K_INT;
    e.u.imm = imm;
    return e;
}

static Expr make_bin(ExprKind kind, int32_t lhs, int32_t rhs) {
    Expr e;
    e.kind = kind;
    e.u.bin.lhs = lhs;
    e.u.bin.rhs = rhs;
    return e;
}

static Expr make_neg(int32_t child) {
    Expr e;
    e.kind = K_NEG;
    e.u.child = child;
    return e;
}

int main(void) {
    EvalStats stats;
    stats.total_evals = 0;
    stats.total_cleanups = 0;
    stats.total_nodes_visited = 0;

    /* 1. Multi-level AST/DAG: -((3 + 7) * (11 + -(2 * 4))) = -(10 * 3) = -30
     * Plus shared subexpression DAG node: ((3 + 7) * (3 + 7)) + (-30) = 70 */
    Expr ast[11];
    ast[0] = make_int(3);
    ast[1] = make_int(7);
    ast[2] = make_bin(K_ADD, 0, 1);          /* 10 */
    ast[3] = make_int(11);
    ast[4] = make_int(2);
    ast[5] = make_int(4);
    ast[6] = make_bin(K_MUL, 4, 5);          /* 8 */
    ast[7] = make_neg(6);                    /* -8 */
    ast[8] = make_bin(K_ADD, 3, 7);          /* 3 */
    ast[9] = make_bin(K_MUL, 2, 8);          /* 30 */
    ast[10] = make_neg(9);                   /* -30 */

    int64_t v_ast = 0;
    int rc_ast = eval_expr_pool(ast, 11, 10, &v_ast, &stats);
    if (rc_ast != 0 || v_ast != -30) {
        printf("FAIL ast eval rc=%d val=%lld\n", rc_ast, (long long)v_ast);
        return 1;
    }

    /* Shared DAG reuse of node 2 (value 10): 10*10 + (-30) = 70 */
    Expr dag[13];
    for (int32_t i = 0; i < 11; i++) {
        dag[i] = ast[i];
    }
    dag[11] = make_bin(K_MUL, 2, 2);         /* 100 */
    dag[12] = make_bin(K_ADD, 11, 10);       /* 70 */

    int64_t v_dag = 0;
    int rc_dag = eval_expr_pool(dag, 13, 12, &v_dag, &stats);
    if (rc_dag != 0 || v_dag != 70) {
        printf("FAIL dag eval rc=%d val=%lld\n", rc_dag, (long long)v_dag);
        return 2;
    }

    /* 2. Error paths triggering `goto cleanup;` */
    int64_t err_val = 999;
    int rc_neg_root = eval_expr_pool(ast, 11, -1, &err_val, &stats);
    if (rc_neg_root != -1 || err_val != 0) {
        printf("FAIL neg_root\n");
        return 3;
    }

    Expr bad_oob[2];
    bad_oob[0] = make_int(5);
    bad_oob[1] = make_bin(K_ADD, 0, 99);
    err_val = 999;
    int rc_oob = eval_expr_pool(bad_oob, 2, 1, &err_val, &stats);
    if (rc_oob != -1 || err_val != 0) {
        printf("FAIL oob\n");
        return 4;
    }

    Expr bad_cycle[2];
    bad_cycle[0] = make_neg(1);
    bad_cycle[1] = make_neg(0);
    err_val = 999;
    int rc_cycle = eval_expr_pool(bad_cycle, 2, 0, &err_val, &stats);
    if (rc_cycle != -2 || err_val != 0) {
        printf("FAIL cycle\n");
        return 5;
    }

    Expr bad_tag[1];
    bad_tag[0].kind = (ExprKind)99;
    bad_tag[0].u.imm = 0;
    err_val = 999;
    int rc_tag = eval_expr_pool(bad_tag, 1, 0, &err_val, &stats);
    if (rc_tag != -3 || err_val != 0) {
        printf("FAIL bad_tag\n");
        return 6;
    }

    int rc_null = eval_expr_pool(NULL, 0, 0, &err_val, &stats);
    if (rc_null != -4) {
        printf("FAIL null_pool\n");
        return 7;
    }

    /* 3. Batch evaluation of 4,096 expressions + void* ctx callback filters */
    uint32_t rng = 0x517CC1B7u;
    int64_t batch_sum = 0;
    for (size_t i = 0u; i < (size_t)EXPR_BATCH_COUNT; i++) {
        rng = rng * 1664525u + 1013904223u;
        int64_t a = (int64_t)((rng >> 20) & 0xFFu) - 128;
        rng = rng * 1664525u + 1013904223u;
        int64_t b = (int64_t)((rng >> 20) & 0x7Fu) - 64;
        rng = rng * 1664525u + 1013904223u;
        int64_t c = (int64_t)((rng >> 20) & 0x3Fu) - 32;

        Expr pool[7];
        pool[0] = make_int(a);
        pool[1] = make_int(b);
        pool[2] = make_int(c);
        pool[3] = make_bin(K_ADD, 0, 1);     /* a + b */
        pool[4] = make_bin(K_MUL, 3, 2);     /* (a + b) * c */
        pool[5] = make_neg(1);               /* -b */
        pool[6] = make_bin(K_ADD, 4, 5);     /* (a + b) * c - b */

        int64_t v = 0;
        int rc = eval_expr_pool(pool, 7, 6, &v, &stats);
        if (rc != 0) {
            printf("FAIL batch i=%zu\n", i);
            return 8;
        }
        g_batch_results[i] = v;
        batch_sum += v;
    }

    RangeCtx rctx;
    rctx.lo = -500;
    rctx.hi = 500;
    size_t cnt_range = count_matching(g_batch_results, EXPR_BATCH_COUNT, pred_in_range, &rctx);

    ModCtx mctx;
    mctx.divisor = 7;
    mctx.rem = 3;
    size_t cnt_mod = count_matching(g_batch_results, EXPR_BATCH_COUNT, pred_mod_eq, &mctx);

    AccumCtx actx;
    actx.threshold = 1000;
    actx.sum_matching = 0;
    actx.max_seen = -1000000;
    size_t cnt_above = count_matching(g_batch_results, EXPR_BATCH_COUNT, pred_above_and_accum, &actx);

    /* 4. Multi-pass stress loop for stable -O3 benchmarking */
    size_t stress_filter_acc = 0u;
    int64_t stress_eval_acc = 0;
    for (uint32_t pass = 0u; pass < EXPR_STRESS_PASS; pass++) {
        RangeCtx pr;
        pr.lo = -200 - (int64_t)pass * 10;
        pr.hi = 200 + (int64_t)pass * 10;
        stress_filter_acc += count_matching(g_batch_results, EXPR_BATCH_COUNT, pred_in_range, &pr);

        int64_t dv = 0;
        int rc = eval_expr_pool(dag, 13, 12, &dv, &stats);
        if (rc != 0) {
            printf("FAIL stress eval\n");
            return 9;
        }
        stress_eval_acc += dv;
    }

    if (stats.total_evals != stats.total_cleanups) {
        printf("FAIL cleanup mismatch evals=%d cleanups=%d\n",
               stats.total_evals, stats.total_cleanups);
        return 10;
    }

    printf("expr_ast=%lld\n", (long long)v_ast);
    printf("expr_dag=%lld\n", (long long)v_dag);
    printf("expr_err_rcs=%d,%d,%d,%d,%d\n", rc_neg_root, rc_oob, rc_cycle, rc_tag, rc_null);
    printf("expr_cleanup_check=%d/%d\n", stats.total_cleanups, stats.total_evals);
    printf("expr_nodes_visited=%d\n", stats.total_nodes_visited);
    printf("expr_batch_sum=%lld\n", (long long)batch_sum);
    printf("filter_range_cnt=%zu\n", cnt_range);
    printf("filter_mod7_eq3_cnt=%zu\n", cnt_mod);
    printf("filter_above1000_cnt=%zu\n", cnt_above);
    printf("filter_above1000_sum=%lld\n", (long long)actx.sum_matching);
    printf("filter_above1000_max=%lld\n", (long long)actx.max_seen);
    printf("stress_64x_filter=%zu\n", stress_filter_acc);
    printf("stress_64x_eval=%lld\n", (long long)stress_eval_acc);
    return 0;
}
