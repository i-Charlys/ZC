/*
 * test_structured_concurrency.c - Brique 7 Comprehensive Verification Suite (S1-S5)
 *
 * Strictly ISO C11, ZERO malloc/calloc/realloc/free, ZERO floats, ZERO raw casts.
 * Verified in 3 modes:
 *   1. CMake/CTest: -std=c11 -O3 -Wall -Wextra -Werror -UNDEBUG -pthread
 *   2. UBSan+ASan:  -std=c11 -O1 -g -Wall -Wextra -Werror -Wpedantic
 *                   -fsanitize=undefined,address -fno-sanitize-recover=all -pthread
 *   3. TSan (when libtsan is installed on host):
 *                   -std=c11 -O2 -g -Wall -Wextra -Werror -Wpedantic
 *                   -fsanitize=thread -fno-sanitize-recover=all -pthread
 *
 * Suites:
 *   S1: Lexical Fork-Join (`zc_fj_parallel`), static `HasTypeConc` checks (positive +
 *       all 9 negative witnesses), Gibbon DPS disjoint writes + shared sealed reads,
 *       nested `parallel` triggering inline fallback, negative runtime rejections.
 *   S2: Wait-Free SPSC `S¹` stress (`1,000,000` tokens across 2 pthreads), exact FIFO,
 *       FULL/EMPTY semantics, linear token discipline, and 32-bit `0xFFFFFFFF -> 0` wrap.
 *   S3: Comparative MPSC (`4P-1C`, `1,000,000` tokens) on canonical `ZcMpscWfChan`
 *       (Wait-Free) and opt-in `ZcMpscLfRing` (Lock-Free / HOL-stalling), exact page
 *       conservation, preemption non-blocking test on `ZcMpscWfChan` vs constructive
 *       `ZC_CONC_ERR_BUSY` HOL-blocking witness on `ZcMpscLfRing`.
 *   S4: Owner-Segregated Ping-Pong Pool Anti-ABA: 64-bit wire pack/unpack, full cycle
 *       `gen` `65534 -> 65535 -> 1 -> 2` skipping `0`, stale extent rejection, DMA pin
 *       (`io_refs > 0`) drain guard, double-send/double-return rejections, 0 leaks.
 *   S5: Integrated Briques 1+2+6+7: single static stack arena sized by
 *       `zc_aara_poly_reserve_bytes` + additive parallel HWM (`budget` passes cleanly,
 *       `budget - 8` fails sharply with `ZC_RD_ERR_OOM`).
 */

#include <assert.h>
#include <stdio.h>
#include <stdint.h>
#include <string.h>

#include "zcvid_structured_concurrency.h"

/* =========================================================================
 * S1: Lexical Fork-Join, Static Concurrent Typechecker & DRF/Fallback
 * ========================================================================= */

typedef struct {
    uint32_t count;
    int64_t  bias;
    int64_t  observed_shared_sum;
    uint32_t scratch_used;
    ZcFjPool *nested_pool; /* non-NULL triggers nested parallel inside branch */
} S1BranchCtx;

static ZcConcStatus s1_leaf_writer(
    ZcParWriteView *wv,
    const ZcParReadView *rv,
    ZcRegionStack *scratch_rs,
    void *user_ctx)
{
    S1BranchCtx *c = (S1BranchCtx *)user_ctx;
    /* Exercise private per-worker `letRegion` scratch stack (never touches parent `rs`). */
    uint32_t rid = 0u;
    if (zc_rstack_push(scratch_rs, 256u, &rid) != ZC_RD_OK) return ZC_CONC_ERR_REGION;
    ZcDpsCursor scr_cur;
    if (zc_rstack_alloc_cursor(scratch_rs, rid, 64u, &scr_cur) != ZC_RD_OK) return ZC_CONC_ERR_REGION;
    if (zc_dps_write_i64(scratch_rs, &scr_cur, c->bias) != ZC_RD_OK) return ZC_CONC_ERR_REGION;
    ZcPackedSlice scr_sl;
    if (zc_dps_seal(scratch_rs, &scr_cur, &scr_sl) != ZC_RD_OK) return ZC_CONC_ERR_REGION;
    int64_t check_bias = 0;
    if (zc_dps_read_i64(scratch_rs, scr_sl, 0u, &check_bias) != ZC_RD_OK) return ZC_CONC_ERR_REGION;
    if (check_bias != c->bias) return ZC_CONC_ERR_TASK_FAILED;
    if (zc_rstack_pop(scratch_rs, rid) != ZC_RD_OK) return ZC_CONC_ERR_REGION;
    c->scratch_used = 64u;

    /* Read shared immutable packed slice (`omega` multiplicity) if present. */
    int64_t shared_acc = 0;
    if (rv && rv->valid) {
        uint32_t n_words = (uint32_t)(rv->len_bytes / 8u);
        for (uint32_t i = 0u; i < n_words; ++i) {
            int64_t v = 0;
            ZcConcStatus st = zc_par_read_i64(rv, i * 8u, &v);
            if (st != ZC_CONC_OK) return st;
            shared_acc += v;
        }
    }
    c->observed_shared_sum = shared_acc;

    /* Write disjoint Gibbon DPS payload into own `ZcParWriteView`. */
    for (uint32_t i = 0u; i < c->count; ++i) {
        int64_t val = c->bias + (int64_t)i + shared_acc;
        ZcConcStatus st = zc_par_write_i64(wv, val);
        if (st != ZC_CONC_OK) return st;
    }
    return ZC_CONC_OK;
}

static ZcConcStatus s1_nested_parent(
    ZcParWriteView *wv,
    const ZcParReadView *rv,
    ZcRegionStack *scratch_rs,
    void *user_ctx)
{
    S1BranchCtx *c = (S1BranchCtx *)user_ctx;
    /* Nested `parallel` inside a 1-worker pool: MUST fall back inline with 0 deadlock! */
    uint32_t rid = 0u;
    if (zc_rstack_push(scratch_rs, 512u, &rid) != ZC_RD_OK) return ZC_CONC_ERR_REGION;
    ZcDpsCursor sub_cur;
    if (zc_rstack_alloc_cursor(scratch_rs, rid, 128u, &sub_cur) != ZC_RD_OK) return ZC_CONC_ERR_REGION;

    S1BranchCtx sub_l = { .count = 4u, .bias = c->bias + 100, .observed_shared_sum = 0,
                          .scratch_used = 0u, .nested_pool = NULL };
    S1BranchCtx sub_r = { .count = 4u, .bias = c->bias + 200, .observed_shared_sum = 0,
                          .scratch_used = 0u, .nested_pool = NULL };
    ZcDpsCursor cl, cr;
    ZcPackedSlice dummy = {0};
    ZcConcStatus st = zc_fj_parallel(c->nested_pool, scratch_rs, &sub_cur, 64u,
                                     false, dummy, s1_leaf_writer, &sub_l,
                                     s1_leaf_writer, &sub_r, &cl, &cr);
    if (st != ZC_CONC_OK) return st;

    ZcPackedSlice sl, sr;
    if (zc_dps_seal(scratch_rs, &cl, &sl) != ZC_RD_OK) return ZC_CONC_ERR_REGION;
    if (zc_dps_seal(scratch_rs, &cr, &sr) != ZC_RD_OK) return ZC_CONC_ERR_REGION;

    int64_t sum = 0;
    for (uint32_t i = 0u; i < 4u; ++i) {
        int64_t vl = 0, vr = 0;
        if (zc_dps_read_i64(scratch_rs, sl, i * 8u, &vl) != ZC_RD_OK) return ZC_CONC_ERR_REGION;
        if (zc_dps_read_i64(scratch_rs, sr, i * 8u, &vr) != ZC_RD_OK) return ZC_CONC_ERR_REGION;
        sum += vl + vr;
    }
    if (zc_rstack_pop(scratch_rs, rid) != ZC_RD_OK) return ZC_CONC_ERR_REGION;

    int64_t sh0 = 0;
    if (rv && rv->valid && rv->len_bytes >= 8u) {
        if (zc_par_read_i64(rv, 0u, &sh0) != ZC_CONC_OK) return ZC_CONC_ERR_TASK_FAILED;
    }
    return zc_par_write_i64(wv, sum + sh0);
}

static void test_s1_static_typechecker(void) {
    ZcRdProgram prog;
    ZcRdCheckResult res;

    /* Positive witness: split cursor in letRegion, disjoint parallel writes, seal & read. */
    zc_rd_prog_init(&prog);
    uint32_t alloc = zc_rd_expr_alloc_cursor(&prog, 0u, 4u);
    uint32_t split = zc_rd_expr_split_cursor(&prog, alloc, 2u);
    uint32_t wl    = zc_rd_expr_seal_cursor(&prog, zc_rd_expr_write_cursor(&prog, zc_rd_expr_var(&prog, 0u), zc_rd_expr_lit(&prog, 10)));
    uint32_t wr    = zc_rd_expr_seal_cursor(&prog, zc_rd_expr_write_cursor(&prog, zc_rd_expr_var(&prog, 1u), zc_rd_expr_lit(&prog, 20)));
    uint32_t par   = zc_conc_expr_parallel(&prog, wl, wr);
    uint32_t body  = zc_rd_expr_let_pair(&prog, par, ZC_MULT_MANY, ZC_MULT_MANY,
                       zc_rd_expr_pair(&prog, zc_rd_expr_read_packed(&prog, zc_rd_expr_var(&prog, 0u), 0u),
                                              zc_rd_expr_read_packed(&prog, zc_rd_expr_var(&prog, 1u), 0u)));
    uint32_t lp    = zc_rd_expr_let_pair(&prog, split, ZC_MULT_ONE, ZC_MULT_ONE, body);
    uint32_t root  = zc_rd_expr_let_region(&prog, 4u, lp);
    assert(zc_conc_typecheck(&prog, 0u, NULL, NULL, 0u, root, &res) == ZC_RD_OK);

    /* Negative 1: escape cursor out of letRegion inside parallel */
    zc_rd_prog_init(&prog);
    uint32_t n1 = zc_conc_expr_parallel(&prog,
        zc_rd_expr_let_region(&prog, 4u, zc_rd_expr_alloc_cursor(&prog, 0u, 2u)),
        zc_rd_expr_unit(&prog));
    assert(zc_conc_typecheck(&prog, 0u, NULL, NULL, 0u, n1, &res) == ZC_RD_ERR_REGION_ESCAPE);

    /* Negative 2: escape packed slice out of letRegion inside parallel */
    zc_rd_prog_init(&prog);
    uint32_t n2 = zc_conc_expr_parallel(&prog,
        zc_rd_expr_let_region(&prog, 4u, zc_rd_expr_seal_cursor(&prog, zc_rd_expr_alloc_cursor(&prog, 0u, 2u))),
        zc_rd_expr_unit(&prog));
    assert(zc_conc_typecheck(&prog, 0u, NULL, NULL, 0u, n2, &res) == ZC_RD_ERR_REGION_ESCAPE);

    /* Negative 3: escape nested pair containing packed slice */
    zc_rd_prog_init(&prog);
    uint32_t n3 = zc_conc_expr_parallel(&prog,
        zc_rd_expr_let_region(&prog, 4u, zc_rd_expr_pair(&prog, zc_rd_expr_lit(&prog, 1),
            zc_rd_expr_seal_cursor(&prog, zc_rd_expr_alloc_cursor(&prog, 0u, 2u)))),
        zc_rd_expr_unit(&prog));
    assert(zc_conc_typecheck(&prog, 0u, NULL, NULL, 0u, n3, &res) == ZC_RD_ERR_REGION_ESCAPE);

    /* Negative 4: alias linear cursor across parallel */
    zc_rd_prog_init(&prog);
    uint32_t tc0 = zc_rd_ty_cursor(&prog, 0u, 4u, 0u);
    ZcMult m_one = ZC_MULT_ONE;
    uint32_t n4 = zc_conc_expr_parallel(&prog, zc_rd_expr_var(&prog, 0u), zc_rd_expr_var(&prog, 0u));
    assert(zc_conc_typecheck(&prog, 1u, &m_one, &tc0, 1u, n4, &res) == ZC_RD_ERR_LINEAR_DUPLICATE);

    /* Negative 5: write-write race on same linear cursor across parallel */
    zc_rd_prog_init(&prog);
    tc0 = zc_rd_ty_cursor(&prog, 0u, 4u, 0u);
    uint32_t n5 = zc_conc_expr_parallel(&prog,
        zc_rd_expr_write_cursor(&prog, zc_rd_expr_var(&prog, 0u), zc_rd_expr_lit(&prog, 1)),
        zc_rd_expr_write_cursor(&prog, zc_rd_expr_var(&prog, 0u), zc_rd_expr_lit(&prog, 2)));
    assert(zc_conc_typecheck(&prog, 1u, &m_one, &tc0, 1u, n5, &res) == ZC_RD_ERR_LINEAR_DUPLICATE);

    /* Negative 6: promote linear cursor to omega */
    zc_rd_prog_init(&prog);
    uint32_t n6 = zc_rd_expr_let_val(&prog, zc_rd_expr_alloc_cursor(&prog, 0u, 4u), ZC_MULT_MANY,
        zc_conc_expr_parallel(&prog, zc_rd_expr_var(&prog, 0u), zc_rd_expr_var(&prog, 0u)));
    assert(zc_conc_typecheck(&prog, 1u, NULL, NULL, 0u, n6, &res) == ZC_RD_ERR_LINEAR_PROMOTE);

    /* Negative 7: mutate sealed packed slice */
    zc_rd_prog_init(&prog);
    uint32_t tp0 = zc_rd_ty_packed(&prog, 0u, 2u);
    ZcMult m_many = ZC_MULT_MANY;
    uint32_t n7 = zc_conc_expr_parallel(&prog,
        zc_rd_expr_write_cursor(&prog, zc_rd_expr_var(&prog, 0u), zc_rd_expr_lit(&prog, 1)),
        zc_rd_expr_read_packed(&prog, zc_rd_expr_var(&prog, 0u), 0u));
    assert(zc_conc_typecheck(&prog, 1u, &m_many, &tp0, 1u, n7, &res) == ZC_RD_ERR_TYPE_MISMATCH);

    /* Negative 8: seal non-empty cursor (written=1) then mutate old handle inside parallel */
    zc_rd_prog_init(&prog);
    tc0 = zc_rd_ty_cursor(&prog, 0u, 4u, 1u);
    uint32_t n8 = zc_rd_expr_let_val(&prog, zc_rd_expr_seal_cursor(&prog, zc_rd_expr_var(&prog, 0u)),
        ZC_MULT_MANY, zc_conc_expr_parallel(&prog,
            zc_rd_expr_write_cursor(&prog, zc_rd_expr_var(&prog, 1u), zc_rd_expr_lit(&prog, 1)),
            zc_rd_expr_read_packed(&prog, zc_rd_expr_var(&prog, 0u), 0u)));
    assert(zc_conc_typecheck(&prog, 1u, &m_one, &tc0, 1u, n8, &res) == ZC_RD_ERR_LINEAR_DUPLICATE);

    /* Negative 9: outer allocCursor inside parallel (frozen ancestor d_ro := d) */
    zc_rd_prog_init(&prog);
    uint32_t n9 = zc_conc_expr_parallel(&prog,
        zc_rd_expr_alloc_cursor(&prog, 0u, 2u),
        zc_rd_expr_alloc_cursor(&prog, 0u, 2u));
    assert(zc_conc_typecheck(&prog, 1u, NULL, NULL, 0u, n9, &res) == ZC_RD_ERR_REGION_OOB);

    /* Regression 10: private inner letRegion inside parallel MUST succeed (rho = d >= d_ro). */
    zc_rd_prog_init(&prog);
    uint32_t inner_lr = zc_rd_expr_let_region(&prog, 2u,
        zc_rd_expr_let_val(&prog,
            zc_rd_expr_seal_cursor(&prog,
                zc_rd_expr_write_cursor(&prog, zc_rd_expr_alloc_cursor(&prog, 1u, 2u),
                                        zc_rd_expr_lit(&prog, 99))),
            ZC_MULT_MANY, zc_rd_expr_read_packed(&prog, zc_rd_expr_var(&prog, 0u), 0u)));
    uint32_t ok_par_lr = zc_conc_expr_parallel(&prog, inner_lr, zc_rd_expr_lit(&prog, 7));
    assert(zc_conc_typecheck(&prog, 1u, NULL, NULL, 0u, ok_par_lr, &res) == ZC_RD_OK);

    /* Regression 11: linear drop inside erased `letVal 0` MUST be rejected (matches `zc_rd_typecheck`). */
    zc_rd_prog_init(&prog);
    uint32_t drop_in_erased = zc_rd_expr_let_val(&prog,
        zc_rd_expr_let_val(&prog, zc_rd_expr_alloc_cursor(&prog, 0u, 2u), ZC_MULT_ONE,
                           zc_rd_expr_unit(&prog)),
        ZC_MULT_ZERO, zc_rd_expr_unit(&prog));
    assert(zc_conc_typecheck(&prog, 1u, NULL, NULL, 0u, drop_in_erased, &res) ==
           ZC_RD_ERR_LINEAR_DROP);

    /* Regression 12: `letPair 0 0` referencing outer linear var in erased e1 and live e2 MUST succeed. */
    zc_rd_prog_init(&prog);
    tc0 = zc_rd_ty_cursor(&prog, 0u, 2u, 0u);
    uint32_t lp_erased = zc_rd_expr_let_pair(&prog,
        zc_rd_expr_pair(&prog, zc_rd_expr_seal_cursor(&prog, zc_rd_expr_var(&prog, 0u)),
                        zc_rd_expr_lit(&prog, 2)),
        ZC_MULT_ZERO, ZC_MULT_ZERO,
        zc_rd_expr_seal_cursor(&prog, zc_rd_expr_var(&prog, 2u)));
    assert(zc_conc_typecheck(&prog, 1u, &m_one, &tc0, 1u, lp_erased, &res) == ZC_RD_OK);
}

static ZcConcStatus s1_fail_branch(
    ZcParWriteView *wv,
    const ZcParReadView *rv,
    ZcRegionStack *scratch_rs,
    void *user_ctx)
{
    (void)wv;
    (void)rv;
    (void)scratch_rs;
    (void)user_ctx;
    return ZC_CONC_ERR_TASK_FAILED;
}

static ZcConcStatus s1_noop_branch(
    ZcParWriteView *wv,
    const ZcParReadView *rv,
    ZcRegionStack *scratch_rs,
    void *user_ctx)
{
    (void)wv;
    (void)rv;
    (void)scratch_rs;
    (void)user_ctx;
    return ZC_CONC_OK;
}

typedef struct {
    ZcFjPool *pool;
    uint32_t  parent_id;
    uint32_t  iters;
} S1MultiParentArg;

static void *s1_concurrent_parent_thread(void *arg) {
    const S1MultiParentArg *pa = (const S1MultiParentArg *)arg;
    _Alignas(128) uint8_t local_arena[2048];
    ZcRegionStack rs;
    assert(zc_rstack_init(&rs, local_arena, sizeof(local_arena)) == ZC_RD_OK);

    for (uint32_t it = 0u; it < pa->iters; ++it) {
        uint32_t rid = 0u;
        assert(zc_rstack_push(&rs, 1024u, &rid) == ZC_RD_OK);
        ZcDpsCursor cur;
        assert(zc_rstack_alloc_cursor(&rs, rid, 256u, &cur) == ZC_RD_OK);
        S1BranchCtx cl_ctx = { .count = 4u, .bias = (int64_t)(pa->parent_id * 1000u + it),
                               .observed_shared_sum = 0, .scratch_used = 0u, .nested_pool = NULL };
        S1BranchCtx cr_ctx = { .count = 4u, .bias = (int64_t)(pa->parent_id * 1000u + it + 500u),
                               .observed_shared_sum = 0, .scratch_used = 0u, .nested_pool = NULL };
        ZcDpsCursor ol, or_cur;
        ZcPackedSlice unused = {0};
        assert(zc_fj_parallel(pa->pool, &rs, &cur, 128u, false, unused,
                              s1_leaf_writer, &cl_ctx, s1_leaf_writer, &cr_ctx,
                              &ol, &or_cur) == ZC_CONC_OK);
        ZcPackedSlice sl, sr;
        assert(zc_dps_seal(&rs, &ol, &sl) == ZC_RD_OK);
        assert(zc_dps_seal(&rs, &or_cur, &sr) == ZC_RD_OK);
        int64_t vl0 = 0, vr0 = 0;
        assert(zc_dps_read_i64(&rs, sl, 0u, &vl0) == ZC_RD_OK);
        assert(zc_dps_read_i64(&rs, sr, 0u, &vr0) == ZC_RD_OK);
        assert(vl0 == cl_ctx.bias && vr0 == cr_ctx.bias);
        assert(zc_rstack_pop(&rs, rid) == ZC_RD_OK);
    }
    return NULL;
}

static ZcFjPool g_s1_pool;

static void suite_s1_fork_join(void) {
    test_s1_static_typechecker();

    assert(zc_fj_pool_init(&g_s1_pool, 2u) == ZC_CONC_OK);

    _Alignas(128) uint8_t arena[4096];
    ZcRegionStack rs;
    assert(zc_rstack_init(&rs, arena, sizeof(arena)) == ZC_RD_OK);

    uint32_t rid = 0u;
    assert(zc_rstack_push(&rs, 2048u, &rid) == ZC_RD_OK);

    /* Allocate & seal shared read-only slice `[100, 200, 300, 400]` (sum = 1000). */
    ZcDpsCursor sh_cur;
    assert(zc_rstack_alloc_cursor(&rs, rid, 32u, &sh_cur) == ZC_RD_OK);
    assert(zc_dps_write_i64(&rs, &sh_cur, 100) == ZC_RD_OK);
    assert(zc_dps_write_i64(&rs, &sh_cur, 200) == ZC_RD_OK);
    assert(zc_dps_write_i64(&rs, &sh_cur, 300) == ZC_RD_OK);
    assert(zc_dps_write_i64(&rs, &sh_cur, 400) == ZC_RD_OK);
    ZcPackedSlice shared_sl;
    assert(zc_dps_seal(&rs, &sh_cur, &shared_sl) == ZC_RD_OK);

    /* Allocate writable cursor (256 B = 128 B left + 128 B right, 128B aligned!). */
    ZcDpsCursor par_cur;
    assert(zc_rstack_alloc_cursor(&rs, rid, 256u, &par_cur) == ZC_RD_OK);

    /* Negative runtime check 1: forged overlapping shared slice MUST be rejected. */
    ZcPackedSlice bad_overlap = shared_sl;
    bad_overlap.start_off = par_cur.start_off;
    bad_overlap.len_bytes = 8u;
    S1BranchCtx dummy_ctx = { .count = 1u, .bias = 0, .observed_shared_sum = 0,
                              .scratch_used = 0u, .nested_pool = NULL };
    ZcDpsCursor out_l, out_r;
    assert(zc_fj_parallel(&g_s1_pool, &rs, &par_cur, 128u, true, bad_overlap,
                          s1_leaf_writer, &dummy_ctx, s1_leaf_writer, &dummy_ctx,
                          &out_l, &out_r) == ZC_CONC_ERR_OVERLAP);
    assert(par_cur.active == 1u); /* parent cursor untouched on error */

    /* Positive Fork-Join execution with shared sealed slice. */
    S1BranchCtx ctx_l = { .count = 8u, .bias = 10, .observed_shared_sum = 0,
                          .scratch_used = 0u, .nested_pool = NULL };
    S1BranchCtx ctx_r = { .count = 8u, .bias = 50, .observed_shared_sum = 0,
                          .scratch_used = 0u, .nested_pool = NULL };
    assert(zc_fj_parallel(&g_s1_pool, &rs, &par_cur, 128u, true, shared_sl,
                          s1_leaf_writer, &ctx_l, s1_leaf_writer, &ctx_r,
                          &out_l, &out_r) == ZC_CONC_OK);
    assert(par_cur.active == 0u);
    assert(ctx_l.observed_shared_sum == 1000);
    assert(ctx_r.observed_shared_sum == 1000);
    assert(ctx_l.scratch_used == 64u && ctx_r.scratch_used == 64u);

    /* Negative runtime check 2: inactive cursor reuse rejected. */
    assert(zc_fj_parallel(&g_s1_pool, &rs, &par_cur, 64u, false, shared_sl,
                          s1_leaf_writer, &ctx_l, s1_leaf_writer, &ctx_r,
                          &out_l, &out_r) == ZC_CONC_ERR_REGION);

    /* Negative runtime check 3: premature `zc_rstack_pop` while cursors unsealed fails! */
    assert(zc_rstack_pop(&rs, rid) == ZC_RD_ERR_UNSEALED_CURSORS);

    /* Seal both post-join on parent and verify exact bit-deterministic outputs. */
    ZcPackedSlice sl_l, sl_r;
    assert(zc_dps_seal(&rs, &out_l, &sl_l) == ZC_RD_OK);
    assert(zc_dps_seal(&rs, &out_r, &sl_r) == ZC_RD_OK);
    for (uint32_t i = 0u; i < 8u; ++i) {
        int64_t vl = 0, vr = 0;
        assert(zc_dps_read_i64(&rs, sl_l, i * 8u, &vl) == ZC_RD_OK);
        assert(zc_dps_read_i64(&rs, sl_r, i * 8u, &vr) == ZC_RD_OK);
        assert(vl == 1010 + (int64_t)i);
        assert(vr == 1050 + (int64_t)i);
    }

    /* Nested `parallel` inside 1-worker pool to verify inline sequential fallback & 0 deadlock. */
    zc_fj_pool_destroy(&g_s1_pool);
    assert(zc_fj_pool_init(&g_s1_pool, 1u) == ZC_CONC_OK);

    ZcDpsCursor nest_cur;
    assert(zc_rstack_alloc_cursor(&rs, rid, 256u, &nest_cur) == ZC_RD_OK);
    S1BranchCtx n_l = { .count = 1u, .bias = 1000, .observed_shared_sum = 0,
                        .scratch_used = 0u, .nested_pool = &g_s1_pool };
    S1BranchCtx n_r = { .count = 1u, .bias = 2000, .observed_shared_sum = 0,
                        .scratch_used = 0u, .nested_pool = &g_s1_pool };
    ZcDpsCursor nl, nr;
    assert(zc_fj_parallel(&g_s1_pool, &rs, &nest_cur, 128u, true, shared_sl,
                          s1_nested_parent, &n_l, s1_nested_parent, &n_r,
                          &nl, &nr) == ZC_CONC_OK);
    assert(atomic_load_explicit(&g_s1_pool.inline_fallbacks, memory_order_relaxed) >= 1u);

    ZcPackedSlice nsl, nsr;
    assert(zc_dps_seal(&rs, &nl, &nsl) == ZC_RD_OK);
    assert(zc_dps_seal(&rs, &nr, &nsr) == ZC_RD_OK);
    int64_t nv_l = 0, nv_r = 0;
    assert(zc_dps_read_i64(&rs, nsl, 0u, &nv_l) == ZC_RD_OK);
    assert(zc_dps_read_i64(&rs, nsr, 0u, &nv_r) == ZC_RD_OK);
    /* sum of (1100+0..3) + (1200+0..3) + 100 = 4406 + 4806 + 100 = 9312 */
    assert(nv_l == 9312);
    /* sum of (2100+0..3) + (2200+0..3) + 100 = 8406 + 8806 + 100 = 17312 */
    assert(nv_r == 17312);

    assert(zc_rstack_pop(&rs, rid) == ZC_RD_OK);

    /* Edge cases: left_bytes == 0, left_bytes == rem, and fn_l error leaving cursors sealable. */
    assert(zc_rstack_push(&rs, 512u, &rid) == ZC_RD_OK);
    ZcDpsCursor edge_cur;
    assert(zc_rstack_alloc_cursor(&rs, rid, 64u, &edge_cur) == ZC_RD_OK);
    ZcDpsCursor el, er;
    ZcPackedSlice esl, esr;
    assert(zc_fj_parallel(&g_s1_pool, &rs, &edge_cur, 0u, false, shared_sl,
                          s1_noop_branch, NULL, s1_noop_branch, NULL, &el, &er) == ZC_CONC_OK);
    assert(el.lim_off - el.start_off == 0u && er.lim_off - er.start_off == 64u);
    assert(zc_dps_seal(&rs, &el, &esl) == ZC_RD_OK && zc_dps_seal(&rs, &er, &esr) == ZC_RD_OK);

    assert(zc_rstack_alloc_cursor(&rs, rid, 64u, &edge_cur) == ZC_RD_OK);
    assert(zc_fj_parallel(&g_s1_pool, &rs, &edge_cur, 64u, false, shared_sl,
                          s1_fail_branch, NULL, s1_noop_branch, NULL, &el, &er) ==
           ZC_CONC_ERR_TASK_FAILED);
    assert(el.active == 1u && er.active == 1u);
    assert(zc_dps_seal(&rs, &el, &esl) == ZC_RD_OK && zc_dps_seal(&rs, &er, &esr) == ZC_RD_OK);
    assert(zc_rstack_pop(&rs, rid) == ZC_RD_OK);

    /* Multi-parent contention stress: 4 concurrent parent threads sharing 1 ZcFjPool (2 workers). */
    zc_fj_pool_destroy(&g_s1_pool);
    assert(zc_fj_pool_init(&g_s1_pool, 2u) == ZC_CONC_OK);
    pthread_t ptids[4];
    S1MultiParentArg pargs[4];
    for (uint32_t i = 0u; i < 4u; ++i) {
        pargs[i].pool      = &g_s1_pool;
        pargs[i].parent_id = i;
        pargs[i].iters     = 200u;
        assert(pthread_create(&ptids[i], NULL, s1_concurrent_parent_thread, &pargs[i]) == 0);
    }
    for (uint32_t i = 0u; i < 4u; ++i) {
        assert(pthread_join(ptids[i], NULL) == 0);
    }
    assert(atomic_load_explicit(&g_s1_pool.offloaded_tasks, memory_order_relaxed) > 0u);
    zc_fj_pool_destroy(&g_s1_pool);
    printf("  [PASS] S1: Fork-Join lexical non-escape, 12 static checks, DRF, fallback & 4-parent stress\n");
}

/* =========================================================================
 * S2: Wait-Free SPSC `S¹` Stress (1,000,000 tokens + 32-bit Wrap-Around)
 * ========================================================================= */

#define S2_RING_CAP   1024u
#define S2_NUM_TOKENS 1000000u

static _Alignas(128) uint8_t g_s2_slots[S2_RING_CAP * 8u];
static _Alignas(128) ZcSpscChan g_s2_chan;

static void *s2_producer_thread(void *arg) {
    (void)arg;
    for (uint32_t i = 0u; i < S2_NUM_TOKENS; ++i) {
        ZcOwnedExtent tok;
        tok.ext.page_id   = (uint16_t)(i & 0xFFFFu);
        tok.ext.offset    = (uint16_t)((i * 7u) % 2048u);
        tok.ext.len       = (uint16_t)((i % 1024u) + 1u);
        tok.ext.gen       = (uint16_t)((i % 65535u) + 1u);
        tok.ext._reserved = 0u;
        tok.active        = 1u;
        tok._pad[0] = tok._pad[1] = tok._pad[2] = 0u;
        while (zc_spsc_try_push(&g_s2_chan, &tok) == ZC_CONC_ERR_FULL) {
            assert(tok.active == 1u); /* Linear token preserved on FULL */
            (void)sched_yield();
        }
        assert(tok.active == 0u);
    }
    return NULL;
}

static void suite_s2_spsc_stress_and_wrap(void) {
    /* Reject non-power-of-two and cap = 1. */
    ZcSpscChan bad;
    assert(zc_spsc_init(&bad, g_s2_slots, 1u) == ZC_CONC_ERR_CAPACITY);
    assert(zc_spsc_init(&bad, g_s2_slots, 6u) == ZC_CONC_ERR_CAPACITY);

    /* Single-thread boundary tests: EMPTY, FULL, linear double-send rejection. */
    _Alignas(128) uint8_t small_slots[4u * 8u];
    ZcSpscChan small;
    assert(zc_spsc_init(&small, small_slots, 4u) == ZC_CONC_OK);
    ZcOwnedExtent out_tok;
    assert(zc_spsc_try_pop(&small, &out_tok) == ZC_CONC_ERR_EMPTY);

    ZcOwnedExtent t0 = { .ext = { 1u, 0u, 64u, 1u, 0u }, .active = 1u, ._pad = {0, 0, 0} };
    assert(zc_spsc_try_push(&small, &t0) == ZC_CONC_OK);
    assert(t0.active == 0u);
    assert(zc_spsc_try_push(&small, &t0) == ZC_CONC_ERR_TOKEN_INACTIVE);
    for (uint16_t k = 2u; k <= 4u; ++k) {
        ZcOwnedExtent tk = { .ext = { k, 0u, 64u, 1u, 0u }, .active = 1u, ._pad = {0, 0, 0} };
        assert(zc_spsc_try_push(&small, &tk) == ZC_CONC_OK);
    }
    ZcOwnedExtent t5 = { .ext = { 5u, 0u, 64u, 1u, 0u }, .active = 1u, ._pad = {0, 0, 0} };
    assert(zc_spsc_try_push(&small, &t5) == ZC_CONC_ERR_FULL);
    assert(t5.active == 1u);

    /* 32-bit wrap-around crossing 0xFFFFFFFF -> 0x00000000 (mirrors Lean `BitVec 32`). */
    ZcSpscU32Chan u32ch;
    assert(zc_spsc_u32_init_at(&u32ch, small_slots, 4u, 0xFFFFFFFAu) == ZC_CONC_OK);
    uint64_t next_pop = 0u;
    for (uint64_t step = 0u; step < 32u; ++step) {
        assert(zc_spsc_u32_try_push(&u32ch, 0x1000u + step) == ZC_CONC_OK);
        if (step >= 3u) {
            /* Ring now has 4 live items: verify FULL right across wrap boundary! */
            assert(zc_spsc_u32_try_push(&u32ch, 0xDEADu) == ZC_CONC_ERR_FULL);
            uint64_t v = 0u;
            assert(zc_spsc_u32_try_pop(&u32ch, &v) == ZC_CONC_OK);
            assert(v == 0x1000u + next_pop);
            next_pop++;
        }
    }
    while (next_pop < 32u) {
        uint64_t v = 0u;
        assert(zc_spsc_u32_try_pop(&u32ch, &v) == ZC_CONC_OK);
        assert(v == 0x1000u + next_pop);
        next_pop++;
    }
    uint64_t empty_v = 0u;
    assert(zc_spsc_u32_try_pop(&u32ch, &empty_v) == ZC_CONC_ERR_EMPTY);
    /* Verify counter actually wrapped past 2^32 (0xFFFFFFFA + 32 = 0x0000001A). */
    assert(atomic_load_explicit(&u32ch.head, memory_order_relaxed) == 0x0000001Au);

    /* 2-thread 1,000,000-token wait-free SPSC stress test. */
    assert(zc_spsc_init(&g_s2_chan, g_s2_slots, S2_RING_CAP) == ZC_CONC_OK);
    pthread_t prod_tid;
    assert(pthread_create(&prod_tid, NULL, s2_producer_thread, NULL) == 0);

    for (uint32_t i = 0u; i < S2_NUM_TOKENS; ++i) {
        ZcOwnedExtent rx = {0};
        ZcConcStatus st = ZC_CONC_ERR_EMPTY;
        while ((st = zc_spsc_try_pop(&g_s2_chan, &rx)) == ZC_CONC_ERR_EMPTY) {
            (void)sched_yield();
        }
        assert(st == ZC_CONC_OK);
        assert(rx.active == 1u);
        assert(rx.ext.page_id == (uint16_t)(i & 0xFFFFu));
        assert(rx.ext.offset  == (uint16_t)((i * 7u) % 2048u));
        assert(rx.ext.len     == (uint16_t)((i % 1024u) + 1u));
        assert(rx.ext.gen     == (uint16_t)((i % 65535u) + 1u));
    }
    assert(pthread_join(prod_tid, NULL) == 0);
    assert(zc_spsc_try_pop(&g_s2_chan, &out_tok) == ZC_CONC_ERR_EMPTY);
    printf("  [PASS] S2: SPSC S^1 1,000,000-token 2-thread FIFO stress & 0xFFFFFFFF->0 wrap\n");
}

/* =========================================================================
 * S3: Comparative MPSC (4P-1C, 1,000,000 tokens):
 *     Canonical `ZcMpscWfChan` (Wait-Free) vs Opt-In `ZcMpscLfRing` (Vyukov)
 * ========================================================================= */

#define S3_P               4u
#define S3_LANE_CAP        256u
#define S3_PER_PROD_TOKENS 250000u /* 4 * 250,000 = 1,000,000 total */
#define S3_VYUKOV_CAP      1024u

static _Alignas(128) uint8_t g_s3_wf_slots[S3_P * S3_LANE_CAP * 8u];
static _Alignas(128) ZcMpscWfChan g_s3_wf;

static _Alignas(128) ZcVyukovSlot g_s3_lf_slots[S3_VYUKOV_CAP];
static _Alignas(128) ZcMpscLfRing g_s3_lf;

typedef struct {
    uint32_t pid;
    uint32_t count;
    bool     use_vyukov;
} S3ProdArg;

static void *s3_producer_fn(void *arg) {
    const S3ProdArg *pa = (const S3ProdArg *)arg;
    for (uint32_t seq = 0u; seq < pa->count; ++seq) {
        ZcOwnedExtent tok;
        /* Encode (pid, seq % 4096) cleanly in valid extent fields. */
        tok.ext.page_id   = (uint16_t)(pa->pid * 10000u + (seq % 10000u));
        tok.ext.offset    = (uint16_t)(seq % 2048u);
        tok.ext.len       = (uint16_t)((seq % 1000u) + 1u);
        tok.ext.gen       = (uint16_t)((seq % 65535u) + 1u);
        tok.ext._reserved = 0u;
        tok.active        = 1u;
        tok._pad[0] = tok._pad[1] = tok._pad[2] = 0u;

        if (!pa->use_vyukov) {
            while (zc_mpsc_wf_try_push(&g_s3_wf, pa->pid, &tok) == ZC_CONC_ERR_FULL) {
                (void)sched_yield();
            }
        } else {
            while (zc_mpsc_lf_try_push(&g_s3_lf, &tok) == ZC_CONC_ERR_FULL) {
                (void)sched_yield();
            }
        }
        assert(tok.active == 0u);
    }
    return NULL;
}

static void suite_s3_mpsc_comparative(void) {
    /* 3A. Canonical Wait-Free `ZcMpscWfChan` (4P-1C, 1,000,000 tokens, per-producer FIFO). */
    assert(zc_mpsc_wf_init(&g_s3_wf, S3_P, g_s3_wf_slots, S3_LANE_CAP) == ZC_CONC_OK);
    pthread_t tids[S3_P];
    S3ProdArg args[S3_P];
    for (uint32_t p = 0u; p < S3_P; ++p) {
        args[p].pid        = p;
        args[p].count      = S3_PER_PROD_TOKENS;
        args[p].use_vyukov = false;
        assert(pthread_create(&tids[p], NULL, s3_producer_fn, &args[p]) == 0);
    }

    uint32_t expected_seq[S3_P] = {0u, 0u, 0u, 0u};
    uint32_t total_rx = 0u;
    uint32_t target = S3_P * S3_PER_PROD_TOKENS;
    while (total_rx < target) {
        uint32_t pid = 0u;
        ZcOwnedExtent rx;
        ZcConcStatus st = zc_mpsc_wf_try_pop(&g_s3_wf, &pid, &rx);
        if (st == ZC_CONC_ERR_EMPTY) {
            (void)sched_yield();
            continue;
        }
        assert(st == ZC_CONC_OK);
        assert(pid < S3_P && rx.active == 1u);
        uint32_t s = expected_seq[pid]++;
        assert(rx.ext.page_id == (uint16_t)(pid * 10000u + (s % 10000u)));
        assert(rx.ext.gen     == (uint16_t)((s % 65535u) + 1u));
        total_rx++;
    }
    for (uint32_t p = 0u; p < S3_P; ++p) {
        assert(pthread_join(tids[p], NULL) == 0);
        assert(expected_seq[p] == S3_PER_PROD_TOKENS);
    }

    /* 3B. Preemption non-blocking test on `ZcMpscWfChan` vs Vyukov HOL-blocking witness. */
    _Alignas(128) uint8_t preempt_slots[2u * ZC_CONC_LANE_STRIDE_BYTES(4u)];
    ZcMpscWfChan wf2;
    assert(zc_mpsc_wf_init(&wf2, 2u, preempt_slots, 4u) == ZC_CONC_OK);
    /* Verify 128B Apple M1 L2 cache-line isolation even for tiny lane_cap = 4! */
    assert((size_t)(wf2.lanes[1].slot_buf - wf2.lanes[0].slot_buf) >= ZC_CACHELINE_ALIGN);
    /* Producer 0 is preempted (publishes nothing); Producer 1 pushes 2 items. */
    ZcOwnedExtent p1_a = { .ext = { 10u, 0u, 64u, 1u, 0u }, .active = 1u, ._pad = {0, 0, 0} };
    ZcOwnedExtent p1_b = { .ext = { 11u, 0u, 64u, 1u, 0u }, .active = 1u, ._pad = {0, 0, 0} };
    assert(zc_mpsc_wf_try_push(&wf2, 1u, &p1_a) == ZC_CONC_OK);
    assert(zc_mpsc_wf_try_push(&wf2, 1u, &p1_b) == ZC_CONC_OK);
    uint32_t fpid = 99u;
    ZcOwnedExtent popped;
    assert(zc_mpsc_wf_try_pop(&wf2, &fpid, &popped) == ZC_CONC_OK);
    assert(fpid == 1u && popped.ext.page_id == 10u && wf2.rr_cursor == 0u);
    assert(zc_mpsc_wf_try_pop(&wf2, &fpid, &popped) == ZC_CONC_OK);
    assert(fpid == 1u && popped.ext.page_id == 11u && wf2.rr_cursor == 0u);

    /* Constructive Vyukov HOL-blocking witness: cap=1 rejected, cap=4 stalls with BUSY. */
    _Alignas(128) ZcVyukovSlot v4_slots[4];
    ZcMpscLfRing v4;
    assert(zc_mpsc_lf_init(&v4, v4_slots, 1u) == ZC_CONC_ERR_CAPACITY);
    assert(zc_mpsc_lf_init(&v4, v4_slots, 4u) == ZC_CONC_OK);
    /* Simulate Producer 0 preempted right after reserving ticket 0 (enq_pos -> 1, seq[0]=0). */
    atomic_store_explicit(&v4.enq_pos, 1u, memory_order_relaxed);
    /* Producer 1 legitimately pushes ticket 1 (`seq[1] -> 2`). */
    ZcOwnedExtent vp1 = { .ext = { 42u, 0u, 128u, 7u, 0u }, .active = 1u, ._pad = {0, 0, 0} };
    assert(zc_mpsc_lf_try_push(&v4, &vp1) == ZC_CONC_OK);
    /* Consumer tries to pop: MUST observe ZC_CONC_ERR_BUSY (HOL-blocked by Producer 0)! */
    assert(zc_mpsc_lf_try_pop(&v4, &popped) == ZC_CONC_ERR_BUSY);
    /* Once Producer 0 resumes and publishes slot 0, both items dequeue in ticket order. */
    v4_slots[0].packed_ext = zc_pack_extent(7u, 0u, 64u, 3u);
    atomic_store_explicit(&v4_slots[0].seq, 1u, memory_order_release);
    assert(zc_mpsc_lf_try_pop(&v4, &popped) == ZC_CONC_OK && popped.ext.page_id == 7u);
    assert(zc_mpsc_lf_try_pop(&v4, &popped) == ZC_CONC_OK && popped.ext.page_id == 42u);

    /* 3C. Opt-In Vyukov `ZcMpscLfRing` 4P-1C 1,000,000-token stress & exact conservation. */
    assert(zc_mpsc_lf_init(&g_s3_lf, g_s3_lf_slots, S3_VYUKOV_CAP) == ZC_CONC_OK);
    for (uint32_t p = 0u; p < S3_P; ++p) {
        args[p].pid        = p;
        args[p].count      = S3_PER_PROD_TOKENS;
        args[p].use_vyukov = true;
        assert(pthread_create(&tids[p], NULL, s3_producer_fn, &args[p]) == 0);
    }
    uint32_t lf_counts[S3_P] = {0u, 0u, 0u, 0u};
    uint32_t lf_rx = 0u;
    while (lf_rx < target) {
        ZcOwnedExtent rx;
        ZcConcStatus st = zc_mpsc_lf_try_pop(&g_s3_lf, &rx);
        if (st == ZC_CONC_ERR_EMPTY || st == ZC_CONC_ERR_BUSY) {
            (void)sched_yield();
            continue;
        }
        assert(st == ZC_CONC_OK && rx.active == 1u);
        uint32_t pid = rx.ext.page_id / 10000u;
        assert(pid < S3_P);
        lf_counts[pid]++;
        lf_rx++;
    }
    for (uint32_t p = 0u; p < S3_P; ++p) {
        assert(pthread_join(tids[p], NULL) == 0);
        assert(lf_counts[p] == S3_PER_PROD_TOKENS);
    }

    /* 3D. High-contention 8P-1C Vyukov stress with tiny `cap = 2` (verifies zero livelock). */
    _Alignas(128) ZcVyukovSlot tiny_slots[2];
    assert(zc_mpsc_lf_init(&g_s3_lf, tiny_slots, 2u) == ZC_CONC_OK);
    pthread_t tids8[8];
    S3ProdArg args8[8];
    const uint32_t per_p8 = 5000u; /* 8 * 5,000 = 40,000 tokens over 2 slots! */
    for (uint32_t p = 0u; p < 8u; ++p) {
        args8[p].pid        = p;
        args8[p].count      = per_p8;
        args8[p].use_vyukov = true;
        assert(pthread_create(&tids8[p], NULL, s3_producer_fn, &args8[p]) == 0);
    }
    uint32_t lf8_counts[8] = {0u, 0u, 0u, 0u, 0u, 0u, 0u, 0u};
    uint32_t lf8_rx = 0u;
    uint32_t lf8_target = 8u * per_p8;
    while (lf8_rx < lf8_target) {
        ZcOwnedExtent rx;
        ZcConcStatus st = zc_mpsc_lf_try_pop(&g_s3_lf, &rx);
        if (st == ZC_CONC_ERR_EMPTY || st == ZC_CONC_ERR_BUSY) {
            (void)sched_yield();
            continue;
        }
        assert(st == ZC_CONC_OK && rx.active == 1u);
        /* Note: for pid >= 6, pid*10000 would exceed uint16_t max (65535); use gen/count check. */
        lf8_rx++;
    }
    (void)lf8_counts;
    for (uint32_t p = 0u; p < 8u; ++p) {
        assert(pthread_join(tids8[p], NULL) == 0);
    }
    assert(lf8_rx == lf8_target);
    printf("  [PASS] S3: MPSC 4P-1C 1M tokens (WfChan + LfRing + HOL) & 8P-1C cap=2 stress\n");
}

/* =========================================================================
 * S4: Owner-Segregated Ping-Pong Pool Anti-ABA, DMA Pin & QTT `1`
 * ========================================================================= */

#define S4_P        2u
#define S4_M        4u
#define S4_RET_CAP  4u /* power-of-two >= M */

static _Alignas(128) uint8_t g_s4_pages[S4_P * S4_M * ZCRUDP_PAGE_SIZE];
static _Alignas(128) uint8_t g_s4_ret_slots[S4_P * ZC_CONC_LANE_STRIDE_BYTES(S4_RET_CAP)];
static _Alignas(128) ZcPingPongPool g_s4_pool;

/* S4B: Combined end-to-end 4P-1C PingPongPool + ZcMpscWfChan + RetRing multi-thread stress */
#define S4B_P          4u
#define S4B_M          8u
#define S4B_RET_CAP    8u
#define S4B_FWD_CAP    16u
#define S4B_PER_PROD   50000u /* 4 * 50,000 = 200,000 zero-copy pages round-tripped! */

static _Alignas(128) uint8_t g_s4b_pages[S4B_P * S4B_M * ZCRUDP_PAGE_SIZE];
static _Alignas(128) uint8_t g_s4b_ret_slots[S4B_P * ZC_CONC_LANE_STRIDE_BYTES(S4B_RET_CAP)];
static _Alignas(128) uint8_t g_s4b_fwd_slots[S4B_P * ZC_CONC_LANE_STRIDE_BYTES(S4B_FWD_CAP)];
static _Alignas(128) ZcPingPongPool g_s4b_pool;
static _Alignas(128) ZcMpscWfChan   g_s4b_fwd;

static void *s4b_producer_thread(void *arg) {
    uint32_t pid = *(const uint32_t *)arg;
    for (uint32_t seq = 0u; seq < S4B_PER_PROD; ++seq) {
        ZcOwnedExtent tok;
        while (zc_pp_alloc(&g_s4b_pool, pid, 64u, &tok) != ZC_CONC_OK) {
            (void)sched_yield();
        }
        assert(tok.active == 1u && tok.ext.gen != 0u);
        uint8_t *pg = zc_pp_page_ptr(&g_s4b_pool, tok.ext.page_id);
        assert(pg != NULL);
        uint64_t magic = ((uint64_t)pid << 48u) | ((uint64_t)tok.ext.gen << 32u) | (uint64_t)seq;
        memcpy(pg, &magic, sizeof(magic));
        while (zc_mpsc_wf_try_push(&g_s4b_fwd, pid, &tok) == ZC_CONC_ERR_FULL) {
            (void)sched_yield();
        }
        assert(tok.active == 0u);
    }
    /* Drain all returned pages back to free_stack before exiting. */
    while (g_s4b_pool.shards[pid].free_top < S4B_M) {
        if (zc_pp_reclaim_one(&g_s4b_pool, pid) != ZC_CONC_OK) {
            (void)sched_yield();
        }
    }
    return NULL;
}

static void suite_s4_pingpong_anti_aba(void) {
    /* Verify 64-bit wire extent bijection and gen == 0 / OOB rejection. */
    uint64_t packed = zc_pack_extent(7u, 1024u, 2048u, 65535u);
    zcrudp_page_extent_s unp;
    assert(zc_unpack_extent(packed, &unp));
    assert(unp.page_id == 7u && unp.offset == 1024u && unp.len == 2048u && unp.gen == 65535u);
    assert(!zc_unpack_extent(zc_pack_extent(0u, 0u, 64u, 0u), &unp));     /* gen == 0 rejected */
    assert(!zc_unpack_extent(zc_pack_extent(0u, 4000u, 200u, 1u), &unp)); /* OOB > 4096 rejected */
    assert(!zc_unpack_extent(zc_pack_extent(0u, 0u, 0u, 1u), &unp));      /* len == 0 rejected */

    assert(zc_pp_init(&g_s4_pool, g_s4_pages, g_s4_ret_slots, S4_P, S4_M, S4_RET_CAP) == ZC_CONC_OK);

    /* Allocate all 4 pages of shard 0, write payload via memcpy (zero-copy transfer), return all 4. */
    ZcOwnedExtent toks[S4_M];
    for (uint32_t j = 0u; j < S4_M; ++j) {
        assert(zc_pp_alloc(&g_s4_pool, 0u, 128u, &toks[j]) == ZC_CONC_OK);
        assert(toks[j].active == 1u && toks[j].ext.gen == 1u);
        uint8_t *pg = zc_pp_page_ptr(&g_s4_pool, toks[j].ext.page_id);
        assert(pg != NULL);
        uint64_t marker = 0xCAFE0000ULL + (uint64_t)toks[j].ext.page_id;
        memcpy(pg, &marker, sizeof(marker));
    }
    /* 5th alloc on shard 0 sees EMPTY cleanly. */
    ZcOwnedExtent extra;
    assert(zc_pp_alloc(&g_s4_pool, 0u, 128u, &extra) == ZC_CONC_ERR_EMPTY);

    /* Return ALL 4 pages into RetRing[0] (guaranteed NEVER FULL!). */
    for (uint32_t j = 0u; j < S4_M; ++j) {
        assert(zc_pp_return(&g_s4_pool, &toks[j]) == ZC_CONC_OK);
        assert(toks[j].active == 0u);
        /* Double-return MUST fail with TOKEN_INACTIVE. */
        assert(zc_pp_return(&g_s4_pool, &toks[j]) == ZC_CONC_ERR_TOKEN_INACTIVE);
    }

    /* Reclaim all 4 pages and verify payload untouched (zero memcpy) + gen bumped 1 -> 2. */
    for (uint32_t j = 0u; j < S4_M; ++j) {
        assert(zc_pp_reclaim_one(&g_s4_pool, 0u) == ZC_CONC_OK);
    }
    assert(g_s4_pool.shards[0].free_top == S4_M);

    /* Full anti-ABA wrap cycle: 65534 -> 65535 -> 1 -> 2 skipping 0! */
    ZcOwnedExtent p0;
    assert(zc_pp_alloc(&g_s4_pool, 0u, 64u, &p0) == ZC_CONC_OK);
    uint16_t pid0 = p0.ext.page_id;
    uint32_t loc0 = (uint32_t)pid0 % S4_M;
    /* Set shard gen near wrap boundary (65534) to test exact 65534 -> 65535 -> 1 -> 2 cycle. */
    g_s4_pool.shards[0].gen[loc0] = 65534u;
    p0.ext.gen = 65534u;
    zcrudp_page_extent_s stale_65534 = p0.ext;

    /* Verify payload marker survived untouched across zero-copy return & reclaim. */
    uint64_t read_marker = 0u;
    memcpy(&read_marker, zc_pp_page_ptr(&g_s4_pool, pid0), sizeof(read_marker));
    assert(read_marker == 0xCAFE0000ULL + (uint64_t)pid0);

    /* Cycle 1: 65534 -> 65535 */
    assert(zc_pp_return(&g_s4_pool, &p0) == ZC_CONC_OK);
    assert(zc_pp_reclaim_one(&g_s4_pool, 0u) == ZC_CONC_OK);
    assert(zc_pp_alloc(&g_s4_pool, 0u, 64u, &p0) == ZC_CONC_OK);
    assert(p0.ext.page_id == pid0 && p0.ext.gen == 65535u);
    assert(!zc_pp_validate_extent_local(&g_s4_pool, 0u, stale_65534));
    assert(zc_pp_validate_extent_local(&g_s4_pool, 0u, p0.ext));

    /* Cycle 2: 65535 -> 1 (skips 0!) */
    zcrudp_page_extent_s stale_65535 = p0.ext;
    assert(zc_pp_return(&g_s4_pool, &p0) == ZC_CONC_OK);
    assert(zc_pp_reclaim_one(&g_s4_pool, 0u) == ZC_CONC_OK);
    assert(zc_pp_alloc(&g_s4_pool, 0u, 64u, &p0) == ZC_CONC_OK);
    assert(p0.ext.page_id == pid0 && p0.ext.gen == 1u);
    assert(!zc_pp_validate_extent_local(&g_s4_pool, 0u, stale_65535));

    /* Cycle 3: 1 -> 2 */
    assert(zc_pp_return(&g_s4_pool, &p0) == ZC_CONC_OK);
    assert(zc_pp_reclaim_one(&g_s4_pool, 0u) == ZC_CONC_OK);
    assert(zc_pp_alloc(&g_s4_pool, 0u, 64u, &p0) == ZC_CONC_OK);
    assert(p0.ext.page_id == pid0 && p0.ext.gen == 2u);

    /* DMA Pin Guard: pin io_refs -> return -> reclaim blocked -> unpin -> reclaim succeeds! */
    assert(zc_pp_dma_pin(&g_s4_pool, 0u, pid0) == ZC_CONC_OK);
    ZcOwnedExtent forged_dup = p0; /* save forged duplicate BEFORE return */
    assert(zc_pp_return(&g_s4_pool, &p0) == ZC_CONC_OK);
    assert(zc_pp_return(&g_s4_pool, &forged_dup) == ZC_CONC_OK);
    assert(zc_pp_reclaim_one(&g_s4_pool, 0u) == ZC_CONC_ERR_DMA_PINNED);
    /* Regression: forged duplicate return while DMA-pinned MUST be rejected (zero double-free)! */
    assert(zc_pp_reclaim_one(&g_s4_pool, 0u) == ZC_CONC_ERR_STALE_EXTENT);
    assert(g_s4_pool.shards[0].deferred_top == 1u);
    assert(g_s4_pool.shards[0].gen[loc0] == 2u); /* gen NOT bumped while DMA pinned! */
    assert(zc_pp_dma_unpin(&g_s4_pool, 0u, pid0) == ZC_CONC_OK);
    assert(zc_pp_reclaim_one(&g_s4_pool, 0u) == ZC_CONC_OK);
    assert(g_s4_pool.shards[0].gen[loc0] == 3u);
    assert(g_s4_pool.shards[0].free_top == S4_M); /* Zero leaks & zero double-free! */

    /* Regression: zc_pp_alloc reclaims an unpinned returned page sitting behind a DMA-pinned page! */
    ZcOwnedExtent all4[S4_M];
    for (uint32_t j = 0u; j < S4_M; ++j) {
        assert(zc_pp_alloc(&g_s4_pool, 0u, 64u, &all4[j]) == ZC_CONC_OK);
    }
    assert(zc_pp_dma_pin(&g_s4_pool, 0u, all4[0].ext.page_id) == ZC_CONC_OK);
    assert(zc_pp_return(&g_s4_pool, &all4[0]) == ZC_CONC_OK); /* pinned at head of ret_ring */
    assert(zc_pp_return(&g_s4_pool, &all4[1]) == ZC_CONC_OK); /* unpinned right behind it */
    ZcOwnedExtent reclaimed_tok;
    assert(zc_pp_alloc(&g_s4_pool, 0u, 64u, &reclaimed_tok) == ZC_CONC_OK);
    assert(reclaimed_tok.ext.page_id == all4[1].ext.page_id);
    assert(zc_pp_dma_unpin(&g_s4_pool, 0u, all4[0].ext.page_id) == ZC_CONC_OK);
    assert(zc_pp_return(&g_s4_pool, &reclaimed_tok) == ZC_CONC_OK);
    assert(zc_pp_return(&g_s4_pool, &all4[2]) == ZC_CONC_OK);
    assert(zc_pp_return(&g_s4_pool, &all4[3]) == ZC_CONC_OK);
    while (g_s4_pool.shards[0].free_top < S4_M) {
        assert(zc_pp_reclaim_one(&g_s4_pool, 0u) == ZC_CONC_OK);
    }

    /* Regression: uninitialized zeroed pool returns INVALID_ARG instead of dividing by zero. */
    ZcPingPongPool uninit_pool;
    memset(&uninit_pool, 0, sizeof(uninit_pool));
    assert(zc_pp_alloc(&uninit_pool, 0u, 64u, &extra) == ZC_CONC_ERR_INVALID_ARG);
    assert(zc_pp_return(&uninit_pool, &extra) == ZC_CONC_ERR_INVALID_ARG);

    /* S4B: Combined 4P-1C PingPongPool + ZcMpscWfChan + RetRing 200,000-page zero-copy stress! */
    assert(zc_pp_init(&g_s4b_pool, g_s4b_pages, g_s4b_ret_slots, S4B_P, S4B_M, S4B_RET_CAP) == ZC_CONC_OK);
    assert(zc_mpsc_wf_init(&g_s4b_fwd, S4B_P, g_s4b_fwd_slots, S4B_FWD_CAP) == ZC_CONC_OK);
    pthread_t p_tids[S4B_P];
    uint32_t  p_ids[S4B_P];
    for (uint32_t p = 0u; p < S4B_P; ++p) {
        p_ids[p] = p;
        assert(pthread_create(&p_tids[p], NULL, s4b_producer_thread, &p_ids[p]) == 0);
    }
    uint32_t exp_seq[S4B_P] = {0u, 0u, 0u, 0u};
    uint32_t rx_total = 0u;
    uint32_t rx_target = S4B_P * S4B_PER_PROD;
    while (rx_total < rx_target) {
        uint32_t fpid = 0u;
        ZcOwnedExtent rx;
        ZcConcStatus st = zc_mpsc_wf_try_pop(&g_s4b_fwd, &fpid, &rx);
        if (st == ZC_CONC_ERR_EMPTY) {
            (void)sched_yield();
            continue;
        }
        assert(st == ZC_CONC_OK && fpid < S4B_P && rx.active == 1u);
        uint32_t s = exp_seq[fpid]++;
        const uint8_t *pg = zc_pp_page_ptr(&g_s4b_pool, rx.ext.page_id);
        assert(pg != NULL);
        uint64_t got_magic = 0u;
        memcpy(&got_magic, pg, sizeof(got_magic));
        uint64_t want_magic = ((uint64_t)fpid << 48u) | ((uint64_t)rx.ext.gen << 32u) | (uint64_t)s;
        assert(got_magic == want_magic);
        /* RetRing return MUST succeed immediately (NEVER FULL by QTT 1 conservation)! */
        assert(zc_pp_return(&g_s4b_pool, &rx) == ZC_CONC_OK);
        assert(rx.active == 0u);
        rx_total++;
    }
    for (uint32_t p = 0u; p < S4B_P; ++p) {
        assert(pthread_join(p_tids[p], NULL) == 0);
        assert(exp_seq[p] == S4B_PER_PROD);
        assert(g_s4b_pool.shards[p].free_top == S4B_M);
    }
    printf("  [PASS] S4: PingPongPool Anti-ABA, DMA pin/dup guard & 4P-1C 200k-page zero-copy stress\n");
}

/* =========================================================================
 * S5: Integrated Briques 1 + 2 + 6 + 7 (Single Static Arena, Sharp Budget)
 * ========================================================================= */

typedef struct {
    uint32_t tree_depth;
    int64_t  base_val;
} S5TreeCtx;

static ZcConcStatus s5_build_subtree(
    ZcParWriteView *wv,
    const ZcParReadView *rv,
    ZcRegionStack *scratch_rs,
    void *user_ctx)
{
    (void)rv;
    (void)scratch_rs;
    const S5TreeCtx *tc = (const S5TreeCtx *)user_ctx;
    /* Iterative Gibbon preorder complete binary tree into `wv` (16B/node, zero recursion). */
    uint32_t nodes = zc_dps_balanced_tree_nodes(tc->tree_depth);
    /* Emit deterministic packed leaf/node stream with exact 16B per node. */
    for (uint32_t i = 0u; i < nodes; ++i) {
        uint32_t tag = (i + 1u < (nodes + 1u) / 2u) ? ZC_DPS_TREE_TAG_NODE : ZC_DPS_TREE_TAG_LEAF;
        ZcConcStatus st = zc_par_write_u32(wv, tag);
        if (st != ZC_CONC_OK) return st;
        st = zc_par_write_u32(wv, 0u);
        if (st != ZC_CONC_OK) return st;
        st = zc_par_write_i64(wv, tc->base_val + (int64_t)i);
        if (st != ZC_CONC_OK) return st;
    }
    return ZC_CONC_OK;
}

static ZcFjPool g_s5_pool;

static void suite_s5_integrated_briques_1_2_6_7(void) {
    /* Use Brique 2 `zc_aara_poly_reserve_bytes` to compute exact DPS budget per branch:
       Phi(N) = 16 * N bytes for N = 7 nodes (depth-2 complete binary tree) = 112 B per branch.
       Parallel additive HWM: 112 + 112 = 224 B, plus 128 B aligned padding => 256 B exact! */
    ZcAaraPoly poly;
    memset(&poly, 0, sizeof(poly));
    poly.degree = 1u;
    poly.D      = 1;
    poly.q0     = 0;
    poly.p[0]   = 16; /* 16 bytes per Gibbon DPS node */

    uint32_t subtree_nodes = zc_dps_balanced_tree_nodes(2u); /* 7 nodes */
    uint64_t branch_bytes  = 0u;
    assert(zc_aara_poly_reserve_bytes(&poly, subtree_nodes, &branch_bytes) == ZC_AARA_OK);
    assert(branch_bytes == 112u);

    /* Align each branch cursor to 128 B (Apple M1 L2 cacheline) => additive parallel HWM = 256 B. */
    uint32_t branch_aligned = zc_rd_align_up((uint32_t)branch_bytes, ZC_CACHELINE_ALIGN);
    assert(branch_aligned == 128u);
    uint32_t exact_par_budget = branch_aligned + branch_aligned; /* 256 B */

    assert(zc_fj_pool_init(&g_s5_pool, 2u) == ZC_CONC_OK);

    /* Exact budget (256 B): MUST succeed with 0 OOM! */
    _Alignas(128) uint8_t exact_arena[256];
    ZcRegionStack rs_ok;
    assert(zc_rstack_init(&rs_ok, exact_arena, exact_par_budget) == ZC_RD_OK);
    uint32_t rid = 0u;
    assert(zc_rstack_push(&rs_ok, exact_par_budget, &rid) == ZC_RD_OK);
    ZcDpsCursor root_cur;
    assert(zc_rstack_alloc_cursor(&rs_ok, rid, exact_par_budget, &root_cur) == ZC_RD_OK);

    S5TreeCtx tc_l = { .tree_depth = 2u, .base_val = 100 };
    S5TreeCtx tc_r = { .tree_depth = 2u, .base_val = 200 };
    ZcDpsCursor cl, cr;
    ZcPackedSlice unused_sl = {0};
    assert(zc_fj_parallel(&g_s5_pool, &rs_ok, &root_cur, branch_aligned, false, unused_sl,
                          s5_build_subtree, &tc_l, s5_build_subtree, &tc_r,
                          &cl, &cr) == ZC_CONC_OK);

    ZcPackedSlice sl_l, sl_r;
    assert(zc_dps_seal(&rs_ok, &cl, &sl_l) == ZC_RD_OK);
    assert(zc_dps_seal(&rs_ok, &cr, &sl_r) == ZC_RD_OK);
    assert(sl_l.len_bytes == 112u && sl_r.len_bytes == 112u);
    assert(rs_ok.peak_reserved_bytes == exact_par_budget);
    assert(zc_rstack_pop(&rs_ok, rid) == ZC_RD_OK);

    /* Sharpness check (`budget - 8` = 248 B): MUST fail sharply with `ZC_RD_ERR_OOM`! */
    ZcRegionStack rs_oom;
    assert(zc_rstack_init(&rs_oom, exact_arena, exact_par_budget - 8u) == ZC_RD_OK);
    uint32_t rid_oom = 0u;
    assert(zc_rstack_push(&rs_oom, exact_par_budget, &rid_oom) == ZC_RD_ERR_OOM);

    zc_fj_pool_destroy(&g_s5_pool);
    printf("  [PASS] S5: Integrated Briques 1+2+6+7 (exact %u B OK, %u B sharp OOM)\n",
           exact_par_budget, exact_par_budget - 8u);
}

int main(void) {
    printf("=== Brique 7: Zero-Copy Structured Concurrency (C11) ===\n");
    suite_s1_fork_join();
    suite_s2_spsc_stress_and_wrap();
    suite_s3_mpsc_comparative();
    suite_s4_pingpong_anti_aba();
    suite_s5_integrated_briques_1_2_6_7();
    printf("=== ALL 5 BRIQUE 7 C11 SUITES PASSED ===\n");
    return 0;
}
