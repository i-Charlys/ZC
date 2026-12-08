/*
 * test_aara_stack.c - Brique 2 Comprehensive C11 Verification &
 *                     Live Brique 1 + Brique 2 Zero-Heap Integration Tests
 *
 * Tests:
 *   Suite 1: Exact Cleared-Denominator LP, Farkas Infeasibility & Dual Optimality
 *   Suite 2: Binomial Basis Polynomials, Pascal Shift & Bivariate Graph Potentials
 *   Suite 3: Proof-Carrying AARA AST Verifier (Degrees 1, 2, 3) & Adversarial Rejections
 *   Suite 4: Live Brique 1 (ZcRegionStack + DPS) + Brique 2 Pre-Reservation Integration
 *   Suite 5: Overflow, Boundary & Cycle Hardening
 */

#include <assert.h>
#include <stdalign.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

#include "zcvid_aara_stack.h"
#include "zcvid_region_dps.h"

/* =========================================================================
 * Helper: deterministic PRNG & dynamic branch oracles
 * ========================================================================= */

typedef struct {
    uint64_t seed;
    uint32_t mode; /* 0 = all true, 1 = all false, 2 = alternating, 3 = hash */
} TestOracleCtx;

static bool test_oracle(uint32_t branch_id, uint64_t n, void *vctx) {
    const TestOracleCtx *ctx = (const TestOracleCtx *)vctx;
    if (ctx->mode == 0u) return true;
    if (ctx->mode == 1u) return false;
    if (ctx->mode == 2u) return ((n + branch_id) & 1u) == 0u;
    uint64_t h = (n * 6364136223846793005ULL) ^ ((uint64_t)branch_id * 1442695040888963407ULL) ^ ctx->seed;
    h ^= (h >> 33u);
    return (h & 1u) != 0u;
}

/* =========================================================================
 * Suite 1: Exact Cleared-Denominator LP, Farkas & Dual Optimality Checkers
 * ========================================================================= */

static void suite_1_lp_farkas_duality(void) {
    /* 1a. filterList LP: q0 >= 32, p1 >= 16, min q0 + p1 -> opt (32, 16) */
    ZcAaraLp lp;
    memset(&lp, 0, sizeof(lp));
    lp.rows = 2u;
    lp.cols = 2u;
    lp.A[0][0] = 1; lp.b[0] = 32;
    lp.A[1][1] = 1; lp.b[1] = 16;
    lp.c[0] = 1; lp.c[1] = 1;

    int64_t x_fl[2] = { 32, 16 };
    int64_t y_fl[2] = { 1, 1 };
    assert(zc_aara_check_primal(&lp, 1, x_fl) == ZC_AARA_OK);
    assert(zc_aara_check_dual_opt(&lp, 1, x_fl, 1, y_fl) == ZC_AARA_OK);

    /* Adding strict sub-optimal budget -(q0 + p1) >= -47 -> Farkas infeasible! */
    ZcAaraLp lp_tight = lp;
    lp_tight.rows = 3u;
    lp_tight.A[2][0] = -1; lp_tight.A[2][1] = -1; lp_tight.b[2] = -47;
    int64_t y_farkas_fl[3] = { 1, 1, 1 }; /* y^T A = [0, 0] <= 0, y^T b = 48 - 47 = 1 > 0 */
    assert(zc_aara_check_farkas(&lp_tight, y_farkas_fl) == ZC_AARA_OK);

    /* 1b. allPairs degree-1 Farkas infeasibility: p1 >= 16, p2 >= 8, -p2 >= 0 */
    ZcAaraLp lp_ap1;
    memset(&lp_ap1, 0, sizeof(lp_ap1));
    lp_ap1.rows = 3u; lp_ap1.cols = 3u;
    lp_ap1.A[0][1] =  1; lp_ap1.b[0] = 16;
    lp_ap1.A[1][2] =  1; lp_ap1.b[1] = 8;
    lp_ap1.A[2][2] = -1; lp_ap1.b[2] = 0;
    int64_t y_ap1[3] = { 0, 1, 1 };
    assert(zc_aara_check_farkas(&lp_ap1, y_ap1) == ZC_AARA_OK);

    /* 1c. allPairs degree-2 optimal: q0+p1 >= 16, p1+p2 >= 16, p2 >= 8, min q0+p1+2*p2 */
    ZcAaraLp lp_ap2;
    memset(&lp_ap2, 0, sizeof(lp_ap2));
    lp_ap2.rows = 3u; lp_ap2.cols = 3u;
    lp_ap2.A[0][0] = 1; lp_ap2.A[0][1] = 1; lp_ap2.b[0] = 16;
    lp_ap2.A[1][1] = 1; lp_ap2.A[1][2] = 1; lp_ap2.b[1] = 16;
    lp_ap2.A[2][2] = 1;                     lp_ap2.b[2] = 8;
    lp_ap2.c[0] = 1; lp_ap2.c[1] = 1; lp_ap2.c[2] = 2;
    int64_t x_ap2[3] = { 0, 16, 8 };
    int64_t y_ap2[3] = { 1, 0, 2 };
    assert(zc_aara_check_dual_opt(&lp_ap2, 1, x_ap2, 1, y_ap2) == ZC_AARA_OK);

    /* 1d. filterGraph bivariate LP optimal: q0 >= 64, q0 >= 48, pV >= 16, pE >= 8 */
    ZcAaraLp lp_fg;
    memset(&lp_fg, 0, sizeof(lp_fg));
    lp_fg.rows = 4u; lp_fg.cols = 3u;
    lp_fg.A[0][0] = 1; lp_fg.b[0] = 64;
    lp_fg.A[1][0] = 1; lp_fg.b[1] = 48;
    lp_fg.A[2][1] = 1; lp_fg.b[2] = 16;
    lp_fg.A[3][2] = 1; lp_fg.b[3] = 8;
    lp_fg.c[0] = 1; lp_fg.c[1] = 1; lp_fg.c[2] = 1;
    int64_t x_fg[3] = { 64, 16, 8 };
    int64_t y_fg[4] = { 1, 0, 1, 1 };
    assert(zc_aara_check_dual_opt(&lp_fg, 1, x_fg, 1, y_fg) == ZC_AARA_OK);

    /* 1e. Genuine fractional D = 3 LP: 2x0 + x1 >= 1, x0 + 2x1 >= 1, min x0 + x1 -> (1/3, 1/3) */
    ZcAaraLp lp_frac;
    memset(&lp_frac, 0, sizeof(lp_frac));
    lp_frac.rows = 2u; lp_frac.cols = 2u;
    lp_frac.A[0][0] = 2; lp_frac.A[0][1] = 1; lp_frac.b[0] = 1;
    lp_frac.A[1][0] = 1; lp_frac.A[1][1] = 2; lp_frac.b[1] = 1;
    lp_frac.c[0] = 1; lp_frac.c[1] = 1;
    int64_t x_fr[2] = { 1, 1 };
    int64_t y_fr[2] = { 1, 1 };
    assert(zc_aara_check_dual_opt(&lp_frac, 3, x_fr, 3, y_fr) == ZC_AARA_OK);

    /* Adversarial rejections */
    int64_t x_bad_neg[2] = { -1, 20 };
    assert(zc_aara_check_primal(&lp, 1, x_bad_neg) == ZC_AARA_ERR_PRIMAL_INFEASIBLE);
    int64_t x_bad_row[2] = { 31, 16 };
    assert(zc_aara_check_primal(&lp, 1, x_bad_row) == ZC_AARA_ERR_PRIMAL_INFEASIBLE);
    assert(zc_aara_check_primal(&lp, 0, x_fl) == ZC_AARA_ERR_INVALID_ARG);
    assert(zc_aara_check_primal(&lp, -2, x_fl) == ZC_AARA_ERR_INVALID_ARG);

    int64_t y_bad_neg[3] = { -1, 1, 1 };
    assert(zc_aara_check_farkas(&lp_ap1, y_bad_neg) == ZC_AARA_ERR_FARKAS_INVALID);
    int64_t y_bad_zero[3] = { 0, 0, 0 };
    assert(zc_aara_check_farkas(&lp_ap1, y_bad_zero) == ZC_AARA_ERR_FARKAS_INVALID);
    int64_t y_bad_col[3] = { 1, 1, 1 }; /* col 1 sum = +1 > 0 */
    assert(zc_aara_check_farkas(&lp_ap1, y_bad_col) == ZC_AARA_ERR_FARKAS_INVALID);

    int64_t x_subopt[2] = { 33, 16 };
    assert(zc_aara_check_dual_opt(&lp, 1, x_subopt, 1, y_fl) == ZC_AARA_ERR_DUALITY_GAP);
    int64_t y_infeas[2] = { 2, 1 };
    assert(zc_aara_check_dual_opt(&lp, 1, x_fl, 1, y_infeas) == ZC_AARA_ERR_DUAL_INFEASIBLE);

    /* 1f. Large-denominator dual optimality (Dp*yb = 10^20 > INT64_MAX) via exact 128-bit gap check */
    ZcAaraLp lp_big;
    memset(&lp_big, 0, sizeof(lp_big));
    lp_big.rows = 1u; lp_big.cols = 1u;
    lp_big.A[0][0] = 1; lp_big.b[0] = 1; lp_big.c[0] = 1;
    int64_t x_big[1] = { 10000000000LL };
    int64_t y_big[1] = { 10000000000LL };
    assert(zc_aara_check_dual_opt(&lp_big, 10000000000LL, x_big, 10000000000LL, y_big) == ZC_AARA_OK);
    int64_t x_big_bad[1] = { 10000000001LL };
    assert(zc_aara_check_dual_opt(&lp_big, 10000000000LL, x_big_bad, 10000000000LL, y_big) == ZC_AARA_ERR_DUALITY_GAP);

    printf("  [PASS] Suite 1: LP Primal / Farkas Infeasibility / Strong-Duality Optimality (incl. D=3 fractional, 128-bit gap + 10 adversarial rejections)\n");
}

/* =========================================================================
 * Suite 2: Binomial Basis Polynomials, Pascal Shift & Bivariate Graph Potentials
 * ========================================================================= */

static void suite_2_polynomial_algebra(void) {
    /* Verify exact Pascal shift identity Phi_p(n+1) == p[0] + Phi_{shift(p)}(n) for degrees 1..6 */
    for (uint32_t deg = 1u; deg <= 6u; ++deg) {
        ZcAaraPoly poly, shifted;
        memset(&poly, 0, sizeof(poly));
        memset(&shifted, 0, sizeof(shifted));
        poly.degree = deg;
        poly.D = 1;
        poly.q0 = 7;
        for (uint32_t k = 0u; k < deg; ++k) {
            poly.p[k] = (int64_t)(3u * k + 2u);
        }
        shifted.degree = deg;
        shifted.D = 1;
        shifted.q0 = poly.q0 + poly.p[0];
        assert(zc_aara_poly_shift_vec(deg, poly.p, shifted.p) == ZC_AARA_OK);

        for (uint64_t n = 0u; n <= 35u; ++n) {
            int64_t lhs = 0, rhs = 0;
            assert(zc_aara_poly_eval_num(&poly, n + 1u, &lhs) == ZC_AARA_OK);
            assert(zc_aara_poly_eval_num(&shifted, n, &rhs) == ZC_AARA_OK);
            assert(lhs == rhs);
        }
    }

    /* Degree-2 Vandermonde & Tree Decomposition:
     * Phi(1 + l + r) == p1 + Phi_{p1+p2, p2}(l) + Phi_{p1+p2, p2}(r) + p2 * l * r */
    for (uint64_t l = 0u; l <= 15u; ++l) {
        for (uint64_t r = 0u; r <= 15u; ++r) {
            int64_t p1 = 5, p2 = 3;
            ZcAaraPoly p_root = { 2u, 1, 0, { p1, p2 } };
            ZcAaraPoly p_ch   = { 2u, 1, 0, { p1 + p2, p2 } };
            int64_t v_root = 0, v_l = 0, v_r = 0;
            assert(zc_aara_poly_eval_num(&p_root, 1u + l + r, &v_root) == ZC_AARA_OK);
            assert(zc_aara_poly_eval_num(&p_ch, l, &v_l) == ZC_AARA_OK);
            assert(zc_aara_poly_eval_num(&p_ch, r, &v_r) == ZC_AARA_OK);
            assert(v_root == p1 + v_l + v_r + p2 * (int64_t)(l * r));
        }
    }

    /* Fractional potential ceiling reservation: Phi(n) = (1 + n + C(n,2)) / 3 */
    ZcAaraPoly frac_poly = { 2u, 3, 1, { 1, 1 } };
    uint64_t bytes = 0u;
    assert(zc_aara_poly_reserve_bytes(&frac_poly, 0u, &bytes) == ZC_AARA_OK && bytes == 1u); /* ceil(1/3) = 1 */
    assert(zc_aara_poly_reserve_bytes(&frac_poly, 1u, &bytes) == ZC_AARA_OK && bytes == 1u); /* ceil(2/3) = 1 */
    assert(zc_aara_poly_reserve_bytes(&frac_poly, 2u, &bytes) == ZC_AARA_OK && bytes == 2u); /* ceil(4/3) = 2 */
    assert(zc_aara_poly_reserve_bytes(&frac_poly, 3u, &bytes) == ZC_AARA_OK && bytes == 3u); /* ceil(7/3) = 3 */

    /* Bivariate graph potential monotonicity: V' <= V, E' <= E => Phi(V', E') <= Phi(V, E) */
    ZcAaraGraphPoly gp = { 1, 64, 16, 4, 8, 2 };
    for (uint64_t V = 0u; V <= 12u; ++V) {
        for (uint64_t E = 0u; E <= 12u; ++E) {
            uint64_t b0 = 0u, bV = 0u, bE = 0u;
            assert(zc_aara_graph_reserve_bytes(&gp, V, E, &b0) == ZC_AARA_OK);
            assert(zc_aara_graph_reserve_bytes(&gp, V + 1u, E, &bV) == ZC_AARA_OK);
            assert(zc_aara_graph_reserve_bytes(&gp, V, E + 1u, &bE) == ZC_AARA_OK);
            assert(b0 <= bV && b0 <= bE);
            assert(bV - b0 == (uint64_t)(gp.pV + gp.pV2 * (int64_t)V + gp.pVE * (int64_t)E));
            assert(bE - b0 == (uint64_t)(gp.pE + gp.pVE * (int64_t)V));
        }
    }

    printf("  [PASS] Suite 2: Binomial Basis Polynomials, Pascal Shift (deg 1..6), Tree Decomposition & Bivariate Graph Potential\n");
}

/* =========================================================================
 * Suite 3: Proof-Carrying AARA AST Verifier (Degrees 1, 2, 3) & Rejections
 * ========================================================================= */

static uint32_t add_node(ZcAaraAnnotProg *p, ZcAaraAnnotNode n) {
    assert(p->node_count < ZC_AARA_MAX_NODES);
    uint32_t id = p->node_count++;
    p->nodes[id] = n;
    return id;
}

static void build_filter_list_annot(ZcAaraAnnotProg *prog, uint32_t *out_root) {
    memset(prog, 0, sizeof(*prog));
    prog->degree = 1u;
    prog->D = 1;

    /* Scratch: scopedFrame 32 (nop 0 [16]) -> (32, [16]) -> (32, [16]) */
    ZcAaraAnnotNode n_nop0 = { ZC_AARA_NODE_NOP, 0u, 0u, 0u, 0u, 0, 0, 0, {16}, {16}, {0} };
    uint32_t id_nop0 = add_node(prog, n_nop0);
    ZcAaraAnnotNode n_scr = { ZC_AARA_NODE_SCOPED, id_nop0, 0u, 0u, 32u, 0, 0, 0, {0}, {0}, {0} };
    uint32_t id_scr = add_node(prog, n_scr);

    /* Keep branch: dpsEmit 16 at (48, [16]) -> (32, [16]) */
    ZcAaraAnnotNode n_emit = { ZC_AARA_NODE_DPS_EMIT, 0u, 0u, 0u, 16u, 48, 0, 0, {16}, {16}, {0} };
    uint32_t id_emit = add_node(prog, n_emit);

    /* Drop branch: weaken(nop 48 [16]) to (48, [16]) -> (32, [16]) */
    ZcAaraAnnotNode n_drop_raw = { ZC_AARA_NODE_NOP, 0u, 0u, 0u, 0u, 48, 0, 0, {16}, {16}, {0} };
    uint32_t id_drop_raw = add_node(prog, n_drop_raw);
    ZcAaraAnnotNode n_drop = { ZC_AARA_NODE_WEAKEN, id_drop_raw, 0u, 0u, 0u, 48, 32, 0, {16}, {16}, {0} };
    uint32_t id_drop = add_node(prog, n_drop);

    /* dynBranch(keep, drop) */
    ZcAaraAnnotNode n_br = { ZC_AARA_NODE_DYN_BRANCH, id_emit, id_drop, 0u, 0u, 0, 0, 0, {0}, {0}, {0} };
    uint32_t id_br = add_node(prog, n_br);

    /* foldList(frame=0, q=32, q'=32, s=0, p=[16], pOut=[0], step=id_br) */
    ZcAaraAnnotNode n_fold = { ZC_AARA_NODE_FOLD_LIST, id_br, 0u, 0u, 0u, 32, 32, 0, {16}, {0}, {0} };
    uint32_t id_fold = add_node(prog, n_fold);

    /* seq(scr, fold) */
    ZcAaraAnnotNode n_seq = { ZC_AARA_NODE_SEQ, id_scr, id_fold, 0u, 0u, 0, 0, 0, {0}, {0}, {0} };
    *out_root = add_node(prog, n_seq);
}

static void build_all_pairs_annot(ZcAaraAnnotProg *prog, uint32_t *out_root) {
    memset(prog, 0, sizeof(*prog));
    prog->degree = 2u;
    prog->D = 1;

    /* innerEmit: dpsEmit 8 at (8, [16, 0]) -> (0, [16, 0]) */
    ZcAaraAnnotNode n_ie = { ZC_AARA_NODE_DPS_EMIT, 0u, 0u, 0u, 8u, 8, 0, 0, {16, 0}, {0}, {0} };
    uint32_t id_ie = add_node(prog, n_ie);

    /* innerLoop: foldList(8, q=0, q'=0, s=0, p=[16, 0], pOut=[8, 0]) */
    ZcAaraAnnotNode n_il = { ZC_AARA_NODE_FOLD_LIST, id_ie, 0u, 0u, 8u, 0, 0, 0, {16, 0}, {8, 0}, {0} };
    uint32_t id_il = add_node(prog, n_il);

    /* outerStep: frame([8, 8], innerLoop) -> [24, 8] -> [16, 8] */
    ZcAaraAnnotNode n_os = { ZC_AARA_NODE_FRAME, id_il, 0u, 0u, 0u, 0, 0, 0, {0}, {0}, {8, 8} };
    uint32_t id_os = add_node(prog, n_os);

    /* outerLoop: foldList(16, q=0, q'=0, s=0, p=[16, 8], pOut=[16, 0]) */
    ZcAaraAnnotNode n_ol = { ZC_AARA_NODE_FOLD_LIST, id_os, 0u, 0u, 16u, 0, 0, 0, {16, 8}, {16, 0}, {0} };
    *out_root = add_node(prog, n_ol);
}

static void build_all_triples_annot(ZcAaraAnnotProg *prog, uint32_t *out_root) {
    memset(prog, 0, sizeof(*prog));
    prog->degree = 3u;
    prog->D = 1;

    /* Mirrors Lean `allTriplesAnnot` verbatim! */
    ZcAaraAnnotNode n_ie = { ZC_AARA_NODE_DPS_EMIT, 0u, 0u, 0u, 4u, 8, 0, 0, {8, 0, 0}, {0}, {0} };
    uint32_t id_ie = add_node(prog, n_ie);

    ZcAaraAnnotNode n_il = { ZC_AARA_NODE_FOLD_LIST, id_ie, 0u, 0u, 4u, 4, 4, 0, {8, 0, 0}, {4, 0, 0}, {0} };
    uint32_t id_il = add_node(prog, n_il);

    ZcAaraAnnotNode n_ms = { ZC_AARA_NODE_FRAME, id_il, 0u, 0u, 0u, 0, 0, 0, {0}, {0}, {8, 4, 0} };
    uint32_t id_ms = add_node(prog, n_ms);

    ZcAaraAnnotNode n_ml = { ZC_AARA_NODE_FOLD_LIST, id_ms, 0u, 0u, 8u, 0, 0, 4, {12, 4, 0}, {12, 0, 0}, {0} };
    uint32_t id_ml = add_node(prog, n_ml);

    ZcAaraAnnotNode n_of = { ZC_AARA_NODE_FRAME, id_ml, 0u, 0u, 0u, 0, 0, 0, {0}, {0}, {0, 4, 4} };
    uint32_t id_of = add_node(prog, n_of);

    ZcAaraAnnotNode n_ow = { ZC_AARA_NODE_WEAKEN, id_of, 0u, 0u, 0u, 0, 0, 0, {12, 8, 4}, {8, 4, 4}, {0} };
    uint32_t id_ow = add_node(prog, n_ow);

    ZcAaraAnnotNode n_ol = { ZC_AARA_NODE_FOLD_LIST, id_ow, 0u, 0u, 8u, 0, 0, 0, {8, 4, 4}, {8, 0, 0}, {0} };
    *out_root = add_node(prog, n_ol);
}

static void suite_3_proof_carrying_aara_verifier(void) {
    /* 3a. seqScopedReuse (128B then 192B -> certified at 192B < 320B) */
    {
        ZcAaraAnnotProg p;
        memset(&p, 0, sizeof(p));
        p.degree = 1u; p.D = 1;
        uint32_t n0 = add_node(&p, (ZcAaraAnnotNode){ ZC_AARA_NODE_NOP, 0u, 0u, 0u, 0u, 64, 0, 0, {0}, {0}, {0} });
        uint32_t s1 = add_node(&p, (ZcAaraAnnotNode){ ZC_AARA_NODE_SCOPED, n0, 0u, 0u, 128u, 0, 0, 0, {0}, {0}, {0} });
        uint32_t n1 = add_node(&p, (ZcAaraAnnotNode){ ZC_AARA_NODE_NOP, 0u, 0u, 0u, 0u, 0, 0, 0, {0}, {0}, {0} });
        uint32_t s2 = add_node(&p, (ZcAaraAnnotNode){ ZC_AARA_NODE_SCOPED, n1, 0u, 0u, 192u, 0, 0, 0, {0}, {0}, {0} });
        uint32_t root = add_node(&p, (ZcAaraAnnotNode){ ZC_AARA_NODE_SEQ, s1, s2, 0u, 0u, 0, 0, 0, {0}, {0}, {0} });

        ZcAaraPoly pin, pout;
        assert(zc_aara_verify_annot(&p, root, &pin, &pout) == ZC_AARA_OK);
        assert(pin.q0 == 192 && pin.p[0] == 0 && pout.q0 == 192);

        ZcAaraTrace tr;
        TestOracleCtx octx = { 1u, 0u };
        assert(zc_aara_eval_trace_rec(&p, root, 0u, 0u, test_oracle, &octx, &tr) == ZC_AARA_OK);
        assert(tr.hwm == 192 && tr.net == 0);
    }

    /* 3b. filterList across 4 dynamic oracles and n = 0..30 */
    {
        ZcAaraAnnotProg p;
        uint32_t root = 0u;
        build_filter_list_annot(&p, &root);
        ZcAaraPoly pin, pout;
        assert(zc_aara_verify_annot(&p, root, &pin, &pout) == ZC_AARA_OK);
        assert(pin.q0 == 32 && pin.p[0] == 16);

        for (uint32_t mode = 0u; mode < 4u; ++mode) {
            TestOracleCtx octx = { 0xCAFEBABEULL + mode, mode };
            for (uint64_t n = 0u; n <= 30u; ++n) {
                ZcAaraTrace tr;
                uint64_t res_b = 0u;
                int64_t phi_in = 0, phi_out = 0;
                assert(zc_aara_eval_trace_rec(&p, root, n, 0u, test_oracle, &octx, &tr) == ZC_AARA_OK);
                assert(zc_aara_poly_reserve_bytes(&pin, n, &res_b) == ZC_AARA_OK);
                assert(zc_aara_poly_eval_num(&pin, n, &phi_in) == ZC_AARA_OK);
                assert(zc_aara_poly_eval_num(&pout, n, &phi_out) == ZC_AARA_OK);
                assert(tr.hwm <= (int64_t)res_b);
                assert(tr.net + phi_out <= phi_in);
            }
        }
    }

    /* 3c. allPairs (degree 2): exact hwm == 16 n + 8 C(n,2), net == 8 C(n,2) */
    {
        ZcAaraAnnotProg p;
        uint32_t root = 0u;
        build_all_pairs_annot(&p, &root);
        ZcAaraPoly pin, pout;
        assert(zc_aara_verify_annot(&p, root, &pin, &pout) == ZC_AARA_OK);
        assert(pin.q0 == 0 && pin.p[0] == 16 && pin.p[1] == 8);

        TestOracleCtx octx = { 0u, 0u };
        for (uint64_t n = 0u; n <= 25u; ++n) {
            ZcAaraTrace tr;
            uint64_t c2 = 0u, res_b = 0u;
            assert(zc_aara_choose_u64(n, 2u, &c2));
            assert(zc_aara_eval_trace_rec(&p, root, n, 0u, test_oracle, &octx, &tr) == ZC_AARA_OK);
            assert(zc_aara_poly_reserve_bytes(&pin, n, &res_b) == ZC_AARA_OK);
            assert(tr.hwm == (int64_t)(16u * n + 8u * c2));
            assert(tr.net == (int64_t)(8u * c2));
            assert((uint64_t)tr.hwm == res_b);
        }
    }

    /* 3d. allTriples (degree 3): hwm <= 8 n + 4 C(n,2) + 4 C(n,3), exact net == 4 C(n,3) */
    {
        ZcAaraAnnotProg p;
        uint32_t root = 0u;
        build_all_triples_annot(&p, &root);
        ZcAaraPoly pin, pout;
        assert(zc_aara_verify_annot(&p, root, &pin, &pout) == ZC_AARA_OK);
        assert(pin.q0 == 0 && pin.p[0] == 8 && pin.p[1] == 4 && pin.p[2] == 4);

        TestOracleCtx octx = { 0u, 0u };
        for (uint64_t n = 0u; n <= 16u; ++n) {
            ZcAaraTrace tr;
            uint64_t c3 = 0u, res_b = 0u;
            int64_t phi_in = 0, phi_out = 0;
            assert(zc_aara_choose_u64(n, 3u, &c3));
            assert(zc_aara_eval_trace_rec(&p, root, n, 0u, test_oracle, &octx, &tr) == ZC_AARA_OK);
            assert(zc_aara_poly_reserve_bytes(&pin, n, &res_b) == ZC_AARA_OK);
            assert(zc_aara_poly_eval_num(&pin, n, &phi_in) == ZC_AARA_OK);
            assert(zc_aara_poly_eval_num(&pout, n, &phi_out) == ZC_AARA_OK);
            assert(tr.hwm <= (int64_t)res_b);
            assert(tr.net == (int64_t)(4u * c3));
            assert(tr.net + phi_out <= phi_in);
        }
    }

    /* 3e. Adversarial AST rejections (10 negative cases) */
    {
        ZcAaraAnnotProg bad;
        /* (1) dpsEmit with insufficient q_in */
        memset(&bad, 0, sizeof(bad));
        bad.degree = 1u; bad.D = 1;
        add_node(&bad, (ZcAaraAnnotNode){ ZC_AARA_NODE_DPS_EMIT, 0u, 0u, 0u, 16u, 15, 0, 0, {0}, {0}, {0} });
        assert(zc_aara_verify_annot(&bad, 0u, NULL, NULL) == ZC_AARA_ERR_ANNOT_INVALID);

        /* (2) SEQ mismatch */
        memset(&bad, 0, sizeof(bad));
        bad.degree = 1u; bad.D = 1;
        add_node(&bad, (ZcAaraAnnotNode){ ZC_AARA_NODE_NOP, 0u, 0u, 0u, 0u, 10, 0, 0, {0}, {0}, {0} });
        add_node(&bad, (ZcAaraAnnotNode){ ZC_AARA_NODE_NOP, 0u, 0u, 0u, 0u, 11, 0, 0, {0}, {0}, {0} });
        add_node(&bad, (ZcAaraAnnotNode){ ZC_AARA_NODE_SEQ, 0u, 1u, 0u, 0u, 0, 0, 0, {0}, {0}, {0} });
        assert(zc_aara_verify_annot(&bad, 2u, NULL, NULL) == ZC_AARA_ERR_ANNOT_INVALID);

        /* (3) DYN_BRANCH mismatched outputs */
        memset(&bad, 0, sizeof(bad));
        bad.degree = 1u; bad.D = 1;
        add_node(&bad, (ZcAaraAnnotNode){ ZC_AARA_NODE_DPS_EMIT, 0u, 0u, 0u, 16u, 32, 0, 0, {0}, {0}, {0} });
        add_node(&bad, (ZcAaraAnnotNode){ ZC_AARA_NODE_NOP, 0u, 0u, 0u, 0u, 32, 0, 0, {0}, {0}, {0} });
        add_node(&bad, (ZcAaraAnnotNode){ ZC_AARA_NODE_DYN_BRANCH, 0u, 1u, 0u, 0u, 0, 0, 0, {0}, {0}, {0} });
        assert(zc_aara_verify_annot(&bad, 2u, NULL, NULL) == ZC_AARA_ERR_ANNOT_INVALID);

        /* (4) Reversed WEAKEN (trying to forge potential out of thin air!) */
        memset(&bad, 0, sizeof(bad));
        bad.degree = 1u; bad.D = 1;
        add_node(&bad, (ZcAaraAnnotNode){ ZC_AARA_NODE_NOP, 0u, 0u, 0u, 0u, 10, 0, 0, {0}, {0}, {0} });
        add_node(&bad, (ZcAaraAnnotNode){ ZC_AARA_NODE_WEAKEN, 0u, 0u, 0u, 0u, 5, 10, 0, {0}, {0}, {0} });
        assert(zc_aara_verify_annot(&bad, 1u, NULL, NULL) == ZC_AARA_ERR_ANNOT_INVALID);

        /* (5) Negative FRAME vector */
        memset(&bad, 0, sizeof(bad));
        bad.degree = 1u; bad.D = 1;
        add_node(&bad, (ZcAaraAnnotNode){ ZC_AARA_NODE_NOP, 0u, 0u, 0u, 0u, 10, 0, 0, {5}, {0}, {0} });
        add_node(&bad, (ZcAaraAnnotNode){ ZC_AARA_NODE_FRAME, 0u, 0u, 0u, 0u, 0, 0, 0, {0}, {0}, {-1} });
        assert(zc_aara_verify_annot(&bad, 1u, NULL, NULL) == ZC_AARA_ERR_ANNOT_INVALID);

        /* (6) FOLD_LIST claiming quadratic reclaimed pOut = [0, 8] (violates shiftPoly pOut <= pOut!) */
        uint32_t ap_root = 0u;
        build_all_pairs_annot(&bad, &ap_root);
        bad.nodes[ap_root].p_out[1] = 8;
        assert(zc_aara_verify_annot(&bad, ap_root, NULL, NULL) == ZC_AARA_ERR_ANNOT_INVALID);

        /* (7) FOLD_LIST claiming pOut[0] > D * frame + s */
        build_all_pairs_annot(&bad, &ap_root);
        bad.nodes[ap_root].p_out[0] = 17; /* frame = 16, s = 0 -> max 16 */
        assert(zc_aara_verify_annot(&bad, ap_root, NULL, NULL) == ZC_AARA_ERR_ANNOT_INVALID);

        /* (8) Cyclic AST: node 0 -> node 1 -> node 0 */
        memset(&bad, 0, sizeof(bad));
        bad.degree = 1u; bad.D = 1;
        add_node(&bad, (ZcAaraAnnotNode){ ZC_AARA_NODE_SCOPED, 1u, 0u, 0u, 8u, 0, 0, 0, {0}, {0}, {0} });
        add_node(&bad, (ZcAaraAnnotNode){ ZC_AARA_NODE_SCOPED, 0u, 0u, 0u, 8u, 0, 0, 0, {0}, {0}, {0} });
        assert(zc_aara_verify_annot(&bad, 0u, NULL, NULL) == ZC_AARA_ERR_CYCLE_DETECTED);

        /* (9) Out-of-bounds child */
        memset(&bad, 0, sizeof(bad));
        bad.degree = 1u; bad.D = 1;
        add_node(&bad, (ZcAaraAnnotNode){ ZC_AARA_NODE_SCOPED, 99u, 0u, 0u, 8u, 0, 0, 0, {0}, {0}, {0} });
        assert(zc_aara_verify_annot(&bad, 0u, NULL, NULL) == ZC_AARA_ERR_INVALID_ARG);

        /* (10) Invalid D <= 0 */
        build_all_pairs_annot(&bad, &ap_root);
        bad.D = 0;
        assert(zc_aara_verify_annot(&bad, ap_root, NULL, NULL) == ZC_AARA_ERR_INVALID_ARG);

        /* (11) WEAKEN attempting to forge negative output potential q_out < 0 or p_out[k] < 0 */
        memset(&bad, 0, sizeof(bad));
        bad.degree = 2u; bad.D = 1;
        add_node(&bad, (ZcAaraAnnotNode){ ZC_AARA_NODE_NOP, 0u, 0u, 0u, 0u, 10, 0, 0, {5, 0}, {0}, {0} });
        add_node(&bad, (ZcAaraAnnotNode){ ZC_AARA_NODE_WEAKEN, 0u, 0u, 0u, 0u, 10, -1, 0, {5, 0}, {5, 0}, {0} });
        assert(zc_aara_verify_annot(&bad, 1u, NULL, NULL) == ZC_AARA_ERR_ANNOT_INVALID);
        bad.nodes[1].q_out = 0;
        bad.nodes[1].p_out[1] = -2;
        assert(zc_aara_verify_annot(&bad, 1u, NULL, NULL) == ZC_AARA_ERR_ANNOT_INVALID);

        /* (12) FOLD_LIST attempting negative q_out or negative higher-degree p_out */
        memset(&bad, 0, sizeof(bad));
        bad.degree = 2u; bad.D = 1;
        add_node(&bad, (ZcAaraAnnotNode){ ZC_AARA_NODE_NOP, 0u, 0u, 0u, 0u, 0, 0, 0, {0, 0}, {0}, {0} });
        add_node(&bad, (ZcAaraAnnotNode){ ZC_AARA_NODE_FOLD_LIST, 0u, 0u, 0u, 0u, 0, -5, 0, {0, 0}, {0, 0}, {0} });
        assert(zc_aara_verify_annot(&bad, 1u, NULL, NULL) == ZC_AARA_ERR_ANNOT_INVALID);
        bad.nodes[1].q_out = 0;
        bad.nodes[1].p_out[1] = -8;
        assert(zc_aara_verify_annot(&bad, 1u, NULL, NULL) == ZC_AARA_ERR_ANNOT_INVALID);

        /* (13) Self-loop cycle: node 0 -> node 0 */
        memset(&bad, 0, sizeof(bad));
        bad.degree = 1u; bad.D = 1;
        add_node(&bad, (ZcAaraAnnotNode){ ZC_AARA_NODE_SCOPED, 0u, 0u, 0u, 8u, 0, 0, 0, {0}, {0}, {0} });
        assert(zc_aara_verify_annot(&bad, 0u, NULL, NULL) == ZC_AARA_ERR_CYCLE_DETECTED);
    }

    /* 3f. DAG sharing (same child referenced by both SEQ & DYN_BRANCH) + 128-node iterative chain */
    {
        ZcAaraAnnotProg dag;
        memset(&dag, 0, sizeof(dag));
        dag.degree = 1u; dag.D = 1;
        uint32_t leaf = add_node(&dag, (ZcAaraAnnotNode){ ZC_AARA_NODE_NOP, 0u, 0u, 0u, 0u, 0, 0, 0, {4}, {0}, {0} });
        uint32_t sc   = add_node(&dag, (ZcAaraAnnotNode){ ZC_AARA_NODE_SCOPED, leaf, 0u, 0u, 64u, 0, 0, 0, {0}, {0}, {0} });
        uint32_t sq   = add_node(&dag, (ZcAaraAnnotNode){ ZC_AARA_NODE_SEQ, sc, sc, 0u, 0u, 0, 0, 0, {0}, {0}, {0} });
        uint32_t br   = add_node(&dag, (ZcAaraAnnotNode){ ZC_AARA_NODE_DYN_BRANCH, sq, sc, 0u, 0u, 0, 0, 0, {0}, {0}, {0} });
        ZcAaraPoly pin, pout;
        assert(zc_aara_verify_annot(&dag, br, &pin, &pout) == ZC_AARA_OK);
        assert(pin.q0 == 64 && pin.p[0] == 4 && pout.q0 == 64 && pout.p[0] == 4);

        /* Max-depth 128-node chain verified iteratively in O(1) C stack */
        ZcAaraAnnotProg deep;
        memset(&deep, 0, sizeof(deep));
        deep.degree = 1u; deep.D = 1;
        uint32_t prev = add_node(&deep, (ZcAaraAnnotNode){ ZC_AARA_NODE_NOP, 0u, 0u, 0u, 0u, 0, 0, 0, {0}, {0}, {0} });
        for (uint32_t i = 1u; i < ZC_AARA_MAX_NODES; ++i) {
            prev = add_node(&deep, (ZcAaraAnnotNode){ ZC_AARA_NODE_SCOPED, prev, 0u, 0u, 8u, 0, 0, 0, {0}, {0}, {0} });
        }
        assert(zc_aara_verify_annot(&deep, prev, &pin, &pout) == ZC_AARA_OK);
        assert(pin.q0 == (int64_t)(8u * (ZC_AARA_MAX_NODES - 1u)));
        assert(pout.q0 == pin.q0);
    }

    printf("  [PASS] Suite 3: Proof-Carrying AARA AST Verifier (iterative O(1)-stack, DAG sharing, 128-deep chain, deg 1/2/3 + 13 adversarial rejections)\n");
}

/* =========================================================================
 * Suite 4: Live Brique 1 (ZcRegionStack + DPS) + Brique 2 Pre-Reservation
 * ========================================================================= */

/* Live framed recursive balanced tree builder pushing real 24B LIFO frames onto Brique 1 ZcRegionStack */
static ZcRdStatus build_framed_balanced_tree(
    ZcRegionStack *rs, ZcDpsCursor *c, uint32_t depth, int64_t base_val
) {
    uint32_t r_frame = 0u;
    ZcRdStatus st = zc_rstack_push(rs, 24u, &r_frame);
    if (st != ZC_RD_OK) return st;

    if (depth == 0u) {
        st = zc_dps_write_tree_leaf(rs, c, base_val);
    } else {
        int64_t left_val = 0, right_val = 0;
        if (!zc_rd_checked_mul2_add_i64(base_val, 1, &left_val) ||
            !zc_rd_checked_mul2_add_i64(base_val, 2, &right_val)) {
            (void)zc_rstack_pop(rs, r_frame);
            return ZC_RD_ERR_ARITH_OVERFLOW;
        }
        st = zc_dps_write_tree_node_hdr(rs, c, base_val);
        if (st == ZC_RD_OK) st = build_framed_balanced_tree(rs, c, depth - 1u, left_val);
        if (st == ZC_RD_OK) st = build_framed_balanced_tree(rs, c, depth - 1u, right_val);
    }

    ZcRdStatus pop_st = zc_rstack_pop(rs, r_frame);
    return (st != ZC_RD_OK) ? st : pop_st;
}

/* Live nested-frame recursive allPairs pushing real 16B outer / 8B inner LIFO frames onto ZcRegionStack */
static ZcRdStatus run_framed_allpairs_inner(
    ZcRegionStack *rs, ZcDpsCursor *c, uint32_t i, uint32_t j_cur, uint32_t n
) {
    if (j_cur >= n) return ZC_RD_OK;
    uint32_t r_in = 0u;
    ZcRdStatus st = zc_rstack_push(rs, 8u, &r_in);
    if (st != ZC_RD_OK) return st;
    st = zc_dps_write_u32(rs, c, i);
    if (st == ZC_RD_OK) st = zc_dps_write_u32(rs, c, j_cur);
    if (st == ZC_RD_OK) st = run_framed_allpairs_inner(rs, c, i, j_cur + 1u, n);
    ZcRdStatus pop_st = zc_rstack_pop(rs, r_in);
    return (st != ZC_RD_OK) ? st : pop_st;
}

static ZcRdStatus run_framed_allpairs_outer(
    ZcRegionStack *rs, ZcDpsCursor *c, uint32_t i, uint32_t n
) {
    if (i >= n) return ZC_RD_OK;
    uint32_t r_out = 0u;
    ZcRdStatus st = zc_rstack_push(rs, 16u, &r_out);
    if (st != ZC_RD_OK) return st;
    st = run_framed_allpairs_inner(rs, c, i, i + 1u, n);
    if (st == ZC_RD_OK) st = run_framed_allpairs_outer(rs, c, i + 1u, n);
    ZcRdStatus pop_st = zc_rstack_pop(rs, r_out);
    return (st != ZC_RD_OK) ? st : pop_st;
}

static void suite_4_live_brique1_integration(void) {
    /* 4a. Dynamic filterList -> exact Brique 1 pre-reservation -> 0 OOM */
    {
        ZcAaraAnnotProg prog;
        uint32_t root = 0u;
        build_filter_list_annot(&prog, &root);
        ZcAaraPoly pin;
        assert(zc_aara_verify_annot(&prog, root, &pin, NULL) == ZC_AARA_OK);

        _Alignas(16) uint8_t backing[4096];
        for (uint32_t n = 0u; n <= 64u; n += 7u) {
            uint64_t total_hwm = 0u;
            assert(zc_aara_poly_reserve_bytes(&pin, n, &total_hwm) == ZC_AARA_OK);
            uint32_t dps_cap = 16u * n; /* 2 x int64_t per kept item */
            uint32_t scratch_cap = 32u;
            assert(total_hwm == (uint64_t)dps_cap + scratch_cap);

            ZcRegionStack rs;
            assert(zc_rstack_init(&rs, backing, (uint32_t)total_hwm) == ZC_RD_OK);
            uint32_t r_caller = 0u, r_scratch = 0u;
            assert(zc_rstack_push(&rs, dps_cap, &r_caller) == ZC_RD_OK);
            ZcDpsCursor cur;
            assert(zc_rstack_alloc_cursor(&rs, r_caller, dps_cap, &cur) == ZC_RD_OK);

            /* Enter inner scratch frame (32B), filter dynamically, pop in O(1) */
            assert(zc_rstack_push(&rs, scratch_cap, &r_scratch) == ZC_RD_OK);
            uint32_t kept = 0u;
            TestOracleCtx octx = { 0x12345ULL + n, 3u };
            for (uint32_t i = 0u; i < n; ++i) {
                if (test_oracle(0u, i, &octx)) {
                    assert(zc_dps_write_i64(&rs, &cur, (int64_t)i) == ZC_RD_OK);
                    assert(zc_dps_write_i64(&rs, &cur, (int64_t)(i * i)) == ZC_RD_OK);
                    kept += 1u;
                }
            }
            assert(kept <= n); /* Sized type: List^{kept} <: List^n */
            assert(zc_rstack_pop(&rs, r_scratch) == ZC_RD_OK);

            ZcPackedSlice slice;
            assert(zc_dps_seal(&rs, &cur, &slice) == ZC_RD_OK);
            assert(slice.len_bytes == kept * 16u);
            assert(rs.peak_reserved_bytes == (uint32_t)total_hwm);
            /* Verify every kept element bit-for-bit */
            uint32_t idx = 0u;
            for (uint32_t i = 0u; i < n; ++i) {
                if (test_oracle(0u, i, &octx)) {
                    int64_t v0 = 0, v1 = 0;
                    assert(zc_dps_read_i64(&rs, slice, idx * 16u, &v0) == ZC_RD_OK);
                    assert(zc_dps_read_i64(&rs, slice, idx * 16u + 8u, &v1) == ZC_RD_OK);
                    assert(v0 == (int64_t)i && v1 == (int64_t)(i * i));
                    idx += 1u;
                }
            }
            assert(zc_rstack_pop(&rs, r_caller) == ZC_RD_OK);
        }
    }

    /* 4b. Balanced binary tree N = 511 (depth = 8): live 24B LIFO call frames + Brique 1 DPS! */
    {
        uint64_t hwm_b = 0u, dps_b = 0u;
        assert(zc_aara_balanced_tree_budget(511u, 24u, 16u, &hwm_b, &dps_b) == ZC_AARA_OK);
        assert(dps_b == 8176u);
        assert(hwm_b == 8392u); /* 24 * 9 + 16 * 511 = 8392 (vs naive 20440!) */
        assert(zc_dps_balanced_tree_nodes(8u) == 511u);

        /* Exact pre-reservation hwm_b = 8392B: 0 OOM, peak == 8392B exact! */
        _Alignas(16) uint8_t tree_buf[8400];
        ZcRegionStack rs;
        assert(zc_rstack_init(&rs, tree_buf, (uint32_t)hwm_b) == ZC_RD_OK);
        uint32_t r0 = 0u;
        assert(zc_rstack_push(&rs, (uint32_t)dps_b, &r0) == ZC_RD_OK);
        ZcDpsCursor cur;
        assert(zc_rstack_alloc_cursor(&rs, r0, (uint32_t)dps_b, &cur) == ZC_RD_OK);
        assert(build_framed_balanced_tree(&rs, &cur, 8u, 1) == ZC_RD_OK);

        ZcPackedSlice slice;
        assert(zc_dps_seal(&rs, &cur, &slice) == ZC_RD_OK);
        assert(slice.len_bytes == 8176u);
        assert(rs.peak_reserved_bytes == 8392u); /* Exact hwm_b with live 24B call frames! */
        assert(rs.total_pushes == 512u && rs.total_pops == 511u);
        uint32_t nodes = 0u;
        int64_t sum = 0;
        assert(zc_dps_tree_sum_and_verify(&rs, slice, &nodes, &sum) == ZC_RD_OK);
        assert(nodes == 511u);
        assert(zc_rstack_pop(&rs, r0) == ZC_RD_OK);

        /* Sharpness check: 8B below hwm_b (8384B) MUST trigger ZC_RD_ERR_OOM! */
        ZcRegionStack rs_short;
        assert(zc_rstack_init(&rs_short, tree_buf, (uint32_t)(hwm_b - 8u)) == ZC_RD_OK);
        uint32_t r_s = 0u;
        assert(zc_rstack_push(&rs_short, (uint32_t)dps_b, &r_s) == ZC_RD_OK);
        ZcDpsCursor cur_s;
        assert(zc_rstack_alloc_cursor(&rs_short, r_s, (uint32_t)dps_b, &cur_s) == ZC_RD_OK);
        assert(build_framed_balanced_tree(&rs_short, &cur_s, 8u, 1) == ZC_RD_ERR_OOM);
    }

    /* 4c. Dynamic two-pass filterGraph (V = 24, E = 60) with sequential scratch REUSE! */
    {
        uint64_t V = 24u, E = 60u;
        uint64_t hwm_b = 0u, dps_b = 0u;
        assert(zc_aara_filter_graph_budget(V, E, 16u, 48u, 32u, 16u, 8u, &hwm_b, &dps_b) == ZC_AARA_OK);
        assert(dps_b == 16u + 16u * 24u + 8u * 60u); /* 880B */
        assert(hwm_b == dps_b + 48u);                /* 928B (NOT 960B: reuses 48B scratch!) */

        /* Backing buffer sized STRICTLY to hwm_b = 928B (would OOM without scratch reuse!) */
        _Alignas(16) uint8_t gbuf[928];
        ZcRegionStack rs;
        assert(zc_rstack_init(&rs, gbuf, (uint32_t)hwm_b) == ZC_RD_OK);
        uint32_t r_out = 0u, r_vscr = 0u, r_escr = 0u;
        assert(zc_rstack_push(&rs, (uint32_t)dps_b, &r_out) == ZC_RD_OK);
        ZcDpsCursor cur;
        assert(zc_rstack_alloc_cursor(&rs, r_out, (uint32_t)dps_b, &cur) == ZC_RD_OK);

        /* Header (16B) */
        assert(zc_dps_write_u64(&rs, &cur, V) == ZC_RD_OK);
        assert(zc_dps_write_u64(&rs, &cur, E) == ZC_RD_OK);

        /* Pass 1: Vertex filter inside 48B scratch frame -> pops in O(1) */
        assert(zc_rstack_push(&rs, 48u, &r_vscr) == ZC_RD_OK);
        uint64_t kept_v = 0u;
        for (uint64_t v = 0u; v < V; ++v) {
            if ((v % 3u) != 0u) {
                assert(zc_dps_write_u64(&rs, &cur, v) == ZC_RD_OK);
                assert(zc_dps_write_u64(&rs, &cur, v * 10u) == ZC_RD_OK);
                kept_v += 1u;
            }
        }
        assert(zc_rstack_pop(&rs, r_vscr) == ZC_RD_OK);

        /* Pass 2: Edge filter inside 32B scratch frame (reusing the exact 48B popped slot!) */
        assert(zc_rstack_push(&rs, 32u, &r_escr) == ZC_RD_OK);
        uint64_t kept_e = 0u;
        for (uint64_t e = 0u; e < E; ++e) {
            if ((e % 2u) == 0u) {
                assert(zc_dps_write_u64(&rs, &cur, e) == ZC_RD_OK);
                kept_e += 1u;
            }
        }
        assert(zc_rstack_pop(&rs, r_escr) == ZC_RD_OK);

        ZcPackedSlice gslice;
        assert(zc_dps_seal(&rs, &cur, &gslice) == ZC_RD_OK);
        assert(kept_v <= V && kept_e <= E);
        assert(gslice.len_bytes == 16u + kept_v * 16u + kept_e * 8u);
        assert(rs.peak_reserved_bytes == (uint32_t)hwm_b); /* Exact 928B peak with scratch reuse! */
        assert(zc_rstack_pop(&rs, r_out) == ZC_RD_OK);
    }

    /* 4d. Quadratic allPairs with live nested 16B/8B LIFO call frames + Brique 1 DPS! */
    {
        ZcAaraAnnotProg prog;
        uint32_t root = 0u;
        build_all_pairs_annot(&prog, &root);
        ZcAaraPoly pin;
        assert(zc_aara_verify_annot(&prog, root, &pin, NULL) == ZC_AARA_OK);

        /* n = 12: live nested 16B outer + 8B inner frames on ZcRegionStack (max depth 13 <= 32) */
        uint64_t n = 12u, hwm_b = 0u, c2 = 0u;
        assert(zc_aara_poly_reserve_bytes(&pin, n, &hwm_b) == ZC_AARA_OK);
        assert(zc_aara_choose_u64(n, 2u, &c2) && c2 == 66u);
        assert(hwm_b == 16u * 12u + 8u * 66u); /* 720 B exact */

        uint32_t dps_cap = (uint32_t)(8u * c2); /* 528 B */
        _Alignas(16) uint8_t pbuf[720];
        ZcRegionStack rs;
        assert(zc_rstack_init(&rs, pbuf, (uint32_t)hwm_b) == ZC_RD_OK);
        uint32_t r0 = 0u;
        assert(zc_rstack_push(&rs, dps_cap, &r0) == ZC_RD_OK);
        ZcDpsCursor cur;
        assert(zc_rstack_alloc_cursor(&rs, r0, dps_cap, &cur) == ZC_RD_OK);

        assert(run_framed_allpairs_outer(&rs, &cur, 0u, (uint32_t)n) == ZC_RD_OK);
        ZcPackedSlice pslice;
        assert(zc_dps_seal(&rs, &cur, &pslice) == ZC_RD_OK);
        assert(pslice.len_bytes == 528u);
        assert(rs.peak_reserved_bytes == 720u); /* Exact hwm_b = 528 DPS + 192 nested frames! */
        uint32_t off = 0u;
        for (uint32_t i = 0u; i < (uint32_t)n; ++i) {
            for (uint32_t j = i + 1u; j < (uint32_t)n; ++j) {
                uint32_t ri = 0u, rj = 0u;
                assert(zc_dps_read_u32(&rs, pslice, off, &ri) == ZC_RD_OK);
                assert(zc_dps_read_u32(&rs, pslice, off + 4u, &rj) == ZC_RD_OK);
                assert(ri == i && rj == j);
                off += 8u;
            }
        }
        assert(zc_rstack_pop(&rs, r0) == ZC_RD_OK);

        /* Sharpness check: 8B below hwm_b (712B) MUST trigger ZC_RD_ERR_OOM! */
        ZcRegionStack rs_short;
        assert(zc_rstack_init(&rs_short, pbuf, (uint32_t)(hwm_b - 8u)) == ZC_RD_OK);
        uint32_t r_s = 0u;
        assert(zc_rstack_push(&rs_short, dps_cap, &r_s) == ZC_RD_OK);
        ZcDpsCursor cur_s;
        assert(zc_rstack_alloc_cursor(&rs_short, r_s, dps_cap, &cur_s) == ZC_RD_OK);
        assert(run_framed_allpairs_outer(&rs_short, &cur_s, 0u, (uint32_t)n) == ZC_RD_ERR_OOM);
    }

    printf("  [PASS] Suite 4: Live Brique 1 (ZcRegionStack + DPS) + Brique 2 Integration (exact HWM + sharpness OOM checks on filterList, 511-node framed tree, filterGraph, framed allPairs)\n");
}

/* =========================================================================
 * Suite 5: Overflow & Boundary Hardening
 * ========================================================================= */

static void suite_5_overflow_and_boundaries(void) {
    int64_t out = 0;
    assert(!zc_aara_add_i64(INT64_MAX, 1, &out));
    assert(!zc_aara_add_i64(INT64_MIN, -1, &out));
    assert(!zc_aara_sub_i64(INT64_MIN, 1, &out));
    assert(!zc_aara_sub_i64(INT64_MAX, -1, &out));
    assert(!zc_aara_mul_i64(INT64_MIN, -1, &out));
    assert(!zc_aara_mul_i64(-1, INT64_MIN, &out));
    assert(!zc_aara_mul_i64(INT64_MAX, 2, &out));
    assert(zc_aara_mul_i64(0, INT64_MIN, &out) && out == 0);

    uint64_t c = 0u;
    assert(zc_aara_choose_u64(0u, 0u, &c) && c == 1u);
    assert(zc_aara_choose_u64(0u, 1u, &c) && c == 0u);
    assert(zc_aara_choose_u64(60u, 3u, &c) && c == 34220u);
    /* Huge binomial overflows cleanly without UB */
    assert(!zc_aara_choose_u64(1000000u, 6u, &c));

    /* LP overflow detection */
    ZcAaraLp lp_ov;
    memset(&lp_ov, 0, sizeof(lp_ov));
    lp_ov.rows = 1u; lp_ov.cols = 1u;
    lp_ov.A[0][0] = INT64_MAX;
    lp_ov.b[0] = 1;
    int64_t x_ov[1] = { 2 };
    assert(zc_aara_check_primal(&lp_ov, 1, x_ov) == ZC_AARA_ERR_OVERFLOW);

    /* Balanced tree budget at n = 0 */
    uint64_t hwm = 99u, dps = 99u;
    assert(zc_aara_balanced_tree_budget(0u, 24u, 16u, &hwm, &dps) == ZC_AARA_OK);
    assert(hwm == 0u && dps == 0u);
    /* Balanced tree budget overflow */
    assert(zc_aara_balanced_tree_budget(UINT64_MAX, 24u, 16u, &hwm, &dps) == ZC_AARA_ERR_OVERFLOW);

    /* Exact portable 128-bit product equality edge cases (incl. INT64_MIN & zero) */
    assert(zc_aara_mul_eq_i128(INT64_MIN, -1, 1, INT64_MIN) == false);
    assert(zc_aara_mul_eq_i128(INT64_MIN, -2, -INT64_MAX - 1, -2) == true);
    assert(zc_aara_mul_eq_i128(0, INT64_MIN, INT64_MAX, 0) == true);
    assert(zc_aara_mul_eq_i128(10000000000LL, 10000000000LL, 10000000000LL, 10000000000LL) == true);
    assert(zc_aara_mul_eq_i128(10000000000LL, 10000000000LL, 10000000000LL, -10000000000LL) == false);

    /* Zero-coefficient short-circuit avoids false overflow in poly & graph evaluators */
    {
        ZcAaraPoly p_lin;
        memset(&p_lin, 0, sizeof(p_lin));
        p_lin.degree = 2u; p_lin.D = 1; p_lin.q0 = 0; p_lin.p[0] = 16; p_lin.p[1] = 0;
        int64_t val = 0;
        assert(zc_aara_poly_eval_num(&p_lin, 5000000000ULL, &val) == ZC_AARA_OK);
        assert(val == 80000000000LL);

        ZcAaraGraphPoly gp_lin = { 1, 64, 16, 0, 8, 0 };
        uint64_t gbytes = 0u;
        assert(zc_aara_graph_reserve_bytes(&gp_lin, 5000000000ULL, 5000000000ULL, &gbytes) == ZC_AARA_OK);
        assert(gbytes == 120000000064ULL);
    }

    /* NULL / OOB argument hardening */
    {
        ZcAaraAnnotProg prog;
        memset(&prog, 0, sizeof(prog));
        prog.degree = 1u; prog.D = 1; prog.node_count = 1u;
        ZcAaraTrace tr;
        assert(zc_aara_eval_trace_rec(NULL, 0u, 0u, 0u, NULL, NULL, &tr) == ZC_AARA_ERR_INVALID_ARG);
        assert(zc_aara_eval_trace_rec(&prog, 0u, 0u, 0u, NULL, NULL, NULL) == ZC_AARA_ERR_INVALID_ARG);
        assert(zc_aara_eval_trace_rec(&prog, 99u, 0u, 0u, NULL, NULL, &tr) == ZC_AARA_ERR_INVALID_ARG);
        prog.node_count = ZC_AARA_MAX_NODES + 1u;
        assert(zc_aara_eval_trace_rec(&prog, 0u, 0u, 0u, NULL, NULL, &tr) == ZC_AARA_ERR_INVALID_ARG);
        assert(!zc_aara_choose_u64(5u, 2u, NULL));
        assert(!zc_aara_ceil_div_nonneg(5, 2, NULL));
        assert(!zc_aara_trace_seq((ZcAaraTrace){0, 0}, (ZcAaraTrace){0, 0}, NULL));
        assert(!zc_aara_trace_scoped(8u, (ZcAaraTrace){0, 0}, NULL));
    }

    /* log2_floor boundaries */
    assert(zc_aara_log2_floor(0u) == 0u);
    assert(zc_aara_log2_floor(1u) == 0u);
    assert(zc_aara_log2_floor(2u) == 1u);
    assert(zc_aara_log2_floor(511u) == 8u);
    assert(zc_aara_log2_floor(512u) == 9u);

    printf("  [PASS] Suite 5: Overflow, 128-bit Gap, Zero-Coeff Short-Circuit & NULL/OOB Hardening\n");
}

int main(void) {
    printf("=== Brique 2: Polynomial AARA, Sized Types & Farkas Certificates (C11 Zero-Heap) ===\n");
    suite_1_lp_farkas_duality();
    suite_2_polynomial_algebra();
    suite_3_proof_carrying_aara_verifier();
    suite_4_live_brique1_integration();
    suite_5_overflow_and_boundaries();
    printf("=== ALL 5 BRIQUE 2 C11 SUITES PASSED ===\n");
    return 0;
}
