/*
 * test_region_dps.c - Exhaustive Strict ISO C11 Test Suite for Brique 1
 *                     (LIFO Regions + QTT {0,1,omega} + Gibbon DPS + #1/#2/#10 Bridges)
 */

#include "zcvid_region_dps.h"

#include <assert.h>
#include <stdio.h>
#include <string.h>

static void test_suite_1_qtt_semiring(void) {
    const ZcMult vals[3] = { ZC_MULT_ZERO, ZC_MULT_ONE, ZC_MULT_MANY };

    for (int i = 0; i < 3; i++) {
        ZcMult a = vals[i];
        assert(zc_mult_add(ZC_MULT_ZERO, a) == a);
        assert(zc_mult_add(a, ZC_MULT_ZERO) == a);
        assert(zc_mult_mul(ZC_MULT_ONE, a) == a);
        assert(zc_mult_mul(a, ZC_MULT_ONE) == a);
        assert(zc_mult_mul(ZC_MULT_ZERO, a) == ZC_MULT_ZERO);
        assert(zc_mult_mul(a, ZC_MULT_ZERO) == ZC_MULT_ZERO);
        assert(zc_mult_le(a, a));

        for (int j = 0; j < 3; j++) {
            ZcMult b = vals[j];
            assert(zc_mult_add(a, b) == zc_mult_add(b, a));
            assert(zc_mult_mul(a, b) == zc_mult_mul(b, a));
            /* Exclusive linear ownership: a + b == 1 iff (1,0) or (0,1) */
            bool sum_is_one = (zc_mult_add(a, b) == ZC_MULT_ONE);
            bool excl = (a == ZC_MULT_ONE && b == ZC_MULT_ZERO) ||
                        (a == ZC_MULT_ZERO && b == ZC_MULT_ONE);
            assert(sum_is_one == excl);
            /* Antisymmetry of <= */
            if (zc_mult_le(a, b) && zc_mult_le(b, a)) {
                assert(a == b);
            }
            for (int k = 0; k < 3; k++) {
                ZcMult c = vals[k];
                assert(zc_mult_add(zc_mult_add(a, b), c) == zc_mult_add(a, zc_mult_add(b, c)));
                assert(zc_mult_mul(zc_mult_mul(a, b), c) == zc_mult_mul(a, zc_mult_mul(b, c)));
                assert(zc_mult_mul(a, zc_mult_add(b, c)) ==
                       zc_mult_add(zc_mult_mul(a, b), zc_mult_mul(a, c)));
                assert(zc_mult_mul(zc_mult_add(a, b), c) ==
                       zc_mult_add(zc_mult_mul(a, c), zc_mult_mul(b, c)));
                if (zc_mult_le(a, b) && zc_mult_le(b, c)) {
                    assert(zc_mult_le(a, c));
                }
            }
        }
    }
    /* Non-duplication & linear incomparability */
    assert(zc_mult_add(ZC_MULT_ONE, ZC_MULT_ONE) != ZC_MULT_ONE);
    assert(!zc_mult_le(ZC_MULT_ZERO, ZC_MULT_ONE));
    assert(!zc_mult_le(ZC_MULT_ONE, ZC_MULT_ZERO));
    assert(!zc_mult_discardable(ZC_MULT_ONE));
    assert(zc_mult_discardable(ZC_MULT_ZERO));
    assert(zc_mult_discardable(ZC_MULT_MANY));
    printf("  [OK] Suite 1: QTT {0,1,omega} semiring & order laws (all 27 triples verified)\n");
}

static void test_suite_2_typechecker_positive(void) {
    /* 2A. Exact C11 mirror of Lean `dpsCallerExample` */
    {
        ZcRdProgram p;
        zc_rd_prog_init(&p);
        /* Inside letRegion 8:
         *   let ps :_w = seal(write(allocCursor(1, 1), lit 42)) in
         *     write(write(var 1, readPacked(var 0, 0)), lit 99)
         */
        uint32_t e_alloc_s = zc_rd_expr_alloc_cursor(&p, 1u, 1u);
        uint32_t e_lit42   = zc_rd_expr_lit(&p, 42);
        uint32_t e_ws      = zc_rd_expr_write_cursor(&p, e_alloc_s, e_lit42);
        uint32_t e_seals   = zc_rd_expr_seal_cursor(&p, e_ws);

        uint32_t e_read_s  = zc_rd_expr_read_packed(&p, zc_rd_expr_var(&p, 0u), 0u);
        uint32_t e_wc1     = zc_rd_expr_write_cursor(&p, zc_rd_expr_var(&p, 1u), e_read_s);
        uint32_t e_wc2     = zc_rd_expr_write_cursor(&p, e_wc1, zc_rd_expr_lit(&p, 99));
        uint32_t e_inner   = zc_rd_expr_let_val(&p, e_seals, ZC_MULT_MANY, e_wc2);
        uint32_t e_reg     = zc_rd_expr_let_region(&p, 8u, e_inner);

        uint32_t e_seal_c  = zc_rd_expr_seal_cursor(&p, zc_rd_expr_var(&p, 0u));
        uint32_t e_r0      = zc_rd_expr_read_packed(&p, zc_rd_expr_var(&p, 0u), 0u);
        uint32_t e_r1      = zc_rd_expr_read_packed(&p, zc_rd_expr_var(&p, 0u), 1u);
        uint32_t e_pair    = zc_rd_expr_pair(&p, e_r0, e_r1);
        uint32_t e_let_h   = zc_rd_expr_let_val(&p, e_seal_c, ZC_MULT_MANY, e_pair);
        uint32_t e_let_c2  = zc_rd_expr_let_val(&p, e_reg, ZC_MULT_ONE, e_let_h);
        uint32_t e_root    = zc_rd_expr_let_val(&p, zc_rd_expr_alloc_cursor(&p, 0u, 2u),
                                                ZC_MULT_ONE, e_let_c2);

        ZcRdCheckResult res;
        ZcRdStatus st = zc_rd_typecheck(&p, 1u, NULL, NULL, 0u, e_root, &res);
        assert(st == ZC_RD_OK);
        assert(res.out_type_id == zc_rd_ty_pair(&p, zc_rd_ty_int(&p), zc_rd_ty_int(&p)));
        assert(res.max_depth_seen == 2u);
        assert(res.region_words_required[0] == 2u);
        assert(res.region_words_required[1] == 1u);
    }

    /* 2B. Disjoint cursor split + letPair + write both + seal both + read both */
    {
        ZcRdProgram p;
        zc_rd_prog_init(&p);
        uint32_t e_alloc = zc_rd_expr_alloc_cursor(&p, 0u, 6u);
        uint32_t e_split = zc_rd_expr_split_cursor(&p, e_alloc, 2u);
        /* var 0 = left cursor (cap 2), var 1 = right cursor (cap 4) */
        uint32_t e_wl = zc_rd_expr_write_cursor(&p, zc_rd_expr_var(&p, 0u), zc_rd_expr_lit(&p, 11));
        uint32_t e_sl = zc_rd_expr_seal_cursor(&p, e_wl);
        uint32_t e_rl = zc_rd_expr_read_packed(&p, e_sl, 0u);

        uint32_t e_wr = zc_rd_expr_write_cursor(&p, zc_rd_expr_var(&p, 1u), zc_rd_expr_lit(&p, 22));
        uint32_t e_sr = zc_rd_expr_seal_cursor(&p, e_wr);
        uint32_t e_rr = zc_rd_expr_read_packed(&p, e_sr, 0u);

        uint32_t e_root = zc_rd_expr_let_pair(&p, e_split, ZC_MULT_ONE, ZC_MULT_ONE,
                                              zc_rd_expr_pair(&p, e_rl, e_rr));
        ZcRdCheckResult res;
        ZcRdStatus st = zc_rd_typecheck(&p, 1u, NULL, NULL, 0u, e_root, &res);
        assert(st == ZC_RD_OK);
        assert(res.out_type_id == zc_rd_ty_pair(&p, zc_rd_ty_int(&p), zc_rd_ty_int(&p)));
        assert(res.region_words_required[0] == 6u);
    }

    /* 2C. Legal graph edges (dst <= src) + erased 0-binding of unrestricted Int */
    {
        ZcRdProgram p;
        zc_rd_prog_init(&p);
        uint32_t e_e1 = zc_rd_expr_add_graph_edge(&p, 1u, 1u);
        uint32_t e_e2 = zc_rd_expr_add_graph_edge(&p, 1u, 0u);
        uint32_t e_p  = zc_rd_expr_pair(&p, e_e1, e_e2);
        uint32_t e_z  = zc_rd_expr_let_val(&p, zc_rd_expr_lit(&p, 7), ZC_MULT_ZERO, e_p);
        uint32_t e_r  = zc_rd_expr_let_region(&p, 4u, e_z);
        ZcRdCheckResult res;
        assert(zc_rd_typecheck(&p, 1u, NULL, NULL, 0u, e_r, &res) == ZC_RD_OK);
    }

    /* 2D. Valid QTT erased-in-erased + erased reference to consumed linear cursor +
           erased 0-let does not charge runtime region_words_required */
    {
        ZcRdProgram p;
        zc_rd_prog_init(&p);
        /* let x :_0 Int = 7 in let y :_0 Int = x in 42 */
        uint32_t e_ee = zc_rd_expr_let_val(&p, zc_rd_expr_lit(&p, 7), ZC_MULT_ZERO,
                            zc_rd_expr_let_val(&p, zc_rd_expr_var(&p, 0u), ZC_MULT_ZERO,
                                zc_rd_expr_lit(&p, 42)));
        ZcRdCheckResult res;
        assert(zc_rd_typecheck(&p, 1u, NULL, NULL, 0u, e_ee, &res) == ZC_RD_OK);

        /* Exact C11 mirror of Lean `erasedZeroLetExample` */
        zc_rd_prog_init(&p);
        uint32_t e_c   = zc_rd_expr_alloc_cursor(&p, 0u, 2u);
        uint32_t e_c1  = zc_rd_expr_write_cursor(&p, zc_rd_expr_var(&p, 0u), zc_rd_expr_lit(&p, 42));
        uint32_t e_p   = zc_rd_expr_seal_cursor(&p, zc_rd_expr_var(&p, 0u));
        uint32_t e_gh  = zc_rd_expr_seal_cursor(&p,
                            zc_rd_expr_write_cursor(&p, zc_rd_expr_var(&p, 2u), zc_rd_expr_lit(&p, 666)));
        uint32_t e_rd  = zc_rd_expr_read_packed(&p, zc_rd_expr_var(&p, 1u), 0u);
        uint32_t e_l3  = zc_rd_expr_let_val(&p, e_gh, ZC_MULT_ZERO, e_rd);
        uint32_t e_l2  = zc_rd_expr_let_val(&p, e_p, ZC_MULT_MANY, e_l3);
        uint32_t e_l1  = zc_rd_expr_let_val(&p, e_c1, ZC_MULT_ONE, e_l2);
        uint32_t e_top = zc_rd_expr_let_val(&p, e_c, ZC_MULT_ONE, e_l1);
        assert(zc_rd_typecheck(&p, 1u, NULL, NULL, 0u, e_top, &res) == ZC_RD_OK);
        assert(res.out_type_id == zc_rd_ty_int(&p));
        assert(res.region_words_required[0] == 2u);

        /* Erased 0-let allocating 100 words inside a 2-word letRegion charges 0 runtime words */
        zc_rd_prog_init(&p);
        uint32_t e_zero_alloc = zc_rd_expr_let_region(&p, 2u,
            zc_rd_expr_let_val(&p,
                zc_rd_expr_seal_cursor(&p, zc_rd_expr_alloc_cursor(&p, 1u, 100u)),
                ZC_MULT_ZERO,
                zc_rd_expr_lit(&p, 0)));
        assert(zc_rd_typecheck(&p, 1u, NULL, NULL, 0u, e_zero_alloc, &res) == ZC_RD_OK);
        assert(res.region_words_required[1] == 0u);
    }

    printf("  [OK] Suite 2: Static typechecker positive DPS / split / graph / erased QTT tests\n");
}

static void test_suite_3_typechecker_negative(void) {
    ZcRdCheckResult res;

    /* 3.1 Escape via PACKED from letRegion */
    {
        ZcRdProgram p; zc_rd_prog_init(&p);
        uint32_t e = zc_rd_expr_let_region(&p, 4u,
                        zc_rd_expr_seal_cursor(&p, zc_rd_expr_alloc_cursor(&p, 1u, 2u)));
        assert(zc_rd_typecheck(&p, 1u, NULL, NULL, 0u, e, &res) == ZC_RD_ERR_REGION_ESCAPE);
    }

    /* 3.2 Escape via CURSOR from letRegion */
    {
        ZcRdProgram p; zc_rd_prog_init(&p);
        uint32_t e = zc_rd_expr_let_region(&p, 4u, zc_rd_expr_alloc_cursor(&p, 1u, 2u));
        assert(zc_rd_typecheck(&p, 1u, NULL, NULL, 0u, e, &res) == ZC_RD_ERR_REGION_ESCAPE);
    }

    /* 3.3 Escape hidden inside PAIR(INT, PACKED(1)) */
    {
        ZcRdProgram p; zc_rd_prog_init(&p);
        uint32_t e_p = zc_rd_expr_pair(&p, zc_rd_expr_lit(&p, 123),
                          zc_rd_expr_seal_cursor(&p, zc_rd_expr_alloc_cursor(&p, 1u, 1u)));
        uint32_t e = zc_rd_expr_let_region(&p, 4u, e_p);
        assert(zc_rd_typecheck(&p, 1u, NULL, NULL, 0u, e, &res) == ZC_RD_ERR_REGION_ESCAPE);
    }

    /* 3.4 Region OOB allocation (region 2 at depth 1) */
    {
        ZcRdProgram p; zc_rd_prog_init(&p);
        uint32_t e = zc_rd_expr_alloc_cursor(&p, 2u, 1u);
        assert(zc_rd_typecheck(&p, 1u, NULL, NULL, 0u, e, &res) == ZC_RD_ERR_REGION_OOB);
    }

    /* 3.5 Linear cursor duplication: pair(var 0, var 0) */
    {
        ZcRdProgram p; zc_rd_prog_init(&p);
        uint32_t e = zc_rd_expr_let_val(&p, zc_rd_expr_alloc_cursor(&p, 0u, 2u), ZC_MULT_ONE,
                        zc_rd_expr_pair(&p, zc_rd_expr_var(&p, 0u), zc_rd_expr_var(&p, 0u)));
        assert(zc_rd_typecheck(&p, 1u, NULL, NULL, 0u, e, &res) == ZC_RD_ERR_LINEAR_DUPLICATE);
    }

    /* 3.6 Linear cursor silent drop */
    {
        ZcRdProgram p; zc_rd_prog_init(&p);
        uint32_t e = zc_rd_expr_let_val(&p, zc_rd_expr_alloc_cursor(&p, 0u, 2u), ZC_MULT_ONE,
                        zc_rd_expr_lit(&p, 0));
        assert(zc_rd_typecheck(&p, 1u, NULL, NULL, 0u, e, &res) == ZC_RD_ERR_LINEAR_DROP);
    }

    /* 3.7 Linear cursor promotion to omega */
    {
        ZcRdProgram p; zc_rd_prog_init(&p);
        uint32_t e = zc_rd_expr_let_val(&p, zc_rd_expr_alloc_cursor(&p, 0u, 2u), ZC_MULT_MANY,
                        zc_rd_expr_lit(&p, 0));
        assert(zc_rd_typecheck(&p, 1u, NULL, NULL, 0u, e, &res) == ZC_RD_ERR_LINEAR_PROMOTE);
    }

    /* 3.8 Linear cursor drop via erased 0-let on allocCursor */
    {
        ZcRdProgram p; zc_rd_prog_init(&p);
        uint32_t e = zc_rd_expr_let_val(&p, zc_rd_expr_alloc_cursor(&p, 0u, 2u), ZC_MULT_ZERO,
                        zc_rd_expr_lit(&p, 0));
        assert(zc_rd_typecheck(&p, 1u, NULL, NULL, 0u, e, &res) == ZC_RD_ERR_LINEAR_DROP);
    }

    /* 3.9 Linear cursor swallow via erased 0-let on sealCursor(c) */
    {
        ZcRdProgram p; zc_rd_prog_init(&p);
        uint32_t tc = zc_rd_ty_cursor(&p, 0u, 2u, 0u);
        ZcMult mults[1] = { ZC_MULT_ONE };
        uint32_t types[1] = { tc };
        uint32_t e = zc_rd_expr_let_val(&p, zc_rd_expr_seal_cursor(&p, zc_rd_expr_var(&p, 0u)),
                                        ZC_MULT_ZERO, zc_rd_expr_lit(&p, 0));
        assert(zc_rd_typecheck(&p, 1u, mults, types, 1u, e, &res) == ZC_RD_ERR_LINEAR_DROP);
    }

    /* 3.10 Erased 0-variable used at runtime */
    {
        ZcRdProgram p; zc_rd_prog_init(&p);
        uint32_t ti = zc_rd_ty_int(&p);
        ZcMult mults[1] = { ZC_MULT_ZERO };
        uint32_t types[1] = { ti };
        uint32_t e = zc_rd_expr_var(&p, 0u);
        assert(zc_rd_typecheck(&p, 1u, mults, types, 1u, e, &res) == ZC_RD_ERR_ERASED_USE);
    }

    /* 3.11 Cursor write overflow & split overflow */
    {
        ZcRdProgram p; zc_rd_prog_init(&p);
        uint32_t e1 = zc_rd_expr_write_cursor(&p, zc_rd_expr_alloc_cursor(&p, 0u, 1u),
                                              zc_rd_expr_lit(&p, 1));
        uint32_t e2 = zc_rd_expr_write_cursor(&p, e1, zc_rd_expr_lit(&p, 2));
        assert(zc_rd_typecheck(&p, 1u, NULL, NULL, 0u, e2, &res) == ZC_RD_ERR_CURSOR_OVERFLOW);

        uint32_t e3 = zc_rd_expr_split_cursor(&p, zc_rd_expr_alloc_cursor(&p, 0u, 3u), 4u);
        assert(zc_rd_typecheck(&p, 1u, NULL, NULL, 0u, e3, &res) == ZC_RD_ERR_CURSOR_OVERFLOW);
    }

    /* 3.12 Packed read OOB, graph edge escape (dst > src), & region word budget OOM */
    {
        ZcRdProgram p; zc_rd_prog_init(&p);
        uint32_t es = zc_rd_expr_seal_cursor(&p,
                        zc_rd_expr_write_cursor(&p, zc_rd_expr_alloc_cursor(&p, 0u, 2u),
                                                zc_rd_expr_lit(&p, 5)));
        uint32_t er = zc_rd_expr_read_packed(&p, es, 1u); /* only 1 written => off 1 is OOB */
        assert(zc_rd_typecheck(&p, 1u, NULL, NULL, 0u, er, &res) == ZC_RD_ERR_READ_OOB);

        uint32_t ee = zc_rd_expr_let_region(&p, 4u, zc_rd_expr_add_graph_edge(&p, 0u, 1u));
        assert(zc_rd_typecheck(&p, 1u, NULL, NULL, 0u, ee, &res) == ZC_RD_ERR_EDGE_ESCAPE);

        uint32_t eoom = zc_rd_expr_let_region(&p, 2u,
                          zc_rd_expr_let_val(&p, zc_rd_expr_seal_cursor(&p,
                                                   zc_rd_expr_alloc_cursor(&p, 1u, 3u)),
                                             ZC_MULT_MANY, zc_rd_expr_lit(&p, 0)));
        assert(zc_rd_typecheck(&p, 1u, NULL, NULL, 0u, eoom, &res) == ZC_RD_ERR_OOM);
    }

    /* 3.13 Local erased 0-var used directly inside an erased 0-let MUST still fail */
    {
        ZcRdProgram p; zc_rd_prog_init(&p);
        uint32_t inner = zc_rd_expr_let_val(&p, zc_rd_expr_lit(&p, 1), ZC_MULT_ZERO,
                            zc_rd_expr_var(&p, 0u));
        uint32_t outer = zc_rd_expr_let_val(&p, inner, ZC_MULT_ZERO, zc_rd_expr_lit(&p, 0));
        assert(zc_rd_typecheck(&p, 1u, NULL, NULL, 0u, outer, &res) == ZC_RD_ERR_ERASED_USE);
    }

    /* 3.14 Malformed / adversarial AST inputs: cyclic AST, OOB init_type, invalid ZcMult */
    {
        ZcRdProgram p; zc_rd_prog_init(&p);
        uint32_t cyc = zc_rd_expr_seal_cursor(&p, 0u);
        p.nodes[cyc].a = cyc; /* self-cycle! */
        assert(zc_rd_typecheck(&p, 1u, NULL, NULL, 0u, cyc, &res) == ZC_RD_ERR_INVALID_ARG);

        zc_rd_prog_init(&p);
        uint32_t e_lit = zc_rd_expr_lit(&p, 1);
        ZcMult mults[1] = { ZC_MULT_MANY };
        uint32_t bad_types[1] = { 999u };
        assert(zc_rd_typecheck(&p, 1u, mults, bad_types, 1u, e_lit, &res) == ZC_RD_ERR_INVALID_ARG);

        uint32_t oob_reg_ty = zc_rd_ty_packed(&p, 5u, 1u);
        uint32_t oob_types[1] = { oob_reg_ty };
        assert(zc_rd_typecheck(&p, 1u, mults, oob_types, 1u, e_lit, &res) == ZC_RD_ERR_REGION_OOB);

        ZcMult bad_mult[1] = { (ZcMult)99 };
        uint32_t ok_types[1] = { zc_rd_ty_int(&p) };
        assert(zc_rd_typecheck(&p, 1u, bad_mult, ok_types, 1u, e_lit, &res) == ZC_RD_ERR_INVALID_ARG);
    }

    printf("  [OK] Suite 3: All 19 adversarial ill-typed & malformed programs statically rejected\n");
}

static void test_suite_4_runtime_lifo_and_gibbon_dps(void) {
    /* 4A. 16-level nested LIFO stack + outer-cursor writes + zero fragmentation */
    _Alignas(16) uint8_t stack_buf[32768];
    ZcRegionStack rs;
    assert(zc_rstack_init(&rs, stack_buf, (uint32_t)sizeof(stack_buf)) == ZC_RD_OK);

    uint32_t r0 = 0u;
    assert(zc_rstack_push(&rs, 16384u, &r0) == ZC_RD_OK);
    assert(r0 == 0u);

    /* Allocate linear cursor in caller's frame r0 for 16 i64 outputs */
    ZcDpsCursor caller_cur;
    assert(zc_rstack_alloc_cursor(&rs, r0, 16u * 8u, &caller_cur) == ZC_RD_OK);

    uint32_t nested[16];
    for (uint32_t lvl = 0u; lvl < 16u; lvl++) {
        assert(zc_rstack_push(&rs, 128u, &nested[lvl]) == ZC_RD_OK);
        assert(nested[lvl] == lvl + 1u);
        /* Use temporary scratch cursor in inner frame `nested[lvl]` */
        ZcDpsCursor scratch;
        assert(zc_rstack_alloc_cursor(&rs, nested[lvl], 16u, &scratch) == ZC_RD_OK);
        int64_t val = (int64_t)(lvl + 1u) * 100 + 7;
        assert(zc_dps_write_i64(&rs, &scratch, val) == ZC_RD_OK);
        ZcPackedSlice s_slice;
        assert(zc_dps_seal(&rs, &scratch, &s_slice) == ZC_RD_OK);
        int64_t tmp = 0;
        assert(zc_dps_read_i64(&rs, s_slice, 0u, &tmp) == ZC_RD_OK);
        assert(tmp == val);
        /* Write directly into caller's frame r0 cursor! */
        assert(zc_dps_write_i64(&rs, &caller_cur, tmp) == ZC_RD_OK);
    }
    for (uint32_t lvl = 16u; lvl > 0u; lvl--) {
        assert(zc_rstack_pop(&rs, nested[lvl - 1u]) == ZC_RD_OK);
    }
    ZcPackedSlice caller_slice;
    assert(zc_dps_seal(&rs, &caller_cur, &caller_slice) == ZC_RD_OK);
    for (uint32_t lvl = 0u; lvl < 16u; lvl++) {
        int64_t got = 0;
        assert(zc_dps_read_i64(&rs, caller_slice, lvl * 8u, &got) == ZC_RD_OK);
        assert(got == (int64_t)(lvl + 1u) * 100 + 7);
    }

    /* 4B. Gibbon-style packed binary tree depth 8 (511 nodes = 8176 B) + DPS map */
    uint32_t n_nodes = zc_dps_balanced_tree_nodes(8u);
    assert(n_nodes == 511u);
    uint32_t tree_bytes = n_nodes * ZC_DPS_TREE_NODE_BYTES;
    assert(tree_bytes == 8176u);

    ZcDpsCursor tree_cur;
    assert(zc_rstack_alloc_cursor(&rs, r0, tree_bytes, &tree_cur) == ZC_RD_OK);
    assert(zc_dps_build_balanced_tree(&rs, &tree_cur, 8u, 0) == ZC_RD_OK);
    ZcPackedSlice tree_slice;
    assert(zc_dps_seal(&rs, &tree_cur, &tree_slice) == ZC_RD_OK);
    assert(tree_slice.len_bytes == tree_bytes);

    uint32_t walked_nodes = 0u;
    int64_t sum1 = 0;
    assert(zc_dps_tree_sum_and_verify(&rs, tree_slice, &walked_nodes, &sum1) == ZC_RD_OK);
    assert(walked_nodes == 511u);
    /* Complete 0-based heap-indexed tree (2i+1, 2i+2) has values 0..510 => sum = 510*511/2 = 130305 */
    assert(sum1 == 130305);

    /* Push region r1, map tree (+1000) via DPS from r0 into r1, verify, then pop r1 */
    uint32_t r1 = 0u;
    assert(zc_rstack_push(&rs, 12288u, &r1) == ZC_RD_OK);
    ZcDpsCursor mapped_cur;
    assert(zc_rstack_alloc_cursor(&rs, r1, tree_bytes, &mapped_cur) == ZC_RD_OK);
    assert(zc_dps_map_tree_add(&rs, tree_slice, &mapped_cur, 1000) == ZC_RD_OK);
    ZcPackedSlice mapped_slice;
    assert(zc_dps_seal(&rs, &mapped_cur, &mapped_slice) == ZC_RD_OK);

    uint32_t walked2 = 0u;
    int64_t sum2 = 0;
    assert(zc_dps_tree_sum_and_verify(&rs, mapped_slice, &walked2, &sum2) == ZC_RD_OK);
    assert(walked2 == 511u);
    assert(sum2 == sum1 + (int64_t)511 * 1000);

    assert(zc_rstack_pop(&rs, r1) == ZC_RD_OK);
    /* Verify r0 tree is still 100% intact after popping r1 */
    uint32_t walked_after = 0u;
    int64_t sum_after = 0;
    assert(zc_dps_tree_sum_and_verify(&rs, tree_slice, &walked_after, &sum_after) == ZC_RD_OK);
    assert(walked_after == 511u && sum_after == 130305);

    assert(zc_rstack_pop(&rs, r0) == ZC_RD_OK);
    assert(rs.depth == 0u && rs.reserved_bytes == 0u);

    /* 4C. Disjoint cursor split commutativity: write (A,B) vs (B,A) -> memcmp == 0! */
    _Alignas(16) uint8_t buf_ab[2048];
    _Alignas(16) uint8_t buf_ba[2048];
    memset(buf_ab, 0xA5, sizeof(buf_ab));
    memset(buf_ba, 0xA5, sizeof(buf_ba));

    ZcRegionStack rs_ab, rs_ba;
    assert(zc_rstack_init(&rs_ab, buf_ab, sizeof(buf_ab)) == ZC_RD_OK);
    assert(zc_rstack_init(&rs_ba, buf_ba, sizeof(buf_ba)) == ZC_RD_OK);
    uint32_t ra = 0u, rb = 0u;
    assert(zc_rstack_push(&rs_ab, 1024u, &ra) == ZC_RD_OK);
    assert(zc_rstack_push(&rs_ba, 1024u, &rb) == ZC_RD_OK);

    uint32_t bytes_a = zc_dps_balanced_tree_nodes(3u) * ZC_DPS_TREE_NODE_BYTES; /* 15*16 = 240B */
    uint32_t bytes_b = zc_dps_balanced_tree_nodes(4u) * ZC_DPS_TREE_NODE_BYTES; /* 31*16 = 496B */

    ZcDpsCursor p_ab, l_ab, r_ab;
    assert(zc_rstack_alloc_cursor(&rs_ab, ra, bytes_a + bytes_b, &p_ab) == ZC_RD_OK);
    assert(zc_dps_split(&rs_ab, &p_ab, bytes_a, &l_ab, &r_ab) == ZC_RD_OK);
    assert(p_ab.active == 0u);
    assert(zc_dps_build_balanced_tree(&rs_ab, &l_ab, 3u, 10) == ZC_RD_OK);
    assert(zc_dps_build_balanced_tree(&rs_ab, &r_ab, 4u, 20) == ZC_RD_OK);

    ZcDpsCursor p_ba, l_ba, r_ba;
    assert(zc_rstack_alloc_cursor(&rs_ba, rb, bytes_a + bytes_b, &p_ba) == ZC_RD_OK);
    assert(zc_dps_split(&rs_ba, &p_ba, bytes_a, &l_ba, &r_ba) == ZC_RD_OK);
    /* Reverse order: right first, then left! */
    assert(zc_dps_build_balanced_tree(&rs_ba, &r_ba, 4u, 20) == ZC_RD_OK);
    assert(zc_dps_build_balanced_tree(&rs_ba, &l_ba, 3u, 10) == ZC_RD_OK);

    assert(memcmp(buf_ab, buf_ba, sizeof(buf_ab)) == 0);
    ZcPackedSlice sa, sb;
    assert(zc_dps_seal(&rs_ab, &l_ab, &sa) == ZC_RD_OK);
    assert(zc_dps_seal(&rs_ab, &r_ab, &sb) == ZC_RD_OK);
    assert(zc_rstack_pop(&rs_ab, ra) == ZC_RD_OK);

    printf("  [OK] Suite 4: Zero-heap LIFO stack (16 levels), 511-node Gibbon DPS tree, & memcmp==0 split commutativity\n");
}

static void test_suite_5_guards_and_bridges(void) {
    _Alignas(16) uint8_t buf[8192];
    ZcRegionStack rs;
    assert(zc_rstack_init(&rs, buf, sizeof(buf)) == ZC_RD_OK);

    /* 5A. Runtime defense-in-depth guards */
    uint32_t r0 = 0u, r1 = 0u;
    assert(zc_rstack_push(&rs, 1024u, &r0) == ZC_RD_OK);
    assert(zc_rstack_push(&rs, 1024u, &r1) == ZC_RD_OK);
    /* Out-of-order pop rejected */
    assert(zc_rstack_pop(&rs, r0) == ZC_RD_ERR_LIFO_ORDER);

    ZcDpsCursor c1;
    assert(zc_rstack_alloc_cursor(&rs, r1, 8u, &c1) == ZC_RD_OK);
    /* Pop with unsealed active cursor rejected */
    assert(zc_rstack_pop(&rs, r1) == ZC_RD_ERR_UNSEALED_CURSORS);
    assert(zc_dps_write_i64(&rs, &c1, 777) == ZC_RD_OK);
    /* Cursor overflow rejected */
    assert(zc_dps_write_i64(&rs, &c1, 888) == ZC_RD_ERR_CURSOR_OVERFLOW);

    ZcPackedSlice s1;
    assert(zc_dps_seal(&rs, &c1, &s1) == ZC_RD_OK);
    /* Reuse of sealed linear cursor rejected */
    assert(zc_dps_write_u32(&rs, &c1, 1u) == ZC_RD_ERR_CURSOR_INACTIVE);
    assert(zc_dps_seal(&rs, &c1, &s1) == ZC_RD_ERR_CURSOR_INACTIVE);

    assert(zc_rstack_pop(&rs, r1) == ZC_RD_OK);
    /* Stale generation read after pop + repush rejected! */
    int64_t dummy = 0;
    assert(zc_dps_read_i64(&rs, s1, 0u, &dummy) == ZC_RD_ERR_STALE_HANDLE);
    uint32_t r1_new = 0u;
    assert(zc_rstack_push(&rs, 1024u, &r1_new) == ZC_RD_OK);
    assert(r1_new == 1u);
    assert(zc_dps_read_i64(&rs, s1, 0u, &dummy) == ZC_RD_ERR_STALE_HANDLE);
    assert(zc_rstack_pop(&rs, r1_new) == ZC_RD_OK);

    /* 5B. #1/#2 Bridge: Region-safe relative-offset packed graph across 3 nested regions */
    uint32_t rg1 = 0u, rg2 = 0u;
    assert(zc_rstack_push(&rs, 1024u, &rg1) == ZC_RD_OK);
    assert(zc_rstack_push(&rs, 1024u, &rg2) == ZC_RD_OK);

    ZcRegionNodeRef n0a, n0b, n1, n2;
    assert(zc_rgraph_alloc_node(&rs, r0,  1000, 4u, &n0a) == ZC_RD_OK);
    assert(zc_rgraph_alloc_node(&rs, r0,  2000, 4u, &n0b) == ZC_RD_OK);
    assert(zc_rgraph_alloc_node(&rs, rg1, 3000, 4u, &n1)  == ZC_RD_OK);
    assert(zc_rgraph_alloc_node(&rs, rg2, 4000, 4u, &n2)  == ZC_RD_OK);

    /* Legal edges (dst.region <= src.region) */
    assert(zc_rgraph_add_edge(&rs, n0a, n0b) == ZC_RD_OK);
    assert(zc_rgraph_add_edge(&rs, n1,  n0a) == ZC_RD_OK);
    assert(zc_rgraph_add_edge(&rs, n2,  n1)  == ZC_RD_OK);
    assert(zc_rgraph_add_edge(&rs, n2,  n0b) == ZC_RD_OK);

    /* Adversarial escaping edges (dst.region > src.region) MUST be rejected! */
    assert(zc_rgraph_add_edge(&rs, n0a, n1) == ZC_RD_ERR_EDGE_ESCAPE);
    assert(zc_rgraph_add_edge(&rs, n0a, n2) == ZC_RD_ERR_EDGE_ESCAPE);
    assert(zc_rgraph_add_edge(&rs, n1,  n2) == ZC_RD_ERR_EDGE_ESCAPE);

    int64_t p_val = 0;
    assert(zc_rgraph_follow_edge_payload(&rs, n2, 0u, &p_val) == ZC_RD_OK && p_val == 3000);
    assert(zc_rgraph_follow_edge_payload(&rs, n2, 1u, &p_val) == ZC_RD_OK && p_val == 2000);

    /* Pop rg2 in O(1): outer edges in r0 & rg1 remain 100% valid, n2 is stale */
    assert(zc_rstack_pop(&rs, rg2) == ZC_RD_OK);
    assert(zc_rgraph_follow_edge_payload(&rs, n2, 0u, &p_val) == ZC_RD_ERR_STALE_HANDLE);
    assert(zc_rgraph_follow_edge_payload(&rs, n1, 0u, &p_val) == ZC_RD_OK && p_val == 1000);
    assert(zc_rgraph_follow_edge_payload(&rs, n0a, 0u, &p_val) == ZC_RD_OK && p_val == 2000);
    assert(zc_rstack_pop(&rs, rg1) == ZC_RD_OK);
    assert(zc_rgraph_follow_edge_payload(&rs, n0a, 0u, &p_val) == ZC_RD_OK && p_val == 2000);

    /* 5C. #10 Bridge: Succinct 2n+1 LOUDS bitvector packed via linear DPS cursor */
    uint8_t louds[129]; /* n = 64 tree -> 129 bits */
    for (uint32_t i = 0u; i < 129u; i++) {
        louds[i] = (uint8_t)((i < 64u) ? 1u : 0u); /* valid star-like balanced prefix */
    }
    ZcDpsCursor lcur;
    /* 8B header + 3*8B words = 32B */
    assert(zc_rstack_alloc_cursor(&rs, r0, 32u, &lcur) == ZC_RD_OK);
    ZcPackedSlice lslice;
    assert(zc_dps_pack_louds_bits(&rs, &lcur, louds, 129u, &lslice) == ZC_RD_OK);
    for (uint32_t i = 0u; i < 129u; i++) {
        uint8_t bit = 99u;
        assert(zc_dps_louds_get_bit(&rs, lslice, i, &bit) == ZC_RD_OK);
        assert(bit == louds[i]);
    }
    uint8_t oob_bit = 0u;
    assert(zc_dps_louds_get_bit(&rs, lslice, 129u, &oob_bit) == ZC_RD_ERR_READ_OOB);

    assert(zc_rstack_pop(&rs, r0) == ZC_RD_OK);
    assert(rs.depth == 0u && rs.reserved_bytes == 0u);

    printf("  [OK] Suite 5: Runtime guards + #1/#2 relative-offset region graph + #10 LOUDS DPS bridge\n");
}

static void test_suite_6_hardening_and_overflow_guards(void) {
    _Alignas(16) uint8_t buf[40960];
    ZcRegionStack rs;
    assert(zc_rstack_init(&rs, buf, (uint32_t)sizeof(buf)) == ZC_RD_OK);
    uint32_t r0 = 0u;
    assert(zc_rstack_push(&rs, 36000u, &r0) == ZC_RD_OK);

    /* 6A. zc_rgraph_alloc_node max_edges overflow MUST fail cleanly with 0 leaked cursors */
    {
        ZcRegionNodeRef n;
        assert(zc_rgraph_node_bytes(0x15555555u) == 0u);
        assert(zc_rgraph_alloc_node(&rs, r0, 123, 0x15555555u, &n) == ZC_RD_ERR_OOM);
        assert(rs.frames[r0].active_cursors == 0u);
        assert(rs.frames[r0].used_bytes == 0u);

        /* Forged node ref with overflowing max_edges rejected by validate */
        ZcRegionNodeRef forged = { r0, rs.frames[r0].gen, 0u, 0x15555555u };
        assert(zc_rgraph_validate_node(&rs, forged) == ZC_RD_ERR_READ_OOB);
    }

    /* 6B. zc_dps_split rejects aliased out_left == out_right, allows in-place out_left == parent */
    {
        ZcDpsCursor p, same, right;
        assert(zc_rstack_alloc_cursor(&rs, r0, 16u, &p) == ZC_RD_OK);
        assert(zc_dps_split(&rs, &p, 8u, &same, &same) == ZC_RD_ERR_INVALID_ARG);
        assert(p.active == 1u && rs.frames[r0].active_cursors == 1u);
        /* In-place split: out_left == &p */
        assert(zc_dps_split(&rs, &p, 8u, &p, &right) == ZC_RD_OK);
        assert(p.active == 1u && right.active == 1u && rs.frames[r0].active_cursors == 2u);
        ZcPackedSlice sl, sr;
        assert(zc_dps_seal(&rs, &p, &sl) == ZC_RD_OK);
        assert(zc_dps_seal(&rs, &right, &sr) == ZC_RD_OK);
        assert(rs.frames[r0].active_cursors == 0u);
    }

    /* 6C. LOUDS pack overflow (num_bits = UINT32_MAX) and empty (num_bits = 0) */
    {
        ZcDpsCursor c;
        assert(zc_rstack_alloc_cursor(&rs, r0, 16u, &c) == ZC_RD_OK);
        uint8_t one_bit = 1u;
        ZcPackedSlice s;
        assert(zc_dps_pack_louds_bits(&rs, &c, &one_bit, UINT32_MAX, &s) == ZC_RD_ERR_CURSOR_OVERFLOW);
        assert(c.active == 1u && c.cur_off == c.start_off);
        assert(zc_dps_pack_louds_bits(&rs, &c, NULL, 0u, &s) == ZC_RD_OK);
        assert(s.len_bytes == 8u);
        uint8_t b = 0u;
        assert(zc_dps_louds_get_bit(&rs, s, 0u, &b) == ZC_RD_ERR_READ_OOB);
    }

    /* 6D. Checked int64_t arithmetic in tree sum/map/build (zero UBSan signed overflow!) */
    {
        ZcDpsCursor c, dst;
        assert(zc_rstack_alloc_cursor(&rs, r0, 48u, &c) == ZC_RD_OK);
        assert(zc_dps_write_tree_node_hdr(&rs, &c, INT64_MAX) == ZC_RD_OK);
        assert(zc_dps_write_tree_leaf(&rs, &c, 1) == ZC_RD_OK);
        assert(zc_dps_write_tree_leaf(&rs, &c, 0) == ZC_RD_OK);
        ZcPackedSlice s;
        assert(zc_dps_seal(&rs, &c, &s) == ZC_RD_OK);

        uint32_t nodes = 0u;
        int64_t sum = 0;
        assert(zc_dps_tree_sum_and_verify(&rs, s, &nodes, &sum) == ZC_RD_ERR_ARITH_OVERFLOW);

        assert(zc_rstack_alloc_cursor(&rs, r0, 48u, &dst) == ZC_RD_OK);
        assert(zc_dps_map_tree_add(&rs, s, &dst, 1) == ZC_RD_ERR_ARITH_OVERFLOW);
        ZcPackedSlice sd;
        assert(zc_dps_seal(&rs, &dst, &sd) == ZC_RD_OK);

        ZcDpsCursor cb;
        assert(zc_rstack_alloc_cursor(&rs, r0, 64u, &cb) == ZC_RD_OK);
        assert(zc_dps_build_balanced_tree(&rs, &cb, 30u, 0) == ZC_RD_ERR_OOM);
        assert(zc_dps_build_balanced_tree(&rs, &cb, 1u, INT64_MAX) == ZC_RD_ERR_ARITH_OVERFLOW);
        assert(zc_dps_seal(&rs, &cb, &sd) == ZC_RD_OK);
    }

    /* 6E. Adversarial malformed slice with 2000 consecutive TAG_NODE entries (32 KB):
           iterative O(1)-stack walker rejects cleanly with READ_OOB, zero stack overflow! */
    {
        const uint32_t evil_nodes = 2000u;
        ZcDpsCursor c;
        assert(zc_rstack_alloc_cursor(&rs, r0, evil_nodes * ZC_DPS_TREE_NODE_BYTES, &c) == ZC_RD_OK);
        for (uint32_t i = 0u; i < evil_nodes; i++) {
            assert(zc_dps_write_tree_node_hdr(&rs, &c, (int64_t)i) == ZC_RD_OK);
        }
        ZcPackedSlice evil;
        assert(zc_dps_seal(&rs, &c, &evil) == ZC_RD_OK);
        uint32_t nodes = 0u;
        int64_t sum = 0;
        assert(zc_dps_tree_sum_and_verify(&rs, evil, &nodes, &sum) == ZC_RD_ERR_READ_OOB);
    }

    assert(zc_rstack_pop(&rs, r0) == ZC_RD_OK);
    assert(rs.depth == 0u && rs.reserved_bytes == 0u);
    printf("  [OK] Suite 6: Hardening (overflow guards, aliased split, checked i64, 2000-node iterative O(1)-stack)\n");
}

int main(void) {
    printf("=== BRIQUE 1: LIFO REGIONS + QTT {0,1,omega} + GIBBON DPS (C11 SUITE) ===\n");
    test_suite_1_qtt_semiring();
    test_suite_2_typechecker_positive();
    test_suite_3_typechecker_negative();
    test_suite_4_runtime_lifo_and_gibbon_dps();
    test_suite_5_guards_and_bridges();
    test_suite_6_hardening_and_overflow_guards();
    printf("ALL 6 BRIQUE 1 C11 SUITES PASSED (0 errors).\n");
    return 0;
}
