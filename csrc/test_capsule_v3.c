/* test_capsule_v3.c — Full Verification Suite for ZcCapsule v3 (RVSDG) + 64-bit RegionID
 *
 * Strictly ISO C11 (-Wall -Wextra -Werror -Wpedantic) & UBSan clean.
 * Zero hardcoded 4096 page sizes (uses zc_sov_page_size()).
 */
#if !defined(_WIN32) && !defined(_GNU_SOURCE)
#  define _GNU_SOURCE
#endif

#include "zc_capsule_v3.h"

#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

static double now_ns(void) {
#if defined(_WIN32)
    LARGE_INTEGER freq, ctr;
    QueryPerformanceFrequency(&freq);
    QueryPerformanceCounter(&ctr);
    return (double)ctr.QuadPart * 1e9 / (double)freq.QuadPart;
#else
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec * 1e9 + (double)ts.tv_nsec;
#endif
}

static volatile uint64_t g_sink = 0u;

static void test_validator_controls(void) {
    uint32_t all_caps = ZCVID_CAP3_PERM_ARITH | ZCVID_CAP3_PERM_FIBER |
                        ZCVID_CAP3_PERM_POW_ASSOC | ZCVID_CAP3_PERM_LOOP_THETA |
                        ZCVID_CAP3_PERM_BRANCH_GAMMA | ZCVID_CAP3_PERM_MEM_REGION |
                        ZCVID_CAP3_PERM_SILICON_OP | ZCVID_CAP3_PERM_EGRAPH_CERT;

    /* Valid baseline capsule */
    ZcCap3Builder cb;
    zc_cap3_builder_init(&cb, 1u, 0u,
                         ZCVID_CAP3_LAW_PURE | ZCVID_CAP3_LAW_ASSOC,
                         ZCVID_CAP3_PERM_ARITH, 0u, 0u, 100u);
    uint16_t r0 = zc_cap3_begin_region(&cb, ZCVID_CAP3_REG_LAMBDA, ZCVID_CAP3_NO_PARENT, 0u, 0u, 0u);
    uint16_t p0 = zc_cap3_add_node(&cb, r0, ZCVID_CAP3_OP_PARAM, 0u, 0u, 0u, 0u, 0, 0u);
    uint16_t c7 = zc_cap3_add_node(&cb, r0, ZCVID_CAP3_OP_CONST_I64, 0u, 0u, 0u, 0u, 7, 0u);
    uint16_t ad = zc_cap3_add_node(&cb, r0, ZCVID_CAP3_OP_ADD, 0u, p0, c7, 0u, 0, 0u);
    zc_cap3_end_region(&cb, r0, ad, ZCVID_CAP3_NO_AUX_NODE);
    assert(zc_cap3_set_link_section(&cb, ".init.text"));
    size_t len = zc_cap3_finalize(&cb, r0);

    ZcvidCap3Header h;
    assert(zcvid_capsule_v3_validate(cb.buf, len, all_caps, ZCVID_CAP3_EFF_BARRIER, &h) == 0);
    char sec[64];
    assert(zc_cap3_extract_link_section(cb.buf, len, &h, sec, sizeof(sec)));
    assert(strcmp(sec, ".init.text") == 0);

    uint8_t bad[sizeof(cb.buf)];
    /* 1. Truncated */
    assert(zcvid_capsule_v3_validate(cb.buf, 16u, all_caps, 0u, NULL) == 1);
    /* 2. Bad magic */
    memcpy(bad, cb.buf, len);
    bad[0] ^= 0xFFu;
    assert(zcvid_capsule_v3_validate(bad, len, all_caps, 0u, NULL) == 2);
    /* 3. Bad version */
    memcpy(bad, cb.buf, len);
    zcvid_cap3_wr_u16(bad + 4u, 2u);
    assert(zcvid_capsule_v3_validate(bad, len, all_caps, 0u, NULL) == 3);
    /* 4. Bad counts (0 regions) */
    memcpy(bad, cb.buf, len);
    zcvid_cap3_wr_u16(bad + 6u, 0u);
    assert(zcvid_capsule_v3_validate(bad, len, all_caps, 0u, NULL) == 4);
    /* 5. Length mismatch */
    assert(zcvid_capsule_v3_validate(cb.buf, len - 1u, all_caps, 0u, NULL) == 5);
    /* 6. Missing capability */
    assert(zcvid_capsule_v3_validate(cb.buf, len, 0u, 0u, NULL) == 7);
    /* 7. Tampered FNV-1a seal */
    memcpy(bad, cb.buf, len);
    bad[len - 1u] ^= 0x01u;
    assert(zcvid_capsule_v3_validate(bad, len, all_caps, 0u, NULL) == 16);
    /* 8. OOB link_section */
    memcpy(bad, cb.buf, len);
    zcvid_cap3_wr_u32(bad + 76u, 99u);
    assert(zcvid_capsule_v3_validate(bad, len, all_caps, 0u, NULL) == 15);
    /* 9. Ungranted silicon effect (MMIO & OPAQUE_ASM) */
    ZcCap3Builder sil;
    zc_cap3_builder_init(&sil, 0u, 0u, 0u, ZCVID_CAP3_PERM_SILICON_OP,
                         ZCVID_CAP3_EFF_OPAQUE_ASM, 0u, 10u);
    uint16_t sr = zc_cap3_begin_region(&sil, ZCVID_CAP3_REG_LAMBDA, ZCVID_CAP3_NO_PARENT, 0u, 0u, 0u);
    uint16_t sn = zc_cap3_add_node(&sil, sr, ZCVID_CAP3_OP_SILICON_OP, 0u, 0u, 0u, ZCVID_CAP3_EFF_OPAQUE_ASM, 0, 0u);
    zc_cap3_end_region(&sil, sr, sn, ZCVID_CAP3_NO_AUX_NODE);
    size_t slen = zc_cap3_finalize(&sil, sr);
    assert(zcvid_capsule_v3_validate(sil.buf, slen, all_caps, ZCVID_CAP3_EFF_BARRIER, NULL) == 8);
    assert(zcvid_capsule_v3_validate(sil.buf, slen, all_caps, ZCVID_CAP3_EFF_OPAQUE_ASM, NULL) == 0);
    /* 10. Region parent cycle (child parent >= child idx) */
    memcpy(bad, cb.buf, len);
    bad[ZCVID_CAP3_HDR_BYTES + 0u] = ZCVID_CAP3_REG_GAMMA_THEN;
    bad[ZCVID_CAP3_HDR_BYTES + 1u] = 0u; /* self-parent! */
    assert(zcvid_capsule_v3_validate(bad, len, all_caps, 0u, NULL) == 9);
    /* 11. Intra-region DAG cycle (lhs == i) */
    ZcCap3Builder cyc;
    zc_cap3_builder_init(&cyc, 0u, 0u, ZCVID_CAP3_LAW_PURE, ZCVID_CAP3_PERM_ARITH, 0u, 0u, 10u);
    uint16_t cr = zc_cap3_begin_region(&cyc, ZCVID_CAP3_REG_LAMBDA, ZCVID_CAP3_NO_PARENT, 0u, 0u, 0u);
    uint16_t cn = zc_cap3_add_node(&cyc, cr, ZCVID_CAP3_OP_ADD, 0u, 0u, 0u, 0u, 0, 0u);
    zc_cap3_end_region(&cyc, cr, cn, ZCVID_CAP3_NO_AUX_NODE);
    size_t clen = zc_cap3_finalize(&cyc, cr);
    assert(zcvid_capsule_v3_validate(cyc.buf, clen, all_caps, 0u, NULL) == 10);
    /* 12. Unbounded THETA rejected without UNBOUNDED_GAS */
    ZcCap3Builder unb;
    zc_cap3_builder_init(&unb, 1u, 0u, ZCVID_CAP3_LAW_PURE,
                         ZCVID_CAP3_PERM_ARITH | ZCVID_CAP3_PERM_LOOP_THETA, 0u, 0u, 0u);
    uint16_t ur0 = zc_cap3_begin_region(&unb, ZCVID_CAP3_REG_LAMBDA, ZCVID_CAP3_NO_PARENT, 0u, 0u, 0u);
    uint16_t up0 = zc_cap3_add_node(&unb, ur0, ZCVID_CAP3_OP_PARAM, 0u, 0u, 0u, 0u, 0, 0u);
    uint16_t ur1 = zc_cap3_begin_region(&unb, ZCVID_CAP3_REG_THETA_BODY, (uint8_t)ur0, 0u, 0u, 0u);
    uint16_t uacc = zc_cap3_add_node(&unb, ur1, ZCVID_CAP3_OP_LOOP_ACC, 0u, 0u, 0u, 0u, 0, 0u);
    zc_cap3_end_region(&unb, ur1, uacc, ZCVID_CAP3_NO_AUX_NODE);
    uint16_t uth = zc_cap3_add_node(&unb, ur0, ZCVID_CAP3_OP_THETA, 0u, up0, up0, ur1, 0, 0u);
    zc_cap3_end_region(&unb, ur0, uth, ZCVID_CAP3_NO_AUX_NODE);
    size_t ulen = zc_cap3_finalize(&unb, ur0);
    assert(zcvid_capsule_v3_validate(unb.buf, ulen, all_caps, 0u, NULL) == 12);

    printf("[PASS] 1. Lean 4 ZcCapsule v3 Validator: 1 valid + 12/12 negative controls rejected\n");
}

static void test_region_id_and_rvsdg_exec(void) {
    size_t ps = zc_sov_page_size();
    const char *p_src = "/tmp/zc_cap3_src.zclf";
    const char *p_dst = "/tmp/zc_cap3_dst.zclf";
    remove(p_src);
    remove(p_dst);

    ZcLivingFiber f_src, f_dst;
    assert(zc_living_open_region(&f_src, p_src, 1024u, 64u, 20u));
    assert(zc_living_open_region(&f_dst, p_dst, 1024u, 64u, 21u));

    int64_t *src_ptr = NULL, *dst_ptr = NULL;
    size_t src_len = 0u, dst_len = 0u;
    assert(zc_living_i64_view(&f_src, &src_ptr, &src_len));
    assert(zc_living_i64_view(&f_dst, &dst_ptr, &dst_len));
    int64_t init_v = 42;
    memcpy(src_ptr, &init_v, sizeof(init_v));

    ZcAliasProof tier = zc_alias_check_hierarchy(
        false, dst_ptr, dst_len * sizeof(int64_t), src_ptr, src_len * sizeof(int64_t)
    );
    if (f_src.pinned_region_id && f_dst.pinned_region_id) {
        assert(zc_living_disjoint_1cycle(&f_src, &f_dst));
        assert(tier == ZC_ALIAS_REGION_ID_1CYCLE);
    } else {
        assert(tier == ZC_ALIAS_REGION_ID_1CYCLE || tier == ZC_ALIAS_INTERVAL_2CYCLE);
    }

    /* Same-slice 2-cycle interval check */
    assert(zc_alias_check_hierarchy(false, src_ptr, 64u, src_ptr + 8u, 64u) == ZC_ALIAS_INTERVAL_2CYCLE);
    assert(zc_alias_check_hierarchy(false, src_ptr, 128u, src_ptr + 4u, 64u) == ZC_ALIAS_MAY_ALIAS);

    /* Userland 1-store card-table */
    uint8_t card_mem[64];
    ZcCardTable ct;
    zc_card_table_init(&ct, card_mem, sizeof(card_mem), dst_len * sizeof(int64_t));

    /* Build RVSDG v3 capsule with LAMBDA + LAMBDA_CALL + GAMMA + THETA + AFFINE + MEM_LOAD/STORE + BARRIER */
    ZcCap3Builder b;
    uint32_t perms = ZCVID_CAP3_PERM_ARITH | ZCVID_CAP3_PERM_POW_ASSOC |
                     ZCVID_CAP3_PERM_LOOP_THETA | ZCVID_CAP3_PERM_BRANCH_GAMMA |
                     ZCVID_CAP3_PERM_MEM_REGION | ZCVID_CAP3_PERM_SILICON_OP;
    zc_cap3_builder_init(
        &b, 2u, 2u,
        ZCVID_CAP3_LAW_PURE | ZCVID_CAP3_LAW_ASSOC | ZCVID_CAP3_LAW_EXCLUSIVE,
        perms, ZCVID_CAP3_EFF_BARRIER, UINT64_C(1000000007), 100000u
    );
    /* Helper lambda 0: f(x) = x + 100 (strictly lower region index -> acyclic call graph) */
    uint16_t rl0 = zc_cap3_begin_region(&b, ZCVID_CAP3_REG_LAMBDA, ZCVID_CAP3_NO_PARENT, 0u, 0u, 0u);
    uint16_t hp0 = zc_cap3_add_node(&b, rl0, ZCVID_CAP3_OP_PARAM, 0u, 0u, 0u, 0u, 0, 0u);
    uint16_t hc1 = zc_cap3_add_node(&b, rl0, ZCVID_CAP3_OP_CONST_I64, 0u, 0u, 0u, 0u, 100, 0u);
    uint16_t hres = zc_cap3_add_node(&b, rl0, ZCVID_CAP3_OP_ADD, 0u, hp0, hc1, 0u, 0, 0u);
    zc_cap3_end_region(&b, rl0, hres, ZCVID_CAP3_NO_AUX_NODE);

    /* Entry lambda 1: accesses dst (region 0 RW) and src (region 1 RO) */
    uint16_t r_entry = zc_cap3_begin_region(&b, ZCVID_CAP3_REG_LAMBDA, ZCVID_CAP3_NO_PARENT, 1u, 2u, 0u);
    uint16_t p_x = zc_cap3_add_node(&b, r_entry, ZCVID_CAP3_OP_PARAM, 0u, 0u, 0u, 0u, 0, 0u);
    uint16_t p_n = zc_cap3_add_node(&b, r_entry, ZCVID_CAP3_OP_PARAM, 0u, 1u, 0u, 0u, 0, 0u);
    uint16_t c0  = zc_cap3_add_node(&b, r_entry, ZCVID_CAP3_OP_CONST_I64, 0u, 0u, 0u, 0u, 0, 0u);
    uint16_t c10 = zc_cap3_add_node(&b, r_entry, ZCVID_CAP3_OP_CONST_I64, 0u, 0u, 0u, 0u, 10, 0u);
    uint64_t packed = (uint64_t)UINT32_C(3) | ((uint64_t)UINT32_C(5) << 32u);
    uint16_t af = zc_cap3_add_node(&b, r_entry, ZCVID_CAP3_OP_LOOP_AFFINE_CLOSED, 0u, p_n, p_x, 0u,
                                   zc_cap3_i64_from_u64(packed), 0u);
    /* Also run a 10-step theta loop summing 0..9 = 45 */
    uint16_t r_tb = zc_cap3_begin_region(&b, ZCVID_CAP3_REG_THETA_BODY, (uint8_t)r_entry, 0u, 0u, 1u);
    uint16_t t_acc = zc_cap3_add_node(&b, r_tb, ZCVID_CAP3_OP_LOOP_ACC, 0u, 0u, 0u, 0u, 0, 0u);
    uint16_t t_idx = zc_cap3_add_node(&b, r_tb, ZCVID_CAP3_OP_LOOP_IDX, 0u, 0u, 0u, 0u, 0, 0u);
    uint16_t t_sum = zc_cap3_add_node(&b, r_tb, ZCVID_CAP3_OP_ADD, 0u, t_acc, t_idx, 0u, 0, 0u);
    zc_cap3_end_region(&b, r_tb, t_sum, ZCVID_CAP3_NO_AUX_NODE);
    uint16_t th = zc_cap3_add_node(&b, r_entry, ZCVID_CAP3_OP_THETA, 0u, c0, c10, r_tb, 0, 0u);

    uint16_t pred = zc_cap3_add_node(&b, r_entry, ZCVID_CAP3_OP_CMP_GT, 0u, p_n, c0, 0u, 0, 0u);
    uint16_t r_then = zc_cap3_begin_region(&b, ZCVID_CAP3_REG_GAMMA_THEN, (uint8_t)r_entry, 1u, 2u, 0u);
    uint16_t ld_src = zc_cap3_add_node(&b, r_then, ZCVID_CAP3_OP_MEM_LOAD, 1u, c0, 0u, 0u, 0, 0u);
    uint16_t add1 = zc_cap3_add_node(&b, r_then, ZCVID_CAP3_OP_ADD, 0u, af, ld_src, 0u, 0, 0u);
    uint16_t add2 = zc_cap3_add_node(&b, r_then, ZCVID_CAP3_OP_ADD, 0u, add1, th, 0u, 0, 0u);
    uint16_t st_dst = zc_cap3_add_node(&b, r_then, ZCVID_CAP3_OP_MEM_STORE, 0u, c0, add2, 0u, 0, 0u);
    zc_cap3_end_region(&b, r_then, st_dst, ZCVID_CAP3_NO_AUX_NODE);

    uint16_t r_else = zc_cap3_begin_region(&b, ZCVID_CAP3_REG_GAMMA_ELSE, (uint8_t)r_entry, 0u, 0u, 0u);
    uint16_t ec = zc_cap3_add_node(&b, r_else, ZCVID_CAP3_OP_LAMBDA_CALL, 0u, p_x, 0u, rl0, 0, 0u);
    zc_cap3_end_region(&b, r_else, ec, ZCVID_CAP3_NO_AUX_NODE);

    uint16_t gm = zc_cap3_add_node(&b, r_entry, ZCVID_CAP3_OP_GAMMA, 0u, pred, r_then, r_else, 0, 0u);
    (void)zc_cap3_add_node(&b, r_entry, ZCVID_CAP3_OP_SILICON_OP, 0u, 0u, 0u, ZCVID_CAP3_EFF_BARRIER, 0, 0u);
    zc_cap3_end_region(&b, r_entry, gm, ZCVID_CAP3_NO_AUX_NODE);
    size_t clen = zc_cap3_finalize(&b, r_entry);

    ZcCap3EvalCtx ctx;
    zc_cap3_ctx_init(&ctx, perms, ZCVID_CAP3_EFF_BARRIER);
    ctx.params[0] = 7;
    ctx.params[1] = 1000000000;
    ctx.regions[0] = zc_cap3_mem_from_living(&f_dst, true, &ct);
    ctx.regions[1] = zc_cap3_mem_from_living(&f_src, false, NULL);
    ctx.region_count = 2u;

    int64_t out = 0;
    assert(zc_cap3_eval(b.buf, clen, &ctx, &out) == 0);
    /* affine(1e9, 7) mod 1e9+7 = 241426611; + src[0](42) + sum(0..9)(45) = 241426698 */
    assert(out == 241426698);
    int64_t dst_got = 0;
    memcpy(&dst_got, dst_ptr, sizeof(dst_got));
    assert(dst_got == 241426698);
    assert(zc_card_is_dirty(&ct, 0u));
    assert(!zc_card_is_dirty(&ct, 1024u));
    assert(ctx.gamma_branches_taken == 1u);
    assert(ctx.theta_iters_executed == 10u);
    assert(ctx.silicon_ops_executed == 1u);

    /* Test ELSE branch -> helper lambda call: 7 + 100 = 107 */
    ctx.params[1] = 0;
    assert(zc_cap3_eval(b.buf, clen, &ctx, &out) == 0);
    assert(out == 107);

    /* Negative exclusivity test: overlapping RW & R regions must be rejected with -17 */
    ctx.regions[1] = ctx.regions[0];
    ctx.regions[1].writable = false;
    assert(zc_cap3_eval(b.buf, clen, &ctx, &out) == -17);

    printf("[PASS] 2. 64-bit RegionID (page=%zu B, src_rid=%u pinned=%d, dst_rid=%u pinned=%d, tier=%d) + RVSDG v3 + CardTable\n",
           ps, f_src.region_id, (int)f_src.pinned_region_id, f_dst.region_id, (int)f_dst.pinned_region_id, (int)tier);

    /* Micro-benchmark: 10M alias checks + O(log N) affine vs linear */
    const uint64_t N_ALIAS = 10000000u;
    double t0 = now_ns();
    uint64_t a1 = 0u;
    for (uint64_t i = 0u; i < N_ALIAS; ++i) {
        a1 += (uint64_t)zc_alias_disjoint_region_1cycle(src_ptr + (i & 15u), dst_ptr + (i & 15u));
    }
    double r1_ms = (now_ns() - t0) / 1e6;

    double t1 = now_ns();
    uint64_t a2 = 0u;
    for (uint64_t i = 0u; i < N_ALIAS; ++i) {
        a2 += (uint64_t)zc_alias_disjoint_interval_2cycle(src_ptr + (i & 15u), 64u, dst_ptr + (i & 15u), 64u);
    }
    double r2_ms = (now_ns() - t1) / 1e6;
    g_sink = a1 + a2;

    uint64_t packed_ab = (uint64_t)UINT32_C(3) | ((uint64_t)UINT32_C(5) << 32u);
    double ta0 = now_ns();
    uint64_t af_res = zc_cap3_affine_iter(1000000u, 7u, zc_cap3_i64_from_u64(packed_ab), UINT64_C(1000000007));
    double af_ns = now_ns() - ta0;
    double tl0 = now_ns();
    uint64_t lin_res = 7u;
    for (uint64_t i = 0u; i < 1000000u; ++i) {
        lin_res = zc_cap3_add_mod(zc_cap3_mul_mod(lin_res, 3u, UINT64_C(1000000007)), 5u, UINT64_C(1000000007));
    }
    double lin_us = (now_ns() - tl0) / 1e3;
    assert(af_res == lin_res);
    printf("[PASS] 3. Bench: 10M RegionID=%.2f ms vs Interval=%.2f ms | Affine(1e6)=%.0f ns vs Linear=%.1f us (parity=%llu)\n",
           r1_ms, r2_ms, af_ns, lin_us, (unsigned long long)af_res);

    zc_living_close(&f_src);
    zc_living_close(&f_dst);
    remove(p_src);
    remove(p_dst);
}

int main(void) {
    printf("=== ZC Capsule v3 (RVSDG) + 64-bit RegionID Suite ===\n");
    test_validator_controls();
    test_region_id_and_rvsdg_exec();
    printf("=== ALL CAPSULE v3 TESTS PASSED ===\n");
    return 0;
}
