/* test_sovereign_v3_native.c — Native Dual-Map RW->RX RVSDG v3 + Cold MMU/IOMMU Cage Suite
 *
 * Strictly ISO C11 (-Wall -Wextra -Werror -Wpedantic -UNDEBUG) & UBSan clean.
 * Zero hardcoded 4096 page sizes (uses zc_sov_page_size()).
 */
#if !defined(_WIN32) && !defined(_GNU_SOURCE)
#  define _GNU_SOURCE
#endif

#include "zc_cold_cage.h"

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

static volatile int64_t g_sink = 0;

/* Untranslated cold plugin/driver candidates (0 lines lifted, 0 WASM) */
static void cold_clean_plugin(const uint8_t *src, uint8_t *dst, size_t n) {
    size_t k = (n < 128u) ? n : 128u;
    for (size_t i = 0u; i < k; ++i) {
        dst[i] = (uint8_t)(src[i] ^ 0x5Au);
    }
}

static void cold_evil_ro_write(const uint8_t *src, uint8_t *dst, size_t n) {
    (void)dst; (void)n;
    uint8_t *hack = (uint8_t *)(uintptr_t)src;
    hack[0] = 0xFFu; /* must trigger hardware SIGSEGV */
}

static void cold_evil_oob_write(const uint8_t *src, uint8_t *dst, size_t n) {
    (void)src;
    dst[n] = 0xAAu; /* 1 byte past RW page -> PROT_NONE guard SIGSEGV */
}

static void test_cold_mmu_and_iommu_cage(void) {
#if !defined(_WIN32)
    ZcColdPluginCage cage;
    assert(zc_cold_cage_init(&cage) == 0);
    uint8_t seed[16] = { 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16 };
    uintptr_t faddr = 0u;

    assert(zc_cold_run_in_cage(&cage, cold_clean_plugin, seed, sizeof(seed), &faddr) == ZC_QUAL_OK);
    assert(cage.rw_page[0] == (uint8_t)(1u ^ 0x5Au));
    assert(cage.rw_page[15] == (uint8_t)(16u ^ 0x5Au));

    assert(zc_cold_run_in_cage(&cage, cold_evil_ro_write, seed, sizeof(seed), &faddr) == ZC_QUAL_TRAP_VIOLATION);
    assert(zc_cold_run_in_cage(&cage, cold_evil_oob_write, seed, sizeof(seed), &faddr) == ZC_QUAL_TRAP_VIOLATION);

    /* IOMMU DMA window checks */
    uint64_t rw_base = (uint64_t)(uintptr_t)cage.rw_page;
    uint64_t cap = (uint64_t)cage.slot_bytes;
    assert(zc_iommu_validate_dma(&cage.iommu, cage.rw_win_idx, rw_base, 256u, true) == 0);
    assert(zc_iommu_validate_dma(&cage.iommu, cage.rw_win_idx, rw_base + cap - 16u, 16u, true) == 0);
    assert(zc_iommu_validate_dma(&cage.iommu, cage.rw_win_idx, rw_base + cap - 8u, 16u, true) == -6); /* OOB */
    assert(zc_iommu_validate_dma(&cage.iommu, cage.rw_win_idx, rw_base - 16u, 16u, false) == -4); /* underflow */
    assert(zc_iommu_validate_dma(&cage.iommu, cage.rw_win_idx, rw_base + ZC_REGION_SLICE_BYTES, 16u, true) < 0); /* foreign RegionID */

    zc_cold_cage_close(&cage);
    printf("[PASS] 1. Cold MMU/IOMMU Cage (slot=%zu B): clean OK, RO-write SIGSEGV, 1B OOB SIGSEGV, IOMMU 5/5 checks\n",
           cage.slot_bytes == 0u ? (zc_sov_page_size() < 16384u ? 16384u : zc_sov_page_size()) : cage.slot_bytes);
#else
    printf("[SKIP] 1. Cold MMU Cage POSIX SIGSEGV test skipped on Windows\n");
#endif
}

static int64_t c_ref_scalar_affine(int64_t x, int64_t n) {
    uint64_t ux = zc_cap3_u64_from_i64(x);
    uint64_t mixed = (ux * UINT64_C(5)) ^ UINT64_C(0x13);
    uint64_t packed = (uint64_t)UINT32_C(3) | ((uint64_t)UINT32_C(7) << 32u);
    uint64_t af = zc_cap3_affine_iter((n > 0) ? (uint64_t)n : 0u, mixed, zc_cap3_i64_from_u64(packed), 0u);
    return zc_cap3_i64_from_u64((n > 0) ? (af + UINT64_C(11)) : (af + UINT64_C(1)));
}

static int64_t c_ref_slice_loop(int64_t x, int64_t n, int64_t *dst, const int64_t *src, size_t len) {
    uint64_t acc = UINT64_C(0);
    for (int64_t i = 0; i < n; ++i) {
        size_t idx = (size_t)i;
        uint64_t sv = (idx < len) ? zc_cap3_u64_from_i64(src[idx]) : 0u;
        uint64_t v = sv * UINT64_C(3) + zc_cap3_u64_from_i64(x);
        if (idx < len) dst[idx] = zc_cap3_i64_from_u64(v);
        acc ^= v;
    }
    return zc_cap3_i64_from_u64(acc);
}

static void test_native_dualmap_v3(void) {
    size_t ps = zc_sov_page_size();
    ZcDualCodeArena dual;
    assert(zc_dual_arena_init(&dual, ps * 4u));
    assert(dual.rw_base != dual.rx_base);

    uint32_t perms = ZCVID_CAP3_PERM_ARITH | ZCVID_CAP3_PERM_FIBER |
                     ZCVID_CAP3_PERM_POW_ASSOC | ZCVID_CAP3_PERM_DUALMAP_RX |
                     ZCVID_CAP3_PERM_LOOP_THETA | ZCVID_CAP3_PERM_BRANCH_GAMMA |
                     ZCVID_CAP3_PERM_MEM_REGION | ZCVID_CAP3_PERM_SILICON_OP;

    /* Capsule A: LAMBDA_CALL + LOOP_AFFINE_CLOSED (wrapping 64-bit) + GAMMA + SILICON_OP barrier */
    ZcCap3Builder ba;
    zc_cap3_builder_init(&ba, 2u, 0u,
                         ZCVID_CAP3_LAW_PURE | ZCVID_CAP3_LAW_ASSOC,
                         perms, ZCVID_CAP3_EFF_BARRIER, 0u, 1000000u);
    uint16_t h0 = zc_cap3_begin_region(&ba, ZCVID_CAP3_REG_LAMBDA, ZCVID_CAP3_NO_PARENT, 0u, 0u, 0u);
    uint16_t hp = zc_cap3_add_node(&ba, h0, ZCVID_CAP3_OP_PARAM, 0u, 0u, 0u, 0u, 0, 0u);
    uint16_t h5 = zc_cap3_add_node(&ba, h0, ZCVID_CAP3_OP_CONST_I64, 0u, 0u, 0u, 0u, 5, 0u);
    uint16_t hm = zc_cap3_add_node(&ba, h0, ZCVID_CAP3_OP_MUL, 0u, hp, h5, 0u, 0, 0u);
    uint16_t hk = zc_cap3_add_node(&ba, h0, ZCVID_CAP3_OP_CONST_I64, 0u, 0u, 0u, 0u, 0x13, 0u);
    uint16_t hx = zc_cap3_add_node(&ba, h0, ZCVID_CAP3_OP_XOR, 0u, hm, hk, 0u, 0, 0u);
    zc_cap3_end_region(&ba, h0, hx, ZCVID_CAP3_NO_AUX_NODE);

    uint16_t e0 = zc_cap3_begin_region(&ba, ZCVID_CAP3_REG_LAMBDA, ZCVID_CAP3_NO_PARENT, 0u, 0u, 0u);
    uint16_t ax = zc_cap3_add_node(&ba, e0, ZCVID_CAP3_OP_PARAM, 0u, 0u, 0u, 0u, 0, 0u);
    uint16_t an = zc_cap3_add_node(&ba, e0, ZCVID_CAP3_OP_PARAM, 0u, 1u, 0u, 0u, 0, 0u);
    uint16_t ac0 = zc_cap3_add_node(&ba, e0, ZCVID_CAP3_OP_CONST_I64, 0u, 0u, 0u, 0u, 0, 0u);
    uint16_t call_h = zc_cap3_add_node(&ba, e0, ZCVID_CAP3_OP_LAMBDA_CALL, 0u, ax, 0u, h0, 0, 0u);
    uint64_t packed = (uint64_t)UINT32_C(3) | ((uint64_t)UINT32_C(7) << 32u);
    uint16_t af = zc_cap3_add_node(&ba, e0, ZCVID_CAP3_OP_LOOP_AFFINE_CLOSED, 0u, an, call_h, 0u,
                                   zc_cap3_i64_from_u64(packed), 0u);
    (void)zc_cap3_add_node(&ba, e0, ZCVID_CAP3_OP_SILICON_OP, 0u, 0u, 0u, ZCVID_CAP3_EFF_BARRIER, 0, 0u);
    uint16_t pred = zc_cap3_add_node(&ba, e0, ZCVID_CAP3_OP_CMP_GT, 0u, an, ac0, 0u, 0, 0u);
    uint16_t rt = zc_cap3_begin_region(&ba, ZCVID_CAP3_REG_GAMMA_THEN, (uint8_t)e0, 0u, 0u, 0u);
    uint16_t c11 = zc_cap3_add_node(&ba, rt, ZCVID_CAP3_OP_CONST_I64, 0u, 0u, 0u, 0u, 11, 0u);
    uint16_t tr = zc_cap3_add_node(&ba, rt, ZCVID_CAP3_OP_ADD, 0u, af, c11, 0u, 0, 0u);
    zc_cap3_end_region(&ba, rt, tr, ZCVID_CAP3_NO_AUX_NODE);
    uint16_t re = zc_cap3_begin_region(&ba, ZCVID_CAP3_REG_GAMMA_ELSE, (uint8_t)e0, 0u, 0u, 0u);
    uint16_t c1 = zc_cap3_add_node(&ba, re, ZCVID_CAP3_OP_CONST_I64, 0u, 0u, 0u, 0u, 1, 0u);
    uint16_t er = zc_cap3_add_node(&ba, re, ZCVID_CAP3_OP_ADD, 0u, af, c1, 0u, 0, 0u);
    zc_cap3_end_region(&ba, re, er, ZCVID_CAP3_NO_AUX_NODE);
    uint16_t gm = zc_cap3_add_node(&ba, e0, ZCVID_CAP3_OP_GAMMA, 0u, pred, rt, re, 0, 0u);
    zc_cap3_end_region(&ba, e0, gm, ZCVID_CAP3_NO_AUX_NODE);
    size_t len_a = zc_cap3_finalize(&ba, e0);

    ZcCap3NativeFn fn_a = NULL;
    ZcCap3NativeStats st_a;
    memset(&st_a, 0, sizeof(st_a));
    assert(zc_cap3_compile_native_ex(ba.buf, len_a, perms, ZCVID_CAP3_EFF_BARRIER, &dual, &fn_a, &st_a) == 0);
    assert(fn_a != NULL && st_a.code_bytes > 0u);
    assert(st_a.spilled_nodes == 0u);
    assert(st_a.inline_reg_helpers >= 1u);
    assert(st_a.affine_lut_tables >= 1u);
    assert(st_a.leaf_frame_elided == 1u);
    size_t bytes_a = st_a.code_bytes;

    ZcCap3EvalCtx ctx_a;
    zc_cap3_ctx_init(&ctx_a, perms, ZCVID_CAP3_EFF_BARRIER);
    const int64_t test_xs[] = { -20, 0, 7, 20 };
    const int64_t test_ns[] = { -10, -1, 0, 1, 2, 15, 31, 32, 33, 64, 1000, 100000 };
    for (size_t xi = 0u; xi < sizeof(test_xs) / sizeof(test_xs[0]); ++xi) {
        for (size_t ni = 0u; ni < sizeof(test_ns) / sizeof(test_ns[0]); ++ni) {
            ctx_a.params[0] = test_xs[xi];
            ctx_a.params[1] = test_ns[ni];
            int64_t v_eval = 0, v_nat = 0;
            assert(zc_cap3_eval(ba.buf, len_a, &ctx_a, &v_eval) == 0);
            assert(zc_cap3_exec_native(fn_a, ba.buf, len_a, &ctx_a, &v_nat) == 0);
            assert(v_eval == v_nat);
            assert(v_nat == c_ref_scalar_affine(test_xs[xi], test_ns[ni]));
        }
    }

    /* Bench Capsule A: 500k calls (switch eval vs native Dual-Map v3 vs C -O3) */
    const int64_t N_CALLS = 500000;
    double te0 = now_ns();
    uint64_t se = 0u;
    for (int64_t i = 0; i < N_CALLS; ++i) {
        ctx_a.params[0] = i;
        ctx_a.params[1] = (i & 31);
        int64_t r = 0;
        assert(zc_cap3_eval(ba.buf, len_a, &ctx_a, &r) == 0);
        se += zc_cap3_u64_from_i64(r);
    }
    double eval_ms = (now_ns() - te0) / 1e6;

    double tn0 = now_ns();
    uint64_t sn = 0u;
    int64_t p_arr[2];
    for (int64_t i = 0; i < N_CALLS; ++i) {
        p_arr[0] = i;
        p_arr[1] = (i & 31);
        sn += zc_cap3_u64_from_i64(fn_a(p_arr, NULL, NULL));
    }
    double nat_ms = (now_ns() - tn0) / 1e6;

    double tc0 = now_ns();
    uint64_t sc = 0u;
    for (int64_t i = 0; i < N_CALLS; ++i) {
        sc += zc_cap3_u64_from_i64(c_ref_scalar_affine(i, i & 31));
    }
    double c_ms = (now_ns() - tc0) / 1e6;
    assert(se == sn && sn == sc);
    g_sink = zc_cap3_i64_from_u64(sn);

    /* Capsule B: THETA slice loop with MEM_LOAD + MEM_STORE on persistent ZcLivingFiber */
    const uint64_t SLICE_N = 16384u;
    const char *p_src = "/tmp/zc_v3nat_src.zclf";
    const char *p_dst = "/tmp/zc_v3nat_dst.zclf";
    remove(p_src);
    remove(p_dst);
    ZcLivingFiber f_src, f_dst;
    assert(zc_living_open_region(&f_src, p_src, SLICE_N, 16u, 40u));
    assert(zc_living_open_region(&f_dst, p_dst, SLICE_N, 16u, 41u));
    int64_t *sp = NULL, *dp = NULL;
    size_t sl = 0u, dl = 0u;
    assert(zc_living_i64_view(&f_src, &sp, &sl));
    assert(zc_living_i64_view(&f_dst, &dp, &dl));
    for (uint64_t i = 0u; i < SLICE_N; ++i) {
        int64_t sv = (int64_t)(i * 13u + 7u);
        memcpy((uint8_t *)(void *)sp + i * 8u, &sv, 8u);
    }

    ZcCap3Builder bb;
    zc_cap3_builder_init(&bb, 2u, 2u,
                         ZCVID_CAP3_LAW_PURE | ZCVID_CAP3_LAW_EXCLUSIVE,
                         perms, 0u, 0u, 100000u);
    uint16_t br0 = zc_cap3_begin_region(&bb, ZCVID_CAP3_REG_LAMBDA, ZCVID_CAP3_NO_PARENT, 1u, 2u, 0u);
    uint16_t bx = zc_cap3_add_node(&bb, br0, ZCVID_CAP3_OP_PARAM, 0u, 0u, 0u, 0u, 0, 0u);
    uint16_t bn = zc_cap3_add_node(&bb, br0, ZCVID_CAP3_OP_PARAM, 0u, 1u, 0u, 0u, 0, 0u);
    uint16_t bc0 = zc_cap3_add_node(&bb, br0, ZCVID_CAP3_OP_CONST_I64, 0u, 0u, 0u, 0u, 0, 0u);
    uint16_t btb = zc_cap3_begin_region(&bb, ZCVID_CAP3_REG_THETA_BODY, (uint8_t)br0, 1u, 2u, 1u);
    uint16_t bacc = zc_cap3_add_node(&bb, btb, ZCVID_CAP3_OP_LOOP_ACC, 0u, 0u, 0u, 0u, 0, 0u);
    uint16_t bidx = zc_cap3_add_node(&bb, btb, ZCVID_CAP3_OP_LOOP_IDX, 0u, 0u, 0u, 0u, 0, 0u);
    uint16_t bld = zc_cap3_add_node(&bb, btb, ZCVID_CAP3_OP_MEM_LOAD, 1u, bidx, 0u, 0u, 0, 0u);
    uint16_t bc3 = zc_cap3_add_node(&bb, btb, ZCVID_CAP3_OP_CONST_I64, 0u, 0u, 0u, 0u, 3, 0u);
    uint16_t bmul = zc_cap3_add_node(&bb, btb, ZCVID_CAP3_OP_MUL, 0u, bld, bc3, 0u, 0, 0u);
    uint16_t bval = zc_cap3_add_node(&bb, btb, ZCVID_CAP3_OP_ADD, 0u, bmul, bx, 0u, 0, 0u);
    (void)zc_cap3_add_node(&bb, btb, ZCVID_CAP3_OP_MEM_STORE, 0u, bidx, bval, 0u, 0, 0u);
    uint16_t bnx = zc_cap3_add_node(&bb, btb, ZCVID_CAP3_OP_XOR, 0u, bacc, bval, 0u, 0, 0u);
    zc_cap3_end_region(&bb, btb, bnx, ZCVID_CAP3_NO_AUX_NODE);
    uint16_t bth = zc_cap3_add_node(&bb, br0, ZCVID_CAP3_OP_THETA, 0u, bc0, bn, btb, 0, 0u);
    zc_cap3_end_region(&bb, br0, bth, ZCVID_CAP3_NO_AUX_NODE);
    size_t len_b = zc_cap3_finalize(&bb, br0);

    ZcCap3NativeFn fn_b = NULL;
    ZcCap3NativeStats st_b;
    memset(&st_b, 0, sizeof(st_b));
    assert(zc_cap3_compile_native_ex(bb.buf, len_b, perms, 0u, &dual, &fn_b, &st_b) == 0);
    assert(st_b.spilled_nodes == 0u);
    assert(st_b.farkas_hoisted_loops >= 1u);
    assert(st_b.unroll2_loops >= 1u);
    size_t bytes_b = st_b.code_bytes;

    ZcCap3EvalCtx ctx_b;
    zc_cap3_ctx_init(&ctx_b, perms, 0u);
    ctx_b.params[0] = 17;
    ctx_b.params[1] = (int64_t)SLICE_N;
    ctx_b.regions[0] = zc_cap3_mem_from_living(&f_dst, true, NULL);
    ctx_b.regions[1] = zc_cap3_mem_from_living(&f_src, false, NULL);
    ctx_b.region_count = 2u;

    /* Edge-case & odd/even 2x unroll correctness check (including element-wise dst[] parity) */
    int64_t *ref_dst = (int64_t *)malloc(SLICE_N * sizeof(int64_t));
    assert(ref_dst != NULL);
    const uint64_t check_ns[] = { 0u, 1u, 2u, 3u, SLICE_N - 1u, SLICE_N, SLICE_N + 16u };
    for (size_t ci = 0u; ci < sizeof(check_ns) / sizeof(check_ns[0]); ++ci) {
        uint64_t cn = check_ns[ci];
        memset(dp, 0x55, SLICE_N * 8u);
        memset(ref_dst, 0x55, SLICE_N * 8u);
        ctx_b.params[1] = (int64_t)cn;
        int64_t rn_chk = 0;
        assert(zc_cap3_exec_native(fn_b, bb.buf, len_b, &ctx_b, &rn_chk) == 0);
        int64_t rc_chk = c_ref_slice_loop(17, (int64_t)cn, ref_dst, sp, dl);
        assert(rn_chk == rc_chk);
        assert(memcmp(dp, ref_dst, SLICE_N * 8u) == 0);
    }
    free(ref_dst);
    ctx_b.params[1] = (int64_t)SLICE_N;

    int64_t r_ev = 0, r_nat = 0;
    double lte0 = now_ns();
    assert(zc_cap3_eval(bb.buf, len_b, &ctx_b, &r_ev) == 0);
    double l_eval_us = (now_ns() - lte0) / 1e3;

    memset(dp, 0, SLICE_N * 8u);
    double ltn0 = now_ns();
    for (int rep = 0; rep < 20; ++rep) {
        assert(zc_cap3_exec_native(fn_b, bb.buf, len_b, &ctx_b, &r_nat) == 0);
        g_sink ^= r_nat;
    }
    double l_nat_us = (now_ns() - ltn0) / (1e3 * 20.0);

    int64_t r_c = 0;
    double ltc0 = now_ns();
    for (int rep = 0; rep < 20; ++rep) {
        r_c = c_ref_slice_loop(17, (int64_t)SLICE_N, dp, sp, dl);
        g_sink ^= r_c;
    }
    double l_c_us = (now_ns() - ltc0) / (1e3 * 20.0);
    assert(r_ev == r_nat && r_nat == r_c);

#if defined(__aarch64__)
    const char *arch = "ARM64";
#elif defined(__x86_64__) || defined(_M_X64)
    const char *arch = "x86-64";
#else
    const char *arch = "native";
#endif
    printf("[PASS] 2. Dual-Map RW->RX Native v3 [%s] (A=%zu B regs=%u spills=%u inline_h=%u lut=%u leaf=%u | B=%zu B regs=%u spills=%u farkas=%u unroll2=%u)\n",
           arch, bytes_a, st_a.reg_allocated_nodes, st_a.spilled_nodes,
           st_a.inline_reg_helpers, st_a.affine_lut_tables, (unsigned)st_a.leaf_frame_elided,
           bytes_b, st_b.reg_allocated_nodes, st_b.spilled_nodes,
           st_b.farkas_hoisted_loops, st_b.unroll2_loops);
    printf("       500k scalar/affine/gamma: eval=%.2f ms | Native=%.2f ms (%.2fx vs eval) | C -O3=%.2f ms\n",
           eval_ms, nat_ms, nat_ms > 0.0 ? eval_ms / nat_ms : 0.0, c_ms);
    printf("       16K slice THETA loop:     eval=%.1f us | Native=%.1f us (%.2fx vs eval) | C -O3=%.1f us\n",
           l_eval_us, l_nat_us, l_nat_us > 0.0 ? l_eval_us / l_nat_us : 0.0, l_c_us);

    zc_living_close(&f_src);
    zc_living_close(&f_dst);
    remove(p_src);
    remove(p_dst);
    zc_dual_arena_free(&dual);
}

int main(void) {
    printf("=== ZC Sovereign v3 Phase 2: Native Dual-Map + Cold MMU/IOMMU Cage ===\n");
    test_cold_mmu_and_iommu_cage();
    test_native_dualmap_v3();
    printf("=== ALL SOVEREIGN v3 PHASE 2 TESTS PASSED ===\n");
    return 0;
}
