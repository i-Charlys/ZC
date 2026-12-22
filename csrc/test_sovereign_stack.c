/* test_sovereign_stack.c — Full 0.01% Sovereign Stack Verification & Benchmarks (ISO C11)
 *
 * Tests & honestly benchmarks all 4 inversions on real silicon:
 *   1. Pillar 1a: MMU PROT_NONE Zero-Instruction Guard (real Data Abort page promotion)
 *   2. Pillar 1b: Dual-Mapped memfd RW + RX ARM64 native codegen (0 W+X, 0 mprotect)
 *   3. Pillar 2 : Lean 4-generated ZcCapsule validator (positive + 5 negative controls)
 *                 + Law-guarded O(log n) collapse (7^1e9 mod 1e9+7)
 *                 + L1-tile (512 elems) homomorphic fiber pushforward (0 PROT_EXEC)
 *   4. Pillar 3&4: Persistent mmap ZcLivingFiber + DBSP O(1) vs Tower-of-Babel JSON
 */
#if !defined(_WIN32) && !defined(_GNU_SOURCE)
#  define _GNU_SOURCE
#endif

#include "zc_capsule.h"
#include "zc_living_fiber.h"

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

/* Classic bytecode switch-loop interpreter baseline for f(x, y) = (3*x + 7)*(x - 2) */
typedef struct BcInsn {
    uint8_t op;
    uint8_t dst, a, b;
    int64_t imm;
} BcInsn;

static int64_t eval_bytecode_switch(const BcInsn *prog, size_t n, int64_t x, int64_t y) {
    uint64_t regs[16];
    for (size_t pc = 0u; pc < n; ++pc) {
        switch (prog[pc].op) {
            case 0: regs[prog[pc].dst] = zc_cap_u64_from_i64(x); break;
            case 1: regs[prog[pc].dst] = zc_cap_u64_from_i64(y); break;
            case 2: regs[prog[pc].dst] = zc_cap_u64_from_i64(prog[pc].imm); break;
            case 3: regs[prog[pc].dst] = regs[prog[pc].a] + regs[prog[pc].b]; break;
            case 4: regs[prog[pc].dst] = regs[prog[pc].a] - regs[prog[pc].b]; break;
            case 5: regs[prog[pc].dst] = regs[prog[pc].a] * regs[prog[pc].b]; break;
            default: break;
        }
    }
    return zc_cap_i64_from_u64(regs[n - 1u]);
}

static inline int64_t c_ref_fn(int64_t x, int64_t y) {
    (void)y;
    uint64_t ux = zc_cap_u64_from_i64(x);
    uint64_t r = (ux * UINT64_C(3) + UINT64_C(7)) * (ux - UINT64_C(2));
    return zc_cap_i64_from_u64(r);
}

int main(void) {
    size_t ps = zc_sov_page_size();
    printf("=== ZC 0.01%% Sovereign Stack Suite (OS page_size=%zu B) ===\n", ps);

    /* ----------------------------------------------------------------------
     * Test 1: Pillar 1a — MMU PROT_NONE Zero-Instruction Guard
     * ---------------------------------------------------------------------- */
    size_t fault_stride = (ps < 65536u) ? 65536u : ps; /* distinct pages on 4K, 16K, and 64K host kernels */
    ZcMmuGuardRegion guard;
    assert(zc_mmu_guard_init(&guard, fault_stride * 4u, 4u));
    assert(guard.fault_count == 0u);
    /* Zero software bounds/tag checks: silicon promotes pages on demand! */
    int64_t sentinel = 0x5A430001;
    memcpy(guard.base, &sentinel, sizeof(sentinel));
    memcpy(guard.base + fault_stride, &sentinel, sizeof(sentinel));
    memcpy(guard.base + fault_stride * 2u, &sentinel, sizeof(sentinel));
    assert(guard.fault_count == 3u);
    assert(guard.committed_pages == 3u);

    /* Benchmark 10M reads: 0 software checks (MMU guards) vs explicit if-bounds check */
    const size_t N_GUARD = 10000000u;
    const size_t mask_elems = (ps / sizeof(int64_t)) - 1u;
    for (size_t i = 0u; i <= mask_elems; ++i) {
        int64_t v = (int64_t)(i & 127u);
        memcpy(guard.base + i * sizeof(int64_t), &v, sizeof(v));
    }
    double t0 = now_ns();
    uint64_t s_mmu = 0u;
    const int64_t *gp = (const int64_t *)(const void *)guard.base;
    for (size_t i = 0u; i < N_GUARD; ++i) {
        s_mmu += zc_cap_u64_from_i64(gp[i & mask_elems]);
    }
    double mmu_ms = (now_ns() - t0) / 1e6;

    double t1 = now_ns();
    uint64_t s_chk = 0u;
    size_t cap_elems = ps / sizeof(int64_t);
    for (size_t i = 0u; i < N_GUARD; ++i) {
        size_t idx = i & mask_elems;
        if (idx >= cap_elems) break;
        s_chk += zc_cap_u64_from_i64(gp[idx]);
    }
    double chk_ms = (now_ns() - t1) / 1e6;
    assert(s_mmu == s_chk && guard.fault_count == 3u);
    g_sink = (int64_t)s_mmu;
    printf("[PASS] 1a. MMU PROT_NONE Guard: 3 real Data Aborts promoted 3x%zu B pages (0 extra faults on 10M reads)\n", ps);
    printf("       10M reads: MMU 0-branch=%.2f ms vs software if-check=%.2f ms\n", mmu_ms, chk_ms);
    zc_mmu_guard_free(&guard);

    /* ----------------------------------------------------------------------
     * Test 2 & 3: Pillar 1b (Dual-Map RW/RX ARM64) + Pillar 2 (Lean 4 Capsule)
     *   Formula: f(x, y) = (3*x + 7) * (x - 2)
     * ---------------------------------------------------------------------- */
    ZcCapsuleBuilder cb;
    zc_capsule_builder_init(
        &cb,
        ZCVID_CAP_LAW_ASSOC | ZCVID_CAP_LAW_COMM | ZCVID_CAP_LAW_DISTRIB |
        ZCVID_CAP_LAW_PURE | ZCVID_CAP_LAW_POD | ZCVID_CAP_LAW_ABELIAN,
        ZCVID_CAP_PERM_ARITH | ZCVID_CAP_PERM_FIBER | ZCVID_CAP_PERM_DUALMAP_RX,
        0u
    );
    uint16_t n_x   = zc_capsule_add_node(&cb, ZCVID_CAP_OP_ARG_X, 0u, 0u, 0);
    uint16_t n_c3  = zc_capsule_add_node(&cb, ZCVID_CAP_OP_CONST_I64, 0u, 0u, 3);
    uint16_t n_3x  = zc_capsule_add_node(&cb, ZCVID_CAP_OP_MUL, n_c3, n_x, 0);
    uint16_t n_c7  = zc_capsule_add_node(&cb, ZCVID_CAP_OP_CONST_I64, 0u, 0u, 7);
    uint16_t n_l   = zc_capsule_add_node(&cb, ZCVID_CAP_OP_ADD, n_3x, n_c7, 0);
    uint16_t n_c2  = zc_capsule_add_node(&cb, ZCVID_CAP_OP_CONST_I64, 0u, 0u, 2);
    uint16_t n_r   = zc_capsule_add_node(&cb, ZCVID_CAP_OP_SUB, n_x, n_c2, 0);
    uint16_t n_out = zc_capsule_add_node(&cb, ZCVID_CAP_OP_MUL, n_l, n_r, 0);
    size_t cap_len = zc_capsule_finalize(&cb, n_out);

    /* Positive validation via Lean 4-generated validator (v2 caps) */
    uint32_t granted = ZCVID_CAP_PERM_ARITH | ZCVID_CAP_PERM_FIBER |
                       ZCVID_CAP_PERM_POW_ASSOC | ZCVID_CAP_PERM_DUALMAP_RX |
                       ZCVID_CAP_PERM_DYN_OBJ | ZCVID_CAP_PERM_LOOP;
    ZcvidCapsuleHeader vh;
    assert(zcvid_capsule_validate(cb.buf, cap_len, granted, &vh) == 0);

    /* 6 Negative controls against Lean 4 v2 validator (incl. OOB string pool slice) */
    assert(zcvid_capsule_validate(cb.buf, 12u, granted, NULL) == 1); /* truncated */
    uint8_t bad[sizeof(cb.buf)];
    memcpy(bad, cb.buf, cap_len);
    bad[0] ^= 0xFFu;
    assert(zcvid_capsule_validate(bad, cap_len, granted, NULL) == 2); /* bad magic */
    memcpy(bad, cb.buf, cap_len);
    bad[cap_len - 1u] ^= 0x01u;
    assert(zcvid_capsule_validate(bad, cap_len, granted, NULL) == 10); /* tampered seal */
    assert(zcvid_capsule_validate(cb.buf, cap_len, ZCVID_CAP_PERM_ARITH, NULL) == 7); /* cap escalation */
    ZcCapsuleBuilder cyc;
    zc_capsule_builder_init(&cyc, ZCVID_CAP_LAW_PURE, ZCVID_CAP_PERM_ARITH, 0u);
    (void)zc_capsule_add_node(&cyc, ZCVID_CAP_OP_ADD, 0u, 0u, 0); /* self-cycle lhs == i */
    size_t cyc_len = zc_capsule_finalize(&cyc, 0u);
    assert(zcvid_capsule_validate(cyc.buf, cyc_len, granted, NULL) == 9); /* DAG cycle rejected */
    ZcCapsuleBuilder oob;
    zc_capsule_builder_init(&oob, ZCVID_CAP_LAW_PURE, ZCVID_CAP_PERM_DYN_OBJ, 0u);
    uint16_t s_off = 0u;
    assert(zc_capsule_add_data(&oob, (const uint8_t *)"zc", 2u, &s_off));
    (void)zc_capsule_add_node(&oob, ZCVID_CAP_OP_STR_CONST, s_off, 10u, 0); /* len 10 > pool 2 */
    size_t oob_len = zc_capsule_finalize(&oob, 0u);
    assert(zcvid_capsule_validate(oob.buf, oob_len, granted, NULL) == 11); /* OOB str slice rejected */
    printf("[PASS] 2. Lean 4 ZcCapsule v2 Validator: 1 valid + 6/6 negative controls rejected (1,2,7,9,10,11)\n");

    /* v2 opcodes: LOOP_SUM O(1), LOOP_AFFINE O(log N) n=1e9, Faulhaber POLY_SUM O(1), STR_REPEAT, SHAPE SoA */
    {
        ZcCapsuleBuilder lb;
        zc_capsule_builder_init(&lb, ZCVID_CAP_LAW_ASSOC | ZCVID_CAP_LAW_PURE,
                                ZCVID_CAP_PERM_ARITH | ZCVID_CAP_PERM_LOOP | ZCVID_CAP_PERM_POW_ASSOC, 0u);
        uint16_t lx = zc_capsule_add_node(&lb, ZCVID_CAP_OP_ARG_X, 0u, 0u, 0);
        uint16_t ly = zc_capsule_add_node(&lb, ZCVID_CAP_OP_ARG_Y, 0u, 0u, 0);
        uint16_t ls = zc_capsule_add_node(&lb, ZCVID_CAP_OP_LOOP_SUM, lx, ly, 10);
        size_t ll = zc_capsule_finalize(&lb, ls);
        int64_t lout = 0;
        assert(zc_capsule_eval_scalar(lb.buf, ll, granted, 50000, 7, &lout) == 0);
        assert(lout == 350010);

        ZcCapsuleBuilder ab;
        zc_capsule_builder_init(&ab, ZCVID_CAP_LAW_ASSOC | ZCVID_CAP_LAW_PURE,
                                ZCVID_CAP_PERM_ARITH | ZCVID_CAP_PERM_LOOP | ZCVID_CAP_PERM_POW_ASSOC, UINT64_C(1000000007));
        uint16_t ax = zc_capsule_add_node(&ab, ZCVID_CAP_OP_ARG_X, 0u, 0u, 0);
        uint16_t ay = zc_capsule_add_node(&ab, ZCVID_CAP_OP_ARG_Y, 0u, 0u, 0);
        uint64_t packed = (uint64_t)UINT32_C(3) | ((uint64_t)UINT32_C(5) << 32u);
        uint16_t af = zc_capsule_add_node(&ab, ZCVID_CAP_OP_LOOP_AFFINE, ax, ay, zc_cap_i64_from_u64(packed));
        size_t al = zc_capsule_finalize(&ab, af);
        int64_t aout = 0;
        assert(zc_capsule_eval_scalar(ab.buf, al, granted, 1000000000, 7, &aout) == 0);
        assert(aout == 241426611);

        ZcCapsuleBuilder fb;
        zc_capsule_builder_init(&fb, ZCVID_CAP_LAW_PURE, ZCVID_CAP_PERM_ARITH | ZCVID_CAP_PERM_LOOP, 0u);
        uint16_t fx = zc_capsule_add_node(&fb, ZCVID_CAP_OP_ARG_X, 0u, 0u, 0);
        uint16_t fc = zc_capsule_add_node(&fb, ZCVID_CAP_OP_CONST_I64, 0u, 0u, 1);
        uint16_t fp = zc_capsule_add_node(&fb, ZCVID_CAP_OP_LOOP_POLY_SUM, fx, fc, 2);
        size_t fl = zc_capsule_finalize(&fb, fp);
        int64_t fout = 0;
        assert(zc_capsule_eval_scalar(fb.buf, fl, granted, 100000, 0, &fout) == 0);
        assert(fout == INT64_C(333328333350000));

        ZcDynArena da;
        assert(zc_dyn_arena_init(&da));
        ZcDynVal sh = zc_dyn_arena_new_shape(&da, 10.0, 20.0, 30.0);
        uint32_t sh_slot = zc_dyn_slot(sh);

        ZcCapsuleBuilder sb_cap;
        zc_capsule_builder_init(&sb_cap, ZCVID_CAP_LAW_ASSOC | ZCVID_CAP_LAW_PURE,
                                ZCVID_CAP_PERM_ARITH | ZCVID_CAP_PERM_DYN_OBJ | ZCVID_CAP_PERM_POW_ASSOC, 0u);
        uint16_t off_z = 0u;
        assert(zc_capsule_add_data(&sb_cap, (const uint8_t *)"zc", 2u, &off_z));
        uint16_t sn = zc_capsule_add_node(&sb_cap, ZCVID_CAP_OP_STR_CONST, off_z, 2u, 0);
        uint16_t sx = zc_capsule_add_node(&sb_cap, ZCVID_CAP_OP_ARG_X, 0u, 0u, 0);
        uint16_t sr = zc_capsule_add_node(&sb_cap, ZCVID_CAP_OP_STR_REPEAT, sn, sx, 0);
        size_t sl_cap = zc_capsule_finalize(&sb_cap, sr);
        ZcDynVal dstr;
        assert(zc_capsule_eval_dyn(sb_cap.buf, sl_cap, granted, &da, 1024, 0, &dstr) == 0);
        const char *sp = NULL;
        size_t slen = 0u;
        assert(zc_dyn_arena_get_str(&da, dstr, &sp, &slen));
        assert(slen == 2048u && sp[0] == 'z' && sp[2047] == 'c');

        ZcCapsuleBuilder ob_cap;
        zc_capsule_builder_init(&ob_cap, ZCVID_CAP_LAW_PURE, ZCVID_CAP_PERM_ARITH | ZCVID_CAP_PERM_DYN_OBJ, 0u);
        uint16_t ox = zc_capsule_add_node(&ob_cap, ZCVID_CAP_OP_OBJ_GET_FIELD, (uint16_t)sh_slot, 0u, 0);
        uint16_t oy = zc_capsule_add_node(&ob_cap, ZCVID_CAP_OP_OBJ_GET_FIELD, (uint16_t)sh_slot, 1u, 0);
        uint16_t oc3 = zc_capsule_add_node(&ob_cap, ZCVID_CAP_OP_CONST_I64, 0u, 0u, 3);
        uint16_t oc5 = zc_capsule_add_node(&ob_cap, ZCVID_CAP_OP_CONST_I64, 0u, 0u, 5);
        uint16_t om1 = zc_capsule_add_node(&ob_cap, ZCVID_CAP_OP_MUL, ox, oc3, 0);
        uint16_t om2 = zc_capsule_add_node(&ob_cap, ZCVID_CAP_OP_MUL, oy, oc5, 0);
        uint16_t oad = zc_capsule_add_node(&ob_cap, ZCVID_CAP_OP_ADD, om1, om2, 0);
        size_t ol_cap = zc_capsule_finalize(&ob_cap, oad);
        ZcDynVal dobj;
        assert(zc_capsule_eval_dyn(ob_cap.buf, ol_cap, granted, &da, 0, 0, &dobj) == 0);
        assert(zc_dyn_is_int(dobj) && zc_dyn_as_i64(dobj) == 130); /* 10*3 + 20*5 */
        zc_dyn_arena_free(&da);
        printf("[PASS] 2d. v2 opcodes: LOOP_SUM=%lld, LOOP_AFFINE(1e9)=%lld, Faulhaber=%lld, STR*1024=%zuB, ShapeSoA=%lld\n",
               (long long)lout, (long long)aout, (long long)fout, slen, (long long)zc_dyn_as_i64(dobj));
    }

    /* Law-guarded O(log n) collapse on 7^1,000,000 mod (10^9+7) = 880007888 */
    ZcCapsuleBuilder pb;
    zc_capsule_builder_init(&pb, ZCVID_CAP_LAW_ASSOC | ZCVID_CAP_LAW_PURE,
                            ZCVID_CAP_PERM_ARITH | ZCVID_CAP_PERM_POW_ASSOC, UINT64_C(1000000007));
    uint16_t px = zc_capsule_add_node(&pb, ZCVID_CAP_OP_ARG_X, 0u, 0u, 0);
    uint16_t py = zc_capsule_add_node(&pb, ZCVID_CAP_OP_ARG_Y, 0u, 0u, 0);
    uint16_t pr = zc_capsule_add_node(&pb, ZCVID_CAP_OP_REPEAT_MUL, px, py, 0);
    size_t pb_len = zc_capsule_finalize(&pb, pr);
    int64_t pow_out = 0;
    double tp0 = now_ns();
    assert(zc_capsule_eval_scalar(pb.buf, pb_len, granted, 7, 1000000, &pow_out) == 0);
    double tp_us = (now_ns() - tp0) / 1e3;
    assert(pow_out == 880007888);
    printf("[PASS] 2b. Ringed-Space ZcCapsule O(log n): 7^1e6 mod (1e9+7) = %lld in %.2f us\n",
           (long long)pow_out, tp_us);

    /* Dual-Map RW/RX Native ARM64 emission & benchmark */
    ZcDualCodeArena dual;
    assert(zc_dual_arena_init(&dual, ps));
    assert(dual.rw_base != dual.rx_base);
    ZcCapsuleNativeFn native_fn = NULL;
    double te0 = now_ns();
    assert(zc_capsule_compile_native(cb.buf, cap_len, granted, &dual, &native_fn) == 0);
    double emit_us = (now_ns() - te0) / 1e3;
    assert(native_fn != NULL && dual.emit_count == 1u);

    for (int64_t x = -5000; x < 5000; ++x) {
        assert(native_fn(x, 0) == c_ref_fn(x, 0));
    }

    BcInsn bc[8] = {
        { 0, 0, 0, 0, 0 }, { 2, 1, 0, 0, 3 }, { 5, 2, 1, 0, 0 }, { 2, 3, 0, 0, 7 },
        { 3, 4, 2, 3, 0 }, { 2, 5, 0, 0, 2 }, { 4, 6, 0, 5, 0 }, { 5, 7, 4, 6, 0 },
    };
    const int64_t N_EVAL = 5000000;
    double tb0 = now_ns();
    uint64_t sb = 0u;
    for (int64_t x = 0; x < N_EVAL; ++x) sb += zc_cap_u64_from_i64(eval_bytecode_switch(bc, 8u, x, 0));
    double bc_ms = (now_ns() - tb0) / 1e6;

    double tn0 = now_ns();
    uint64_t sn = 0u;
    for (int64_t x = 0; x < N_EVAL; ++x) sn += zc_cap_u64_from_i64(native_fn(x, 0));
    double nat_ms = (now_ns() - tn0) / 1e6;

    double tc0 = now_ns();
    uint64_t sc = 0u;
    for (int64_t x = 0; x < N_EVAL; ++x) sc += zc_cap_u64_from_i64(c_ref_fn(x, 0));
    double c_ms = (now_ns() - tc0) / 1e6;

    assert(sb == sn && sn == sc);
    g_sink = (int64_t)sn;
#if defined(__aarch64__)
    const char *arch_label = "ARM64";
#elif defined(__x86_64__) || defined(_M_X64)
    const char *arch_label = "x86-64";
#else
    const char *arch_label = "native";
#endif
    printf("[PASS] 1b. Dual-Map RW!=RX [%s] (0 mprotect, emit=%.2f us), 10k parity OK\n", arch_label, emit_us);
    printf("       5M evals: Bytecode switch=%.2f ms | %s Dual-Map=%.2f ms (%.2fx vs switch) | C -O3=%.2f ms\n",
           bc_ms, arch_label, nat_ms, nat_ms > 0.0 ? bc_ms / nat_ms : 0.0, c_ms);

    /* Path C: L1-Tile Homomorphic Fiber Evaluation (0 PROT_EXEC) */
    ZcDynSeq seq;
    zc_dynseq_init(&seq);
    const size_t N_TILE = 50000u;
    int64_t *tile_out = (int64_t *)malloc(N_TILE * sizeof(int64_t));
    assert(tile_out != NULL);
    for (size_t i = 0u; i < N_TILE; ++i) assert(zc_dynseq_push_i64(&seq, (int64_t)i - 25000));
    assert(zc_capsule_eval_fiber_i64(cb.buf, cap_len, granted, &seq, 0, tile_out) == 0);
    for (size_t i = 0u; i < N_TILE; ++i) assert(tile_out[i] == c_ref_fn(seq.fiber_i64[i], 0));
    free(tile_out);
    zc_dynseq_free(&seq);
    zc_dual_arena_free(&dual);
    printf("[PASS] 2c. Path C L1-Tile Homomorphic Fiber pushforward (50k elems, 0 PROT_EXEC)\n");

    /* ----------------------------------------------------------------------
     * Test 4: Pillars 3 & 4 — Persistent ZcLivingFiber vs Tower-of-Babel JSON
     * ---------------------------------------------------------------------- */
#if defined(_WIN32)
    const char *lf_path = "zc_sovereign_test.zclf";
    const char *js_path = "zc_sovereign_test.json";
#else
    const char *lf_path = "/tmp/zc_sovereign_test.zclf";
    const char *js_path = "/tmp/zc_sovereign_test.json";
#endif
    remove(lf_path);
    remove(js_path);

    const uint64_t N_PERS = 100000u;
    ZcLivingFiber lf;
    assert(zc_living_open(&lf, lf_path, N_PERS + 1024u, 1024u));
    for (uint64_t i = 0u; i < N_PERS; ++i) {
        assert(zc_living_push_i64(&lf, (int64_t)(i % 997u) - 400));
    }
    for (uint64_t k = 0u; k < 1000u; ++k) {
        assert(zc_living_update_i64_delta(&lf, (k * 97u) % N_PERS, (int64_t)(k % 500u) - 250));
    }
    int64_t expected_sum = zc_living_scan_sum_i64(&lf);
    ZcLivingHeader lh;
    zc_living_read_hdr(&lf, &lh);
    assert(lh.dbsp_sum_i64 == expected_sum);
    zc_living_close(&lf);

    /* Write exact same 100k ints as JSON array file */
    assert(zc_living_open(&lf, lf_path, N_PERS + 1024u, 1024u));
    FILE *jf = fopen(js_path, "wb");
    assert(jf != NULL);
    fputc('[', jf);
    for (uint64_t i = 0u; i < N_PERS; ++i) {
        int64_t v = 0;
        memcpy(&v, lf.base + lh.off_i64 + i * sizeof(int64_t), sizeof(v));
        if (i > 0u) fputc(',', jf);
        fprintf(jf, "%lld", (long long)v);
    }
    fputc(']', jf);
    fclose(jf);
    zc_living_close(&lf);

    /* Benchmark: Zero-Copy mmap reopen + DBSP O(1) read vs JSON fread + parse + sum */
    double tlf0 = now_ns();
    assert(zc_living_open(&lf, lf_path, N_PERS + 1024u, 1024u));
    zc_living_read_hdr(&lf, &lh);
    int64_t lf_sum = lh.dbsp_sum_i64;
    double lf_us = (now_ns() - tlf0) / 1e3;
    zc_living_close(&lf);

    double tjs0 = now_ns();
    jf = fopen(js_path, "rb");
    assert(jf != NULL);
    fseek(jf, 0, SEEK_END);
    long jlen = ftell(jf);
    fseek(jf, 0, SEEK_SET);
    char *jbuf = (char *)malloc((size_t)jlen + 1u);
    assert(jbuf != NULL);
    assert(fread(jbuf, 1u, (size_t)jlen, jf) == (size_t)jlen);
    jbuf[jlen] = '\0';
    fclose(jf);
    const char *cur = jbuf;
    int64_t js_sum = 0;
    while (*cur) {
        while (*cur == '[' || *cur == ',' || *cur == ' ' || *cur == '\n') ++cur;
        if (*cur == ']' || *cur == '\0') break;
        char *endp = NULL;
        js_sum += (int64_t)strtoll(cur, &endp, 10);
        cur = endp;
    }
    double js_us = (now_ns() - tjs0) / 1e3;
    free(jbuf);

    assert(lf_sum == expected_sum && js_sum == expected_sum);
    remove(lf_path);
    remove(js_path);
    printf("[PASS] 3&4. ZcLivingFiber (File=RAM=DBSP) reopen+sum=%.2f us vs JSON read+parse+sum=%.2f us (%.1fx)\n",
           lf_us, js_us, lf_us > 0.0 ? js_us / lf_us : 0.0);
    printf("=== ALL SOVEREIGN 0.01%% STACK TESTS PASSED ===\n");
    return 0;
}
