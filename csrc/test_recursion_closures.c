/*
 * test_recursion_closures.c - Comprehensive C11 Verification Suite for Brique 4
 *                             (Reynolds Defunctionalization, Contification,
 *                              Strahler/Ershov O(log n) Scheduling & VM,
 *                              Schorr-Waite O(1)-Stack Relative-Offset Traversal,
 *                              and Live Briques 1+2+4 Integration)
 *
 * Strict ISO C11, zero heap (`malloc`/`free`), strict-aliasing safe, UBSan + ASan
 * + `-Wpedantic -Wall -Wextra -Werror` clean.
 */

#include <assert.h>
#include <limits.h>
#include <stdalign.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

#include "zcvid_recursion_closures.h"
#include "zcvid_region_dps.h"
#include "zcvid_aara_stack.h"

/* Deterministic xorshift64* PRNG (zero libc rand variance) */
static uint64_t rng_next(uint64_t *state) {
    uint64_t x = *state;
    x ^= x >> 12;
    x ^= x << 25;
    x ^= x >> 27;
    *state = x;
    return x * 2685821657736338717ULL;
}

/* =========================================================================
 * Suite 1: Reynolds Closure Defunctionalization & Fluet-Weeks Contification
 * ========================================================================= */

typedef struct {
    int64_t acc;
    uint32_t steps_left;
} MutualCtx;

/* Mutual tail-recursive pair: fn 0 adds 3 and jumps to fn 1; fn 1 adds 5 and jumps to fn 0 */
static ZcContStepOut mutual_body(uint32_t fn_id, int64_t arg, void *ctx_ptr) {
    MutualCtx *ctx = (MutualCtx *)ctx_ptr;
    ZcContStepOut out;
    if (ctx->steps_left == 0u) {
        out.kind = ZC_CONT_RET_VAL;
        out.next_fn = 0u;
        out.val = arg;
        return out;
    }
    ctx->steps_left--;
    out.kind = ZC_CONT_TAIL_CALL;
    if (fn_id == 1u) {
        out.next_fn = 2u;
        out.val = arg + 3;
    } else {
        out.next_fn = 1u;
        out.val = arg + 5;
    }
    return out;
}

static int64_t mutual_exit(uint32_t k_exit, int64_t val, void *ctx_ptr) {
    (void)ctx_ptr;
    if (k_exit == 42u) return val * 2 + 1;
    return val - 7;
}

static void suite_1_defunc_and_contification(void) {
    /* 1a. Lean Witness 1: fn(x) = if x > 0 then 3*(x+5) else (10 - x) */
    {
        _Alignas(16) uint8_t buf[16u * ZC_RC_CLO_REC_BYTES];
        ZcCloArena a;
        assert(zc_clo_arena_init(&a, buf, sizeof(buf), 16u) == ZC_RC_OK);

        uint32_t i_mul3 = 0u, i_add5 = 0u, i_comp = 0u, i_sub10 = 0u, i_cond = 0u;
        assert(zc_clo_mul_k(&a, 3, &i_mul3) == ZC_RC_OK);
        assert(zc_clo_add_k(&a, 5, &i_add5) == ZC_RC_OK);
        assert(zc_clo_comp(&a, i_mul3, i_add5, &i_comp) == ZC_RC_OK);
        assert(zc_clo_sub_from(&a, 10, &i_sub10) == ZC_RC_OK);
        assert(zc_clo_cond_pos(&a, i_comp, i_sub10, &i_cond) == ZC_RC_OK);
        assert(a.count == 5u);

        uint32_t work[8];
        int64_t v = 0;
        uint32_t peak = 0u;
        assert(zc_clo_eval(&a, i_cond, 4, work, 8u, 64u, &v, &peak) == ZC_RC_OK);
        assert(v == 27 && peak == 1u); /* cond_pos is pure tail -> only 1 comp push! */
        assert(zc_clo_eval(&a, i_cond, -2, work, 8u, 64u, &v, &peak) == ZC_RC_OK);
        assert(v == 12 && peak == 0u); /* cond_pos false branch is leaf -> 0 pushes! */
        assert(zc_clo_eval(&a, i_cond, 0, work, 8u, 64u, &v, &peak) == ZC_RC_OK);
        assert(v == 10 && peak == 0u);

        /* Tight work stack rejection: work_cap = 0 rejects comp branch on x = 4, accepts x = -2 */
        assert(zc_clo_eval(&a, i_cond, 4, NULL, 0u, 64u, &v, &peak) == ZC_RC_ERR_STACK_OVERFLOW);
        assert(zc_clo_eval(&a, i_cond, -2, NULL, 0u, 64u, &v, &peak) == ZC_RC_OK && v == 12);
    }

    /* 1b. Deep 100-closure chain composition + conditional nesting (zero C recursion!) */
    {
        _Alignas(16) uint8_t buf[256u * ZC_RC_CLO_REC_BYTES];
        ZcCloArena a;
        assert(zc_clo_arena_init(&a, buf, sizeof(buf), 256u) == ZC_RC_OK);

        uint32_t acc = 0u;
        assert(zc_clo_id(&a, &acc) == ZC_RC_OK);
        for (int64_t k = 1; k <= 100; ++k) {
            uint32_t step = 0u, next = 0u;
            if ((k & 1) == 1) {
                assert(zc_clo_add_k(&a, k, &step) == ZC_RC_OK);
            } else {
                assert(zc_clo_add_k(&a, -k / 2, &step) == ZC_RC_OK);
            }
            assert(zc_clo_comp(&a, step, acc, &next) == ZC_RC_OK);
            acc = next;
        }
        assert(a.count == 201u); /* 1 + 2*100 exact */

        /* Reference computation */
        int64_t ref = 17;
        for (int64_t k = 1; k <= 100; ++k) {
            ref += ((k & 1) == 1) ? k : (-k / 2);
        }

        uint32_t work[128];
        int64_t out = 0;
        uint32_t peak = 0u;
        assert(zc_clo_eval(&a, acc, 17, work, 128u, 1000u, &out, &peak) == ZC_RC_OK);
        assert(out == ref && peak == 100u);
        /* work_cap = 99 must fail cleanly */
        assert(zc_clo_eval(&a, acc, 17, work, 99u, 1000u, &out, &peak) == ZC_RC_ERR_STACK_OVERFLOW);
    }

    /* 1c. Fluet-Weeks Contification Analyzer + O(1)-Frame Execution + Obstruction */
    {
        /* Contifiable mutual tail-recursive group {1, 2} entered from 0 at unique exit k=42 */
        ZcContCallGraph g;
        memset(&g, 0, sizeof(g));
        g.num_fns = 3u;
        g.num_edges = 4u;
        g.edges[0] = (ZcCallEdge){ 0u, 1u, false, 42u }; /* external call -> k=42 */
        g.edges[1] = (ZcCallEdge){ 0u, 2u, false, 42u }; /* 2nd external call -> SAME k=42 */
        g.edges[2] = (ZcCallEdge){ 1u, 2u, true,  0u  }; /* internal tail call */
        g.edges[3] = (ZcCallEdge){ 2u, 1u, true,  0u  }; /* internal tail call */

        bool in_group[3] = { false, true, true };
        uint32_t k_exit = 0u;
        assert(zc_cont_verify_group(&g, in_group, &k_exit) == ZC_RC_OK);
        assert(k_exit == 42u);

        /* Execute 10,000 mutual tail calls in strictly O(1) stack frames (peak == 1)! */
        MutualCtx mctx = { 0, 10000u };
        int64_t val = 0;
        uint32_t steps = 0u, peak_frames = 0u;
        assert(zc_cont_run_o1(1u, 7, k_exit, 20000u, mutual_body, mutual_exit, &mctx,
                              &val, &steps, &peak_frames) == ZC_RC_OK);
        /* 5000 pairs of (+3, +5) = +40000; 7 + 40000 = 40007; exit k=42 -> 2*40007 + 1 = 80015 */
        assert(val == 80015 && steps == 10001u && peak_frames == 1u);

        /* Sharpness Obstruction: change 2nd external call to return to k=99 != 42 -> REJECTED! */
        g.edges[1].ret_cont = 99u;
        assert(zc_cont_verify_group(&g, in_group, &k_exit) == ZC_RC_ERR_NOT_CONTIFIABLE);

        /* Internal non-tail call inside group -> REJECTED! */
        g.edges[1].ret_cont = 42u;
        g.edges[2].is_tail = false;
        assert(zc_cont_verify_group(&g, in_group, &k_exit) == ZC_RC_ERR_NOT_CONTIFIABLE);

        /* Outgoing call from group {1,2} to outside fn 0 -> REJECTED! */
        g.edges[2].is_tail = true;
        g.edges[3] = (ZcCallEdge){ 2u, 0u, true, 0u };
        assert(zc_cont_verify_group(&g, in_group, &k_exit) == ZC_RC_ERR_NOT_CONTIFIABLE);
    }

    printf("  [PASS] Suite 1: Reynolds Closure Defunctionalization & Fluet-Weeks Contification (O(1) frames + obstructions)\n");
}

/* =========================================================================
 * Suite 2: Strahler/Ershov Heavy-First Scheduling, Trampoline & O(log n) VM
 * ========================================================================= */

static uint32_t build_complete_expr(ZcExprArena *a, uint32_t depth, uint64_t *rng) {
    /* Iterative complete binary tree builder (depth 0..8 -> up to 256 leaves) */
    assert(depth <= 8u);
    uint32_t level[256];
    uint32_t n = 1u << depth;
    for (uint32_t i = 0u; i < n; ++i) {
        int64_t v = (int64_t)((rng_next(rng) % 9ULL)) - 4; /* small values avoid mul overflow */
        assert(zc_expr_lit(a, v, &level[i]) == ZC_RC_OK);
    }
    while (n > 1u) {
        uint32_t half = n / 2u;
        for (uint32_t i = 0u; i < half; ++i) {
            ZcRcExprTag op = ((i & 1u) == 0u) ? ZC_RC_EXPR_SUB : ZC_RC_EXPR_ADD;
            assert(zc_expr_bin(a, op, level[2u * i], level[2u * i + 1u], &level[i]) == ZC_RC_OK);
        }
        n = half;
    }
    return level[0];
}

static void suite_2_strahler_and_vm(void) {
    /* 2a. Complete binary trees depth d = 0..8: exact Strahler = d+1 & tight VM stack cap */
    {
        uint64_t rng = 0x57A11E4ULL;
        for (uint32_t d = 0u; d <= 8u; ++d) {
            uint32_t leaves = 1u << d;
            uint32_t nodes = 2u * leaves - 1u;
            _Alignas(16) uint8_t ebuf[512u * ZC_RC_EXPR_NODE_BYTES];
            _Alignas(16) uint8_t cbuf[64u * ZC_RC_CONT_FRAME_BYTES];
            _Alignas(16) uint8_t code[512u * ZC_RC_VM_INSTR_BYTES];
            uint32_t cstk_n[64];
            uint8_t  cstk_p[64];
            int64_t  vstk[16];

            ZcExprArena a;
            assert(zc_expr_arena_init(&a, ebuf, sizeof(ebuf), 512u) == ZC_RC_OK);
            uint32_t root = build_complete_expr(&a, d, &rng);
            assert(a.count == nodes);
            assert(zc_expr_strahler(&a, root) == d + 1u);
            assert((1ULL << (zc_expr_strahler(&a, root) - 1u)) == (uint64_t)leaves);

            ZcDefuncEvalReport rep_l, rep_h;
            assert(zc_expr_eval_defunc(&a, root, false, cbuf, sizeof(cbuf), 64u, 4u * nodes + 4u, &rep_l) == ZC_RC_OK);
            assert(zc_expr_eval_defunc(&a, root, true,  cbuf, sizeof(cbuf), 64u, 4u * nodes + 4u, &rep_h) == ZC_RC_OK);
            assert(rep_l.result == rep_h.result);
            assert(rep_h.peak_live_vals == d + 1u);
            assert(rep_l.steps == 2u * nodes - 1u && rep_h.steps == 2u * nodes - 1u);

            uint32_t code_len = 0u;
            assert(zc_expr_compile_strahler(&a, root, code, sizeof(code), 512u,
                                            cstk_n, cstk_p, 64u, &code_len) == ZC_RC_OK);
            assert(code_len == nodes);

            int64_t vm_val = 0;
            uint32_t vm_peak = 0u;
            /* Tight exact stack capacity = d + 1 MUST SUCCEED */
            assert(zc_strahler_vm_exec(code, code_len, vstk, d + 1u, &vm_val, &vm_peak) == ZC_RC_OK);
            assert(vm_val == rep_l.result && vm_peak == d + 1u);
            /* Tight capacity - 1 = d MUST FAIL cleanly with STACK_OVERFLOW! */
            assert(zc_strahler_vm_exec(code, code_len, vstk, d, &vm_val, &vm_peak) == ZC_RC_ERR_STACK_OVERFLOW);
        }
    }

    /* 2b. Dramatic O(n) vs O(1) Separation on 500-node Right-Skewed Non-Commutative SUB Spine! */
    {
        enum { N_SPINE = 500 };
        _Alignas(16) uint8_t ebuf[(2u * N_SPINE + 2u) * ZC_RC_EXPR_NODE_BYTES];
        _Alignas(16) uint8_t cbuf[(N_SPINE + 2u) * ZC_RC_CONT_FRAME_BYTES];
        _Alignas(16) uint8_t code[(2u * N_SPINE + 2u) * ZC_RC_VM_INSTR_BYTES];
        uint32_t cstk_n[2u * N_SPINE + 8u];
        uint8_t  cstk_p[2u * N_SPINE + 8u];

        ZcExprArena a;
        assert(zc_expr_arena_init(&a, ebuf, sizeof(ebuf), 2u * N_SPINE + 2u) == ZC_RC_OK);

        uint32_t cur = 0u;
        assert(zc_expr_lit(&a, (int64_t)(N_SPINE + 1), &cur) == ZC_RC_OK);
        int64_t ref_val = (int64_t)(N_SPINE + 1);
        for (int64_t i = N_SPINE; i >= 1; --i) {
            uint32_t lhs = 0u, next = 0u;
            assert(zc_expr_lit(&a, i, &lhs) == ZC_RC_OK);
            assert(zc_expr_bin(&a, ZC_RC_EXPR_SUB, lhs, cur, &next) == ZC_RC_OK);
            cur = next;
            ref_val = i - ref_val;
        }
        assert(zc_expr_strahler(&a, cur) == 2u); /* O(1) = 2 instead of 501! */

        ZcDefuncEvalReport rep_l, rep_h;
        assert(zc_expr_eval_defunc(&a, cur, false, cbuf, sizeof(cbuf), N_SPINE + 2u, 10000u, &rep_l) == ZC_RC_OK);
        assert(zc_expr_eval_defunc(&a, cur, true,  cbuf, sizeof(cbuf), N_SPINE + 2u, 10000u, &rep_h) == ZC_RC_OK);
        assert(rep_l.result == ref_val && rep_h.result == ref_val);
        assert(rep_l.peak_live_vals == (uint32_t)(N_SPINE + 1)); /* naive = 501 */
        assert(rep_h.peak_live_vals == 2u);                      /* Strahler = 2 (250.5x reduction!) */

        /* Compiled Strahler VM evaluates the ENTIRE 500-node spine in a 2-SLOT (16 B) TOTAL STACK! */
        uint32_t code_len = 0u;
        assert(zc_expr_compile_strahler(&a, cur, code, sizeof(code), 2u * N_SPINE + 2u,
                                        cstk_n, cstk_p, 2u * N_SPINE + 8u, &code_len) == ZC_RC_OK);
        assert(code_len == 2u * N_SPINE + 1u);

        int64_t tiny_stack[2];
        int64_t vm_val = 0;
        uint32_t vm_peak = 0u;
        assert(zc_strahler_vm_exec(code, code_len, tiny_stack, 2u, &vm_val, &vm_peak) == ZC_RC_OK);
        assert(vm_val == ref_val && vm_peak == 2u);
        assert(zc_strahler_vm_exec(code, code_len, tiny_stack, 1u, &vm_val, &vm_peak) == ZC_RC_ERR_STACK_OVERFLOW);
    }

    /* 2c. 200 pseudorandom skewed/mixed non-commutative trees (3-way exact parity + Ershov bound) */
    {
        uint64_t rng = 0xDEADBEEFCAFE1234ULL;
        _Alignas(16) uint8_t ebuf[256u * ZC_RC_EXPR_NODE_BYTES];
        _Alignas(16) uint8_t cbuf[128u * ZC_RC_CONT_FRAME_BYTES];
        _Alignas(16) uint8_t code[256u * ZC_RC_VM_INSTR_BYTES];
        uint32_t cstk_n[256];
        uint8_t  cstk_p[256];
        int64_t  vstk[32];

        for (uint32_t trial = 0u; trial < 200u; ++trial) {
            ZcExprArena a;
            assert(zc_expr_arena_init(&a, ebuf, sizeof(ebuf), 256u) == ZC_RC_OK);

            uint32_t n_leaves = 1u + (uint32_t)(rng_next(&rng) % 45ULL);
            uint32_t active[64];
            for (uint32_t i = 0u; i < n_leaves; ++i) {
                int64_t v = (int64_t)(rng_next(&rng) % 11ULL) - 5;
                assert(zc_expr_lit(&a, v, &active[i]) == ZC_RC_OK);
            }
            uint32_t cur_n = n_leaves;
            while (cur_n > 1u) {
                /* Pick two adjacent active subtrees (biased toward skew on half of trials) */
                uint32_t pos = ((trial & 1u) == 0u) ? 0u : (uint32_t)(rng_next(&rng) % (uint64_t)(cur_n - 1u));
                uint32_t op_r = (uint32_t)(rng_next(&rng) % 5ULL);
                /* Avoid huge mul cascades: mostly SUB & ADD, occasional MUL by small leaf */
                ZcRcExprTag op = (op_r <= 2u) ? ZC_RC_EXPR_SUB : ZC_RC_EXPR_ADD;
                uint32_t combined = 0u;
                assert(zc_expr_bin(&a, op, active[pos], active[pos + 1u], &combined) == ZC_RC_OK);
                active[pos] = combined;
                for (uint32_t j = pos + 1u; j + 1u < cur_n; ++j) {
                    active[j] = active[j + 1u];
                }
                cur_n--;
            }
            uint32_t root = active[0];
            uint32_t s = zc_expr_strahler(&a, root);
            assert((1ULL << (s - 1u)) <= (uint64_t)n_leaves);

            ZcDefuncEvalReport rep_l, rep_h;
            assert(zc_expr_eval_defunc(&a, root, false, cbuf, sizeof(cbuf), 128u, 2048u, &rep_l) == ZC_RC_OK);
            assert(zc_expr_eval_defunc(&a, root, true,  cbuf, sizeof(cbuf), 128u, 2048u, &rep_h) == ZC_RC_OK);
            assert(rep_l.result == rep_h.result);
            assert(rep_h.peak_live_vals == s);
            assert(s <= rep_l.peak_live_vals);

            uint32_t code_len = 0u;
            assert(zc_expr_compile_strahler(&a, root, code, sizeof(code), 256u,
                                            cstk_n, cstk_p, 256u, &code_len) == ZC_RC_OK);
            assert(code_len == 2u * n_leaves - 1u);

            int64_t vm_val = 0;
            uint32_t vm_peak = 0u;
            assert(zc_strahler_vm_exec(code, code_len, vstk, s, &vm_val, &vm_peak) == ZC_RC_OK);
            assert(vm_val == rep_l.result && vm_peak == s);
        }
    }

    printf("  [PASS] Suite 2: Strahler/Ershov Heavy-First Trampoline & True O(log n) VM (complete d=0..8, 500-node spine 250.5x savings, 200 random trees)\n");
}

/* =========================================================================
 * Suite 3: Schorr-Waite O(1)-Stack Traversal over Packed `int32_t` Offsets
 * ========================================================================= */

static bool map_2x_plus_1(uint32_t idx, int64_t old_val, int64_t *new_val, void *ctx) {
    (void)idx;
    (void)ctx;
    int64_t t = 0;
    if (!zc_rc_mul_i64(old_val, 2, &t)) return false;
    return zc_rc_add_i64(t, 1, new_val);
}

static void bfs_reachability_oracle(const ZcSwGraph *g, uint32_t root, bool *reach, uint32_t n) {
    for (uint32_t i = 0u; i < n; ++i) reach[i] = false;
    uint32_t q[128];
    assert(n <= 128u);
    uint32_t head = 0u, tail = 0u;
    reach[root] = true;
    q[tail++] = root;
    while (head < tail) {
        uint32_t u = q[head++];
        uint32_t l = ZC_RC_NONE, r = ZC_RC_NONE;
        assert(zc_sw_decode_rel(u, zc_sw_left_rel(g, u), n, &l));
        assert(zc_sw_decode_rel(u, zc_sw_right_rel(g, u), n, &r));
        if (l != ZC_RC_NONE && !reach[l]) { reach[l] = true; q[tail++] = l; }
        if (r != ZC_RC_NONE && !reach[r]) { reach[r] = true; q[tail++] = r; }
    }
}

static void suite_3_schorr_waite_relative_offsets(void) {
    /* 3a. Exact Lean Witness 4 + Zero-Fixup `memcpy` Relocation Test! */
    {
        _Alignas(16) uint8_t buf1[4u * ZC_RC_SW_NODE_BYTES];
        _Alignas(16) uint8_t buf2[4u * ZC_RC_SW_NODE_BYTES];
        ZcSwGraph g1, g2;
        assert(zc_sw_graph_init(&g1, buf1, sizeof(buf1), 4u) == ZC_RC_OK);
        for (uint32_t i = 0u; i < 4u; ++i) {
            uint32_t idx = 0u;
            assert(zc_sw_add_node(&g1, (int64_t)i * 10, &idx) == ZC_RC_OK);
            assert(idx == i);
        }
        /* 0 -> (1, 2), 1 -> (2, 0), 2 -> (2, NONE) [self-loop!], 3 -> (NONE, NONE) [unreachable] */
        assert(zc_sw_set_edges(&g1, 0u, 1u, 2u) == ZC_RC_OK);
        assert(zc_sw_set_edges(&g1, 1u, 2u, 0u) == ZC_RC_OK);
        assert(zc_sw_set_edges(&g1, 2u, 2u, ZC_RC_NONE) == ZC_RC_OK);
        assert(zc_sw_set_edges(&g1, 3u, ZC_RC_NONE, ZC_RC_NONE) == ZC_RC_OK);

        /* Relocate entire packed byte buffer to a completely different stack buffer (ZERO fixups!) */
        assert(zc_sw_relocate_copy(&g1, &g2, buf2, sizeof(buf2)) == ZC_RC_OK);
        assert(memcmp(buf1, buf2, sizeof(buf1)) == 0);

        ZcSwReport rep;
        assert(zc_sw_traverse(&g2, 0u, map_2x_plus_1, NULL, &rep) == ZC_RC_OK);
        assert(rep.reachable_count == 3u && rep.steps == 9u && rep.val_sum == 63); /* 1 + 21 + 41 = 63 */
        assert(zc_sw_is_marked(&g2, 0u) && zc_sw_is_marked(&g2, 1u) && zc_sw_is_marked(&g2, 2u));
        assert(!zc_sw_is_marked(&g2, 3u));
        assert(zc_sw_val(&g2, 0u) == 1 && zc_sw_val(&g2, 1u) == 21 &&
               zc_sw_val(&g2, 2u) == 41 && zc_sw_val(&g2, 3u) == 30);

        /* 100% of signed int32_t relative offsets & tag=0 bit-for-bit restored! */
        for (uint32_t i = 0u; i < 4u; ++i) {
            assert(zc_sw_left_rel(&g2, i) == zc_sw_left_rel(&g1, i));
            assert(zc_sw_right_rel(&g2, i) == zc_sw_right_rel(&g1, i));
            assert(!zc_sw_is_tagged(&g2, i));
        }
        assert(zc_sw_left_rel(&g2, 2u) == 0 && zc_sw_right_rel(&g2, 2u) == ZC_RC_REL_NULL);
    }

    /* 3b. Deep 4096-node Skewed Chain (height 4096!) in strictly O(1) auxiliary stack (8 bytes!) */
    {
        enum { N_CHAIN = 4096 };
        static _Alignas(16) uint8_t buf[N_CHAIN * ZC_RC_SW_NODE_BYTES];
        ZcSwGraph g;
        assert(zc_sw_graph_init(&g, buf, sizeof(buf), N_CHAIN) == ZC_RC_OK);
        for (uint32_t i = 0u; i < N_CHAIN; ++i) {
            uint32_t idx = 0u;
            assert(zc_sw_add_node(&g, (int64_t)(i + 1u), &idx) == ZC_RC_OK);
        }
        for (uint32_t i = 0u; i + 1u < N_CHAIN; ++i) {
            /* Alternate left/right zigzag spine of depth 4096 */
            if ((i & 1u) == 0u) {
                assert(zc_sw_set_edges(&g, i, i + 1u, ZC_RC_NONE) == ZC_RC_OK);
            } else {
                assert(zc_sw_set_edges(&g, i, ZC_RC_NONE, i + 1u) == ZC_RC_OK);
            }
        }

        ZcSwReport rep;
        assert(zc_sw_traverse(&g, 0u, NULL, NULL, &rep) == ZC_RC_OK);
        int64_t expected_sum = (int64_t)N_CHAIN * (int64_t)(N_CHAIN + 1) / 2;
        assert(rep.reachable_count == N_CHAIN);
        assert(rep.steps == 3u * N_CHAIN);
        assert(rep.val_sum == expected_sum);
        for (uint32_t i = 0u; i + 1u < N_CHAIN; ++i) {
            assert(zc_sw_is_marked(&g, i) && !zc_sw_is_tagged(&g, i));
            if ((i & 1u) == 0u) {
                assert(zc_sw_left_rel(&g, i) == 1 && zc_sw_right_rel(&g, i) == ZC_RC_REL_NULL);
            } else {
                assert(zc_sw_left_rel(&g, i) == ZC_RC_REL_NULL && zc_sw_right_rel(&g, i) == 1);
            }
        }
        assert(zc_sw_is_marked(&g, N_CHAIN - 1u) && !zc_sw_is_tagged(&g, N_CHAIN - 1u));
    }

    /* 3c. 200 Random Arbitrary Directed Graphs (cycles, diamonds, self-loops, disconnected) vs BFS oracle */
    {
        uint64_t rng = 0x5C044A17E99ULL;
        _Alignas(16) uint8_t buf[64u * ZC_RC_SW_NODE_BYTES];
        _Alignas(16) uint8_t snap[64u * ZC_RC_SW_NODE_BYTES];

        for (uint32_t trial = 0u; trial < 200u; ++trial) {
            uint32_t n = 1u + (uint32_t)(rng_next(&rng) % 64ULL);
            ZcSwGraph g;
            assert(zc_sw_graph_init(&g, buf, sizeof(buf), n) == ZC_RC_OK);
            for (uint32_t i = 0u; i < n; ++i) {
                uint32_t idx = 0u;
                int64_t v = (int64_t)(rng_next(&rng) % 2001ULL) - 1000;
                assert(zc_sw_add_node(&g, v, &idx) == ZC_RC_OK);
            }
            for (uint32_t i = 0u; i < n; ++i) {
                uint32_t rl = (uint32_t)(rng_next(&rng) % (uint64_t)(n + 2u));
                uint32_t rr = (uint32_t)(rng_next(&rng) % (uint64_t)(n + 2u));
                uint32_t l = (rl >= n) ? ZC_RC_NONE : rl;
                uint32_t r = (rr >= n) ? ZC_RC_NONE : rr;
                assert(zc_sw_set_edges(&g, i, l, r) == ZC_RC_OK);
            }
            memcpy(snap, buf, (size_t)n * ZC_RC_SW_NODE_BYTES);

            uint32_t root = (uint32_t)(rng_next(&rng) % (uint64_t)n);
            bool expected_reach[64];
            bfs_reachability_oracle(&g, root, expected_reach, n);

            ZcSwReport rep;
            assert(zc_sw_traverse(&g, root, map_2x_plus_1, NULL, &rep) == ZC_RC_OK);

            uint32_t exp_cnt = 0u;
            int64_t exp_sum = 0;
            for (uint32_t i = 0u; i < n; ++i) {
                assert(zc_sw_is_marked(&g, i) == expected_reach[i]);
                assert(!zc_sw_is_tagged(&g, i));
                /* Exact int32_t relative offset restoration */
                assert(zc_sw_left_rel(&g, i) == zc_rc_load_i32(snap, (size_t)i * ZC_RC_SW_NODE_BYTES + 0u));
                assert(zc_sw_right_rel(&g, i) == zc_rc_load_i32(snap, (size_t)i * ZC_RC_SW_NODE_BYTES + 4u));
                int64_t orig_v = zc_rc_load_i64(snap, (size_t)i * ZC_RC_SW_NODE_BYTES + 8u);
                if (expected_reach[i]) {
                    assert(zc_sw_val(&g, i) == 2 * orig_v + 1);
                    exp_cnt++;
                    exp_sum += 2 * orig_v + 1;
                } else {
                    assert(zc_sw_val(&g, i) == orig_v);
                }
            }
            assert(rep.reachable_count == exp_cnt);
            assert(rep.steps == 3u * exp_cnt);
            assert(rep.val_sum == exp_sum);
        }
    }

    printf("  [PASS] Suite 3: Schorr-Waite O(1)-Stack Traversal (Witness 4 + zero-fixup memcpy relocation + 4096-deep chain + 200 random cyclic graphs)\n");
}

/* =========================================================================
 * Suite 4: Live End-to-End Integration (Brique 1 + Brique 2 + Brique 4)
 * ========================================================================= */

static void suite_4_live_brique124_integration(void) {
    /*
     * Workload:
     *   - 8 defunctionalized closures (8 * 24 = 192 B),
     *   - Complete depth-6 expression tree: 64 leaves, 127 nodes, Strahler k = 7!
     *     - Expression arena: 127 * 24 = 3048 B
     *     - Strahler VM bytecode: 127 * 16 = 2032 B
     *     - Strahler VM operand stack: 7 * 8 = 56 B (instead of 64 * 8 = 512 B!)
     *   - 64-node cyclic packed graph: 64 * 24 = 1536 B (+ O(1) Schorr-Waite = 2 uint32 regs!)
     */
    const uint32_t n_clo = 8u;
    const uint32_t n_expr = 127u;
    const uint32_t k_str = 7u;
    const uint32_t n_graph = 64u;

    /* Brique 2 static balanced-tree height check (`floor(log2(64)) + 1 == 7 == Strahler`) */
    uint32_t b2_h = zc_aara_log2_floor(64u) + 1u;
    uint64_t b2_hwm = 0u, b2_net = 0u;
    assert(zc_aara_balanced_tree_budget(64u, 8u, 16u, &b2_hwm, &b2_net) == ZC_AARA_OK);
    assert(b2_h == 7u && b2_hwm == 64u * 16u + 7u * 8u && b2_net == 64u * 16u);

    ZcBrique4Budget b4;
    assert(zc_brique4_compute_budget(n_clo, n_expr, k_str, n_graph, &b4) == ZC_RC_OK);
    uint32_t expr_arena_bytes = n_expr * ZC_RC_EXPR_NODE_BYTES; /* 3048 B */
    uint32_t exact_region_bytes = (uint32_t)(b4.closure_bytes + expr_arena_bytes +
                                             b4.vm_code_bytes + b4.strahler_val_stack_bytes +
                                             b4.sw_graph_bytes);
    assert(exact_region_bytes == 6864u);

    _Alignas(16) uint8_t stack_mem[6864u];
    ZcRegionStack rs;
    assert(zc_rstack_init(&rs, stack_mem, exact_region_bytes) == ZC_RD_OK);

    uint32_t r_clo = 0u, r_expr = 0u, r_code = 0u, r_vstk = 0u, r_graph = 0u;
    assert(zc_rstack_push(&rs, (uint32_t)b4.closure_bytes, &r_clo) == ZC_RD_OK);
    assert(zc_rstack_push(&rs, expr_arena_bytes, &r_expr) == ZC_RD_OK);
    assert(zc_rstack_push(&rs, (uint32_t)b4.vm_code_bytes, &r_code) == ZC_RD_OK);
    assert(zc_rstack_push(&rs, (uint32_t)b4.strahler_val_stack_bytes, &r_vstk) == ZC_RD_OK);
    assert(zc_rstack_push(&rs, (uint32_t)b4.sw_graph_bytes, &r_graph) == ZC_RD_OK);
    assert(rs.peak_reserved_bytes == exact_region_bytes); /* 100.0% exact zero-waste fit! */

    uint8_t *clo_slice   = rs.buf + rs.frames[r_clo].base_off;
    uint8_t *expr_slice  = rs.buf + rs.frames[r_expr].base_off;
    uint8_t *code_slice  = rs.buf + rs.frames[r_code].base_off;
    uint8_t *vstk_slice  = rs.buf + rs.frames[r_vstk].base_off;
    uint8_t *graph_slice = rs.buf + rs.frames[r_graph].base_off;

    /* 1. Run Reynolds closure inside Brique 1 slice */
    ZcCloArena clo;
    assert(zc_clo_arena_init(&clo, clo_slice, (size_t)b4.closure_bytes, n_clo) == ZC_RC_OK);
    uint32_t f1 = 0u, f2 = 0u, f3 = 0u;
    assert(zc_clo_add_k(&clo, 11, &f1) == ZC_RC_OK);
    assert(zc_clo_mul_k(&clo, 3, &f2) == ZC_RC_OK);
    assert(zc_clo_comp(&clo, f2, f1, &f3) == ZC_RC_OK);
    uint32_t cwork[4];
    int64_t cval = 0;
    assert(zc_clo_eval(&clo, f3, 9, cwork, 4u, 32u, &cval, NULL) == ZC_RC_OK);
    assert(cval == 60); /* 3 * (9 + 11) = 60 */

    /* 2. Build complete depth-6 tree, compile & run Strahler VM in 56 B operand stack */
    ZcExprArena ea;
    assert(zc_expr_arena_init(&ea, expr_slice, expr_arena_bytes, n_expr) == ZC_RC_OK);
    uint64_t rng = 0x123456789ABCDEF0ULL;
    uint32_t eroot = build_complete_expr(&ea, 6u, &rng);
    assert(zc_expr_strahler(&ea, eroot) == 7u);
    uint32_t comp_n[32];
    uint8_t  comp_p[32];
    uint32_t code_len = 0u;
    assert(zc_expr_compile_strahler(&ea, eroot, code_slice, (size_t)b4.vm_code_bytes, n_expr,
                                    comp_n, comp_p, 32u, &code_len) == ZC_RC_OK);
    assert(code_len == n_expr);
    int64_t vstk_local[7];
    int64_t vm_val = 0;
    uint32_t vm_peak = 0u;
    assert(zc_strahler_vm_exec(code_slice, code_len, vstk_local, k_str, &vm_val, &vm_peak) == ZC_RC_OK);
    assert(vm_peak == 7u);
    zc_rc_store_i64(vstk_slice, 0u, vm_val);
    assert(zc_rc_load_i64(vstk_slice, 0u) == vm_val);

    /* 3. Build 64-node cyclic ring + chords in Brique 1 slice & run O(1)-stack Schorr-Waite */
    ZcSwGraph sw;
    assert(zc_sw_graph_init(&sw, graph_slice, (size_t)b4.sw_graph_bytes, n_graph) == ZC_RC_OK);
    for (uint32_t i = 0u; i < n_graph; ++i) {
        uint32_t idx = 0u;
        assert(zc_sw_add_node(&sw, (int64_t)i, &idx) == ZC_RC_OK);
    }
    for (uint32_t i = 0u; i < n_graph; ++i) {
        assert(zc_sw_set_edges(&sw, i, (i + 1u) % n_graph, (i * 7u + 3u) % n_graph) == ZC_RC_OK);
    }
    ZcSwReport sw_rep;
    assert(zc_sw_traverse(&sw, 0u, NULL, NULL, &sw_rep) == ZC_RC_OK);
    assert(sw_rep.reachable_count == n_graph && sw_rep.steps == 3u * n_graph);
    assert(sw_rep.val_sum == (int64_t)(n_graph * (n_graph - 1u) / 2u));

    /* Clean LIFO exit reclaims 100% of bytes back to 0! */
    assert(zc_rstack_pop(&rs, r_graph) == ZC_RD_OK);
    assert(zc_rstack_pop(&rs, r_vstk) == ZC_RD_OK);
    assert(zc_rstack_pop(&rs, r_code) == ZC_RD_OK);
    assert(zc_rstack_pop(&rs, r_expr) == ZC_RD_OK);
    assert(zc_rstack_pop(&rs, r_clo) == ZC_RD_OK);
    assert(rs.depth == 0u && rs.reserved_bytes == 0u);

    /* Sharpness check: exact_region_bytes - 8 B MUST cleanly trigger Brique 1 OOM! */
    {
        ZcRegionStack rs2;
        assert(zc_rstack_init(&rs2, stack_mem, exact_region_bytes - 8u) == ZC_RD_OK);
        uint32_t k1 = 0u, k2 = 0u, k3 = 0u, k4 = 0u, k5 = 0u;
        assert(zc_rstack_push(&rs2, (uint32_t)b4.closure_bytes, &k1) == ZC_RD_OK);
        assert(zc_rstack_push(&rs2, expr_arena_bytes, &k2) == ZC_RD_OK);
        assert(zc_rstack_push(&rs2, (uint32_t)b4.vm_code_bytes, &k3) == ZC_RD_OK);
        assert(zc_rstack_push(&rs2, (uint32_t)b4.strahler_val_stack_bytes, &k4) == ZC_RD_OK);
        assert(zc_rstack_push(&rs2, (uint32_t)b4.sw_graph_bytes, &k5) == ZC_RD_ERR_OOM);
    }

    printf("  [PASS] Suite 4: Live Briques 1 + 2 + 4 Integration (exact 6864 B, 0 heap, 0 OOM, sharpness verified at -8 B)\n");
}

/* =========================================================================
 * Suite 5: Adversarial & Hardening Regressions
 * ========================================================================= */

static bool map_fail_on_node2(uint32_t idx, int64_t old_val, int64_t *new_val, void *ctx) {
    (void)ctx;
    if (idx == 2u) return false; /* simulate mid-traversal overflow! */
    *new_val = old_val + 1;
    return true;
}

static ZcContStepOut bad_kind_cont_body(uint32_t fn_id, int64_t arg, void *ctx) {
    (void)fn_id;
    (void)arg;
    (void)ctx;
    ZcContStepOut out;
    out.kind = (ZcContStepKind)99;
    out.next_fn = 0u;
    out.val = 0;
    return out;
}

static void suite_5_adversarial_hardening(void) {
    /* 5a. Mid-traversal callback failure & INT64_MAX sum overflow MUST unwind 100% of links! */
    {
        _Alignas(16) uint8_t buf[5u * ZC_RC_SW_NODE_BYTES];
        _Alignas(16) uint8_t snap[5u * ZC_RC_SW_NODE_BYTES];
        ZcSwGraph g;
        assert(zc_sw_graph_init(&g, buf, sizeof(buf), 5u) == ZC_RC_OK);
        for (uint32_t i = 0u; i < 5u; ++i) {
            uint32_t idx = 0u;
            assert(zc_sw_add_node(&g, (int64_t)(i + 1u), &idx) == ZC_RC_OK);
        }
        /* Tree with both left and right branches active when hitting node 2: 0 -> (1, 3), 1 -> (4, 2) */
        assert(zc_sw_set_edges(&g, 0u, 1u, 3u) == ZC_RC_OK);
        assert(zc_sw_set_edges(&g, 1u, 4u, 2u) == ZC_RC_OK);
        assert(zc_sw_set_edges(&g, 2u, 0u, 3u) == ZC_RC_OK); /* cycle back */
        memcpy(snap, buf, sizeof(buf));

        ZcSwReport rep;
        /* Failure happens AFTER node 1 swung to its right child (tag[1]=1, tag[0]=0)! */
        assert(zc_sw_traverse(&g, 0u, map_fail_on_node2, NULL, &rep) == ZC_RC_ERR_OVERFLOW);
        /* Verify EVERY relative offset & EVERY tag bit was cleanly unwound! */
        for (uint32_t i = 0u; i < 5u; ++i) {
            assert(zc_sw_left_rel(&g, i) == zc_rc_load_i32(snap, (size_t)i * ZC_RC_SW_NODE_BYTES + 0u));
            assert(zc_sw_right_rel(&g, i) == zc_rc_load_i32(snap, (size_t)i * ZC_RC_SW_NODE_BYTES + 4u));
            assert(!zc_sw_is_tagged(&g, i));
        }

        /* Read-only (map_fn == NULL) INT64_MAX sum overflow MUST be 100% atomic (links + ALL flags)! */
        memcpy(buf, snap, sizeof(buf));
        zc_rc_store_i64(buf, 0u * ZC_RC_SW_NODE_BYTES + 8u, INT64_MAX);
        zc_rc_store_i64(buf, 2u * ZC_RC_SW_NODE_BYTES + 8u, 1);
        assert(zc_sw_traverse(&g, 0u, NULL, NULL, &rep) == ZC_RC_ERR_OVERFLOW);
        for (uint32_t i = 0u; i < 5u; ++i) {
            assert(zc_sw_left_rel(&g, i) == zc_rc_load_i32(snap, (size_t)i * ZC_RC_SW_NODE_BYTES + 0u));
            assert(zc_sw_right_rel(&g, i) == zc_rc_load_i32(snap, (size_t)i * ZC_RC_SW_NODE_BYTES + 4u));
            assert(!zc_sw_is_marked(&g, i) && !zc_sw_is_tagged(&g, i));
        }
        /* Re-traversal succeeds immediately after restoring payload (without zc_sw_clear_flags!) */
        zc_rc_store_i64(buf, 0u * ZC_RC_SW_NODE_BYTES + 8u, 1);
        assert(zc_sw_traverse(&g, 0u, NULL, NULL, &rep) == ZC_RC_OK);
    }

    /* 5b. Corrupted offsets (OOB, INT32_MIN+1), boundary indices & overlapping memmove relocation */
    {
        _Alignas(16) uint8_t buf[5u * ZC_RC_SW_NODE_BYTES];
        ZcSwGraph g;
        assert(zc_sw_graph_init(&g, buf, sizeof(buf), 3u) == ZC_RC_OK);
        uint32_t idx = 0u;
        for (uint32_t i = 0u; i < 3u; ++i) assert(zc_sw_add_node(&g, (int64_t)(i + 10u), &idx) == ZC_RC_OK);
        assert(zc_sw_set_edges(&g, 0u, 1u, 2u) == ZC_RC_OK);

        /* Corrupt node 1 left_rel to +50 (OOB!) and INT32_MIN + 1 */
        zc_rc_store_i32(buf, 1u * ZC_RC_SW_NODE_BYTES + 0u, 50);
        ZcSwReport rep;
        assert(zc_sw_traverse(&g, 0u, NULL, NULL, &rep) == ZC_RC_ERR_CORRUPT_OFFSET);
        zc_rc_store_i32(buf, 1u * ZC_RC_SW_NODE_BYTES + 0u, INT32_MIN + 1);
        assert(zc_sw_traverse(&g, 0u, NULL, NULL, &rep) == ZC_RC_ERR_CORRUPT_OFFSET);

        /* Boundary tests on zc_sw_encode_rel / zc_sw_decode_rel near ZC_RC_MAX_GRAPH_NODES */
        int32_t rel = 0;
        uint32_t dec = 0u;
        assert(zc_sw_encode_rel(0u, ZC_RC_MAX_GRAPH_NODES - 1u, &rel));
        assert(zc_sw_decode_rel(0u, rel, ZC_RC_MAX_GRAPH_NODES, &dec) && dec == ZC_RC_MAX_GRAPH_NODES - 1u);
        assert(zc_sw_encode_rel(ZC_RC_MAX_GRAPH_NODES - 1u, 0u, &rel));
        assert(rel != ZC_RC_REL_NULL);
        assert(zc_sw_decode_rel(ZC_RC_MAX_GRAPH_NODES - 1u, rel, ZC_RC_MAX_GRAPH_NODES, &dec) && dec == 0u);
        assert(!zc_sw_encode_rel(ZC_RC_MAX_GRAPH_NODES, 0u, &rel));
        assert(!zc_sw_encode_rel(0u, ZC_RC_MAX_GRAPH_NODES, &rel));
        assert(!zc_sw_encode_rel(0u, 0u, NULL));
        assert(!zc_sw_decode_rel(0u, 0, ZC_RC_MAX_GRAPH_NODES + 1u, &dec));
        assert(!zc_sw_decode_rel(0u, 0, 3u, NULL));

        /* Fix offset, dirty flag on node 2 */
        zc_rc_store_i32(buf, 1u * ZC_RC_SW_NODE_BYTES + 0u, ZC_RC_REL_NULL);
        zc_rc_store_u32(buf, 2u * ZC_RC_SW_NODE_BYTES + 16u, ZC_SW_FLAG_MARK);
        assert(zc_sw_traverse(&g, 0u, NULL, NULL, &rep) == ZC_RC_ERR_INVARIANT);
        zc_sw_clear_flags(&g);

        /* Overlapping forward & backward in-place relocation inside the SAME buffer (ASan clean!) */
        ZcSwGraph g_fwd, g_back;
        assert(zc_sw_relocate_copy(&g, &g_fwd, buf + ZC_RC_SW_NODE_BYTES, 4u * ZC_RC_SW_NODE_BYTES) == ZC_RC_OK);
        assert(zc_sw_traverse(&g_fwd, 0u, NULL, NULL, &rep) == ZC_RC_OK);
        assert(rep.reachable_count == 3u && rep.val_sum == 33);
        zc_sw_clear_flags(&g_fwd);
        assert(zc_sw_relocate_copy(&g_fwd, &g_back, buf, 5u * ZC_RC_SW_NODE_BYTES) == ZC_RC_OK);
        assert(zc_sw_traverse(&g_back, 0u, NULL, NULL, &rep) == ZC_RC_OK);
        assert(rep.reachable_count == 3u && rep.val_sum == 33);
    }

    /* 5c. Acyclic DAG compile, cont_cap=0 NULL, invalid cont kind, cycle & overflow guards */
    {
        _Alignas(16) uint8_t ebuf[8u * ZC_RC_EXPR_NODE_BYTES];
        _Alignas(16) uint8_t cbuf[8u * ZC_RC_CONT_FRAME_BYTES];
        _Alignas(16) uint8_t code[64u * ZC_RC_VM_INSTR_BYTES];
        uint32_t cstk_n[64];
        uint8_t  cstk_p[64];
        ZcExprArena a;
        assert(zc_expr_arena_init(&a, ebuf, sizeof(ebuf), 8u) == ZC_RC_OK);

        /* 4-node acyclic shared DAG (unfolds to 15 tree nodes, value = 8): MUST compile cleanly! */
        uint32_t x0 = 0u, x1 = 0u, x2 = 0u, x3 = 0u;
        assert(zc_expr_lit(&a, 1, &x0) == ZC_RC_OK);
        assert(zc_expr_bin(&a, ZC_RC_EXPR_ADD, x0, x0, &x1) == ZC_RC_OK);
        assert(zc_expr_bin(&a, ZC_RC_EXPR_ADD, x1, x1, &x2) == ZC_RC_OK);
        assert(zc_expr_bin(&a, ZC_RC_EXPR_ADD, x2, x2, &x3) == ZC_RC_OK);
        uint32_t dag_code_len = 0u;
        assert(zc_expr_compile_strahler(&a, x3, code, sizeof(code), 64u,
                                        cstk_n, cstk_p, 64u, &dag_code_len) == ZC_RC_OK);
        assert(dag_code_len == 15u);
        int64_t dag_vstk[4];
        int64_t dag_val = 0;
        uint32_t dag_peak = 0u;
        assert(zc_strahler_vm_exec(code, dag_code_len, dag_vstk, 4u, &dag_val, &dag_peak) == ZC_RC_OK);
        assert(dag_val == 8 && dag_peak == 4u);
        /* Tight code_cap = 10 on 15-node unfolded DAG cleanly returns BUFFER_TOO_SMALL */
        assert(zc_expr_compile_strahler(&a, x3, code, sizeof(code), 10u,
                                        cstk_n, cstk_p, 64u, &dag_code_len) == ZC_RC_ERR_BUFFER_TOO_SMALL);

        /* cont_cap = 0 with cont_buf = NULL succeeds on leaf, rejects bin cleanly without touching NULL */
        ZcDefuncEvalReport rep;
        assert(zc_expr_eval_defunc(&a, x0, true, NULL, 0u, 0u, 16u, &rep) == ZC_RC_OK && rep.result == 1);
        assert(zc_expr_eval_defunc(&a, x1, true, NULL, 0u, 0u, 16u, &rep) == ZC_RC_ERR_STACK_OVERFLOW);

        /* Invalid ZcContStepKind rejected fast with INVARIANT */
        int64_t cout = 0;
        assert(zc_cont_run_o1(0u, 1, 0u, 16u, bad_kind_cont_body, mutual_exit, NULL,
                              &cout, NULL, NULL) == ZC_RC_ERR_INVARIANT);

        /* Arithmetic overflow & corrupted self-cycle guards */
        assert(zc_expr_arena_init(&a, ebuf, sizeof(ebuf), 4u) == ZC_RC_OK);
        uint32_t n0 = 0u, n1 = 0u, n2 = 0u;
        assert(zc_expr_lit(&a, INT64_MAX, &n0) == ZC_RC_OK);
        assert(zc_expr_lit(&a, 1, &n1) == ZC_RC_OK);
        assert(zc_expr_bin(&a, ZC_RC_EXPR_ADD, n0, n1, &n2) == ZC_RC_OK);

        assert(zc_expr_eval_defunc(&a, n2, true, cbuf, sizeof(cbuf), 8u, 64u, &rep) == ZC_RC_ERR_OVERFLOW);
        uint32_t code_len = 0u;
        assert(zc_expr_compile_strahler(&a, n2, code, sizeof(code), 8u, cstk_n, cstk_p, 16u, &code_len) == ZC_RC_OK);
        int64_t vstk[4];
        int64_t out = 0;
        assert(zc_strahler_vm_exec(code, code_len, vstk, 4u, &out, NULL) == ZC_RC_ERR_OVERFLOW);

        /* Corrupt node 2 into a self-cycle: left = 2 */
        zc_rc_store_u32(ebuf, 2u * ZC_RC_EXPR_NODE_BYTES + 16u, 2u);
        assert(zc_expr_eval_defunc(&a, n2, true, cbuf, sizeof(cbuf), 8u, 64u, &rep) == ZC_RC_ERR_STACK_OVERFLOW);
        assert(zc_expr_compile_strahler(&a, n2, code, sizeof(code), 8u, cstk_n, cstk_p, 16u, &code_len) == ZC_RC_ERR_STACK_OVERFLOW);

        /* Closure arithmetic overflow (`INT64_MIN * -1`) */
        _Alignas(16) uint8_t clobuf[4u * ZC_RC_CLO_REC_BYTES];
        ZcCloArena clo;
        assert(zc_clo_arena_init(&clo, clobuf, sizeof(clobuf), 4u) == ZC_RC_OK);
        uint32_t cm = 0u;
        assert(zc_clo_mul_k(&clo, -1, &cm) == ZC_RC_OK);
        assert(zc_clo_eval(&clo, cm, INT64_MIN, NULL, 0u, 16u, &out, NULL) == ZC_RC_ERR_OVERFLOW);

        /* NULL / invalid arg / zero-buffer / corrupt-header guards */
        ZcSwGraph gdummy = { NULL, 4u, 1u };
        ZcSwReport swrep;
        assert(zc_sw_traverse(&gdummy, 0u, NULL, NULL, &swrep) == ZC_RC_ERR_INVALID_ARG);
        assert(zc_clo_arena_init(NULL, clobuf, sizeof(clobuf), 4u) == ZC_RC_ERR_INVALID_ARG);
        assert(zc_clo_arena_init(&clo, clobuf, 10u, 4u) == ZC_RC_ERR_BUFFER_TOO_SMALL);
        assert(zc_sw_graph_init(&gdummy, NULL, 0u, 1u) == ZC_RC_ERR_INVALID_ARG);
    }

    printf("  [PASS] Suite 5: Adversarial & Hardening Regressions (atomic SW unwind, memmove overlap, acyclic DAG compile, INT32_MIN+1 & NULL/enum guards)\n");
}

/* =========================================================================
 * Suite 6: Unified Schorr-Waite + Strahler In-Place O(log n) Evaluator
 *          (ZERO Bytecode Buffer, ZERO O(n) Compiler/Control Stack!)
 * ========================================================================= */

static uint32_t build_complete_sw_expr(ZcSwExprArena *a, uint32_t depth, uint64_t *rng) {
    assert(depth <= 8u);
    uint32_t level[256];
    uint32_t n = 1u << depth;
    for (uint32_t i = 0u; i < n; ++i) {
        int64_t v = (int64_t)((rng_next(rng) % 9ULL)) - 4;
        assert(zc_sw_expr_lit(a, v, &level[i]) == ZC_RC_OK);
    }
    while (n > 1u) {
        uint32_t half = n / 2u;
        for (uint32_t i = 0u; i < half; ++i) {
            ZcRcExprTag op = ((i & 1u) == 0u) ? ZC_RC_EXPR_SUB : ZC_RC_EXPR_ADD;
            assert(zc_sw_expr_bin(a, op, level[2u * i], level[2u * i + 1u], &level[i]) == ZC_RC_OK);
        }
        n = half;
    }
    return level[0];
}

static void suite_6_unified_sw_strahler_inplace(void) {
    /* 6a. Exact Lean Witness 7: 10 - (4 - (2 - 1)) = 7 in 2 slots (16 B), 0 B bytecode! */
    {
        _Alignas(16) uint8_t buf[8u * ZC_RC_SW_EXPR_NODE_BYTES];
        _Alignas(16) uint8_t snap[8u * ZC_RC_SW_EXPR_NODE_BYTES];
        ZcSwExprArena a;
        assert(zc_sw_expr_arena_init(&a, buf, sizeof(buf), 8u) == ZC_RC_OK);
        uint32_t n10 = 0u, n4 = 0u, n2 = 0u, n1 = 0u, s21 = 0u, s4 = 0u, root = 0u;
        assert(zc_sw_expr_lit(&a, 10, &n10) == ZC_RC_OK);
        assert(zc_sw_expr_lit(&a, 4, &n4) == ZC_RC_OK);
        assert(zc_sw_expr_lit(&a, 2, &n2) == ZC_RC_OK);
        assert(zc_sw_expr_lit(&a, 1, &n1) == ZC_RC_OK);
        assert(zc_sw_expr_bin(&a, ZC_RC_EXPR_SUB, n2, n1, &s21) == ZC_RC_OK);
        assert(zc_sw_expr_bin(&a, ZC_RC_EXPR_SUB, n4, s21, &s4) == ZC_RC_OK);
        assert(zc_sw_expr_bin(&a, ZC_RC_EXPR_SUB, n10, s4, &root) == ZC_RC_OK);
        assert(zc_sw_expr_strahler(&a, root) == 2u);
        memcpy(snap, buf, (size_t)a.count * ZC_RC_SW_EXPR_NODE_BYTES);

        int64_t vstk[2];
        ZcSwExprReport rep;
        assert(zc_sw_expr_eval_strahler(&a, root, vstk, 2u, &rep) == ZC_RC_OK);
        assert(rep.result == 7 && rep.steps == 13u && rep.peak_val_stack == 2u);
        assert(memcmp(buf, snap, (size_t)a.count * ZC_RC_SW_EXPR_NODE_BYTES) == 0);

        /* DAG sharing rejection (self-child & duplicate parent) while arena has spare slot */
        uint32_t dummy = 0u;
        assert(zc_sw_expr_bin(&a, ZC_RC_EXPR_ADD, n1, n1, &dummy) == ZC_RC_ERR_INVARIANT);
        assert(zc_sw_expr_bin(&a, ZC_RC_EXPR_ADD, n1, root, &dummy) == ZC_RC_ERR_INVARIANT);

        /* Overlapping relocation inside same buffer + re-eval */
        ZcSwExprArena a_rel;
        assert(zc_sw_expr_relocate_copy(&a, &a_rel, buf + ZC_RC_SW_EXPR_NODE_BYTES,
                                        7u * ZC_RC_SW_EXPR_NODE_BYTES) == ZC_RC_OK);
        assert(zc_sw_expr_eval_strahler(&a_rel, root, vstk, 2u, &rep) == ZC_RC_OK);
        assert(rep.result == 7 && rep.peak_val_stack == 2u);
    }

    /* 6b. 4096-node Skewed Non-Commutative SUB Spine in 24 B TOTAL Auxiliary Space!
     *     (8 B Schorr-Waite registers + 16 B Strahler operand stack, ZERO bytecode, ZERO O(n) stack!) */
    {
        enum { N_SPINE = 4096 };
        static _Alignas(16) uint8_t buf[(2u * N_SPINE + 2u) * ZC_RC_SW_EXPR_NODE_BYTES];
        static _Alignas(16) uint8_t snap[(2u * N_SPINE + 2u) * ZC_RC_SW_EXPR_NODE_BYTES];
        ZcSwExprArena a;
        assert(zc_sw_expr_arena_init(&a, buf, sizeof(buf), 2u * N_SPINE + 2u) == ZC_RC_OK);

        uint32_t cur = 0u;
        assert(zc_sw_expr_lit(&a, (int64_t)(N_SPINE + 1), &cur) == ZC_RC_OK);
        int64_t ref_val = (int64_t)(N_SPINE + 1);
        for (int64_t i = N_SPINE; i >= 1; --i) {
            uint32_t lhs = 0u, next = 0u;
            assert(zc_sw_expr_lit(&a, i, &lhs) == ZC_RC_OK);
            assert(zc_sw_expr_bin(&a, ZC_RC_EXPR_SUB, lhs, cur, &next) == ZC_RC_OK);
            cur = next;
            ref_val = i - ref_val;
        }
        assert(zc_sw_expr_strahler(&a, cur) == 2u);
        memcpy(snap, buf, (size_t)a.count * ZC_RC_SW_EXPR_NODE_BYTES);

        int64_t tiny_stk[2]; /* ONLY 16 bytes! */
        ZcSwExprReport rep;
        assert(zc_sw_expr_eval_strahler(&a, cur, tiny_stk, 2u, &rep) == ZC_RC_OK);
        assert(rep.result == ref_val && rep.peak_val_stack == 2u);
        assert(rep.steps == 2u * (2u * N_SPINE + 1u) - 1u);
        assert(memcmp(buf, snap, (size_t)a.count * ZC_RC_SW_EXPR_NODE_BYTES) == 0);

        /* Tight cap = 1 fails cleanly with STACK_OVERFLOW AND 100% atomic restoration! */
        assert(zc_sw_expr_eval_strahler(&a, cur, tiny_stk, 1u, &rep) == ZC_RC_ERR_STACK_OVERFLOW);
        assert(memcmp(buf, snap, (size_t)a.count * ZC_RC_SW_EXPR_NODE_BYTES) == 0);
    }

    /* 6c. Complete trees d=0..8 parity & mid-eval INT64_MAX atomic unwind */
    {
        uint64_t rng_a = 0x57A11E4ULL;
        uint64_t rng_b = 0x57A11E4ULL;
        for (uint32_t d = 0u; d <= 8u; ++d) {
            _Alignas(16) uint8_t ebuf[512u * ZC_RC_EXPR_NODE_BYTES];
            _Alignas(16) uint8_t sbuf[512u * ZC_RC_SW_EXPR_NODE_BYTES];
            _Alignas(16) uint8_t snap[512u * ZC_RC_SW_EXPR_NODE_BYTES];
            _Alignas(16) uint8_t cbuf[64u * ZC_RC_CONT_FRAME_BYTES];
            ZcExprArena ea;
            ZcSwExprArena sa;
            assert(zc_expr_arena_init(&ea, ebuf, sizeof(ebuf), 512u) == ZC_RC_OK);
            assert(zc_sw_expr_arena_init(&sa, sbuf, sizeof(sbuf), 512u) == ZC_RC_OK);
            uint32_t eroot = build_complete_expr(&ea, d, &rng_a);
            uint32_t sroot = build_complete_sw_expr(&sa, d, &rng_b);
            memcpy(snap, sbuf, (size_t)sa.count * ZC_RC_SW_EXPR_NODE_BYTES);

            ZcDefuncEvalReport drep;
            assert(zc_expr_eval_defunc(&ea, eroot, true, cbuf, sizeof(cbuf), 64u, 4096u, &drep) == ZC_RC_OK);

            int64_t vstk[16];
            ZcSwExprReport srep;
            assert(zc_sw_expr_eval_strahler(&sa, sroot, vstk, d + 1u, &srep) == ZC_RC_OK);
            assert(srep.result == drep.result && srep.peak_val_stack == d + 1u);
            assert(srep.steps == drep.steps);
            assert(memcmp(sbuf, snap, (size_t)sa.count * ZC_RC_SW_EXPR_NODE_BYTES) == 0);
        }

        /* Mid-eval INT64_MAX overflow unwinds 100% atomically */
        _Alignas(16) uint8_t sbuf[8u * ZC_RC_SW_EXPR_NODE_BYTES];
        _Alignas(16) uint8_t snap[8u * ZC_RC_SW_EXPR_NODE_BYTES];
        ZcSwExprArena sa;
        assert(zc_sw_expr_arena_init(&sa, sbuf, sizeof(sbuf), 8u) == ZC_RC_OK);
        uint32_t a0 = 0u, a1 = 0u, a2 = 0u, a3 = 0u, a4 = 0u;
        assert(zc_sw_expr_lit(&sa, 5, &a0) == ZC_RC_OK);
        assert(zc_sw_expr_lit(&sa, INT64_MAX, &a1) == ZC_RC_OK);
        assert(zc_sw_expr_lit(&sa, 1, &a2) == ZC_RC_OK);
        assert(zc_sw_expr_bin(&sa, ZC_RC_EXPR_ADD, a1, a2, &a3) == ZC_RC_OK);
        assert(zc_sw_expr_bin(&sa, ZC_RC_EXPR_SUB, a0, a3, &a4) == ZC_RC_OK);
        memcpy(snap, sbuf, (size_t)sa.count * ZC_RC_SW_EXPR_NODE_BYTES);
        int64_t vstk[4];
        ZcSwExprReport srep;
        assert(zc_sw_expr_eval_strahler(&sa, a4, vstk, 4u, &srep) == ZC_RC_ERR_OVERFLOW);
        assert(memcmp(sbuf, snap, (size_t)sa.count * ZC_RC_SW_EXPR_NODE_BYTES) == 0);
    }

    printf("  [PASS] Suite 6: Unified Schorr-Waite + Strahler In-Place Evaluator (4096-node spine in 24 B total aux RAM, 0 B bytecode, atomic unwind)\n");
}

int main(void) {
    printf("=== Brique 4 (Defunctionalization, Contification, Strahler/Ershov & Schorr-Waite) C11 Verification ===\n");
    suite_1_defunc_and_contification();
    suite_2_strahler_and_vm();
    suite_3_schorr_waite_relative_offsets();
    suite_4_live_brique124_integration();
    suite_5_adversarial_hardening();
    suite_6_unified_sw_strahler_inplace();
    printf("ALL 6 BRIQUE 4 C11 SUITES PASSED (0 heap, 0 C recursion, 0 OOM, O(log n) Strahler VM + In-Place SW-Strahler & O(1) Schorr-Waite verified).\n");
    return 0;
}
