/*
 * test_inplace_mutation.c - Brique 3 Comprehensive C11 Verification &
 *                           Live Brique 1 + Brique 2 + Brique 3 Integration Tests
 *
 * Tests:
 *   Suite 1: Fixed-Stack Packed Memory Array (PMA) — Order, Rebalance, Exact Potential
 *            Accounting (`work + 4*Phi(t_n) <= 4*Phi(t_0) + T*(L + 16*H^2)`) & Rejections
 *   Suite 2: McBride Formal Type Derivatives (dT) & Zero-Copy Flat-Array Huet Zipper
 *   Suite 3: FBIP Reuse Algebra, Adversarial Anti-Aliasing & Zero-Alloc Algorithms
 *            (`list_map`, `list_reverse`, unified Zipper+FBIP `tree_transform`, RB 3-node)
 *   Suite 4: Live Brique 1 (ZcRegionStack) + Brique 2 (Sized Height) + Brique 3 Integration
 *   Suite 5: Overflow, Null-Pointer, Empty-Input & Non-Power-of-Two Leaf Hardening
 */

#include <assert.h>
#include <stdalign.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

#include "zc_inplace_mutation.h"
#include "zc_region_dps.h"
#include "zc_aara_stack.h"

/* Deterministic xorshift64* PRNG (zero stdlib rand dependency) */
static uint64_t xorshift64(uint64_t *state) {
    uint64_t x = *state;
    x ^= x >> 12u;
    x ^= x << 25u;
    x ^= x >> 27u;
    *state = x;
    return x * 2685821657736338717ULL;
}

/* Reference sorted array helpers for exact oracle comparison */
static void ref_insert(int64_t *arr, uint32_t *len, int64_t key) {
    uint32_t pos = 0u;
    while (pos < *len && arr[pos] < key) pos++;
    for (uint32_t i = *len; i > pos; --i) arr[i] = arr[i - 1u];
    arr[pos] = key;
    (*len)++;
}

static bool ref_delete(int64_t *arr, uint32_t *len, int64_t key) {
    uint32_t pos = 0u;
    while (pos < *len && arr[pos] < key) pos++;
    if (pos >= *len || arr[pos] != key) return false;
    for (uint32_t i = pos; i + 1u < *len; ++i) arr[i] = arr[i + 1u];
    (*len)--;
    return true;
}

static void assert_pma_matches_ref(const ZcPma *pma, const int64_t *ref, uint32_t ref_len) {
    assert(zc_pma_verify_invariants(pma) == ZC_IM_OK);
    assert(pma->count == ref_len);
    uint32_t k = 0u;
    for (uint32_t i = 0u; i < pma->capacity; ++i) {
        if (zc_pma_slot_occ(pma, i) != 0u) {
            assert(k < ref_len);
            assert(zc_pma_slot_key(pma, i) == ref[k]);
            k++;
        }
    }
    assert(k == ref_len);
}

/* =========================================================================
 * Suite 1: Packed Memory Array (PMA) — Order, Potential & Adversarial Cases
 * ========================================================================= */

static void suite_1_pma(void) {
    /* 1a. Insert-from-empty up to full 3/4 capacity under 4 adversarial orders (H=4, L=16, M=256) */
    {
        _Alignas(16) uint8_t buf[256u * ZC_IM_PMA_SLOT_BYTES];
        int64_t ref[256];

        for (uint32_t mode = 0u; mode < 4u; ++mode) {
            ZcPma pma;
            assert(zc_pma_init(&pma, buf, sizeof(buf), 16u, 4u, false) == ZC_IM_OK);
            assert(pma.capacity == 256u && pma.max_count == 192u && pma.min_count == 128u);
            assert(zc_pma_potential_4x(&pma) == 0u);

            uint32_t ref_len = 0u;
            uint64_t rng = 0xCAFEBABE12345678ULL + (uint64_t)mode * 97ULL;

            for (uint32_t i = 0u; i < 192u; ++i) {
                int64_t key = 0;
                if (mode == 0u) {
                    key = (int64_t)i * 3;                    /* strictly ascending */
                } else if (mode == 1u) {
                    key = (int64_t)(1000u - i * 3u);         /* strictly descending */
                } else if (mode == 2u) {
                    key = (int64_t)(i < 16u ? (int64_t)i * 100 : (int64_t)(i % 16u)); /* leaf-0 hotspot */
                } else {
                    key = (int64_t)(xorshift64(&rng) % 500u) - 250; /* random with duplicates */
                }
                assert(zc_pma_insert(&pma, key, (int32_t)i) == ZC_IM_OK);
                ref_insert(ref, &ref_len, key);
                if ((i & 7u) == 7u || i == 191u) {
                    assert_pma_matches_ref(&pma, ref, ref_len);
                }
            }
            /* Verify capacity cap enforcement */
            assert(zc_pma_insert(&pma, 999999, 1) == ZC_IM_ERR_PMA_FULL);

            /* Verify exact lookups on every key in ref */
            for (uint32_t i = 0u; i < ref_len; ++i) {
                int32_t out_v = 0;
                assert(zc_pma_find(&pma, ref[i], &out_v) == ZC_IM_OK);
            }
            assert(zc_pma_find(&pma, 9999999, NULL) == ZC_IM_ERR_NOT_FOUND);

            /* Verify exact O(H^2) amortized bound (work + Psi_n <= Psi_0 + T*(L + 16*H^2)) */
            uint64_t psi_end = zc_pma_potential_4x(&pma);
            uint64_t budget = pma.op_count * (uint64_t)(pma.leaf_size + 16u * pma.height * pma.height);
            assert(pma.total_slot_ops + psi_end <= budget);
        }
    }

    /* 1b. Full dynamic [M/2, 3M/4] Insert + Delete regime (H=4, L=16, M=256) with exact potential check */
    {
        _Alignas(16) uint8_t buf[256u * ZC_IM_PMA_SLOT_BYTES];
        int64_t init_k[160];
        int32_t init_v[160];
        int64_t ref[256];
        uint32_t ref_len = 160u;
        for (uint32_t i = 0u; i < 160u; ++i) {
            init_k[i] = (int64_t)i * 10;
            init_v[i] = (int32_t)i;
            ref[i] = init_k[i];
        }
        ZcPma pma;
        assert(zc_pma_init(&pma, buf, sizeof(buf), 16u, 4u, true) == ZC_IM_OK);
        assert(zc_pma_bulk_load_sorted(&pma, init_k, init_v, 160u) == ZC_IM_OK);
        /* Freshly Bresenham-loaded PMA has EXACTLY ZERO potential! */
        assert(zc_pma_potential_4x(&pma) == 0u);
        assert_pma_matches_ref(&pma, ref, ref_len);

        uint64_t rng = 0xDEADBEEF00112233ULL;
        uint64_t step_cap = (uint64_t)(pma.leaf_size + 16u * pma.height * pma.height);
        for (uint32_t step = 0u; step < 1000u; ++step) {
            uint64_t w_before = pma.total_slot_ops;
            uint64_t p_before = zc_pma_potential_4x(&pma);
            bool do_ins = ((xorshift64(&rng) & 1u) == 0u);
            if (ref_len <= 128u) do_ins = true;
            if (ref_len >= 192u) do_ins = false;

            if (do_ins) {
                int64_t k = (int64_t)(xorshift64(&rng) % 2000u);
                assert(zc_pma_insert(&pma, k, (int32_t)step) == ZC_IM_OK);
                ref_insert(ref, &ref_len, k);
            } else {
                uint32_t victim = (uint32_t)(xorshift64(&rng) % ref_len);
                int64_t k = ref[victim];
                assert(zc_pma_delete(&pma, k) == ZC_IM_OK);
                assert(ref_delete(ref, &ref_len, k));
            }
            /* EXACT step-by-step Lean 4 amortized bound (ZERO +L fudge factor!): */
            uint64_t dw = pma.total_slot_ops - w_before;
            uint64_t p_after = zc_pma_potential_4x(&pma);
            assert(dw + p_after <= p_before + step_cap);
            if ((step & 15u) == 15u) {
                assert_pma_matches_ref(&pma, ref, ref_len);
            }
        }
        assert_pma_matches_ref(&pma, ref, ref_len);
        /* Exact Lean 4 telescoping theorem verified on 1000 dynamic insert+delete steps! */
        uint64_t psi_end = zc_pma_potential_4x(&pma);
        uint64_t budget = pma.op_count * (uint64_t)(pma.leaf_size + 16u * pma.height * pma.height);
        assert(pma.total_slot_ops + psi_end <= budget);
        assert(pma.rebalance_ops > 0u);
    }

    /* 1c. Larger PMA H=6, L=32, M=2048 (beats naive O(M) shift by > 3x amortized!) */
    {
        _Alignas(16) static uint8_t big_buf[2048u * ZC_IM_PMA_SLOT_BYTES];
        int64_t init_k[1200];
        int32_t init_v[1200];
        for (uint32_t i = 0u; i < 1200u; ++i) {
            init_k[i] = (int64_t)i * 4;
            init_v[i] = (int32_t)i;
        }
        ZcPma pma;
        assert(zc_pma_init(&pma, big_buf, sizeof(big_buf), 32u, 6u, true) == ZC_IM_OK);
        assert(zc_pma_bulk_load_sorted(&pma, init_k, init_v, 1200u) == ZC_IM_OK);
        assert(zc_pma_potential_4x(&pma) == 0u);

        /* Adversarial hotspot: 300 consecutive inserts all into the beginning of the array! */
        for (uint32_t i = 0u; i < 300u; ++i) {
            assert(zc_pma_insert(&pma, -(int64_t)(i + 1u), (int32_t)i) == ZC_IM_OK);
        }
        assert(zc_pma_verify_invariants(&pma) == ZC_IM_OK);
        assert(pma.count == 1500u);
        uint64_t psi_end = zc_pma_potential_4x(&pma);
        uint64_t bound = pma.op_count * (uint64_t)(32u + 16u * 6u * 6u);
        assert(pma.total_slot_ops + psi_end <= bound);
        /* Verify sublinear average slot work per op (strictly below M = 2048!) */
        assert(pma.total_slot_ops < pma.op_count * 608u);
    }

    /* 1d. Adversarial PMA parameter & boundary rejections */
    {
        _Alignas(16) uint8_t small_buf[128];
        ZcPma pma;
        assert(zc_pma_init(&pma, small_buf, sizeof(small_buf), 15u, 4u, false) == ZC_IM_ERR_INVALID_ARG); /* L < 4*H */
        assert(zc_pma_init(&pma, small_buf, sizeof(small_buf), 16u, 0u, false) == ZC_IM_ERR_INVALID_ARG); /* H = 0 */
        assert(zc_pma_init(&pma, small_buf, sizeof(small_buf), 16u, 17u, false) == ZC_IM_ERR_INVALID_ARG); /* H > 16 */
        assert(zc_pma_init(&pma, small_buf, sizeof(small_buf), 16u, 4u, false) == ZC_IM_ERR_BUFFER_TOO_SMALL);
        /* Unsorted bulk load rejection & underflow rejection */
        _Alignas(16) uint8_t ok_buf[256u * ZC_IM_PMA_SLOT_BYTES];
        assert(zc_pma_init(&pma, ok_buf, sizeof(ok_buf), 16u, 4u, true) == ZC_IM_OK);
        int64_t bad_k[128];
        int32_t bad_v[128];
        for (uint32_t i = 0u; i < 128u; ++i) { bad_k[i] = (int64_t)i; bad_v[i] = 0; }
        bad_k[50] = 0; /* breaks sortedness */
        assert(zc_pma_bulk_load_sorted(&pma, bad_k, bad_v, 128u) == ZC_IM_ERR_INVALID_ARG);
        bad_k[50] = 50;
        assert(zc_pma_bulk_load_sorted(&pma, bad_k, bad_v, 100u) == ZC_IM_ERR_PMA_UNDERFLOW);
        assert(zc_pma_bulk_load_sorted(&pma, bad_k, bad_v, 128u) == ZC_IM_OK);
        assert(zc_pma_delete(&pma, 0) == ZC_IM_ERR_PMA_UNDERFLOW);
    }

    printf("  [PASS] Suite 1: Fixed-Stack PMA (4 adversarial orders, 1000 dynamic ins/del, H=6 M=2048 hotspot, exact Lean potential verified)\n");
}

/* =========================================================================
 * Suite 2: McBride Type Derivatives (dT) & Fixed-Stack Zero-Copy Huet Zipper
 * ========================================================================= */

/* Iterative helper to build a balanced BST of `2^depth - 1` nodes (keys 1..N) in `ZcFbipSlab`. */
static uint32_t build_bst_in_slab(ZcFbipSlab *s, int64_t lo, int64_t hi) {
    if (lo > hi) return ZC_IM_NONE;
    int64_t mid = lo + (hi - lo) / 2;
    uint32_t l = build_bst_in_slab(s, lo, mid - 1);
    uint32_t r = build_bst_in_slab(s, mid + 1, hi);
    uint32_t idx = ZC_IM_NONE;
    assert(zc_fbip_alloc_cell(s, ZC_IM_CELL_BYTES, ZC_IM_TAG_CONS, mid, l, r, &idx) == ZC_IM_OK);
    return idx;
}

static void suite_2_derivatives_and_zippers(void) {
    /* 2a. McBride formal derivatives: F(X) = 1 + A*X^2 and G(X) = 1 + B*X^3 + Chain Rule */
    {
        ZcTyArena a;
        memset(&a, 0, sizeof(a));
        uint32_t n_one = zc_ty_add_node(&a, ZC_TY_ONE, 0u, 0u, 0u);
        uint32_t n_var = zc_ty_add_node(&a, ZC_TY_VAR, 0u, 0u, 0u);
        uint32_t n_A   = zc_ty_add_node(&a, ZC_TY_CONST, 16u, 0u, 0u);
        uint32_t n_x2  = zc_ty_add_node(&a, ZC_TY_MUL, 0u, n_var, n_var);
        uint32_t n_ax2 = zc_ty_add_node(&a, ZC_TY_MUL, 0u, n_A, n_x2);
        uint32_t n_F   = zc_ty_add_node(&a, ZC_TY_ADD, 0u, n_one, n_ax2); /* F(X) = 1 + 16 X^2 */

        /* G(X) = 2 + 5 * X^3 */
        uint32_t n_c2  = zc_ty_add_node(&a, ZC_TY_CONST, 2u, 0u, 0u);
        uint32_t n_c5  = zc_ty_add_node(&a, ZC_TY_CONST, 5u, 0u, 0u);
        uint32_t n_x3  = zc_ty_add_node(&a, ZC_TY_MUL, 0u, n_x2, n_var);
        uint32_t n_5x3 = zc_ty_add_node(&a, ZC_TY_MUL, 0u, n_c5, n_x3);
        uint32_t n_G   = zc_ty_add_node(&a, ZC_TY_ADD, 0u, n_c2, n_5x3);

        /* Composition H(X) = F(G(X)) = 1 + 16 * G(X)^2 */
        uint32_t n_g2  = zc_ty_add_node(&a, ZC_TY_MUL, 0u, n_G, n_G);
        uint32_t n_16g2 = zc_ty_add_node(&a, ZC_TY_MUL, 0u, n_A, n_g2);
        uint32_t n_comp = zc_ty_add_node(&a, ZC_TY_ADD, 0u, n_one, n_16g2);

        for (uint64_t x = 0u; x < 20u; ++x) {
            uint64_t fv = 0u, fd = 0u, gv = 0u, gd = 0u, fgv = 0u, fgd = 0u, cv = 0u, cd = 0u;
            assert(zc_ty_eval_and_deriv(&a, n_F, x, &fv, &fd) == ZC_IM_OK);
            assert(fv == 1u + 16u * x * x);
            assert(fd == 32u * x); /* 2 * A * x */

            assert(zc_ty_eval_and_deriv(&a, n_G, x, &gv, &gd) == ZC_IM_OK);
            assert(gv == 2u + 5u * x * x * x);
            assert(gd == 15u * x * x);

            /* Verify McBride Chain Rule: (F o G)'(x) == F'(G(x)) * G'(x) */
            assert(zc_ty_eval_and_deriv(&a, n_F, gv, &fgv, &fgd) == ZC_IM_OK);
            assert(zc_ty_eval_and_deriv(&a, n_comp, x, &cv, &cd) == ZC_IM_OK);
            assert(cv == fgv);
            assert(cd == fgd * gd);
        }
    }

    /* 2b. Zero-Copy Flat-Array Huet Zipper on 127-node BST (height = 7): nav, rotations & graft */
    {
        _Alignas(16) uint8_t slab_buf[160u * ZC_IM_CELL_BYTES];
        _Alignas(16) uint8_t trail_buf[7u * ZC_IM_CRUMB_BYTES];
        ZcFbipSlab slab;
        assert(zc_fbip_slab_init(&slab, slab_buf, sizeof(slab_buf), 160u) == ZC_IM_OK);

        uint32_t root = build_bst_in_slab(&slab, 1, 127);
        assert(slab.alloc_count == 127u && slab.live_count == 127u);

        ZcZipper z;
        assert(zc_zip_init(&z, &slab, trail_buf, sizeof(trail_buf), 7u, root) == ZC_IM_OK);
        assert(zc_slab_val(&slab, z.focus) == 64);

        /* Navigate down L -> R -> L -> R and verify exact round-trip go_up */
        uint32_t path_nodes[5];
        path_nodes[0] = z.focus;
        assert(zc_zip_go_left(&z) == ZC_IM_OK);  path_nodes[1] = z.focus; assert(zc_slab_val(&slab, z.focus) == 32);
        assert(zc_zip_go_right(&z) == ZC_IM_OK); path_nodes[2] = z.focus; assert(zc_slab_val(&slab, z.focus) == 48);
        assert(zc_zip_go_left(&z) == ZC_IM_OK);  path_nodes[3] = z.focus; assert(zc_slab_val(&slab, z.focus) == 40);
        assert(zc_zip_go_right(&z) == ZC_IM_OK); path_nodes[4] = z.focus; assert(zc_slab_val(&slab, z.focus) == 44);
        assert(z.depth == 4u);

        for (uint32_t d = 4u; d > 0u; --d) {
            assert(zc_zip_go_up(&z) == ZC_IM_OK);
            assert(z.focus == path_nodes[d - 1u]);
            assert(z.depth == d - 1u);
        }
        assert(zc_zip_go_up(&z) == ZC_IM_ERR_ZIPPER_BOUND);

        /* Local rotations at root AND at depth 2 — verify EXACT inorder 1..127 & 0 allocations! */
        uint64_t allocs_before = slab.alloc_count;
        uint32_t stk[32];
        int64_t in_vals[160];
        uint32_t in_len = 0u;

        assert(zc_zip_rotate_left(&z) == ZC_IM_OK);
        assert(zc_slab_val(&slab, z.root) == 96);
        assert(zc_slab_tree_inorder(&slab, z.root, stk, 32u, in_vals, 160u, &in_len) == ZC_IM_OK);
        assert(in_len == 127u);
        for (uint32_t i = 0u; i < 127u; ++i) assert(in_vals[i] == (int64_t)(i + 1u));

        /* Go left -> left and perform right rotation deep inside the tree */
        assert(zc_zip_go_left(&z) == ZC_IM_OK);
        assert(zc_zip_go_left(&z) == ZC_IM_OK);
        assert(zc_zip_rotate_right(&z) == ZC_IM_OK);
        zc_zip_to_root(&z);
        assert(zc_slab_tree_inorder(&slab, z.root, stk, 32u, in_vals, 160u, &in_len) == ZC_IM_OK);
        assert(in_len == 127u);
        for (uint32_t i = 0u; i < 127u; ++i) assert(in_vals[i] == (int64_t)(i + 1u));
        assert(slab.alloc_count == allocs_before); /* ZERO allocations during all rotations! */

        /* Depth overflow guard: max_depth = 2 rejects 3rd descent cleanly */
        ZcZipper z_shallow;
        assert(zc_zip_init(&z_shallow, &slab, trail_buf, sizeof(trail_buf), 2u, z.root) == ZC_IM_OK);
        assert(zc_zip_go_left(&z_shallow) == ZC_IM_OK);
        assert(zc_zip_go_left(&z_shallow) == ZC_IM_OK);
        assert(zc_zip_go_left(&z_shallow) == ZC_IM_ERR_ZIPPER_DEPTH);

        /* Shared node anti-aliasing guard: rotation rejected when rc == 2 */
        assert(zc_fbip_inc_rc(&slab, z.root) == ZC_IM_OK);
        assert(zc_zip_rotate_right(&z) == ZC_IM_ERR_SHARED_ALIAS);
    }

    printf("  [PASS] Suite 2: McBride Derivatives (chain rule x20) & Flat-Array Huet Zipper (127-node nav, deep rotations, 0 alloc, depth/alias guards)\n");
}

/* =========================================================================
 * Suite 3: FBIP Reuse Algebra, Anti-Aliasing & Zero-Allocation Algorithms
 * ========================================================================= */

static int64_t map_affine(int64_t x, void *ctx) {
    const int64_t *params = (const int64_t *)ctx;
    return params[0] * x + params[1];
}

static void suite_3_fbip_algebra_and_algorithms(void) {
    /* 3a. Core FBIP reuse primitives & all 4 adversarial rejections */
    {
        _Alignas(16) uint8_t buf[8u * ZC_IM_CELL_BYTES];
        ZcFbipSlab s;
        assert(zc_fbip_slab_init(&s, buf, sizeof(buf), 8u) == ZC_IM_OK);

        uint32_t c0 = 0u, c1 = 0u, c2 = 0u;
        assert(zc_fbip_alloc_cell(&s, 24u, ZC_IM_TAG_CONS, 100, ZC_IM_NONE, ZC_IM_NONE, &c0) == ZC_IM_OK);
        assert(zc_fbip_alloc_cell(&s, 24u, ZC_IM_TAG_CONS, 200, ZC_IM_NONE, ZC_IM_NONE, &c1) == ZC_IM_OK);
        assert(zc_fbip_alloc_cell(&s, 16u, ZC_IM_TAG_CONS, 300, ZC_IM_NONE, ZC_IM_NONE, &c2) == ZC_IM_OK);
        assert(s.alloc_count == 3u && s.live_count == 3u && s.reuse_count == 0u);

        /* Shared cell rejection (rc == 2) */
        assert(zc_fbip_inc_rc(&s, c0) == ZC_IM_OK);
        ZcReuseTok tok;
        assert(zc_fbip_try_drop_reuse(&s, c0, &tok) == ZC_IM_ERR_SHARED_ALIAS);
        assert(!tok.valid);
        assert(zc_slab_rc(&s, c0) == 1u); /* decremented safely! */
        assert(zc_slab_val(&s, c0) == 100);

        /* Now c0 is unique (rc == 1) -> dropReuse succeeds! */
        assert(zc_fbip_try_drop_reuse(&s, c0, &tok) == ZC_IM_OK);
        assert(tok.valid && tok.addr == c0 && tok.tok_size == 24u);
        assert(s.live_count == 2u);

        /* Already-free cell rejection (rc == 0) */
        ZcReuseTok tok_bad;
        assert(zc_fbip_try_drop_reuse(&s, c0, &tok_bad) == ZC_IM_ERR_NOT_LIVE);

        /* Size-mismatch rejection (req_size = 16 != tok_size = 24) */
        assert(zc_fbip_reuse_overwrite(&s, &tok, 16u, ZC_IM_TAG_CONS, 999, ZC_IM_NONE, ZC_IM_NONE) == ZC_IM_ERR_SIZE_MISMATCH);
        assert(tok.valid); /* token still unspent on failed size check */

        /* Valid overwrite -> 0 allocs, +1 reuse, live_count restored to 3, c1/c2 untouched! */
        assert(zc_fbip_reuse_overwrite(&s, &tok, 24u, ZC_IM_TAG_RED, 777, c1, c2) == ZC_IM_OK);
        assert(!tok.valid);
        assert(s.alloc_count == 3u && s.reuse_count == 1u && s.live_count == 3u);
        assert(zc_slab_val(&s, c0) == 777 && zc_slab_tag(&s, c0) == ZC_IM_TAG_RED);
        assert(zc_slab_val(&s, c1) == 200 && zc_slab_val(&s, c2) == 300);

        /* Double-reuse rejection of spent linear token! */
        assert(zc_fbip_reuse_overwrite(&s, &tok, 24u, ZC_IM_TAG_BLACK, 888, ZC_IM_NONE, ZC_IM_NONE) == ZC_IM_ERR_DOUBLE_REUSE);
        assert(zc_slab_val(&s, c0) == 777); /* untouched! */
    }

    /* 3b. Certified zero-allocation FBIP list_map & list_reverse on 200 elements + canary isolation */
    {
        _Alignas(16) uint8_t buf[204u * ZC_IM_CELL_BYTES];
        ZcFbipSlab s;
        assert(zc_fbip_slab_init(&s, buf, sizeof(buf), 204u) == ZC_IM_OK);

        /* Allocate 2 disjoint canary cells before & after list */
        uint32_t can_a = 0u, can_b = 0u;
        assert(zc_fbip_alloc_cell(&s, 24u, ZC_IM_TAG_BLACK, 0x11223344LL, ZC_IM_NONE, ZC_IM_NONE, &can_a) == ZC_IM_OK);

        uint32_t head = ZC_IM_NONE;
        for (int64_t i = 199; i >= 0; --i) {
            uint32_t idx = 0u;
            assert(zc_fbip_alloc_cell(&s, 24u, ZC_IM_TAG_CONS, i, head, ZC_IM_NONE, &idx) == ZC_IM_OK);
            head = idx;
        }
        assert(zc_fbip_alloc_cell(&s, 24u, ZC_IM_TAG_BLACK, 0x55667788LL, ZC_IM_NONE, ZC_IM_NONE, &can_b) == ZC_IM_OK);
        assert(s.alloc_count == 202u && s.reuse_count == 0u);

        int64_t params[2] = { 3, -7 };
        assert(zc_fbip_list_map(&s, head, 24u, map_affine, params) == ZC_IM_OK);
        assert(s.alloc_count == 202u); /* ZERO new allocations! */
        assert(s.reuse_count == 200u); /* 200 in-place reuses! */

        uint32_t rev_head = ZC_IM_NONE;
        assert(zc_fbip_list_reverse(&s, head, 24u, &rev_head) == ZC_IM_OK);
        assert(s.alloc_count == 202u); /* ZERO new allocations! */
        assert(s.reuse_count == 400u); /* +200 in-place reuses! */

        /* Verify exact reversed mapped values: [3*199-7, ..., 3*0-7] */
        uint32_t cur = rev_head;
        for (int64_t i = 199; i >= 0; --i) {
            assert(cur != ZC_IM_NONE);
            assert(zc_slab_val(&s, cur) == 3 * i - 7);
            cur = zc_slab_left(&s, cur);
        }
        assert(cur == ZC_IM_NONE);
        /* Verify disjoint canary cells untouched byte-for-byte */
        assert(zc_slab_val(&s, can_a) == 0x11223344LL && zc_slab_val(&s, can_b) == 0x55667788LL);
    }

    /* 3c. Unified Zipper + FBIP in-place tree map & mirror on 511-node balanced tree (H = 9) */
    {
        _Alignas(16) uint8_t slab_buf[511u * ZC_IM_CELL_BYTES];
        _Alignas(16) uint8_t trail_buf[10u * ZC_IM_CRUMB_BYTES];
        ZcFbipSlab s;
        assert(zc_fbip_slab_init(&s, slab_buf, sizeof(slab_buf), 511u) == ZC_IM_OK);
        uint32_t root = build_bst_in_slab(&s, 1, 511);
        assert(s.alloc_count == 511u && s.bump == 511u); /* slab is 100% FULL — ZERO spare cells! */

        /* Run FBIP map (2*x + 1) + mirror on a 100%-full slab -> proves ZERO allocation! */
        int64_t params[2] = { 2, 1 };
        assert(zc_fbip_tree_transform_zipper(&s, root, 24u, trail_buf, sizeof(trail_buf), 10u,
                                             map_affine, params, true) == ZC_IM_OK);
        assert(s.alloc_count == 511u);
        assert(s.reuse_count == 511u);
        assert(s.live_count == 511u);

        uint32_t stk[32];
        int64_t vals[511];
        uint32_t len = 0u;
        assert(zc_slab_tree_inorder(&s, root, stk, 32u, vals, 511u, &len) == ZC_IM_OK);
        assert(len == 511u);
        for (uint32_t i = 0u; i < 511u; ++i) {
            int64_t orig = (int64_t)(511u - i); /* reversed by mirror! */
            assert(vals[i] == 2 * orig + 1);
        }

        /* Mirror back (fn = NULL) -> restores ascending order, still 0 allocs! */
        assert(zc_fbip_tree_transform_zipper(&s, root, 24u, trail_buf, sizeof(trail_buf), 10u,
                                             NULL, NULL, true) == ZC_IM_OK);
        assert(s.alloc_count == 511u && s.reuse_count == 1022u);
        assert(zc_slab_tree_inorder(&s, root, stk, 32u, vals, 511u, &len) == ZC_IM_OK);
        for (uint32_t i = 0u; i < 511u; ++i) {
            assert(vals[i] == 2 * (int64_t)(i + 1u) + 1);
        }
    }

    /* 3d. FBIP 3-Node Red-Black Balance reusing exact 3 consumed cells (0 allocs, +3 reuses) */
    {
        _Alignas(16) uint8_t buf[7u * ZC_IM_CELL_BYTES];
        ZcFbipSlab s;
        assert(zc_fbip_slab_init(&s, buf, sizeof(buf), 7u) == ZC_IM_OK);
        uint32_t t1 = 0u, t2 = 0u, t3 = 0u, t4 = 0u, na = 0u, nb = 0u, nc = 0u;
        assert(zc_fbip_alloc_cell(&s, 24u, ZC_IM_TAG_BLACK, 1, ZC_IM_NONE, ZC_IM_NONE, &t1) == ZC_IM_OK);
        assert(zc_fbip_alloc_cell(&s, 24u, ZC_IM_TAG_BLACK, 3, ZC_IM_NONE, ZC_IM_NONE, &t2) == ZC_IM_OK);
        assert(zc_fbip_alloc_cell(&s, 24u, ZC_IM_TAG_BLACK, 5, ZC_IM_NONE, ZC_IM_NONE, &t3) == ZC_IM_OK);
        assert(zc_fbip_alloc_cell(&s, 24u, ZC_IM_TAG_BLACK, 7, ZC_IM_NONE, ZC_IM_NONE, &t4) == ZC_IM_OK);
        /* Unbalanced LL Red-Red violation: Black(6, Red(4, Red(2, t1, t2), t3), t4) */
        assert(zc_fbip_alloc_cell(&s, 24u, ZC_IM_TAG_RED,   2, t1, t2, &na) == ZC_IM_OK);
        assert(zc_fbip_alloc_cell(&s, 24u, ZC_IM_TAG_RED,   4, na, t3, &nb) == ZC_IM_OK);
        assert(zc_fbip_alloc_cell(&s, 24u, ZC_IM_TAG_BLACK, 6, nb, t4, &nc) == ZC_IM_OK);
        assert(s.bump == 7u); /* 100% full slab! */

        uint32_t bal_root = ZC_IM_NONE;
        assert(zc_fbip_rb_balance_3nodes(&s, 24u, na, nb, nc, 2, 4, 6, t1, t2, t3, t4, &bal_root) == ZC_IM_OK);
        assert(bal_root == nc);
        assert(s.alloc_count == 7u && s.reuse_count == 3u && s.live_count == 7u);
        assert(zc_slab_tag(&s, nc) == ZC_IM_TAG_RED   && zc_slab_val(&s, nc) == 4);
        assert(zc_slab_tag(&s, na) == ZC_IM_TAG_BLACK && zc_slab_val(&s, na) == 2);
        assert(zc_slab_tag(&s, nb) == ZC_IM_TAG_BLACK && zc_slab_val(&s, nb) == 6);

        uint32_t stk[16];
        int64_t vals[7];
        uint32_t len = 0u;
        assert(zc_slab_tree_inorder(&s, bal_root, stk, 16u, vals, 7u, &len) == ZC_IM_OK);
        assert(len == 7u);
        for (uint32_t i = 0u; i < 7u; ++i) assert(vals[i] == (int64_t)(i + 1u));
    }

    printf("  [PASS] Suite 3: FBIP Reuse Algebra (4 adversarial rejections, 200-el map/rev, 511-node full-slab Zipper+FBIP, RB 3-node balance, 0 alloc)\n");
}

/* =========================================================================
 * Suite 4: Live Brique 1 + Brique 2 + Brique 3 Fixed-Stack Integration
 * ========================================================================= */

static void suite_4_live_brique123_integration(void) {
    /* Brique 2 certifies height <= 9 for N = 511 balanced tree */
    uint32_t tree_h = zc_aara_log2_floor(511u) + 1u;
    uint64_t b2_hwm = 0u, b2_net = 0u;
    assert(zc_aara_balanced_tree_budget(511u, 24u, 16u, &b2_hwm, &b2_net) == ZC_AARA_OK);
    assert(tree_h == 9u && b2_hwm == 8392u && b2_net == 8176u);

    /* Compute exact Brique 3 combined fixed-stack reservation:
     * PMA(L=16, H=4 -> 256 slots * 16B = 4096 B)
     * + Zipper trail (tree_h + 1 = 10 crumbs * 8B = 80 B)
     * + FBIP slab (511 nodes * 24B = 12264 B)
     * = 16440 B exact! */
    uint64_t total_b = 0u;
    assert(zc_brique3_total_stack_bytes(16u, 4u, tree_h + 1u, 511u, &total_b) == ZC_IM_OK);
    assert(total_b == 4096u + 80u + 12264u);

    _Alignas(16) uint8_t backing[16440];
    ZcRegionStack rs;
    assert(zc_rstack_init(&rs, backing, (uint32_t)total_b) == ZC_RD_OK);

    /* Push 3 real LIFO Brique 1 region frames: PMA, FBIP Slab, and Scoped Zipper Trail */
    uint32_t r_pma = 0u, r_slab = 0u, r_zip = 0u;
    assert(zc_rstack_push(&rs, 4096u, &r_pma) == ZC_RD_OK);
    assert(zc_rstack_push(&rs, 12264u, &r_slab) == ZC_RD_OK);
    assert(zc_rstack_push(&rs, 80u, &r_zip) == ZC_RD_OK);
    assert(rs.peak_reserved_bytes == (uint32_t)total_b);

    uint8_t *pma_slice  = rs.buf + rs.frames[r_pma].base_off;
    uint8_t *slab_slice = rs.buf + rs.frames[r_slab].base_off;
    uint8_t *zip_slice  = rs.buf + rs.frames[r_zip].base_off;

    /* Initialize and run all 3 Brique 3 engines live inside the single Brique 1 stack! */
    ZcPma pma;
    assert(zc_pma_init(&pma, pma_slice, 4096u, 16u, 4u, false) == ZC_IM_OK);
    for (int64_t i = 0; i < 180; ++i) {
        assert(zc_pma_insert(&pma, (i * 37) % 500, (int32_t)i) == ZC_IM_OK);
    }
    assert(zc_pma_verify_invariants(&pma) == ZC_IM_OK);

    ZcFbipSlab slab;
    assert(zc_fbip_slab_init(&slab, slab_slice, 12264u, 511u) == ZC_IM_OK);
    uint32_t root = build_bst_in_slab(&slab, 1, 511);

    /* Run Zipper rotation + unified Zipper/FBIP in-place mirror on the 100%-full slab */
    ZcZipper z;
    assert(zc_zip_init(&z, &slab, zip_slice, 80u, 10u, root) == ZC_IM_OK);
    assert(zc_zip_rotate_left(&z) == ZC_IM_OK);
    assert(zc_zip_rotate_right(&z) == ZC_IM_OK);
    assert(z.root == root);
    assert(zc_fbip_tree_transform_zipper(&slab, root, 24u, zip_slice, 80u, 10u,
                                         NULL, NULL, true) == ZC_IM_OK);
    assert(slab.alloc_count == 511u && slab.reuse_count == 511u);

    /* Pop all LIFO frames in O(1) — zero leaks! */
    assert(zc_rstack_pop(&rs, r_zip) == ZC_RD_OK);
    assert(zc_rstack_pop(&rs, r_slab) == ZC_RD_OK);
    assert(zc_rstack_pop(&rs, r_pma) == ZC_RD_OK);
    assert(rs.depth == 0u && rs.reserved_bytes == 0u);

    /* Sharpness check: reserving `total_b - 8` bytes triggers deterministic Brique 1 OOM! */
    ZcRegionStack rs_tight;
    assert(zc_rstack_init(&rs_tight, backing, (uint32_t)(total_b - 8u)) == ZC_RD_OK);
    assert(zc_rstack_push(&rs_tight, 4096u, &r_pma) == ZC_RD_OK);
    assert(zc_rstack_push(&rs_tight, 12264u, &r_slab) == ZC_RD_OK);
    assert(zc_rstack_push(&rs_tight, 80u, &r_zip) == ZC_RD_ERR_OOM);

    printf("  [PASS] Suite 4: Live Brique 1 + Brique 2 + Brique 3 Fixed-Stack Integration (16440 B exact, 0 OOM, sharpness verified at -8 B)\n");
}

/* =========================================================================
 * Suite 5: Overflow, Null-Pointer, Empty-Input & Non-Power-of-Two Hardening
 * ========================================================================= */

static void suite_5_hardening(void) {
    /* 5a. NULL & overflow guards */
    uint64_t out = 0u;
    assert(zc_pma_required_bytes(16u, 4u, NULL) == ZC_IM_ERR_INVALID_ARG);
    assert(zc_pma_required_bytes(UINT32_MAX, 4u, &out) == ZC_IM_ERR_OVERFLOW);
    assert(zc_brique3_total_stack_bytes(16u, 4u, UINT32_MAX, UINT32_MAX, NULL) == ZC_IM_ERR_INVALID_ARG);
    assert(zc_brique3_total_stack_bytes(UINT32_MAX, 4u, 10u, 10u, &out) == ZC_IM_ERR_OVERFLOW);

    ZcTyArena a;
    memset(&a, 0, sizeof(a));
    uint32_t v = zc_ty_add_node(&a, ZC_TY_VAR, 0u, 0u, 0u);
    uint32_t sq = zc_ty_add_node(&a, ZC_TY_MUL, 0u, v, v);
    uint64_t fv = 0u, fd = 0u;
    assert(zc_ty_eval_and_deriv(&a, sq, UINT64_MAX, &fv, &fd) == ZC_IM_ERR_OVERFLOW);

    /* 5b. Empty list / empty tree no-op safety */
    _Alignas(16) uint8_t sbuf[4u * ZC_IM_CELL_BYTES];
    _Alignas(16) uint8_t tbuf[4u * ZC_IM_CRUMB_BYTES];
    ZcFbipSlab s;
    assert(zc_fbip_slab_init(&s, sbuf, sizeof(sbuf), 4u) == ZC_IM_OK);
    uint32_t nh = 0u;
    int64_t params[2] = { 1, 1 };
    assert(zc_fbip_list_map(&s, ZC_IM_NONE, 24u, map_affine, params) == ZC_IM_OK);
    assert(zc_fbip_list_reverse(&s, ZC_IM_NONE, 24u, &nh) == ZC_IM_OK && nh == ZC_IM_NONE);
    assert(zc_fbip_tree_transform_zipper(&s, ZC_IM_NONE, 24u, tbuf, sizeof(tbuf), 4u, map_affine, params, true) == ZC_IM_OK);
    assert(s.alloc_count == 0u && s.reuse_count == 0u);

    /* 5c. Non-power-of-two leaf_size PMA (H=3, L=12, M=96 and H=4, L=20, M=320) */
    {
        _Alignas(16) uint8_t pbuf[320u * ZC_IM_PMA_SLOT_BYTES];
        ZcPma pma;
        assert(zc_pma_init(&pma, pbuf, sizeof(pbuf), 20u, 4u, false) == ZC_IM_OK);
        assert(pma.capacity == 320u && pma.max_count == 240u);
        for (int64_t i = 0; i < 240; ++i) {
            assert(zc_pma_insert(&pma, 1000 - i * 3, (int32_t)i) == ZC_IM_OK);
        }
        assert(zc_pma_verify_invariants(&pma) == ZC_IM_OK);
        uint64_t psi_end = zc_pma_potential_4x(&pma);
        uint64_t bound = pma.op_count * (uint64_t)(20u + 16u * 4u * 4u);
        assert(pma.total_slot_ops + psi_end <= bound);
    }

    printf("  [PASS] Suite 5: Overflow, Null-Pointer, Empty-Input & Non-Power-of-Two Leaf PMA Hardening\n");
}

/* =========================================================================
 * Suite 6: Adversarial Regression, Atomicity, Skewed Spine & Cycle Guards
 * ========================================================================= */

static void suite_6_adversarial_regressions(void) {
    /* 6a. PMA H=1 L=4 enforce_lower=true insert-from-empty crossing min_count +
     *     exact count == min_count with full leaf 0 + sparse siblings + delete to 0 */
    {
        _Alignas(16) uint8_t pbuf[8u * ZC_IM_PMA_SLOT_BYTES];
        ZcPma pma;
        assert(zc_pma_init(&pma, pbuf, sizeof(pbuf), 4u, 1u, true) == ZC_IM_OK);
        for (int64_t i = 0; i < 4; ++i) {
            assert(zc_pma_insert(&pma, i * 10, (int32_t)i) == ZC_IM_OK);
        }
        assert(pma.count == 4u);
        assert(zc_pma_verify_invariants(&pma) == ZC_IM_OK);
        assert(zc_pma_potential_4x(&pma) == 0u);
        assert(zc_pma_insert(&pma, -5, 99) == ZC_IM_OK);
        assert(zc_pma_verify_invariants(&pma) == ZC_IM_OK);
        assert(zc_pma_delete(&pma, -5) == ZC_IM_OK);
        assert(zc_pma_verify_invariants(&pma) == ZC_IM_OK);
        assert(zc_pma_delete(&pma, 0) == ZC_IM_ERR_PMA_UNDERFLOW);
    }

    /* Adversarial exact min_count + full leaf 0 + sparse siblings (H=4, L=17 non-pow2!) */
    {
        const uint32_t H = 4u, L = 17u, M = L << H;
        _Alignas(16) uint8_t pbuf[272u * ZC_IM_PMA_SLOT_BYTES];
        int64_t ref[272];
        ZcPma pma;
        assert(zc_pma_init(&pma, pbuf, sizeof(pbuf), L, H, true) == ZC_IM_OK);
        uint32_t num_leaves = 1u << H;
        uint32_t counts[16];
        counts[0] = L; /* leaf 0 completely FULL! */
        uint32_t min_lf = (L + 3u) / 4u; /* ceil(17/4) = 5 */
        uint32_t sum = L;
        for (uint32_t lf = 1u; lf < num_leaves; ++lf) {
            counts[lf] = min_lf;
            sum += min_lf;
        }
        uint32_t idx_l = 1u;
        while (sum < pma.min_count) {
            if (counts[idx_l] < L) { counts[idx_l]++; sum++; }
            idx_l = 1u + (idx_l % (num_leaves - 1u));
        }
        uint32_t ref_len = 0u;
        int64_t key = 0;
        for (uint32_t lf = 0u; lf < num_leaves; ++lf) {
            for (uint32_t j = 0u; j < counts[lf]; ++j) {
                zc_pma_slot_write(&pma, lf * L + j, key, (int32_t)ref_len);
                ref[ref_len++] = key;
                key += 10;
            }
        }
        pma.count = pma.min_count;
        assert(pma.count == M / 2u);
        assert(zc_pma_verify_invariants(&pma) == ZC_IM_OK);

        uint64_t w0 = pma.total_slot_ops;
        uint64_t p0 = zc_pma_potential_4x(&pma);
        /* Insert directly into FULL leaf 0 at exact min_count! */
        assert(zc_pma_insert(&pma, -100, 1) == ZC_IM_OK);
        ref_insert(ref, &ref_len, -100);
        uint64_t dw = pma.total_slot_ops - w0;
        uint64_t p1 = zc_pma_potential_4x(&pma);
        assert(dw + p1 <= p0 + (uint64_t)(L + 16u * H * H));
        assert_pma_matches_ref(&pma, ref, ref_len);
    }

    /* Duplicate keys at leaf_lo boundaries + repeated deletes down to count == 0 */
    {
        _Alignas(16) uint8_t pbuf[256u * ZC_IM_PMA_SLOT_BYTES];
        int64_t ref[256];
        uint32_t ref_len = 0u;
        ZcPma pma;
        assert(zc_pma_init(&pma, pbuf, sizeof(pbuf), 16u, 4u, false) == ZC_IM_OK);
        for (uint32_t i = 0u; i < 192u; ++i) {
            int64_t k = (int64_t)(i % 6u) * 10; /* heavy duplicates spanning full leaves */
            assert(zc_pma_insert(&pma, k, (int32_t)i) == ZC_IM_OK);
            ref_insert(ref, &ref_len, k);
        }
        assert_pma_matches_ref(&pma, ref, ref_len);
        while (ref_len > 0u) {
            int64_t k = ref[ref_len / 2u];
            assert(zc_pma_delete(&pma, k) == ZC_IM_OK);
            assert(ref_delete(ref, &ref_len, k));
        }
        assert(pma.count == 0u);
        assert(zc_pma_verify_invariants(&pma) == ZC_IM_OK);
        assert(zc_pma_delete(&pma, 0) == ZC_IM_ERR_NOT_FOUND);
    }

    /* 6b. Atomic Zipper rotations at depth > 0 with shared parent + replace_focus + rotate */
    {
        _Alignas(16) uint8_t sbuf[8u * ZC_IM_CELL_BYTES];
        _Alignas(16) uint8_t tbuf[8u * ZC_IM_CRUMB_BYTES];
        ZcFbipSlab s;
        assert(zc_fbip_slab_init(&s, sbuf, sizeof(sbuf), 8u) == ZC_IM_OK);
        uint32_t n1 = 0u, n2 = 0u, n3 = 0u, n4 = 0u;
        assert(zc_fbip_alloc_cell(&s, 24u, 1u, 30, ZC_IM_NONE, ZC_IM_NONE, &n3) == ZC_IM_OK);
        assert(zc_fbip_alloc_cell(&s, 24u, 1u, 15, ZC_IM_NONE, ZC_IM_NONE, &n1) == ZC_IM_OK);
        assert(zc_fbip_alloc_cell(&s, 24u, 1u, 20, n1, n3, &n2) == ZC_IM_OK);
        assert(zc_fbip_alloc_cell(&s, 24u, 1u, 10, ZC_IM_NONE, n2, &n4) == ZC_IM_OK);
        /* Share parent n4 (rc = 2): both rotate_left and rotate_right at depth 1 MUST be atomic! */
        assert(zc_fbip_inc_rc(&s, n4) == ZC_IM_OK);

        ZcZipper z;
        assert(zc_zip_init(&z, &s, tbuf, sizeof(tbuf), 8u, n4) == ZC_IM_OK);
        assert(zc_zip_go_right(&z) == ZC_IM_OK);
        assert(z.focus == n2 && z.depth == 1u);

        assert(zc_zip_rotate_left(&z) == ZC_IM_ERR_SHARED_ALIAS);
        assert(zc_slab_right(&s, n2) == n3 && zc_slab_left(&s, n3) == ZC_IM_NONE);
        assert(zc_zip_rotate_right(&z) == ZC_IM_ERR_SHARED_ALIAS);
        assert(zc_slab_left(&s, n2) == n1 && zc_slab_right(&s, n1) == ZC_IM_NONE);
        assert(z.focus == n2);

        /* Drop extra ref on n4 (back to rc = 1), replace focus with fresh subtree, then rotate! */
        ZcReuseTok dummy;
        assert(zc_fbip_try_drop_reuse(&s, n4, &dummy) == ZC_IM_ERR_SHARED_ALIAS);
        assert(zc_slab_rc(&s, n4) == 1u);
        uint32_t n5 = 0u, n6 = 0u;
        assert(zc_fbip_alloc_cell(&s, 24u, 1u, 50, ZC_IM_NONE, ZC_IM_NONE, &n6) == ZC_IM_OK);
        assert(zc_fbip_alloc_cell(&s, 24u, 1u, 40, ZC_IM_NONE, n6, &n5) == ZC_IM_OK);
        assert(zc_zip_replace_focus(&z, n5) == ZC_IM_OK);
        assert(zc_zip_rotate_left(&z) == ZC_IM_OK);
        assert(z.focus == n6 && zc_slab_right(&s, n4) == n6 && zc_slab_left(&s, n6) == n5);
        uint32_t stk[8];
        int64_t vals[8];
        uint32_t len = 0u;
        assert(zc_slab_tree_inorder(&s, z.root, stk, 8u, vals, 8u, &len) == ZC_IM_OK);
        assert(len == 3u && vals[0] == 10 && vals[1] == 40 && vals[2] == 50);
    }

    /* 6c. Atomic zc_fbip_rb_balance_3nodes & non-leaking size-mismatch rejections */
    {
        _Alignas(16) uint8_t sbuf[8u * ZC_IM_CELL_BYTES];
        _Alignas(16) uint8_t tbuf[8u * ZC_IM_CRUMB_BYTES];
        ZcFbipSlab s;
        assert(zc_fbip_slab_init(&s, sbuf, sizeof(sbuf), 8u) == ZC_IM_OK);
        uint32_t a = 0u, b = 0u, c = 0u, bad_sz = 0u;
        assert(zc_fbip_alloc_cell(&s, 24u, ZC_IM_TAG_RED, 1, ZC_IM_NONE, ZC_IM_NONE, &a) == ZC_IM_OK);
        assert(zc_fbip_alloc_cell(&s, 24u, ZC_IM_TAG_RED, 2, ZC_IM_NONE, ZC_IM_NONE, &b) == ZC_IM_OK);
        assert(zc_fbip_alloc_cell(&s, 24u, ZC_IM_TAG_BLACK, 3, ZC_IM_NONE, ZC_IM_NONE, &c) == ZC_IM_OK);
        assert(zc_fbip_alloc_cell(&s, 16u, ZC_IM_TAG_BLACK, 4, ZC_IM_NONE, ZC_IM_NONE, &bad_sz) == ZC_IM_OK);
        assert(zc_fbip_inc_rc(&s, b) == ZC_IM_OK); /* b shared (rc = 2) */

        uint32_t out_r = ZC_IM_NONE;
        uint32_t live0 = s.live_count;
        assert(zc_fbip_rb_balance_3nodes(&s, 24u, a, b, c, 10, 20, 30,
            ZC_IM_NONE, ZC_IM_NONE, ZC_IM_NONE, ZC_IM_NONE, &out_r) == ZC_IM_ERR_SHARED_ALIAS);
        /* 100% atomic: a, b, c untouched, live_count unchanged! */
        assert(zc_slab_rc(&s, a) == 1u && zc_slab_rc(&s, b) == 2u && zc_slab_rc(&s, c) == 1u);
        assert(zc_slab_val(&s, a) == 1 && zc_slab_val(&s, b) == 2 && zc_slab_val(&s, c) == 3);
        assert(s.live_count == live0);

        /* Size mismatch on 3rd cell `bad_sz`: 100% atomic, a & c untouched! */
        assert(zc_fbip_rb_balance_3nodes(&s, 24u, a, c, bad_sz, 10, 20, 30,
            ZC_IM_NONE, ZC_IM_NONE, ZC_IM_NONE, ZC_IM_NONE, &out_r) == ZC_IM_ERR_SIZE_MISMATCH);
        assert(zc_slab_rc(&s, a) == 1u && zc_slab_rc(&s, c) == 1u && zc_slab_rc(&s, bad_sz) == 1u);
        assert(zc_slab_val(&s, a) == 1 && zc_slab_val(&s, c) == 3 && zc_slab_val(&s, bad_sz) == 4);
        assert(s.live_count == live0);

        /* Non-leaking size-mismatch rejections on list_map, list_reverse & tree_transform_zipper */
        int64_t params[2] = { 2, 1 };
        uint32_t rev_h = ZC_IM_NONE;
        assert(zc_fbip_list_map(&s, bad_sz, 24u, map_affine, params) == ZC_IM_ERR_SIZE_MISMATCH);
        assert(zc_slab_rc(&s, bad_sz) == 1u && s.live_count == live0);
        assert(zc_fbip_list_reverse(&s, bad_sz, 24u, &rev_h) == ZC_IM_ERR_SIZE_MISMATCH);
        assert(zc_slab_rc(&s, bad_sz) == 1u && s.live_count == live0);
        assert(zc_fbip_tree_transform_zipper(&s, bad_sz, 24u, tbuf, sizeof(tbuf), 4u,
                                             map_affine, params, false) == ZC_IM_ERR_SIZE_MISMATCH);
        assert(zc_slab_rc(&s, bad_sz) == 1u && s.live_count == live0);

        /* Regression for NULL-deref UB: max_depth = 0, trail_buf = NULL, trail_bytes = 8! */
        assert(zc_fbip_tree_transform_zipper(&s, a, 24u, NULL, 8u, 0u,
                                             map_affine, params, true) == ZC_IM_ERR_ZIPPER_DEPTH);
        assert(zc_slab_rc(&s, a) == 1u && zc_slab_val(&s, a) == 1);
    }

    /* 6d. 100-node maximally skewed spine in C11 on a 100%-full slab (exact max_depth enforcement!) */
    {
        _Alignas(16) uint8_t sbuf[100u * ZC_IM_CELL_BYTES];
        _Alignas(16) uint8_t tbuf[100u * ZC_IM_CRUMB_BYTES];
        ZcFbipSlab s;
        assert(zc_fbip_slab_init(&s, sbuf, sizeof(sbuf), 100u) == ZC_IM_OK);
        uint32_t root = ZC_IM_NONE;
        for (int64_t i = 100; i >= 1; --i) {
            uint32_t idx = 0u;
            /* Alternating left/right zigzag spine of height 100! */
            uint32_t l = ((i & 1) == 0) ? root : ZC_IM_NONE;
            uint32_t r = ((i & 1) != 0) ? root : ZC_IM_NONE;
            assert(zc_fbip_alloc_cell(&s, 24u, ZC_IM_TAG_CONS, i, l, r, &idx) == ZC_IM_OK);
            root = idx;
        }
        assert(s.bump == 100u && s.alloc_count == 100u);

        /* max_depth = 99 MUST reject height-100 spine! */
        assert(zc_fbip_tree_transform_zipper(&s, root, 24u, tbuf, sizeof(tbuf), 99u,
                                             NULL, NULL, false) == ZC_IM_ERR_ZIPPER_DEPTH);

        /* Rebuild clean 100-node left spine and transform with exact max_depth = 100! */
        assert(zc_fbip_slab_init(&s, sbuf, sizeof(sbuf), 100u) == ZC_IM_OK);
        root = ZC_IM_NONE;
        for (int64_t i = 1; i <= 100; ++i) {
            uint32_t idx = 0u;
            assert(zc_fbip_alloc_cell(&s, 24u, ZC_IM_TAG_CONS, i, root, ZC_IM_NONE, &idx) == ZC_IM_OK);
            root = idx;
        }
        int64_t params[2] = { 3, 5 };
        assert(zc_fbip_tree_transform_zipper(&s, root, 24u, tbuf, sizeof(tbuf), 100u,
                                             map_affine, params, true) == ZC_IM_OK);
        assert(s.alloc_count == 100u && s.reuse_count == 100u && s.live_count == 100u);
        uint32_t stk[100];
        int64_t vals[100];
        uint32_t len = 0u;
        assert(zc_slab_tree_inorder(&s, root, stk, 100u, vals, 100u, &len) == ZC_IM_OK);
        assert(len == 100u);
        /* Original left spine inorder was [1..100]; mirrored becomes right spine [100..1]! */
        for (uint32_t i = 0u; i < 100u; ++i) {
            int64_t orig = (int64_t)(100u - i);
            assert(vals[i] == 3 * orig + 5);
        }
    }

    /* 6e. Cyclic slab adversarial inputs (self-loop, 2-cycle, rho-cycle, cyclic tree) + corrupted TyArena */
    {
        _Alignas(16) uint8_t sbuf[8u * ZC_IM_CELL_BYTES];
        _Alignas(16) uint8_t tbuf[8u * ZC_IM_CRUMB_BYTES];
        ZcFbipSlab s;
        int64_t params[2] = { 1, 1 };
        uint32_t rev_h = ZC_IM_NONE;

        /* 1-node self-loop: 0 -> 0 */
        assert(zc_fbip_slab_init(&s, sbuf, sizeof(sbuf), 8u) == ZC_IM_OK);
        uint32_t n0 = 0u, n1 = 0u, n2 = 0u;
        assert(zc_fbip_alloc_cell(&s, 24u, 1u, 1, ZC_IM_NONE, ZC_IM_NONE, &n0) == ZC_IM_OK);
        zc_im_store_u32(s.buf, (size_t)n0 * ZC_IM_CELL_BYTES + 8u, n0);
        assert(zc_fbip_list_reverse(&s, n0, 24u, &rev_h) == ZC_IM_ERR_INVARIANT);
        assert(zc_fbip_list_map(&s, n0, 24u, map_affine, params) == ZC_IM_ERR_INVARIANT);
        assert(zc_fbip_tree_transform_zipper(&s, n0, 24u, tbuf, sizeof(tbuf), 4u,
                                             map_affine, params, false) == ZC_IM_ERR_ZIPPER_DEPTH);

        /* Rho-shaped cycle: 0 -> 1 -> 2 -> 1 */
        assert(zc_fbip_slab_init(&s, sbuf, sizeof(sbuf), 8u) == ZC_IM_OK);
        assert(zc_fbip_alloc_cell(&s, 24u, 1u, 10, ZC_IM_NONE, ZC_IM_NONE, &n0) == ZC_IM_OK);
        assert(zc_fbip_alloc_cell(&s, 24u, 1u, 20, ZC_IM_NONE, ZC_IM_NONE, &n1) == ZC_IM_OK);
        assert(zc_fbip_alloc_cell(&s, 24u, 1u, 30, n1, ZC_IM_NONE, &n2) == ZC_IM_OK);
        zc_im_store_u32(s.buf, (size_t)n0 * ZC_IM_CELL_BYTES + 8u, n1);
        zc_im_store_u32(s.buf, (size_t)n1 * ZC_IM_CELL_BYTES + 8u, n2);
        assert(zc_fbip_list_reverse(&s, n0, 24u, &rev_h) == ZC_IM_ERR_INVARIANT);

        /* Corrupted TyArena count > ZC_IM_TY_MAX_NODES */
        ZcTyArena bad_a;
        memset(&bad_a, 0, sizeof(bad_a));
        bad_a.count = ZC_IM_TY_MAX_NODES + 5u;
        uint64_t fv = 0u, fd = 0u;
        assert(zc_ty_eval_and_deriv(&bad_a, 0u, 1u, &fv, &fd) == ZC_IM_ERR_INVALID_ARG);
    }

    /* 6f. Lazy zc_fbip_slab_init on 0xA5-poisoned 96 KiB backing buffer:
     * verifies 0 eager memset AND 0 uninitialized reads across bump guards & re-init. */
    {
        static _Alignas(16) uint8_t poison_slab[4096u * ZC_IM_CELL_BYTES];
        uint8_t ztrail[32u * ZC_IM_CRUMB_BYTES];
        memset(poison_slab, 0xA5, sizeof(poison_slab));
        ZcFbipSlab s;
        assert(zc_fbip_slab_init(&s, poison_slab, sizeof(poison_slab), 4096u) == ZC_IM_OK);
        /* Untouched tail must still hold poison byte (proves zero eager 96 KiB memset). */
        assert(poison_slab[0] == 0xA5u);
        assert(poison_slab[10u * ZC_IM_CELL_BYTES] == 0xA5u);
        assert(poison_slab[sizeof(poison_slab) - 1u] == 0xA5u);

        /* Queries on unallocated indices >= s.bump must return rc==0 / NOT_LIVE / INVARIANT. */
        ZcReuseTok tok;
        assert(zc_slab_rc(&s, 0u) == 0u);
        assert(zc_slab_rc(&s, 10u) == 0u);
        assert(zc_fbip_inc_rc(&s, 10u) == ZC_IM_ERR_NOT_LIVE);
        assert(zc_fbip_try_drop_reuse(&s, 10u, &tok) == ZC_IM_ERR_NOT_LIVE);
        ZcZipper z;
        assert(zc_zip_init(&z, &s, ztrail, sizeof(ztrail), 32u, 10u) == ZC_IM_ERR_NOT_LIVE);
        assert(zc_slab_check_unique(&s, 10u) == ZC_IM_ERR_NOT_LIVE);

        /* Forged reuse token pointing to unallocated index >= s.bump must be rejected. */
        ZcReuseTok forged;
        forged.addr = 10u;
        forged.tok_size = 24u;
        forged.valid = true;
        assert(zc_fbip_reuse_overwrite(&s, &forged, 24u, 1u, 99, ZC_IM_NONE, ZC_IM_NONE)
               == ZC_IM_ERR_DOUBLE_REUSE);

        /* Inorder traversal on unallocated root >= s.bump must reject cleanly. */
        uint32_t stk[8];
        int64_t vals[8];
        uint32_t vlen = 0u;
        assert(zc_slab_tree_inorder(&s, 10u, stk, 8u, vals, 8u, &vlen) == ZC_IM_ERR_INVARIANT);

        /* Allocate 4 cells into a linked list and reverse in-place, leaving tail untouched. */
        uint32_t head = ZC_IM_NONE;
        for (uint32_t i = 0u; i < 4u; ++i) {
            uint32_t nid = ZC_IM_NONE;
            assert(zc_fbip_alloc_cell(&s, 24u, 1u, (int64_t)(i + 1u), head, ZC_IM_NONE, &nid) == ZC_IM_OK);
            head = nid;
        }
        uint32_t rev_head = ZC_IM_NONE;
        assert(zc_fbip_list_reverse(&s, head, 24u, &rev_head) == ZC_IM_OK);
        assert(s.bump == 4u && s.reuse_count == 4u);
        assert(poison_slab[10u * ZC_IM_CELL_BYTES] == 0xA5u);
        assert(poison_slab[sizeof(poison_slab) - 1u] == 0xA5u);

        /* Re-init on the dirty buffer must immediately invalidate old cell 0 before realloc. */
        assert(zc_fbip_slab_init(&s, poison_slab, sizeof(poison_slab), 4096u) == ZC_IM_OK);
        assert(zc_slab_rc(&s, 0u) == 0u);
        assert(zc_fbip_inc_rc(&s, 0u) == ZC_IM_ERR_NOT_LIVE);
        assert(zc_fbip_try_drop_reuse(&s, 0u, &tok) == ZC_IM_ERR_NOT_LIVE);
    }

    printf("  [PASS] Suite 6: Adversarial Regressions (min_count+full_leaf0, H=1 enforce_lower, atomic rotate/RB, 100-node spine, cycle/NULL/OOB/lazy-init guards)\n");
}

int main(void) {
    printf("=== Brique 3 (In-Place Mutation Algebra: PMA, Zippers & FBIP) C11 Verification ===\n");
    suite_1_pma();
    suite_2_derivatives_and_zippers();
    suite_3_fbip_algebra_and_algorithms();
    suite_4_live_brique123_integration();
    suite_5_hardening();
    suite_6_adversarial_regressions();
    printf("ALL 6 BRIQUE 3 C11 SUITES PASSED (0 heap, 0 OOM, exact potential & atomic zero-alloc FBIP verified).\n");
    return 0;
}
