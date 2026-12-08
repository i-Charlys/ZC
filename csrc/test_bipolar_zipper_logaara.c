/*
 * test_bipolar_zipper_logaara.c - Brique 6 Comprehensive Zero-Heap C11 Test Suite
 *
 * Tests 5 end-to-end suites with zero malloc/free, zero recursion, zero UB:
 *   Suite 1: BipolarStack (chi(O(I)) <= 2, ratio 1.000, OOM sharpness at peak - 1,
 *            explicit outlives poset rho_dst >= rho_src + UAF rejection + K_3 obstruction).
 *   Suite 2: RingBuffer FIFO S^1 (exact ratio 1.000, 1000-op wraparound parity,
 *            OOM sharpness at peak - 1, multi-byte struct memcpy strict-aliasing).
 *   Suite 3: Split-Stack Succinct BitZipper O(1) (space C_max + 3*H(C_max),
 *            moveLeft/Right, flip, insert, delete, rank1(p), prefix_parity(p),
 *            BP Euler-tour excess & leaf insert/delete, global Block vs Prefix parity trade-off).
 *   Suite 4: Closed Integer Logarithmic Basis {H(n), B(n)} (all 4 linear identities
 *            exhaustively verified up to n = 512 / all pairs l,r <= 64, overflow guards,
 *            direct Brique 2 LP/Farkas certificate verification for binary search,
 *            mergesort, and fractional skew merge D = 2).
 *   Suite 5: Real Integration Briques 1 + 2 + 6 inside a single fixed stack buffer
 *            (`_Alignas(16) uint8_t`), zero OOM at exact budget, OOM verified at budget - 8 B.
 */

#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

#include "zcvid_bipolar_zipper_logaara.h"
#include "zcvid_region_dps.h"

/* Deterministic PRNG (xorshift64*) for reproducible stress testing */
static uint64_t s_rng_state = 0x5A43423620261206ULL;
static uint64_t next_u64(void) {
    uint64_t x = s_rng_state;
    x ^= x >> 12u;
    x ^= x << 25u;
    x ^= x >> 27u;
    s_rng_state = x;
    return x * 2685821657736338717ULL;
}

/* =========================================================================
 * Suite 1: BipolarStack (Ratio 1.000, Outlives Poset, K_3 Obstruction)
 * ========================================================================= */
static void test_suite_1_bipolar(void) {
    printf("=== Suite 1: BipolarStack (chi(O(I))<=2, ratio 1.000, outlives, K_3) ===\n");

    /* 1a. K_3 obstruction: [0,3), [1,4), [2,5) must fail 2-coloring! */
    ZcInterval k3[3] = {{0u, 3u}, {1u, 4u}, {2u, 5u}};
    uint8_t cols3[3] = {0};
    assert(zc_bip_overlaps(k3[0], k3[1]));
    assert(zc_bip_overlaps(k3[0], k3[2]));
    assert(zc_bip_overlaps(k3[1], k3[2]));
    assert(zc_bip_2color_intervals(k3, 3u, cols3) == ZC_B6_ERR_NOT_2COLORABLE);

    /* 1b. Bipartite overlap graph (P_4 of overlapping intervals): 2-colorable! */
    ZcInterval bip4[4] = {{0u, 3u}, {1u, 5u}, {4u, 7u}, {6u, 9u}};
    uint8_t cols4[4] = {0};
    assert(zc_bip_2color_intervals(bip4, 4u, cols4) == ZC_B6_OK);
    assert(cols4[0] != cols4[1]);
    assert(cols4[1] != cols4[2]);
    assert(cols4[2] != cols4[3]);

    /* 1c. Explicit outlives check & missing-outlives rejection */
    ZcInterval dst_ok = {0u, 10u};
    ZcInterval src_ok = {2u, 8u};
    assert(zc_bip_check_cross_edge(dst_ok, src_ok) == ZC_B6_OK);
    ZcInterval dst_bad = {0u, 3u};
    ZcInterval src_bad = {1u, 4u};
    assert(zc_bip_check_cross_edge(dst_bad, src_bad) == ZC_B6_ERR_OUTLIVES_VIOLATION);

    /* 1d. Exact competitive ratio 1.000 + OOM sharpness at peak - 1 */
    typedef struct {
        uint8_t is_push;
        ZcBipSide side;
        uint32_t id;
        uint32_t sz;
    } Ev;
    /* Trace where left & right lifetimes cross (non-LIFO overall, laminar per side):
     *   push L (32), push R (48), push L (64) -> live = 144 (PEAK)
     *   pop R (48) -> live = 96
     *   push R (40) -> live = 136
     *   pop L (64) -> live = 72
     *   push L (72) -> live = 144 (PEAK again, reusing freed bytes seamlessly!)
     *   pop R (40), pop L (72), pop L (32) -> live = 0.
     */
    const Ev trace[] = {
        {1u, ZC_BIP_LEFT,  1u, 32u},
        {1u, ZC_BIP_RIGHT, 2u, 48u},
        {1u, ZC_BIP_LEFT,  3u, 64u},
        {0u, ZC_BIP_RIGHT, 2u, 48u},
        {1u, ZC_BIP_RIGHT, 4u, 40u},
        {0u, ZC_BIP_LEFT,  3u, 64u},
        {1u, ZC_BIP_LEFT,  5u, 72u},
        {0u, ZC_BIP_RIGHT, 4u, 40u},
        {0u, ZC_BIP_LEFT,  5u, 72u},
        {0u, ZC_BIP_LEFT,  1u, 32u},
    };
    const uint32_t exact_peak = 144u;
    _Alignas(16) uint8_t mem_exact[144];
    ZcBipolarStack bs;
    assert(zc_bip_init(&bs, mem_exact, exact_peak) == ZC_B6_OK);

    ZcBipHandle h_l1 = {0};
    for (size_t i = 0u; i < sizeof(trace) / sizeof(trace[0]); ++i) {
        if (trace[i].is_push) {
            uint8_t fill[80];
            memset(fill, (int)(0xA0u + trace[i].id), trace[i].sz);
            ZcBipHandle h = {0};
            if (trace[i].side == ZC_BIP_LEFT) {
                assert(zc_bip_push_left(&bs, trace[i].id, trace[i].sz, 0u, 10u, fill, &h) == ZC_B6_OK);
                if (trace[i].id == 1u) h_l1 = h;
            } else {
                assert(zc_bip_push_right(&bs, trace[i].id, trace[i].sz, 1u, 9u, fill, &h) == ZC_B6_OK);
            }
            /* Verify zero-corruption read of persistent left frame 1 */
            uint8_t chk[32];
            assert(zc_bip_read(&bs, h_l1, chk, 32u) == ZC_B6_OK);
            for (uint32_t k = 0u; k < 32u; ++k) assert(chk[k] == 0xA1u);
        } else {
            uint32_t popped = 0u;
            if (trace[i].side == ZC_BIP_LEFT) {
                assert(zc_bip_pop_left(&bs, &popped) == ZC_B6_OK);
            } else {
                assert(zc_bip_pop_right(&bs, &popped) == ZC_B6_OK);
            }
            assert(popped == trace[i].id);
        }
        assert(bs.top_l <= bs.top_r);
        assert(zc_bip_live_bytes(&bs) + zc_bip_free_bytes(&bs) == exact_peak);
    }
    assert(bs.peak_live == exact_peak);
    assert(zc_bip_live_bytes(&bs) == 0u);
    /* Reading popped handle h_l1 must be rejected as UAF! */
    uint8_t dummy[32];
    assert(zc_bip_read(&bs, h_l1, dummy, 32u) == ZC_B6_ERR_OUTLIVES_VIOLATION);

    /* Sharpness: exact_peak - 1 MUST fail with OOM! */
    _Alignas(16) uint8_t mem_short[143];
    assert(zc_bip_init(&bs, mem_short, exact_peak - 1u) == ZC_B6_OK);
    bool hit_oom = false;
    for (size_t i = 0u; i < sizeof(trace) / sizeof(trace[0]); ++i) {
        if (trace[i].is_push) {
            ZcBipHandle h = {0};
            ZcB6Status st = (trace[i].side == ZC_BIP_LEFT)
                ? zc_bip_push_left(&bs, trace[i].id, trace[i].sz, 0u, 10u, NULL, &h)
                : zc_bip_push_right(&bs, trace[i].id, trace[i].sz, 0u, 10u, NULL, &h);
            if (st == ZC_B6_ERR_OOM) {
                hit_oom = true;
                break;
            }
            assert(st == ZC_B6_OK);
        } else {
            if (trace[i].side == ZC_BIP_LEFT) assert(zc_bip_pop_left(&bs, NULL) == ZC_B6_OK);
            else assert(zc_bip_pop_right(&bs, NULL) == ZC_B6_OK);
        }
    }
    assert(hit_oom);

    /* 1e. Boundary & security regression checks: cap > INT32_MAX, size == 0, forged wraparound handle */
    assert(zc_bip_init(&bs, mem_exact, (uint32_t)INT32_MAX + 1u) == ZC_B6_ERR_INVALID_ARG);
    assert(zc_bip_init(&bs, mem_exact, 16u) == ZC_B6_OK);
    ZcBipHandle h_zero = {0};
    assert(zc_bip_push_left(&bs, 77u, 0u, 0u, 1u, NULL, &h_zero) == ZC_B6_OK);
    assert(h_zero.off == 0 && h_zero.size == 0u && zc_bip_live_bytes(&bs) == 0u);
    assert(zc_bip_pop_left(&bs, NULL) == ZC_B6_OK);
    assert(zc_bip_push_left(&bs, 78u, 16u, 0u, 1u, NULL, &h_l1) == ZC_B6_OK);
    ZcBipHandle h_wrap = { 0x7fffffff, 0x80000001u, 99u, ZC_BIP_LEFT };
    uint8_t tmp1[1];
    assert(zc_bip_read(&bs, h_wrap, tmp1, 0x80000001u) == ZC_B6_ERR_OUTLIVES_VIOLATION);

    printf("  [PASS] BipolarStack: K_3 rejected, outlives verified, exact ratio 1.000 (144 B OK / 143 B OOM)\n");
}

/* =========================================================================
 * Suite 2: RingBuffer FIFO S^1 (Exact Ratio 1.000, Wraparound Parity)
 * ========================================================================= */
typedef struct {
    uint64_t key;
    int64_t val;
} RingItem;

static void test_suite_2_ringbuf(void) {
    printf("=== Suite 2: RingBuffer FIFO S^1 (exact ratio 1.000, wraparound) ===\n");
    const uint32_t cap = 16u;
    _Alignas(16) uint8_t raw[16u * sizeof(RingItem)];
    ZcRingBuf rb;
    assert(zc_ring_init(&rb, raw, cap, (uint32_t)sizeof(RingItem)) == ZC_B6_OK);

    /* Reference linear FIFO queue for 1000-op stress test (wraps around S^1 > 40 times) */
    RingItem ref[2048];
    uint32_t rhead = 0u, rtail = 0u;
    uint32_t next_id = 1u;

    for (uint32_t step = 0u; step < 1000u; ++step) {
        uint32_t rlen = rtail - rhead;
        bool do_enq = (rlen == 0u) ? true : ((rlen == cap) ? false : ((next_u64() & 1u) != 0u));
        if (do_enq) {
            RingItem it = { (uint64_t)next_id, -(int64_t)(next_id * 17u) };
            next_id += 1u;
            assert(zc_ring_push_back(&rb, &it) == ZC_B6_OK);
            ref[rtail++] = it;
        } else {
            RingItem got = {0, 0};
            assert(zc_ring_pop_front(&rb, &got) == ZC_B6_OK);
            RingItem exp = ref[rhead++];
            assert(got.key == exp.key && got.val == exp.val);
        }
        assert(rb.len == rtail - rhead);
        for (uint32_t k = 0u; k < rb.len; ++k) {
            RingItem pk = {0, 0};
            assert(zc_ring_peek_at(&rb, k, &pk) == ZC_B6_OK);
            assert(pk.key == ref[rhead + k].key && pk.val == ref[rhead + k].val);
        }
    }
    /* Fill to exact cap = 16 and verify 17th push triggers OOM (ratio 1.000 sharp) */
    while (rb.len < cap) {
        RingItem it = { 9999u + rb.len, 42 };
        assert(zc_ring_push_back(&rb, &it) == ZC_B6_OK);
    }
    RingItem extra = { 0u, 0 };
    assert(zc_ring_push_back(&rb, &extra) == ZC_B6_ERR_OOM);
    assert(rb.peak_len == cap);
    printf("  [PASS] RingBuffer FIFO S^1: 1000 wraparound ops bit-exact, ratio 1.000 (16 OK / 17 OOM)\n");
}

/* =========================================================================
 * Suite 3: Split-Stack Succinct Zipper O(1) + BP Euler-Tour + Global Parity
 * ========================================================================= */
static uint32_t ref_rank1(const uint8_t *arr, uint32_t p) {
    uint32_t s = 0u;
    for (uint32_t i = 0u; i < p; ++i) s += arr[i];
    return s;
}

static void check_zipper_parity(const ZcBitZipper *z, const uint8_t *ref, uint32_t n, uint32_t pos) {
    assert(zc_zip_len(z) == n);
    assert(z->pos == pos);
    uint32_t r1 = ref_rank1(ref, pos);
    assert(zc_zip_rank1_cursor(z) == r1);
    assert(zc_zip_prefix_parity_cursor(z) == (uint8_t)(r1 & 1u));
    assert(zc_zip_bp_excess_cursor(z) == 2 * (int64_t)r1 - (int64_t)pos);
    for (uint32_t i = 0u; i < n; ++i) {
        assert(zc_zip_get_logical(z, i) == ref[i]);
    }
}

static void test_suite_3_zipper_and_global_parity(void) {
    printf("=== Suite 3: Split-Stack Succinct Zipper O(1) + BP + Global Parity ===\n");
    const uint32_t C_MAX = 256u;
    uint8_t bits_buf[32];
    ZcBitZipper z;
    assert(zc_zip_init(&z, bits_buf, C_MAX) == ZC_B6_OK);
    /* Space budget check: C_max + 3 * H(C_max) = 256 + 3 * 9 = 283 bits! */
    assert(zc_logaara_H(C_MAX) == 9u);
    assert(zc_zip_space_bits(&z) == 283u);

    uint8_t ref[256];
    uint32_t n = 0u, pos = 0u;

    /* 3a. 600 randomized cursor operations: insertL/R, deleteL/R, moveL/R, flipC/L */
    for (uint32_t step = 0u; step < 600u; ++step) {
        uint64_t r = next_u64() % 8u;
        if (r == 0u && n < C_MAX) {
            uint8_t b = (uint8_t)(next_u64() & 1u);
            assert(zc_zip_insert_right(&z, b) == ZC_B6_OK);
            memmove(ref + pos + 1u, ref + pos, n - pos);
            ref[pos] = b;
            n += 1u;
        } else if (r == 1u && n < C_MAX) {
            uint8_t b = (uint8_t)(next_u64() & 1u);
            assert(zc_zip_insert_left(&z, b) == ZC_B6_OK);
            memmove(ref + pos + 1u, ref + pos, n - pos);
            ref[pos] = b;
            pos += 1u;
            n += 1u;
        } else if (r == 2u && pos < n) {
            assert(zc_zip_move_right(&z) == ZC_B6_OK);
            pos += 1u;
        } else if (r == 3u && pos > 0u) {
            assert(zc_zip_move_left(&z) == ZC_B6_OK);
            pos -= 1u;
        } else if (r == 4u && pos < n) {
            assert(zc_zip_flip_cursor(&z) == ZC_B6_OK);
            ref[pos] ^= 1u;
        } else if (r == 5u && pos > 0u) {
            assert(zc_zip_flip_left(&z) == ZC_B6_OK);
            ref[pos - 1u] ^= 1u;
        } else if (r == 6u && pos < n) {
            uint8_t got = 0u;
            assert(zc_zip_delete_right(&z, &got) == ZC_B6_OK);
            assert(got == ref[pos]);
            memmove(ref + pos, ref + pos + 1u, n - pos - 1u);
            n -= 1u;
        } else if (r == 7u && pos > 0u) {
            uint8_t got = 0u;
            assert(zc_zip_delete_left(&z, &got) == ZC_B6_OK);
            assert(got == ref[pos - 1u]);
            memmove(ref + pos - 1u, ref + pos, n - pos);
            pos -= 1u;
            n -= 1u;
        }
        check_zipper_parity(&z, ref, n, pos);
    }

    /* 3b. Local Euler-tour BP tree construction, traversal, leaf insert/delete */
    assert(zc_zip_init(&z, bits_buf, C_MAX) == ZC_B6_OK);
    /* Start with root "()" */
    assert(zc_zip_bp_insert_leaf(&z) == ZC_B6_OK);
    assert(zc_zip_bp_excess_cursor(&z) == 0);
    assert(zc_zip_move_right(&z) == ZC_B6_OK); /* inside root: depth = 1 */
    assert(zc_zip_bp_excess_cursor(&z) == 1);
    /* Insert 3 sibling leaves: "(()()())" */
    assert(zc_zip_bp_insert_leaf(&z) == ZC_B6_OK);
    assert(zc_zip_bp_insert_leaf(&z) == ZC_B6_OK);
    assert(zc_zip_bp_insert_leaf(&z) == ZC_B6_OK);
    assert(zc_zip_len(&z) == 8u);
    /* Enter first child: depth = 2, insert grandchild leaf -> "((())()())" */
    assert(zc_zip_move_right(&z) == ZC_B6_OK);
    assert(zc_zip_bp_excess_cursor(&z) == 2);
    assert(zc_zip_bp_insert_leaf(&z) == ZC_B6_OK);
    assert(zc_zip_len(&z) == 10u);
    /* Delete grandchild leaf and verify BP balancedness everywhere */
    assert(zc_zip_bp_delete_leaf(&z) == ZC_B6_OK);
    assert(zc_zip_len(&z) == 8u);
    /* Attempting to delete non-leaf at cursor (currently on ')') must fail */
    assert(zc_zip_bp_delete_leaf(&z) == ZC_B6_ERR_BP_INVALID);
    /* Edge cases: bp_delete_leaf at rlen == 0 and rlen == 1, plus OOB get_logical */
    ZcBitZipper z_edge;
    uint8_t ebuf[2];
    assert(zc_zip_init(&z_edge, ebuf, 16u) == ZC_B6_OK);
    assert(zc_zip_bp_delete_leaf(&z_edge) == ZC_B6_ERR_BP_INVALID); /* rlen == 0 */
    assert(zc_zip_insert_right(&z_edge, 1u) == ZC_B6_OK);
    assert(zc_zip_bp_delete_leaf(&z_edge) == ZC_B6_ERR_BP_INVALID); /* rlen == 1 */
    uint8_t dummy_b = 9u;
    assert(zc_zip_try_get_logical(&z_edge, 1u, &dummy_b) == ZC_B6_ERR_INVALID_ARG);
    assert(zc_zip_get_logical(&z_edge, 999u) == 0u);
    /* Verify global BP balancedness */
    int64_t exc = 0;
    for (uint32_t i = 0u; i < zc_zip_len(&z); ++i) {
        exc += zc_zip_get_logical(&z, i) ? 1 : -1;
        assert(exc >= 0);
    }
    assert(exc == 0);

    /* 3c. Global Parity Trade-off: Scheme A (Block Parities) vs Scheme B (Prefix Parities)
     * Use EXACT K/8 = 2-byte metadata buffers (K = 16, K % 8 == 0) with NO manual memset! */
    const uint32_t N = 256u, B = 16u, K = 16u; /* B = sqrt(N) */
    uint8_t dA[32], mA[2], dB[32], mB[2], ref_g[256];
    memset(ref_g, 0, sizeof(ref_g));
    ZcGlobalParityStore sA, sB;
    assert(zc_gpar_init(&sA, dA, mA, N, B) == ZC_B6_OK);
    assert(zc_gpar_init(&sB, dB, mB, N, B) == ZC_B6_OK);
    /* OOB guards on flip & query */
    assert(zc_gpar_block_flip(&sA, N) == 0u);
    assert(zc_gpar_prefix_flip(&sB, N) == 0u);
    uint32_t oob_p = 99u;
    assert(zc_gpar_block_prefix_query(&sA, N + 1u, &oob_p) == 0u && oob_p == 0u);
    oob_p = 99u;
    assert(zc_gpar_prefix_query(&sB, N + 1u, &oob_p) == 0u && oob_p == 0u);
    /* Exact-byte 1-byte regression (N=64, B=8, K=8 => meta_bits = 1 byte exact!) */
    uint8_t d64[8], m64[1];
    ZcGlobalParityStore s64;
    assert(zc_gpar_init(&s64, d64, m64, 64u, 8u) == ZC_B6_OK);
    assert(zc_gpar_prefix_flip(&s64, 0u) == 9u);
    uint32_t p64 = 0u;
    assert(zc_gpar_prefix_query(&s64, 64u, &p64) == 1u && p64 == 1u);
    assert(zc_gpar_prefix_query(&s64, 0u, &p64) == 0u && p64 == 0u);

    uint32_t max_uA = 0u, max_qA = 0u, max_uB = 0u, max_qB = 0u;
    for (uint32_t step = 0u; step < 200u; ++step) {
        uint32_t idx = (uint32_t)(next_u64() % N);
        ref_g[idx] ^= 1u;
        uint32_t uA = zc_gpar_block_flip(&sA, idx);
        uint32_t uB = zc_gpar_prefix_flip(&sB, idx);
        if (uA > max_uA) max_uA = uA;
        if (uB > max_uB) max_uB = uB;
        assert(uA == 2u);
        assert(uB <= 1u + K);

        uint32_t qpos = (uint32_t)(next_u64() % (N + 1u));
        uint32_t pA = 0u, pB = 0u;
        uint8_t ansA = zc_gpar_block_prefix_query(&sA, qpos, &pA);
        uint8_t ansB = zc_gpar_prefix_query(&sB, qpos, &pB);
        uint8_t ansRef = (uint8_t)(ref_rank1(ref_g, qpos) & 1u);
        assert(ansA == ansRef && ansB == ansRef);
        assert(pA <= K + B);
        assert(pB <= 1u + B);
        if (pA > max_qA) max_qA = pA;
        if (pB > max_qB) max_qB = pB;
    }
    assert(max_uA == 2u && max_qB <= B + 1u);
    printf("  [PASS] BitZipper (600 ops, 283 bits, BP exact) + Global Parity (Block u=%u,q<=%u vs Prefix u<=%u,q<=%u)\n",
           max_uA, max_qA, max_uB, max_qB);
}

/* =========================================================================
 * Suite 4: Closed Integer Log Basis {H(n), B(n)} + Brique 2 LP/Farkas Bridge
 * ========================================================================= */
static void test_suite_4_log_basis_and_brique2_lp(void) {
    printf("=== Suite 4: Closed Log Basis {H(n), B(n)} + Brique 2 LP/Farkas Verifier ===\n");

    /* 4a. Exhaustive verification of all 4 identities up to n = 512 */
    assert(zc_logaara_H(0u) == 0u);
    uint64_t b0 = 99u;
    assert(zc_logaara_B(0u, &b0) && b0 == 0u);
    for (uint64_t n = 1u; n <= 512u; ++n) {
        /* Identity 1: H(n) = H(n / 2) + 1 */
        assert(zc_logaara_H(n) == zc_logaara_H(n / 2u) + 1u);
        /* Identity 2: B(n) = B(n - 1) + H(n - 1) */
        uint64_t bn = 0u, bprev = 0u;
        assert(zc_logaara_B(n, &bn) && zc_logaara_B(n - 1u, &bprev));
        assert(bn == bprev + zc_logaara_H(n - 1u));
        /* Identity 3: B(n) = B(n / 2) + B((n + 1) / 2) + (n - 1) */
        uint64_t bl = 0u, br = 0u;
        assert(zc_logaara_B(n / 2u, &bl) && zc_logaara_B((n + 1u) / 2u, &br));
        assert(bn == bl + br + (n - 1u));
    }
    /* Identity 4: B(l + r) >= B(l) + B(r) + min(l, r) for ALL 0 <= l, r <= 64 */
    for (uint64_t l = 0u; l <= 64u; ++l) {
        for (uint64_t r = 0u; r <= 64u; ++r) {
            uint64_t bl = 0u, br = 0u, blr = 0u;
            assert(zc_logaara_B(l, &bl) && zc_logaara_B(r, &br) && zc_logaara_B(l + r, &blr));
            uint64_t mn = (l < r) ? l : r;
            assert(blr >= bl + br + mn);
        }
    }
    /* Overflow-tightness checks:
     *   - At n = (UINT64_MAX / 59) + 1 = 312656679215416130, h = 59, h*n overflows uint64_t
     *     YET true B(n) = 59*n - 2^59 + 1 = 17870283321406128183 < UINT64_MAX MUST succeed!
     *   - Exact sharp uint64_t boundary: n_max = 322427200440897883 gives B = UINT64_MAX - 5 (OK),
     *     while n_max + 1 overflows (returns false)! */
    uint64_t n_tight = (UINT64_MAX / 59ULL) + 1ULL;
    uint64_t b_tight = 0u;
    assert(zc_logaara_B(n_tight, &b_tight));
    assert(b_tight == 17870283321406128183ULL);
    uint64_t b_max = 0u;
    assert(zc_logaara_B(322427200440897883ULL, &b_max) && b_max == 18446744073709551610ULL);
    uint64_t ov = 0u;
    assert(!zc_logaara_B(322427200440897884ULL, &ov));
    assert(!zc_logaara_B((1ULL << 63u), &ov));
    assert(!zc_logaara_B(UINT64_MAX, &ov));

    /* 4b. Direct Brique 2 LP/Farkas verification for Binary Search (LP 1) */
    ZcAaraLp lp_bs;
    memset(&lp_bs, 0, sizeof(lp_bs));
    lp_bs.rows = 2u; lp_bs.cols = 2u;
    lp_bs.A[0][1] = 1; lp_bs.b[0] = 16; /* cH >= 16 */
    lp_bs.A[1][0] = 1; lp_bs.b[1] = 32; /* c0 >= 32 */
    lp_bs.c[0] = 1; lp_bs.c[1] = (int64_t)zc_logaara_H(1024u); /* 11 */
    int64_t x_bs[2] = {32, 16};
    int64_t y_bs[2] = {11, 1};
    assert(zc_aara_check_dual_opt(&lp_bs, 1, x_bs, 1, y_bs) == ZC_AARA_OK);

    /* Farkas proof that cH = 0 is infeasible for Binary Search */
    ZcAaraLp lp_bs_noh;
    memset(&lp_bs_noh, 0, sizeof(lp_bs_noh));
    lp_bs_noh.rows = 2u; lp_bs_noh.cols = 2u;
    lp_bs_noh.A[0][1] = 1;  lp_bs_noh.b[0] = 16;
    lp_bs_noh.A[1][1] = -1; lp_bs_noh.b[1] = 0;
    int64_t y_fark_bs[2] = {1, 1};
    assert(zc_aara_check_farkas(&lp_bs_noh, y_fark_bs) == ZC_AARA_OK);

    /* 4c. Direct Brique 2 LP/Farkas verification for Mergesort (LP 2, matching Lean 4!) */
    uint64_t b16 = 0u;
    assert(zc_logaara_B(16u, &b16) && b16 == 49u);
    ZcAaraLp lp_ms;
    memset(&lp_ms, 0, sizeof(lp_ms));
    lp_ms.rows = 5u; lp_ms.cols = 4u;
    lp_ms.A[0][0] = 1;  lp_ms.A[0][1] = 1; lp_ms.A[0][2] = 1;  lp_ms.A[0][3] = 0; lp_ms.b[0] = 16;
    lp_ms.A[1][0] = -1; lp_ms.A[1][1] = 0; lp_ms.A[1][2] = 0;  lp_ms.A[1][3] = 1; lp_ms.b[1] = 8;
    lp_ms.A[2][0] = -1; lp_ms.A[2][1] = 0; lp_ms.A[2][2] = -1; lp_ms.A[2][3] = 3; lp_ms.b[2] = 24;
    lp_ms.A[3][0] = -1; lp_ms.A[3][1] = 0; lp_ms.A[3][2] = -2; lp_ms.A[3][3] = 7; lp_ms.b[3] = 56;
    lp_ms.A[4][0] = 0;  lp_ms.A[4][1] = 1; lp_ms.A[4][2] = 0;  lp_ms.A[4][3] = 0; lp_ms.b[4] = 16;
    lp_ms.c[0] = 1; lp_ms.c[1] = 16; lp_ms.c[2] = (int64_t)zc_logaara_H(16u); lp_ms.c[3] = (int64_t)b16;
    int64_t x_ms[4] = {0, 16, 0, 8};
    int64_t y_ms[5] = {0, 0, 0, 7, 16};
    assert(zc_aara_check_dual_opt(&lp_ms, 1, x_ms, 1, y_ms) == ZC_AARA_OK);

    /* Farkas proof that mergesort WITHOUT B(n) (cB <= 0) is infeasible! */
    ZcAaraLp lp_ms_nob = lp_ms;
    lp_ms_nob.rows = 6u;
    lp_ms_nob.A[5][3] = -1; lp_ms_nob.b[5] = 0;
    int64_t y_fark_ms[6] = {0, 1, 0, 0, 0, 1};
    assert(zc_aara_check_farkas(&lp_ms_nob, y_fark_ms) == ZC_AARA_OK);

    /* 4d. Fractional skew-merge LP (D_p = 2, c_B = 3/2) */
    ZcAaraLp lp_sk;
    memset(&lp_sk, 0, sizeof(lp_sk));
    lp_sk.rows = 1u; lp_sk.cols = 1u;
    lp_sk.A[0][0] = 2; lp_sk.b[0] = 3; lp_sk.c[0] = 10;
    int64_t x_sk[1] = {3};
    int64_t y_sk[1] = {5};
    assert(zc_aara_check_dual_opt(&lp_sk, 2, x_sk, 1, y_sk) == ZC_AARA_OK);

    uint64_t phi16 = 0u;
    assert(zc_logaara_phi(0u, 16u, 0u, 8u, 16u, &phi16) && phi16 == 648u);
    printf("  [PASS] 4 log identities verified (n<=512, pairs<=64), Brique 2 LP/Farkas certs PASS (Phi(16)=648)\n");
}

/* =========================================================================
 * Suite 5: Real Integration Briques 1 + 2 + 6 in ONE Fixed Stack Buffer
 * ========================================================================= */
static bool run_integrated_b1_b2_b6(uint32_t stack_cap_bytes, uint32_t *out_peak) {
    _Alignas(16) uint8_t master_stack[1024];
    assert(stack_cap_bytes <= sizeof(master_stack));
    ZcRegionStack rs;
    if (zc_rstack_init(&rs, master_stack, stack_cap_bytes) != ZC_RD_OK) return false;

    /* Compute static budget from Brique 6 {H(n), B(n)} + exact ratio 1.000:
     *   - Outer caller region: BipolarStack (128 B) + RingBuffer (128 B) + BitZipper (16 B) = 272 B
     *   - Nested LIFO binary-search frames: H(1024) = 11 frames x 16 B = 176 B
     *   Exact HWM = 272 + 176 = 448 B!
     */
    const uint32_t bip_bytes = 128u;
    const uint32_t ring_bytes = 8u * (uint32_t)sizeof(RingItem); /* 128 B */
    const uint32_t zip_bytes = 16u; /* 128 bits */
    const uint32_t outer_bytes = bip_bytes + ring_bytes + zip_bytes; /* 272 B */
    const uint32_t h_steps = zc_logaara_H(1024u); /* 11 */

    uint32_t r_outer = 0u;
    if (zc_rstack_push(&rs, outer_bytes, &r_outer) != ZC_RD_OK) return false;

    /* Slice outer frame's backing bytes via Brique 1 frame offset (zero malloc) */
    uint8_t *base = master_stack + rs.frames[r_outer].base_off;
    uint8_t *bip_buf = base;
    uint8_t *ring_buf = base + bip_bytes;
    uint8_t *zip_buf = base + bip_bytes + ring_bytes;

    /* Run BipolarStack at 100% fill (ratio 1.000) */
    ZcBipolarStack bs;
    assert(zc_bip_init(&bs, bip_buf, bip_bytes) == ZC_B6_OK);
    ZcBipHandle hl = {0}, hr = {0};
    assert(zc_bip_push_left(&bs, 1u, 64u, 0u, 5u, NULL, &hl) == ZC_B6_OK);
    assert(zc_bip_push_right(&bs, 2u, 64u, 1u, 4u, NULL, &hr) == ZC_B6_OK);
    assert(zc_bip_live_bytes(&bs) == 128u && zc_bip_free_bytes(&bs) == 0u);
    assert(zc_bip_pop_right(&bs, NULL) == ZC_B6_OK);
    assert(zc_bip_pop_left(&bs, NULL) == ZC_B6_OK);

    /* Run RingBuffer at 100% fill (ratio 1.000) */
    ZcRingBuf rb;
    assert(zc_ring_init(&rb, ring_buf, 8u, (uint32_t)sizeof(RingItem)) == ZC_B6_OK);
    for (uint32_t i = 0u; i < 8u; ++i) {
        RingItem it = { i + 10u, (int64_t)i };
        assert(zc_ring_push_back(&rb, &it) == ZC_B6_OK);
    }
    for (uint32_t i = 0u; i < 8u; ++i) {
        RingItem got = {0, 0};
        assert(zc_ring_pop_front(&rb, &got) == ZC_B6_OK);
        assert(got.key == i + 10u);
    }

    /* Run BitZipper BP operations inside slice */
    ZcBitZipper z;
    assert(zc_zip_init(&z, zip_buf, 128u) == ZC_B6_OK);
    assert(zc_zip_bp_insert_leaf(&z) == ZC_B6_OK);
    assert(zc_zip_move_right(&z) == ZC_B6_OK);
    assert(zc_zip_bp_insert_leaf(&z) == ZC_B6_OK);
    assert(zc_zip_bp_excess_cursor(&z) == 1);

    /* Push real nested LIFO call frames for binary search of n = 1024 (H(1024) = 11 frames x 16 B) */
    uint32_t frame_ids[32];
    uint64_t n = 1024u;
    uint32_t depth = 0u;
    while (n > 0u) {
        if (zc_rstack_push(&rs, 16u, &frame_ids[depth]) != ZC_RD_OK) {
            return false;
        }
        n >>= 1u;
        depth += 1u;
    }
    assert(depth == h_steps);
    while (depth > 0u) {
        depth -= 1u;
        assert(zc_rstack_pop(&rs, frame_ids[depth]) == ZC_RD_OK);
    }

    assert(zc_rstack_pop(&rs, r_outer) == ZC_RD_OK);
    assert(rs.depth == 0u);
    if (out_peak != NULL) *out_peak = rs.peak_reserved_bytes;
    return true;
}

static void test_suite_5_integration(void) {
    printf("=== Suite 5: Real Integration Briques 1 + 2 + 6 (Exact Budget & OOM Sharpness) ===\n");
    const uint32_t exact_cap = 272u + 16u * zc_logaara_H(1024u); /* 448 B exact! */
    uint32_t peak = 0u;
    assert(run_integrated_b1_b2_b6(exact_cap, &peak));
    assert(peak == exact_cap);
    assert(!run_integrated_b1_b2_b6(exact_cap - 8u, NULL));
    printf("  [PASS] Briques 1+2+6 integrated in %u B exact (peak=%u B, 0 heap, 0 OOM, OOM sharp at %u B)\n",
           exact_cap, peak, exact_cap - 8u);
}

int main(void) {
    test_suite_1_bipolar();
    test_suite_2_ringbuf();
    test_suite_3_zipper_and_global_parity();
    test_suite_4_log_basis_and_brique2_lp();
    test_suite_5_integration();
    printf("\nALL 5/5 BRIQUE 6 C11 ZERO-HEAP SUITES PASSED!\n");
    return 0;
}
