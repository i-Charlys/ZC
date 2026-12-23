/*
 * test_blackbox_pacer_mmu.c — Unified ISO C11 CTest suite covering previously
 * un-CTested runtime headers:
 *   - zc_blackbox_accel.h + zcvid_blackbox_core_gen.h (Berlekamp-Massey + Kitamasa)
 *   - zc_blackbox_wfa.h (Hankel/WFA partition-function collapse)
 *   - zc_ntt_conv.h (3-prime NTT + Garner CRT exact convolution)
 *   - zcrudp_pacer_hull.h + zcrudp_fec_ge.h (convex-hull OWD pacer + GF(256)/FEC DP)
 *   - zc_mmu_arena.h (MMU guard-page aperture read/write/close)
 *
 * Strictly ISO C11 (-Wall -Wextra -Werror -Wpedantic -UNDEBUG), zero floats,
 * portable across Linux/macOS/Windows.
 */
#if !defined(_WIN32) && !defined(_GNU_SOURCE)
#  define _GNU_SOURCE
#endif

#include "zc_blackbox_accel.h"
#include "zc_blackbox_wfa.h"
#include "zc_mmu_arena.h"
#include "zc_ntt_conv.h"
#include "zcrudp_fec_ge.h"
#include "zcrudp_pacer_hull.h"

#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

static uint64_t fib_bb(uint64_t n) {
    uint64_t a = 0ULL;
    uint64_t b = 1ULL;
    for (uint64_t i = 0ULL; i < n; ++i) {
        uint64_t next = (a + b) % ZC_BB_PRIME_1;
        a = b;
        b = next;
    }
    return a;
}

static uint64_t fib_mat_ref(uint64_t n, uint64_t mod_p) {
    uint64_t r00 = 1ULL, r01 = 0ULL, r10 = 0ULL, r11 = 1ULL;
    uint64_t b00 = 1ULL, b01 = 1ULL, b10 = 1ULL, b11 = 0ULL;
    while (n > 0ULL) {
        if ((n & 1ULL) != 0ULL) {
            uint64_t t00 = (zc_bb_mul_mod(r00, b00, mod_p) + zc_bb_mul_mod(r01, b10, mod_p)) % mod_p;
            uint64_t t01 = (zc_bb_mul_mod(r00, b01, mod_p) + zc_bb_mul_mod(r01, b11, mod_p)) % mod_p;
            uint64_t t10 = (zc_bb_mul_mod(r10, b00, mod_p) + zc_bb_mul_mod(r11, b10, mod_p)) % mod_p;
            uint64_t t11 = (zc_bb_mul_mod(r10, b01, mod_p) + zc_bb_mul_mod(r11, b11, mod_p)) % mod_p;
            r00 = t00; r01 = t01; r10 = t10; r11 = t11;
        }
        uint64_t s00 = (zc_bb_mul_mod(b00, b00, mod_p) + zc_bb_mul_mod(b01, b10, mod_p)) % mod_p;
        uint64_t s01 = (zc_bb_mul_mod(b00, b01, mod_p) + zc_bb_mul_mod(b01, b11, mod_p)) % mod_p;
        uint64_t s10 = (zc_bb_mul_mod(b10, b00, mod_p) + zc_bb_mul_mod(b11, b10, mod_p)) % mod_p;
        uint64_t s11 = (zc_bb_mul_mod(b10, b01, mod_p) + zc_bb_mul_mod(b11, b11, mod_p)) % mod_p;
        b00 = s00; b01 = s01; b10 = s10; b11 = s11;
        n >>= 1u;
    }
    return r01;
}

static uint64_t wfa_parity_weighted_fn(const uint8_t *bits, size_t n) {
    /* Exact low-rank multiplicative-parity observable over F_p. */
    uint64_t acc = 1ULL;
    for (size_t i = 0u; i < n; ++i) {
        acc = (acc * (bits[i] ? 3ULL : 2ULL)) % ZC_BB_PRIME_1;
    }
    return acc;
}

static void test_blackbox_accel(void) {
    uint64_t val = 0ULL;
    size_t rank = 0u;
    const uint64_t target = 100000ULL;
    zc_bb_status_t st = zc_bb_discover_and_eval_mod(
        fib_bb, ZC_BB_PRIME_1, 6u, 8u, target, &val, &rank
    );
    assert(st == ZC_BB_OK);
    assert(rank == 2u);
    assert(val == fib_mat_ref(target, ZC_BB_PRIME_1));
    assert(zcvid_bb_gen_inv_mod(7ULL, ZC_BB_PRIME_1) * 7ULL % ZC_BB_PRIME_1 == 1ULL);
}

static void test_blackbox_wfa(void) {
    zc_wfa_result_t res;
    memset(&res, 0, sizeof(res));
    const size_t n = 6u;
    zc_wfa_status_t st = zc_wfa_learn_and_sum_mod(
        wfa_parity_weighted_fn, n, ZC_BB_PRIME_1, 4u, 8u, &res
    );
    assert(st == ZC_WFA_OK);
    /* Exact sum over {0,1}^6 of prod (2 or 3) = (2 + 3)^6 = 15625. */
    assert(res.total_sum == 15625ULL);
    assert(res.max_bond_rank == 1u);
}

static void test_ntt_conv(void) {
    /* Small naive guard path (16x16) */
    uint64_t a16[16], b16[16], c16[31], ref16[31];
    memset(c16, 0, sizeof(c16));
    memset(ref16, 0, sizeof(ref16));
    for (size_t i = 0u; i < 16u; ++i) {
        a16[i] = (uint64_t)(i + 1u);
        b16[i] = (uint64_t)(16u - i);
    }
    zc_ntt_conv_add_u64(c16, 31u, a16, 16u, b16, 16u);
    zc_ntt_conv_add_u64_naive(ref16, 31u, a16, 16u, b16, 16u);
    assert(memcmp(c16, ref16, sizeof(c16)) == 0);

    /* Real 3-prime NTT + Garner CRT path (64x64 => 4096 >= threshold) */
    uint64_t a64[64], b64[64], c64[127], ref64[127];
    memset(c64, 0, sizeof(c64));
    memset(ref64, 0, sizeof(ref64));
    for (size_t i = 0u; i < 64u; ++i) {
        a64[i] = (uint64_t)((i * 7u + 3u) % 257u);
        b64[i] = (uint64_t)((i * 11u + 5u) % 257u);
    }
    zc_ntt_conv_add_u64(c64, 127u, a64, 64u, b64, 64u);
    zc_ntt_conv_add_u64_naive(ref64, 127u, a64, 64u, b64, 64u);
    assert(memcmp(c64, ref64, sizeof(c64)) == 0);
}

static void test_zcrudp_pacer_and_fec(void) {
    zcrudp_pacer_hull_s p;
    assert(zcrudp_pacer_hull_init(&p, 1000000U, 100000U, 10000000U, 5000U, 0ULL) == ZCRUDP_OK);
    for (uint64_t k = 0ULL; k < 10ULL; ++k) {
        uint32_t owd = (k < 6ULL) ? (uint32_t)(10000ULL + k * 50ULL) : (uint32_t)(15000ULL + k * 2000ULL);
        assert(zcrudp_pacer_hull_on_owd(&p, (k + 1ULL) * 10000ULL, owd, 1404U, 0U) == ZCRUDP_OK);
    }
    assert(p.base.base_owd_us >= 10000U);
    assert(p.base.rate_bytes_per_sec >= p.base.min_rate_bytes_per_sec);
    assert(p.base.rate_bytes_per_sec <= p.base.max_rate_bytes_per_sec);

    zcrudp_ge_estimator_s ge;
    assert(zcrudp_ge_init(&ge, 3U) == 0);
    uint8_t src_ok = 1U;
    uint8_t inv = zcrudp_gf256_inv(0x53U);
    assert(zcrudp_gf256_mul(0x53U, inv) == src_ok);
    zcrudp_fec_alloc_plan_s plan;
    memset(&plan, 0, sizeof(plan));
    int frc = zcrudp_fec_allocate_frame(&ge, 1U, 16U, 1200U, 50000ULL, 10000000U, 10737418U, 32U, &plan);
    assert(frc == 0);
    assert(plan.k_src == 16U);
    assert(plan.r_parity <= 32U);
}

static void test_mmu_arena(void) {
    zc_mmu_arena_init_sized(65536u, 65536u);
    assert(zc_mmu_arena_base_ptr != NULL);
    uint32_t soff = (uint32_t)ZC_MMU_STACK_BASE;
    uint32_t hoff = g_zc_mmu_heap_base;
    zc_mmu_st_u64(zc_mmu_arena_base_ptr, soff, UINT64_C(0xDEADBEEFCAFEBABE));
    zc_mmu_st_u32(zc_mmu_arena_base_ptr, soff + 8u, UINT32_C(0x12345678));
    zc_mmu_st_u64(zc_mmu_arena_base_ptr, hoff, UINT64_C(0x0123456789ABCDEF));
    assert(zc_mmu_ld_u64(zc_mmu_arena_base_ptr, soff) == UINT64_C(0xDEADBEEFCAFEBABE));
    assert(zc_mmu_ld_u32(zc_mmu_arena_base_ptr, soff + 8u) == UINT32_C(0x12345678));
    assert(zc_mmu_ld_u64(zc_mmu_arena_base_ptr, hoff) == UINT64_C(0x0123456789ABCDEF));
    zc_mmu_arena_close();
    assert(zc_mmu_arena_base_ptr == NULL);
}

int main(void) {
    test_blackbox_accel();
    test_blackbox_wfa();
    test_ntt_conv();
    test_zcrudp_pacer_and_fec();
    test_mmu_arena();
    printf("[PASS] test_blackbox_pacer_mmu: accel + wfa + ntt + pacer_hull + fec_ge + mmu_arena OK\n");
    return 0;
}
