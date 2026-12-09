/*
 * test_quorum_spectral.c — Exhaustive Correctness Suite & Real Benchmarks for
 *                          `csrc/zcvid_quorum_spectral.h`.
 *
 * Strict ISO C11, ZERO malloc/free, ZERO <stdlib.h>, ZERO <math.h>, ZERO __int128.
 * Compiles cleanly with:
 *   -std=c11 -O3 -Wall -Wextra -Werror -Wpedantic -Wvla -Wshadow -Wunused-function -Wstrict-prototypes -UNDEBUG
 *   -std=c11 -O1 -g -DZC_QUORUM_FAST_SAN -fsanitize=address,undefined -fno-sanitize-recover=all -Wpedantic
 */

#include <assert.h>
#include <inttypes.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <time.h>

#include "zcvid_quorum_spectral.h"

/* ============================================================================
 * Deterministic PRNG (SplitMix64) & Portable ISO C11 Timer
 * ============================================================================ */

typedef struct TestRng {
    uint64_t state;
} TestRng;

static uint64_t rng_next_u64(TestRng *rng) {
    uint64_t z = (rng->state += 0x9E3779B97F4A7C15ULL);
    z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ULL;
    z = (z ^ (z >> 27)) * 0x94D049BB133111EBULL;
    return z ^ (z >> 31);
}

static double now_sec(void) {
    struct timespec ts;
    int ok = timespec_get(&ts, TIME_UTC);
    assert(ok == TIME_UTC);
    (void)ok;
    return (double)ts.tv_sec + ((double)ts.tv_nsec * 1e-9);
}

static volatile uint64_t g_bench_sink = 0ULL;
static volatile uint64_t g_zero_u64 = 0ULL;
static volatile uint16_t g_zero_u16 = 0u;
static volatile uint8_t  g_zero_u8 = 0u;

/* Static scratch matrices for n = 64 and n = 16 tests/benchmarks (0 heap). */
static uint64_t g_mat64[ZC_SPECTRAL_MAX_DIM * ZC_SPECTRAL_MAX_DIM];
static uint64_t g_vec64[ZC_SPECTRAL_MAX_DIM];
static uint64_t g_mat16[16u * 16u];
static uint64_t g_vec16[16u];
static uint64_t g_mat8[8u * 8u];
static uint64_t g_vec8[8u];

/* ============================================================================
 * TEST 1 — ZcQuorum11 Exhaustive Verification (H_11 \ {0}, 121 Quorums)
 * ============================================================================ */

static void test_quorum11_exhaustive(void) {
    size_t i;
    size_t j;
    size_t k;
    size_t p0 = 0u;
    size_t p1 = 0u;
    size_t member_hits = 0u;
    size_t full_member_hits = 0u;
    uint32_t m;

    assert(sizeof(ZC_QUORUM11_MASKS) == (size_t)(121u * 2u));
    assert(sizeof(ZC_QUORUM11_FULL_MASKS) == (size_t)(121u * 2u));

    /* 1a. Punctured/full table consistency, strict sorting, popcounts, (p0, p1) = (46, 75). */
    for (i = 0u; i < (size_t)ZC_QUORUM11_COUNT; ++i) {
        uint16_t q = zc_quorum11_mask(i);
        uint16_t f = zc_quorum11_full_mask(i);
        ZcQuorum11 qv = zc_quorum11_get(i);
        uint8_t qpop = zc_quorum11_size(q);
        uint8_t fpop = zc_quorum11_size(f);

        assert(qv.mask == q);
        assert((q >= 1u) && (q <= ZC_QUORUM11_MASK_MAX));
        assert((f >= 1u) && (f <= ZC_QUORUM11_FULL_MASK_MAX));
        assert(q == (uint16_t)(f >> 1));
        assert((qpop >= 4u) && (qpop <= 7u));
        assert((fpop == 5u) || (fpop == 7u));

        if ((f & 1u) == 0u) {
            ++p0;
        } else {
            ++p1;
        }
        if (i > 0u) {
            assert(zc_quorum11_mask(i - 1u) < q);
            assert(zc_quorum11_full_mask(i - 1u) < f);
        }
    }
    assert((p0 == 46u) && (p1 == 75u));
    assert(zc_quorum11_mask(121u) == 0u);
    assert(zc_quorum11_mask(9999u) == 0u);
    assert(zc_quorum11_full_mask(121u) == 0u);
    assert(zc_quorum11_get(121u).mask == 0u);

    /* 1b. ALL 121 * 121 = 14,641 pairs of H_11 \ {0} intersect (zero split-brain). */
    for (i = 0u; i < (size_t)ZC_QUORUM11_COUNT; ++i) {
        uint16_t a = zc_quorum11_mask(i);
        for (j = 0u; j < (size_t)ZC_QUORUM11_COUNT; ++j) {
            uint16_t b = zc_quorum11_mask(j);
            assert(zc_quorum11_intersects(a, b));
            assert(zc_quorum11_overlap(a, b) == (uint16_t)(a & b));
            assert(zc_quorum11_overlap(a, b) != 0u);
        }
    }

    /* Negative controls for disjoint masks. */
    assert(!zc_quorum11_intersects(0x000Fu, 0x00F0u));
    assert(!zc_quorum11_intersects(0u, 0x03FFu));
    assert(zc_quorum11_overlap(0x000Fu, 0x00F0u) == 0u);

    /* 1c. Exhaustive membership / binary search over all 65,536 uint16_t masks. */
    for (m = 0u; m <= 65535u; ++m) {
        uint16_t mask = (uint16_t)m;
        int idx = zc_quorum11_find(mask);
        bool mem = zc_quorum11_is_member(mask);
        int fidx = zc_quorum11_full_find(mask);
        bool fmem = zc_quorum11_full_is_member(mask);

        if (idx >= 0) {
            assert(mem);
            assert((size_t)idx < (size_t)ZC_QUORUM11_COUNT);
            assert(zc_quorum11_mask((size_t)idx) == mask);
            ++member_hits;
        } else {
            assert(!mem);
            assert(idx == -1);
        }

        if (fidx >= 0) {
            assert(fmem);
            assert((size_t)fidx < (size_t)ZC_QUORUM11_COUNT);
            assert(zc_quorum11_full_mask((size_t)fidx) == mask);
            ++full_member_hits;
        } else {
            assert(!fmem);
            assert(fidx == -1);
        }
    }
    assert(member_hits == (size_t)ZC_QUORUM11_COUNT);
    assert(full_member_hits == (size_t)ZC_QUORUM11_COUNT);

    /* 1d. Full H_11 is Sperner (7,260 pairs) and 3-sunflower-free (287,980 triples). */
    for (i = 0u; i < (size_t)ZC_QUORUM11_COUNT; ++i) {
        uint16_t a = ZC_QUORUM11_FULL_MASKS[i];
        for (j = i + 1u; j < (size_t)ZC_QUORUM11_COUNT; ++j) {
            uint16_t b = ZC_QUORUM11_FULL_MASKS[j];
            uint16_t ab = (uint16_t)(a & b);
            assert((ab != a) && (ab != b));
            for (k = j + 1u; k < (size_t)ZC_QUORUM11_COUNT; ++k) {
                uint16_t c = ZC_QUORUM11_FULL_MASKS[k];
                uint16_t ac = (uint16_t)(a & c);
                uint16_t bc = (uint16_t)(b & c);
                assert(!((ab == ac) && (ab == bc)));
            }
        }
    }

    printf("[PASS] Test 1 — ZcQuorum11: 121 quorums (242B), 14,641/14,641 pairs intersect, "
           "65,536-mask LUT/bsearch exact, H_11 Sperner & 3-SF (287,980 triples)\n");
}

/* ============================================================================
 * TEST 2 — ZcCodebookU8 Exhaustive Verification (U_8, 27-Byte 3-SF Codebook)
 * ============================================================================ */

static void test_codebook_u8_exhaustive(void) {
    size_t i;
    size_t j;
    size_t k;
    size_t member_hits = 0u;
    size_t pair67_cnt = 0u;
    size_t with6_cnt = 0u;
    size_t with7_cnt = 0u;
    size_t inv_cnt = 0u;
    uint32_t b;

    assert(sizeof(ZC_CODEBOOK_U8_MASKS) == 27u);
    assert(sizeof(ZC_CODEBOOK_U8_LUT) == 256u);

    /* 2a. Strict sorting, value accessors, and hemi-icosahedral 1+10+10+6 structure. */
    for (i = 0u; i < (size_t)ZC_CODEBOOK_U8_COUNT; ++i) {
        uint8_t s = zc_codebook_u8_mask(i);
        ZcCodebookU8 entry = zc_codebook_u8_get(i);
        assert(entry.mask == s);
        if (i > 0u) {
            assert(zc_codebook_u8_mask(i - 1u) < s);
        }
        if (s == (uint8_t)((1u << 6) | (1u << 7))) {
            ++pair67_cnt;
        } else if (((s >> 6) & 1u) && !((s >> 7) & 1u)) {
            assert(zc_quorum11_size((uint16_t)(s & 63u)) == 3u);
            ++with6_cnt;
        } else if (((s >> 7) & 1u) && !((s >> 6) & 1u)) {
            assert(zc_quorum11_size((uint16_t)(s & 63u)) == 3u);
            ++with7_cnt;
        } else {
            assert((s >> 6) == 0u);
            assert(zc_quorum11_size((uint16_t)s) == 5u);
            ++inv_cnt;
        }
    }
    assert((pair67_cnt == 1u) && (with6_cnt == 10u) &&
           (with7_cnt == 10u) && (inv_cnt == 6u));
    assert(zc_codebook_u8_mask(27u) == 0u);
    assert(zc_codebook_u8_get(27u).mask == 0u);

    /* 2b. Exhaustive O(1) LUT verification over all 256 byte values. */
    for (b = 0u; b < 256u; ++b) {
        uint8_t mask = (uint8_t)b;
        int idx = zc_codebook_u8_find(mask);
        bool mem = zc_codebook_u8_is_member(mask);
        if (idx >= 0) {
            assert(mem);
            assert((size_t)idx < (size_t)ZC_CODEBOOK_U8_COUNT);
            assert(zc_codebook_u8_mask((size_t)idx) == mask);
            ++member_hits;
        } else {
            assert(!mem);
            assert(idx == -1);
        }
    }
    assert(member_hits == (size_t)ZC_CODEBOOK_U8_COUNT);

    /* 2c. Exhaustive Sperner (351 pairs) & 3-SF (2,925 triples) over U_8. */
    for (i = 0u; i < (size_t)ZC_CODEBOOK_U8_COUNT; ++i) {
        uint8_t x = zc_codebook_u8_mask(i);
        assert(!zc_codebook_u8_is_sperner_pair(x, x));
        for (j = i + 1u; j < (size_t)ZC_CODEBOOK_U8_COUNT; ++j) {
            uint8_t y = zc_codebook_u8_mask(j);
            assert(zc_codebook_u8_is_sperner_pair(x, y));
            assert(zc_codebook_u8_is_sperner_pair(y, x));
            for (k = j + 1u; k < (size_t)ZC_CODEBOOK_U8_COUNT; ++k) {
                uint8_t z = zc_codebook_u8_mask(k);
                assert(zc_codebook_u8_check_no_3sunflower(x, y, z));
                assert(zc_codebook_u8_check_no_3sunflower(z, y, x));
            }
        }
    }

    /* 2d. Negative controls (Sperner violation & planted 3-sunflowers). */
    assert(!zc_codebook_u8_is_sperner_pair(0x03u, 0x07u));
    assert(!zc_codebook_u8_is_sperner_pair(0x07u, 0x03u));
    assert(!zc_codebook_u8_check_no_3sunflower(0x03u, 0x05u, 0x09u)); /* core {0} */
    assert(!zc_codebook_u8_check_no_3sunflower(0x01u, 0x02u, 0x04u)); /* empty core */
    assert(zc_codebook_u8_check_no_3sunflower(0x03u, 0x03u, 0x05u));  /* duplicate vacuous */

    printf("[PASS] Test 2 — ZcCodebookU8: 27B codebook (1+10+10+6), 256/256 O(1) LUT exact, "
           "351/351 Sperner pairs, 2,925/2,925 3-SF triples, negative controls rejected\n");
}

/* ============================================================================
 * TEST 3 — Portable ISO C11 128-Bit Unsigned Arithmetic Verification
 * ============================================================================ */

static void test_u128_arithmetic(void) {
    TestRng rng = { 0xC49A128BULL };
    size_t t;
    ZcU128 p;
    ZcU128 sum;
    uint64_t q = 0ULL;

    /* Boundary multiplications. */
    p = zc_u128_mul_u64(0ULL, UINT64_MAX);
    assert((p.hi == 0ULL) && (p.lo == 0ULL));

    p = zc_u128_mul_u64(UINT64_MAX, UINT64_MAX);
    /* (2^64 - 1)^2 = 2^128 - 2^65 + 1 = (2^64 - 2) * 2^64 + 1 */
    assert((p.hi == (UINT64_MAX - 1ULL)) && (p.lo == 1ULL));

    p = zc_u128_mul_u64(1ULL << 32, 1ULL << 32);
    assert((p.hi == 1ULL) && (p.lo == 0ULL));

    /* Checked addition overflow and non-overflow boundaries. */
    {
        ZcU128 max128 = { UINT64_MAX, UINT64_MAX };
        ZcU128 one128 = { 0ULL, 1ULL };
        ZcU128 carry_a = { 0ULL, UINT64_MAX };
        assert(!zc_u128_add_checked(max128, one128, &sum));
        assert(zc_u128_add_checked(carry_a, one128, &sum));
        assert((sum.hi == 1ULL) && (sum.lo == 0ULL));
    }

    /* Division boundary checks. */
    {
        ZcU128 n0 = { 0ULL, 12345ULL };
        ZcU128 ov = { 7ULL, 0ULL };
        assert(!zc_u128_div_u64_checked(n0, 0ULL, &q));
        assert(!zc_u128_div_u64_checked(ov, 7ULL, &q));
        assert(zc_u128_div_u64_checked(ov, 8ULL, &q));
        assert(q == (7ULL << 61));
    }

    /* 10,000 randomized exact division identity checks:
     * For random a, d > 0 and rem < d, (a * d + rem) / d == a. */
    for (t = 0u; t < 10000u; ++t) {
        uint64_t a = rng_next_u64(&rng);
        uint64_t d = rng_next_u64(&rng);
        uint64_t rem;
        ZcU128 num;
        ZcU128 rem128;
        if (d == 0ULL) {
            d = 1ULL;
        }
        rem = rng_next_u64(&rng) % d;
        num = zc_u128_mul_u64(a, d);
        rem128.hi = 0ULL;
        rem128.lo = rem;
        assert(zc_u128_add_checked(num, rem128, &num));
        assert(zc_u128_div_u64_checked(num, d, &q));
        assert(q == a);
    }

    printf("[PASS] Test 3 — Portable ISO C11 ZcU128: exact boundaries + 10,000 mul/add/div roundtrips\n");
}

/* ============================================================================
 * TEST 4 — Exact Integer Collatz-Wielandt Spectral Verifier & Witness Finder
 * ============================================================================ */

static void test_spectral_certificates(void) {
    /* 4a. Real C49a Block62 matrix: exact rho = 548431130896.26773... */
    {
        const uint64_t block62[4] = {
            275947560000ULL, 168365940900ULL,
            440987625000ULL, 275947560000ULL
        };
        const uint64_t v_c49a[2] = { 617893916ULL, 1000000000ULL };
        uint64_t v_found[2] = { 0ULL, 0ULL };

        /* Exact lower bound certificate R_lb = 548431130518 (exceeds UINT64_MAX intermediate!). */
        assert(zc_spectral_verify_lower_bound_u64(2u, block62, 548431130518ULL, v_c49a));
        /* Must reject a false lower bound strictly above true rho(M). */
        assert(!zc_spectral_verify_lower_bound_u64(2u, block62, 548431130897ULL, v_c49a));

        /* Exact contraction witness finder at ultra-tight 1.3e-12 spectral gap! */
        assert(zc_spectral_find_contraction_witness(2u, block62, 548431130897ULL, v_found, 64u));
        assert(zc_spectral_verify_contraction_u64(2u, block62, 548431130897ULL, v_found));

        /* Must reject denom = 548431130896 (< true rho = 548431130896.2677...). */
        assert(!zc_spectral_find_contraction_witness(2u, block62, 548431130896ULL, v_found, 64u));
    }

    /* 4b. Zero, nilpotent, extreme off-diagonal, asymmetric, and tight-gap matrices. */
    {
        const uint64_t m_zero[4] = { 0ULL, 0ULL, 0ULL, 0ULL };
        const uint64_t m_nilp[4] = { 0ULL, 1000ULL, 0ULL, 0ULL };
        const uint64_t m_huge_nilp[4] = { 0ULL, (1ULL << 60), 0ULL, 0ULL };
        const uint64_t m_upper4[16] = {
            0ULL, 50ULL, 100ULL, 200ULL,
            0ULL,  0ULL,  50ULL, 100ULL,
            0ULL,  0ULL,   0ULL,  50ULL,
            0ULL,  0ULL,   0ULL,   0ULL
        };
        const uint64_t m_asym2[4] = { 3ULL, 10ULL, 1ULL, 3ULL };
        const uint64_t m_tight2[4] = { 9990ULL, 20ULL, 5ULL, 9990ULL };
        const uint64_t m_asym3[9] = {
            5ULL, 20ULL, 10ULL,
            1ULL,  5ULL, 20ULL,
            0ULL,  1ULL,  5ULL
        };
        const uint64_t m_id2[4] = { 1ULL, 0ULL, 0ULL, 1ULL };
        uint64_t v4[4] = { 0ULL, 0ULL, 0ULL, 0ULL };

        assert(zc_spectral_find_contraction_witness(2u, m_zero, 1ULL, v4, 0u));
        assert(zc_spectral_verify_contraction_u64(2u, m_zero, 1ULL, v4));

        assert(zc_spectral_find_contraction_witness(2u, m_nilp, 1ULL, v4, 16u));
        assert(zc_spectral_verify_contraction_u64(2u, m_nilp, 1ULL, v4));

        assert(zc_spectral_find_contraction_witness(2u, m_huge_nilp, 1ULL, v4, 16u));
        assert(zc_spectral_verify_contraction_u64(2u, m_huge_nilp, 1ULL, v4));

        assert(zc_spectral_find_contraction_witness(4u, m_upper4, 1ULL, v4, 32u));
        assert(zc_spectral_verify_contraction_u64(4u, m_upper4, 1ULL, v4));

        /* rho(m_asym2) = 3 + sqrt(10) ~ 6.162. */
        assert(zc_spectral_find_contraction_witness(2u, m_asym2, 7ULL, v4, 64u));
        assert(zc_spectral_verify_contraction_u64(2u, m_asym2, 7ULL, v4));
        assert(!zc_spectral_find_contraction_witness(2u, m_asym2, 6ULL, v4, 64u));

        /* rho(m_tight2) = 10000 exactly. */
        assert(zc_spectral_find_contraction_witness(2u, m_tight2, 10001ULL, v4, 64u));
        assert(zc_spectral_verify_contraction_u64(2u, m_tight2, 10001ULL, v4));
        assert(!zc_spectral_find_contraction_witness(2u, m_tight2, 10000ULL, v4, 64u));

        /* rho(m_asym3) ~ 11.44. */
        assert(zc_spectral_find_contraction_witness(3u, m_asym3, 12ULL, v4, 64u));
        assert(zc_spectral_verify_contraction_u64(3u, m_asym3, 12ULL, v4));
        assert(!zc_spectral_find_contraction_witness(3u, m_asym3, 10ULL, v4, 64u));

        /* Identity with denom = 1 is NOT strictly contracting. */
        assert(!zc_spectral_find_contraction_witness(2u, m_id2, 1ULL, v4, 32u));
        assert(!zc_spectral_find_contraction_witness(2u, m_asym2, 7ULL, v4, 0u));
    }

    /* 4c. Max stack dimension n = 64 asymmetric tridiagonal matrix.
     * Diagonal = 10, superdiag = 2, subdiag = 1 -> similar to symmetric tridiag
     * with off-diag sqrt(2) -> exact rho = 10 + 2*sqrt(2)*cos(pi/65) ~ 12.825 < 13. */
    {
        size_t i;
        size_t j;
        for (i = 0u; i < (size_t)ZC_SPECTRAL_MAX_DIM; ++i) {
            for (j = 0u; j < (size_t)ZC_SPECTRAL_MAX_DIM; ++j) {
                uint64_t val = 0ULL;
                if (i == j) {
                    val = 10ULL;
                } else if (j == i + 1u) {
                    val = 2ULL;
                } else if (i == j + 1u) {
                    val = 1ULL;
                }
                g_mat64[(i * (size_t)ZC_SPECTRAL_MAX_DIM) + j] = val;
            }
            g_vec64[i] = 0ULL;
        }
        /* Interior row sums are 13, so uniform v=[1..1] fails for denom = 13! */
        assert(zc_spectral_find_contraction_witness(
            ZC_SPECTRAL_MAX_DIM, g_mat64, 13ULL, g_vec64, 128u));
        assert(zc_spectral_verify_contraction_u64(
            ZC_SPECTRAL_MAX_DIM, g_mat64, 13ULL, g_vec64));
        /* Spectral radius ~ 12.825 > 12, so denom = 12 must be rejected. */
        assert(!zc_spectral_find_contraction_witness(
            ZC_SPECTRAL_MAX_DIM, g_mat64, 12ULL, g_vec64, 128u));
    }

    /* 4d. Fail-closed validation: NULL, n=0, denom=0, v[i]=0, n>64, and 128-bit overflow. */
    {
        const uint64_t m_ov[4] = { UINT64_MAX, UINT64_MAX, UINT64_MAX, UINT64_MAX };
        const uint64_t v_ov[2] = { UINT64_MAX, UINT64_MAX };
        const uint64_t v_bad[2] = { 1ULL, 0ULL };
        const uint64_t v_ok[2] = { 1ULL, 1ULL };
        uint64_t v_out[2] = { 0ULL, 0ULL };

        assert(!zc_spectral_verify_contraction_u64(0u, m_ov, 1ULL, v_ok));
        assert(!zc_spectral_verify_contraction_u64(2u, m_ov, 0ULL, v_ok));
        assert(!zc_spectral_verify_contraction_u64(2u, NULL, 1ULL, v_ok));
        assert(!zc_spectral_verify_contraction_u64(2u, m_ov, 1ULL, NULL));
        assert(!zc_spectral_verify_contraction_u64(2u, m_ov, 1ULL, v_bad));
        assert(!zc_spectral_verify_contraction_u64(2u, m_ov, UINT64_MAX, v_ov));

        assert(!zc_spectral_verify_lower_bound_u64(0u, m_ov, 1ULL, v_ok));
        assert(!zc_spectral_verify_lower_bound_u64(2u, NULL, 1ULL, v_ok));
        assert(!zc_spectral_verify_lower_bound_u64(2u, m_ov, 1ULL, NULL));
        assert(!zc_spectral_verify_lower_bound_u64(2u, m_ov, 1ULL, v_bad));
        assert(!zc_spectral_verify_lower_bound_u64(2u, m_ov, 1ULL, v_ov));

        assert(!zc_spectral_find_contraction_witness(0u, m_ov, 1ULL, v_out, 16u));
        assert(!zc_spectral_find_contraction_witness(65u, g_mat64, 14ULL, g_vec64, 16u));
        assert(!zc_spectral_find_contraction_witness(2u, m_ov, 0ULL, v_out, 16u));
        assert(!zc_spectral_find_contraction_witness(2u, NULL, 1ULL, v_out, 16u));
        assert(!zc_spectral_find_contraction_witness(2u, m_ov, 1ULL, NULL, 16u));
    }

    printf("[PASS] Test 4 — Spectral Verifier: Block62 lower-bound + 1.3e-12 contraction gap, "
           "nilpotent/2^60/64x64 tridiag certified, fail-closed overflow & arg checks\n");
}

/* ============================================================================
 * Real Benchmarks (structured `BENCH|name|latency|throughput|notes`)
 * ============================================================================ */

static void run_benchmarks(void) {
#ifdef ZC_QUORUM_FAST_SAN
    const size_t q_reps = 20u;
    const size_t bsearch_reps = 200u;
    const size_t lut_reps = 2000u;
    const size_t sf3_reps = 50u;
    const size_t spec2_reps = 20000u;
    const size_t spec16_reps = 2000u;
    const size_t find8_reps = 200u;
#else
    const size_t q_reps = 2000u;
    const size_t bsearch_reps = 40000u;
    const size_t lut_reps = 400000u;
    const size_t sf3_reps = 4000u;
    const size_t spec2_reps = 4000000u;
    const size_t spec16_reps = 200000u;
    const size_t find8_reps = 10000u;
#endif
    double t0;
    double elapsed;
    uint64_t acc = 0ULL;
    size_t r;
    size_t i;
    size_t j;
    size_t k;

    /* Bench 1: Quorum11 1-instruction overlap across all 14,641 pairs. */
    {
        uint16_t q_live[ZC_QUORUM11_COUNT];
        for (i = 0u; i < (size_t)ZC_QUORUM11_COUNT; ++i) {
            q_live[i] = (uint16_t)(ZC_QUORUM11_MASKS[i] ^ g_zero_u16);
        }
        t0 = now_sec();
        for (r = 0u; r < q_reps; ++r) {
            uint16_t salt = g_zero_u16;
            for (i = 0u; i < (size_t)ZC_QUORUM11_COUNT; ++i) {
                uint16_t a = (uint16_t)(q_live[i] ^ salt);
                for (j = 0u; j < (size_t)ZC_QUORUM11_COUNT; ++j) {
                    acc += zc_quorum11_intersects(a, q_live[j]) ? 1ULL : 0ULL;
                }
            }
        }
        elapsed = now_sec() - t0;
        {
            double ops = (double)q_reps * 14641.0;
            double ns_op = (elapsed * 1e9) / ops;
            double mops = (ops / (elapsed > 1e-12 ? elapsed : 1e-12)) / 1e6;
            printf("BENCH|Quorum11 1-instr overlap|%.2f ns/op|%.1f Mops/s|121x121=14,641 pairs (242B L1)\n",
                   ns_op, mops);
        }
    }

    /* Bench 2: Quorum11 binary-search lookup (121 hits + 121 misses per rep). */
    t0 = now_sec();
    for (r = 0u; r < bsearch_reps; ++r) {
        uint16_t salt = g_zero_u16;
        for (i = 0u; i < (size_t)ZC_QUORUM11_COUNT; ++i) {
            uint16_t m = (uint16_t)(ZC_QUORUM11_MASKS[i] ^ salt);
            acc += (uint64_t)(zc_quorum11_find(m) >= 0 ? 1 : 0);
            acc += (uint64_t)(zc_quorum11_find((uint16_t)(m ^ 1023u)) >= 0 ? 1 : 0);
        }
    }
    elapsed = now_sec() - t0;
    {
        double ops = (double)bsearch_reps * 242.0;
        double ns_op = (elapsed * 1e9) / ops;
        double mops = (ops / (elapsed > 1e-12 ? elapsed : 1e-12)) / 1e6;
        printf("BENCH|Quorum11 bsearch lookup|%.2f ns/op|%.1f Mops/s|O(log 121) sorted 10-bit table\n",
               ns_op, mops);
    }

    /* Bench 3: CodebookU8 O(1) LUT lookup over all 256 bytes (data-dependent stream). */
    t0 = now_sec();
    {
        uint8_t cur = (uint8_t)(0x3Au ^ g_zero_u8);
        for (r = 0u; r < lut_reps; ++r) {
            for (i = 0u; i < 256u; ++i) {
                int idx = zc_codebook_u8_find(cur);
                acc += (uint64_t)(idx + 1);
                cur = (uint8_t)(cur + 17u + (uint8_t)(idx & 1));
            }
        }
        acc += (uint64_t)cur;
    }
    elapsed = now_sec() - t0;
    {
        double ops = (double)lut_reps * 256.0;
        double ns_op = (elapsed * 1e9) / ops;
        double mops = (ops / (elapsed > 1e-12 ? elapsed : 1e-12)) / 1e6;
        printf("BENCH|CodebookU8 O(1) LUT find|%.2f ns/op|%.1f Mops/s|27B codebook + 256B L1 LUT\n",
               ns_op, mops);
    }

    /* Bench 4: CodebookU8 3-sunflower triple check over all 2,925 triples. */
    {
        uint8_t u8_live[ZC_CODEBOOK_U8_COUNT];
        for (i = 0u; i < (size_t)ZC_CODEBOOK_U8_COUNT; ++i) {
            u8_live[i] = (uint8_t)(ZC_CODEBOOK_U8_MASKS[i] ^ g_zero_u8);
        }
        t0 = now_sec();
        for (r = 0u; r < sf3_reps; ++r) {
            uint8_t salt = g_zero_u8;
            for (i = 0u; i < (size_t)ZC_CODEBOOK_U8_COUNT; ++i) {
                uint8_t a = (uint8_t)(u8_live[i] ^ salt);
                for (j = i + 1u; j < (size_t)ZC_CODEBOOK_U8_COUNT; ++j) {
                    uint8_t b = u8_live[j];
                    for (k = j + 1u; k < (size_t)ZC_CODEBOOK_U8_COUNT; ++k) {
                        acc += zc_codebook_u8_check_no_3sunflower(a, b, u8_live[k]) ? 1ULL : 0ULL;
                    }
                }
            }
        }
        elapsed = now_sec() - t0;
        {
            double ops = (double)sf3_reps * 2925.0;
            double ns_op = (elapsed * 1e9) / ops;
            double mops = (ops / (elapsed > 1e-12 ? elapsed : 1e-12)) / 1e6;
            printf("BENCH|CodebookU8 3-SF check|%.2f ns/op|%.1f Mops/s|C(27,3)=2,925 triples\n",
                   ns_op, mops);
        }
    }

    /* Bench 5: Exact 2x2 Block62 Collatz-Wielandt lower-bound verify. */
    {
        uint64_t block62[4] = {
            275947560000ULL, 168365940900ULL,
            440987625000ULL, 275947560000ULL
        };
        uint64_t v_c49a[2] = { 617893916ULL, 1000000000ULL };
        block62[0] += g_zero_u64;
        v_c49a[0] += g_zero_u64;
        t0 = now_sec();
        for (r = 0u; r < spec2_reps; ++r) {
            uint64_t r_lb = 548431130518ULL - (uint64_t)(r & 15u);
            acc += zc_spectral_verify_lower_bound_u64(
                2u, block62, r_lb, v_c49a) ? 1ULL : 0ULL;
        }
        elapsed = now_sec() - t0;
        {
            double ops = (double)spec2_reps;
            double ns_op = (elapsed * 1e9) / ops;
            double mops = (ops / (elapsed > 1e-12 ? elapsed : 1e-12)) / 1e6;
            printf("BENCH|Spectral verify 2x2|%.2f ns/op|%.1f Mops/s|Exact ZcU128 Block62 cert (0 floats)\n",
                   ns_op, mops);
        }
    }

    /* Bench 6: Exact 16x16 contraction verification. */
    for (i = 0u; i < 16u; ++i) {
        for (j = 0u; j < 16u; ++j) {
            uint64_t val = 0ULL;
            if (i == j) {
                val = 10ULL;
            } else if (j == i + 1u) {
                val = 4ULL;
            } else if (i == j + 1u) {
                val = 1ULL;
            }
            g_mat16[(i * 16u) + j] = val;
        }
    }
    assert(zc_spectral_find_contraction_witness(16u, g_mat16, 14ULL, g_vec16, 128u));
    g_mat16[0] += g_zero_u64;
    t0 = now_sec();
    for (r = 0u; r < spec16_reps; ++r) {
        uint64_t denom = 14ULL + (uint64_t)(r & 3u);
        acc += zc_spectral_verify_contraction_u64(16u, g_mat16, denom, g_vec16) ? 1ULL : 0ULL;
    }
    elapsed = now_sec() - t0;
    {
        double ops = (double)spec16_reps;
        double ns_op = (elapsed * 1e9) / ops;
        double mops = (ops / (elapsed > 1e-12 ? elapsed : 1e-12)) / 1e6;
        printf("BENCH|Spectral verify 16x16|%.2f ns/op|%.1f Mops/s|256 ZcU128 MACs, 0 floats\n",
               ns_op, mops);
    }

    /* Bench 7: Exact 8x8 witness synthesis + certification (stack-only). */
    for (i = 0u; i < 8u; ++i) {
        for (j = 0u; j < 8u; ++j) {
            uint64_t val = 0ULL;
            if (i == j) {
                val = 10ULL;
            } else if (j == i + 1u) {
                val = 4ULL;
            } else if (i == j + 1u) {
                val = 1ULL;
            }
            g_mat8[(i * 8u) + j] = val;
        }
    }
    g_mat8[0] += g_zero_u64;
    t0 = now_sec();
    for (r = 0u; r < find8_reps; ++r) {
        uint64_t denom = 14ULL + (uint64_t)(r & 3u);
        acc += zc_spectral_find_contraction_witness(8u, g_mat8, denom, g_vec8, 64u) ? 1ULL : 0ULL;
    }
    elapsed = now_sec() - t0;
    {
        double ops = (double)find8_reps;
        double ns_op = (elapsed * 1e9) / ops;
        double mops = (ops / (elapsed > 1e-12 ? elapsed : 1e-12)) / 1e6;
        printf("BENCH|Spectral find witness 8x8|%.2f ns/op|%.2f Mops/s|Gauss-Seidel + exact cert (0 malloc)\n",
               ns_op, mops);
    }

    g_bench_sink = acc;
}

/* ============================================================================
 * TEST 5 (Wave 2) — Exact Integer Byzantine Spectral Stability (2b < mu_2, 4b < mu_2)
 * ============================================================================ */

static void test_byzantine_spectral_stability(void) {
    /* 5a. Complete graph K_10: exact mu_2(K_10) = 10 */
    {
        uint64_t k10[10u * 10u];
        size_t i;
        size_t j;
        ZcByzSpectralResult res;
        for (i = 0u; i < 10u; ++i) {
            for (j = 0u; j < 10u; ++j) {
                k10[(i * 10u) + j] = (i == j) ? 0ULL : 1ULL;
            }
        }
        /* b = 2: 2b = 4 < 10 (nec OK) AND 4b = 8 < 10 (robust agg OK!) */
        assert(zc_quorum_verify_spectral_stability(10u, k10, 2ULL, &res));
        assert(res.graph_valid && res.exact_certified);
        assert(res.necessary_ok && res.robust_agg_ok);
        assert(res.mu2_floor_lb == 10ULL);

        /* b = 4: 2b = 8 < 10 (nec OK), 4b = 16 >= 10 (robust agg FALSE!) */
        assert(zc_quorum_verify_spectral_stability(10u, k10, 4ULL, &res));
        assert(res.necessary_ok && !res.robust_agg_ok);

        /* b = 5: 2b = 10 >= 10 (nec FALSE!) */
        assert(!zc_quorum_verify_spectral_stability(10u, k10, 5ULL, &res));
        assert(!res.necessary_ok && !res.robust_agg_ok);
    }

    /* 5b. Complete bipartite graph K_{5,5}: exact mu_2 = 5 */
    {
        uint64_t k55[10u * 10u];
        size_t i;
        size_t j;
        ZcByzSpectralResult res;
        for (i = 0u; i < 10u; ++i) {
            for (j = 0u; j < 10u; ++j) {
                bool same_side = ((i < 5u) == (j < 5u));
                k55[(i * 10u) + j] = same_side ? 0ULL : 1ULL;
            }
        }
        /* b = 1: 2b = 2 < 5, 4b = 4 < 5 (BOTH OK!) */
        assert(zc_quorum_verify_spectral_stability(10u, k55, 1ULL, &res));
        assert(res.necessary_ok && res.robust_agg_ok && res.mu2_floor_lb == 5ULL);

        /* b = 2: 2b = 4 < 5 (nec OK), 4b = 8 >= 5 (robust FALSE!) */
        assert(zc_quorum_verify_spectral_stability(10u, k55, 2ULL, &res));
        assert(res.necessary_ok && !res.robust_agg_ok);

        /* b = 3: 2b = 6 >= 5 (BOTH FALSE!) */
        assert(!zc_quorum_verify_spectral_stability(10u, k55, 3ULL, &res));
        assert(!res.necessary_ok && !res.robust_agg_ok);
    }

    /* 5c. Cycle C_6: exact mu_2(C_6) = 1 */
    {
        uint64_t c6[6u * 6u];
        size_t i;
        size_t j;
        ZcByzSpectralResult res;
        for (i = 0u; i < 6u; ++i) {
            for (j = 0u; j < 6u; ++j) {
                c6[(i * 6u) + j] = 0ULL;
            }
        }
        for (i = 0u; i < 6u; ++i) {
            size_t nxt = (i + 1u) % 6u;
            c6[(i * 6u) + nxt] = 1ULL;
            c6[(nxt * 6u) + i] = 1ULL;
        }
        /* b = 0: 0 < 1 (OK); b = 1: 2 >= 1 (FAIL) */
        assert(zc_quorum_verify_spectral_stability(6u, c6, 0ULL, &res));
        assert(res.necessary_ok && res.robust_agg_ok && res.mu2_floor_lb == 1ULL);
        assert(!zc_quorum_verify_spectral_stability(6u, c6, 1ULL, &res));
        assert(!res.necessary_ok);

        /* Rayleigh witness x = [1, 1, 0, -1, -1, 0] gives x^T L x = 4, x^T x = 4 => mu_2 <= 1 */
        {
            const int64_t x_fiedler[6] = { 1, 1, 0, -1, -1, 0 };
            assert(zc_quorum_rayleigh_disprove_mu2_gt(6u, c6, x_fiedler, 1ULL));
            assert(!zc_quorum_rayleigh_disprove_mu2_gt(6u, c6, x_fiedler, 0ULL));
        }
    }

    /* 5d. Disconnected K_4 U K_4: exact mu_2 = 0 (fails even for b = 0!) */
    {
        uint64_t disc[8u * 8u];
        size_t i;
        size_t j;
        ZcByzSpectralResult res;
        for (i = 0u; i < 8u; ++i) {
            for (j = 0u; j < 8u; ++j) {
                bool same_comp = ((i < 4u) == (j < 4u));
                disc[(i * 8u) + j] = (same_comp && i != j) ? 1ULL : 0ULL;
            }
        }
        assert(!zc_quorum_verify_spectral_stability(8u, disc, 0ULL, &res));
        assert(res.graph_valid && res.exact_certified && !res.necessary_ok && res.mu2_floor_lb == 0ULL);

        /* Rayleigh witness x = [1,1,1,1,-1,-1,-1,-1] gives x^T L x = 0 <= 0 */
        {
            const int64_t x_cut[8] = { 1, 1, 1, 1, -1, -1, -1, -1 };
            assert(zc_quorum_rayleigh_disprove_mu2_gt(8u, disc, x_cut, 0ULL));
        }
    }

    printf("[PASS] Test 5 — Exact Integer Byzantine Spectral Stability: "
           "K_10 (mu2=10), K_{5,5} (mu2=5), C_6 (mu2=1), K_4 U K_4 (mu2=0) verified (0 floats)\n");
}

/* ============================================================================
 * TEST 6 (Wave 3) — eAVID Verify-Before-Decode Redundancy Planner (4x -> 1.5x)
 * ============================================================================ */

static void test_eavid_redundancy_planner(void) {
    /* 6a. Compare all 3 regimes for f = 10:
     *   - Algebraic-only requires n >= 4f+1 = 41 (n=31 rejected!), k = n - 3f = 11 (~3.73x -> 4x)
     *   - Verified AVID works at n = 3f+1 = 31: k = n - 2f = f+1 = 11 (~2.82x -> 3x)
     *   - Optimistic eAVID works at n = 3f+1 = 31: k = 2f+1 = 21 (1.476x <= 1.5x!),
     *     with automatic fallback k_fallback = f+1 = 11 on adversarial epochs. */
    {
        ZcEavidPlan p_alg_31  = zc_eavid_plan_params(31u, 10u, false, false);
        ZcEavidPlan p_alg_41  = zc_eavid_plan_params(41u, 10u, false, false);
        ZcEavidPlan p_avid_31 = zc_eavid_plan_params(31u, 10u, true,  false);
        ZcEavidPlan p_eavid   = zc_eavid_plan_params(31u, 10u, true,  true);
        ZcEavidPlan p_bad_opt = zc_eavid_plan_params(41u, 10u, false, true);
        bool use_fb = false;

        /* Algebraic-only cannot sustain BFT quorum at n = 3f+1 = 31 */
        assert(!p_alg_31.valid);
        assert(p_alg_31.mode == ZC_EAVID_MODE_INVALID);
        assert(p_alg_31.min_n_required == 41u);
        assert(p_alg_31.k_algebraic_max == 1u);
        assert(p_alg_31.k_verified_max == 11u);

        /* Optimistic mode without pre-decode verification is rejected fail-closed */
        assert(!p_bad_opt.valid);

        /* Algebraic-only at n = 4f+1 = 41 */
        assert(p_alg_41.valid && p_alg_41.mode == ZC_EAVID_MODE_ALGEBRAIC_ONLY);
        assert(p_alg_41.k_active == 11u && p_alg_41.k_fallback == 11u);
        assert(p_alg_41.quorum_chunks == 31u);
        assert(p_alg_41.expansion_milli == 3727u); /* 41000 / 11 = 3727 (~3.73x) */

        /* Verified AVID at n = 3f+1 = 31: Singleton jump k = n - 2f = f + 1 = 11 */
        assert(p_avid_31.valid && p_avid_31.mode == ZC_EAVID_MODE_VERIFIED_AVID);
        assert(p_avid_31.k_active == 11u && p_avid_31.k_fallback == 11u);
        assert(p_avid_31.parity_chunks == 20u);
        assert(p_avid_31.expansion_milli == 2818u); /* 31000 / 11 = 2818 (~2.82x) */

        /* Optimistic eAVID at n = 3f+1 = 31: k = 2f+1 = 21, exact 2*n <= 3*k (<= 1.5x!) */
        assert(p_eavid.valid && p_eavid.mode == ZC_EAVID_MODE_OPTIMISTIC_EAVID);
        assert(p_eavid.k_active == 21u && p_eavid.k_fallback == 11u);
        assert(p_eavid.parity_chunks == 10u);
        assert(p_eavid.expansion_milli == 1476u); /* 31000 / 21 = 1476 <= 1500 (1.5x!) */
        assert((2u * p_eavid.n) <= (3u * p_eavid.k_active));

        /* Healthy epoch: 21 verified, 0 rejected -> optimistic decode (no fallback) */
        assert(zc_eavid_verify_chunk_budget(&p_eavid, 21u, 0u, &use_fb));
        assert(!use_fb);

        /* Adversarial epoch: 1 Byzantine chunk rejected before decode, 15 verified -> automatic fallback! */
        assert(zc_eavid_verify_chunk_budget(&p_eavid, 15u, 1u, &use_fb));
        assert(use_fb);

        /* Insufficient verified chunks (< f+1 = 11) -> fail-closed false! */
        assert(!zc_eavid_verify_chunk_budget(&p_eavid, 10u, 5u, &use_fb));

        /* Over-count (> n) -> fail-closed false! */
        assert(!zc_eavid_verify_chunk_budget(&p_eavid, 25u, 10u, &use_fb));
    }

    /* 6b. Sweep f = 1 .. 64 at n = 3f+1 vs n = 4f+1 verifying exact integer bounds */
    {
        uint32_t f;
        for (f = 1u; f <= 64u; ++f) {
            uint32_t n3 = (3u * f) + 1u;
            uint32_t n4 = (4u * f) + 1u;
            ZcEavidPlan p_alg  = zc_eavid_plan_params(n4, f, false, false);
            ZcEavidPlan p_avid = zc_eavid_plan_params(n3, f, true,  false);
            ZcEavidPlan p_opt  = zc_eavid_plan_params(n3, f, true,  true);

            assert(p_alg.valid && p_avid.valid && p_opt.valid);
            /* Singleton jump at same n = 3f+1: k_verified_max - k_algebraic_max == f */
            assert((p_avid.k_verified_max - p_avid.k_algebraic_max) == f);
            /* Optimistic eAVID exact expansion <= 1.5x (2*n <= 3*k) for EVERY f >= 1! */
            assert((2u * p_opt.n) <= (3u * p_opt.k_active));
            assert(p_opt.expansion_milli <= 1500u);
            assert(p_opt.k_active == ((2u * f) + 1u));
            assert(p_opt.k_fallback == (f + 1u));
            /* Strictly lower expansion: optimistic < verified AVID < algebraic-only */
            assert(p_opt.expansion_milli < p_avid.expansion_milli);
            assert(p_avid.expansion_milli < p_alg.expansion_milli);
        }
    }

    /* 6c. Edge cases: f=0, n=0, overflow f */
    {
        ZcEavidPlan p_f0   = zc_eavid_plan_params(4u, 0u, true, true);
        ZcEavidPlan p_n0   = zc_eavid_plan_params(0u, 0u, true, false);
        ZcEavidPlan p_ov   = zc_eavid_plan_params(100u, UINT32_MAX, true, true);
        assert(p_f0.valid && p_f0.k_active == 4u && p_f0.expansion_milli == 1000u);
        assert(!p_n0.valid);
        assert(!p_ov.valid);
    }

    printf("[PASS] Test 6 — eAVID Verify-Before-Decode Planner: Algebraic (~4x, n>=4f+1) vs "
           "Verified AVID (~3x, k=f+1) vs Optimistic eAVID (<=1.5x, k=2f+1 + fallback) exact (0 floats)\n");
}

int main(void) {
    test_quorum11_exhaustive();
    test_codebook_u8_exhaustive();
    test_u128_arithmetic();
    test_spectral_certificates();
    test_byzantine_spectral_stability();
    test_eavid_redundancy_planner();
    run_benchmarks();
    printf("[PASS] All quorum/codebook/spectral C11 tests completed (sink=%" PRIu64 ").\n",
           (uint64_t)g_bench_sink);
    return 0;
}
