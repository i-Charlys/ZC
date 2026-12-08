/*
 * test_magic_div_simd.c — Brique 11 Exhaustive Verification & Micro-Benchmark
 *
 * Verifies:
 *   Suite 1: Exact Lean 4 protocol constant table parity (d = 3,5,7,12,14,60,100,1000,1200,1404)
 *   Suite 2: Exhaustive boundary + worst-case cliff + 100,000+ PRNG inputs across ALL
 *            d in {1..1000, 1200, 1404, 65535, 65537, 1000000, 2^31-1, 2^31, 2^31+1, 2^32-2, 2^32-1}
 *            comparing scalar, u32x4, u32x8, and buffer div/mod/divmod against hardware `/` and `%`
 *   Suite 3: Odd/tail buffer lengths (0..33, 1023..1025) & in-place (src == dst) aliasing safety
 *   Suite 4: SIMD rANS / Bucket heterogeneous multi-divisor vectorizers (u32x4 & u32x8)
 *            mixing d = 1, power-of-2, mul-shift, and 33-bit add-shift lanes simultaneously
 *   Suite 5: Host CPU micro-benchmark (SIMD magic div/mod/divmod vs runtime hardware `x / d`, `x % d`)
 *
 * Zero heap allocations (`malloc`/`calloc`/`realloc`/`free` never called).
 */

#include <assert.h>
#include <stdalign.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <time.h>

#include "zcvid_magic_div_simd.h"

/* =========================================================================
 * Deterministic xorshift64* PRNG & C11 monotonic-style wall timer
 * ========================================================================= */

static uint64_t rng_next_u64(uint64_t *state) {
    uint64_t x = *state;
    x ^= x >> 12u;
    x ^= x << 25u;
    x ^= x >> 27u;
    *state = x;
    return x * 2685821657736338717ULL;
}

static uint32_t rng_next_u32(uint64_t *state) {
    return (uint32_t)(rng_next_u64(state) >> 32u);
}

static double now_sec(void) {
    struct timespec ts;
    (void)timespec_get(&ts, TIME_UTC);
    return (double)ts.tv_sec + (double)ts.tv_nsec * 1e-9;
}

/* Prevent GCC from constant-folding the baseline divisor or dead-code eliminating loops. */
static volatile uint32_t g_sink_u32 = 0u;
static volatile uint32_t g_runtime_div_guard = 0u;

/* Static zero-heap test & benchmark buffers */
#define TEST_BUF_LEN 4096u
#define BENCH_BUF_LEN 65536u

static _Alignas(32) uint32_t g_in_buf[TEST_BUF_LEN];
static _Alignas(32) uint32_t g_q_buf[TEST_BUF_LEN];
static _Alignas(32) uint32_t g_r_buf[TEST_BUF_LEN];
static _Alignas(32) uint32_t g_q2_buf[TEST_BUF_LEN];
static _Alignas(32) uint32_t g_r2_buf[TEST_BUF_LEN];
static _Alignas(32) uint32_t g_inplace_buf[TEST_BUF_LEN];

static _Alignas(32) uint32_t g_bench_src[BENCH_BUF_LEN];
static _Alignas(32) uint32_t g_bench_q[BENCH_BUF_LEN];
static _Alignas(32) uint32_t g_bench_r[BENCH_BUF_LEN];

/* =========================================================================
 * Suite 1: Exact Parity with Lean 4 `cert_magicInit_protocol_table`
 * ========================================================================= */

static void suite_1_lean_protocol_table(void) {
    typedef struct {
        uint32_t d;
        uint32_t mult;
        uint32_t shift;
        uint32_t is_add_shift;
    } ExpectedCert;

    static const ExpectedCert kTable[] = {
        {    1u,          0u,  0u, 0u },
        {    2u, 0x80000000u,  0u, 0u },
        {    3u, 2863311531u,  1u, 0u },
        {    4u, 0x80000000u,  1u, 0u },
        {    5u, 3435973837u,  2u, 0u },
        {    7u,  613566757u,  3u, 1u },
        {   12u, 2863311531u,  3u, 0u },
        {   14u,  613566757u,  4u, 1u },
        {   60u, 2290649225u,  5u, 0u },
        {  100u, 2748779070u,  6u, 0u },
        { 1000u, 2199023256u,  9u, 0u },
        { 1200u, 3665038760u, 10u, 0u },
        { 1404u, 1970056225u, 11u, 1u }
    };

    const size_t n_cert = sizeof(kTable) / sizeof(kTable[0]);
    for (size_t i = 0u; i < n_cert; ++i) {
        ZcMagicU32 m = zc_magic_u32_init(kTable[i].d);
        assert(m.d == kTable[i].d);
        assert(m.mult == kTable[i].mult);
        assert(m.shift == kTable[i].shift);
        assert(m.is_add_shift == kTable[i].is_add_shift);
    }

    /* Sentinel behavior for d == 0 */
    ZcMagicU32 m0 = zc_magic_u32_init(0u);
    assert(m0.d == 0u && m0.mult == 0u && m0.shift == 0u && m0.is_add_shift == 0u);

    printf("[PASS] Suite 1: Lean 4 protocol divisor certificate parity (%zu exact entries)\n", n_cert);
}

/* =========================================================================
 * Suite 2: Exhaustive Boundary + Cliff + 100,000+ PRNG Verification
 * ========================================================================= */

static void check_divisor_exhaustive(uint32_t d, uint64_t *rng, size_t n_rand, uint64_t *total_checks) {
    ZcMagicU32 m = zc_magic_u32_init(d);
    assert(m.d == d);
    if (d >= 2u) {
        if (m.is_add_shift != 0u) {
            assert(m.shift >= 1u && m.shift <= 32u);
        } else {
            assert(m.shift <= 31u);
        }
    }

    /* Build boundary + rounding-cliff input array */
    uint32_t edges[32];
    size_t n_edges = 0u;
    edges[n_edges++] = 0u;
    edges[n_edges++] = 1u;
    edges[n_edges++] = 2u;
    edges[n_edges++] = (d >= 2u) ? (d - 2u) : 0u;
    edges[n_edges++] = (d >= 1u) ? (d - 1u) : 0u;
    edges[n_edges++] = d;
    edges[n_edges++] = (d < UINT32_MAX) ? (d + 1u) : UINT32_MAX;
    edges[n_edges++] = (d <= UINT32_MAX / 2u) ? (2u * d - 1u) : UINT32_MAX;
    edges[n_edges++] = (d <= UINT32_MAX / 2u) ? (2u * d) : UINT32_MAX;
    edges[n_edges++] = 65535u;
    edges[n_edges++] = 65536u;
    edges[n_edges++] = 0x7FFFFFFFu;
    edges[n_edges++] = 0x80000000u;
    edges[n_edges++] = 0x80000001u;
    edges[n_edges++] = UINT32_MAX - 2u;
    edges[n_edges++] = UINT32_MAX - 1u;
    edges[n_edges++] = UINT32_MAX;

    /* Worst-case GM rounding cliff: largest x = q*d + (d - 1) <= UINT32_MAX */
    uint32_t rem_max = UINT32_MAX % d;
    uint32_t mult_max = UINT32_MAX - rem_max;
    edges[n_edges++] = mult_max;
    if (mult_max >= 1u) {
        edges[n_edges++] = mult_max - 1u;
    }
    if (mult_max >= d) {
        edges[n_edges++] = mult_max - d;
    }
    if (mult_max >= d + 1u) {
        edges[n_edges++] = mult_max - d - 1u;
    }

    size_t total = n_edges + n_rand;
    assert(total <= TEST_BUF_LEN);
    for (size_t i = 0u; i < n_edges; ++i) {
        g_in_buf[i] = edges[i];
    }
    for (size_t i = 0u; i < n_rand; ++i) {
        g_in_buf[n_edges + i] = rng_next_u32(rng);
    }

    /* 1. Verify scalar div, mod, divmod */
    for (size_t i = 0u; i < total; ++i) {
        uint32_t x = g_in_buf[i];
        uint32_t eq = x / d;
        uint32_t er = x % d;
        uint32_t sq = zc_magic_u32_div(x, m);
        uint32_t sr = zc_magic_u32_mod(x, m);
        uint32_t dmr = 0u;
        uint32_t dmq = zc_magic_u32_divmod(x, m, &dmr);
        assert(sq == eq);
        assert(sr == er);
        assert(dmq == eq);
        assert(dmr == er);
    }

    /* 2. Verify u32x4 and u32x8 direct vector primitives */
    for (size_t i = 0u; i + 4u <= total; i += 4u) {
        ZcU32x4 vx;
        memcpy(vx.v, g_in_buf + i, sizeof(vx.v));
        ZcU32x4 vq = zc_magic_u32_div_4(vx, m);
        ZcU32x4 vr = zc_magic_u32_mod_4(vx, m);
        for (size_t k = 0u; k < 4u; ++k) {
            assert(vq.v[k] == vx.v[k] / d);
            assert(vr.v[k] == vx.v[k] % d);
        }
    }
    for (size_t i = 0u; i + 8u <= total; i += 8u) {
        ZcU32x8 vx;
        memcpy(vx.v, g_in_buf + i, sizeof(vx.v));
        ZcU32x8 vq = zc_magic_u32_div_8(vx, m);
        ZcU32x8 vr = zc_magic_u32_mod_8(vx, m);
        for (size_t k = 0u; k < 8u; ++k) {
            assert(vq.v[k] == vx.v[k] / d);
            assert(vr.v[k] == vx.v[k] % d);
        }
    }

    /* 3. Verify SIMD buffer div, mod, and simultaneous divmod */
    zc_magic_u32_div_buf(g_in_buf, g_q_buf, total, m);
    zc_magic_u32_mod_buf(g_in_buf, g_r_buf, total, m);
    zc_magic_u32_divmod_buf(g_in_buf, g_q2_buf, g_r2_buf, total, m);
    for (size_t i = 0u; i < total; ++i) {
        uint32_t eq = g_in_buf[i] / d;
        uint32_t er = g_in_buf[i] % d;
        assert(g_q_buf[i] == eq);
        assert(g_r_buf[i] == er);
        assert(g_q2_buf[i] == eq);
        assert(g_r2_buf[i] == er);
    }

    *total_checks += (uint64_t)total;
}

static void suite_2_exhaustive_divisors(void) {
    uint64_t rng = 0x9E3779B97F4A7C15ULL;
    uint64_t total_checks = 0u;
    size_t divisor_count = 0u;

    /* ALL divisors d in {1..1000} (128 PRNG + ~21 boundary values each => ~149,000 checks) */
    for (uint32_t d = 1u; d <= 1000u; ++d) {
        check_divisor_exhaustive(d, &rng, 128u, &total_checks);
        ++divisor_count;
    }

    /* Special protocol, Mersenne, power-of-2-adjacent, and huge divisors up to 2^32 - 1 */
    static const uint32_t kSpecialDivisors[] = {
        1200u, 1404u, 2047u, 2048u, 2049u, 65535u, 65536u, 65537u,
        1000000u, 0x7FFFFFFEu, 0x7FFFFFFFu, 0x80000000u, 0x80000001u,
        0xC0000000u, 0xE0000000u, 0xFFFFFFFDu, 0xFFFFFFFEu, 0xFFFFFFFFu
    };
    const size_t n_special = sizeof(kSpecialDivisors) / sizeof(kSpecialDivisors[0]);
    for (size_t i = 0u; i < n_special; ++i) {
        check_divisor_exhaustive(kSpecialDivisors[i], &rng, 2048u, &total_checks);
        ++divisor_count;
    }

    /* Extra 100,000+ PRNG stress on the primary protocol/video divisors */
    static const uint32_t kProto[] = { 3u, 5u, 7u, 12u, 14u, 60u, 100u, 1000u, 1200u, 1404u };
    for (size_t p = 0u; p < sizeof(kProto) / sizeof(kProto[0]); ++p) {
        uint32_t d = kProto[p];
        ZcMagicU32 m = zc_magic_u32_init(d);
        for (size_t blk = 0u; blk < 4u; ++blk) {
            for (size_t i = 0u; i < TEST_BUF_LEN; ++i) {
                g_in_buf[i] = rng_next_u32(&rng);
            }
            zc_magic_u32_divmod_buf(g_in_buf, g_q_buf, g_r_buf, TEST_BUF_LEN, m);
            for (size_t i = 0u; i < TEST_BUF_LEN; ++i) {
                assert(g_q_buf[i] == g_in_buf[i] / d);
                assert(g_r_buf[i] == g_in_buf[i] % d);
            }
            total_checks += TEST_BUF_LEN;
        }
    }

    printf("[PASS] Suite 2: Exhaustive verification across %zu divisors (%llu total exact div/mod checks, backend=%s)\n",
           divisor_count, (unsigned long long)total_checks, zc_magic_simd_backend_name());
}

/* =========================================================================
 * Suite 3: Tail Lengths & In-Place Aliasing Safety
 * ========================================================================= */

static void suite_3_tails_and_inplace(void) {
    uint64_t rng = 0xCAFEBABE12345678ULL;
    static const uint32_t kDivs[] = {
        1u, 2u, 7u, 60u, 1200u, 1404u, 0x80000000u, 0x80000001u, 0xE0000000u, 0xFFFFFFFEu, 0xFFFFFFFFu
    };
    static const size_t kLens[] = {
        0u, 1u, 2u, 3u, 4u, 5u, 6u, 7u, 8u, 9u, 11u, 15u, 16u, 17u, 31u, 32u, 33u, 1023u, 1024u, 1025u
    };

    for (size_t di = 0u; di < sizeof(kDivs) / sizeof(kDivs[0]); ++di) {
        uint32_t d = kDivs[di];
        ZcMagicU32 m = zc_magic_u32_init(d);
        for (size_t li = 0u; li < sizeof(kLens) / sizeof(kLens[0]); ++li) {
            size_t n = kLens[li];
            for (size_t i = 0u; i < n; ++i) {
                g_in_buf[i] = rng_next_u32(&rng);
                g_inplace_buf[i] = g_in_buf[i];
            }
            /* Canary sentinel after n elements to detect any OOB write */
            g_q_buf[n] = 0xDEADBEEFu;
            g_r_buf[n] = 0xBAADF00Du;
            g_inplace_buf[n] = 0xFEEDFACEu;

            zc_magic_u32_div_buf(g_in_buf, g_q_buf, n, m);
            zc_magic_u32_mod_buf(g_in_buf, g_r_buf, n, m);
            zc_magic_u32_div_buf(g_inplace_buf, g_inplace_buf, n, m);

            assert(g_q_buf[n] == 0xDEADBEEFu);
            assert(g_r_buf[n] == 0xBAADF00Du);
            assert(g_inplace_buf[n] == 0xFEEDFACEu);
            for (size_t i = 0u; i < n; ++i) {
                assert(g_q_buf[i] == g_in_buf[i] / d);
                assert(g_r_buf[i] == g_in_buf[i] % d);
                assert(g_inplace_buf[i] == g_in_buf[i] / d);
            }

            /* In-place mod */
            for (size_t i = 0u; i < n; ++i) {
                g_inplace_buf[i] = g_in_buf[i];
            }
            zc_magic_u32_mod_buf(g_inplace_buf, g_inplace_buf, n, m);
            assert(g_inplace_buf[n] == 0xFEEDFACEu);
            for (size_t i = 0u; i < n; ++i) {
                assert(g_inplace_buf[i] == g_in_buf[i] % d);
            }

            /* In-place divmod: src == dst_q */
            for (size_t i = 0u; i < n; ++i) {
                g_inplace_buf[i] = g_in_buf[i];
            }
            g_r2_buf[n] = 0x13579BDFu;
            zc_magic_u32_divmod_buf(g_inplace_buf, g_inplace_buf, g_r2_buf, n, m);
            assert(g_inplace_buf[n] == 0xFEEDFACEu);
            assert(g_r2_buf[n] == 0x13579BDFu);
            for (size_t i = 0u; i < n; ++i) {
                assert(g_inplace_buf[i] == g_in_buf[i] / d);
                assert(g_r2_buf[i] == g_in_buf[i] % d);
            }

            /* In-place divmod: src == dst_r */
            for (size_t i = 0u; i < n; ++i) {
                g_inplace_buf[i] = g_in_buf[i];
            }
            g_q2_buf[n] = 0x2468ACE0u;
            zc_magic_u32_divmod_buf(g_inplace_buf, g_q2_buf, g_inplace_buf, n, m);
            assert(g_inplace_buf[n] == 0xFEEDFACEu);
            assert(g_q2_buf[n] == 0x2468ACE0u);
            for (size_t i = 0u; i < n; ++i) {
                assert(g_q2_buf[i] == g_in_buf[i] / d);
                assert(g_inplace_buf[i] == g_in_buf[i] % d);
            }
        }

        /* Unaligned pointer offsets (src+1, dst_q+2, dst_r+3: not 16/32-byte aligned) */
        const size_t n_un = 63u;
        for (size_t i = 0u; i < n_un + 8u; ++i) {
            g_in_buf[i] = rng_next_u32(&rng);
        }
        g_q_buf[2u + n_un] = 0xDEADBEEFu;
        g_r_buf[3u + n_un] = 0xBAADF00Du;
        zc_magic_u32_div_buf(g_in_buf + 1u, g_q_buf + 2u, n_un, m);
        zc_magic_u32_mod_buf(g_in_buf + 1u, g_r_buf + 3u, n_un, m);
        assert(g_q_buf[2u + n_un] == 0xDEADBEEFu);
        assert(g_r_buf[3u + n_un] == 0xBAADF00Du);
        for (size_t i = 0u; i < n_un; ++i) {
            assert(g_q_buf[2u + i] == g_in_buf[1u + i] / d);
            assert(g_r_buf[3u + i] == g_in_buf[1u + i] % d);
        }
        g_q2_buf[3u + n_un] = 0xCAFEBABEu;
        g_r2_buf[1u + n_un] = 0xFEEDFACEu;
        zc_magic_u32_divmod_buf(g_in_buf + 1u, g_q2_buf + 3u, g_r2_buf + 1u, n_un, m);
        assert(g_q2_buf[3u + n_un] == 0xCAFEBABEu);
        assert(g_r2_buf[1u + n_un] == 0xFEEDFACEu);
        for (size_t i = 0u; i < n_un; ++i) {
            assert(g_q2_buf[3u + i] == g_in_buf[1u + i] / d);
            assert(g_r2_buf[1u + i] == g_in_buf[1u + i] % d);
        }
    }

    printf("[PASS] Suite 3: Tail lengths (0..1025), OOB canaries, in-place & unaligned pointers\n");
}

/* =========================================================================
 * Suite 3b: Shifted-Overlap Aliasing Safety (div_buf, mod_buf, divmod_buf)
 * ========================================================================= */

static void suite_3b_shifted_overlap_safety(void) {
    uint64_t rng = 0xA5A5F0F098765432ULL;
    static const uint32_t kDivs[] = {
        1u, 8u, 7u, 60u, 1404u, 0x80000000u, 0xFFFFFFFEu
    };
    static const size_t kLens[] = {
        1u, 7u, 8u, 17u, 64u, 129u
    };
    typedef struct {
        size_t src_off;
        size_t dst_off;
    } ShiftCase;
    /* Covers dst > src (a+1, a+3, a+7, a+9 from a) and dst < src (a from a+1, a+5). */
    static const ShiftCase kShifts[] = {
        { 0u, 1u },
        { 0u, 3u },
        { 1u, 0u },
        { 5u, 0u },
        { 0u, 7u },
        { 0u, 9u }
    };

    static _Alignas(32) uint32_t scratch[512];
    static _Alignas(32) uint32_t expected_src[512];
    static _Alignas(32) uint32_t aux_buf[512];
    const uint32_t kPreCanary = 0x11223344u;
    const uint32_t kPostCanary = 0x99AABBCCu;

    for (size_t di = 0u; di < sizeof(kDivs) / sizeof(kDivs[0]); ++di) {
        uint32_t d = kDivs[di];
        ZcMagicU32 m = zc_magic_u32_init(d);

        for (size_t li = 0u; li < sizeof(kLens) / sizeof(kLens[0]); ++li) {
            size_t n = kLens[li];

            for (size_t i = 0u; i < n; ++i) {
                expected_src[i] = rng_next_u32(&rng);
            }

            /* 1. Shifted-overlap tests for div_buf, mod_buf, and single-side divmod_buf */
            for (size_t si = 0u; si < sizeof(kShifts) / sizeof(kShifts[0]); ++si) {
                size_t so = 1u + kShifts[si].src_off; /* +1 leaves index 0 as pre-canary */
                size_t dof = 1u + kShifts[si].dst_off;
                size_t end = ((so > dof) ? so : dof) + n;
                assert(end + 1u < 512u);

                /* div_buf */
                for (size_t k = 0u; k <= end + 1u; ++k) {
                    scratch[k] = 0x55555555u;
                }
                scratch[0] = kPreCanary;
                scratch[end] = kPostCanary;
                memcpy(scratch + so, expected_src, n * sizeof(uint32_t));
                zc_magic_u32_div_buf(scratch + so, scratch + dof, n, m);
                assert(scratch[0] == kPreCanary);
                assert(scratch[end] == kPostCanary);
                for (size_t i = 0u; i < n; ++i) {
                    assert(scratch[dof + i] == expected_src[i] / d);
                }

                /* mod_buf */
                for (size_t k = 0u; k <= end + 1u; ++k) {
                    scratch[k] = 0x66666666u;
                }
                scratch[0] = kPreCanary;
                scratch[end] = kPostCanary;
                memcpy(scratch + so, expected_src, n * sizeof(uint32_t));
                zc_magic_u32_mod_buf(scratch + so, scratch + dof, n, m);
                assert(scratch[0] == kPreCanary);
                assert(scratch[end] == kPostCanary);
                for (size_t i = 0u; i < n; ++i) {
                    assert(scratch[dof + i] == expected_src[i] % d);
                }

                /* divmod_buf: dst_q overlaps src, dst_r disjoint */
                scratch[0] = kPreCanary;
                scratch[end] = kPostCanary;
                aux_buf[0] = kPreCanary;
                aux_buf[1u + n] = kPostCanary;
                memcpy(scratch + so, expected_src, n * sizeof(uint32_t));
                zc_magic_u32_divmod_buf(scratch + so, scratch + dof, aux_buf + 1u, n, m);
                assert(scratch[0] == kPreCanary);
                assert(scratch[end] == kPostCanary);
                assert(aux_buf[0] == kPreCanary);
                assert(aux_buf[1u + n] == kPostCanary);
                for (size_t i = 0u; i < n; ++i) {
                    assert(scratch[dof + i] == expected_src[i] / d);
                    assert(aux_buf[1u + i] == expected_src[i] % d);
                }

                /* divmod_buf: dst_r overlaps src, dst_q disjoint */
                scratch[0] = kPreCanary;
                scratch[end] = kPostCanary;
                aux_buf[0] = kPreCanary;
                aux_buf[1u + n] = kPostCanary;
                memcpy(scratch + so, expected_src, n * sizeof(uint32_t));
                zc_magic_u32_divmod_buf(scratch + so, aux_buf + 1u, scratch + dof, n, m);
                assert(scratch[0] == kPreCanary);
                assert(scratch[end] == kPostCanary);
                assert(aux_buf[0] == kPreCanary);
                assert(aux_buf[1u + n] == kPostCanary);
                for (size_t i = 0u; i < n; ++i) {
                    assert(aux_buf[1u + i] == expected_src[i] / d);
                    assert(scratch[dof + i] == expected_src[i] % d);
                }
            }

            /* 2. Two-sided straddle in divmod_buf (dst_lo < src < dst_lo+n <= dst_hi < src+n) */
            if (n >= 2u) {
                size_t mid_shifts[3] = { 1u, n / 2u, n - 1u };
                size_t gaps[2] = { 0u, (n >= 4u) ? 2u : 0u };
                for (size_t ms = 0u; ms < 3u; ++ms) {
                    for (size_t gi = 0u; gi < 2u; ++gi) {
                        size_t d_lo = mid_shifts[ms];
                        size_t gap = gaps[gi];
                        if (d_lo + gap >= n) {
                            gap = 0u;
                        }
                        /* Ensure dst_hi actually overlaps src: dst_hi < src + n <=> n + gap < d_lo + n <=> gap < d_lo */
                        if (gap >= d_lo) {
                            gap = 0u;
                        }
                        size_t lo_off = 1u;
                        size_t src_off = lo_off + d_lo;
                        size_t hi_off = lo_off + n + gap;
                        size_t total_end = hi_off + n;
                        assert(total_end + 1u < 512u);

                        /* Case A: dst_q is low, dst_r is high */
                        scratch[0] = kPreCanary;
                        scratch[total_end] = kPostCanary;
                        memcpy(scratch + src_off, expected_src, n * sizeof(uint32_t));
                        zc_magic_u32_divmod_buf(scratch + src_off, scratch + lo_off, scratch + hi_off, n, m);
                        assert(scratch[0] == kPreCanary);
                        assert(scratch[total_end] == kPostCanary);
                        for (size_t g = 0u; g < gap; ++g) {
                            /* Gap between dst_lo and dst_hi inside src must remain untouched! */
                            assert(scratch[lo_off + n + g] == expected_src[(n - d_lo) + g]);
                        }
                        for (size_t i = 0u; i < n; ++i) {
                            assert(scratch[lo_off + i] == expected_src[i] / d);
                            assert(scratch[hi_off + i] == expected_src[i] % d);
                        }

                        /* Case B: dst_r is low, dst_q is high */
                        scratch[0] = kPreCanary;
                        scratch[total_end] = kPostCanary;
                        memcpy(scratch + src_off, expected_src, n * sizeof(uint32_t));
                        zc_magic_u32_divmod_buf(scratch + src_off, scratch + hi_off, scratch + lo_off, n, m);
                        assert(scratch[0] == kPreCanary);
                        assert(scratch[total_end] == kPostCanary);
                        for (size_t g = 0u; g < gap; ++g) {
                            assert(scratch[lo_off + n + g] == expected_src[(n - d_lo) + g]);
                        }
                        for (size_t i = 0u; i < n; ++i) {
                            assert(scratch[hi_off + i] == expected_src[i] / d);
                            assert(scratch[lo_off + i] == expected_src[i] % d);
                        }
                    }
                }
            }

            /* 3. Safe no-op guard when dst_q == dst_r or dst_q/dst_r partially overlap
             * (both dst_q < dst_r and dst_q > dst_r, plus exact 1-element tail overlap) */
            zc_magic_u32_div_buf(NULL, NULL, 0u, m);
            zc_magic_u32_mod_buf(NULL, NULL, 0u, m);
            zc_magic_u32_divmod_buf(NULL, NULL, NULL, 0u, m);

            memcpy(scratch, expected_src, n * sizeof(uint32_t));
            zc_magic_u32_divmod_buf(expected_src, scratch, scratch, n, m);
            assert(memcmp(scratch, expected_src, n * sizeof(uint32_t)) == 0);

            if (n >= 2u) {
                for (size_t k = 0u; k < n + 1u; ++k) {
                    scratch[k] = 0xCAFE0000u + (uint32_t)k;
                }
                zc_magic_u32_divmod_buf(expected_src, scratch, scratch + 1u, n, m);
                zc_magic_u32_divmod_buf(expected_src, scratch + 1u, scratch, n, m);
                for (size_t k = 0u; k < n + 1u; ++k) {
                    assert(scratch[k] == 0xCAFE0000u + (uint32_t)k);
                }

                /* Exact 1-element boundary overlap: dst_r == dst_q + (n - 1) */
                const size_t span = 2u * n - 1u;
                assert(span < 512u);
                for (size_t k = 0u; k < span; ++k) {
                    scratch[k] = 0xBEEF0000u + (uint32_t)k;
                }
                zc_magic_u32_divmod_buf(expected_src, scratch, scratch + (n - 1u), n, m);
                zc_magic_u32_divmod_buf(expected_src, scratch + (n - 1u), scratch, n, m);
                for (size_t k = 0u; k < span; ++k) {
                    assert(scratch[k] == 0xBEEF0000u + (uint32_t)k);
                }
            }
        }
    }

    /* 4. Exhaustive (n, d_lo, d_hi) two-sided straddle sweep for 2 <= n <= 17 */
    static const uint32_t kStraddleDivs[] = { 1u, 7u, 8u, 60u, 1404u };
    for (size_t di = 0u; di < sizeof(kStraddleDivs) / sizeof(kStraddleDivs[0]); ++di) {
        uint32_t d = kStraddleDivs[di];
        ZcMagicU32 m = zc_magic_u32_init(d);
        for (size_t n = 2u; n <= 17u; ++n) {
            for (size_t i = 0u; i < n; ++i) {
                expected_src[i] = rng_next_u32(&rng);
            }
            for (size_t d_lo = 1u; d_lo < n; ++d_lo) {
                for (size_t d_hi = n - d_lo; d_hi < n; ++d_hi) {
                    size_t lo_off = 1u;
                    size_t src_off = lo_off + d_lo;
                    size_t hi_off = src_off + d_hi;
                    size_t end = hi_off + n;
                    size_t m_lo = n - d_lo;

                    for (size_t k = 0u; k <= end + 1u; ++k) scratch[k] = kPreCanary;
                    scratch[end] = kPostCanary;
                    memcpy(scratch + src_off, expected_src, n * sizeof(uint32_t));
                    zc_magic_u32_divmod_buf(scratch + src_off, scratch + lo_off, scratch + hi_off, n, m);
                    assert(scratch[0] == kPreCanary && scratch[end] == kPostCanary);
                    for (size_t g = m_lo; g < d_hi; ++g) {
                        assert(scratch[src_off + g] == expected_src[g]);
                    }
                    for (size_t i = 0u; i < n; ++i) {
                        assert(scratch[lo_off + i] == expected_src[i] / d);
                        assert(scratch[hi_off + i] == expected_src[i] % d);
                    }

                    for (size_t k = 0u; k <= end + 1u; ++k) scratch[k] = kPreCanary;
                    scratch[end] = kPostCanary;
                    memcpy(scratch + src_off, expected_src, n * sizeof(uint32_t));
                    zc_magic_u32_divmod_buf(scratch + src_off, scratch + hi_off, scratch + lo_off, n, m);
                    assert(scratch[0] == kPreCanary && scratch[end] == kPostCanary);
                    for (size_t g = m_lo; g < d_hi; ++g) {
                        assert(scratch[src_off + g] == expected_src[g]);
                    }
                    for (size_t i = 0u; i < n; ++i) {
                        assert(scratch[hi_off + i] == expected_src[i] / d);
                        assert(scratch[lo_off + i] == expected_src[i] % d);
                    }
                }
            }
        }
    }

    printf("[PASS] Suite 3b: Shifted-overlap (dst>src, dst<src, two-sided straddle, dst_q==dst_r guard, backend=%s)\n",
           zc_magic_simd_backend_name());
}

/* =========================================================================
 * Suite 4: SIMD rANS / Bucket Multi-Divisor Vectorizer (Heterogeneous Lanes)
 * ========================================================================= */

static void suite_4_rans_bucket_multi_divisor(void) {
    uint64_t rng = 0x55AA55AA13579BDFULL;

    /* 4-wide mixed bucket divisors: mul-shift (60, 1200) + add-shift (1404, 7) */
    const uint32_t d4a[4] = { 60u, 1200u, 1404u, 7u };
    ZcMagicMultiU32x4 mm4a = zc_magic_multi_u32x4_init(d4a);

    /* 4-wide extreme corner mix: d=1, power-of-2, mul-shift shift=31, max u32 */
    const uint32_t d4b[4] = { 1u, 64u, 0x80000001u, 0xFFFFFFFFu };
    ZcMagicMultiU32x4 mm4b = zc_magic_multi_u32x4_init(d4b);

    /* 4-wide max-shift mix: d=1, 2^31 power-of-2, s=32 add-shift (0xE0000000 & 0xFFFFFFFE) */
    const uint32_t d4c[4] = { 1u, 0x80000000u, 0xE0000000u, 0xFFFFFFFEu };
    ZcMagicMultiU32x4 mm4c = zc_magic_multi_u32x4_init(d4c);

    /* 8-wide full zcrudp/zcvid heterogeneous channel vector */
    const uint32_t d8[8] = { 1u, 3u, 7u, 12u, 60u, 100u, 1200u, 1404u };
    ZcMagicMultiU32x8 mm8 = zc_magic_multi_u32x8_init(d8);

    /* 8-wide extreme boundary vector including s=32 add-shift and 2^31 */
    const uint32_t d8b[8] = { 1u, 2u, 7u, 0x7FFFFFFFu, 0x80000000u, 0x80000001u, 0xE0000000u, 0xFFFFFFFEu };
    ZcMagicMultiU32x8 mm8b = zc_magic_multi_u32x8_init(d8b);

    for (size_t i = 0u; i < TEST_BUF_LEN; ++i) {
        g_in_buf[i] = rng_next_u32(&rng);
    }
    /* Inject boundary values into first 16 elements */
    static const uint32_t kSeedEdges[16] = {
        0u, 1u, 6u, 7u, 59u, 60u, 1199u, 1200u,
        1403u, 1404u, 0x7FFFFFFFu, 0x80000000u,
        0x80000001u, 0xE0000000u, 0xFFFFFFFEu, 0xFFFFFFFFu
    };
    memcpy(g_in_buf, kSeedEdges, sizeof(kSeedEdges));

    /* Empty-count no-op checks */
    zc_magic_multi_u32x4_divmod_buf(NULL, NULL, NULL, 0u, &mm4a);
    zc_magic_multi_u32x8_divmod_buf(NULL, NULL, NULL, 0u, &mm8);

    zc_magic_multi_u32x4_divmod_buf(g_in_buf, g_q_buf, g_r_buf, TEST_BUF_LEN / 4u, &mm4a);
    for (size_t i = 0u; i < TEST_BUF_LEN; ++i) {
        uint32_t d = d4a[i & 3u];
        assert(g_q_buf[i] == g_in_buf[i] / d);
        assert(g_r_buf[i] == g_in_buf[i] % d);
    }

    zc_magic_multi_u32x4_divmod_buf(g_in_buf, g_q_buf, g_r_buf, TEST_BUF_LEN / 4u, &mm4b);
    for (size_t i = 0u; i < TEST_BUF_LEN; ++i) {
        uint32_t d = d4b[i & 3u];
        assert(g_q_buf[i] == g_in_buf[i] / d);
        assert(g_r_buf[i] == g_in_buf[i] % d);
    }

    zc_magic_multi_u32x4_divmod_buf(g_in_buf, g_q_buf, g_r_buf, TEST_BUF_LEN / 4u, &mm4c);
    for (size_t i = 0u; i < TEST_BUF_LEN; ++i) {
        uint32_t d = d4c[i & 3u];
        assert(g_q_buf[i] == g_in_buf[i] / d);
        assert(g_r_buf[i] == g_in_buf[i] % d);
    }

    zc_magic_multi_u32x8_divmod_buf(g_in_buf, g_q_buf, g_r_buf, TEST_BUF_LEN / 8u, &mm8);
    for (size_t i = 0u; i < TEST_BUF_LEN; ++i) {
        uint32_t d = d8[i & 7u];
        assert(g_q_buf[i] == g_in_buf[i] / d);
        assert(g_r_buf[i] == g_in_buf[i] % d);
    }

    /* Unaligned multi-divisor 4-wide & 8-wide buffer tests */
    zc_magic_multi_u32x4_divmod_buf(g_in_buf + 1u, g_q2_buf + 2u, g_r2_buf + 3u, 64u, &mm4c);
    for (size_t i = 0u; i < 64u * 4u; ++i) {
        uint32_t d = d4c[i & 3u];
        assert(g_q2_buf[2u + i] == g_in_buf[1u + i] / d);
        assert(g_r2_buf[3u + i] == g_in_buf[1u + i] % d);
    }

    zc_magic_multi_u32x8_divmod_buf(g_in_buf + 1u, g_q2_buf + 3u, g_r2_buf + 5u, 64u, &mm8b);
    for (size_t i = 0u; i < 64u * 8u; ++i) {
        uint32_t d = d8b[i & 7u];
        assert(g_q2_buf[3u + i] == g_in_buf[1u + i] / d);
        assert(g_r2_buf[5u + i] == g_in_buf[1u + i] % d);
    }

    /* Consistent d == 0 sentinel behavior across scalar and multi-divisor vectorizers */
    const uint32_t d4_zero[4] = { 0u, 1u, 7u, 60u };
    ZcMagicMultiU32x4 mm4z = zc_magic_multi_u32x4_init(d4_zero);
    ZcU32x4 xz = {{ 12345u, 67890u, 700u, 123u }};
    ZcU32x4 qz, rz;
    zc_magic_multi_u32x4_divmod(xz, &mm4z, &qz, &rz);
    assert(qz.v[0] == 12345u && rz.v[0] == 0u);
    assert(qz.v[1] == 67890u && rz.v[1] == 0u);
    assert(qz.v[2] == 100u && rz.v[2] == 0u);
    assert(qz.v[3] == 2u && rz.v[3] == 3u);

    /* Uniform non-power-of-two rANS decode batch step for d = 1404 */
    ZcMagicU32 m1404 = zc_magic_u32_init(1404u);
    zc_magic_rans_bucket_divmod_buf(g_in_buf, g_q_buf, g_r_buf, TEST_BUF_LEN, m1404);
    for (size_t i = 0u; i < TEST_BUF_LEN; ++i) {
        assert(g_q_buf[i] == g_in_buf[i] / 1404u);
        assert(g_r_buf[i] == g_in_buf[i] % 1404u);
        assert(g_q_buf[i] * 1404u + g_r_buf[i] == g_in_buf[i]);
        assert(g_r_buf[i] < 1404u);
    }

    printf("[PASS] Suite 4: SIMD rANS / Bucket heterogeneous multi-divisor vectorizers (u32x4 & u32x8)\n");
}

/* =========================================================================
 * Suite 5: Micro-Benchmark (SIMD Magic Div/Mod vs Scalar Hardware `/` and `%`)
 * ========================================================================= */

static void bench_one_divisor(uint32_t d_const, size_t iters) {
    /* Force runtime divisor so GCC uses hardware udiv/div for the scalar baseline. */
    g_runtime_div_guard = d_const;
    uint32_t d_rt = g_runtime_div_guard;
    ZcMagicU32 m = zc_magic_u32_init(d_rt);

    /* Warmup */
    zc_magic_u32_div_buf(g_bench_src, g_bench_q, BENCH_BUF_LEN, m);

    /* 1. Scalar hardware division baseline */
    double t0 = now_sec();
    uint32_t acc_sdiv = 0u;
    for (size_t it = 0u; it < iters; ++it) {
        uint32_t d = g_runtime_div_guard;
        for (size_t i = 0u; i < BENCH_BUF_LEN; ++i) {
            g_bench_q[i] = g_bench_src[i] / d;
        }
        acc_sdiv ^= g_bench_q[it & (BENCH_BUF_LEN - 1u)];
    }
    double dt_sdiv = now_sec() - t0;

    /* 2. SIMD magic division */
    t0 = now_sec();
    uint32_t acc_mdiv = 0u;
    for (size_t it = 0u; it < iters; ++it) {
        zc_magic_u32_div_buf(g_bench_src, g_bench_q, BENCH_BUF_LEN, m);
        acc_mdiv ^= g_bench_q[it & (BENCH_BUF_LEN - 1u)];
    }
    double dt_mdiv = now_sec() - t0;
    assert(acc_sdiv == acc_mdiv);

    /* 3. Scalar hardware modulo baseline */
    t0 = now_sec();
    uint32_t acc_smod = 0u;
    for (size_t it = 0u; it < iters; ++it) {
        uint32_t d = g_runtime_div_guard;
        for (size_t i = 0u; i < BENCH_BUF_LEN; ++i) {
            g_bench_r[i] = g_bench_src[i] % d;
        }
        acc_smod ^= g_bench_r[it & (BENCH_BUF_LEN - 1u)];
    }
    double dt_smod = now_sec() - t0;

    /* 4. SIMD magic modulo */
    t0 = now_sec();
    uint32_t acc_mmod = 0u;
    for (size_t it = 0u; it < iters; ++it) {
        zc_magic_u32_mod_buf(g_bench_src, g_bench_r, BENCH_BUF_LEN, m);
        acc_mmod ^= g_bench_r[it & (BENCH_BUF_LEN - 1u)];
    }
    double dt_mmod = now_sec() - t0;
    assert(acc_smod == acc_mmod);

    g_sink_u32 ^= acc_mdiv ^ acc_mmod;

    double sp_div = (dt_mdiv > 0.0) ? (dt_sdiv / dt_mdiv) : 0.0;
    double sp_mod = (dt_mmod > 0.0) ? (dt_smod / dt_mmod) : 0.0;
    printf("  d=%4u (%s): DIV scalar=%.3fms magic=%.3fms (%.2fx) | MOD scalar=%.3fms magic=%.3fms (%.2fx)\n",
           d_const,
           m.is_add_shift ? "addshift" : "mulshift",
           dt_sdiv * 1e3, dt_mdiv * 1e3, sp_div,
           dt_smod * 1e3, dt_mmod * 1e3, sp_mod);
}

static void suite_5_benchmark(void) {
    uint64_t rng = 0x1122334455667788ULL;
    for (size_t i = 0u; i < BENCH_BUF_LEN; ++i) {
        g_bench_src[i] = rng_next_u32(&rng);
    }

    const size_t iters = 256u; /* 256 * 65536 = 16.7M u32 elements per timing */
    printf("[BENCH] Suite 5: Micro-benchmark (backend=%s, N=%u x %zu = %.2fM u32 ops/run):\n",
           zc_magic_simd_backend_name(), (unsigned)BENCH_BUF_LEN, iters,
           (double)BENCH_BUF_LEN * (double)iters / 1e6);

    bench_one_divisor(60u, iters);
    bench_one_divisor(1200u, iters);
    bench_one_divisor(1404u, iters);
    bench_one_divisor(7u, iters);
}

int main(void) {
    printf("=== Brique 11: Formally Verified Granlund-Montgomery SIMD Div/Mod (%s) ===\n",
           zc_magic_simd_backend_name());
    suite_1_lean_protocol_table();
    suite_2_exhaustive_divisors();
    suite_3_tails_and_inplace();
    suite_3b_shifted_overlap_safety();
    suite_4_rans_bucket_multi_divisor();
    suite_5_benchmark();
    printf("=== ALL BRIQUE 11 C11 SUITES PASSED (sink=0x%08X) ===\n", (unsigned)g_sink_u32);
    return 0;
}
