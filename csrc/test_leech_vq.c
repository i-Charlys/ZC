/*
 * test_leech_vq.c — Exhaustive Verification & Honest True-bpw Benchmark Suite
 *                   for `csrc/zcvid_leech_vq.h` (Leech Lattice Lambda_24 & Golay G_24).
 *
 * Strict ISO C11:
 *   - ZERO malloc/calloc/realloc/free/<stdlib.h>/<math.h>
 *   - ZERO __int128, ZERO 0b literals, ZERO GNU extensions, ZERO VLAs
 *   - Stack-usage safe (-Wstack-usage=65536)
 *   - Compiles cleanly under:
 *       -std=c11 -O3 -Wall -Wextra -Werror -Wpedantic -Wvla -Wshadow
 *       -Wstrict-prototypes -Wconversion -Wsign-conversion -UNDEBUG
 *       -fsanitize=undefined -fno-sanitize-recover=all
 *       -Wl,--wrap=malloc (0 heap allocations proven at link & run time)
 */

#include <assert.h>
#include <inttypes.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

#include "zcvid_leech_vq.h"
#include "zcvid_clifford_vq.h"

/* Deterministic xorshift64* PRNG (zero <stdlib.h>, zero <math.h>). */
static uint64_t g_rng_state = UINT64_C(0xD1B54A32D192ED03);

static uint64_t rng_next_u64(void) {
    uint64_t x = g_rng_state;
    x ^= x >> 12u;
    x ^= x << 25u;
    x ^= x >> 27u;
    g_rng_state = x;
    return x * UINT64_C(0x2545F4914F6CDD1D);
}

static float rng_uniform01(void) {
    uint32_t u = (uint32_t)(rng_next_u64() >> 40u);
    return (float)u * (1.0f / 16777216.0f);
}

/* Unit-variance CLT near-Gaussian: sum of 12 U(0,1) - 6 has mean 0, variance 1. */
static float rng_gaussian(void) {
    float s = 0.0f;
    uint32_t k;
    for (k = 0u; k < 12u; ++k) {
        s += rng_uniform01();
    }
    return s - 6.0f;
}

/* Portable zero-<math.h> double sqrt via Newton-Raphson. */
static double test_sqrt_f64(double x) {
    double g;
    uint32_t it;
    if (x <= 0.0) {
        return 0.0;
    }
    g = (x >= 1.0) ? x * 0.5 : 1.0;
    for (it = 0u; it < 64u; ++it) {
        g = 0.5 * (g + x / g);
    }
    return g;
}

/* Portable zero-<math.h> double log10 via range reduction to [sqrt(0.5), sqrt(2)] + atanh series. */
static double test_log10_f64(double x) {
    int32_t exp2_k = 0;
    double y;
    double y2;
    double term;
    double sum;
    uint32_t n;
    const double LN2 = 0.693147180559945309417232121458176568;
    const double INV_LN10 = 0.434294481903251827651128918916605082;
    if (x <= 0.0) {
        return -999.0;
    }
    while (x >= 1.4142135623730950488) {
        x *= 0.5;
        ++exp2_k;
    }
    while (x < 0.7071067811865475244) {
        x *= 2.0;
        --exp2_k;
    }
    y = (x - 1.0) / (x + 1.0);
    y2 = y * y;
    term = y;
    sum = 0.0;
    for (n = 1u; n <= 19u; n += 2u) {
        sum += term / (double)n;
        term *= y2;
    }
    return (2.0 * sum + (double)exp2_k * LN2) * INV_LN10;
}

static double calc_rel_l2(double err_sq, double sig_sq) {
    return (sig_sq > 0.0) ? test_sqrt_f64(err_sq / sig_sq) : 0.0;
}

static double calc_snr_db(double err_sq, double sig_sq) {
    return (err_sq > 1e-30 && sig_sq > 0.0) ? (10.0 * test_log10_f64(sig_sq / err_sq)) : 999.0;
}

/* ============================================================================
 * TEST 1 — Exhaustive Extended Binary Golay Code G_24 ([24, 12, 8])
 * ============================================================================ */

static void test_golay24_exhaustive(void) {
    uint32_t i;
    uint32_t j;
    uint32_t m;
    uint32_t hist[25];
    uint32_t octad_cursor = 0u;
    uint32_t min_nz_wt = 24u;

    memset(hist, 0, sizeof(hist));

    /* 1a. Verify B * B^T == I_12, B^T * B == I_12, and G * G^T == 0 (mod 2). */
    for (i = 0u; i < 12u; ++i) {
        uint32_t gi = (1u << i) | ((uint32_t)ZC_GOLAY_B[i] << 12u);
        assert((zc_leech_popcnt32(gi) % 4u) == 0u);
        for (j = 0u; j < 12u; ++j) {
            uint32_t gj = (1u << j) | ((uint32_t)ZC_GOLAY_B[j] << 12u);
            uint32_t bb = zc_leech_popcnt32((uint32_t)ZC_GOLAY_B[i] & (uint32_t)ZC_GOLAY_B[j]) & 1u;
            uint32_t bt = zc_leech_popcnt32((uint32_t)ZC_GOLAY_BT[i] & (uint32_t)ZC_GOLAY_BT[j]) & 1u;
            uint32_t gg = zc_leech_popcnt32(gi & gj) & 1u;
            assert(bb == (i == j ? 1u : 0u));
            assert(bt == (i == j ? 1u : 0u));
            assert(gg == 0u);
        }
    }

    /* 1b. Exhaustively verify ALL 4096 codewords: parity tables, doubly-even, d_min=8,
     *     exact weight enumerator (1, 759, 2576, 759, 1), and sorted octad table parity. */
    for (m = 0u; m < ZC_GOLAY_CODEWORDS; ++m) {
        uint32_t ref_p = 0u;
        uint32_t fast_p = zc_golay24_parity(m);
        uint32_t cw;
        uint32_t wt;
        for (i = 0u; i < 12u; ++i) {
            if (((m >> i) & 1u) != 0u) {
                ref_p ^= (uint32_t)ZC_GOLAY_B[i];
            }
        }
        assert(fast_p == ref_p);
        assert(zc_golay24_parity_transpose(fast_p) == m);

        cw = zc_golay24_encode(m);
        assert(cw == (m | (ref_p << 12u)));
        assert(zc_golay24_syndrome(cw) == 0u);
        assert(zc_golay24_is_codeword(cw));

        wt = zc_leech_popcnt32(cw);
        assert(wt <= 24u);
        assert((wt % 4u) == 0u); /* doubly-even */
        if (m != 0u && wt < min_nz_wt) {
            min_nz_wt = wt;
        }
        ++hist[wt];

        if (wt == 8u) {
            assert(octad_cursor < ZC_GOLAY_OCTADS);
            assert((uint32_t)ZC_LEECH_OCTAD_MSG[octad_cursor] == m);
            assert(zc_leech_find_octad_idx(m) == (int32_t)octad_cursor);
            ++octad_cursor;
        } else {
            assert(zc_leech_find_octad_idx(m) == -1);
        }
    }

    assert(min_nz_wt == 8u);
    assert(octad_cursor == 759u);
    assert(hist[0]  == 1u);
    assert(hist[8]  == 759u);
    assert(hist[12] == 2576u);
    assert(hist[16] == 759u);
    assert(hist[24] == 1u);
    for (i = 0u; i <= 24u; ++i) {
        if (i != 0u && i != 8u && i != 12u && i != 16u && i != 24u) {
            assert(hist[i] == 0u);
        }
    }
    assert(hist[0] + hist[8] + hist[12] + hist[16] + hist[24] == 4096u);

    /* 1c. Self-orthogonality across 512 random codeword pairs + linearity check. */
    for (i = 0u; i < 512u; ++i) {
        uint32_t m1 = (uint32_t)(rng_next_u64() & 0xFFFu);
        uint32_t m2 = (uint32_t)(rng_next_u64() & 0xFFFu);
        uint32_t c1 = zc_golay24_encode(m1);
        uint32_t c2 = zc_golay24_encode(m2);
        assert(zc_golay24_encode(m1 ^ m2) == (c1 ^ c2));
        assert((zc_leech_popcnt32(c1 & c2) & 1u) == 0u);
    }

    /* 1d. Exhaustive 3-error correction across ALL 1 + 24 + 276 + 2024 = 2325 patterns <= 3 bits
     *     on 4 distinct codewords (zero, all-ones, octad, dodecad) + weight-4 rejection check. */
    {
        static const uint32_t sample_msgs[4] = { 0x000u, 0xFFFu, 0x002u, 0x5A3u };
        uint32_t si;
        for (si = 0u; si < 4u; ++si) {
            uint32_t cw = zc_golay24_encode(sample_msgs[si]);
            uint32_t dec = 0u;
            uint32_t ew = 99u;
            uint32_t a, b, c;
            uint32_t patterns = 0u;

            /* Weight 0 */
            assert(zc_golay24_decode_3err(cw, &dec, &ew) == ZC_LEECH_OK);
            assert(dec == cw && ew == 0u);
            ++patterns;

            /* Weight 1 (24) */
            for (a = 0u; a < 24u; ++a) {
                uint32_t rx = cw ^ (1u << a);
                assert(!zc_golay24_is_codeword(rx));
                assert(zc_golay24_decode_3err(rx, &dec, &ew) == ZC_LEECH_OK);
                assert(dec == cw && ew == 1u);
                ++patterns;
            }
            /* Weight 2 (276) */
            for (a = 0u; a < 24u; ++a) {
                for (b = a + 1u; b < 24u; ++b) {
                    uint32_t rx = cw ^ (1u << a) ^ (1u << b);
                    assert(zc_golay24_decode_3err(rx, &dec, &ew) == ZC_LEECH_OK);
                    assert(dec == cw && ew == 2u);
                    ++patterns;
                }
            }
            /* Weight 3 (2024) */
            for (a = 0u; a < 24u; ++a) {
                for (b = a + 1u; b < 24u; ++b) {
                    for (c = b + 1u; c < 24u; ++c) {
                        uint32_t rx = cw ^ (1u << a) ^ (1u << b) ^ (1u << c);
                        assert(zc_golay24_decode_3err(rx, &dec, &ew) == ZC_LEECH_OK);
                        assert(dec == cw && ew == 3u);
                        ++patterns;
                    }
                }
            }
            assert(patterns == 2325u);

            /* Weight 4 uncorrectable coset leader: flip 4 bits of an octad (exact distance 4!). */
            {
                uint32_t oct = zc_golay24_encode((uint32_t)ZC_LEECH_OCTAD_MSG[0]);
                uint32_t mask = oct;
                uint32_t err4 = 0u;
                uint32_t take = 0u;
                while (mask != 0u && take < 4u) {
                    uint32_t pos = zc_leech_ctz32(mask);
                    err4 |= (1u << pos);
                    mask &= (mask - 1u);
                    ++take;
                }
                assert(zc_leech_popcnt32(err4) == 4u);
                assert(zc_golay24_decode_3err(cw ^ err4, &dec, &ew) == ZC_LEECH_ERR_DECODE);
                assert(ew == 4u);
            }
        }
    }

    printf("[PASS] Test 1 (Golay G_24 [24,12,8]): 4096 codewords, weights=(1,759,2576,759,1), "
           "d_min=8, self-dual, 4x2325 3-error corrections exact\n");
}

/* ============================================================================
 * TEST 2 — Exhaustive 196,560 Leech Minimal Vectors, Bijection, & Lattice Laws
 * ============================================================================ */

static void test_leech_minimal_vectors_exhaustive(void) {
    uint32_t i;
    uint32_t j;
    uint32_t code;
    uint32_t cnt_t2 = 0u;
    uint32_t cnt_t3 = 0u;
    uint32_t cnt_t4 = 0u;

    /* 2a. Pair-24 bijection for all C(24,2) = 276 pairs. */
    {
        uint32_t seen = 0u;
        for (i = 0u; i < 24u; ++i) {
            for (j = i + 1u; j < 24u; ++j) {
                uint32_t pidx = zc_leech_pair24_encode(i, j);
                uint32_t di = 99u, dj = 99u;
                assert(pidx == seen);
                zc_leech_pair24_decode(pidx, &di, &dj);
                assert(di == i && dj == j);
                ++seen;
            }
        }
        assert(seen == ZC_LEECH_PAIR24_COUNT);
    }

    /* 2b. Exhaustively check ALL 196,560 minimal vectors:
     *     exact norm^2 == 32, exact IsLeechWord membership, exact bijection! */
    for (code = 0u; code < ZC_LEECH_MIN_VECTORS; ++code) {
        int8_t   x8[24];
        int32_t  x32[24];
        int32_t  norm_sq = 0;
        uint32_t nnz = 0u;
        uint32_t negs = 0u;
        uint32_t max_abs = 0u;
        uint32_t inv_code = UINT32_MAX;
        uint32_t k;

        assert(zc_leech_decode_code_i8(code, x8) == ZC_LEECH_OK);
        for (k = 0u; k < 24u; ++k) {
            int32_t v = (int32_t)x8[k];
            uint32_t av = (v < 0) ? (uint32_t)(-v) : (uint32_t)v;
            x32[k] = v;
            norm_sq += v * v;
            if (v != 0) { ++nnz; }
            if (v < 0) { ++negs; }
            if (av > max_abs) { max_abs = av; }
        }
        assert(norm_sq == (int32_t)ZC_LEECH_MIN_NORM_SQ);
        assert(zc_leech_is_member_i32(x32));
        assert(zc_leech_encode_exact_i8(x8, &inv_code) == ZC_LEECH_OK);
        assert(inv_code == code);

        if (code < ZC_LEECH_TYPE3_OFFSET) {
            assert(max_abs == 4u && nnz == 2u);
            ++cnt_t2;
        } else if (code < ZC_LEECH_TYPE4_OFFSET) {
            assert(max_abs == 2u && nnz == 8u && (negs & 1u) == 0u);
            ++cnt_t3;
        } else {
            assert(max_abs == 3u && nnz == 24u);
            ++cnt_t4;
        }
    }

    assert(cnt_t2 == 1104u);
    assert(cnt_t3 == 97152u);
    assert(cnt_t4 == 98304u);
    assert(cnt_t2 + cnt_t3 + cnt_t4 == 196560u);

    /* 2c. Negative controls: out-of-range codes & non-Leech vectors rejected cleanly. */
    {
        int8_t  z8[24];
        int32_t bad[24];
        uint32_t inv = 0u;
        assert(zc_leech_decode_code_i8(ZC_LEECH_MIN_VECTORS, z8) == ZC_LEECH_ERR_CODE);
        assert(zc_leech_decode_code_i8(0x3FFFFu, z8) == ZC_LEECH_ERR_CODE);

        /* Norm-16 root attempt (+4, 0^23) -> sum = 4 != 0 (mod 8) -> NOT in Lambda_24! */
        memset(bad, 0, sizeof(bad));
        bad[0] = 4;
        assert(!zc_leech_is_member_i32(bad));

        /* Mixed parity -> NOT in Lambda_24 */
        bad[0] = 4; bad[1] = 1;
        assert(!zc_leech_is_member_i32(bad));

        /* Valid octad with ODD minus count -> NOT in Lambda_24 */
        assert(zc_leech_decode_code_i8(ZC_LEECH_TYPE3_OFFSET, z8) == ZC_LEECH_OK);
        for (i = 0u; i < 24u; ++i) { bad[i] = (int32_t)z8[i]; }
        for (i = 0u; i < 24u; ++i) {
            if (bad[i] != 0) { bad[i] = -bad[i]; break; }
        }
        assert(!zc_leech_is_member_i32(bad));

        /* Non-Golay weight-8 support (bits 0..7) -> NOT in Lambda_24 */
        memset(bad, 0, sizeof(bad));
        for (i = 0u; i < 8u; ++i) { bad[i] = 2; }
        assert(!zc_golay24_is_codeword(0xFFu));
        assert(!zc_leech_is_member_i32(bad));

        /* Type-4 with flipped sign on the 3 -> wrong sum mod 8 -> NOT in Lambda_24 */
        assert(zc_leech_decode_code_i8(ZC_LEECH_TYPE4_OFFSET, z8) == ZC_LEECH_OK);
        z8[0] = (int8_t)(-z8[0]);
        assert(zc_leech_encode_exact_i8(z8, &inv) == ZC_LEECH_ERR_CODE);
    }

    /* 2d. Lattice closure, evenness (16 | ||z||^2), & integrality (8 | <x, y>) across 500 pairs. */
    for (i = 0u; i < 500u; ++i) {
        uint32_t c1 = (uint32_t)(rng_next_u64() % ZC_LEECH_MIN_VECTORS);
        uint32_t c2 = (uint32_t)(rng_next_u64() % ZC_LEECH_MIN_VECTORS);
        int8_t   a8[24], b8[24];
        int32_t  comb[24];
        int64_t  dot = 0;
        int64_t  nsq = 0;
        uint32_t k;
        assert(zc_leech_decode_code_i8(c1, a8) == ZC_LEECH_OK);
        assert(zc_leech_decode_code_i8(c2, b8) == ZC_LEECH_OK);
        for (k = 0u; k < 24u; ++k) {
            dot += (int64_t)a8[k] * (int64_t)b8[k];
            comb[k] = 3 * (int32_t)a8[k] - 2 * (int32_t)b8[k];
            nsq += (int64_t)comb[k] * (int64_t)comb[k];
        }
        assert((dot % 8) == 0);
        assert(zc_leech_is_member_i32(comb));
        assert((nsq % 16) == 0);
        assert(nsq == 0 || nsq >= 32); /* no roots of norm 16! */
    }

    printf("[PASS] Test 2 (Leech Lambda_24 Minimal Shell): 196,560 = 1104 + 97152 + 98304 "
           "exhaustive bijection, norm^2=32, IsLeechWord & even/integral closure exact\n");
}

/* ============================================================================
 * TEST 3 — Exactness of Fast Quantizer vs Brute-Force 196,560 Argmax & Codecs
 * ============================================================================ */

static void test_leech_quantizer_exactness_and_codecs(void) {
    uint32_t trial;

    /* 3a. Compare zc_leech_quantize_shell1_f32 against brute-force scan over ALL 196,560
     *     minimal vectors on 8 diverse vectors (Gaussian, 2-sparse, 8-sparse, uniform). */
    for (trial = 0u; trial < 8u; ++trial) {
        float    v[24];
        float    opt_s = 0.0f;
        uint32_t ty = 0u;
        uint32_t fast_code;
        float    fast_dot = 0.0f;
        float    bf_best_dot = -3.4e38f;
        uint32_t c;
        uint32_t k;

        for (k = 0u; k < 24u; ++k) {
            if (trial == 0u) {
                /* Strongly 2-sparse -> exercises Type-2 optimum */
                v[k] = (k == 5u) ? 7.5f : ((k == 19u) ? -6.8f : 0.05f * rng_gaussian());
            } else if (trial == 1u) {
                /* Octad-aligned -> exercises Type-3 optimum */
                uint32_t oct = zc_golay24_encode((uint32_t)ZC_LEECH_OCTAD_MSG[123]);
                v[k] = (((oct >> k) & 1u) != 0u) ? ((k & 1u) ? -2.2f : 2.1f) : (0.05f * rng_gaussian());
            } else {
                v[k] = rng_gaussian();
            }
        }

        fast_code = zc_leech_quantize_shell1_f32(v, &opt_s, &ty);
        assert(fast_code < ZC_LEECH_MIN_VECTORS);
        assert(ty >= 2u && ty <= 4u);

        for (c = 0u; c < ZC_LEECH_MIN_VECTORS; ++c) {
            int8_t x8[24];
            float  dot = 0.0f;
            (void)zc_leech_decode_code_i8(c, x8);
            for (k = 0u; k < 24u; ++k) {
                dot += v[k] * (float)x8[k];
            }
            if (dot > bf_best_dot) {
                bf_best_dot = dot;
            }
            if (c == fast_code) {
                fast_dot = dot;
            }
        }
        assert(zc_leech_fabsf(fast_dot - bf_best_dot) < 1e-4f);
        assert(zc_leech_fabsf(opt_s - fast_dot * (1.0f / 32.0f)) < 1e-5f);
    }

    /* 3b. Zero / non-finite guard + uBF14 scale precision + 32b/36b/48b pack/unpack round-trips. */
    {
        float zeros[24];
        float s = 1.0f;
        uint32_t ty = 0u;
        uint32_t code;
        memset(zeros, 0, sizeof(zeros));
        code = zc_leech_quantize_shell1_f32(zeros, &s, &ty);
        assert(code < ZC_LEECH_MIN_VECTORS && s == 0.0f);

        /* uBF14 relative accuracy across 10^-20 .. 10^20 */
        {
            float val = 1e-20f;
            uint32_t step;
            for (step = 0u; step < 80u; ++step) {
                uint32_t u14 = zc_leech_ubf14_encode(val);
                float dec = zc_leech_ubf14_decode(u14);
                float rel = zc_leech_fabsf(dec - val) / val;
                assert(rel < 0.0085f); /* < 0.85% max relative error (6-bit mantissa) */
                val *= 3.16227766f;
            }
            assert(zc_leech_ubf14_encode(0.0f) == 0u);
            assert(zc_leech_ubf14_encode(-1.5f) == 0u);
            assert(zc_leech_ubf14_decode(0u) == 0.0f);
            assert(zc_leech_isfinite_f32(zc_leech_ubf14_decode(0x3FFFu)));
        }

        /* 32-bit, 36-bit, 48-bit codec bit-exact round-trips */
        {
            uint32_t blk = zc_leech32_pack(196559u, 0.375f);
            uint32_t uc = 0u;
            float    us = 0.0f;
            zc_leech32_unpack(blk, &uc, &us);
            assert(uc == 196559u);
            assert(zc_leech_fabsf(us - 0.375f) < 1e-3f);
        }
        {
            uint8_t buf9[9];
            uint8_t buf5[5];
            uint32_t a1 = 196559u, a2 = 98255u, b1 = 1104u, b2 = 123456u;
            uint32_t oa1 = 0u, oa2 = 0u, ob1 = 0u, ob2 = 0u;
            zc_leech36_write_pair(buf9, a1, a2, b1, b2);
            zc_leech36_read_pair(buf9, &oa1, &oa2, &ob1, &ob2);
            assert(oa1 == a1 && oa2 == a2 && ob1 == b1 && ob2 == b2);
            zc_leech36_write_single(buf5, a1, b2);
            zc_leech36_read_single(buf5, &oa1, &ob2);
            assert(oa1 == a1 && ob2 == b2);
        }
        {
            uint8_t buf6[6];
            uint32_t oc1 = 0u, oc2 = 0u, oq1 = 0u, oq2 = 0u;
            zc_leech48_pack(buf6, 196559u, 98256u, 63u, 42u);
            zc_leech48_unpack(buf6, &oc1, &oc2, &oq1, &oq2);
            assert(oc1 == 196559u && oc2 == 98256u && oq1 == 63u && oq2 == 42u);
        }
    }

    /* 3c. Verify fused zc_leech_block_dot_f32 matches explicit decode-then-dot across all 3 types. */
    {
        float x[24];
        uint32_t k;
        uint32_t t;
        for (k = 0u; k < 24u; ++k) {
            x[k] = rng_gaussian();
        }
        for (t = 0u; t < 300u; ++t) {
            uint32_t code;
            int8_t   q[24];
            float    ref = 0.0f;
            float    fused;
            if (t < 100u) {
                code = (uint32_t)(rng_next_u64() % ZC_LEECH_TYPE2_COUNT);
            } else if (t < 200u) {
                code = ZC_LEECH_TYPE3_OFFSET + (uint32_t)(rng_next_u64() % ZC_LEECH_TYPE3_COUNT);
            } else {
                code = ZC_LEECH_TYPE4_OFFSET + (uint32_t)(rng_next_u64() % ZC_LEECH_TYPE4_COUNT);
            }
            assert(zc_leech_decode_code_i8(code, q) == ZC_LEECH_OK);
            for (k = 0u; k < 24u; ++k) {
                ref += (float)q[k] * x[k];
            }
            fused = zc_leech_block_dot_f32(code, x);
            assert(zc_leech_fabsf(fused - ref) < 1e-4f);
        }
    }

    printf("[PASS] Test 3 (Fast Quantizer & Codecs): 8/8 exact global argmax vs 196,560 brute-force, "
           "uBF14 <0.85%% err, 32b/36b/48b & fused dot exact\n");
}

/* ============================================================================
 * TEST 4 — Honest True-bpw GEMV Parity & Gaussian Distortion vs E8-240 & FP32
 * ============================================================================ */

#define BENCH_ROWS 64u
#define BENCH_COLS 384u  /* LCM(24, 8) = 24 -> 16 Leech blocks/row, 48 E8 blocks/row */
#define BENCH_LEECH_BPR (BENCH_COLS / 24u)
#define BENCH_E8_BPR    (BENCH_COLS / 8u)
#define BENCH_E8_SBPR   ((BENCH_E8_BPR + 1u) / 2u)

static float    g_w[BENCH_ROWS * BENCH_COLS];
static float    g_x[BENCH_COLS];
static float    g_y_fp32[BENCH_ROWS];
static float    g_y_leech32[BENCH_ROWS];
static float    g_y_leech36[BENCH_ROWS];
static float    g_y_leech48[BENCH_ROWS];
static float    g_y_e8_100[BENCH_ROWS];
static float    g_y_e8_150[BENCH_ROWS];
static float    g_deq_row[BENCH_COLS];

static uint32_t g_leech32_buf[BENCH_ROWS * BENCH_LEECH_BPR];
static uint8_t  g_leech36_buf[BENCH_ROWS * ((BENCH_LEECH_BPR * 9u + 1u) / 2u)];
static float    g_leech36_s1[BENCH_ROWS];
static float    g_leech36_s2[BENCH_ROWS];
static uint8_t  g_leech48_buf[BENCH_ROWS * BENCH_LEECH_BPR * 6u];
static float    g_leech48_s1[BENCH_ROWS];
static float    g_leech48_s2[BENCH_ROWS];

static uint8_t  g_e8_codes[BENCH_ROWS * BENCH_E8_BPR];
static uint8_t  g_e8_scales4[BENCH_ROWS * BENCH_E8_SBPR];
static float    g_e8_rscale[BENCH_ROWS];

static void verify_leech_matrix_and_metrics(
    const char          *label,
    const ZcLeechMatrix *m,
    const float         *w_orig,
    const float         *x,
    const float         *y_fp32,
    float               *y_out,
    double              *out_w_snr_db,
    double              *out_y_snr_db
) {
    uint32_t r;
    uint32_t c;
    double   w_sig_sq = 0.0;
    double   w_err_sq = 0.0;
    double   y_sig_sq = 0.0;
    double   y_err_sq = 0.0;
    float    max_gemv_parity = 0.0f;

    assert(zc_leech_gemv_f32(m, x, y_out) == ZC_LEECH_OK);

    for (r = 0u; r < m->rows; ++r) {
        const float *wrow = w_orig + (size_t)r * (size_t)m->cols;
        float        ref_dot = 0.0f;
        float        parity_err;
        double       yd;

        assert(zc_leech_dequantize_row_f32(m, r, g_deq_row) == ZC_LEECH_OK);

        /* Verify EVERY quantized block code decodes to an exact Lambda_24 member! */
        if (m->mode == ZC_LEECH_MODE_1S_32B) {
            const uint32_t *brow = m->blocks32 + (size_t)r * (size_t)m->blocks_per_row;
            uint32_t b;
            for (b = 0u; b < m->blocks_per_row; ++b) {
                uint32_t code = 0u;
                int8_t   q8[24];
                int32_t  q32[24];
                uint32_t k;
                zc_leech32_unpack(brow[b], &code, NULL);
                assert(zc_leech_decode_code_i8(code, q8) == ZC_LEECH_OK);
                for (k = 0u; k < 24u; ++k) { q32[k] = (int32_t)q8[k]; }
                assert(zc_leech_is_member_i32(q32));
            }
        } else if (m->mode == ZC_LEECH_MODE_2S_48B) {
            const uint8_t *prow = m->packed_bytes + (size_t)r * (size_t)m->row_bytes;
            uint32_t b;
            for (b = 0u; b < m->blocks_per_row; ++b) {
                uint32_t c1 = 0u, c2 = 0u;
                int8_t   q1[24], q2[24];
                int32_t  q1_32[24], q2_32[24];
                uint32_t k;
                zc_leech48_unpack(prow + (size_t)b * 6u, &c1, &c2, NULL, NULL);
                assert(zc_leech_decode_code_i8(c1, q1) == ZC_LEECH_OK);
                assert(zc_leech_decode_code_i8(c2, q2) == ZC_LEECH_OK);
                for (k = 0u; k < 24u; ++k) {
                    q1_32[k] = (int32_t)q1[k];
                    q2_32[k] = (int32_t)q2[k];
                }
                assert(zc_leech_is_member_i32(q1_32));
                assert(zc_leech_is_member_i32(q2_32));
            }
        }

        for (c = 0u; c < m->cols; ++c) {
            double d = (double)wrow[c] - (double)g_deq_row[c];
            w_err_sq += d * d;
            w_sig_sq += (double)wrow[c] * (double)wrow[c];
            ref_dot  += g_deq_row[c] * x[c];
        }

        parity_err = zc_leech_fabsf(y_out[r] - ref_dot);
        if (parity_err > max_gemv_parity) {
            max_gemv_parity = parity_err;
        }
        assert(parity_err < 1e-3f);

        yd = (double)y_fp32[r] - (double)y_out[r];
        y_err_sq += yd * yd;
        y_sig_sq += (double)y_fp32[r] * (double)y_fp32[r];
    }

    *out_w_snr_db = calc_snr_db(w_err_sq, w_sig_sq);
    *out_y_snr_db = calc_snr_db(y_err_sq, y_sig_sq);

    printf("  %-22s | true_bpw=%.4f (%5zu B) | W relL2=%.4f (%5.2f dB) | "
           "GEMV relL2=%.4f (%5.2f dB) | fused_err=%.2e\n",
           label,
           (double)zc_leech_honest_true_bpw(m),
           zc_leech_total_bytes(m),
           calc_rel_l2(w_err_sq, w_sig_sq),
           *out_w_snr_db,
           calc_rel_l2(y_err_sq, y_sig_sq),
           *out_y_snr_db,
           (double)max_gemv_parity);
}

static void eval_e8_baseline(
    const char       *label,
    const ZcE8Matrix *m,
    const float      *w_orig,
    const float      *x,
    const float      *y_fp32,
    float            *y_out,
    double           *out_w_snr_db
) {
    uint32_t r;
    double   w_sig_sq = 0.0;
    double   w_err_sq = 0.0;
    double   y_sig_sq = 0.0;
    double   y_err_sq = 0.0;

    assert(zc_e8_gemv_f32(m, x, y_out) == ZC_CLF_OK);
    for (r = 0u; r < m->rows; ++r) {
        const float   *wrow = w_orig + (size_t)r * (size_t)m->cols;
        const uint8_t *crow = m->codes + (size_t)r * (size_t)m->blocks_per_row;
        const uint8_t *srow = m->has_4bit_scales
            ? (m->block_scales4 + (size_t)r * (size_t)m->scale_bytes_per_row)
            : NULL;
        uint32_t b;
        double   yd;
        for (b = 0u; b < m->blocks_per_row; ++b) {
            float dec[8];
            float sc = m->row_scale[r];
            uint32_t k;
            if (m->has_4bit_scales != 0u) {
                uint32_t sb = (uint32_t)srow[b >> 1u];
                uint32_t qs = ((b & 1u) == 0u) ? (sb & 0x0Fu) : (sb >> 4u);
                sc *= (float)qs;
            }
            assert(zc_e8_decode_root_f32(crow[b], sc, dec) == ZC_CLF_OK);
            for (k = 0u; k < 8u; ++k) {
                double wi = (double)wrow[(size_t)b * 8u + k];
                double d  = wi - (double)dec[k];
                w_err_sq += d * d;
                w_sig_sq += wi * wi;
            }
        }
        yd = (double)y_fp32[r] - (double)y_out[r];
        y_err_sq += yd * yd;
        y_sig_sq += (double)y_fp32[r] * (double)y_fp32[r];
    }

    *out_w_snr_db = calc_snr_db(w_err_sq, w_sig_sq);
    printf("  %-22s | true_bpw=%.4f (%5zu B) | W relL2=%.4f (%5.2f dB) | "
           "GEMV relL2=%.4f (%5.2f dB)\n",
           label,
           (double)zc_e8_honest_true_bpw(m),
           zc_e8_total_bytes(m),
           calc_rel_l2(w_err_sq, w_sig_sq),
           *out_w_snr_db,
           calc_rel_l2(y_err_sq, y_sig_sq),
           calc_snr_db(y_err_sq, y_sig_sq));
}

static void test_leech_vs_e8_gemv_and_distortion(void) {
    uint32_t r;
    uint32_t c;
    uint32_t tc1[3] = { 0u, 0u, 0u };
    uint32_t tc2[3] = { 0u, 0u, 0u };
    uint32_t tc3[3] = { 0u, 0u, 0u };
    ZcLeechMatrix m_l32;
    ZcLeechMatrix m_l36;
    ZcLeechMatrix m_l48;
    ZcE8Matrix    m_e8_100;
    ZcE8Matrix    m_e8_150;
    double snr_l32 = 0.0, ysnr_l32 = 0.0;
    double snr_l36 = 0.0, ysnr_l36 = 0.0;
    double snr_l48 = 0.0, ysnr_l48 = 0.0;
    double snr_e8_100 = 0.0, snr_e8_150 = 0.0;

    for (r = 0u; r < BENCH_ROWS; ++r) {
        for (c = 0u; c < BENCH_COLS; ++c) {
            g_w[(size_t)r * BENCH_COLS + c] = rng_gaussian();
        }
    }
    for (c = 0u; c < BENCH_COLS; ++c) {
        g_x[c] = rng_gaussian();
    }
    for (r = 0u; r < BENCH_ROWS; ++r) {
        float acc = 0.0f;
        for (c = 0u; c < BENCH_COLS; ++c) {
            acc += g_w[(size_t)r * BENCH_COLS + c] * g_x[c];
        }
        g_y_fp32[r] = acc;
    }

    /* Quantize Leech modes */
    assert(zc_leech_quantize_1s32_f32(g_w, BENCH_ROWS, BENCH_COLS, g_leech32_buf, tc1) == ZC_LEECH_OK);
    memset(&m_l32, 0, sizeof(m_l32));
    m_l32.blocks32       = g_leech32_buf;
    m_l32.rows           = BENCH_ROWS;
    m_l32.cols           = BENCH_COLS;
    m_l32.blocks_per_row = BENCH_LEECH_BPR;
    m_l32.mode           = ZC_LEECH_MODE_1S_32B;
    assert(zc_leech_fabsf(zc_leech_honest_true_bpw(&m_l32) - (4.0f / 3.0f)) < 1e-6f);

    assert(zc_leech_quantize_2s36_f32(g_w, BENCH_ROWS, BENCH_COLS,
                                      g_leech36_buf, g_leech36_s1, g_leech36_s2, tc2) == ZC_LEECH_OK);
    memset(&m_l36, 0, sizeof(m_l36));
    m_l36.packed_bytes   = g_leech36_buf;
    m_l36.row_scale1     = g_leech36_s1;
    m_l36.row_scale2     = g_leech36_s2;
    m_l36.rows           = BENCH_ROWS;
    m_l36.cols           = BENCH_COLS;
    m_l36.blocks_per_row = BENCH_LEECH_BPR;
    m_l36.row_bytes      = zc_leech36_row_bytes(BENCH_LEECH_BPR);
    m_l36.mode           = ZC_LEECH_MODE_2S_36B;

    assert(zc_leech_quantize_2s48_f32(g_w, BENCH_ROWS, BENCH_COLS,
                                      g_leech48_buf, g_leech48_s1, g_leech48_s2, tc3) == ZC_LEECH_OK);
    memset(&m_l48, 0, sizeof(m_l48));
    m_l48.packed_bytes   = g_leech48_buf;
    m_l48.row_scale1     = g_leech48_s1;
    m_l48.row_scale2     = g_leech48_s2;
    m_l48.rows           = BENCH_ROWS;
    m_l48.cols           = BENCH_COLS;
    m_l48.blocks_per_row = BENCH_LEECH_BPR;
    m_l48.row_bytes      = BENCH_LEECH_BPR * 6u;
    m_l48.mode           = ZC_LEECH_MODE_2S_48B;

    printf("\n[BENCH] Honest True-bpw Distortion & GEMV (Gaussian %ux%u = %u weights, FP32=32.0000 bpw):\n",
           BENCH_ROWS, BENCH_COLS, BENCH_ROWS * BENCH_COLS);
    verify_leech_matrix_and_metrics("Leech-1S-32b (self)", &m_l32, g_w, g_x, g_y_fp32, g_y_leech32, &snr_l32, &ysnr_l32);
    verify_leech_matrix_and_metrics("Leech-2S-36b (+row)", &m_l36, g_w, g_x, g_y_fp32, g_y_leech36, &snr_l36, &ysnr_l36);
    verify_leech_matrix_and_metrics("Leech-2S-48b (+row)", &m_l48, g_w, g_x, g_y_fp32, g_y_leech48, &snr_l48, &ysnr_l48);

    /* E8-240 baselines on the EXACT SAME matrix & activation vector */
    assert(zc_e8_quantize_matrix_f32(g_w, BENCH_ROWS, BENCH_COLS, g_e8_codes, NULL, g_e8_rscale, NULL) == ZC_CLF_OK);
    memset(&m_e8_100, 0, sizeof(m_e8_100));
    m_e8_100.codes               = g_e8_codes;
    m_e8_100.block_scales4       = NULL;
    m_e8_100.row_scale           = g_e8_rscale;
    m_e8_100.rows                = BENCH_ROWS;
    m_e8_100.cols                = BENCH_COLS;
    m_e8_100.blocks_per_row      = BENCH_E8_BPR;
    m_e8_100.scale_bytes_per_row = 0u;
    m_e8_100.has_4bit_scales     = 0u;
    eval_e8_baseline("E8-240 1.00 (+row)", &m_e8_100, g_w, g_x, g_y_fp32, g_y_e8_100, &snr_e8_100);

    assert(zc_e8_quantize_matrix_f32(g_w, BENCH_ROWS, BENCH_COLS, g_e8_codes, g_e8_scales4, g_e8_rscale, NULL) == ZC_CLF_OK);
    memset(&m_e8_150, 0, sizeof(m_e8_150));
    m_e8_150.codes               = g_e8_codes;
    m_e8_150.block_scales4       = g_e8_scales4;
    m_e8_150.row_scale           = g_e8_rscale;
    m_e8_150.rows                = BENCH_ROWS;
    m_e8_150.cols                = BENCH_COLS;
    m_e8_150.blocks_per_row      = BENCH_E8_BPR;
    m_e8_150.scale_bytes_per_row = BENCH_E8_SBPR;
    m_e8_150.has_4bit_scales     = 1u;
    eval_e8_baseline("E8-240 1.50 (+row)", &m_e8_150, g_w, g_x, g_y_fp32, g_y_e8_150, &snr_e8_150);

    printf("  Leech-1S type mix: T2=%u, T3=%u, T4=%u (total=%u blocks)\n",
           tc1[0], tc1[1], tc1[2], tc1[0] + tc1[1] + tc1[2]);

    /* Honest quality assertions */
    assert(snr_l32 > 3.5);
    assert(snr_l36 > snr_e8_150 + 1.5); /* Leech 2-stage @ 1.50 payload beats E8-240 1.50 by >1.5 dB! */
    assert(snr_l48 > snr_l36 + 0.5);    /* 48b block scales beat 36b row scales by >0.5 dB! */
    assert(snr_l48 > 7.8);

    /* Odd blocks_per_row edge-case check for Mode 1 (36-bit trailing 5-byte block): 2 x 72 (3 blocks/row). */
    {
        float    w_odd[2 * 72];
        float    x_odd[72];
        float    y_odd[2];
        float    deq_odd[72];
        uint8_t  p_odd[2 * 14]; /* (3*9 + 1)/2 = 14 bytes/row */
        float    s1_odd[2], s2_odd[2];
        ZcLeechMatrix m_odd;
        uint32_t k;
        for (k = 0u; k < 2u * 72u; ++k) { w_odd[k] = rng_gaussian(); }
        for (k = 0u; k < 72u; ++k) { x_odd[k] = rng_gaussian(); }
        assert(zc_leech36_row_bytes(3u) == 14u);
        assert(zc_leech_quantize_2s36_f32(w_odd, 2u, 72u, p_odd, s1_odd, s2_odd, NULL) == ZC_LEECH_OK);
        memset(&m_odd, 0, sizeof(m_odd));
        m_odd.packed_bytes   = p_odd;
        m_odd.row_scale1     = s1_odd;
        m_odd.row_scale2     = s2_odd;
        m_odd.rows           = 2u;
        m_odd.cols           = 72u;
        m_odd.blocks_per_row = 3u;
        m_odd.row_bytes      = 14u;
        m_odd.mode           = ZC_LEECH_MODE_2S_36B;
        assert(zc_leech_gemv_f32(&m_odd, x_odd, y_odd) == ZC_LEECH_OK);
        for (r = 0u; r < 2u; ++r) {
            float ref = 0.0f;
            assert(zc_leech_dequantize_row_f32(&m_odd, r, deq_odd) == ZC_LEECH_OK);
            for (k = 0u; k < 72u; ++k) { ref += deq_odd[k] * x_odd[k]; }
            assert(zc_leech_fabsf(y_odd[r] - ref) < 1e-4f);
        }
    }

    printf("[PASS] Test 4 (GEMV & Distortion): Leech-2S-36b (%.2f dB) & Leech-2S-48b (%.2f dB) "
           "beat E8-240 1.50 bpw (%.2f dB); odd-block 36b exact\n",
           snr_l36, snr_l48, snr_e8_150);
}

int main(void) {
    test_golay24_exhaustive();
    test_leech_minimal_vectors_exhaustive();
    test_leech_quantizer_exactness_and_codecs();
    test_leech_vs_e8_gemv_and_distortion();
    printf("\nALL LEECH LATTICE LAMBDA_24 & GOLAY G_24 TESTS PASSED (0 malloc, strict ISO C11)!\n");
    return 0;
}
