/*
 * test_walsh_delsarte.c — Exhaustive Verification Suite for
 *                         `csrc/zc_walsh_delsarte.h`.
 *
 * Strict ISO C11:
 *   - ZERO malloc/calloc/realloc/free/<stdlib.h>
 *   - ZERO __int128, ZERO VLAs, ZERO GNU extensions, ZERO floating-point
 *   - Compiles cleanly under:
 *       -std=c11 -O3 -Wall -Wextra -Werror -Wpedantic -Wvla -Wshadow -Wstrict-prototypes -UNDEBUG
 *       -fsanitize=undefined -fno-sanitize-recover=all
 *       -Wl,--wrap=malloc -Wl,--wrap=calloc -Wl,--wrap=realloc -Wl,--wrap=free
 */

#include <assert.h>
#include <inttypes.h>
#include <limits.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>

#include "zc_walsh_delsarte.h"

/* Deterministic PRNG (xorshift64*) for reproducible tests. */
static uint64_t next_u64(uint64_t *state) {
    uint64_t x = *state;
    x ^= x >> 12u;
    x ^= x << 25u;
    x ^= x >> 27u;
    *state = x;
    return x * 2685821657736338717ULL;
}

/* ============================================================================
 * TEST 1 — Exact FWHT Involution, Reference Cross-Check & Parseval (n = 1..10)
 * ============================================================================ */

static void test_fwht_involution_and_parseval(void) {
    int64_t orig[1024];
    int64_t hat[1024];
    int64_t inv[1024];
    uint64_t rng = 0x123456789ABCDEF0ULL;

    for (uint32_t n = 1u; n <= 10u; ++n) {
        const size_t len = (size_t)1u << n;

        /* 1a. Deterministic pseudo-random signed inputs. */
        for (size_t i = 0u; i < len; ++i) {
            int64_t v = (int64_t)(next_u64(&rng) % 2001ULL) - 1000;
            orig[i] = v;
            hat[i] = v;
        }
        assert(zc_fwht_i64(hat, n) == ZC_WD_OK);

        /* Direct O(4^n) reference cross-check for n = 1..6. */
        if (n <= 6u) {
            for (size_t s = 0u; s < len; ++s) {
                int64_t ref = 0;
                for (size_t x = 0u; x < len; ++x) {
                    uint32_t p = zc_wd_popcnt_u32((uint32_t)(s & x));
                    ref += ((p & 1u) != 0u) ? -orig[x] : orig[x];
                }
                assert(hat[s] == ref);
            }
        }

        /* Exact Parseval identity: sum f_hat^2 == 2^n * sum f^2. */
        bool parseval_ok = false;
        assert(zc_fwht_verify_parseval(orig, hat, n, &parseval_ok) == ZC_WD_OK);
        assert(parseval_ok);

        /* Exact involution: FWHT(FWHT(x)) == 2^n * x. */
        for (size_t i = 0u; i < len; ++i) {
            inv[i] = hat[i];
        }
        assert(zc_fwht_i64(inv, n) == ZC_WD_OK);
        const int64_t scale = (int64_t)len;
        for (size_t i = 0u; i < len; ++i) {
            assert(inv[i] == scale * orig[i]);
        }

        /* 1b. Perturbing a single coefficient breaks Parseval. */
        hat[0] += 1;
        bool broken_ok = true;
        assert(zc_fwht_verify_parseval(orig, hat, n, &broken_ok) == ZC_WD_OK);
        assert(!broken_ok);
    }

    /* 1c. Overflow and invalid argument rejection. */
    {
        int64_t ov_buf[2] = { INT64_MAX, 1 };
        assert(zc_fwht_i64(ov_buf, 1u) == ZC_WD_ERR_OVERFLOW);
        assert(zc_fwht_i64(ov_buf, ZC_FWHT_MAX_N + 1u) == ZC_WD_ERR_INVALID_ARG);
        assert(zc_fwht_i64(NULL, 1u) == ZC_WD_ERR_INVALID_ARG);
    }
    printf("[PASS] TEST 1: Exact FWHT involution + Parseval (n = 1..10) + O(4^n) reference\n");
}

/* ============================================================================
 * TEST 2 — Exact Hypercube Autocorrelation (Wiener-Khinchin) & Cut Sparsity
 * ============================================================================ */

static void test_fwht_autocorr_and_cut_sparsity(void) {
    /* 2a. Exact autocorrelation cross-checked against O(4^n) definition (n = 1..7). */
    int64_t f[256];
    int64_t corr[256];
    int64_t corr_inplace[256];
    uint64_t rng = 0xCAFEBABE13370001ULL;

    for (uint32_t n = 1u; n <= 7u; ++n) {
        const size_t len = (size_t)1u << n;
        for (size_t i = 0u; i < len; ++i) {
            f[i] = (int64_t)(next_u64(&rng) % 21ULL) - 10;
            corr_inplace[i] = f[i];
        }
        assert(zc_fwht_autocorr_i64(f, corr, n) == ZC_WD_OK);
        assert(zc_fwht_autocorr_i64(corr_inplace, corr_inplace, n) == ZC_WD_OK);

        for (size_t a = 0u; a < len; ++a) {
            int64_t ref = 0;
            for (size_t x = 0u; x < len; ++x) {
                ref += f[x] * f[x ^ a];
            }
            assert(corr[a] == ref);
            assert(corr_inplace[a] == ref);
        }
    }

    /* 2b. Hypercube cut sparsity & Dirichlet spectral identity on Q_n (n = 2..8). */
    int64_t fhat[256];
    for (uint32_t n = 2u; n <= 8u; ++n) {
        const size_t len = (size_t)1u << n;
        ZcWalshCutCert cert;

        /* Dictator cut f(x) = bit 0 of x: exact tight equality in Walsh Poincare bound! */
        for (size_t x = 0u; x < len; ++x) {
            f[x] = (int64_t)(x & 1u);
            fhat[x] = f[x];
        }
        assert(zc_fwht_i64(fhat, n) == ZC_WD_OK);
        assert(zc_fwht_eval_cut_sparsity(f, fhat, n, &cert) == ZC_WD_OK);
        assert(cert.is_boolean_indicator);
        assert(cert.spectral_identity_holds);
        assert(cert.poincare_bound_holds);
        assert(cert.subset_size == (uint64_t)(len >> 1u));
        assert(cert.cut_edges == (uint64_t)(len >> 1u));
        /* Tight equality on dictator cut! */
        assert(zc_wd_u128_cmp(cert.spatial_energy_scaled, cert.poincare_lower_bound) == 0);

        /* Parity cut f(x) = popcnt(x) & 1: maximal cut on Q_n (cut_edges = n * 2^(n-1)). */
        for (size_t x = 0u; x < len; ++x) {
            f[x] = (int64_t)(zc_wd_popcnt_u32((uint32_t)x) & 1u);
            fhat[x] = f[x];
        }
        assert(zc_fwht_i64(fhat, n) == ZC_WD_OK);
        assert(zc_fwht_eval_cut_sparsity(f, fhat, n, &cert) == ZC_WD_OK);
        assert(cert.is_boolean_indicator);
        assert(cert.spectral_identity_holds);
        assert(cert.poincare_bound_holds);
        assert(cert.cut_edges == (uint64_t)n * (uint64_t)(len >> 1u));

        /* Hamming-ball cut f(x) = [popcnt(x) <= n/2]: exact spectral identity & cut bound. */
        for (size_t x = 0u; x < len; ++x) {
            f[x] = (zc_wd_popcnt_u32((uint32_t)x) <= (n / 2u)) ? 1 : 0;
            fhat[x] = f[x];
        }
        assert(zc_fwht_i64(fhat, n) == ZC_WD_OK);
        assert(zc_fwht_eval_cut_sparsity(f, fhat, n, &cert) == ZC_WD_OK);
        assert(cert.is_boolean_indicator);
        assert(cert.spectral_identity_holds);
        assert(cert.poincare_bound_holds);
        /* Integer cut sparsity bound: 2^n * |dS| >= 2 * |S| * (2^n - |S|). */
        assert((uint64_t)len * cert.cut_edges >=
               2ULL * cert.subset_size * ((uint64_t)len - cert.subset_size));
    }
    printf("[PASS] TEST 2: Exact hypercube autocorrelation + Walsh-kernel cut sparsity (Q_2..Q_8)\n");
}

/* ============================================================================
 * TEST 3 — Clifford Anticommutator SOC-SDP Tradeoff + Commuting Guardrail
 * ============================================================================ */

static void test_clifford_anticomm_tradeoff(void) {
    /* 3a. Pauli X and Z (2x2, scale s = 1): A^2 = B^2 = I, AB + BA = 0. */
    const int64_t X2[4] = { 0, 1, 1, 0 };
    const int64_t Z2[4] = { 1, 0, 0, -1 };
    for (int64_t v0 = -5; v0 <= 5; ++v0) {
        for (int64_t v1 = -5; v1 <= 5; ++v1) {
            int64_t v[2] = { v0, v1 };
            assert(zc_clifford_anticomm_verify_i64(X2, Z2, v, 2u, 1) == ZC_WD_OK);
        }
    }

    /* 3b. Scaled 2x2 Clifford generators (scale s = 3). */
    const int64_t X2s[4] = { 0, 3, 3, 0 };
    const int64_t Z2s[4] = { 3, 0, 0, -3 };
    const int64_t v2[2] = { 4, -7 };
    assert(zc_clifford_anticomm_verify_i64(X2s, Z2s, v2, 2u, 3) == ZC_WD_OK);

    /* 3c. 4x4 Dirac generators A = X tensor I, B = Z tensor X. */
    const int64_t A4[16] = {
        0, 0, 1, 0,
        0, 0, 0, 1,
        1, 0, 0, 0,
        0, 1, 0, 0
    };
    const int64_t B4[16] = {
        0, 1, 0, 0,
        1, 0, 0, 0,
        0, 0, 0, -1,
        0, 0, -1, 0
    };
    const int64_t v4[4] = { 3, -2, 5, -1 };
    assert(zc_clifford_anticomm_verify_i64(A4, B4, v4, 4u, 1) == ZC_WD_OK);

    /* 3d. Anti-illusion guardrail: commuting involutions Z, Z fail AB + BA = 0! */
    const int64_t v_e0[2] = { 1, 0 };
    assert(zc_clifford_anticomm_verify_i64(Z2, Z2, v_e0, 2u, 1) == ZC_WD_ERR_CLIFFORD_VIOLATION);

    printf("[PASS] TEST 3: Clifford anticommutator tradeoff (2x2 & 4x4) + commuting guardrail\n");
}

/* ============================================================================
 * TEST 4 — Exact Integer Delsarte-Gegenbauer Certificates (d=2, E8-240, Leech)
 * ============================================================================ */

static void test_delsarte_gegenbauer_certificates(void) {
    /* 4a. E8 exact integer kissing-number <= 240 & 7-design certificate. */
    uint64_t e8_bound = 0ULL;
    assert(zc_delsarte_verify_e8(&e8_bound) == ZC_WD_OK);
    assert(e8_bound == 240ULL);

    /* 4b. Leech Lambda_24 exact 11-design positivity (k=0..10) & kissing <= 196560. */
    uint64_t leech_bound = 0ULL;
    assert(zc_delsarte_verify_leech_k3(&leech_bound) == ZC_WD_OK);
    assert(leech_bound == 196560ULL);

    /* 4c. General verifier: d=2 hexagon kissing number <= 6. */
    {
        ZcWdRat d2[5];
        assert(zc_wd_rat_make(3, 8ULL, &d2[0]) == ZC_WD_OK);
        assert(zc_wd_rat_make(3, 4ULL, &d2[1]) == ZC_WD_OK);
        assert(zc_wd_rat_make(5, 8ULL, &d2[2]) == ZC_WD_OK);
        assert(zc_wd_rat_make(3, 8ULL, &d2[3]) == ZC_WD_OK);
        assert(zc_wd_rat_make(1, 8ULL, &d2[4]) == ZC_WD_OK);

        ZcWdRat grid[13];
        for (int p = -8; p <= 4; ++p) {
            assert(zc_wd_rat_make((int64_t)p, 8ULL, &grid[p + 8]) == ZC_WD_OK);
        }
        ZcWdRat b2;
        assert(zc_delsarte_verify_cert(2u, d2, 5u, grid, 13u, &b2) == ZC_WD_OK);
        assert(b2.num == 6 && b2.den == 1ULL);
    }

    /* 4d. Anti-illusion guardrail #1: negative Gegenbauer coeff MUST be rejected!
     *     (Bridge 03 counterexample: c = [13/64, 7/16, 3/8, 3/16, 0, -1/16, -1/64]
     *      gives false bound 72/13 < 6 if negative c_k were allowed.) */
    {
        ZcWdRat bad_c[7];
        assert(zc_wd_rat_make(13, 64ULL, &bad_c[0]) == ZC_WD_OK);
        assert(zc_wd_rat_make(7, 16ULL, &bad_c[1]) == ZC_WD_OK);
        assert(zc_wd_rat_make(3, 8ULL, &bad_c[2]) == ZC_WD_OK);
        assert(zc_wd_rat_make(3, 16ULL, &bad_c[3]) == ZC_WD_OK);
        bad_c[4] = zc_wd_rat_zero();
        assert(zc_wd_rat_make(-1, 16ULL, &bad_c[5]) == ZC_WD_OK);
        assert(zc_wd_rat_make(-1, 64ULL, &bad_c[6]) == ZC_WD_OK);

        ZcWdRat grid[4];
        assert(zc_wd_rat_make(-1, 1ULL, &grid[0]) == ZC_WD_OK);
        assert(zc_wd_rat_make(-1, 2ULL, &grid[1]) == ZC_WD_OK);
        assert(zc_wd_rat_make(0, 1ULL, &grid[2]) == ZC_WD_OK);
        assert(zc_wd_rat_make(1, 2ULL, &grid[3]) == ZC_WD_OK);
        ZcWdRat out_b;
        assert(zc_delsarte_verify_cert(2u, bad_c, 7u, grid, 4u, &out_b) ==
               ZC_WD_ERR_CERT_COEFF_NONPOS);
    }

    /* 4e. Anti-illusion guardrail #2: positive polynomial on [-1, 1/2] rejected! */
    {
        ZcWdRat pos_c[2] = { zc_wd_rat_from_i64(1), zc_wd_rat_from_i64(1) };
        ZcWdRat t_half;
        assert(zc_wd_rat_make(1, 2ULL, &t_half) == ZC_WD_OK);
        ZcWdRat out_b;
        assert(zc_delsarte_verify_cert(8u, pos_c, 2u, &t_half, 1u, &out_b) ==
               ZC_WD_ERR_CERT_POLY_POS);
    }

    /* 4f. Adversarial regressions (verifier-w11 #322):
     *     (1) dim = UINT32_MAX must not wrap 32-bit recurrence coeffs; P_k(1) == 1.
     *     (2) zc_wd_rat_div / zc_wd_rat_sub must reject zero-denominator / NULL args.
     *     (3) zc_delsarte_verify_cert must fail closed when grid_len == 0 or grid_t == NULL. */
    {
        ZcWdRat pk[5];
        ZcWdRat one = zc_wd_rat_from_i64(1);
        assert(zc_delsarte_zonal_eval_all(UINT32_MAX, 4u, one, pk) == ZC_WD_OK);
        for (uint32_t k = 0u; k <= 4u; ++k) {
            assert(pk[k].num == 1 && pk[k].den == 1ULL);
        }

        ZcWdRat bad_zero_den = { 1, 0ULL };
        ZcWdRat out_r = zc_wd_rat_zero();
        assert(zc_wd_rat_div(one, bad_zero_den, &out_r) == ZC_WD_ERR_INVALID_ARG);
        assert(zc_wd_rat_div(bad_zero_den, one, &out_r) == ZC_WD_ERR_INVALID_ARG);
        assert(zc_wd_rat_div(one, one, NULL) == ZC_WD_ERR_INVALID_ARG);
        assert(zc_wd_rat_sub(one, bad_zero_den, &out_r) == ZC_WD_ERR_INVALID_ARG);

        ZcWdRat c1[1] = { zc_wd_rat_from_i64(1) };
        ZcWdRat t0 = zc_wd_rat_zero();
        assert(zc_delsarte_verify_cert(8u, c1, 1u, &t0, 0u, &out_r) == ZC_WD_ERR_INVALID_ARG);
        assert(zc_delsarte_verify_cert(8u, c1, 1u, NULL, 0u, &out_r) == ZC_WD_ERR_INVALID_ARG);
        assert(zc_delsarte_verify_cert(8u, c1, 1u, NULL, 1u, &out_r) == ZC_WD_ERR_INVALID_ARG);
        ZcWdRat c_bad[1] = { { 1, 0ULL } };
        assert(zc_delsarte_verify_cert(8u, c_bad, 1u, &t0, 1u, &out_r) == ZC_WD_ERR_INVALID_ARG);
    }

    printf("[PASS] TEST 4: Exact Delsarte certificates (d=2 <= 6, E8 <= 240, Leech <= 196560) + guardrails\n");
}

/* ============================================================================
 * TEST 5 — Zero-Malloc Fractional Permissions (`ZcFracPerm` / `iris_lean` `Qp`)
 * ============================================================================ */

static void test_frac_perm_split_join_and_par_for(void) {
    ZcFracPerm full = zc_frac_full();
    assert(zc_frac_is_valid(full));
    assert(zc_frac_can_read(full));
    assert(zc_frac_can_write(full));

    /* 5a. Exact split(p, a, b) + join conservation across diverse ratios. */
    static const uint64_t weights_a[6] = { 1ULL, 1ULL, 3ULL, 7ULL, 17ULL, 999983ULL };
    static const uint64_t weights_b[6] = { 1ULL, 2ULL, 5ULL, 13ULL, 29ULL, 1000003ULL };
    for (size_t i = 0u; i < 6u; ++i) {
        ZcFracPerm p1, p2, merged;
        assert(zc_frac_split(full, weights_a[i], weights_b[i], &p1, &p2) == ZC_WD_OK);
        assert(zc_frac_can_read(p1) && !zc_frac_can_write(p1));
        assert(zc_frac_can_read(p2) && !zc_frac_can_write(p2));
        assert(zc_frac_lt(p1, full) && zc_frac_lt(p2, full));

        /* Nested split of p1. */
        ZcFracPerm p1a, p1b, p1_rejoined;
        assert(zc_frac_split(p1, 2ULL, 3ULL, &p1a, &p1b) == ZC_WD_OK);
        assert(zc_frac_join(p1a, p1b, &p1_rejoined) == ZC_WD_OK);
        assert(zc_frac_eq(p1_rejoined, p1));

        /* Rejoin p1 + p2 == 1/1 -> regains exclusive write! */
        assert(zc_frac_join(p1, p2, &merged) == ZC_WD_OK);
        assert(zc_frac_eq(merged, full));
        assert(zc_frac_can_write(merged));
    }

    /* 5b. `lt_iff_exists_add`: lo < hi => exists diff with join(lo, diff) == hi. */
    {
        ZcFracPerm lo, hi, diff, back;
        assert(zc_frac_make(2ULL, 7ULL, &lo) == ZC_WD_OK);
        assert(zc_frac_make(5ULL, 6ULL, &hi) == ZC_WD_OK);
        assert(zc_frac_lt(lo, hi));
        assert(zc_frac_sub(hi, lo, &diff) == ZC_WD_OK);
        assert(diff.num == 23ULL && diff.den == 42ULL);
        assert(zc_frac_join(lo, diff, &back) == ZC_WD_OK);
        assert(zc_frac_eq(back, hi));
        /* Reversed order must fail. */
        assert(zc_frac_sub(lo, hi, &diff) == ZC_WD_ERR_PERM_INVALID);
    }

    /* 5c. Exclusive disjointness: joining permissions summing > 1 MUST fail! */
    {
        ZcFracPerm two_thirds, half, out;
        assert(zc_frac_make(2ULL, 3ULL, &two_thirds) == ZC_WD_OK);
        assert(zc_frac_make(1ULL, 2ULL, &half) == ZC_WD_OK);
        assert(zc_frac_join(full, half, &out) == ZC_WD_ERR_PERM_OVERFLOW);
        assert(zc_frac_join(full, full, &out) == ZC_WD_ERR_PERM_OVERFLOW);
        assert(zc_frac_join(two_thirds, two_thirds, &out) == ZC_WD_ERR_PERM_OVERFLOW);
        assert(zc_frac_join(two_thirds, half, &out) == ZC_WD_ERR_PERM_OVERFLOW);
    }

    /* 5d. `par for` P-way equal partition sum_{i=0}^{P-1} (1/P) == 1. */
    {
        static const size_t p_cases[9] = { 1u, 2u, 3u, 4u, 7u, 8u, 16u, 32u, 64u };
        ZcFracPerm shares[64];
        for (size_t idx = 0u; idx < 9u; ++idx) {
            size_t P = p_cases[idx];
            assert(zc_frac_par_partition(full, P, shares, 64u) == ZC_WD_OK);
            for (size_t i = 0u; i < P; ++i) {
                assert(shares[i].num == 1ULL && shares[i].den == (uint64_t)P);
                assert(zc_frac_can_read(shares[i]));
                assert(zc_frac_can_write(shares[i]) == (P == 1u));
            }
            /* Partial rejoin of P-1 shares cannot write when P >= 2. */
            if (P >= 2u) {
                ZcFracPerm partial;
                assert(zc_frac_par_rejoin(shares, P - 1u, &partial) == ZC_WD_OK);
                assert(partial.num == (uint64_t)(P - 1u) && partial.den == (uint64_t)P);
                assert(!zc_frac_can_write(partial));
            }
            /* Full rejoin of all P shares restores 1/1 write permission. */
            ZcFracPerm total;
            assert(zc_frac_par_rejoin(shares, P, &total) == ZC_WD_OK);
            assert(zc_frac_eq(total, full));
            assert(zc_frac_can_write(total));
        }
    }

    /* 5e. Runtime `ZcFracSliceGuard` Law of Exclusivity (`E2012`) lifecycle. */
    {
        ZcFracSliceGuard guard;
        zc_frac_guard_init(&guard, 42ULL);

        /* Acquire 4 concurrent shared readers (`const T[]`). */
        ZcFracPerm rtok[4];
        for (size_t i = 0u; i < 4u; ++i) {
            assert(zc_frac_guard_acquire_read(&guard, &rtok[i]) == ZC_WD_OK);
            assert(zc_frac_can_read(rtok[i]) && !zc_frac_can_write(rtok[i]));
        }
        /* Exclusive writer (`mut T[]`) MUST be rejected while readers are active! */
        ZcFracPerm wtok;
        assert(zc_frac_guard_acquire_write(&guard, &wtok) == ZC_WD_ERR_PERM_EXCLUSIVITY);

        /* Release all 4 readers (out of order) -> restores full 1/1! */
        assert(zc_frac_guard_release_read(&guard, rtok[2]) == ZC_WD_OK);
        assert(zc_frac_guard_release_read(&guard, rtok[0]) == ZC_WD_OK);
        assert(zc_frac_guard_acquire_write(&guard, &wtok) == ZC_WD_ERR_PERM_EXCLUSIVITY);
        assert(zc_frac_guard_release_read(&guard, rtok[3]) == ZC_WD_OK);
        assert(zc_frac_guard_release_read(&guard, rtok[1]) == ZC_WD_OK);
        assert(guard.active_readers == 0ULL);
        assert(zc_frac_can_write(guard.available));

        /* Now exclusive write succeeds; concurrent read or second write fails! */
        assert(zc_frac_guard_acquire_write(&guard, &wtok) == ZC_WD_OK);
        assert(zc_frac_can_write(wtok));
        ZcFracPerm bad_tok;
        assert(zc_frac_guard_acquire_read(&guard, &bad_tok) == ZC_WD_ERR_PERM_EXCLUSIVITY);
        assert(zc_frac_guard_acquire_write(&guard, &bad_tok) == ZC_WD_ERR_PERM_EXCLUSIVITY);

        /* Release exclusive write -> slice back to full 1/1. */
        assert(zc_frac_guard_release_write(&guard, wtok) == ZC_WD_OK);
        assert(zc_frac_can_write(guard.available));
    }

    printf("[PASS] TEST 5: Zero-malloc ZcFracPerm split/join/par-for/exclusivity guard (E2012)\n");
}

static void test_sadl_spectral_collapse_probe(void) {
    /* n = 4 => len = 16 */
    int64_t buf[16];
    ZcSadlSpectralCert cert;

    /* 1. Nearly constant vector (massive DC shift, tiny variation): MUST detect collapse (< 5%). */
    for (int i = 0; i < 16; ++i) {
        buf[i] = 1000 + ((i == 0) ? 1 : 0);
    }
    assert(zc_fwht_i64(buf, 4u) == ZC_WD_OK);
    assert(zc_fwht_eval_sadl_collapse(buf, 4u, 20u, &cert) == ZC_WD_OK);
    assert(cert.is_collapsed);
    assert(cert.dc_energy.lo > cert.var_energy.lo);

    /* 2. Zero vector: MUST detect collapse. */
    for (int i = 0; i < 16; ++i) {
        buf[i] = 0;
    }
    assert(zc_fwht_i64(buf, 4u) == ZC_WD_OK);
    assert(zc_fwht_eval_sadl_collapse(buf, 4u, 20u, &cert) == ZC_WD_OK);
    assert(cert.is_collapsed);
    assert(cert.active_modes == 0u);

    /* 3. Balanced diverse vector (zero DC, spread AC modes): healthy, NOT collapsed. */
    for (int i = 0; i < 16; ++i) {
        buf[i] = (i % 2 == 0) ? 10 : -10;
    }
    buf[0] += 5;
    buf[1] -= 5;
    assert(zc_fwht_i64(buf, 4u) == ZC_WD_OK);
    assert(zc_fwht_eval_sadl_collapse(buf, 4u, 20u, &cert) == ZC_WD_OK);
    assert(!cert.is_collapsed);
    assert(cert.dc_energy.lo == 0ULL && cert.dc_energy.hi == 0ULL);
    assert(cert.active_modes >= 1u);

    /* 4. Guardrail: invalid ratio 0 rejected. */
    assert(zc_fwht_eval_sadl_collapse(buf, 4u, 0u, &cert) == ZC_WD_ERR_INVALID_ARG);
    printf("[PASS] TEST 6: Exact FWHT/Parseval SADL spectral collapse probe (< 5%% var, 0 floats, 0 malloc)\n");
}

static void test_harvey_ntt_convolve(void) {
    uint32_t a[64];
    uint32_t b[64];
    uint32_t naive[64];
    for (uint32_t log2_n = 2u; log2_n <= 6u; ++log2_n) {
        const size_t n = (size_t)1u << log2_n;
        for (size_t i = 0u; i < n; ++i) {
            a[i] = (uint32_t)((i * 131u + 17u) % ZC_NTT_PRIME_998244353);
            b[i] = (uint32_t)((i * 977u + 53u) % ZC_NTT_PRIME_998244353);
            naive[i] = 0u;
        }
        for (size_t i = 0u; i < n; ++i) {
            for (size_t j = 0u; j < n; ++j) {
                size_t k = (i + j) & (n - 1u);
                uint64_t prod = ((uint64_t)a[i] * (uint64_t)b[j]) % ZC_NTT_PRIME_998244353;
                naive[k] = (uint32_t)(((uint64_t)naive[k] + prod) % ZC_NTT_PRIME_998244353);
            }
        }
        assert(zc_ntt_convolve_u32(a, b, log2_n, ZC_NTT_PRIME_998244353, ZC_NTT_ROOT_998244353) ==
               ZC_WD_OK);
        for (size_t i = 0u; i < n; ++i) {
            assert(a[i] == naive[i]);
        }
    }
    printf("[PASS] TEST 7: Harvey lazy-reduction NTT cyclic convolution vs O(n^2) reference (n=4..64)\n");
}

int main(void) {
    test_fwht_involution_and_parseval();
    test_fwht_autocorr_and_cut_sparsity();
    test_clifford_anticomm_tradeoff();
    test_delsarte_gegenbauer_certificates();
    test_frac_perm_split_join_and_par_for();
    test_sadl_spectral_collapse_probe();
    test_harvey_ntt_convolve();
    printf("ALL test_walsh_delsarte CHECKS PASSED (0 heap allocations, 0 floats)!\n");
    return 0;
}
