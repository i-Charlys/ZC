/*
 * test_spectral_cert.c — Exhaustive Verification & Benchmark Suite for
 *                        `csrc/zcvid_spectral_cert.h`.
 *
 * Strict ISO C11:
 *   - ZERO malloc/calloc/realloc/free/<stdlib.h>
 *   - ZERO __int128, ZERO 0b literals, ZERO GNU extensions, ZERO VLAs
 *   - Portable ISO C11 timing via timespec_get(&ts, TIME_UTC)
 *   - Compiles cleanly under:
 *       -std=c11 -O3 -Wall -Wextra -Werror -Wpedantic -Wvla -Wshadow -Wstrict-prototypes -UNDEBUG
 *       -fsanitize=address,undefined -fno-sanitize-recover=all
 *       -Wl,--wrap=malloc (0 heap allocations proven at link & run time)
 */

#include <assert.h>
#include <inttypes.h>
#include <limits.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <time.h>

#include "zcvid_spectral_cert.h"

static int64_t now_ns(void) {
    struct timespec ts;
    int ok = timespec_get(&ts, TIME_UTC);
    assert(ok == TIME_UTC);
    (void)ok;
    return ((int64_t)ts.tv_sec * 1000000000LL) + (int64_t)ts.tv_nsec;
}

static volatile uint64_t g_bench_sink = 0ULL;

/* ============================================================================
 * TEST 1 — Emulated 128-bit & Outward-Rounded Integer-Interval Arithmetic
 * ============================================================================ */

static void test_iiv_outward_rounding(void) {
    const int64_t S = ZC_SC_DEFAULT_SCALE; /* 10^9 */

    /* 1a. Exact 128-by-64 division including large divisor > 2^63. */
    {
        uint64_t rem = 0ULL;
        uint64_t big_den = 0x9000000000000001ULL;
        ZcScU128 prod = zc_sc_u64_mul_u128(big_den, 123456789ULL);
        bool ov = false;
        ZcScU128 num = zc_sc_u128_add(prod, zc_sc_u128_from_u64(42ULL), &ov);
        assert(!ov);
        ZcScU128 q = zc_sc_u128_divmod_u64(num, big_den, &rem);
        assert(q.hi == 0ULL && q.lo == 123456789ULL);
        assert(rem == 42ULL);
    }

    /* 1b. Floor / ceil division rounding direction on negative & positive products. */
    {
        int64_t fl = 0, cl = 0;
        assert(zc_sc_i64_mul_fdiv(7, 1, 3ULL, &fl));
        assert(zc_sc_i64_mul_cdiv(7, 1, 3ULL, &cl));
        assert(fl == 2 && cl == 3);

        assert(zc_sc_i64_mul_fdiv(-7, 1, 3ULL, &fl));
        assert(zc_sc_i64_mul_cdiv(-7, 1, 3ULL, &cl));
        assert(fl == -3 && cl == -2);

        assert(zc_sc_i64_mul_fdiv(-6, 1, 3ULL, &fl));
        assert(zc_sc_i64_mul_cdiv(-6, 1, 3ULL, &cl));
        assert(fl == -2 && cl == -2);
    }

    /* 1c. Outward-rounded multiplication enclosure: (1/3) * 3 encloses 1. */
    {
        ZcScIiv one_third = zc_sc_iiv_div(zc_sc_iiv_pt(S), zc_sc_iiv_pt(3LL * S), S);
        assert(one_third.valid);
        assert(one_third.lo == 333333333LL);
        assert(one_third.hi == 333333334LL);

        ZcScIiv prod = zc_sc_iiv_mul(one_third, zc_sc_iiv_pt(3LL * S), S);
        assert(prod.valid);
        assert(prod.lo <= S && S <= prod.hi);
    }

    /* 1d. Squaring across zero produces tight non-negative lower bound 0. */
    {
        ZcScIiv cross = zc_sc_iiv_make(-2LL * S, 3LL * S);
        ZcScIiv sq = zc_sc_iiv_sq(cross, S);
        assert(sq.valid);
        assert(sq.lo == 0);
        assert(sq.hi == 9LL * S);
    }

    /* 1e. Division / reciprocal across zero cleanly rejected (negative control). */
    {
        ZcScIiv cross = zc_sc_iiv_make(-100LL, 100LL);
        ZcScIiv inv_bad = zc_sc_iiv_inv(cross, S);
        assert(!inv_bad.valid);

        ZcScIiv div_bad = zc_sc_iiv_div(zc_sc_iiv_pt(S), cross, S);
        assert(!div_bad.valid);

        /* Strictly negative reciprocal works cleanly: 1 / [-2, -1] = [-1, -0.5]. */
        ZcScIiv neg_iv = zc_sc_iiv_make(-2LL * S, -1LL * S);
        ZcScIiv neg_inv = zc_sc_iiv_inv(neg_iv, S);
        assert(neg_inv.valid);
        assert(neg_inv.lo == -1LL * S);
        assert(neg_inv.hi == -500000000LL);
    }

    /* 1f. Overflow detection in add/sub/mul. */
    {
        int64_t tmp = 0;
        assert(!zc_sc_i64_add_checked(INT64_MAX, 1, &tmp));
        assert(!zc_sc_i64_sub_checked(INT64_MIN, 1, &tmp));
        assert(!zc_sc_i64_mul_fdiv(INT64_MAX, INT64_MAX, 1ULL, &tmp));
    }

    printf("[PASS] TEST 1: Emulated 128-bit & Outward-Rounded Interval Arithmetic\n");
}

/* ============================================================================
 * TEST 2 — 1D Krawczyk-Newton Nonlinear Root Verifier (Positive + Negative)
 * ============================================================================ */

static void test_krawczyk_1d(void) {
    const int64_t S = ZC_SC_DEFAULT_SCALE;

    /* 2a. Quadratic invariant: x^2 - 2 = 0 (sqrt(2) ≈ 1.414213562). */
    {
        int64_t coeffs[3] = { -2LL * S, 0LL, 1LL * S };
        ZcScKrawczyk1DResult r = zc_sc_krawczyk_1d_poly_verify(
            coeffs, 2u, 1414213562LL, 1000LL, 353553391LL, S
        );
        assert(r.certified);
        assert(r.err_code == ZC_SC_OK);
        assert(r.contraction_num < (uint64_t)S);
        assert(r.k_box.lo > 1414213562LL - 1000LL);
        assert(r.k_box.hi < 1414213562LL + 1000LL);
        printf("       1D sqrt(2): K=[%" PRId64 ", %" PRId64 "] contraction=%" PRIu64 "/%" PRId64 "\n",
               r.k_box.lo, r.k_box.hi, r.contraction_num, S);
    }

    /* 2b. Cubic invariant: x^3 + x - 1 = 0 (x* ≈ 0.682327804). */
    {
        int64_t coeffs[4] = { -1LL * S, 1LL * S, 0LL, 1LL * S };
        ZcScKrawczyk1DResult r = zc_sc_krawczyk_1d_poly_verify(
            coeffs, 3u, 682327804LL, 1000LL, 417225365LL, S
        );
        assert(r.certified);
        assert(r.err_code == ZC_SC_OK);
        assert(r.contraction_num < (uint64_t)S);
    }

    /* 2c. 1-Lipschitz SDF ray-root bracket: d(t) = 0.5*t - 0.25 + 0.05*t^2 near t* = 0.477225575.
     * Derivative on [0.47722, 0.47723] is 0.5 + 0.1*t ≈ 0.54772 <= 1 (1-Lipschitz). */
    {
        int64_t coeffs[3] = { -250000000LL, 500000000LL, 50000000LL };
        int64_t t_mid = 477225575LL;
        int64_t t_rad = 2000LL;
        /* Y ≈ 1 / 0.547722558 ≈ 1.825741858 */
        int64_t y_inv = 1825741858LL;
        ZcScKrawczyk1DResult r = zc_sc_krawczyk_1d_poly_verify(
            coeffs, 2u, t_mid, t_rad, y_inv, S
        );
        assert(r.certified);
        assert(r.err_code == ZC_SC_OK);
        assert(r.contraction_num < (uint64_t)S);
    }

    /* 2d. NEGATIVE CONTROL 1: Singular double root x^2 = 0 at mid = 0.
     * F'(X) = 2*X contains 0 -> |1 - Y*0| = 1 >= 1 -> MUST reject! */
    {
        int64_t coeffs[3] = { 0LL, 0LL, 1LL * S };
        ZcScKrawczyk1DResult r = zc_sc_krawczyk_1d_poly_verify(
            coeffs, 2u, 0LL, 1000LL, 1LL * S, S
        );
        assert(!r.certified);
        assert(r.err_code == ZC_SC_ERR_NOT_CONTRACTIVE);
    }

    /* 2e. NEGATIVE CONTROL 2: Non-contractive overly wide box around sqrt(2) (r = 1.5). */
    {
        int64_t coeffs[3] = { -2LL * S, 0LL, 1LL * S };
        ZcScKrawczyk1DResult r = zc_sc_krawczyk_1d_poly_verify(
            coeffs, 2u, 1414213562LL, 1500000000LL, 353553391LL, S
        );
        assert(!r.certified);
        assert(r.err_code == ZC_SC_ERR_NOT_CONTRACTIVE);
    }

    /* 2f. NEGATIVE CONTROL 3: Contractive derivative, but root lies OUTSIDE box.
     * x^2 - 2 near mid = 2.0, r = 0.001 -> f'(X) ≈ 4 (contractive), but K(X) jumps toward 1.5! */
    {
        int64_t coeffs[3] = { -2LL * S, 0LL, 1LL * S };
        ZcScKrawczyk1DResult r = zc_sc_krawczyk_1d_poly_verify(
            coeffs, 2u, 2000000000LL, 1000000LL, 250000000LL, S
        );
        assert(!r.certified);
        assert(r.err_code == ZC_SC_ERR_NOT_CONTAINED);
    }

    /* 2g. NEGATIVE CONTROL 4: Zero preconditioner Y = 0 -> |1 - 0| = 1 -> MUST reject! */
    {
        int64_t coeffs[3] = { -2LL * S, 0LL, 1LL * S };
        ZcScKrawczyk1DResult r = zc_sc_krawczyk_1d_poly_verify(
            coeffs, 2u, 1414213562LL, 1000LL, 0LL, S
        );
        assert(!r.certified);
        assert(r.err_code == ZC_SC_ERR_NOT_CONTRACTIVE);
    }

    printf("[PASS] TEST 2: 1D Krawczyk-Newton Verifier (3 positive + 4 negative controls)\n");
}

/* ============================================================================
 * TEST 3 — 2D Nonlinear Control Fixed-Point Krawczyk Verifier (+ Singular Reject)
 * ============================================================================ */

static void test_krawczyk_2d(void) {
    const int64_t S = ZC_SC_DEFAULT_SCALE;

    /* Coupled nonlinear system:
     *   F0(x, y) = x^2 + y^2 - 1 = 0
     *   F1(x, y) = x - y         = 0
     * Positive root: (x*, y*) = (1/sqrt(2), 1/sqrt(2)) ≈ (0.707106781, 0.707106781).
     * Jacobian: J(x, y) = [[2x, 2y], [1, -1]].
     * Inverse at (c, c): J^-1 = [[1/(4c), 1/2], [1/(4c), -1/2]]
     *   where 1/(4c) = sqrt(2)/4 ≈ 0.353553391. */
    {
        int64_t mid[2] = { 707106781LL, 707106781LL };
        int64_t rad[2] = { 5000LL, 5000LL };
        int64_t y_mat[4] = {
            353553391LL,  500000000LL,
            353553391LL, -500000000LL
        };

        ZcScIiv mx = zc_sc_iiv_pt(mid[0]);
        ZcScIiv my = zc_sc_iiv_pt(mid[1]);
        ZcScIiv f_mid[2];
        f_mid[0] = zc_sc_iiv_sub(
            zc_sc_iiv_add(zc_sc_iiv_sq(mx, S), zc_sc_iiv_sq(my, S)),
            zc_sc_iiv_pt(S)
        );
        f_mid[1] = zc_sc_iiv_sub(mx, my);

        ZcScIiv bx = zc_sc_iiv_make(mid[0] - rad[0], mid[0] + rad[0]);
        ZcScIiv by = zc_sc_iiv_make(mid[1] - rad[1], mid[1] + rad[1]);
        ZcScIiv two = zc_sc_iiv_pt(2LL * S);
        ZcScIiv j_box[4];
        j_box[0] = zc_sc_iiv_mul(two, bx, S);
        j_box[1] = zc_sc_iiv_mul(two, by, S);
        j_box[2] = zc_sc_iiv_pt(1LL * S);
        j_box[3] = zc_sc_iiv_pt(-1LL * S);

        ZcScKrawczykNDResult r = zc_sc_krawczyk_nd_verify(
            2u, mid, rad, y_mat, f_mid, j_box, S
        );
        assert(r.certified);
        assert(r.err_code == ZC_SC_OK);
        assert(r.max_row_norm < (uint64_t)S);
        printf("       2D control eq: max_row_norm=%" PRIu64 "/%" PRId64 "\n",
               r.max_row_norm, S);
    }

    /* NEGATIVE CONTROL: Singular Jacobian [[1, 1], [1, 1]] at (0, 0). */
    {
        int64_t mid[2] = { 0LL, 0LL };
        int64_t rad[2] = { 1000LL, 1000LL };
        int64_t y_mat[4] = { 1LL * S, 0LL, 0LL, 1LL * S };
        ZcScIiv f_mid[2] = { zc_sc_iiv_pt(0LL), zc_sc_iiv_pt(0LL) };
        ZcScIiv j_box[4] = {
            zc_sc_iiv_pt(S), zc_sc_iiv_pt(S),
            zc_sc_iiv_pt(S), zc_sc_iiv_pt(S)
        };
        ZcScKrawczykNDResult r = zc_sc_krawczyk_nd_verify(
            2u, mid, rad, y_mat, f_mid, j_box, S
        );
        assert(!r.certified);
        assert(r.err_code == ZC_SC_ERR_NOT_CONTRACTIVE);
    }

    printf("[PASS] TEST 3: 2D Krawczyk-Newton Fixed-Point Verifier (+ singular negative control)\n");
}

/* ============================================================================
 * TEST 4 — Weighted Automaton Transfer Induction & 2x2 Collatz-Wielandt
 * ============================================================================ */

static void test_automaton_and_perron(void) {
    /* 4a. Weighted MoR / WCET Automaton (4 states, 7 edges, rational lambda = 7/3):
     *   q0 -> q0 (1), q0 -> q1 (1)
     *   q1 -> q0 (2), q1 -> q2 (1)
     *   q2 -> q1 (1), q2 -> q3 (1)
     *   q3 -> q2 (1)
     * Choose kappa = [10, 12, 10, 6]:
     *   row0 = 1*10 + 1*12 = 22 -> 22*3 = 66 <= 7*10 = 70  (OK!)
     *   row1 = 2*10 + 1*10 = 30 -> 30*3 = 90 >  7*12 = 84  -> let kappa = [10, 13, 10, 5]
     * Let's verify kappa = [10, 13, 10, 5]:
     *   row0 = 10 + 13 = 23 -> 23*3 = 69 <= 70 (OK!)
     *   row1 = 20 + 10 = 30 -> 30*3 = 90 <= 91 (OK!)
     *   row2 = 13 + 5  = 18 -> 18*3 = 54 <= 70 (OK!)
     *   row3 = 10      = 10 -> 10*3 = 30 <= 35 (OK!)
     */
    {
        const ZcScEdge edges[7] = {
            { 0u, 0u, 1ULL }, { 0u, 1u, 1ULL },
            { 1u, 0u, 2ULL }, { 1u, 2u, 1ULL },
            { 2u, 1u, 1ULL }, { 2u, 3u, 1ULL },
            { 3u, 2u, 1ULL }
        };
        const uint64_t kappa[4] = { 10ULL, 13ULL, 10ULL, 5ULL };
        ZcScAutomatonCert c = zc_sc_automaton_verify_super_eigenvector(
            4u, edges, 7u, kappa, 7ULL, 3ULL
        );
        assert(c.certified);
        assert(c.err_code == ZC_SC_OK);

        /* Also verify via O(1)-stack CSR verifier. */
        const size_t row_ptr[5] = { 0u, 2u, 4u, 6u, 7u };
        const uint32_t dst_col[7] = { 0u, 1u, 0u, 2u, 1u, 3u, 2u };
        const uint64_t weights[7] = { 1ULL, 1ULL, 2ULL, 1ULL, 1ULL, 1ULL, 1ULL };
        ZcScAutomatonCert csr_c = zc_sc_automaton_verify_csr_super_eigenvector(
            4u, row_ptr, dst_col, weights, kappa, 7ULL, 3ULL
        );
        assert(csr_c.certified);
        assert(csr_c.err_code == ZC_SC_OK);

        /* Cross-check exact DP runSum against certified bound ceil((7/3)^n * kappa[q]) for n=0..10. */
        uint64_t dp[4] = { 10ULL, 13ULL, 10ULL, 5ULL };
        uint32_t step;
        for (step = 0u; step <= 10u; ++step) {
            size_t q;
            for (q = 0u; q < 4u; ++q) {
                uint64_t ub = 0ULL;
                assert(zc_sc_automaton_nstep_bound_ceil(kappa[q], 7ULL, 3ULL, step, &ub));
                assert(dp[q] <= ub);
            }
            uint64_t nxt[4] = { 0ULL, 0ULL, 0ULL, 0ULL };
            size_t e;
            for (e = 0u; e < 7u; ++e) {
                nxt[edges[e].src] += edges[e].weight * dp[edges[e].dst];
            }
            for (q = 0u; q < 4u; ++q) {
                dp[q] = nxt[q];
            }
        }

        /* NEGATIVE CONTROL 1: Violated super-eigenvector (kappa[1] = 12 -> 90 > 84). */
        const uint64_t bad_kappa[4] = { 10ULL, 12ULL, 10ULL, 5ULL };
        ZcScAutomatonCert bad_c = zc_sc_automaton_verify_super_eigenvector(
            4u, edges, 7u, bad_kappa, 7ULL, 3ULL
        );
        assert(!bad_c.certified);
        assert(bad_c.err_code == ZC_SC_ERR_INEQUALITY_VIOLATED);
        assert(bad_c.failing_state == 1u);

        /* NEGATIVE CONTROL 2: Zero weight kappa[3] = 0 -> rejected as non-positive. */
        const uint64_t zero_kappa[4] = { 10ULL, 13ULL, 10ULL, 0ULL };
        ZcScAutomatonCert zc = zc_sc_automaton_verify_super_eigenvector(
            4u, edges, 7u, zero_kappa, 7ULL, 3ULL
        );
        assert(!zc.certified);
        assert(zc.err_code == ZC_SC_ERR_NON_POSITIVE);
        assert(zc.failing_state == 3u);
    }

    /* 4b. 2x2 Collatz-Wielandt Spectral Bracket on P = [[2, 1], [1, 1]]:
     *   Exact Perron root rho(P) = (3 + sqrt(5)) / 2 = 2.618033988749895...
     *   Certify tight bracket: 2618033 / 1000000 <= rho(P) < 2618034 / 1000000! */
    {
        ZcScPerron2x2Cert lo_c, hi_c;
        bool ok = zc_sc_perron2x2_bracket(
            2LL, 1LL, 1LL, 1LL,
            2618033LL, 2618034LL, 1000000LL,
            &lo_c, &hi_c
        );
        assert(ok);
        assert(lo_c.certified && lo_c.v0 > 0 && lo_c.v1 > 0);
        assert(hi_c.certified && hi_c.v0 > 0 && hi_c.v1 > 0);
        printf("       2x2 CW bracket [[2,1],[1,1]]: lo=(%" PRId64 ",%" PRId64 ") hi=(%" PRId64 ",%" PRId64 ")\n",
               lo_c.v0, lo_c.v1, hi_c.v0, hi_c.v1);

        /* NEGATIVE CONTROLS: lower bound > rho and upper bound < rho must fail. */
        ZcScPerron2x2Cert bad_lo = zc_sc_perron2x2_certify_lower(
            2LL, 1LL, 1LL, 1LL, 2618034LL, 1000000LL
        );
        assert(!bad_lo.certified);
        assert(bad_lo.err_code == ZC_SC_ERR_INEQUALITY_VIOLATED);

        ZcScPerron2x2Cert bad_hi = zc_sc_perron2x2_certify_upper(
            2LL, 1LL, 1LL, 1LL, 2618033LL, 1000000LL
        );
        assert(!bad_hi.certified);
        assert(bad_hi.err_code == ZC_SC_ERR_INEQUALITY_VIOLATED);
    }

    /* 4c. 2x2 Collatz-Wielandt on asymmetric positive matrix [[3, 2], [5, 4]]:
     *   tr = 7, det = 2 -> rho = (7 + sqrt(41)) / 2 ≈ 6.7015621187... */
    {
        ZcScPerron2x2Cert lo_c, hi_c;
        assert(zc_sc_perron2x2_bracket(
            3LL, 2LL, 5LL, 4LL,
            67015LL, 67016LL, 10000LL,
            &lo_c, &hi_c
        ));
    }

    printf("[PASS] TEST 4: Weighted Automaton Transfer Induction & 2x2 Collatz-Wielandt\n");
}

/* ============================================================================
 * TEST 5 — U_8 (27 masks on 8 bits) Sperner, 3-SF & Ternary Bit-Witness
 * ============================================================================ */

static void test_u8_anticollusion(void) {
    size_t i, j, k;
    size_t fi = 0u, fj = 0u, fk = 0u;

    /* 5a. LUT parity across all 256 8-bit values. */
    {
        size_t hit_count = 0u;
        uint32_t m;
        for (m = 0u; m < 256u; ++m) {
            int idx = zc_sc_u8_index_of((uint8_t)m);
            if (idx >= 0) {
                assert((size_t)idx < (size_t)ZC_SC_U8_COUNT);
                assert(ZC_SC_U8_MASKS[(size_t)idx] == (uint8_t)m);
                assert(zc_sc_u8_contains((uint8_t)m));
                ++hit_count;
            } else {
                assert(!zc_sc_u8_contains((uint8_t)m));
            }
        }
        assert(hit_count == (size_t)ZC_SC_U8_COUNT);
    }

    /* 5b. Runtime exact Sperner, 3-sunflower-free, and ternary bit-witness verifiers. */
    assert(zc_sc_verify_sperner_u8(ZC_SC_U8_MASKS, ZC_SC_U8_COUNT, &fi, &fj));
    assert(zc_sc_verify_sunflower3_free_u8(ZC_SC_U8_MASKS, ZC_SC_U8_COUNT, &fi, &fj, &fk));
    assert(zc_sc_verify_ternary_witness_family_u8(ZC_SC_U8_MASKS, ZC_SC_U8_COUNT, &fi, &fj, &fk));

    /* 5c. Exhaustive check of all 27^3 = 19,683 triples for HomMac anti-collusion & 3-way slot schedule. */
    {
        size_t identical_triples = 0u;
        size_t separated_triples = 0u;
        for (i = 0u; i < (size_t)ZC_SC_U8_COUNT; ++i) {
            uint8_t ma = zc_sc_hommac_assign_keymask((uint32_t)i);
            assert(ma == ZC_SC_U8_MASKS[i]);
            for (j = 0u; j < (size_t)ZC_SC_U8_COUNT; ++j) {
                uint8_t mb = zc_sc_hommac_assign_keymask((uint32_t)j);
                for (k = 0u; k < (size_t)ZC_SC_U8_COUNT; ++k) {
                    uint8_t mc = zc_sc_hommac_assign_keymask((uint32_t)k);
                    uint8_t slot = 255u;
                    int rc = zc_sc_schedule_3way_slot((uint32_t)i, (uint32_t)j, (uint32_t)k, &slot);
                    if (i == j && j == k) {
                        assert(rc == ZC_SC_ERR_ALL_IDENTICAL);
                        ++identical_triples;
                    } else {
                        assert(rc == ZC_SC_OK);
                        assert(slot < (uint8_t)ZC_SC_U8_BITS);
                        uint8_t bsum = (uint8_t)(((ma >> slot) & 1u) +
                                                 ((mb >> slot) & 1u) +
                                                 ((mc >> slot) & 1u));
                        assert(bsum == 2u);
                        ++separated_triples;
                    }
                }
            }
        }
        assert(identical_triples == 27u);
        assert(separated_triples == 19656u);
        assert(zc_sc_hommac_assign_keymask(27u) == 0u);
    }

    /* 5d. NEGATIVE CONTROLS: Sperner violation and 3-sunflower violation. */
    {
        /* {1, 3} violates Sperner (1 subset 3). */
        const uint8_t bad_sperner[2] = { 1u, 3u };
        assert(!zc_sc_verify_sperner_u8(bad_sperner, 2u, &fi, &fj));
        assert(fi == 0u && fj == 1u);

        /* {1, 2, 4} is Sperner, but forms a 3-sunflower with empty core 0! */
        const uint8_t bad_sf3[3] = { 1u, 2u, 4u };
        assert(zc_sc_verify_sperner_u8(bad_sf3, 3u, &fi, &fj));
        assert(!zc_sc_verify_sunflower3_free_u8(bad_sf3, 3u, &fi, &fj, &fk));
        assert(fi == 0u && fj == 1u && fk == 2u);
        assert(!zc_sc_verify_ternary_witness_family_u8(bad_sf3, 3u, &fi, &fj, &fk));

        /* Out-of-U8 mask cleanly rejected by HomMac anti-collusion verifier. */
        uint8_t slot = 0u;
        assert(zc_sc_hommac_verify_triple_anticollusion(1u, 31u, 47u, &slot) == ZC_SC_ERR_NOT_IN_U8);
    }

    printf("[PASS] TEST 5: U_8 Hub (27 masks, 19,656 separated triples, Sperner/3-SF/Ternary Witness)\n");
}

/* ============================================================================
 * TEST 6 — Lightweight Portable Benchmarks (Zero Heap)
 * ============================================================================ */

static void test_benchmarks(void) {
    const int64_t S = ZC_SC_DEFAULT_SCALE;
    const uint32_t iters = 100000u;
    uint32_t n;
    uint64_t acc = 0ULL;

    int64_t coeffs[3] = { -2LL * S, 0LL, 1LL * S };
    int64_t t0 = now_ns();
    for (n = 0u; n < iters; ++n) {
        ZcScKrawczyk1DResult r = zc_sc_krawczyk_1d_poly_verify(
            coeffs, 2u, 1414213562LL, 1000LL, 353553391LL, S
        );
        acc += (uint64_t)(r.certified ? 1u : 0u) + r.contraction_num;
    }
    int64_t t1 = now_ns();

    int64_t t2 = now_ns();
    for (n = 0u; n < iters; ++n) {
        uint8_t slot = 0u;
        uint32_t a = n % 27u;
        uint32_t b = (n + 7u) % 27u;
        uint32_t c = (n + 13u) % 27u;
        (void)zc_sc_schedule_3way_slot(a, b, c, &slot);
        acc += (uint64_t)slot;
    }
    int64_t t3 = now_ns();

    g_bench_sink = acc;
    int64_t k_ns = (t1 > t0) ? (t1 - t0) : 1LL;
    int64_t u_ns = (t3 > t2) ? (t3 - t2) : 1LL;
    printf("[BENCH] 1D Krawczyk: %" PRId64 " ns/cert | U_8 3-way slot: %" PRId64 " ns/op (iters=%" PRIu32 ")\n",
           k_ns / (int64_t)iters, u_ns / (int64_t)iters, iters);
}

int main(void) {
    test_iiv_outward_rounding();
    test_krawczyk_1d();
    test_krawczyk_2d();
    test_automaton_and_perron();
    test_u8_anticollusion();
    test_benchmarks();
    printf("[ALL PASS] csrc/test_spectral_cert.c (0 heap, 0 float, strict ISO C11)\n");
    return 0;
}
