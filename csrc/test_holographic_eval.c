/*
 * test_holographic_eval.c — Strict ISO C11 verification of `zc_holographic_eval.h`
 *   1. Semigroup lazy jump (100,000 ticks + mid-stream entropy events) == eager stepping
 *   2. 2-mode spectral conjugacy (P^-1 * diag(lam0^dt, lam1^dt) * P) == 50,000 eager ticks
 *   3. Abelian delta order-independence + exact `-1` anti-delta cancellation
 *   4. GVT periodic renormalization + in-place event compaction == uncompacted log
 *   5. Regime 2 lazy 1D past-lightcone Rule-30 == full-grid eager stepping (fewer cells!)
 *   6. Regime 3 observer-relative lazy collapse identical across 4 arrival permutations
 */

#include "zc_holographic_eval.h"

#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

#define TEST_MOD_P UINT64_C(1000000007)

static void test_semigroup_and_gvt(void) {
    ZcHoloMat2 fib = { 1u, 1u, 1u, 0u, TEST_MOD_P };
    ZcHoloEntity ents[2];
    memset(ents, 0, sizeof(ents));
    ents[0].entity_id = 0u;
    ents[0].regime = ZC_HOLO_REGIME_SEMIGROUP;
    ents[0].base_tick = 0u;
    ents[0].mod_p = TEST_MOD_P;
    ents[0].s0 = 1;
    ents[0].s1 = 0;
    ents[0].step_mat = fib;

    ents[1].entity_id = 1u;
    ents[1].regime = ZC_HOLO_REGIME_SEMIGROUP;
    ents[1].base_tick = 0u;
    ents[1].mod_p = TEST_MOD_P;
    ents[1].s0 = 3;
    ents[1].s1 = 5;
    ents[1].step_mat = fib;

    ZcHoloEvent evbuf[16];
    ZcHoloWorld w;
    assert(zc_holo_world_init(&w, ents, 2u, evbuf, 16u) == ZC_HOLO_OK);

    /* Intentionally emit out-of-order to test lazy deterministic sorting. */
    ZcHoloEvent e1 = { 50000u, 0u, ZC_HOLO_REGIME_SEMIGROUP, 1, 7, 11 };
    ZcHoloEvent e2 = { 12345u, 0u, ZC_HOLO_REGIME_SEMIGROUP, 1, 42, -5 };
    ZcHoloEvent e3 = { 80000u, 0u, ZC_HOLO_REGIME_SEMIGROUP, -1, 3, 2 };
    assert(zc_holo_emit_event(&w, e1) == ZC_HOLO_OK);
    assert(zc_holo_emit_event(&w, e2) == ZC_HOLO_OK);
    assert(zc_holo_emit_event(&w, e3) == ZC_HOLO_OK);

    /* Reference eager tick-by-tick simulation for entity 0 over 100,000 ticks. */
    int64_t r0 = 1, r1 = 0;
    for (uint64_t t = 0u; t < 100000u; ++t) {
        if (t == 12345u) {
            zc_holo_apply_delta(0u, TEST_MOD_P, 1, 42, -5, &r0, &r1);
        } else if (t == 50000u) {
            zc_holo_apply_delta(0u, TEST_MOD_P, 1, 7, 11, &r0, &r1);
        } else if (t == 80000u) {
            zc_holo_apply_delta(0u, TEST_MOD_P, -1, 3, 2, &r0, &r1);
        }
        zc_holo_mat2_apply(fib, r0, r1, &r0, &r1);
    }

    int64_t l0 = 0, l1 = 0;
    assert(zc_holo_observe_entity(&w, 0u, 100000u, &l0, &l1) == ZC_HOLO_OK);
    assert(l0 == r0 && l1 == r1);
    assert(w.lazy_jumps == 4u);
    assert(w.eager_ticks_skipped == 100000u);

    /* GVT renormalization at tick 25,000 compacts e2 while preserving exact result. */
    assert(zc_holo_renormalize_gvt(&w, 25000u) == ZC_HOLO_OK);
    assert(w.gvt_tick == 25000u);
    assert(w.num_events == 2u);
    int64_t g0 = 0, g1 = 0;
    assert(zc_holo_observe_entity(&w, 0u, 100000u, &g0, &g1) == ZC_HOLO_OK);
    assert(g0 == r0 && g1 == r1);

    /* Past-GVT event must be rejected cleanly. */
    ZcHoloEvent stale = { 24999u, 0u, ZC_HOLO_REGIME_SEMIGROUP, 1, 1, 0 };
    assert(zc_holo_emit_event(&w, stale) == ZC_HOLO_ERR_ARG);
}

static void test_spectral_conjugacy(void) {
    /* M = [[3, 2], [2, 3]] mod p => eigenvalues 5 and 1, P = [[1, 1], [1, -1]]. */
    const uint64_t p = TEST_MOD_P;
    const uint64_t inv2 = (p + 1u) / 2u;
    ZcHoloMat2 m = { 3u, 2u, 2u, 3u, p };
    ZcHoloSpectral2 sp;
    sp.P.m00 = 1u; sp.P.m01 = 1u; sp.P.m10 = 1u; sp.P.m11 = p - 1u; sp.P.mod_p = p;
    sp.Pinv.m00 = inv2; sp.Pinv.m01 = inv2; sp.Pinv.m10 = inv2; sp.Pinv.m11 = p - inv2; sp.Pinv.mod_p = p;
    sp.lam0 = 5u;
    sp.lam1 = 1u;
    sp.mod_p = p;

    int64_t r0 = 123456, r1 = 789012;
    for (uint64_t t = 0u; t < 50000u; ++t) {
        zc_holo_mat2_apply(m, r0, r1, &r0, &r1);
    }

    int64_t s0 = 0, s1 = 0;
    zc_holo_spectral2_eval(&sp, 123456, 789012, 50000u, &s0, &s1);
    assert(s0 == r0 && s1 == r1);

    /* Overflow-safe full 64-bit prime test (> 2^32, exercises Russian-peasant path). */
    const uint64_t big_p = UINT64_C(18446744073709551557); /* largest 64-bit prime */
    uint64_t a = UINT64_C(1234567890123456789);
    uint64_t b = UINT64_C(9876543210987654321);
    uint64_t inv_a = zc_holo_pow_mod(a, big_p - 2u, big_p);
    assert(zc_holo_mul_mod(a, inv_a, big_p) == 1u);
    assert(zc_holo_mul_mod(a, b, big_p) == zc_holo_mul_mod(b, a, big_p));
}

static void test_abelian_confluence_and_retract(void) {
    ZcHoloEvent base_evs[5] = {
        { 10u, 0u, ZC_HOLO_REGIME_ABELIAN,  1,  100,  -20 },
        { 20u, 0u, ZC_HOLO_REGIME_ABELIAN,  1,  -35,   77 },
        { 30u, 0u, ZC_HOLO_REGIME_ABELIAN,  1,  999,  888 },
        { 35u, 0u, ZC_HOLO_REGIME_ABELIAN, -1,  999,  888 }, /* exact anti-delta */
        { 40u, 0u, ZC_HOLO_REGIME_ABELIAN,  1,  -15,    3 },
    };
    const size_t perms[3][5] = {
        { 0u, 1u, 2u, 3u, 4u },
        { 4u, 3u, 2u, 1u, 0u },
        { 2u, 0u, 4u, 1u, 3u },
    };
    for (size_t k = 0u; k < 3u; ++k) {
        ZcHoloEntity ent;
        memset(&ent, 0, sizeof(ent));
        ent.entity_id = 0u;
        ent.regime = ZC_HOLO_REGIME_ABELIAN;
        ent.mod_p = 0u;
        ent.s0 = 10;
        ent.s1 = -4;
        ZcHoloEvent evbuf[8];
        ZcHoloWorld w;
        assert(zc_holo_world_init(&w, &ent, 1u, evbuf, 8u) == ZC_HOLO_OK);
        for (size_t i = 0u; i < 5u; ++i) {
            assert(zc_holo_emit_event(&w, base_evs[perms[k][i]]) == ZC_HOLO_OK);
        }
        int64_t o0 = 0, o1 = 0;
        assert(zc_holo_observe_entity(&w, 0u, 100u, &o0, &o1) == ZC_HOLO_OK);
        assert(o0 == 60 && o1 == 56);
    }
}

static void test_lightcone_rule30(void) {
    enum { GRID_N = 256u, DT = 40u, OBS_X = 128u };
    uint8_t init[GRID_N];
    uint8_t cur[GRID_N];
    uint8_t nxt[GRID_N];
    for (size_t i = 0u; i < GRID_N; ++i) {
        init[i] = (uint8_t)(((i * 37u + 13u) ^ (i >> 2u)) & 1u);
    }
    init[OBS_X] = 1u;

    /* Full eager grid reference */
    memcpy(cur, init, GRID_N);
    for (size_t t = 1u; t <= DT; ++t) {
        for (size_t x = 0u; x < GRID_N; ++x) {
            size_t l = (x == 0u) ? (GRID_N - 1u) : (x - 1u);
            size_t r = (x + 1u == GRID_N) ? 0u : (x + 1u);
            nxt[x] = zc_holo_rule30_step(cur[l], cur[x], cur[r]);
        }
        memcpy(cur, nxt, GRID_N);
    }
    uint8_t expected = cur[OBS_X];

    uint8_t got = 0u;
    uint64_t cells = 0u;
    assert(zc_holo_lightcone_eval_1d(init, GRID_N, OBS_X, DT, cur, nxt, GRID_N, &got, &cells) == ZC_HOLO_OK);
    assert(got == expected);
    assert(cells < (uint64_t)GRID_N * (uint64_t)DT);
    /* Also verify periodic wrap near boundary obs_x = 3. */
    memcpy(cur, init, GRID_N);
    for (size_t t = 1u; t <= DT; ++t) {
        for (size_t x = 0u; x < GRID_N; ++x) {
            size_t l = (x == 0u) ? (GRID_N - 1u) : (x - 1u);
            size_t r = (x + 1u == GRID_N) ? 0u : (x + 1u);
            nxt[x] = zc_holo_rule30_step(cur[l], cur[x], cur[r]);
        }
        memcpy(cur, nxt, GRID_N);
    }
    uint8_t expected_wrap = cur[3u];
    assert(zc_holo_lightcone_eval_1d(init, GRID_N, 3u, DT, cur, nxt, GRID_N, &got, &cells) == ZC_HOLO_OK);
    assert(got == expected_wrap);
}

static void test_lazy_collapse_determinism(void) {
    enum { NC = 64u };
    ZcHoloClaim base[NC];
    for (size_t i = 0u; i < NC; ++i) {
        base[i].tick = 100u + (uint64_t)((i * 7u) % 11u);
        base[i].entity_id = (uint32_t)((i * 19u + 3u) % 97u);
        base[i].resource_id = (uint32_t)(i % 8u);
    }
    size_t order[NC];
    uint8_t ref_chosen[NC];
    size_t ref_acc = 0u;
    assert(zc_holo_lazy_collapse_resolve(base, NC, order, ref_chosen, &ref_acc) == ZC_HOLO_OK);
    assert(ref_acc == 8u);

    /* Test 3 arrival permutations: winners keyed by (tick, entity_id, resource_id) must match 100%. */
    for (size_t p = 0u; p < 3u; ++p) {
        ZcHoloClaim perm[NC];
        uint8_t ch[NC];
        size_t acc = 0u;
        size_t inv_map[NC];
        for (size_t i = 0u; i < NC; ++i) {
            size_t src = (p == 0u) ? (NC - 1u - i) : ((p == 1u) ? ((i + 17u) % NC) : ((i * 29u) % NC));
            perm[i] = base[src];
            inv_map[i] = src;
        }
        assert(zc_holo_lazy_collapse_resolve(perm, NC, order, ch, &acc) == ZC_HOLO_OK);
        assert(acc == ref_acc);
        for (size_t i = 0u; i < NC; ++i) {
            assert(ch[i] == ref_chosen[inv_map[i]]);
        }
    }
}

int main(void) {
    test_semigroup_and_gvt();
    test_spectral_conjugacy();
    test_abelian_confluence_and_retract();
    test_lightcone_rule30();
    test_lazy_collapse_determinism();
    printf("[PASS] test_holographic_eval: semigroup + spectral2 + abelian + gvt + lightcone + collapse OK\n");
    return 0;
}
