#include "zc_nnue_q20.h"

#include <assert.h>
#include <stdio.h>
#include <string.h>

static void build_test_model(ZcNnueQ20Model *m) {
    uint32_t f;
    uint32_t h;
    memset(m, 0, sizeof(*m));
    m->n_features = 16u;
    m->n_hidden = 16u;
    m->unit_q20 = (int32_t)(1 << 16);
    m->b2_q20 = 12345;
    for (h = 0u; h < 16u; ++h) {
        m->b1_q20[h] = (int32_t)((int32_t)(h * 4096u) - 16384);
    }
    for (f = 0u; f < 16u; ++f) {
        for (h = 0u; h < 16u; h += 4u) {
            int32_t t0 = (int32_t)(((f + h + 0u) % 3u)) - 1;
            int32_t t1 = (int32_t)(((f + h + 1u) % 3u)) - 1;
            int32_t t2 = (int32_t)(((f + h + 2u) % 3u)) - 1;
            int32_t t3 = (int32_t)(((f + h + 3u) % 3u)) - 1;
            uint32_t byte_idx = (f * ZC_NNUE_HIDDEN + h) >> 2u;
            m->w1_packed[byte_idx] = zc_nnue_pack_4trits(t0, t1, t2, t3);
        }
    }
    m->w2_packed[0] = zc_nnue_pack_4trits(1, -1, 1, 0);
    m->w2_packed[1] = zc_nnue_pack_4trits(0, 1, -1, 1);
    m->w2_packed[2] = zc_nnue_pack_4trits(-1, 1, 0, 1);
    m->w2_packed[3] = zc_nnue_pack_4trits(1, 0, -1, -1);
}

int main(void) {
    ZcNnueQ20Model m;
    ZcNnueQ20State st_inc;
    ZcNnueQ20State st_ref;
    uint32_t i;
    int64_t scores[6];
    uint8_t keep[6];
    uint32_t kept;
    uint32_t revived;

    build_test_model(&m);

    /* TEST 1: Exact 0-drift after 100,000 incremental toggles */
    zc_nnue_q20_refresh(&m, &st_inc, 0x00A5ULL);
    for (i = 0u; i < 100000u; ++i) {
        uint32_t feat = (i * 7u + 3u) & 15u;
        zc_nnue_q20_toggle(&m, &st_inc, feat);
    }
    zc_nnue_q20_refresh(&m, &st_ref, st_inc.active_mask);
    assert(zc_nnue_q20_eval(&m, &st_inc) == zc_nnue_q20_eval(&m, &st_ref));
    for (i = 0u; i < 16u; ++i) {
        assert(st_inc.acc_q20[i] == st_ref.acc_q20[i]);
    }
    printf("[PASS] TEST 1: Delta-NNUE Q20 0-drift after 100,000 toggles\n");

    /* TEST 2: Dump 8 parity vectors for differential check vs Python mirror */
    for (i = 0u; i < 8u; ++i) {
        uint64_t mask = (0x1357ULL * (uint64_t)(i + 1u)) & 0xFFFFULL;
        zc_nnue_q20_refresh(&m, &st_ref, mask);
        printf("PARITY %u %llu %lld\n",
               (unsigned)i,
               (unsigned long long)mask,
               (long long)zc_nnue_q20_eval(&m, &st_ref));
    }

    /* TEST 3: Conformal Alpha-Beta pruning + Fallback Valve */
    scores[0] = 900000;
    scores[1] = 200000;
    scores[2] = 850000;
    scores[3] = 100000;
    scores[4] = 880000;
    scores[5] = 300000;
    kept = zc_nnue_conformal_prune(scores, 6u, 50000, keep);
    assert(kept == 3u);
    assert(keep[0] == 1u && keep[2] == 1u && keep[4] == 1u);
    assert(keep[1] == 0u && keep[3] == 0u && keep[5] == 0u);
    revived = zc_nnue_fallback_revive(6u, keep);
    assert(revived == 3u);
    printf("[PASS] TEST 3: Conformal Alpha-Beta pruning + Fallback Valve\n");

    /* TEST 4: Strict MDL Gate (Ponytail) */
    assert(zc_mdl_gate_admit(100, 120) == 0);
    assert(zc_mdl_gate_admit(100, 100) == 0);
    assert(zc_mdl_gate_admit(101, 100) == 1);
    printf("[PASS] TEST 4: Strict MDL Gate\n");

    printf("ALL ZC_NNUE_Q20 TESTS PASSED!\n");
    return 0;
}
