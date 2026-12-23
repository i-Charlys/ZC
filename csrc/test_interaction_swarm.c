/*
 * test_interaction_swarm.c — Strict ISO C11 verification of `zc_interaction_swarm.h`
 *   1. Active-pair 1-step diamond confluence (forward vs reversed pair order == identical)
 *   2. Topological gravity strictly reduces cross-core cut weight
 *   3. Hot-motif myelination produces exact parity vs un-myelinated k-step chain
 *   4. Sovereign IPC 1-way sealed capsule matches 16-hop ping-pong reference
 *   5. Anti-TOCTOU rejects double-write by sender while wire is IN_TRANSIT
 *   6. Crash / tampered-seal `-escrow_delta` rollback restores sender balance bit-identically
 */

#include "zc_interaction_swarm.h"

#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

static uint64_t test_rule(uint64_t a, uint64_t b) {
    return (a * UINT64_C(131)) ^ (b + UINT64_C(17));
}

static void test_active_pair_confluence_and_myelination(void) {
    ZcSwarmCell c_fwd[6], c_rev[6];
    for (uint32_t i = 0u; i < 6u; ++i) {
        c_fwd[i].id = i;
        c_fwd[i].core_id = i % 2u;
        c_fwd[i].active_peer = ZC_SWARM_NO_PEER;
        c_fwd[i].motif_hits = 0u;
        c_fwd[i].val = (uint64_t)(i + 1u) * UINT64_C(1009);
        c_fwd[i].aux = 0u;
        c_rev[i] = c_fwd[i];
    }
    ZcActivePair p_fwd[3] = {
        { 0u, 1u, 10u, 1u },
        { 2u, 3u, 10u, 1u },
        { 4u, 5u, 10u, 1u },
    };
    ZcActivePair p_rev[3] = { p_fwd[2], p_fwd[1], p_fwd[0] };

    ZcSwarmNet nf, nr;
    assert(zc_swarm_net_init(&nf, c_fwd, 6u, p_fwd, 3u) == ZC_SWARM_OK);
    assert(zc_swarm_net_init(&nr, c_rev, 6u, p_rev, 3u) == ZC_SWARM_OK);
    assert(zc_swarm_reduce_pairs(&nf, test_rule, 0u, 0u) == ZC_SWARM_OK);
    assert(zc_swarm_reduce_pairs(&nr, test_rule, 0u, 0u) == ZC_SWARM_OK);
    for (size_t i = 0u; i < 6u; ++i) {
        assert(c_fwd[i].val == c_rev[i].val);
    }

    /* Myelination chain parity check */
    uint64_t ca = 42u, cb = 99u;
    for (int s = 0; s < 5; ++s) {
        uint64_t na = test_rule(ca, cb);
        uint64_t nb = test_rule(cb, ca);
        ca = na;
        cb = nb;
    }
    assert(zc_swarm_myelinate_chain(42u, 99u, 5u, test_rule) == (ca ^ cb));
}

static void test_topological_gravity(void) {
    ZcSwarmCell cells[4];
    memset(cells, 0, sizeof(cells));
    cells[0].id = 0u; cells[0].core_id = 0u;
    cells[1].id = 1u; cells[1].core_id = 1u;
    cells[2].id = 2u; cells[2].core_id = 0u;
    cells[3].id = 3u; cells[3].core_id = 1u;

    /* Strong wire (0,1)=50 pulls 1 onto core 0; weak wire (1,3)=5 stays cross-core. */
    ZcActivePair pairs[3] = {
        { 0u, 1u, 50u, 1u },
        { 1u, 3u,  5u, 1u },
        { 0u, 2u, 12u, 1u },
    };
    ZcSwarmNet net;
    assert(zc_swarm_net_init(&net, cells, 4u, pairs, 3u) == ZC_SWARM_OK);
    uint64_t before = 0u, after = 0u;
    assert(zc_swarm_gravity_rebalance(&net, &before, &after) == ZC_SWARM_OK);
    assert(before == 50u);
    assert(after < before);
    assert(after == 0u); /* both 1 and 3 migrate to core 0 cleanly */
    assert(net.gravity_migrations >= 1u);
}

static void test_sovereign_ipc_wire_and_escrow(void) {
    ZcSovereignIpcWire w;
    zc_ipc_wire_init(&w, ZC_IPC_MODE_CAPSULE_1WAY, 7u, 1000);
    int64_t recv_bal = 200;

    /* Normal 1-way 16-step capsule execution */
    const uint64_t op_tag = UINT64_C(0x42);
    const uint64_t seed = UINT64_C(12345);
    const uint64_t steps = 16u;
    uint32_t g0 = w.gen;
    assert(zc_ipc_wire_begin_1way_capsule(&w, op_tag, seed, steps, 64u, 250) == ZC_SWARM_OK);
    assert(w.owner_state == ZC_IPC_IN_TRANSIT);
    assert(w.sender_balance == 750);

    /* Anti-TOCTOU: sender cannot write / initiate second transfer while IN_TRANSIT */
    assert(zc_ipc_wire_begin_1way_capsule(&w, op_tag, seed, steps, 64u, 10) == ZC_SWARM_ERR_NOT_OWNER);

    uint64_t got = 0u;
    assert(zc_ipc_wire_recv_exec_or_abort(&w, op_tag, steps, 7u, g0, &got, &recv_bal) == ZC_SWARM_OK);
    uint64_t ref = seed;
    for (uint64_t s = 0u; s < steps; ++s) {
        ref = (ref * UINT64_C(6364136223846793005)) + UINT64_C(1442695040888963407) + op_tag;
    }
    assert(got == ref);
    assert(w.sender_balance == 750);
    assert(recv_bal == 450);
    assert(w.escrow_delta == 0);

    /* Tampered seal triggers exact -escrow_delta rollback */
    uint32_t g1 = w.gen;
    assert(zc_ipc_wire_begin_1way_capsule(&w, op_tag, seed, steps, 64u, 150) == ZC_SWARM_OK);
    w.capsule_seal ^= UINT64_C(1);
    assert(zc_ipc_wire_recv_exec_or_abort(&w, op_tag, steps, 7u, g1, &got, &recv_bal) == ZC_SWARM_ERR_BAD_SEAL);
    assert(w.sender_balance == 750);
    assert(recv_bal == 450);
    assert(w.escrow_delta == 0);
    assert(w.gen != g1 && w.gen != 0u);

    /* Simulated peer crash while IN_TRANSIT restores sender balance bit-identically */
    uint32_t g2 = w.gen;
    assert(zc_ipc_wire_begin_1way_capsule(&w, op_tag, seed, steps, 64u, 300) == ZC_SWARM_OK);
    assert(w.sender_balance == 450);
    assert(zc_ipc_wire_abort_on_crash(&w) == ZC_SWARM_OK);
    assert(w.sender_balance == 750);
    assert(w.escrow_delta == 0);
    assert(w.gen != g2 && w.gen != 0u);

    /* Wrap check: 65535 -> 1 skipping 0 */
    assert(zc_swarm_next_gen(65535u) == 1u);
    assert(zc_swarm_next_gen(0u) == 1u);
    zc_ipc_silicon_relax();
}

int main(void) {
    test_active_pair_confluence_and_myelination();
    test_topological_gravity();
    test_sovereign_ipc_wire_and_escrow();
    printf("[PASS] test_interaction_swarm: confluence + gravity + myelination + ipc_wire + escrow OK\n");
    return 0;
}
