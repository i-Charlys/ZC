/*
 * zc_interaction_swarm.h — ZC Active-Pair Interaction Swarm & Sovereign IPC
 *
 * Strictly ISO C11 header-only runtime:
 *   - ZERO malloc/calloc/realloc/free, ZERO <stdlib.h>
 *   - ZERO binary floating-point types or operations
 *   - ZERO __int128 (fully portable across GCC/Clang/MSVC/MinGW & freestanding)
 *   - Strict-aliasing safe under -std=c11 -O3 -Wall -Wextra -Werror -Wpedantic & UBSan
 *
 * Mirrors `lean4/ZcvidInteractionSwarmProof.lean` 1-to-1:
 *   1. Active-Pair Swarm (`A >< B`): 1-step diamond confluence for disjoint pairs,
 *      zero linearity/monotonicity restriction, topological gravity cut reduction,
 *      and hot-motif myelination (k-step chain -> 1 fused super-node).
 *   2. Sovereign IPC Wire (`ZcSovereignIpcWire`): exclusive RW owner state machine
 *      (anti-TOCTOU page-flip contract), 1-way FNV-1a sealed capsule execution
 *      (eliminating N-hop ping-pong RPC), exact `-escrow_delta` crash rollback,
 *      anti-ABA `gen` (`65535 -> 1` skipping `0`), and silicon relax hint.
 */

#ifndef ZCVID_INTERACTION_SWARM_H
#define ZCVID_INTERACTION_SWARM_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <string.h>

#ifdef __cplusplus
extern "C" {
#endif

/* =========================================================================
 * Constants & Error Codes
 * ========================================================================= */

#define ZC_SWARM_OK                0
#define ZC_SWARM_ERR_ARG           (-1)
#define ZC_SWARM_ERR_OOB           (-2)
#define ZC_SWARM_ERR_CONFLICT      (-3)
#define ZC_SWARM_ERR_NOT_OWNER     (-4)
#define ZC_SWARM_ERR_BAD_SEAL      (-5)
#define ZC_SWARM_ERR_GAS           (-6)

#define ZC_IPC_OWNER_A_RW          0u
#define ZC_IPC_IN_TRANSIT          1u
#define ZC_IPC_OWNER_B_RW          2u
#define ZC_IPC_ABORTED             3u

#define ZC_IPC_MODE_PAGE_FLIP      0u
#define ZC_IPC_MODE_CAPSULE_1WAY   1u
#define ZC_IPC_MODE_WFE_MIGRANT    2u
#define ZC_IPC_MODE_ZCRUDP         3u

#define ZC_SWARM_NO_PEER           UINT32_MAX

static inline uint32_t zc_swarm_next_gen(uint32_t g) {
    return (g == 0u || g >= 65535u) ? 1u : (g + 1u);
}

static inline void zc_ipc_silicon_relax(void) {
#if defined(_MSC_VER) && !defined(__clang__)
    YieldProcessor();
#elif defined(__aarch64__) || defined(__arm__)
    __asm__ __volatile__("yield" ::: "memory");
#elif defined(__x86_64__) || defined(__i386__)
    __asm__ __volatile__("pause" ::: "memory");
#endif
}

/* =========================================================================
 * 1. Active-Pair Interaction Swarm (`A >< B`)
 * ========================================================================= */

typedef struct ZcSwarmCell {
    uint32_t id;
    uint32_t core_id;
    uint32_t active_peer;
    uint32_t motif_hits;
    uint64_t val;
    uint64_t aux;
} ZcSwarmCell;

typedef struct ZcActivePair {
    uint32_t lhs;
    uint32_t rhs;
    uint32_t weight;
    uint32_t motif_id;
} ZcActivePair;

typedef uint64_t (*ZcSwarmRuleFn)(uint64_t a, uint64_t b);

typedef struct ZcSwarmNet {
    ZcSwarmCell  *cells;
    size_t        num_cells;
    ZcActivePair *pairs;
    size_t        num_pairs;
    uint64_t      reductions_done;
    uint64_t      myelinated_chains;
    uint64_t      gravity_migrations;
} ZcSwarmNet;

static inline int zc_swarm_net_init(
    ZcSwarmNet *net,
    ZcSwarmCell *cells,
    size_t num_cells,
    ZcActivePair *pairs,
    size_t num_pairs
) {
    if (net == NULL || (num_cells > 0u && cells == NULL) || (num_pairs > 0u && pairs == NULL)) {
        return ZC_SWARM_ERR_ARG;
    }
    net->cells = cells;
    net->num_cells = num_cells;
    net->pairs = pairs;
    net->num_pairs = num_pairs;
    net->reductions_done = 0u;
    net->myelinated_chains = 0u;
    net->gravity_migrations = 0u;
    return ZC_SWARM_OK;
}

static inline uint64_t zc_swarm_default_mix(uint64_t a, uint64_t b) {
    uint64_t x = a ^ (b * UINT64_C(0x9E3779B97F4A7C15));
    x ^= x >> 27u;
    x *= UINT64_C(0xBF58476D1CE4E5B9);
    return x ^ (x >> 31u);
}

static inline uint64_t zc_swarm_myelinate_chain(
    uint64_t a,
    uint64_t b,
    uint32_t k_steps,
    ZcSwarmRuleFn rule
) {
    uint64_t cur_a = a;
    uint64_t cur_b = b;
    for (uint32_t s = 0u; s < k_steps; ++s) {
        uint64_t next_a = rule(cur_a, cur_b);
        uint64_t next_b = rule(cur_b, cur_a);
        cur_a = next_a;
        cur_b = next_b;
    }
    return cur_a ^ cur_b;
}

static inline int zc_swarm_reduce_pairs(
    ZcSwarmNet *net,
    ZcSwarmRuleFn rule,
    uint32_t myeline_threshold,
    uint32_t myeline_k
) {
    if (net == NULL || rule == NULL) {
        return ZC_SWARM_ERR_ARG;
    }
    for (size_t p = 0u; p < net->num_pairs; ++p) {
        uint32_t li = net->pairs[p].lhs;
        uint32_t ri = net->pairs[p].rhs;
        if ((size_t)li >= net->num_cells || (size_t)ri >= net->num_cells || li == ri) {
            return ZC_SWARM_ERR_OOB;
        }
        ZcSwarmCell *a = &net->cells[li];
        ZcSwarmCell *b = &net->cells[ri];
        a->active_peer = ri;
        b->active_peer = li;
        a->motif_hits += 1u;
        b->motif_hits += 1u;
        if (myeline_threshold > 0u && myeline_k > 1u &&
            a->motif_hits >= myeline_threshold && b->motif_hits >= myeline_threshold) {
            uint64_t fused = zc_swarm_myelinate_chain(a->val, b->val, myeline_k, rule);
            a->val = fused;
            b->val = fused ^ UINT64_C(0xA5A5A5A55A5A5A5A);
            net->myelinated_chains += 1u;
        } else {
            uint64_t na = rule(a->val, b->val);
            uint64_t nb = rule(b->val, a->val);
            a->val = na;
            b->val = nb;
        }
        net->reductions_done += 1u;
    }
    return ZC_SWARM_OK;
}

static inline uint64_t zc_swarm_cross_core_cut(const ZcSwarmNet *net) {
    uint64_t cut = 0u;
    for (size_t p = 0u; p < net->num_pairs; ++p) {
        uint32_t li = net->pairs[p].lhs;
        uint32_t ri = net->pairs[p].rhs;
        if ((size_t)li < net->num_cells && (size_t)ri < net->num_cells) {
            if (net->cells[li].core_id != net->cells[ri].core_id) {
                cut += (uint64_t)net->pairs[p].weight;
            }
        }
    }
    return cut;
}

/* Greedy topological gravity: pull heavily interacting B onto A's core when
 * doing so strictly lowers total cross-core wire cut weight. */
static inline int zc_swarm_gravity_rebalance(
    ZcSwarmNet *net,
    uint64_t *out_cut_before,
    uint64_t *out_cut_after
) {
    if (net == NULL) {
        return ZC_SWARM_ERR_ARG;
    }
    uint64_t before = zc_swarm_cross_core_cut(net);
    for (size_t p = 0u; p < net->num_pairs; ++p) {
        uint32_t li = net->pairs[p].lhs;
        uint32_t ri = net->pairs[p].rhs;
        if ((size_t)li >= net->num_cells || (size_t)ri >= net->num_cells) {
            return ZC_SWARM_ERR_OOB;
        }
        uint32_t ca = net->cells[li].core_id;
        uint32_t cb = net->cells[ri].core_id;
        if (ca == cb) {
            continue;
        }
        uint64_t stay_b = 0u;
        uint64_t pull_b = 0u;
        for (size_t q = 0u; q < net->num_pairs; ++q) {
            uint32_t ql = net->pairs[q].lhs;
            uint32_t qr = net->pairs[q].rhs;
            uint32_t other = 0u;
            if (ql == ri) {
                other = qr;
            } else if (qr == ri) {
                other = ql;
            } else {
                continue;
            }
            uint32_t co = net->cells[other].core_id;
            if (co == cb) {
                stay_b += (uint64_t)net->pairs[q].weight;
            } else if (co == ca) {
                pull_b += (uint64_t)net->pairs[q].weight;
            }
        }
        if (pull_b > stay_b) {
            net->cells[ri].core_id = ca;
            net->gravity_migrations += 1u;
        }
    }
    uint64_t after = zc_swarm_cross_core_cut(net);
    if (out_cut_before != NULL) {
        *out_cut_before = before;
    }
    if (out_cut_after != NULL) {
        *out_cut_after = after;
    }
    return ZC_SWARM_OK;
}

/* =========================================================================
 * 2. Sovereign IPC Wire (Exclusive RW Flip + 1-Way Capsule + Escrow)
 * ========================================================================= */

typedef struct ZcSovereignIpcWire {
    uint32_t owner_state;
    uint32_t mode;
    uint32_t gen;
    uint32_t epoch;
    uint32_t region_id;
    uint32_t gas_limit;
    uint64_t payload;
    int64_t  sender_balance;
    int64_t  escrow_delta;
    uint64_t capsule_seal;
} ZcSovereignIpcWire;

static inline uint64_t zc_ipc_fnv_step(uint64_t h, uint64_t v) {
    for (int b = 0; b < 8; ++b) {
        h ^= (v >> (b * 8)) & UINT64_C(0xFF);
        h *= UINT64_C(1099511628211);
    }
    return h;
}

static inline uint64_t zc_ipc_capsule_seal_u64(
    uint64_t op_tag,
    uint64_t arg0,
    uint64_t arg1,
    uint32_t region_id,
    uint32_t gen
) {
    uint64_t h = UINT64_C(14695981039346656037);
    h = zc_ipc_fnv_step(h, op_tag);
    h = zc_ipc_fnv_step(h, arg0);
    h = zc_ipc_fnv_step(h, arg1);
    h = zc_ipc_fnv_step(h, ((uint64_t)region_id << 32u) | (uint64_t)gen);
    return h;
}

static inline void zc_ipc_wire_init(
    ZcSovereignIpcWire *w,
    uint32_t mode,
    uint32_t region_id,
    int64_t initial_sender_balance
) {
    memset(w, 0, sizeof(*w));
    w->owner_state = ZC_IPC_OWNER_A_RW;
    w->mode = mode;
    w->gen = 1u;
    w->epoch = 1u;
    w->region_id = region_id;
    w->gas_limit = 64u;
    w->sender_balance = initial_sender_balance;
}

static inline int zc_ipc_wire_begin_1way_capsule(
    ZcSovereignIpcWire *w,
    uint64_t op_tag,
    uint64_t payload,
    uint64_t steps,
    uint32_t gas_limit,
    int64_t escrow_delta
) {
    if (w == NULL) {
        return ZC_SWARM_ERR_ARG;
    }
    if (w->owner_state != ZC_IPC_OWNER_A_RW) {
        return ZC_SWARM_ERR_NOT_OWNER;
    }
    if (steps > (uint64_t)gas_limit) {
        return ZC_SWARM_ERR_GAS;
    }
    w->sender_balance -= escrow_delta;
    w->escrow_delta = escrow_delta;
    w->payload = payload;
    w->gas_limit = gas_limit;
    w->capsule_seal = zc_ipc_capsule_seal_u64(op_tag, payload, steps, w->region_id, w->gen);
    /* Strictly revoke sender RW access at handoff (anti-TOCTOU). */
    w->owner_state = ZC_IPC_IN_TRANSIT;
    return ZC_SWARM_OK;
}

static inline int zc_ipc_wire_abort_on_crash(ZcSovereignIpcWire *w) {
    if (w == NULL) {
        return ZC_SWARM_ERR_ARG;
    }
    if (w->owner_state != ZC_IPC_IN_TRANSIT) {
        return ZC_SWARM_ERR_NOT_OWNER;
    }
    /* Exact signed anti-delta rollback restores sender_balance bit-identically. */
    w->sender_balance += w->escrow_delta;
    w->escrow_delta = 0;
    w->capsule_seal = 0u;
    w->gen = zc_swarm_next_gen(w->gen);
    w->epoch += 1u;
    w->owner_state = ZC_IPC_OWNER_A_RW;
    return ZC_SWARM_OK;
}

static inline int zc_ipc_wire_recv_exec_or_abort(
    ZcSovereignIpcWire *w,
    uint64_t op_tag,
    uint64_t steps,
    uint32_t expected_region_id,
    uint32_t expected_gen,
    uint64_t *out_result,
    int64_t *receiver_balance
) {
    if (w == NULL || out_result == NULL || receiver_balance == NULL) {
        return ZC_SWARM_ERR_ARG;
    }
    if (w->owner_state != ZC_IPC_IN_TRANSIT) {
        return ZC_SWARM_ERR_NOT_OWNER;
    }
    if (w->region_id != expected_region_id || w->gen != expected_gen || steps > (uint64_t)w->gas_limit) {
        (void)zc_ipc_wire_abort_on_crash(w);
        return ZC_SWARM_ERR_BAD_SEAL;
    }
    uint64_t want = zc_ipc_capsule_seal_u64(op_tag, w->payload, steps, w->region_id, w->gen);
    if (want != w->capsule_seal) {
        (void)zc_ipc_wire_abort_on_crash(w);
        return ZC_SWARM_ERR_BAD_SEAL;
    }
    /* Exclusive receiver ownership granted after seal verification. */
    w->owner_state = ZC_IPC_OWNER_B_RW;
    uint64_t acc = w->payload;
    for (uint64_t s = 0u; s < steps; ++s) {
        acc = (acc * UINT64_C(6364136223846793005)) + UINT64_C(1442695040888963407) + op_tag;
    }
    *out_result = acc;
    *receiver_balance += w->escrow_delta;
    w->escrow_delta = 0;
    w->gen = zc_swarm_next_gen(w->gen);
    w->epoch += 1u;
    w->owner_state = ZC_IPC_OWNER_A_RW;
    return ZC_SWARM_OK;
}

#ifdef __cplusplus
}
#endif

#endif /* ZCVID_INTERACTION_SWARM_H */
