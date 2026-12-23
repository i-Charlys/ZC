/* zc_capsule_v3_native.h — Native Dual-Map RW->RX Compiler for ZcCapsule v3 (RVSDG)
 *
 * Emits REAL native machine code directly into `ZcDualCodeArena` (RW alias ->
 * I-cache flush -> RX alias, ZERO `mprotect`, ZERO W+X window, ZERO interpreter loop)
 * for BOTH AArch64 (`__aarch64__`) AND x86-64 (`__x86_64__` / `_M_X64`, SysV & Win64).
 *
 * Certified by Lean 4.36.0 Core (`lean4/ZcvidRegAllocFarkasProof.lean` and
 * `lean4/ZcvidUnrollAndLeafProof.lean`):
 *   1. Chordal SSA Linear-Scan Register Allocation (`seymour` / `compcert4lean`):
 *      - ARM64 hot pool K=10: { x3..x8, x25..x28 } (+ zero-copy x0=params, x1=mem_ptrs, x2=mem_lens; x23/x24 only when `has_theta`)
 *      - x86-64 dynamic pool: { rsi, rdi, rbx, r15 [, r11] } when `!has_theta` (K=4..5), { rsi, rdi [, r11] } when `has_theta` (K=2..3)
 *   2. Dynamic Callee-Save Shrinking & Zero-Spill Leaf Frame Elision:
 *      - ARM64 saves only used callee-saved pairs and emits 0-instruction prologue when `leaf_frame_elided == 1`.
 *      - Both ARM64 and x86-64 inline pure straight-line 1-arg `OP_LAMBDA_CALL` helpers directly in scratch regs (`{x9..x14}` / `{r8..r10}`).
 *   3. Farkas Out-of-Loop Bounds-Check Hoisting + Constant Hoisting + 2x Unrolling:
 *      - ARM64 fuses disjoint read/write `OP_THETA` slice loops into 128-bit `LDP`/`STP` pairs + 1-element scalar tail!
 *      - Non-fusion loops and x86-64 emit 2x unrolled bottom-tested Farkas fast loops + 1-element scalar tail.
 *      - Guarded slow path preserves 100% memory safety when `trip > mem_lens[rid]`.
 */
#ifndef ZC_CAPSULE_V3_NATIVE_H
#define ZC_CAPSULE_V3_NATIVE_H

#include "zc_capsule_v3.h"

#ifdef __cplusplus
extern "C" {
#endif

typedef int64_t (*ZcCap3NativeFn)(
    const int64_t *params,
    int64_t * const *mem_ptrs,
    const size_t *mem_lens
);

typedef struct ZcCap3NativeStats {
    size_t   code_bytes;
    uint32_t reg_allocated_nodes;
    uint32_t spilled_nodes;
    uint32_t farkas_hoisted_loops;
    uint32_t unroll2_loops;
    uint32_t inline_reg_helpers;
    uint32_t affine_lut_tables;
    uint8_t  leaf_frame_elided;
} ZcCap3NativeStats;

static inline size_t zc_cap3_fill_affine_lut32(
    uint8_t *rw, size_t pos, size_t cap, uint64_t ma, uint64_t mb
) {
    uint64_t cur_a = UINT64_C(1);
    uint64_t cur_b = UINT64_C(0);
    for (uint32_t k = 0u; k < 32u; ++k) {
        pos = zc_emit_u64_le(rw, pos, cap, cur_a);
        pos = zc_emit_u64_le(rw, pos, cap, cur_b);
        uint64_t na = cur_a * ma;
        uint64_t nb = cur_a * mb + cur_b;
        cur_a = na;
        cur_b = nb;
    }
    return pos;
}

/* --------------------------------------------------------------------------
 * 1. Farkas Theta Bounds-Hoist Eligibility Analyzer
 * -------------------------------------------------------------------------- */
typedef struct ZcCap3FarkasPlan {
    bool     eligible;
    uint8_t  num_regions;
    uint8_t  rids[2];
} ZcCap3FarkasPlan;

static inline ZcCap3FarkasPlan zc_cap3_check_farkas_theta(
    const uint8_t *buf,
    const ZcvidCap3Header *h,
    const ZcvidCap3Region *regs,
    uint16_t body_reg
) {
    ZcCap3FarkasPlan fp;
    memset(&fp, 0, sizeof(fp));
    const ZcvidCap3Region *br = &regs[body_reg];
    if (br->aux_node != ZCVID_CAP3_NO_AUX_NODE) return fp;

    uint32_t start = (uint32_t)br->node_start;
    uint32_t end = start + (uint32_t)br->node_count;
    for (uint32_t i = start; i < end; ++i) {
        ZcvidCap3Node n;
        zcvid_cap3_decode_node(buf, h, (uint16_t)i, &n);
        if (n.op == ZCVID_CAP3_OP_THETA ||
            n.op == ZCVID_CAP3_OP_LOOP_AFFINE_CLOSED ||
            n.op == ZCVID_CAP3_OP_GAMMA ||
            n.op == ZCVID_CAP3_OP_LAMBDA_CALL) {
            return fp;
        }
        if (n.op == ZCVID_CAP3_OP_MEM_LOAD || n.op == ZCVID_CAP3_OP_MEM_STORE) {
            ZcvidCap3Node idx_nd;
            zcvid_cap3_decode_node(buf, h, n.lhs, &idx_nd);
            if (idx_nd.op != ZCVID_CAP3_OP_LOOP_IDX || idx_nd.owner_region != (uint32_t)body_reg) {
                return fp;
            }
            bool seen = false;
            for (uint8_t k = 0u; k < fp.num_regions; ++k) {
                if (fp.rids[k] == n.region_id) seen = true;
            }
            if (!seen) {
                if (fp.num_regions >= 2u) return fp;
                fp.rids[fp.num_regions++] = n.region_id;
            }
        }
    }
    fp.eligible = true;
    return fp;
}

static inline int zc_farkas_base_slot(const ZcCap3FarkasPlan *fp, uint8_t rid) {
    for (uint8_t k = 0u; k < fp->num_regions; ++k) {
        if (fp->rids[k] == rid) return (int)k;
    }
    return -1;
}

/* --------------------------------------------------------------------------
 * 2. Pure Straight-Line Helper Local Register Plan (0-spill inline check)
 * -------------------------------------------------------------------------- */
static inline bool zc_cap3_is_compound_op(uint16_t op) {
    return (op == ZCVID_CAP3_OP_GAMMA ||
            op == ZCVID_CAP3_OP_THETA ||
            op == ZCVID_CAP3_OP_LAMBDA_CALL);
}

static inline bool zc_cap3_is_pure_alu_op(uint16_t op) {
    return (op == ZCVID_CAP3_OP_ADD || op == ZCVID_CAP3_OP_SUB ||
            op == ZCVID_CAP3_OP_MUL || op == ZCVID_CAP3_OP_XOR ||
            op == ZCVID_CAP3_OP_AND || op == ZCVID_CAP3_OP_OR  ||
            op == ZCVID_CAP3_OP_SHL || op == ZCVID_CAP3_OP_SHR);
}

typedef struct ZcCap3HelperPlan {
    bool     ok;
    uint16_t start;
    uint16_t count;
    int8_t   slot[24];      /* >=0 scratch slot, -2 param0, -3 param1 */
    uint32_t last_use[24];
    uint8_t  is_used[24];
} ZcCap3HelperPlan;

static inline ZcCap3HelperPlan zc_cap3_plan_inline_helper(
    const uint8_t *buf,
    const ZcvidCap3Header *h,
    const ZcvidCap3Region *regs,
    uint16_t hreg,
    uint32_t max_scratch,
    bool param_uses_slot,
    bool allow_param1
) {
    ZcCap3HelperPlan hp;
    memset(&hp, 0, sizeof(hp));
    if (hreg >= h->region_count) return hp;
    const ZcvidCap3Region *hr = &regs[hreg];
    if (hr->node_count == 0u || hr->node_count > 24u || hr->aux_node != ZCVID_CAP3_NO_AUX_NODE) {
        return hp;
    }
    uint16_t start = hr->node_start;
    uint16_t count = hr->node_count;
    hp.start = start;
    hp.count = count;
    for (uint16_t k = 0u; k < count; ++k) {
        hp.slot[k] = -1;
        hp.last_use[k] = k;
    }

    for (uint16_t k = 0u; k < count; ++k) {
        ZcvidCap3Node n;
        zcvid_cap3_decode_node(buf, h, (uint16_t)(start + k), &n);
        switch (n.op) {
            case ZCVID_CAP3_OP_PARAM:
                if (n.lhs > (allow_param1 ? 1u : 0u)) return hp;
                break;
            case ZCVID_CAP3_OP_CONST_I64:
                break;
            case ZCVID_CAP3_OP_ADD:
            case ZCVID_CAP3_OP_SUB:
            case ZCVID_CAP3_OP_MUL:
            case ZCVID_CAP3_OP_XOR:
            case ZCVID_CAP3_OP_AND:
            case ZCVID_CAP3_OP_OR:
            case ZCVID_CAP3_OP_SHL:
            case ZCVID_CAP3_OP_SHR:
            case ZCVID_CAP3_OP_CMP_LT:
            case ZCVID_CAP3_OP_CMP_LE:
            case ZCVID_CAP3_OP_CMP_EQ:
            case ZCVID_CAP3_OP_CMP_GT:
                if (n.lhs < start || n.lhs >= start + count) return hp;
                if (n.rhs < start || n.rhs >= start + count) return hp;
                hp.is_used[n.lhs - start] = 1u;
                hp.is_used[n.rhs - start] = 1u;
                if (k > hp.last_use[n.lhs - start]) hp.last_use[n.lhs - start] = k;
                if (k > hp.last_use[n.rhs - start]) hp.last_use[n.rhs - start] = k;
                break;
            case ZCVID_CAP3_OP_SILICON_OP:
                if ((n.node_flags & 1u) != 0u) {
                    if (n.lhs < start || n.lhs >= start + count) return hp;
                    hp.is_used[n.lhs - start] = 1u;
                    if (k > hp.last_use[n.lhs - start]) hp.last_use[n.lhs - start] = k;
                }
                break;
            default:
                return hp;
        }
    }
    if (hr->result_node < start || hr->result_node >= start + count) return hp;
    hp.is_used[hr->result_node - start] = 1u;
    hp.last_use[hr->result_node - start] = count;

    int active[16];
    for (uint32_t s = 0u; s < 16u; ++s) active[s] = -1;
    for (uint16_t k = 0u; k < count; ++k) {
        ZcvidCap3Node n;
        zcvid_cap3_decode_node(buf, h, (uint16_t)(start + k), &n);
        if (n.op == ZCVID_CAP3_OP_PARAM && !param_uses_slot) {
            hp.slot[k] = (n.lhs == 0u) ? -2 : -3;
            continue;
        }
        if (n.op == ZCVID_CAP3_OP_SILICON_OP && !hp.is_used[k]) {
            continue;
        }
        for (uint32_t s = 0u; s < max_scratch; ++s) {
            int ak = active[s];
            if (ak >= 0 && hp.last_use[ak] <= k) active[s] = -1;
        }
        int chosen = -1;
        for (uint32_t s = 0u; s < max_scratch; ++s) {
            if (active[s] < 0) {
                chosen = (int)s;
                break;
            }
        }
        if (chosen < 0) return hp; /* would spill -> fall back cleanly */
        hp.slot[k] = (int8_t)chosen;
        active[chosen] = (int)k;
    }
    hp.ok = true;
    return hp;
}

static inline bool zc_cap3_helper_is_pure_inlineable(
    const uint8_t *buf,
    const ZcvidCap3Header *h,
    const ZcvidCap3Region *regs,
    uint16_t hreg,
    uint32_t max_scratch,
    bool allow_param1
) {
    ZcCap3HelperPlan hp = zc_cap3_plan_inline_helper(buf, h, regs, hreg, max_scratch, false, allow_param1);
    return hp.ok;
}

/* --------------------------------------------------------------------------
 * 3. Chordal SSA Liveness & Linear-Scan Register Allocator
 * -------------------------------------------------------------------------- */
typedef struct ZcCap3RegPlan {
    int8_t   phys[ZCVID_CAP3_MAX_NODES];     /* >=0 physical reg/pool idx, -1 spilled/stack */
    uint32_t def_pos[ZCVID_CAP3_MAX_NODES];
    uint32_t last_use[ZCVID_CAP3_MAX_NODES];
    uint8_t  in_entry_tree[ZCVID_CAP3_MAX_NODES];
    uint8_t  is_used[ZCVID_CAP3_MAX_NODES];
    uint8_t  hoisted_const[ZCVID_CAP3_MAX_NODES];
    bool     has_affine_closed;
    bool     has_theta;
    bool     has_lambda_call;
    bool     has_mem_ops;
    bool     all_helpers_reg_inlineable;
    uint32_t max_pool_used;
    uint32_t reg_allocated_nodes;
    uint32_t spilled_nodes;
    uint8_t  x64_pool[8];
    uint32_t x64_pool_len;
} ZcCap3RegPlan;

static inline void zc_regplan_mark_use(ZcCap3RegPlan *rp, uint16_t op_idx, uint32_t use_pos, uint16_t node_count) {
    if (op_idx < node_count && rp->in_entry_tree[op_idx]) {
        rp->is_used[op_idx] = 1u;
        if (use_pos > rp->last_use[op_idx]) rp->last_use[op_idx] = use_pos;
    }
}

static inline void zc_regplan_walk(
    const uint8_t *buf,
    const ZcvidCap3Header *h,
    const ZcvidCap3Region *regs,
    uint16_t reg_idx,
    ZcCap3RegPlan *rp,
    uint32_t *pos_io,
    uint32_t depth
) {
    if (depth > 32u) return;
    const ZcvidCap3Region *rg = &regs[reg_idx];
    uint32_t start = (uint32_t)rg->node_start;
    uint32_t end = start + (uint32_t)rg->node_count;

    for (uint32_t i = start; i < end; ++i) {
        ZcvidCap3Node n;
        zcvid_cap3_decode_node(buf, h, (uint16_t)i, &n);
        uint32_t cur_pos = (*pos_io)++;
        rp->in_entry_tree[i] = 1u;
        rp->def_pos[i] = cur_pos;
        rp->last_use[i] = cur_pos;
        switch (n.op) {
            case ZCVID_CAP3_OP_ADD:
            case ZCVID_CAP3_OP_SUB:
            case ZCVID_CAP3_OP_MUL:
            case ZCVID_CAP3_OP_XOR:
            case ZCVID_CAP3_OP_SHL:
            case ZCVID_CAP3_OP_AND:
            case ZCVID_CAP3_OP_OR:
            case ZCVID_CAP3_OP_SHR:
            case ZCVID_CAP3_OP_CMP_LT:
            case ZCVID_CAP3_OP_CMP_LE:
            case ZCVID_CAP3_OP_CMP_EQ:
            case ZCVID_CAP3_OP_CMP_GT:
                zc_regplan_mark_use(rp, n.lhs, cur_pos, h->node_count);
                zc_regplan_mark_use(rp, n.rhs, cur_pos, h->node_count);
                break;
            case ZCVID_CAP3_OP_MEM_STORE:
                rp->has_mem_ops = true;
                zc_regplan_mark_use(rp, n.lhs, cur_pos, h->node_count);
                zc_regplan_mark_use(rp, n.rhs, cur_pos, h->node_count);
                break;
            case ZCVID_CAP3_OP_LOOP_AFFINE_CLOSED:
                rp->has_affine_closed = true;
                zc_regplan_mark_use(rp, n.lhs, cur_pos, h->node_count);
                zc_regplan_mark_use(rp, n.rhs, cur_pos, h->node_count);
                break;
            case ZCVID_CAP3_OP_MEM_LOAD:
                rp->has_mem_ops = true;
                zc_regplan_mark_use(rp, n.lhs, cur_pos, h->node_count);
                break;
            case ZCVID_CAP3_OP_LAMBDA_CALL:
                rp->has_lambda_call = true;
                zc_regplan_mark_use(rp, n.lhs, cur_pos, h->node_count);
                if ((n.node_flags & 1u) != 0u) {
                    zc_regplan_mark_use(rp, n.rhs, cur_pos, h->node_count);
                }
                break;
            case ZCVID_CAP3_OP_SILICON_OP:
                if ((n.node_flags & 1u) != 0u) zc_regplan_mark_use(rp, n.lhs, cur_pos, h->node_count);
                break;
            case ZCVID_CAP3_OP_GAMMA: {
                zc_regplan_mark_use(rp, n.lhs, cur_pos, h->node_count);
                zc_regplan_walk(buf, h, regs, n.rhs, rp, pos_io, depth + 1u);
                zc_regplan_walk(buf, h, regs, n.aux, rp, pos_io, depth + 1u);
                uint32_t g_end = *pos_io;
                for (uint32_t k = 0u; k < h->node_count; ++k) {
                    if (rp->in_entry_tree[k] && rp->def_pos[k] < cur_pos && rp->last_use[k] > cur_pos && rp->last_use[k] < g_end) {
                        rp->last_use[k] = g_end;
                    }
                }
                uint32_t g_def = g_end + 1u;
                *pos_io = g_def + 1u;
                rp->def_pos[i] = g_def;
                if (rp->last_use[i] < g_def) rp->last_use[i] = g_def;
                break;
            }
            case ZCVID_CAP3_OP_THETA: {
                rp->has_theta = true;
                zc_regplan_mark_use(rp, n.lhs, cur_pos, h->node_count);
                zc_regplan_mark_use(rp, n.rhs, cur_pos, h->node_count);
                ZcCap3FarkasPlan fp = zc_cap3_check_farkas_theta(buf, h, regs, n.aux);
                (*pos_io)++; /* reserve cur_pos + 1 for hoisted constants after lhs/rhs expire */
                zc_regplan_walk(buf, h, regs, n.aux, rp, pos_io, depth + 1u);
                uint32_t t_end = *pos_io;
                if (fp.eligible) {
                    const ZcvidCap3Region *br = &regs[n.aux];
                    uint32_t bstart = (uint32_t)br->node_start;
                    uint32_t bend = bstart + (uint32_t)br->node_count;
                    for (uint32_t k = bstart; k < bend; ++k) {
                        ZcvidCap3Node bn;
                        zcvid_cap3_decode_node(buf, h, (uint16_t)k, &bn);
                        if (bn.op == ZCVID_CAP3_OP_CONST_I64) {
                            rp->hoisted_const[k] = 1u;
                            rp->def_pos[k] = cur_pos + 1u;
                            if (rp->last_use[k] < t_end) rp->last_use[k] = t_end;
                        }
                    }
                }
                for (uint32_t k = 0u; k < h->node_count; ++k) {
                    if (rp->in_entry_tree[k] && rp->def_pos[k] < cur_pos && rp->last_use[k] > cur_pos && rp->last_use[k] < t_end) {
                        rp->last_use[k] = t_end;
                    }
                }
                uint32_t t_def = t_end + 1u;
                *pos_io = t_def + 1u;
                rp->def_pos[i] = t_def;
                if (rp->last_use[i] < t_def) rp->last_use[i] = t_def;
                break;
            }
            default:
                break;
        }
    }
    if (rg->result_node < h->node_count) {
        zc_regplan_mark_use(rp, rg->result_node, *pos_io, h->node_count);
    }
    if (rg->aux_node != ZCVID_CAP3_NO_AUX_NODE && rg->aux_node < h->node_count) {
        zc_regplan_mark_use(rp, rg->aux_node, *pos_io, h->node_count);
    }
}

static inline void zc_regplan_build(
    const uint8_t *buf,
    const ZcvidCap3Header *h,
    const ZcvidCap3Region *regs,
    ZcCap3RegPlan *rp,
    uint32_t max_pool,
    uint32_t helper_max_scratch
) {
    memset(rp, 0, sizeof(*rp));
    for (uint16_t i = 0u; i < h->node_count; ++i) rp->phys[i] = -1;
    uint32_t pos = 0u;
    zc_regplan_walk(buf, h, regs, h->entry_region, rp, &pos, 0u);

    rp->all_helpers_reg_inlineable = true;
    for (uint16_t i = 0u; i < h->node_count; ++i) {
        if (!rp->in_entry_tree[i]) continue;
        ZcvidCap3Node n;
        zcvid_cap3_decode_node(buf, h, i, &n);
        if (n.op == ZCVID_CAP3_OP_LAMBDA_CALL) {
            if (!zc_cap3_helper_is_pure_inlineable(buf, h, regs, n.aux, helper_max_scratch, (n.node_flags & 1u) != 0u)) {
                rp->all_helpers_reg_inlineable = false;
            }
        }
    }

    uint16_t order[ZCVID_CAP3_MAX_NODES];
    uint16_t ocnt = 0u;
    for (uint16_t i = 0u; i < h->node_count; ++i) {
        if (rp->in_entry_tree[i]) order[ocnt++] = i;
    }
    for (uint16_t i = 1u; i < ocnt; ++i) {
        uint16_t key = order[i];
        uint32_t kpos = rp->def_pos[key];
        uint16_t j = i;
        while (j > 0u && rp->def_pos[order[j - 1u]] > kpos) {
            order[j] = order[j - 1u];
            j -= 1u;
        }
        order[j] = key;
    }

    uint32_t avail_k = max_pool;
#if defined(__x86_64__) || defined(_M_X64)
    uint32_t plen = 0u;
    rp->x64_pool[plen++] = 6u;  /* rsi */
    rp->x64_pool[plen++] = 7u;  /* rdi */
    if (!rp->has_theta) {
        rp->x64_pool[plen++] = 3u;  /* rbx */
        rp->x64_pool[plen++] = 15u; /* r15 */
    }
    if (!rp->has_mem_ops) {
        rp->x64_pool[plen++] = 13u; /* r13 */
        rp->x64_pool[plen++] = 14u; /* r14 */
    }
    if (!rp->has_affine_closed) {
        rp->x64_pool[plen++] = 11u; /* r11 */
    }
    rp->x64_pool_len = plen;
    avail_k = (plen < max_pool) ? plen : max_pool;
#endif
    int active_node[16];
    for (uint32_t k = 0u; k < 16u; ++k) active_node[k] = -1;

    for (uint16_t idx = 0u; idx < ocnt; ++idx) {
        uint16_t nd_i = order[idx];
        ZcvidCap3Node n;
        zcvid_cap3_decode_node(buf, h, nd_i, &n);
        if (n.op == ZCVID_CAP3_OP_LOOP_ACC || n.op == ZCVID_CAP3_OP_LOOP_IDX) {
            rp->reg_allocated_nodes += 1u;
            continue;
        }
        if (n.op == ZCVID_CAP3_OP_MEM_STORE || n.op == ZCVID_CAP3_OP_SILICON_OP) {
            if (!rp->is_used[nd_i]) continue;
        }
        uint32_t cur_def = rp->def_pos[nd_i];
        bool strict_lt = zc_cap3_is_compound_op(n.op);
        for (uint32_t slot = 0u; slot < avail_k; ++slot) {
            int an = active_node[slot];
            if (an >= 0) {
                bool expired = strict_lt ? (rp->last_use[an] < cur_def) : (rp->last_use[an] <= cur_def);
                if (expired) active_node[slot] = -1;
            }
        }
        int chosen = -1;
        for (uint32_t slot = 0u; slot < avail_k; ++slot) {
            if (active_node[slot] < 0) {
                chosen = (int)slot;
                break;
            }
        }
        if (chosen >= 0) {
            rp->phys[nd_i] = (int8_t)chosen;
            active_node[chosen] = (int)nd_i;
            if ((uint32_t)(chosen + 1) > rp->max_pool_used) {
                rp->max_pool_used = (uint32_t)(chosen + 1);
            }
            rp->reg_allocated_nodes += 1u;
        } else if (rp->is_used[nd_i]) {
            rp->spilled_nodes += 1u;
        }
    }
}

/* --------------------------------------------------------------------------
 * 4. AArch64 Native Emitter (Zero-Copy Args + Leaf Elision + LDP/STP 2x)
 * -------------------------------------------------------------------------- */
#if defined(__aarch64__)
static const uint32_t g_zc_a64_pool[10] = { 3u, 4u, 5u, 6u, 7u, 8u, 25u, 26u, 27u, 28u };
static const uint32_t g_zc_a64_hscratch[6] = { 9u, 10u, 11u, 12u, 13u, 14u };

static inline void zc_a64_patch_b(uint8_t *buf, size_t at, size_t target) {
    int64_t delta = ((int64_t)target - (int64_t)at) / 4;
    uint32_t imm26 = (uint32_t)delta & 0x03FFFFFFu;
    zc_dual_wr_u32(buf + at, 0x14000000u | imm26);
}
static inline void zc_a64_patch_cbz(uint8_t *buf, size_t at, uint32_t rt, size_t target) {
    int64_t delta = ((int64_t)target - (int64_t)at) / 4;
    uint32_t imm19 = (uint32_t)delta & 0x7FFFFu;
    zc_dual_wr_u32(buf + at, 0xB4000000u | (imm19 << 5u) | (rt & 31u));
}
static inline void zc_a64_patch_bcond(uint8_t *buf, size_t at, uint32_t cond, size_t target) {
    int64_t delta = ((int64_t)target - (int64_t)at) / 4;
    uint32_t imm19 = (uint32_t)delta & 0x7FFFFu;
    zc_dual_wr_u32(buf + at, 0x54000000u | (imm19 << 5u) | (cond & 15u));
}
static inline void zc_a64_patch_tbz0(uint8_t *buf, size_t at, uint32_t rt, size_t target) {
    int64_t delta = ((int64_t)target - (int64_t)at) / 4;
    uint32_t imm14 = (uint32_t)delta & 0x3FFFu;
    zc_dual_wr_u32(buf + at, 0x36000000u | (imm14 << 5u) | (rt & 31u));
}
static inline uint32_t zc_a64_alu_insn(uint16_t op, uint32_t rd, uint32_t rl, uint32_t rr) {
    if (op == ZCVID_CAP3_OP_ADD) return zc_arm64_add(rd, rl, rr);
    if (op == ZCVID_CAP3_OP_SUB) return zc_arm64_sub(rd, rl, rr);
    if (op == ZCVID_CAP3_OP_MUL) return zc_arm64_mul(rd, rl, rr);
    if (op == ZCVID_CAP3_OP_XOR) return 0xCA000000u | (rr << 16u) | (rl << 5u) | rd;
    if (op == ZCVID_CAP3_OP_AND) return 0x8A000000u | (rr << 16u) | (rl << 5u) | rd;
    if (op == ZCVID_CAP3_OP_OR)  return 0xAA000000u | (rr << 16u) | (rl << 5u) | rd;
    if (op == ZCVID_CAP3_OP_SHL) return 0x9AC02000u | (rr << 16u) | (rl << 5u) | rd;
    return 0x9AC02400u | (rr << 16u) | (rl << 5u) | rd;
}
static inline size_t zc_a64_stp_pre16(uint8_t *buf, size_t pos, size_t cap, uint32_t rt1, uint32_t rt2) {
    return zc_emit_u32_le(buf, pos, cap, 0xA9BF03E0u | ((rt2 & 31u) << 10u) | (rt1 & 31u));
}
static inline size_t zc_a64_ldp_post16(uint8_t *buf, size_t pos, size_t cap, uint32_t rt1, uint32_t rt2) {
    return zc_emit_u32_le(buf, pos, cap, 0xA8C103E0u | ((rt2 & 31u) << 10u) | (rt1 & 31u));
}
static inline size_t zc_a64_ldp_zero(uint8_t *buf, size_t pos, size_t cap, uint32_t r0, uint32_t r1, uint32_t base_r) {
    return zc_emit_u32_le(buf, pos, cap, 0xA9400000u | ((r1 & 31u) << 10u) | ((base_r & 31u) << 5u) | (r0 & 31u));
}
static inline size_t zc_a64_stp_zero(uint8_t *buf, size_t pos, size_t cap, uint32_t r0, uint32_t r1, uint32_t base_r) {
    return zc_emit_u32_le(buf, pos, cap, 0xA9000000u | ((r1 & 31u) << 10u) | ((base_r & 31u) << 5u) | (r0 & 31u));
}
static inline size_t zc_a64_mov_imm64(uint8_t *buf, size_t pos, size_t cap, uint32_t rd, uint64_t u) {
    pos = zc_emit_u32_le(buf, pos, cap, zc_arm64_movz(rd, (uint16_t)(u & 0xFFFFu), 0u));
    if (((u >> 16u) & 0xFFFFu) != 0u) {
        pos = zc_emit_u32_le(buf, pos, cap, zc_arm64_movk(rd, (uint16_t)((u >> 16u) & 0xFFFFu), 1u));
    }
    if (((u >> 32u) & 0xFFFFu) != 0u) {
        pos = zc_emit_u32_le(buf, pos, cap, zc_arm64_movk(rd, (uint16_t)((u >> 32u) & 0xFFFFu), 2u));
    }
    if (((u >> 48u) & 0xFFFFu) != 0u) {
        pos = zc_emit_u32_le(buf, pos, cap, zc_arm64_movk(rd, (uint16_t)((u >> 48u) & 0xFFFFu), 3u));
    }
    return pos;
}
static inline size_t zc_a64_ld_slot(uint8_t *buf, size_t pos, size_t cap, uint32_t rt, uint32_t slot) {
    if (slot <= 4095u) {
        return zc_emit_u32_le(buf, pos, cap, 0xF9400000u | (slot << 10u) | (22u << 5u) | (rt & 31u));
    }
    pos = zc_a64_mov_imm64(buf, pos, cap, 15u, (uint64_t)slot << 3u);
    return zc_emit_u32_le(buf, pos, cap, 0xF8606800u | (15u << 16u) | (22u << 5u) | (rt & 31u));
}
static inline size_t zc_a64_st_slot(uint8_t *buf, size_t pos, size_t cap, uint32_t rt, uint32_t slot) {
    if (slot <= 4095u) {
        return zc_emit_u32_le(buf, pos, cap, 0xF9000000u | (slot << 10u) | (22u << 5u) | (rt & 31u));
    }
    pos = zc_a64_mov_imm64(buf, pos, cap, 15u, (uint64_t)slot << 3u);
    return zc_emit_u32_le(buf, pos, cap, 0xF8206800u | (15u << 16u) | (22u << 5u) | (rt & 31u));
}
static inline size_t zc_a64_ld_base_imm(uint8_t *buf, size_t pos, size_t cap, uint32_t rt, uint32_t rn, uint32_t idx) {
    return zc_emit_u32_le(buf, pos, cap, 0xF9400000u | ((idx & 0xFFFu) << 10u) | ((rn & 31u) << 5u) | (rt & 31u));
}
static inline size_t zc_a64_st_base_imm(uint8_t *buf, size_t pos, size_t cap, uint32_t rt, uint32_t rn, uint32_t idx) {
    return zc_emit_u32_le(buf, pos, cap, 0xF9000000u | ((idx & 0xFFFu) << 10u) | ((rn & 31u) << 5u) | (rt & 31u));
}
static inline size_t zc_a64_ld_scaled(uint8_t *buf, size_t pos, size_t cap, uint32_t rt, uint32_t rn, uint32_t rm) {
    return zc_emit_u32_le(buf, pos, cap, 0xF8607800u | ((rm & 31u) << 16u) | ((rn & 31u) << 5u) | (rt & 31u));
}
static inline size_t zc_a64_st_scaled(uint8_t *buf, size_t pos, size_t cap, uint32_t rt, uint32_t rn, uint32_t rm) {
    return zc_emit_u32_le(buf, pos, cap, 0xF8207800u | ((rm & 31u) << 16u) | ((rn & 31u) << 5u) | (rt & 31u));
}
static inline size_t zc_a64_cmp_rr(uint8_t *buf, size_t pos, size_t cap, uint32_t rn, uint32_t rm) {
    return zc_emit_u32_le(buf, pos, cap, 0xEB00001Fu | ((rm & 31u) << 16u) | ((rn & 31u) << 5u));
}
static inline size_t zc_a64_cset(uint8_t *buf, size_t pos, size_t cap, uint32_t rd, uint32_t cond) {
    uint32_t inv = (cond ^ 1u) & 15u;
    return zc_emit_u32_le(buf, pos, cap, 0x9A9F07E0u | (inv << 12u) | (rd & 31u));
}

static inline void zc_a64_patch_adr(uint8_t *buf, size_t at, uint32_t rd, size_t target) {
    int64_t off = (int64_t)target - (int64_t)at;
    uint32_t immlo = (uint32_t)off & 3u;
    uint32_t immhi = ((uint32_t)(off >> 2)) & 0x7FFFFu;
    zc_dual_wr_u32(buf + at, 0x10000000u | (immlo << 29u) | (immhi << 5u) | (rd & 31u));
}

typedef struct ZcA64EmitCtx {
    const uint8_t          *buf;
    const ZcvidCap3Header  *h;
    const ZcvidCap3Region  *regs;
    const ZcCap3RegPlan    *rp;
    uint8_t                *rw;
    size_t                  cap;
    size_t                  pos;
    uint32_t                param0_slot;
    uint32_t                param1_slot;
    uint32_t                scratch_base;
    uint32_t                scratch_next;
    uint32_t                depth;
    uint32_t                farkas_hoisted;
    uint32_t                unroll2_loops;
    uint32_t                inline_reg_helpers;
    bool                    in_helper;
    bool                    in_hoisted_theta;
    const ZcCap3FarkasPlan *farkas_fast;
    size_t                  lut_adr_at[8];
    uint64_t                lut_ma[8];
    uint64_t                lut_mb[8];
    uint32_t                lut_count;
} ZcA64EmitCtx;

static inline uint32_t zc_a64_get_op(ZcA64EmitCtx *ec, uint16_t node_idx, uint32_t fallback_reg, uint16_t op_kind) {
    if (!ec->in_helper) {
        if (op_kind == ZCVID_CAP3_OP_LOOP_ACC) return 23u;
        if (op_kind == ZCVID_CAP3_OP_LOOP_IDX) return 24u;
        int8_t pr = ec->rp->phys[node_idx];
        if (pr >= 0) return g_zc_a64_pool[pr];
    }
    ec->pos = zc_a64_ld_slot(ec->rw, ec->pos, ec->cap, fallback_reg, node_idx);
    return fallback_reg;
}

static inline uint32_t zc_a64_dst_reg(const ZcA64EmitCtx *ec, uint32_t node_idx) {
    if (!ec->in_helper && ec->rp->phys[node_idx] >= 0) {
        return g_zc_a64_pool[ec->rp->phys[node_idx]];
    }
    return 9u;
}

static inline void zc_a64_commit_dst(ZcA64EmitCtx *ec, uint32_t node_idx, uint32_t reg_used) {
    if (ec->in_helper || ec->rp->phys[node_idx] < 0) {
        ec->pos = zc_a64_st_slot(ec->rw, ec->pos, ec->cap, reg_used, node_idx);
    }
}

static inline uint32_t zc_a64_hreg_resolve(int8_t slot, uint32_t arg0_reg, uint32_t arg1_reg) {
    if (slot == -2) return arg0_reg;
    if (slot == -3) return arg1_reg;
    return g_zc_a64_hscratch[slot];
}

static inline bool zc_a64_emit_inline_helper_reg(
    ZcA64EmitCtx *ec,
    uint16_t hreg,
    uint32_t arg0_reg,
    uint32_t arg1_reg,
    bool has_arg1,
    uint32_t dst_reg
) {
    bool arg_in_scratch = (arg0_reg >= 9u && arg0_reg <= 14u) ||
                          (has_arg1 && arg1_reg >= 9u && arg1_reg <= 14u);
    if (has_arg1 && arg_in_scratch) return false;
    ZcCap3HelperPlan hp = zc_cap3_plan_inline_helper(ec->buf, ec->h, ec->regs, hreg, 6u, arg_in_scratch, has_arg1);
    if (!hp.ok) return false;
    const ZcvidCap3Region *hr = &ec->regs[hreg];
    uint16_t start = hp.start;
    uint16_t res_k = (uint16_t)(hr->result_node - start);

    for (uint16_t k = 0u; k < hp.count; ++k) {
        ZcvidCap3Node n;
        zcvid_cap3_decode_node(ec->buf, ec->h, (uint16_t)(start + k), &n);
        if (n.op == ZCVID_CAP3_OP_SILICON_OP && !hp.is_used[k]) {
            uint32_t ins = (((uint32_t)n.aux & ZCVID_CAP3_EFF_BARRIER) != 0u) ? 0xD5033BBFu : 0xD503201Fu;
            ec->pos = zc_emit_u32_le(ec->rw, ec->pos, ec->cap, ins);
            continue;
        }
        uint32_t rd = (k == res_k) ? dst_reg : zc_a64_hreg_resolve(hp.slot[k], arg0_reg, arg1_reg);
        switch (n.op) {
            case ZCVID_CAP3_OP_PARAM: {
                uint32_t areg = (n.lhs == 0u) ? arg0_reg : arg1_reg;
                if (rd != areg) {
                    ec->pos = zc_emit_u32_le(ec->rw, ec->pos, ec->cap, zc_arm64_mov_reg(rd, areg));
                }
                break;
            }
            case ZCVID_CAP3_OP_CONST_I64:
                ec->pos = zc_a64_mov_imm64(ec->rw, ec->pos, ec->cap, rd, zc_cap3_u64_from_i64(n.imm));
                break;
            case ZCVID_CAP3_OP_ADD:
            case ZCVID_CAP3_OP_SUB:
            case ZCVID_CAP3_OP_MUL:
            case ZCVID_CAP3_OP_XOR:
            case ZCVID_CAP3_OP_AND:
            case ZCVID_CAP3_OP_OR:
            case ZCVID_CAP3_OP_SHL:
            case ZCVID_CAP3_OP_SHR: {
                uint16_t lk = (uint16_t)(n.lhs - start);
                uint16_t rk = (uint16_t)(n.rhs - start);
                uint32_t rl = zc_a64_hreg_resolve(hp.slot[lk], arg0_reg, arg1_reg);
                uint32_t rr = zc_a64_hreg_resolve(hp.slot[rk], arg0_reg, arg1_reg);
                ec->pos = zc_emit_u32_le(ec->rw, ec->pos, ec->cap, zc_a64_alu_insn(n.op, rd, rl, rr));
                break;
            }
            case ZCVID_CAP3_OP_CMP_LT:
            case ZCVID_CAP3_OP_CMP_LE:
            case ZCVID_CAP3_OP_CMP_EQ:
            case ZCVID_CAP3_OP_CMP_GT: {
                uint16_t lk = (uint16_t)(n.lhs - start);
                uint16_t rk = (uint16_t)(n.rhs - start);
                uint32_t rl = zc_a64_hreg_resolve(hp.slot[lk], arg0_reg, arg1_reg);
                uint32_t rr = zc_a64_hreg_resolve(hp.slot[rk], arg0_reg, arg1_reg);
                ec->pos = zc_a64_cmp_rr(ec->rw, ec->pos, ec->cap, rl, rr);
                uint32_t cond = (n.op == ZCVID_CAP3_OP_CMP_LT) ? 11u :
                                (n.op == ZCVID_CAP3_OP_CMP_LE) ? 13u :
                                (n.op == ZCVID_CAP3_OP_CMP_EQ) ? 0u  : 12u;
                ec->pos = zc_a64_cset(ec->rw, ec->pos, ec->cap, rd, cond);
                break;
            }
            case ZCVID_CAP3_OP_SILICON_OP: {
                uint32_t ins = (((uint32_t)n.aux & ZCVID_CAP3_EFF_BARRIER) != 0u) ? 0xD5033BBFu : 0xD503201Fu;
                ec->pos = zc_emit_u32_le(ec->rw, ec->pos, ec->cap, ins);
                if ((n.node_flags & 1u) != 0u) {
                    uint16_t lk = (uint16_t)(n.lhs - start);
                    uint32_t lr = zc_a64_hreg_resolve(hp.slot[lk], arg0_reg, arg1_reg);
                    if (rd != lr) ec->pos = zc_emit_u32_le(ec->rw, ec->pos, ec->cap, zc_arm64_mov_reg(rd, lr));
                } else {
                    ec->pos = zc_a64_mov_imm64(ec->rw, ec->pos, ec->cap, rd, zc_cap3_u64_from_i64(n.imm));
                }
                break;
            }
            default:
                return false;
        }
    }
    ec->inline_reg_helpers += 1u;
    return true;
}

static inline uint32_t zc_a64_ldp_resolve_lane(
    const ZcA64EmitCtx *ec,
    uint16_t op_idx,
    uint16_t bstart,
    uint16_t bcount,
    const int8_t *p1_slot,
    uint8_t lane
) {
    if (op_idx >= bstart && op_idx < bstart + bcount) {
        int8_t s = p1_slot[op_idx - bstart];
        if (s >= 0) return (uint32_t)(9 + s * 2 + (int)lane);
        return g_zc_a64_pool[ec->rp->phys[op_idx]];
    }
    return g_zc_a64_pool[ec->rp->phys[op_idx]];
}

static inline bool zc_a64_try_emit_farkas_ldp_stp(
    ZcA64EmitCtx *ec,
    uint16_t body_reg,
    const ZcCap3FarkasPlan *fp,
    size_t *exit_pos_out
) {
    const ZcvidCap3Region *br = &ec->regs[body_reg];
    uint16_t bstart = br->node_start;
    uint16_t bcount = br->node_count;
    if (bcount == 0u || bcount > 24u || br->aux_node != ZCVID_CAP3_NO_AUX_NODE) return false;
    if (br->result_node < bstart || br->result_node >= bstart + bcount) return false;

    uint8_t dep_acc[24];
    uint8_t is_p1_val[24];
    uint32_t p1_last[24];
    int8_t p1_slot[24];
    memset(dep_acc, 0, sizeof(dep_acc));
    memset(is_p1_val, 0, sizeof(is_p1_val));
    memset(p1_last, 0, sizeof(p1_last));
    for (uint16_t k = 0u; k < 24u; ++k) p1_slot[k] = -1;

    uint32_t load_mask = 0u, store_mask = 0u;
    for (uint16_t k = 0u; k < bcount; ++k) {
        ZcvidCap3Node n;
        zcvid_cap3_decode_node(ec->buf, ec->h, (uint16_t)(bstart + k), &n);
        switch (n.op) {
            case ZCVID_CAP3_OP_LOOP_ACC:
                dep_acc[k] = 1u;
                break;
            case ZCVID_CAP3_OP_LOOP_IDX:
                break;
            case ZCVID_CAP3_OP_CONST_I64:
                if (!ec->rp->hoisted_const[bstart + k] || ec->rp->phys[bstart + k] < 0) return false;
                break;
            case ZCVID_CAP3_OP_MEM_LOAD:
                if (n.region_id >= 32u) return false;
                load_mask |= (1u << n.region_id);
                is_p1_val[k] = 1u;
                break;
            case ZCVID_CAP3_OP_MEM_STORE: {
                if (n.region_id >= 32u) return false;
                store_mask |= (1u << n.region_id);
                if (n.rhs >= bstart && n.rhs < bstart + bcount) {
                    if (dep_acc[n.rhs - bstart]) return false;
                    if (k > p1_last[n.rhs - bstart]) p1_last[n.rhs - bstart] = k;
                } else if (ec->rp->phys[n.rhs] < 0) {
                    return false;
                }
                break;
            }
            case ZCVID_CAP3_OP_ADD:
            case ZCVID_CAP3_OP_SUB:
            case ZCVID_CAP3_OP_MUL:
            case ZCVID_CAP3_OP_XOR:
            case ZCVID_CAP3_OP_AND:
            case ZCVID_CAP3_OP_OR:
            case ZCVID_CAP3_OP_SHL:
            case ZCVID_CAP3_OP_SHR: {
                bool l_in = (n.lhs >= bstart && n.lhs < bstart + bcount);
                bool r_in = (n.rhs >= bstart && n.rhs < bstart + bcount);
                if (!l_in && ec->rp->phys[n.lhs] < 0) return false;
                if (!r_in && ec->rp->phys[n.rhs] < 0) return false;
                if (l_in) {
                    ZcvidCap3Node ln;
                    zcvid_cap3_decode_node(ec->buf, ec->h, n.lhs, &ln);
                    if (ln.op == ZCVID_CAP3_OP_LOOP_IDX) return false;
                }
                if (r_in) {
                    ZcvidCap3Node rn;
                    zcvid_cap3_decode_node(ec->buf, ec->h, n.rhs, &rn);
                    if (rn.op == ZCVID_CAP3_OP_LOOP_IDX) return false;
                }
                bool da = (l_in && dep_acc[n.lhs - bstart]) || (r_in && dep_acc[n.rhs - bstart]);
                if (da) {
                    dep_acc[k] = 1u;
                    if (l_in && !dep_acc[n.lhs - bstart]) p1_last[n.lhs - bstart] = bcount;
                    if (r_in && !dep_acc[n.rhs - bstart]) p1_last[n.rhs - bstart] = bcount;
                } else {
                    is_p1_val[k] = 1u;
                    if (l_in && k > p1_last[n.lhs - bstart]) p1_last[n.lhs - bstart] = k;
                    if (r_in && k > p1_last[n.rhs - bstart]) p1_last[n.rhs - bstart] = k;
                }
                break;
            }
            default:
                return false;
        }
    }
    if ((load_mask & store_mask) != 0u) return false;

    /* Require at most 1 intermediate dep_acc node (result updates x23 directly) */
    uint32_t acc_nodes = 0u;
    int16_t res_k = (int16_t)(br->result_node - bstart);
    if (!dep_acc[res_k]) return false;
    for (uint16_t k = 0u; k < bcount; ++k) {
        ZcvidCap3Node n;
        zcvid_cap3_decode_node(ec->buf, ec->h, (uint16_t)(bstart + k), &n);
        if (dep_acc[k] && n.op != ZCVID_CAP3_OP_LOOP_ACC) {
            acc_nodes += 1u;
            if (acc_nodes > 1u) return false;
        }
    }

    /* Phase 1 2-lane register allocation across pairs {(x9,x10), (x11,x12)} */
    int active_pair[2] = { -1, -1 };
    for (uint16_t k = 0u; k < bcount; ++k) {
        if (!is_p1_val[k]) continue;
        for (int p = 0; p < 2; ++p) {
            int ak = active_pair[p];
            if (ak >= 0 && p1_last[ak] <= k) active_pair[p] = -1;
        }
        int chosen = -1;
        for (int p = 0; p < 2; ++p) {
            if (active_pair[p] < 0) { chosen = p; break; }
        }
        if (chosen < 0) return false;
        p1_slot[k] = (int8_t)chosen;
        active_pair[chosen] = (int)k;
    }

    /* Emit limit2 = (trip >> 1) * 2 in x14; skip fast2 loop if limit2 == 0 */
    ec->pos = zc_emit_u32_le(ec->rw, ec->pos, ec->cap, 0xD341FC00u | (15u << 5u) | 14u);
    ec->pos = zc_emit_u32_le(ec->rw, ec->pos, ec->cap, zc_arm64_add(14u, 14u, 14u));
    size_t br_to_tail = ec->pos;
    ec->pos = zc_emit_u32_le(ec->rw, ec->pos, ec->cap, 0u); /* cbz x14, tail_chk */

    size_t fast2_top = ec->pos;
    for (uint16_t k = 0u; k < bcount; ++k) {
        if (dep_acc[k]) continue;
        ZcvidCap3Node n;
        zcvid_cap3_decode_node(ec->buf, ec->h, (uint16_t)(bstart + k), &n);
        if (n.op == ZCVID_CAP3_OP_MEM_LOAD) {
            int bs = zc_farkas_base_slot(fp, n.region_id);
            uint32_t base_r = (bs == 0) ? 16u : 17u;
            uint32_t r0 = (uint32_t)(9 + p1_slot[k] * 2);
            ec->pos = zc_a64_ldp_zero(ec->rw, ec->pos, ec->cap, r0, r0 + 1u, base_r);
        } else if (n.op == ZCVID_CAP3_OP_MEM_STORE) {
            int bs = zc_farkas_base_slot(fp, n.region_id);
            uint32_t base_r = (bs == 0) ? 16u : 17u;
            uint32_t v0 = zc_a64_ldp_resolve_lane(ec, n.rhs, bstart, bcount, p1_slot, 0u);
            uint32_t v1 = zc_a64_ldp_resolve_lane(ec, n.rhs, bstart, bcount, p1_slot, 1u);
            ec->pos = zc_a64_stp_zero(ec->rw, ec->pos, ec->cap, v0, v1, base_r);
        } else if (zc_cap3_is_pure_alu_op(n.op)) {
            uint32_t d0 = (uint32_t)(9 + p1_slot[k] * 2);
            uint32_t l0 = zc_a64_ldp_resolve_lane(ec, n.lhs, bstart, bcount, p1_slot, 0u);
            uint32_t r0 = zc_a64_ldp_resolve_lane(ec, n.rhs, bstart, bcount, p1_slot, 0u);
            uint32_t l1 = zc_a64_ldp_resolve_lane(ec, n.lhs, bstart, bcount, p1_slot, 1u);
            uint32_t r1 = zc_a64_ldp_resolve_lane(ec, n.rhs, bstart, bcount, p1_slot, 1u);
            ec->pos = zc_emit_u32_le(ec->rw, ec->pos, ec->cap, zc_a64_alu_insn(n.op, d0, l0, r0));
            ec->pos = zc_emit_u32_le(ec->rw, ec->pos, ec->cap, zc_a64_alu_insn(n.op, d0 + 1u, l1, r1));
        }
    }
    /* Phase 2: acc update for lane 0 then lane 1 */
    ZcvidCap3Node rn;
    zcvid_cap3_decode_node(ec->buf, ec->h, br->result_node, &rn);
    if (rn.op == ZCVID_CAP3_OP_LOOP_ACC) {
        /* identity loop */
    } else if (zc_cap3_is_pure_alu_op(rn.op)) {
        bool lhs_acc = (rn.lhs >= bstart && rn.lhs < bstart + bcount && dep_acc[rn.lhs - bstart]);
        bool rhs_acc = (rn.rhs >= bstart && rn.rhs < bstart + bcount && dep_acc[rn.rhs - bstart]);
        uint32_t l0 = lhs_acc ? 23u : zc_a64_ldp_resolve_lane(ec, rn.lhs, bstart, bcount, p1_slot, 0u);
        uint32_t r0 = rhs_acc ? 23u : zc_a64_ldp_resolve_lane(ec, rn.rhs, bstart, bcount, p1_slot, 0u);
        ec->pos = zc_emit_u32_le(ec->rw, ec->pos, ec->cap, zc_a64_alu_insn(rn.op, 23u, l0, r0));
        uint32_t l1 = lhs_acc ? 23u : zc_a64_ldp_resolve_lane(ec, rn.lhs, bstart, bcount, p1_slot, 1u);
        uint32_t r1 = rhs_acc ? 23u : zc_a64_ldp_resolve_lane(ec, rn.rhs, bstart, bcount, p1_slot, 1u);
        ec->pos = zc_emit_u32_le(ec->rw, ec->pos, ec->cap, zc_a64_alu_insn(rn.op, 23u, l1, r1));
    } else {
        return false;
    }

    if (fp->num_regions >= 1u) {
        ec->pos = zc_emit_u32_le(ec->rw, ec->pos, ec->cap, 0x91004000u | (16u << 5u) | 16u);
    }
    if (fp->num_regions >= 2u) {
        ec->pos = zc_emit_u32_le(ec->rw, ec->pos, ec->cap, 0x91004000u | (17u << 5u) | 17u);
    }
    ec->pos = zc_emit_u32_le(ec->rw, ec->pos, ec->cap, 0x91000800u | (24u << 5u) | 24u);
    ec->pos = zc_a64_cmp_rr(ec->rw, ec->pos, ec->cap, 24u, 14u);
    size_t br_back = ec->pos;
    ec->pos = zc_emit_u32_le(ec->rw, ec->pos, ec->cap, 0u); /* b.lo fast2_top */

    /* Odd-element scalar tail using advanced x16/x17 pointers at [base] */
    size_t tail_chk = ec->pos;
    ec->pos = zc_a64_cmp_rr(ec->rw, ec->pos, ec->cap, 24u, 15u);
    size_t br_tail_done = ec->pos;
    ec->pos = zc_emit_u32_le(ec->rw, ec->pos, ec->cap, 0u); /* b.hs exit */

    for (uint16_t k = 0u; k < bcount; ++k) {
        if (dep_acc[k]) continue;
        ZcvidCap3Node n;
        zcvid_cap3_decode_node(ec->buf, ec->h, (uint16_t)(bstart + k), &n);
        if (n.op == ZCVID_CAP3_OP_MEM_LOAD) {
            int bs = zc_farkas_base_slot(fp, n.region_id);
            uint32_t base_r = (bs == 0) ? 16u : 17u;
            uint32_t r0 = (uint32_t)(9 + p1_slot[k] * 2);
            ec->pos = zc_a64_ld_base_imm(ec->rw, ec->pos, ec->cap, r0, base_r, 0u);
        } else if (n.op == ZCVID_CAP3_OP_MEM_STORE) {
            int bs = zc_farkas_base_slot(fp, n.region_id);
            uint32_t base_r = (bs == 0) ? 16u : 17u;
            uint32_t v0 = zc_a64_ldp_resolve_lane(ec, n.rhs, bstart, bcount, p1_slot, 0u);
            ec->pos = zc_a64_st_base_imm(ec->rw, ec->pos, ec->cap, v0, base_r, 0u);
        } else if (zc_cap3_is_pure_alu_op(n.op)) {
            uint32_t d0 = (uint32_t)(9 + p1_slot[k] * 2);
            uint32_t l0 = zc_a64_ldp_resolve_lane(ec, n.lhs, bstart, bcount, p1_slot, 0u);
            uint32_t r0 = zc_a64_ldp_resolve_lane(ec, n.rhs, bstart, bcount, p1_slot, 0u);
            ec->pos = zc_emit_u32_le(ec->rw, ec->pos, ec->cap, zc_a64_alu_insn(n.op, d0, l0, r0));
        }
    }
    if (rn.op != ZCVID_CAP3_OP_LOOP_ACC) {
        bool lhs_acc = (rn.lhs >= bstart && rn.lhs < bstart + bcount && dep_acc[rn.lhs - bstart]);
        bool rhs_acc = (rn.rhs >= bstart && rn.rhs < bstart + bcount && dep_acc[rn.rhs - bstart]);
        uint32_t l0 = lhs_acc ? 23u : zc_a64_ldp_resolve_lane(ec, rn.lhs, bstart, bcount, p1_slot, 0u);
        uint32_t r0 = rhs_acc ? 23u : zc_a64_ldp_resolve_lane(ec, rn.rhs, bstart, bcount, p1_slot, 0u);
        ec->pos = zc_emit_u32_le(ec->rw, ec->pos, ec->cap, zc_a64_alu_insn(rn.op, 23u, l0, r0));
    }
    size_t br_tail_exit = ec->pos;
    ec->pos = zc_emit_u32_le(ec->rw, ec->pos, ec->cap, 0u); /* b exit */
    size_t slow_placeholder = ec->pos;
    if (slow_placeholder == (size_t)-1) return false;
    zc_a64_patch_cbz(ec->rw, br_to_tail, 14u, tail_chk);
    zc_a64_patch_bcond(ec->rw, br_back, 3u, fast2_top);
    /* Store patch offsets in caller via sentinel; patch below */
    exit_pos_out[0] = br_tail_done;
    exit_pos_out[1] = br_tail_exit;
    ec->unroll2_loops += 1u;
    return true;
}

static inline int zc_a64_emit_region(ZcA64EmitCtx *ec, uint16_t reg_idx, uint32_t *res_slot_out, uint32_t *res_reg_out) {
    if (ec->depth > 32u) return -9;
    ec->depth += 1u;
    const ZcvidCap3Region *rg = &ec->regs[reg_idx];
    uint32_t start = (uint32_t)rg->node_start;
    uint32_t end = start + (uint32_t)rg->node_count;
    bool unbounded_ok = ((ec->h->flags & ZCVID_CAP3_FLAG_UNBOUNDED_GAS) != 0u) &&
                        ((ec->h->req_caps & ZCVID_CAP3_PERM_UNBOUNDED_GAS) != 0u);

    for (uint32_t i = start; i < end; ++i) {
        ZcvidCap3Node n;
        zcvid_cap3_decode_node(ec->buf, ec->h, (uint16_t)i, &n);
        if (ec->pos == (size_t)-1) { ec->depth -= 1u; return -4; }
        switch (n.op) {
            case ZCVID_CAP3_OP_PARAM: {
                uint32_t rd = zc_a64_dst_reg(ec, i);
                if (n.lhs == 0u && ec->param0_slot != UINT32_MAX) {
                    ec->pos = zc_a64_ld_slot(ec->rw, ec->pos, ec->cap, rd, ec->param0_slot);
                } else if (n.lhs == 1u && ec->param1_slot != UINT32_MAX) {
                    ec->pos = zc_a64_ld_slot(ec->rw, ec->pos, ec->cap, rd, ec->param1_slot);
                } else {
                    ec->pos = zc_a64_ld_base_imm(ec->rw, ec->pos, ec->cap, rd, 0u, n.lhs); /* x0=params */
                }
                zc_a64_commit_dst(ec, i, rd);
                break;
            }
            case ZCVID_CAP3_OP_CONST_I64: {
                if (ec->in_hoisted_theta && ec->rp->hoisted_const[i] && ec->rp->phys[i] >= 0) {
                    break; /* hoisted out of loop */
                }
                uint32_t rd = zc_a64_dst_reg(ec, i);
                ec->pos = zc_a64_mov_imm64(ec->rw, ec->pos, ec->cap, rd, zc_cap3_u64_from_i64(n.imm));
                zc_a64_commit_dst(ec, i, rd);
                break;
            }
            case ZCVID_CAP3_OP_LOOP_ACC:
                if (ec->in_helper) ec->pos = zc_a64_st_slot(ec->rw, ec->pos, ec->cap, 23u, i);
                break;
            case ZCVID_CAP3_OP_LOOP_IDX:
                if (ec->in_helper) ec->pos = zc_a64_st_slot(ec->rw, ec->pos, ec->cap, 24u, i);
                break;
            case ZCVID_CAP3_OP_ADD:
            case ZCVID_CAP3_OP_SUB:
            case ZCVID_CAP3_OP_MUL:
            case ZCVID_CAP3_OP_XOR:
            case ZCVID_CAP3_OP_AND:
            case ZCVID_CAP3_OP_OR:
            case ZCVID_CAP3_OP_SHL:
            case ZCVID_CAP3_OP_SHR: {
                ZcvidCap3Node ln, rn;
                zcvid_cap3_decode_node(ec->buf, ec->h, n.lhs, &ln);
                zcvid_cap3_decode_node(ec->buf, ec->h, n.rhs, &rn);
                uint32_t rl = zc_a64_get_op(ec, n.lhs, 9u, ln.op);
                uint32_t rr = zc_a64_get_op(ec, n.rhs, 10u, rn.op);
                uint32_t rd = zc_a64_dst_reg(ec, i);
                ec->pos = zc_emit_u32_le(ec->rw, ec->pos, ec->cap, zc_a64_alu_insn(n.op, rd, rl, rr));
                zc_a64_commit_dst(ec, i, rd);
                break;
            }
            case ZCVID_CAP3_OP_CMP_LT:
            case ZCVID_CAP3_OP_CMP_LE:
            case ZCVID_CAP3_OP_CMP_EQ:
            case ZCVID_CAP3_OP_CMP_GT: {
                ZcvidCap3Node ln, rn;
                zcvid_cap3_decode_node(ec->buf, ec->h, n.lhs, &ln);
                zcvid_cap3_decode_node(ec->buf, ec->h, n.rhs, &rn);
                uint32_t rl = zc_a64_get_op(ec, n.lhs, 9u, ln.op);
                uint32_t rr = zc_a64_get_op(ec, n.rhs, 10u, rn.op);
                uint32_t rd = zc_a64_dst_reg(ec, i);
                ec->pos = zc_a64_cmp_rr(ec->rw, ec->pos, ec->cap, rl, rr);
                uint32_t cond = (n.op == ZCVID_CAP3_OP_CMP_LT) ? 11u :
                                (n.op == ZCVID_CAP3_OP_CMP_LE) ? 13u :
                                (n.op == ZCVID_CAP3_OP_CMP_EQ) ? 0u  : 12u;
                ec->pos = zc_a64_cset(ec->rw, ec->pos, ec->cap, rd, cond);
                zc_a64_commit_dst(ec, i, rd);
                break;
            }
            case ZCVID_CAP3_OP_GAMMA: {
                ZcvidCap3Node pn;
                zcvid_cap3_decode_node(ec->buf, ec->h, n.lhs, &pn);
                uint32_t pr = zc_a64_get_op(ec, n.lhs, 9u, pn.op);
                size_t br_else = ec->pos;
                ec->pos = zc_emit_u32_le(ec->rw, ec->pos, ec->cap, 0u);
                uint32_t t_slot = 0u, t_reg = 9u, e_slot = 0u, e_reg = 9u;
                int rc = zc_a64_emit_region(ec, n.rhs, &t_slot, &t_reg);
                if (rc != 0) { ec->depth -= 1u; return rc; }
                uint32_t rd = zc_a64_dst_reg(ec, i);
                if (rd != t_reg) ec->pos = zc_emit_u32_le(ec->rw, ec->pos, ec->cap, zc_arm64_mov_reg(rd, t_reg));
                zc_a64_commit_dst(ec, i, rd);
                size_t br_end = ec->pos;
                ec->pos = zc_emit_u32_le(ec->rw, ec->pos, ec->cap, 0u);
                size_t else_pos = ec->pos;
                rc = zc_a64_emit_region(ec, n.aux, &e_slot, &e_reg);
                if (rc != 0) { ec->depth -= 1u; return rc; }
                if (rd != e_reg) ec->pos = zc_emit_u32_le(ec->rw, ec->pos, ec->cap, zc_arm64_mov_reg(rd, e_reg));
                zc_a64_commit_dst(ec, i, rd);
                size_t end_pos = ec->pos;
                if (end_pos == (size_t)-1) { ec->depth -= 1u; return -4; }
                zc_a64_patch_cbz(ec->rw, br_else, pr, else_pos);
                zc_a64_patch_b(ec->rw, br_end, end_pos);
                break;
            }
            case ZCVID_CAP3_OP_THETA: {
                if (ec->scratch_next + 4u > 32u) { ec->depth -= 1u; return -4; }
                uint32_t save_acc_s = ec->scratch_base + ec->scratch_next++;
                uint32_t save_idx_s = ec->scratch_base + ec->scratch_next++;
                uint32_t trip_s     = ec->scratch_base + ec->scratch_next++;
                uint32_t cur_acc_s  = ec->scratch_base + ec->scratch_next++;
                ZcCap3FarkasPlan fp = zc_cap3_check_farkas_theta(ec->buf, ec->h, ec->regs, n.aux);

                ec->pos = zc_a64_st_slot(ec->rw, ec->pos, ec->cap, 23u, save_acc_s);
                ec->pos = zc_a64_st_slot(ec->rw, ec->pos, ec->cap, 24u, save_idx_s);
                ZcvidCap3Node ln, rn;
                zcvid_cap3_decode_node(ec->buf, ec->h, n.lhs, &ln);
                zcvid_cap3_decode_node(ec->buf, ec->h, n.rhs, &rn);
                uint32_t init_r = zc_a64_get_op(ec, n.lhs, 23u, ln.op);
                if (init_r != 23u) ec->pos = zc_emit_u32_le(ec->rw, ec->pos, ec->cap, zc_arm64_mov_reg(23u, init_r));
                ec->pos = zc_arm64_emit_u32(ec->rw, ec->pos, ec->cap, zc_arm64_movz(24u, 0u, 0u));
                uint32_t trip_r = zc_a64_get_op(ec, n.rhs, 9u, rn.op);
                if (trip_r != 9u) ec->pos = zc_emit_u32_le(ec->rw, ec->pos, ec->cap, zc_arm64_mov_reg(9u, trip_r));
                ec->pos = zc_a64_cmp_rr(ec->rw, ec->pos, ec->cap, 9u, 31u);
                size_t br_pos = ec->pos;
                ec->pos = zc_emit_u32_le(ec->rw, ec->pos, ec->cap, 0u);
                ec->pos = zc_arm64_emit_u32(ec->rw, ec->pos, ec->cap, zc_arm64_movz(9u, 0u, 0u));
                size_t ok_pos = ec->pos;
                if (ok_pos == (size_t)-1) { ec->depth -= 1u; return -4; }
                zc_a64_patch_bcond(ec->rw, br_pos, 12u, ok_pos);
                if (ec->h->step_budget > 0u && !unbounded_ok) {
                    ec->pos = zc_a64_mov_imm64(ec->rw, ec->pos, ec->cap, 10u, ec->h->step_budget);
                    ec->pos = zc_a64_cmp_rr(ec->rw, ec->pos, ec->cap, 9u, 10u);
                    size_t br_fit = ec->pos;
                    ec->pos = zc_emit_u32_le(ec->rw, ec->pos, ec->cap, 0u);
                    ec->pos = zc_arm64_emit_u32(ec->rw, ec->pos, ec->cap, zc_arm64_mov_reg(9u, 10u));
                    size_t fit_pos = ec->pos;
                    if (fit_pos == (size_t)-1) { ec->depth -= 1u; return -4; }
                    zc_a64_patch_bcond(ec->rw, br_fit, 9u, fit_pos);
                }

                size_t exit_pos = 0u;
                if (fp.eligible) {
                    ec->farkas_hoisted += 1u;
                    ec->pos = zc_emit_u32_le(ec->rw, ec->pos, ec->cap, zc_arm64_mov_reg(15u, 9u)); /* x15 = trip */
                    ec->pos = zc_a64_st_slot(ec->rw, ec->pos, ec->cap, 9u, trip_s);

                    /* Hoist direct OP_CONST_I64 nodes out of the loop */
                    const ZcvidCap3Region *br = &ec->regs[n.aux];
                    for (uint32_t k = br->node_start; k < (uint32_t)br->node_start + (uint32_t)br->node_count; ++k) {
                        if (ec->rp->hoisted_const[k] && ec->rp->phys[k] >= 0) {
                            ZcvidCap3Node cn;
                            zcvid_cap3_decode_node(ec->buf, ec->h, (uint16_t)k, &cn);
                            ec->pos = zc_a64_mov_imm64(ec->rw, ec->pos, ec->cap, g_zc_a64_pool[ec->rp->phys[k]], zc_cap3_u64_from_i64(cn.imm));
                        }
                    }

                    size_t br_slow[2] = { 0u, 0u };
                    for (uint8_t k = 0u; k < fp.num_regions; ++k) {
                        ec->pos = zc_a64_ld_base_imm(ec->rw, ec->pos, ec->cap, 10u, 2u, fp.rids[k]); /* x2=mem_lens */
                        ec->pos = zc_a64_cmp_rr(ec->rw, ec->pos, ec->cap, 15u, 10u);
                        br_slow[k] = ec->pos;
                        ec->pos = zc_emit_u32_le(ec->rw, ec->pos, ec->cap, 0u); /* b.hi slow */
                    }
                    if (fp.num_regions >= 1u) {
                        ec->pos = zc_a64_ld_base_imm(ec->rw, ec->pos, ec->cap, 16u, 1u, fp.rids[0]); /* x1=mem_ptrs */
                    }
                    if (fp.num_regions >= 2u) {
                        ec->pos = zc_a64_ld_base_imm(ec->rw, ec->pos, ec->cap, 17u, 1u, fp.rids[1]);
                    }

                    bool prev_ht = ec->in_hoisted_theta;
                    ec->in_hoisted_theta = true;
                    size_t ldp_patches[2] = { 0u, 0u };
                    size_t saved_pos = ec->pos;
                    uint32_t saved_u2 = ec->unroll2_loops;
                    bool used_ldp = zc_a64_try_emit_farkas_ldp_stp(ec, n.aux, &fp, ldp_patches);
                    if (!used_ldp) {
                        /* General 2x unrolled bottom-tested Farkas fast loop */
                        ec->pos = saved_pos;
                        ec->unroll2_loops = saved_u2 + 1u;
                        ec->pos = zc_emit_u32_le(ec->rw, ec->pos, ec->cap, 0xD341FC00u | (15u << 5u) | 14u);
                        ec->pos = zc_emit_u32_le(ec->rw, ec->pos, ec->cap, zc_arm64_add(14u, 14u, 14u));
                        size_t br_to_tail = ec->pos;
                        ec->pos = zc_emit_u32_le(ec->rw, ec->pos, ec->cap, 0u);

                        const ZcCap3FarkasPlan *prev_fp = ec->farkas_fast;
                        ec->farkas_fast = &fp;
                        size_t fast2_top = ec->pos;
                        uint32_t fb_slot = 0u, fb_reg = 9u;
                        int rc = zc_a64_emit_region(ec, n.aux, &fb_slot, &fb_reg);
                        if (rc != 0) { ec->farkas_fast = prev_fp; ec->in_hoisted_theta = prev_ht; ec->depth -= 1u; return rc; }
                        if (fb_reg != 23u) ec->pos = zc_emit_u32_le(ec->rw, ec->pos, ec->cap, zc_arm64_mov_reg(23u, fb_reg));
                        ec->pos = zc_emit_u32_le(ec->rw, ec->pos, ec->cap, 0x91000400u | (24u << 5u) | 24u);
                        rc = zc_a64_emit_region(ec, n.aux, &fb_slot, &fb_reg);
                        if (rc != 0) { ec->farkas_fast = prev_fp; ec->in_hoisted_theta = prev_ht; ec->depth -= 1u; return rc; }
                        if (fb_reg != 23u) ec->pos = zc_emit_u32_le(ec->rw, ec->pos, ec->cap, zc_arm64_mov_reg(23u, fb_reg));
                        ec->pos = zc_emit_u32_le(ec->rw, ec->pos, ec->cap, 0x91000400u | (24u << 5u) | 24u);
                        ec->pos = zc_a64_cmp_rr(ec->rw, ec->pos, ec->cap, 24u, 14u);
                        size_t br_f2_back = ec->pos;
                        ec->pos = zc_emit_u32_le(ec->rw, ec->pos, ec->cap, 0u);

                        size_t tail_chk = ec->pos;
                        ec->pos = zc_a64_cmp_rr(ec->rw, ec->pos, ec->cap, 24u, 15u);
                        ldp_patches[0] = ec->pos;
                        ec->pos = zc_emit_u32_le(ec->rw, ec->pos, ec->cap, 0u);
                        rc = zc_a64_emit_region(ec, n.aux, &fb_slot, &fb_reg);
                        ec->farkas_fast = prev_fp;
                        if (rc != 0) { ec->in_hoisted_theta = prev_ht; ec->depth -= 1u; return rc; }
                        if (fb_reg != 23u) ec->pos = zc_emit_u32_le(ec->rw, ec->pos, ec->cap, zc_arm64_mov_reg(23u, fb_reg));
                        ec->pos = zc_emit_u32_le(ec->rw, ec->pos, ec->cap, 0x91000400u | (24u << 5u) | 24u);
                        ldp_patches[1] = ec->pos;
                        ec->pos = zc_emit_u32_le(ec->rw, ec->pos, ec->cap, 0u);
                        zc_a64_patch_cbz(ec->rw, br_to_tail, 14u, tail_chk);
                        zc_a64_patch_bcond(ec->rw, br_f2_back, 3u, fast2_top);
                    }

                    size_t slow_top = ec->pos;
                    for (uint8_t k = 0u; k < fp.num_regions; ++k) {
                        zc_a64_patch_bcond(ec->rw, br_slow[k], 8u, slow_top); /* HI */
                    }
                    ec->pos = zc_a64_ld_slot(ec->rw, ec->pos, ec->cap, 9u, trip_s);
                    ec->pos = zc_a64_cmp_rr(ec->rw, ec->pos, ec->cap, 24u, 9u);
                    size_t br_slow_exit = ec->pos;
                    ec->pos = zc_emit_u32_le(ec->rw, ec->pos, ec->cap, 0u);
                    uint32_t sb_slot = 0u, sb_reg = 9u;
                    int rc = zc_a64_emit_region(ec, n.aux, &sb_slot, &sb_reg);
                    ec->in_hoisted_theta = prev_ht;
                    if (rc != 0) { ec->depth -= 1u; return rc; }
                    if (sb_reg != 23u) ec->pos = zc_emit_u32_le(ec->rw, ec->pos, ec->cap, zc_arm64_mov_reg(23u, sb_reg));
                    ec->pos = zc_emit_u32_le(ec->rw, ec->pos, ec->cap, 0x91000400u | (24u << 5u) | 24u);
                    size_t br_slow_back = ec->pos;
                    ec->pos = zc_emit_u32_le(ec->rw, ec->pos, ec->cap, 0u);

                    exit_pos = ec->pos;
                    if (exit_pos == (size_t)-1) { ec->depth -= 1u; return -4; }
                    zc_a64_patch_bcond(ec->rw, ldp_patches[0], 2u, exit_pos);
                    zc_a64_patch_b(ec->rw, ldp_patches[1], exit_pos);
                    zc_a64_patch_bcond(ec->rw, br_slow_exit, 2u, exit_pos);
                    zc_a64_patch_b(ec->rw, br_slow_back, slow_top);
                } else {
                    ec->pos = zc_a64_st_slot(ec->rw, ec->pos, ec->cap, 9u, trip_s);
                    size_t loop_top = ec->pos;
                    ec->pos = zc_a64_ld_slot(ec->rw, ec->pos, ec->cap, 9u, trip_s);
                    ec->pos = zc_a64_cmp_rr(ec->rw, ec->pos, ec->cap, 24u, 9u);
                    size_t br_exit = ec->pos;
                    ec->pos = zc_emit_u32_le(ec->rw, ec->pos, ec->cap, 0u);
                    uint32_t b_slot = 0u, b_reg = 9u;
                    int rc = zc_a64_emit_region(ec, n.aux, &b_slot, &b_reg);
                    if (rc != 0) { ec->depth -= 1u; return rc; }
                    if (b_reg != 23u) ec->pos = zc_emit_u32_le(ec->rw, ec->pos, ec->cap, zc_arm64_mov_reg(23u, b_reg));
                    size_t br_early = 0u;
                    bool has_early = (ec->regs[n.aux].aux_node != ZCVID_CAP3_NO_AUX_NODE);
                    if (has_early) {
                        ec->pos = zc_a64_ld_slot(ec->rw, ec->pos, ec->cap, 9u, ec->regs[n.aux].aux_node);
                        br_early = ec->pos;
                        ec->pos = zc_emit_u32_le(ec->rw, ec->pos, ec->cap, 0u);
                    }
                    ec->pos = zc_emit_u32_le(ec->rw, ec->pos, ec->cap, 0x91000400u | (24u << 5u) | 24u);
                    size_t b_back = ec->pos;
                    ec->pos = zc_emit_u32_le(ec->rw, ec->pos, ec->cap, 0u);
                    exit_pos = ec->pos;
                    if (exit_pos == (size_t)-1) { ec->depth -= 1u; return -4; }
                    zc_a64_patch_bcond(ec->rw, br_exit, 2u, exit_pos);
                    if (has_early) zc_a64_patch_cbz(ec->rw, br_early, 9u, exit_pos);
                    zc_a64_patch_b(ec->rw, b_back, loop_top);
                }

                ec->pos = zc_a64_st_slot(ec->rw, ec->pos, ec->cap, 23u, cur_acc_s);
                ec->pos = zc_a64_ld_slot(ec->rw, ec->pos, ec->cap, 23u, save_acc_s);
                ec->pos = zc_a64_ld_slot(ec->rw, ec->pos, ec->cap, 24u, save_idx_s);
                uint32_t rd = zc_a64_dst_reg(ec, i);
                ec->pos = zc_a64_ld_slot(ec->rw, ec->pos, ec->cap, rd, cur_acc_s);
                zc_a64_commit_dst(ec, i, rd);
                ec->scratch_next -= 4u;
                break;
            }
            case ZCVID_CAP3_OP_LOOP_AFFINE_CLOSED: {
                uint64_t up = zc_cap3_u64_from_i64(n.imm);
                uint32_t ua32 = (uint32_t)(up & UINT64_C(0xFFFFFFFF));
                uint32_t ub32 = (uint32_t)(up >> 32u);
                int32_t a32 = 0, b32 = 0;
                memcpy(&a32, &ua32, sizeof(a32));
                memcpy(&b32, &ub32, sizeof(b32));
                uint64_t ma = zc_cap3_u64_from_i64((int64_t)a32);
                uint64_t mb = zc_cap3_u64_from_i64((int64_t)b32);
                ZcvidCap3Node ln, rn;
                zcvid_cap3_decode_node(ec->buf, ec->h, n.lhs, &ln);
                zcvid_cap3_decode_node(ec->buf, ec->h, n.rhs, &rn);
                uint32_t cr = zc_a64_get_op(ec, n.lhs, 13u, ln.op);
                if (cr != 13u) ec->pos = zc_emit_u32_le(ec->rw, ec->pos, ec->cap, zc_arm64_mov_reg(13u, cr));
                size_t br_lut_done = 0u;
                bool has_lut = (ec->lut_count < 8u);
                if (has_lut) {
                    ec->pos = zc_emit_u32_le(ec->rw, ec->pos, ec->cap, 0xEB1F01BFu); /* cmp x13, xzr */
                    ec->pos = zc_emit_u32_le(ec->rw, ec->pos, ec->cap, 0x9A8DD3EDu); /* csel x13, xzr, x13, le */
                    ec->pos = zc_emit_u32_le(ec->rw, ec->pos, ec->cap, 0xF10081BFu); /* cmp x13, #32 */
                    size_t br_slow = ec->pos;
                    ec->pos = zc_emit_u32_le(ec->rw, ec->pos, ec->cap, 0u);          /* b.hs slow_binexp */
                    uint32_t li = ec->lut_count++;
                    ec->lut_adr_at[li] = ec->pos;
                    ec->lut_ma[li] = ma;
                    ec->lut_mb[li] = mb;
                    ec->pos = zc_emit_u32_le(ec->rw, ec->pos, ec->cap, 0u);          /* adr x9, lut */
                    ec->pos = zc_emit_u32_le(ec->rw, ec->pos, ec->cap, 0x8B0D1129u); /* add x9, x9, x13, lsl #4 */
                    ec->pos = zc_a64_ldp_zero(ec->rw, ec->pos, ec->cap, 9u, 10u, 9u); /* ldp x9, x10, [x9] */
                    br_lut_done = ec->pos;
                    ec->pos = zc_emit_u32_le(ec->rw, ec->pos, ec->cap, 0u);          /* b done_pos */
                    size_t slow_pos = ec->pos;
                    if (slow_pos == (size_t)-1) { ec->depth -= 1u; return -4; }
                    zc_a64_patch_bcond(ec->rw, br_slow, 2u, slow_pos);
                }
                ec->pos = zc_arm64_emit_u32(ec->rw, ec->pos, ec->cap, zc_arm64_movz(9u, 1u, 0u));
                ec->pos = zc_arm64_emit_u32(ec->rw, ec->pos, ec->cap, zc_arm64_movz(10u, 0u, 0u));
                ec->pos = zc_a64_mov_imm64(ec->rw, ec->pos, ec->cap, 11u, ma);
                ec->pos = zc_a64_mov_imm64(ec->rw, ec->pos, ec->cap, 12u, mb);
                ec->pos = zc_a64_cmp_rr(ec->rw, ec->pos, ec->cap, 13u, 31u);
                size_t br_done0 = ec->pos;
                ec->pos = zc_emit_u32_le(ec->rw, ec->pos, ec->cap, 0u);
                size_t loop_top = ec->pos;
                size_t br_skip = ec->pos;
                ec->pos = zc_emit_u32_le(ec->rw, ec->pos, ec->cap, 0u);
                ec->pos = zc_emit_u32_le(ec->rw, ec->pos, ec->cap, zc_arm64_mul(14u, 9u, 11u));
                ec->pos = zc_emit_u32_le(ec->rw, ec->pos, ec->cap, zc_arm64_mul(15u, 9u, 12u));
                ec->pos = zc_emit_u32_le(ec->rw, ec->pos, ec->cap, zc_arm64_add(15u, 15u, 10u));
                ec->pos = zc_emit_u32_le(ec->rw, ec->pos, ec->cap, zc_arm64_mov_reg(9u, 14u));
                ec->pos = zc_emit_u32_le(ec->rw, ec->pos, ec->cap, zc_arm64_mov_reg(10u, 15u));
                size_t skip_pos = ec->pos;
                ec->pos = zc_emit_u32_le(ec->rw, ec->pos, ec->cap, 0xD341FC00u | (13u << 5u) | 13u);
                size_t br_done1 = ec->pos;
                ec->pos = zc_emit_u32_le(ec->rw, ec->pos, ec->cap, 0u);
                ec->pos = zc_emit_u32_le(ec->rw, ec->pos, ec->cap, zc_arm64_mul(14u, 11u, 11u));
                ec->pos = zc_emit_u32_le(ec->rw, ec->pos, ec->cap, zc_arm64_mul(15u, 11u, 12u));
                ec->pos = zc_emit_u32_le(ec->rw, ec->pos, ec->cap, zc_arm64_add(15u, 15u, 12u));
                ec->pos = zc_emit_u32_le(ec->rw, ec->pos, ec->cap, zc_arm64_mov_reg(11u, 14u));
                ec->pos = zc_emit_u32_le(ec->rw, ec->pos, ec->cap, zc_arm64_mov_reg(12u, 15u));
                size_t b_back = ec->pos;
                ec->pos = zc_emit_u32_le(ec->rw, ec->pos, ec->cap, 0u);
                size_t done_pos = ec->pos;
                if (done_pos == (size_t)-1) { ec->depth -= 1u; return -4; }
                if (has_lut) zc_a64_patch_b(ec->rw, br_lut_done, done_pos);
                zc_a64_patch_bcond(ec->rw, br_done0, 13u, done_pos);
                zc_a64_patch_tbz0(ec->rw, br_skip, 13u, skip_pos);
                zc_a64_patch_cbz(ec->rw, br_done1, 13u, done_pos);
                zc_a64_patch_b(ec->rw, b_back, loop_top);
                uint32_t ir = zc_a64_get_op(ec, n.rhs, 14u, rn.op);
                uint32_t rd = zc_a64_dst_reg(ec, i);
                /* One fused madd rd, x9, ir, x10 */
                ec->pos = zc_emit_u32_le(ec->rw, ec->pos, ec->cap, 0x9B000000u | ((ir & 31u) << 16u) | (10u << 10u) | (9u << 5u) | (rd & 31u));
                zc_a64_commit_dst(ec, i, rd);
                break;
            }
            case ZCVID_CAP3_OP_MEM_LOAD: {
                uint32_t rd = zc_a64_dst_reg(ec, i);
                if (ec->farkas_fast) {
                    int bslot = zc_farkas_base_slot(ec->farkas_fast, n.region_id);
                    uint32_t base_r = (bslot == 0) ? 16u : 17u;
                    ec->pos = zc_a64_ld_scaled(ec->rw, ec->pos, ec->cap, rd, base_r, 24u);
                    zc_a64_commit_dst(ec, i, rd);
                    break;
                }
                ZcvidCap3Node in;
                zcvid_cap3_decode_node(ec->buf, ec->h, n.lhs, &in);
                uint32_t ir = zc_a64_get_op(ec, n.lhs, 9u, in.op);
                ec->pos = zc_a64_ld_base_imm(ec->rw, ec->pos, ec->cap, 10u, 2u, n.region_id); /* x2=mem_lens */
                ec->pos = zc_a64_cmp_rr(ec->rw, ec->pos, ec->cap, ir, 10u);
                size_t br_oob = ec->pos;
                ec->pos = zc_emit_u32_le(ec->rw, ec->pos, ec->cap, 0u);
                ec->pos = zc_a64_ld_base_imm(ec->rw, ec->pos, ec->cap, 11u, 1u, n.region_id); /* x1=mem_ptrs */
                ec->pos = zc_a64_ld_scaled(ec->rw, ec->pos, ec->cap, rd, 11u, ir);
                size_t br_ok = ec->pos;
                ec->pos = zc_emit_u32_le(ec->rw, ec->pos, ec->cap, 0u);
                size_t oob_pos = ec->pos;
                ec->pos = zc_arm64_emit_u32(ec->rw, ec->pos, ec->cap, zc_arm64_movz(rd, 0u, 0u));
                size_t ok_pos = ec->pos;
                if (ok_pos == (size_t)-1) { ec->depth -= 1u; return -4; }
                zc_a64_patch_bcond(ec->rw, br_oob, 2u, oob_pos);
                zc_a64_patch_b(ec->rw, br_ok, ok_pos);
                zc_a64_commit_dst(ec, i, rd);
                break;
            }
            case ZCVID_CAP3_OP_MEM_STORE: {
                ZcvidCap3Node vn;
                zcvid_cap3_decode_node(ec->buf, ec->h, n.rhs, &vn);
                uint32_t vr = zc_a64_get_op(ec, n.rhs, 12u, vn.op);
                if (ec->farkas_fast) {
                    int bslot = zc_farkas_base_slot(ec->farkas_fast, n.region_id);
                    uint32_t base_r = (bslot == 0) ? 16u : 17u;
                    ec->pos = zc_a64_st_scaled(ec->rw, ec->pos, ec->cap, vr, base_r, 24u);
                    if (!ec->in_helper && ec->rp->is_used[i]) {
                        uint32_t rd = zc_a64_dst_reg(ec, i);
                        if (rd != vr) ec->pos = zc_emit_u32_le(ec->rw, ec->pos, ec->cap, zc_arm64_mov_reg(rd, vr));
                        zc_a64_commit_dst(ec, i, rd);
                    }
                    break;
                }
                ZcvidCap3Node in;
                zcvid_cap3_decode_node(ec->buf, ec->h, n.lhs, &in);
                uint32_t ir = zc_a64_get_op(ec, n.lhs, 9u, in.op);
                ec->pos = zc_a64_ld_base_imm(ec->rw, ec->pos, ec->cap, 10u, 2u, n.region_id); /* x2=mem_lens */
                ec->pos = zc_a64_cmp_rr(ec->rw, ec->pos, ec->cap, ir, 10u);
                size_t br_oob = ec->pos;
                ec->pos = zc_emit_u32_le(ec->rw, ec->pos, ec->cap, 0u);
                ec->pos = zc_a64_ld_base_imm(ec->rw, ec->pos, ec->cap, 11u, 1u, n.region_id); /* x1=mem_ptrs */
                ec->pos = zc_a64_st_scaled(ec->rw, ec->pos, ec->cap, vr, 11u, ir);
                size_t skip_pos = ec->pos;
                if (skip_pos == (size_t)-1) { ec->depth -= 1u; return -4; }
                zc_a64_patch_bcond(ec->rw, br_oob, 2u, skip_pos);
                if (ec->in_helper || ec->rp->is_used[i]) {
                    uint32_t rd = zc_a64_dst_reg(ec, i);
                    if (rd != vr) ec->pos = zc_emit_u32_le(ec->rw, ec->pos, ec->cap, zc_arm64_mov_reg(rd, vr));
                    zc_a64_commit_dst(ec, i, rd);
                }
                break;
            }
            case ZCVID_CAP3_OP_SILICON_OP:
                if (((uint32_t)n.aux & ZCVID_CAP3_EFF_BARRIER) != 0u) {
                    ec->pos = zc_emit_u32_le(ec->rw, ec->pos, ec->cap, 0xD5033BBFu); /* dmb ish */
                } else {
                    ec->pos = zc_emit_u32_le(ec->rw, ec->pos, ec->cap, 0xD503201Fu); /* nop */
                }
                if (ec->in_helper || ec->rp->is_used[i]) {
                    uint32_t rd = zc_a64_dst_reg(ec, i);
                    if ((n.node_flags & 1u) != 0u) {
                        ZcvidCap3Node ln;
                        zcvid_cap3_decode_node(ec->buf, ec->h, n.lhs, &ln);
                        uint32_t lr = zc_a64_get_op(ec, n.lhs, rd, ln.op);
                        if (lr != rd) ec->pos = zc_emit_u32_le(ec->rw, ec->pos, ec->cap, zc_arm64_mov_reg(rd, lr));
                    } else {
                        ec->pos = zc_a64_mov_imm64(ec->rw, ec->pos, ec->cap, rd, zc_cap3_u64_from_i64(n.imm));
                    }
                    zc_a64_commit_dst(ec, i, rd);
                }
                break;
            case ZCVID_CAP3_OP_LAMBDA_CALL: {
                bool has_arg1 = ((n.node_flags & 1u) != 0u);
                ZcvidCap3Node ln;
                zcvid_cap3_decode_node(ec->buf, ec->h, n.lhs, &ln);
                uint32_t lr = zc_a64_get_op(ec, n.lhs, 9u, ln.op);
                uint32_t rr = 0u;
                if (has_arg1) {
                    ZcvidCap3Node rn;
                    zcvid_cap3_decode_node(ec->buf, ec->h, n.rhs, &rn);
                    rr = zc_a64_get_op(ec, n.rhs, 10u, rn.op);
                }
                uint32_t rd = zc_a64_dst_reg(ec, i);
                if (!ec->in_helper && zc_a64_emit_inline_helper_reg(ec, n.aux, lr, rr, has_arg1, rd)) {
                    zc_a64_commit_dst(ec, i, rd);
                    break;
                }
                uint32_t nslots = has_arg1 ? 2u : 1u;
                if (ec->scratch_next + nslots > 32u) { ec->depth -= 1u; return -4; }
                uint32_t arg0_slot = ec->scratch_base + ec->scratch_next++;
                uint32_t arg1_slot = has_arg1 ? (ec->scratch_base + ec->scratch_next++) : UINT32_MAX;
                uint32_t prev_p0 = ec->param0_slot;
                uint32_t prev_p1 = ec->param1_slot;
                bool prev_h = ec->in_helper;
                ec->pos = zc_a64_st_slot(ec->rw, ec->pos, ec->cap, lr, arg0_slot);
                if (has_arg1) ec->pos = zc_a64_st_slot(ec->rw, ec->pos, ec->cap, rr, arg1_slot);
                ec->param0_slot = arg0_slot;
                ec->param1_slot = arg1_slot;
                ec->in_helper = true;
                uint32_t h_slot = 0u, h_reg = 9u;
                int rc = zc_a64_emit_region(ec, n.aux, &h_slot, &h_reg);
                ec->in_helper = prev_h;
                ec->param0_slot = prev_p0;
                ec->param1_slot = prev_p1;
                ec->scratch_next -= nslots;
                if (rc != 0) { ec->depth -= 1u; return rc; }
                if (rd != h_reg) ec->pos = zc_emit_u32_le(ec->rw, ec->pos, ec->cap, zc_arm64_mov_reg(rd, h_reg));
                zc_a64_commit_dst(ec, i, rd);
                break;
            }
            default:
                ec->depth -= 1u;
                return -10;
        }
    }
    ec->depth -= 1u;
    if (res_slot_out) *res_slot_out = (uint32_t)rg->result_node;
    if (res_reg_out) {
        ZcvidCap3Node rsn;
        zcvid_cap3_decode_node(ec->buf, ec->h, rg->result_node, &rsn);
        *res_reg_out = zc_a64_get_op(ec, rg->result_node, 9u, rsn.op);
    }
    return 0;
}
#endif /* __aarch64__ */

/* --------------------------------------------------------------------------
 * 5. x86-64 Native Emitter (Dynamic K=2..5 + Inline Helpers + 2x Unroll)
 * -------------------------------------------------------------------------- */
#if defined(__x86_64__) || defined(_M_X64)
static inline int32_t zc_x64_cap3_disp(uint32_t slot) {
    return -48 - (int32_t)(slot * 8u);
}
static inline size_t zc_x64_emit_d32(uint8_t *buf, size_t pos, size_t cap, int32_t d) {
    uint32_t u = 0u;
    memcpy(&u, &d, sizeof(u));
    return zc_emit_u32_le(buf, pos, cap, u);
}
static inline void zc_x64_patch_rel32(uint8_t *buf, size_t imm_off, size_t target) {
    int32_t rel = (int32_t)((int64_t)target - (int64_t)(imm_off + 4u));
    uint32_t u = 0u;
    memcpy(&u, &rel, sizeof(u));
    zc_dual_wr_u32(buf + imm_off, u);
}
static inline size_t zc_x64_ld_slot(uint8_t *buf, size_t pos, size_t cap, uint8_t reg_op, uint32_t slot) {
    uint8_t ins[3] = { 0x48u, 0x8Bu, reg_op };
    pos = zc_emit_bytes(buf, pos, cap, ins, 3u);
    return zc_x64_emit_d32(buf, pos, cap, zc_x64_cap3_disp(slot));
}
static inline size_t zc_x64_st_slot(uint8_t *buf, size_t pos, size_t cap, uint8_t reg_op, uint32_t slot) {
    uint8_t ins[3] = { 0x48u, 0x89u, reg_op };
    pos = zc_emit_bytes(buf, pos, cap, ins, 3u);
    return zc_x64_emit_d32(buf, pos, cap, zc_x64_cap3_disp(slot));
}
static inline size_t zc_x64_ld_r12_idx(uint8_t *buf, size_t pos, size_t cap, uint32_t idx) {
    static const uint8_t ins[] = { 0x49u, 0x8Bu, 0x84u, 0x24u };
    pos = zc_emit_bytes(buf, pos, cap, ins, sizeof(ins));
    return zc_x64_emit_d32(buf, pos, cap, (int32_t)(idx * 8u));
}
static inline size_t zc_x64_ld_r13_idx(uint8_t *buf, size_t pos, size_t cap, uint32_t idx) {
    static const uint8_t ins[] = { 0x49u, 0x8Bu, 0x95u };
    pos = zc_emit_bytes(buf, pos, cap, ins, sizeof(ins));
    return zc_x64_emit_d32(buf, pos, cap, (int32_t)(idx * 8u));
}
static inline size_t zc_x64_ld_r14_idx(uint8_t *buf, size_t pos, size_t cap, uint32_t idx) {
    static const uint8_t ins[] = { 0x49u, 0x8Bu, 0x96u };
    pos = zc_emit_bytes(buf, pos, cap, ins, sizeof(ins));
    return zc_x64_emit_d32(buf, pos, cap, (int32_t)(idx * 8u));
}
static inline size_t zc_x64_ld_r13_to_r8(uint8_t *buf, size_t pos, size_t cap, uint32_t idx) {
    static const uint8_t ins[] = { 0x4Du, 0x8Bu, 0x85u };
    pos = zc_emit_bytes(buf, pos, cap, ins, sizeof(ins));
    return zc_x64_emit_d32(buf, pos, cap, (int32_t)(idx * 8u));
}
static inline size_t zc_x64_ld_r13_to_r9(uint8_t *buf, size_t pos, size_t cap, uint32_t idx) {
    static const uint8_t ins[] = { 0x4Du, 0x8Bu, 0x8Du };
    pos = zc_emit_bytes(buf, pos, cap, ins, sizeof(ins));
    return zc_x64_emit_d32(buf, pos, cap, (int32_t)(idx * 8u));
}

typedef struct ZcX64EmitCtx {
    const uint8_t          *buf;
    const ZcvidCap3Header  *h;
    const ZcvidCap3Region  *regs;
    const ZcCap3RegPlan    *rp;
    uint8_t                *rw;
    size_t                  cap;
    size_t                  pos;
    uint32_t                param0_slot;
    uint32_t                param1_slot;
    uint32_t                scratch_base;
    uint32_t                scratch_next;
    uint32_t                depth;
    uint32_t                farkas_hoisted;
    uint32_t                unroll2_loops;
    uint32_t                inline_reg_helpers;
    bool                    in_helper;
    bool                    in_hoisted_theta;
    const ZcCap3FarkasPlan *farkas_fast;
    size_t                  lut_lea_imm[8];
    uint64_t                lut_ma[8];
    uint64_t                lut_mb[8];
    uint32_t                lut_count;
} ZcX64EmitCtx;

/* Dynamic x86-64 pool mapping driven by ec->rp->x64_pool[] */
static inline void zc_x64_pool_to_rax(ZcX64EmitCtx *ec, int8_t pr) {
    uint8_t reg = ec->rp->x64_pool[(uint32_t)pr];
    uint8_t m[3] = { (reg < 8u) ? 0x48u : 0x4Cu, 0x89u, (uint8_t)(0xC0u | ((reg & 7u) << 3u)) };
    ec->pos = zc_emit_bytes(ec->rw, ec->pos, ec->cap, m, 3u);
}
static inline void zc_x64_pool_to_rcx(ZcX64EmitCtx *ec, int8_t pr) {
    uint8_t reg = ec->rp->x64_pool[(uint32_t)pr];
    uint8_t m[3] = { (reg < 8u) ? 0x48u : 0x4Cu, 0x89u, (uint8_t)(0xC1u | ((reg & 7u) << 3u)) };
    ec->pos = zc_emit_bytes(ec->rw, ec->pos, ec->cap, m, 3u);
}
static inline void zc_x64_rax_to_node(ZcX64EmitCtx *ec, uint32_t node_idx) {
    if (!ec->in_helper && ec->rp->phys[node_idx] >= 0) {
        uint8_t reg = ec->rp->x64_pool[(uint32_t)ec->rp->phys[node_idx]];
        uint8_t m[3] = { (reg < 8u) ? 0x48u : 0x49u, 0x89u, (uint8_t)(0xC0u | (reg & 7u)) };
        ec->pos = zc_emit_bytes(ec->rw, ec->pos, ec->cap, m, 3u);
        return;
    }
    ec->pos = zc_x64_st_slot(ec->rw, ec->pos, ec->cap, 0x85u, node_idx);
}
static inline void zc_x64_node_to_rax(ZcX64EmitCtx *ec, uint16_t node_idx) {
    if (!ec->in_helper) {
        ZcvidCap3Node nd;
        zcvid_cap3_decode_node(ec->buf, ec->h, node_idx, &nd);
        if (nd.op == ZCVID_CAP3_OP_LOOP_ACC) { static const uint8_t m[] = { 0x48u, 0x89u, 0xD8u }; ec->pos = zc_emit_bytes(ec->rw, ec->pos, ec->cap, m, 3u); return; }
        if (nd.op == ZCVID_CAP3_OP_LOOP_IDX) { static const uint8_t m[] = { 0x4Cu, 0x89u, 0xF8u }; ec->pos = zc_emit_bytes(ec->rw, ec->pos, ec->cap, m, 3u); return; }
        if (ec->rp->phys[node_idx] >= 0) { zc_x64_pool_to_rax(ec, ec->rp->phys[node_idx]); return; }
    }
    ec->pos = zc_x64_ld_slot(ec->rw, ec->pos, ec->cap, 0x85u, node_idx);
}
static inline void zc_x64_node_to_rcx(ZcX64EmitCtx *ec, uint16_t node_idx) {
    if (!ec->in_helper) {
        ZcvidCap3Node nd;
        zcvid_cap3_decode_node(ec->buf, ec->h, node_idx, &nd);
        if (nd.op == ZCVID_CAP3_OP_LOOP_ACC) { static const uint8_t m[] = { 0x48u, 0x89u, 0xD9u }; ec->pos = zc_emit_bytes(ec->rw, ec->pos, ec->cap, m, 3u); return; }
        if (nd.op == ZCVID_CAP3_OP_LOOP_IDX) { static const uint8_t m[] = { 0x4Cu, 0x89u, 0xF9u }; ec->pos = zc_emit_bytes(ec->rw, ec->pos, ec->cap, m, 3u); return; }
        if (ec->rp->phys[node_idx] >= 0) { zc_x64_pool_to_rcx(ec, ec->rp->phys[node_idx]); return; }
    }
    ec->pos = zc_x64_ld_slot(ec->rw, ec->pos, ec->cap, 0x8Du, node_idx);
}

static inline void zc_x64_hslot_to_rax(ZcX64EmitCtx *ec, int8_t s, uint16_t arg0_node_idx, uint16_t arg1_node_idx) {
    if (s == -2) { zc_x64_node_to_rax(ec, arg0_node_idx); return; }
    if (s == -3) { zc_x64_node_to_rax(ec, arg1_node_idx); return; }
    uint8_t m[3] = { 0x4Cu, 0x89u, (uint8_t)(0xC0u | ((uint8_t)s << 3u)) }; /* r8/r9/r10 -> rax */
    ec->pos = zc_emit_bytes(ec->rw, ec->pos, ec->cap, m, 3u);
}
static inline void zc_x64_hslot_to_rcx(ZcX64EmitCtx *ec, int8_t s, uint16_t arg0_node_idx, uint16_t arg1_node_idx) {
    if (s == -2) { zc_x64_node_to_rcx(ec, arg0_node_idx); return; }
    if (s == -3) { zc_x64_node_to_rcx(ec, arg1_node_idx); return; }
    uint8_t m[3] = { 0x4Cu, 0x89u, (uint8_t)(0xC1u | ((uint8_t)s << 3u)) }; /* r8/r9/r10 -> rcx */
    ec->pos = zc_emit_bytes(ec->rw, ec->pos, ec->cap, m, 3u);
}
static inline void zc_x64_rax_to_hslot(ZcX64EmitCtx *ec, int8_t s) {
    uint8_t m[3] = { 0x49u, 0x89u, (uint8_t)(0xC0u | (uint8_t)s) }; /* rax -> r8/r9/r10 */
    ec->pos = zc_emit_bytes(ec->rw, ec->pos, ec->cap, m, 3u);
}

static inline bool zc_x64_emit_inline_helper_reg(
    ZcX64EmitCtx *ec,
    uint16_t hreg,
    uint16_t arg0_node_idx,
    uint16_t arg1_node_idx,
    bool has_arg1,
    uint32_t dst_node_idx
) {
    ZcCap3HelperPlan hp = zc_cap3_plan_inline_helper(ec->buf, ec->h, ec->regs, hreg, 3u, false, has_arg1);
    if (!hp.ok) return false;
    const ZcvidCap3Region *hr = &ec->regs[hreg];
    uint16_t start = hp.start;
    uint16_t res_k = (uint16_t)(hr->result_node - start);

    for (uint16_t k = 0u; k < hp.count; ++k) {
        ZcvidCap3Node n;
        zcvid_cap3_decode_node(ec->buf, ec->h, (uint16_t)(start + k), &n);
        switch (n.op) {
            case ZCVID_CAP3_OP_PARAM:
                if (k == res_k) {
                    zc_x64_node_to_rax(ec, (n.lhs == 0u) ? arg0_node_idx : arg1_node_idx);
                    zc_x64_rax_to_node(ec, dst_node_idx);
                }
                break;
            case ZCVID_CAP3_OP_CONST_I64: {
                static const uint8_t mv[] = { 0x48u, 0xB8u };
                ec->pos = zc_emit_bytes(ec->rw, ec->pos, ec->cap, mv, 2u);
                ec->pos = zc_emit_u64_le(ec->rw, ec->pos, ec->cap, zc_cap3_u64_from_i64(n.imm));
                if (k == res_k) zc_x64_rax_to_node(ec, dst_node_idx);
                else zc_x64_rax_to_hslot(ec, hp.slot[k]);
                break;
            }
            case ZCVID_CAP3_OP_ADD:
            case ZCVID_CAP3_OP_SUB:
            case ZCVID_CAP3_OP_MUL:
            case ZCVID_CAP3_OP_XOR:
            case ZCVID_CAP3_OP_AND:
            case ZCVID_CAP3_OP_OR:
            case ZCVID_CAP3_OP_SHL:
            case ZCVID_CAP3_OP_SHR: {
                zc_x64_hslot_to_rax(ec, hp.slot[n.lhs - start], arg0_node_idx, arg1_node_idx);
                zc_x64_hslot_to_rcx(ec, hp.slot[n.rhs - start], arg0_node_idx, arg1_node_idx);
                if (n.op == ZCVID_CAP3_OP_ADD) { static const uint8_t op[] = { 0x48u, 0x01u, 0xC8u }; ec->pos = zc_emit_bytes(ec->rw, ec->pos, ec->cap, op, 3u); }
                else if (n.op == ZCVID_CAP3_OP_SUB) { static const uint8_t op[] = { 0x48u, 0x29u, 0xC8u }; ec->pos = zc_emit_bytes(ec->rw, ec->pos, ec->cap, op, 3u); }
                else if (n.op == ZCVID_CAP3_OP_MUL) { static const uint8_t op[] = { 0x48u, 0x0Fu, 0xAFu, 0xC1u }; ec->pos = zc_emit_bytes(ec->rw, ec->pos, ec->cap, op, 4u); }
                else if (n.op == ZCVID_CAP3_OP_XOR) { static const uint8_t op[] = { 0x48u, 0x31u, 0xC8u }; ec->pos = zc_emit_bytes(ec->rw, ec->pos, ec->cap, op, 3u); }
                else if (n.op == ZCVID_CAP3_OP_AND) { static const uint8_t op[] = { 0x48u, 0x21u, 0xC8u }; ec->pos = zc_emit_bytes(ec->rw, ec->pos, ec->cap, op, 3u); }
                else if (n.op == ZCVID_CAP3_OP_OR)  { static const uint8_t op[] = { 0x48u, 0x09u, 0xC8u }; ec->pos = zc_emit_bytes(ec->rw, ec->pos, ec->cap, op, 3u); }
                else { uint8_t op[3] = { 0x48u, 0xD3u, (n.op == ZCVID_CAP3_OP_SHL) ? 0xE0u : 0xE8u }; ec->pos = zc_emit_bytes(ec->rw, ec->pos, ec->cap, op, 3u); }
                if (k == res_k) zc_x64_rax_to_node(ec, dst_node_idx);
                else zc_x64_rax_to_hslot(ec, hp.slot[k]);
                break;
            }
            case ZCVID_CAP3_OP_CMP_LT:
            case ZCVID_CAP3_OP_CMP_LE:
            case ZCVID_CAP3_OP_CMP_EQ:
            case ZCVID_CAP3_OP_CMP_GT: {
                static const uint8_t cmp[] = { 0x48u, 0x39u, 0xC8u };
                uint8_t setcc = (n.op == ZCVID_CAP3_OP_CMP_LT) ? 0x9Cu :
                                (n.op == ZCVID_CAP3_OP_CMP_LE) ? 0x9Eu :
                                (n.op == ZCVID_CAP3_OP_CMP_EQ) ? 0x94u : 0x9Fu;
                uint8_t tail[6] = { 0x0Fu, setcc, 0xC0u, 0x0Fu, 0xB6u, 0xC0u };
                zc_x64_hslot_to_rax(ec, hp.slot[n.lhs - start], arg0_node_idx, arg1_node_idx);
                zc_x64_hslot_to_rcx(ec, hp.slot[n.rhs - start], arg0_node_idx, arg1_node_idx);
                ec->pos = zc_emit_bytes(ec->rw, ec->pos, ec->cap, cmp, 3u);
                ec->pos = zc_emit_bytes(ec->rw, ec->pos, ec->cap, tail, 6u);
                if (k == res_k) zc_x64_rax_to_node(ec, dst_node_idx);
                else zc_x64_rax_to_hslot(ec, hp.slot[k]);
                break;
            }
            case ZCVID_CAP3_OP_SILICON_OP:
                if (((uint32_t)n.aux & ZCVID_CAP3_EFF_BARRIER) != 0u) {
                    static const uint8_t mf[] = { 0x0Fu, 0xAEu, 0xF0u };
                    ec->pos = zc_emit_bytes(ec->rw, ec->pos, ec->cap, mf, 3u);
                } else {
                    static const uint8_t np[] = { 0x90u };
                    ec->pos = zc_emit_bytes(ec->rw, ec->pos, ec->cap, np, 1u);
                }
                if (hp.is_used[k]) {
                    if ((n.node_flags & 1u) != 0u) zc_x64_hslot_to_rax(ec, hp.slot[n.lhs - start], arg0_node_idx, arg1_node_idx);
                    else {
                        static const uint8_t mv[] = { 0x48u, 0xB8u };
                        ec->pos = zc_emit_bytes(ec->rw, ec->pos, ec->cap, mv, 2u);
                        ec->pos = zc_emit_u64_le(ec->rw, ec->pos, ec->cap, zc_cap3_u64_from_i64(n.imm));
                    }
                    if (k == res_k) zc_x64_rax_to_node(ec, dst_node_idx);
                    else zc_x64_rax_to_hslot(ec, hp.slot[k]);
                }
                break;
            default:
                return false;
        }
    }
    ec->inline_reg_helpers += 1u;
    return true;
}

static inline int zc_x64_emit_region(ZcX64EmitCtx *ec, uint16_t reg_idx, uint32_t *res_slot_out) {
    if (ec->depth > 32u) return -9;
    ec->depth += 1u;
    const ZcvidCap3Region *rg = &ec->regs[reg_idx];
    uint32_t start = (uint32_t)rg->node_start;
    uint32_t end = start + (uint32_t)rg->node_count;
    bool unbounded_ok = ((ec->h->flags & ZCVID_CAP3_FLAG_UNBOUNDED_GAS) != 0u) &&
                        ((ec->h->req_caps & ZCVID_CAP3_PERM_UNBOUNDED_GAS) != 0u);

    for (uint32_t i = start; i < end; ++i) {
        ZcvidCap3Node n;
        zcvid_cap3_decode_node(ec->buf, ec->h, (uint16_t)i, &n);
        if (ec->pos == (size_t)-1) { ec->depth -= 1u; return -4; }
        switch (n.op) {
            case ZCVID_CAP3_OP_PARAM:
                if (n.lhs == 0u && ec->param0_slot != UINT32_MAX) {
                    ec->pos = zc_x64_ld_slot(ec->rw, ec->pos, ec->cap, 0x85u, ec->param0_slot);
                } else if (n.lhs == 1u && ec->param1_slot != UINT32_MAX) {
                    ec->pos = zc_x64_ld_slot(ec->rw, ec->pos, ec->cap, 0x85u, ec->param1_slot);
                } else {
                    ec->pos = zc_x64_ld_r12_idx(ec->rw, ec->pos, ec->cap, n.lhs);
                }
                zc_x64_rax_to_node(ec, i);
                break;
            case ZCVID_CAP3_OP_CONST_I64: {
                if (ec->in_hoisted_theta && ec->rp->hoisted_const[i] && ec->rp->phys[i] >= 0) {
                    break;
                }
                static const uint8_t mv[] = { 0x48u, 0xB8u };
                ec->pos = zc_emit_bytes(ec->rw, ec->pos, ec->cap, mv, sizeof(mv));
                ec->pos = zc_emit_u64_le(ec->rw, ec->pos, ec->cap, zc_cap3_u64_from_i64(n.imm));
                zc_x64_rax_to_node(ec, i);
                break;
            }
            case ZCVID_CAP3_OP_LOOP_ACC:
                if (ec->in_helper) {
                    static const uint8_t mv[] = { 0x48u, 0x89u, 0xD8u };
                    ec->pos = zc_emit_bytes(ec->rw, ec->pos, ec->cap, mv, sizeof(mv));
                    ec->pos = zc_x64_st_slot(ec->rw, ec->pos, ec->cap, 0x85u, i);
                }
                break;
            case ZCVID_CAP3_OP_LOOP_IDX:
                if (ec->in_helper) {
                    static const uint8_t mv[] = { 0x4Cu, 0x89u, 0xF8u };
                    ec->pos = zc_emit_bytes(ec->rw, ec->pos, ec->cap, mv, sizeof(mv));
                    ec->pos = zc_x64_st_slot(ec->rw, ec->pos, ec->cap, 0x85u, i);
                }
                break;
            case ZCVID_CAP3_OP_ADD:
            case ZCVID_CAP3_OP_SUB:
            case ZCVID_CAP3_OP_MUL:
            case ZCVID_CAP3_OP_XOR:
            case ZCVID_CAP3_OP_AND:
            case ZCVID_CAP3_OP_OR: {
                zc_x64_node_to_rax(ec, n.lhs);
                zc_x64_node_to_rcx(ec, n.rhs);
                if (n.op == ZCVID_CAP3_OP_ADD) { static const uint8_t op[] = { 0x48u, 0x01u, 0xC8u }; ec->pos = zc_emit_bytes(ec->rw, ec->pos, ec->cap, op, 3u); }
                else if (n.op == ZCVID_CAP3_OP_SUB) { static const uint8_t op[] = { 0x48u, 0x29u, 0xC8u }; ec->pos = zc_emit_bytes(ec->rw, ec->pos, ec->cap, op, 3u); }
                else if (n.op == ZCVID_CAP3_OP_MUL) { static const uint8_t op[] = { 0x48u, 0x0Fu, 0xAFu, 0xC1u }; ec->pos = zc_emit_bytes(ec->rw, ec->pos, ec->cap, op, 4u); }
                else if (n.op == ZCVID_CAP3_OP_XOR) { static const uint8_t op[] = { 0x48u, 0x31u, 0xC8u }; ec->pos = zc_emit_bytes(ec->rw, ec->pos, ec->cap, op, 3u); }
                else if (n.op == ZCVID_CAP3_OP_AND) { static const uint8_t op[] = { 0x48u, 0x21u, 0xC8u }; ec->pos = zc_emit_bytes(ec->rw, ec->pos, ec->cap, op, 3u); }
                else { static const uint8_t op[] = { 0x48u, 0x09u, 0xC8u }; ec->pos = zc_emit_bytes(ec->rw, ec->pos, ec->cap, op, 3u); }
                zc_x64_rax_to_node(ec, i);
                break;
            }
            case ZCVID_CAP3_OP_SHL:
            case ZCVID_CAP3_OP_SHR: {
                zc_x64_node_to_rax(ec, n.lhs);
                zc_x64_node_to_rcx(ec, n.rhs);
                uint8_t op[3] = { 0x48u, 0xD3u, (n.op == ZCVID_CAP3_OP_SHL) ? 0xE0u : 0xE8u };
                ec->pos = zc_emit_bytes(ec->rw, ec->pos, ec->cap, op, 3u);
                zc_x64_rax_to_node(ec, i);
                break;
            }
            case ZCVID_CAP3_OP_CMP_LT:
            case ZCVID_CAP3_OP_CMP_LE:
            case ZCVID_CAP3_OP_CMP_EQ:
            case ZCVID_CAP3_OP_CMP_GT: {
                static const uint8_t cmp[] = { 0x48u, 0x39u, 0xC8u };
                uint8_t setcc = (n.op == ZCVID_CAP3_OP_CMP_LT) ? 0x9Cu :
                                (n.op == ZCVID_CAP3_OP_CMP_LE) ? 0x9Eu :
                                (n.op == ZCVID_CAP3_OP_CMP_EQ) ? 0x94u : 0x9Fu;
                uint8_t tail[6] = { 0x0Fu, setcc, 0xC0u, 0x0Fu, 0xB6u, 0xC0u };
                zc_x64_node_to_rax(ec, n.lhs);
                zc_x64_node_to_rcx(ec, n.rhs);
                ec->pos = zc_emit_bytes(ec->rw, ec->pos, ec->cap, cmp, 3u);
                ec->pos = zc_emit_bytes(ec->rw, ec->pos, ec->cap, tail, 6u);
                zc_x64_rax_to_node(ec, i);
                break;
            }
            case ZCVID_CAP3_OP_GAMMA: {
                static const uint8_t tst[] = { 0x48u, 0x85u, 0xC0u, 0x0Fu, 0x84u };
                zc_x64_node_to_rax(ec, n.lhs);
                ec->pos = zc_emit_bytes(ec->rw, ec->pos, ec->cap, tst, sizeof(tst));
                size_t jz_imm = ec->pos;
                ec->pos = zc_emit_u32_le(ec->rw, ec->pos, ec->cap, 0u);
                uint32_t t_res = 0u, e_res = 0u;
                int rc = zc_x64_emit_region(ec, n.rhs, &t_res);
                if (rc != 0) { ec->depth -= 1u; return rc; }
                zc_x64_node_to_rax(ec, (uint16_t)t_res);
                zc_x64_rax_to_node(ec, i);
                static const uint8_t jmp[] = { 0xE9u };
                ec->pos = zc_emit_bytes(ec->rw, ec->pos, ec->cap, jmp, 1u);
                size_t jmp_imm = ec->pos;
                ec->pos = zc_emit_u32_le(ec->rw, ec->pos, ec->cap, 0u);
                size_t else_pos = ec->pos;
                rc = zc_x64_emit_region(ec, n.aux, &e_res);
                if (rc != 0) { ec->depth -= 1u; return rc; }
                zc_x64_node_to_rax(ec, (uint16_t)e_res);
                zc_x64_rax_to_node(ec, i);
                size_t end_pos = ec->pos;
                if (end_pos == (size_t)-1) { ec->depth -= 1u; return -4; }
                zc_x64_patch_rel32(ec->rw, jz_imm, else_pos);
                zc_x64_patch_rel32(ec->rw, jmp_imm, end_pos);
                break;
            }
            case ZCVID_CAP3_OP_THETA: {
                if (ec->scratch_next + 4u > 32u) { ec->depth -= 1u; return -4; }
                uint32_t save_acc_s = ec->scratch_base + ec->scratch_next++;
                uint32_t save_idx_s = ec->scratch_base + ec->scratch_next++;
                uint32_t trip_s     = ec->scratch_base + ec->scratch_next++;
                uint32_t cur_acc_s  = ec->scratch_base + ec->scratch_next++;
                ZcCap3FarkasPlan fp = zc_cap3_check_farkas_theta(ec->buf, ec->h, ec->regs, n.aux);

                static const uint8_t sv1[] = { 0x48u, 0x89u, 0xD8u };
                static const uint8_t sv2[] = { 0x4Cu, 0x89u, 0xF8u };
                static const uint8_t ld_rbx[] = { 0x48u, 0x89u, 0xC3u, 0x45u, 0x31u, 0xFFu };
                static const uint8_t st_rbx[] = { 0x48u, 0x89u, 0xC3u };
                static const uint8_t ld_r15[] = { 0x49u, 0x89u, 0xC7u };
                ec->pos = zc_emit_bytes(ec->rw, ec->pos, ec->cap, sv1, 3u);
                ec->pos = zc_x64_st_slot(ec->rw, ec->pos, ec->cap, 0x85u, save_acc_s);
                ec->pos = zc_emit_bytes(ec->rw, ec->pos, ec->cap, sv2, 3u);
                ec->pos = zc_x64_st_slot(ec->rw, ec->pos, ec->cap, 0x85u, save_idx_s);
                zc_x64_node_to_rax(ec, n.lhs);
                ec->pos = zc_emit_bytes(ec->rw, ec->pos, ec->cap, ld_rbx, sizeof(ld_rbx));
                zc_x64_node_to_rax(ec, n.rhs);
                static const uint8_t tst_neg[] = { 0x48u, 0x85u, 0xC0u, 0x0Fu, 0x8Fu };
                ec->pos = zc_emit_bytes(ec->rw, ec->pos, ec->cap, tst_neg, sizeof(tst_neg));
                size_t jg_imm = ec->pos;
                ec->pos = zc_emit_u32_le(ec->rw, ec->pos, ec->cap, 0u);
                static const uint8_t z_rax[] = { 0x31u, 0xC0u };
                ec->pos = zc_emit_bytes(ec->rw, ec->pos, ec->cap, z_rax, 2u);
                size_t ok_pos = ec->pos;
                if (ok_pos == (size_t)-1) { ec->depth -= 1u; return -4; }
                zc_x64_patch_rel32(ec->rw, jg_imm, ok_pos);
                if (ec->h->step_budget > 0u && !unbounded_ok) {
                    static const uint8_t mv_bud[] = { 0x48u, 0xB9u };
                    static const uint8_t cmp_bud[] = { 0x48u, 0x39u, 0xC8u, 0x0Fu, 0x86u };
                    static const uint8_t mv_cap[] = { 0x48u, 0x89u, 0xC8u };
                    ec->pos = zc_emit_bytes(ec->rw, ec->pos, ec->cap, mv_bud, 2u);
                    ec->pos = zc_emit_u64_le(ec->rw, ec->pos, ec->cap, ec->h->step_budget);
                    ec->pos = zc_emit_bytes(ec->rw, ec->pos, ec->cap, cmp_bud, sizeof(cmp_bud));
                    size_t jb_imm = ec->pos;
                    ec->pos = zc_emit_u32_le(ec->rw, ec->pos, ec->cap, 0u);
                    ec->pos = zc_emit_bytes(ec->rw, ec->pos, ec->cap, mv_cap, 3u);
                    size_t fit_pos = ec->pos;
                    if (fit_pos == (size_t)-1) { ec->depth -= 1u; return -4; }
                    zc_x64_patch_rel32(ec->rw, jb_imm, fit_pos);
                }

                size_t exit_pos = 0u;
                if (fp.eligible) {
                    ec->farkas_hoisted += 1u;
                    ec->unroll2_loops += 1u;
                    static const uint8_t mv_r10[] = { 0x49u, 0x89u, 0xC2u };
                    ec->pos = zc_emit_bytes(ec->rw, ec->pos, ec->cap, mv_r10, 3u);
                    ec->pos = zc_x64_st_slot(ec->rw, ec->pos, ec->cap, 0x85u, trip_s);

                    const ZcvidCap3Region *br = &ec->regs[n.aux];
                    for (uint32_t k = br->node_start; k < (uint32_t)br->node_start + (uint32_t)br->node_count; ++k) {
                        if (ec->rp->hoisted_const[k] && ec->rp->phys[k] >= 0) {
                            ZcvidCap3Node cn;
                            zcvid_cap3_decode_node(ec->buf, ec->h, (uint16_t)k, &cn);
                            static const uint8_t mv[] = { 0x48u, 0xB8u };
                            ec->pos = zc_emit_bytes(ec->rw, ec->pos, ec->cap, mv, 2u);
                            ec->pos = zc_emit_u64_le(ec->rw, ec->pos, ec->cap, zc_cap3_u64_from_i64(cn.imm));
                            zc_x64_rax_to_node(ec, k);
                        }
                    }

                    size_t ja_slow[2] = { 0u, 0u };
                    for (uint8_t k = 0u; k < fp.num_regions; ++k) {
                        static const uint8_t cmp_l[] = { 0x49u, 0x39u, 0xD2u, 0x0Fu, 0x87u };
                        ec->pos = zc_x64_ld_r14_idx(ec->rw, ec->pos, ec->cap, fp.rids[k]);
                        ec->pos = zc_emit_bytes(ec->rw, ec->pos, ec->cap, cmp_l, sizeof(cmp_l));
                        ja_slow[k] = ec->pos;
                        ec->pos = zc_emit_u32_le(ec->rw, ec->pos, ec->cap, 0u);
                    }
                    if (fp.num_regions >= 1u) ec->pos = zc_x64_ld_r13_to_r8(ec->rw, ec->pos, ec->cap, fp.rids[0]);
                    if (fp.num_regions >= 2u) ec->pos = zc_x64_ld_r13_to_r9(ec->rw, ec->pos, ec->cap, fp.rids[1]);

                    /* limit2 = r10 & ~1 in rdx; 2x bottom-tested Farkas fast loop + 1-step tail */
                    static const uint8_t lim2[] = {
                        0x4Cu, 0x89u, 0xD2u,             /* mov rdx, r10 */
                        0x48u, 0x83u, 0xE2u, 0xFEu,      /* and rdx, -2 */
                        0x48u, 0x85u, 0xD2u,             /* test rdx, rdx */
                        0x0Fu, 0x84u                     /* jz tail_chk */
                    };
                    ec->pos = zc_emit_bytes(ec->rw, ec->pos, ec->cap, lim2, sizeof(lim2));
                    size_t jz_tail = ec->pos;
                    ec->pos = zc_emit_u32_le(ec->rw, ec->pos, ec->cap, 0u);

                    bool prev_ht = ec->in_hoisted_theta;
                    const ZcCap3FarkasPlan *prev_fp = ec->farkas_fast;
                    ec->in_hoisted_theta = true;
                    ec->farkas_fast = &fp;
                    size_t fast2_top = ec->pos;
                    uint32_t fb_res = 0u;
                    int rc = zc_x64_emit_region(ec, n.aux, &fb_res);
                    if (rc != 0) { ec->farkas_fast = prev_fp; ec->in_hoisted_theta = prev_ht; ec->depth -= 1u; return rc; }
                    zc_x64_node_to_rax(ec, (uint16_t)fb_res);
                    ec->pos = zc_emit_bytes(ec->rw, ec->pos, ec->cap, st_rbx, 3u);
                    static const uint8_t inc_r15[] = { 0x49u, 0xFFu, 0xC7u };
                    ec->pos = zc_emit_bytes(ec->rw, ec->pos, ec->cap, inc_r15, 3u);
                    rc = zc_x64_emit_region(ec, n.aux, &fb_res);
                    if (rc != 0) { ec->farkas_fast = prev_fp; ec->in_hoisted_theta = prev_ht; ec->depth -= 1u; return rc; }
                    zc_x64_node_to_rax(ec, (uint16_t)fb_res);
                    ec->pos = zc_emit_bytes(ec->rw, ec->pos, ec->cap, st_rbx, 3u);
                    ec->pos = zc_emit_bytes(ec->rw, ec->pos, ec->cap, inc_r15, 3u);
                    static const uint8_t cmp_f2[] = { 0x49u, 0x39u, 0xD7u, 0x0Fu, 0x82u }; /* cmp r15, rdx; jb fast2_top */
                    ec->pos = zc_emit_bytes(ec->rw, ec->pos, ec->cap, cmp_f2, sizeof(cmp_f2));
                    size_t jb_f2 = ec->pos;
                    ec->pos = zc_emit_u32_le(ec->rw, ec->pos, ec->cap, 0u);

                    size_t tail_chk = ec->pos;
                    static const uint8_t cmp_t[] = { 0x4Du, 0x39u, 0xD7u, 0x0Fu, 0x83u }; /* cmp r15, r10; jae exit */
                    ec->pos = zc_emit_bytes(ec->rw, ec->pos, ec->cap, cmp_t, sizeof(cmp_t));
                    size_t jae_tail = ec->pos;
                    ec->pos = zc_emit_u32_le(ec->rw, ec->pos, ec->cap, 0u);
                    rc = zc_x64_emit_region(ec, n.aux, &fb_res);
                    ec->farkas_fast = prev_fp;
                    if (rc != 0) { ec->in_hoisted_theta = prev_ht; ec->depth -= 1u; return rc; }
                    zc_x64_node_to_rax(ec, (uint16_t)fb_res);
                    ec->pos = zc_emit_bytes(ec->rw, ec->pos, ec->cap, st_rbx, 3u);
                    ec->pos = zc_emit_bytes(ec->rw, ec->pos, ec->cap, inc_r15, 3u);
                    static const uint8_t jmp_op[] = { 0xE9u };
                    ec->pos = zc_emit_bytes(ec->rw, ec->pos, ec->cap, jmp_op, 1u);
                    size_t skip_slow = ec->pos;
                    ec->pos = zc_emit_u32_le(ec->rw, ec->pos, ec->cap, 0u);

                    size_t slow_top = ec->pos;
                    for (uint8_t k = 0u; k < fp.num_regions; ++k) zc_x64_patch_rel32(ec->rw, ja_slow[k], slow_top);
                    ec->pos = zc_x64_ld_slot(ec->rw, ec->pos, ec->cap, 0x85u, trip_s);
                    static const uint8_t cmp_it[] = { 0x49u, 0x39u, 0xC7u, 0x0Fu, 0x83u };
                    ec->pos = zc_emit_bytes(ec->rw, ec->pos, ec->cap, cmp_it, sizeof(cmp_it));
                    size_t jae_slow = ec->pos;
                    ec->pos = zc_emit_u32_le(ec->rw, ec->pos, ec->cap, 0u);
                    uint32_t sb_res = 0u;
                    rc = zc_x64_emit_region(ec, n.aux, &sb_res);
                    ec->in_hoisted_theta = prev_ht;
                    if (rc != 0) { ec->depth -= 1u; return rc; }
                    zc_x64_node_to_rax(ec, (uint16_t)sb_res);
                    ec->pos = zc_emit_bytes(ec->rw, ec->pos, ec->cap, st_rbx, 3u);
                    static const uint8_t inc_back[] = { 0x49u, 0xFFu, 0xC7u, 0xE9u };
                    ec->pos = zc_emit_bytes(ec->rw, ec->pos, ec->cap, inc_back, 4u);
                    size_t back_slow = ec->pos;
                    ec->pos = zc_emit_u32_le(ec->rw, ec->pos, ec->cap, 0u);

                    exit_pos = ec->pos;
                    if (exit_pos == (size_t)-1) { ec->depth -= 1u; return -4; }
                    zc_x64_patch_rel32(ec->rw, jz_tail, tail_chk);
                    zc_x64_patch_rel32(ec->rw, jb_f2, fast2_top);
                    zc_x64_patch_rel32(ec->rw, jae_tail, exit_pos);
                    zc_x64_patch_rel32(ec->rw, skip_slow, exit_pos);
                    zc_x64_patch_rel32(ec->rw, jae_slow, exit_pos);
                    zc_x64_patch_rel32(ec->rw, back_slow, slow_top);
                } else {
                    ec->pos = zc_x64_st_slot(ec->rw, ec->pos, ec->cap, 0x85u, trip_s);
                    size_t loop_top = ec->pos;
                    ec->pos = zc_x64_ld_slot(ec->rw, ec->pos, ec->cap, 0x85u, trip_s);
                    static const uint8_t cmp_it[] = { 0x49u, 0x39u, 0xC7u, 0x0Fu, 0x83u };
                    ec->pos = zc_emit_bytes(ec->rw, ec->pos, ec->cap, cmp_it, sizeof(cmp_it));
                    size_t jae_imm = ec->pos;
                    ec->pos = zc_emit_u32_le(ec->rw, ec->pos, ec->cap, 0u);
                    uint32_t b_res = 0u;
                    int rc = zc_x64_emit_region(ec, n.aux, &b_res);
                    if (rc != 0) { ec->depth -= 1u; return rc; }
                    zc_x64_node_to_rax(ec, (uint16_t)b_res);
                    ec->pos = zc_emit_bytes(ec->rw, ec->pos, ec->cap, st_rbx, 3u);
                    size_t jz_early_imm = 0u;
                    bool has_early = (ec->regs[n.aux].aux_node != ZCVID_CAP3_NO_AUX_NODE);
                    if (has_early) {
                        static const uint8_t tst_e[] = { 0x48u, 0x85u, 0xC0u, 0x0Fu, 0x84u };
                        zc_x64_node_to_rax(ec, ec->regs[n.aux].aux_node);
                        ec->pos = zc_emit_bytes(ec->rw, ec->pos, ec->cap, tst_e, sizeof(tst_e));
                        jz_early_imm = ec->pos;
                        ec->pos = zc_emit_u32_le(ec->rw, ec->pos, ec->cap, 0u);
                    }
                    static const uint8_t inc_back[] = { 0x49u, 0xFFu, 0xC7u, 0xE9u };
                    ec->pos = zc_emit_bytes(ec->rw, ec->pos, ec->cap, inc_back, 4u);
                    size_t back_imm = ec->pos;
                    ec->pos = zc_emit_u32_le(ec->rw, ec->pos, ec->cap, 0u);
                    exit_pos = ec->pos;
                    if (exit_pos == (size_t)-1) { ec->depth -= 1u; return -4; }
                    zc_x64_patch_rel32(ec->rw, jae_imm, exit_pos);
                    if (has_early) zc_x64_patch_rel32(ec->rw, jz_early_imm, exit_pos);
                    zc_x64_patch_rel32(ec->rw, back_imm, loop_top);
                }

                ec->pos = zc_emit_bytes(ec->rw, ec->pos, ec->cap, sv1, 3u);
                ec->pos = zc_x64_st_slot(ec->rw, ec->pos, ec->cap, 0x85u, cur_acc_s);
                ec->pos = zc_x64_ld_slot(ec->rw, ec->pos, ec->cap, 0x85u, save_acc_s);
                ec->pos = zc_emit_bytes(ec->rw, ec->pos, ec->cap, st_rbx, 3u);
                ec->pos = zc_x64_ld_slot(ec->rw, ec->pos, ec->cap, 0x85u, save_idx_s);
                ec->pos = zc_emit_bytes(ec->rw, ec->pos, ec->cap, ld_r15, 3u);
                ec->pos = zc_x64_ld_slot(ec->rw, ec->pos, ec->cap, 0x85u, cur_acc_s);
                zc_x64_rax_to_node(ec, i);
                ec->scratch_next -= 4u;
                break;
            }
            case ZCVID_CAP3_OP_LOOP_AFFINE_CLOSED: {
                uint64_t up = zc_cap3_u64_from_i64(n.imm);
                uint32_t ua32 = (uint32_t)(up & UINT64_C(0xFFFFFFFF));
                uint32_t ub32 = (uint32_t)(up >> 32u);
                int32_t a32 = 0, b32 = 0;
                memcpy(&a32, &ua32, sizeof(a32));
                memcpy(&b32, &ub32, sizeof(b32));
                uint64_t ma = zc_cap3_u64_from_i64((int64_t)a32);
                uint64_t mb = zc_cap3_u64_from_i64((int64_t)b32);
                zc_x64_node_to_rcx(ec, n.lhs);
                size_t jmp_lut_done = 0u;
                bool has_lut = (ec->lut_count < 8u);
                if (has_lut) {
                    static const uint8_t lhead[] = {
                        0x31u, 0xD2u,                         /* xor edx, edx */
                        0x48u, 0x85u, 0xC9u,                  /* test rcx, rcx */
                        0x48u, 0x0Fu, 0x4Eu, 0xCAu,           /* cmovle rcx, rdx */
                        0x48u, 0x83u, 0xF9u, 0x20u,           /* cmp rcx, 32 */
                        0x0Fu, 0x83u                          /* jae slow_binexp */
                    };
                    ec->pos = zc_emit_bytes(ec->rw, ec->pos, ec->cap, lhead, sizeof(lhead));
                    size_t jae_slow = ec->pos;
                    ec->pos = zc_emit_u32_le(ec->rw, ec->pos, ec->cap, 0u);
                    static const uint8_t lea_op[] = { 0x48u, 0x8Du, 0x15u }; /* lea rdx, [rip + disp32] */
                    ec->pos = zc_emit_bytes(ec->rw, ec->pos, ec->cap, lea_op, sizeof(lea_op));
                    uint32_t li = ec->lut_count++;
                    ec->lut_lea_imm[li] = ec->pos;
                    ec->lut_ma[li] = ma;
                    ec->lut_mb[li] = mb;
                    ec->pos = zc_emit_u32_le(ec->rw, ec->pos, ec->cap, 0u);
                    static const uint8_t lload[] = {
                        0x48u, 0xC1u, 0xE1u, 0x04u,           /* shl rcx, 4 */
                        0x4Cu, 0x8Bu, 0x04u, 0x0Au,           /* mov r8, [rdx + rcx] */
                        0x4Cu, 0x8Bu, 0x4Cu, 0x0Au, 0x08u,    /* mov r9, [rdx + rcx + 8] */
                        0xE9u                                 /* jmp done_pos */
                    };
                    ec->pos = zc_emit_bytes(ec->rw, ec->pos, ec->cap, lload, sizeof(lload));
                    jmp_lut_done = ec->pos;
                    ec->pos = zc_emit_u32_le(ec->rw, ec->pos, ec->cap, 0u);
                    size_t slow_pos = ec->pos;
                    if (slow_pos == (size_t)-1) { ec->depth -= 1u; return -4; }
                    zc_x64_patch_rel32(ec->rw, jae_slow, slow_pos);
                }
                static const uint8_t init_r[] = {
                    0x41u, 0xB8u, 0x01u, 0x00u, 0x00u, 0x00u,
                    0x45u, 0x31u, 0xC9u,
                    0x49u, 0xBAu
                };
                static const uint8_t init_b[] = { 0x49u, 0xBBu };
                ec->pos = zc_emit_bytes(ec->rw, ec->pos, ec->cap, init_r, sizeof(init_r));
                ec->pos = zc_emit_u64_le(ec->rw, ec->pos, ec->cap, ma);
                ec->pos = zc_emit_bytes(ec->rw, ec->pos, ec->cap, init_b, sizeof(init_b));
                ec->pos = zc_emit_u64_le(ec->rw, ec->pos, ec->cap, mb);
                static const uint8_t chk0[] = { 0x48u, 0x85u, 0xC9u, 0x0Fu, 0x8Eu };
                ec->pos = zc_emit_bytes(ec->rw, ec->pos, ec->cap, chk0, sizeof(chk0));
                size_t jle_imm = ec->pos;
                ec->pos = zc_emit_u32_le(ec->rw, ec->pos, ec->cap, 0u);
                size_t loop_top = ec->pos;
                static const uint8_t odd[] = { 0xF6u, 0xC1u, 0x01u, 0x0Fu, 0x84u };
                ec->pos = zc_emit_bytes(ec->rw, ec->pos, ec->cap, odd, sizeof(odd));
                size_t jz_sq_imm = ec->pos;
                ec->pos = zc_emit_u32_le(ec->rw, ec->pos, ec->cap, 0u);
                static const uint8_t mul_r[] = {
                    0x4Cu, 0x89u, 0xC0u, 0x49u, 0x0Fu, 0xAFu, 0xC2u,
                    0x4Cu, 0x89u, 0xC2u, 0x49u, 0x0Fu, 0xAFu, 0xD3u,
                    0x4Cu, 0x01u, 0xCAu, 0x49u, 0x89u, 0xC0u, 0x49u, 0x89u, 0xD1u
                };
                ec->pos = zc_emit_bytes(ec->rw, ec->pos, ec->cap, mul_r, sizeof(mul_r));
                size_t sq_pos = ec->pos;
                static const uint8_t shr_chk[] = { 0x48u, 0xD1u, 0xE9u, 0x0Fu, 0x84u };
                ec->pos = zc_emit_bytes(ec->rw, ec->pos, ec->cap, shr_chk, sizeof(shr_chk));
                size_t jz_done_imm = ec->pos;
                ec->pos = zc_emit_u32_le(ec->rw, ec->pos, ec->cap, 0u);
                static const uint8_t sq_m[] = {
                    0x4Cu, 0x89u, 0xD0u, 0x49u, 0x0Fu, 0xAFu, 0xC2u,
                    0x4Cu, 0x89u, 0xD2u, 0x49u, 0x0Fu, 0xAFu, 0xD3u,
                    0x4Cu, 0x01u, 0xDAu, 0x49u, 0x89u, 0xC2u, 0x49u, 0x89u, 0xD3u,
                    0xE9u
                };
                ec->pos = zc_emit_bytes(ec->rw, ec->pos, ec->cap, sq_m, sizeof(sq_m));
                size_t back_imm = ec->pos;
                ec->pos = zc_emit_u32_le(ec->rw, ec->pos, ec->cap, 0u);
                size_t done_pos = ec->pos;
                if (done_pos == (size_t)-1) { ec->depth -= 1u; return -4; }
                if (has_lut) zc_x64_patch_rel32(ec->rw, jmp_lut_done, done_pos);
                zc_x64_patch_rel32(ec->rw, jle_imm, done_pos);
                zc_x64_patch_rel32(ec->rw, jz_sq_imm, sq_pos);
                zc_x64_patch_rel32(ec->rw, jz_done_imm, done_pos);
                zc_x64_patch_rel32(ec->rw, back_imm, loop_top);
                zc_x64_node_to_rcx(ec, n.rhs);
                static const uint8_t fin[] = {
                    0x4Cu, 0x89u, 0xC0u,
                    0x48u, 0x0Fu, 0xAFu, 0xC1u,
                    0x4Cu, 0x01u, 0xC8u
                };
                ec->pos = zc_emit_bytes(ec->rw, ec->pos, ec->cap, fin, sizeof(fin));
                zc_x64_rax_to_node(ec, i);
                break;
            }
            case ZCVID_CAP3_OP_MEM_LOAD: {
                if (ec->farkas_fast) {
                    int bslot = zc_farkas_base_slot(ec->farkas_fast, n.region_id);
                    uint8_t ld_ins[4] = { 0x4Bu, 0x8Bu, 0x04u, (bslot == 0) ? 0xF8u : 0xF9u };
                    ec->pos = zc_emit_bytes(ec->rw, ec->pos, ec->cap, ld_ins, 4u);
                    zc_x64_rax_to_node(ec, i);
                    break;
                }
                static const uint8_t cmp_o[] = { 0x48u, 0x39u, 0xD0u, 0x0Fu, 0x83u };
                static const uint8_t ld_el[] = { 0x48u, 0x8Bu, 0x04u, 0xC2u, 0xE9u };
                static const uint8_t z_rax[] = { 0x31u, 0xC0u };
                zc_x64_node_to_rax(ec, n.lhs);
                ec->pos = zc_x64_ld_r14_idx(ec->rw, ec->pos, ec->cap, n.region_id);
                ec->pos = zc_emit_bytes(ec->rw, ec->pos, ec->cap, cmp_o, sizeof(cmp_o));
                size_t jae_imm = ec->pos;
                ec->pos = zc_emit_u32_le(ec->rw, ec->pos, ec->cap, 0u);
                ec->pos = zc_x64_ld_r13_idx(ec->rw, ec->pos, ec->cap, n.region_id);
                ec->pos = zc_emit_bytes(ec->rw, ec->pos, ec->cap, ld_el, sizeof(ld_el));
                size_t jmp_imm = ec->pos;
                ec->pos = zc_emit_u32_le(ec->rw, ec->pos, ec->cap, 0u);
                size_t oob_pos = ec->pos;
                ec->pos = zc_emit_bytes(ec->rw, ec->pos, ec->cap, z_rax, 2u);
                size_t ok_pos = ec->pos;
                if (ok_pos == (size_t)-1) { ec->depth -= 1u; return -4; }
                zc_x64_patch_rel32(ec->rw, jae_imm, oob_pos);
                zc_x64_patch_rel32(ec->rw, jmp_imm, ok_pos);
                zc_x64_rax_to_node(ec, i);
                break;
            }
            case ZCVID_CAP3_OP_MEM_STORE: {
                if (ec->farkas_fast) {
                    int bslot = zc_farkas_base_slot(ec->farkas_fast, n.region_id);
                    zc_x64_node_to_rax(ec, n.rhs);
                    uint8_t st_ins[4] = { 0x4Bu, 0x89u, 0x04u, (bslot == 0) ? 0xF8u : 0xF9u };
                    ec->pos = zc_emit_bytes(ec->rw, ec->pos, ec->cap, st_ins, 4u);
                    if (!ec->in_helper && ec->rp->is_used[i]) zc_x64_rax_to_node(ec, i);
                    break;
                }
                static const uint8_t cmp_o[] = { 0x48u, 0x39u, 0xD0u, 0x0Fu, 0x83u };
                static const uint8_t st_el[] = { 0x48u, 0x89u, 0x0Cu, 0xC2u };
                zc_x64_node_to_rax(ec, n.lhs);
                zc_x64_node_to_rcx(ec, n.rhs);
                ec->pos = zc_x64_ld_r14_idx(ec->rw, ec->pos, ec->cap, n.region_id);
                ec->pos = zc_emit_bytes(ec->rw, ec->pos, ec->cap, cmp_o, sizeof(cmp_o));
                size_t jae_imm = ec->pos;
                ec->pos = zc_emit_u32_le(ec->rw, ec->pos, ec->cap, 0u);
                ec->pos = zc_x64_ld_r13_idx(ec->rw, ec->pos, ec->cap, n.region_id);
                ec->pos = zc_emit_bytes(ec->rw, ec->pos, ec->cap, st_el, sizeof(st_el));
                size_t skip_pos = ec->pos;
                if (skip_pos == (size_t)-1) { ec->depth -= 1u; return -4; }
                zc_x64_patch_rel32(ec->rw, jae_imm, skip_pos);
                if (ec->in_helper || ec->rp->is_used[i]) {
                    static const uint8_t m[] = { 0x48u, 0x89u, 0xC8u };
                    ec->pos = zc_emit_bytes(ec->rw, ec->pos, ec->cap, m, 3u);
                    zc_x64_rax_to_node(ec, i);
                }
                break;
            }
            case ZCVID_CAP3_OP_SILICON_OP:
                if (((uint32_t)n.aux & ZCVID_CAP3_EFF_BARRIER) != 0u) {
                    static const uint8_t mf[] = { 0x0Fu, 0xAEu, 0xF0u };
                    ec->pos = zc_emit_bytes(ec->rw, ec->pos, ec->cap, mf, 3u);
                } else {
                    static const uint8_t np[] = { 0x90u };
                    ec->pos = zc_emit_bytes(ec->rw, ec->pos, ec->cap, np, 1u);
                }
                if (ec->in_helper || ec->rp->is_used[i]) {
                    if ((n.node_flags & 1u) != 0u) {
                        zc_x64_node_to_rax(ec, n.lhs);
                    } else {
                        static const uint8_t mv[] = { 0x48u, 0xB8u };
                        ec->pos = zc_emit_bytes(ec->rw, ec->pos, ec->cap, mv, 2u);
                        ec->pos = zc_emit_u64_le(ec->rw, ec->pos, ec->cap, zc_cap3_u64_from_i64(n.imm));
                    }
                    zc_x64_rax_to_node(ec, i);
                }
                break;
            case ZCVID_CAP3_OP_LAMBDA_CALL: {
                bool has_arg1 = ((n.node_flags & 1u) != 0u);
                if (!ec->in_helper && zc_x64_emit_inline_helper_reg(ec, n.aux, n.lhs, has_arg1 ? n.rhs : n.lhs, has_arg1, i)) {
                    break;
                }
                uint32_t nslots = has_arg1 ? 2u : 1u;
                if (ec->scratch_next + nslots > 32u) { ec->depth -= 1u; return -4; }
                uint32_t arg0_slot = ec->scratch_base + ec->scratch_next++;
                uint32_t arg1_slot = has_arg1 ? (ec->scratch_base + ec->scratch_next++) : UINT32_MAX;
                uint32_t prev_p0 = ec->param0_slot;
                uint32_t prev_p1 = ec->param1_slot;
                bool prev_h = ec->in_helper;
                zc_x64_node_to_rax(ec, n.lhs);
                ec->pos = zc_x64_st_slot(ec->rw, ec->pos, ec->cap, 0x85u, arg0_slot);
                if (has_arg1) {
                    zc_x64_node_to_rax(ec, n.rhs);
                    ec->pos = zc_x64_st_slot(ec->rw, ec->pos, ec->cap, 0x85u, arg1_slot);
                }
                ec->param0_slot = arg0_slot;
                ec->param1_slot = arg1_slot;
                ec->in_helper = true;
                uint32_t h_res = 0u;
                int rc = zc_x64_emit_region(ec, n.aux, &h_res);
                ec->in_helper = prev_h;
                ec->param0_slot = prev_p0;
                ec->param1_slot = prev_p1;
                ec->scratch_next -= nslots;
                if (rc != 0) { ec->depth -= 1u; return rc; }
                ec->pos = zc_x64_ld_slot(ec->rw, ec->pos, ec->cap, 0x85u, h_res);
                zc_x64_rax_to_node(ec, i);
                break;
            }
            default:
                ec->depth -= 1u;
                return -10;
        }
    }
    ec->depth -= 1u;
    if (res_slot_out) *res_slot_out = (uint32_t)rg->result_node;
    return 0;
}
#endif /* __x86_64__ || _M_X64 */

/* --------------------------------------------------------------------------
 * 6. Public Compiler Entrypoints & Native Executor
 * -------------------------------------------------------------------------- */
static inline int zc_cap3_compile_native_ex(
    const uint8_t *buf,
    size_t len,
    uint32_t granted_caps,
    uint32_t granted_silicon_effects,
    ZcDualCodeArena *arena,
    ZcCap3NativeFn *fn_out,
    ZcCap3NativeStats *stats_out
) {
    if (!arena || !arena->active || !fn_out) return -1;
    ZcvidCap3Header h;
    int rc = zcvid_capsule_v3_validate(
        buf, len, granted_caps | ZCVID_CAP3_PERM_DUALMAP_RX, granted_silicon_effects, &h
    );
    if (rc != 0) return rc;
    if ((granted_caps & ZCVID_CAP3_PERM_DUALMAP_RX) == 0u) return 7;
    if (h.mod_prime != 0u) return -2;

    ZcvidCap3Region regs[ZCVID_CAP3_MAX_REGIONS];
    for (uint16_t r = 0u; r < h.region_count; ++r) {
        zcvid_cap3_decode_region(buf, r, &regs[r]);
    }

    size_t start_off = (arena->cursor + 15u) & ~((size_t)15u);
    if (start_off >= arena->size) return -4;
    uint8_t *rw = arena->rw_base + start_off;
    size_t cap = arena->size - start_off;
    uint32_t total_slots = (uint32_t)h.node_count + 32u;

#if defined(__aarch64__)
    ZcCap3RegPlan rp;
    zc_regplan_build(buf, &h, regs, &rp, 10u, 6u);
    bool needs_stack = (rp.spilled_nodes > 0u) || rp.has_theta ||
                       (rp.has_lambda_call && !rp.all_helpers_reg_inlineable);
    bool save_theta = rp.has_theta;
    bool save_25_26 = (rp.max_pool_used > 6u);
    bool save_27_28 = (rp.max_pool_used > 8u);
    bool leaf_elided = (!needs_stack && !save_theta && !save_25_26 && !save_27_28);
    uint64_t frame_bytes = (((uint64_t)total_slots * 8u) + 15u) & ~UINT64_C(15);
    size_t pos = 0u;

    /* Dynamic callee-save shrinking: 0 prologue instructions for pure zero-spill leaf! */
    if (needs_stack) pos = zc_a64_stp_pre16(rw, pos, cap, 29u, 22u);
    if (save_theta)  pos = zc_a64_stp_pre16(rw, pos, cap, 23u, 24u);
    if (save_25_26)  pos = zc_a64_stp_pre16(rw, pos, cap, 25u, 26u);
    if (save_27_28)  pos = zc_a64_stp_pre16(rw, pos, cap, 27u, 28u);
    if (save_theta) {
        pos = zc_emit_u32_le(rw, pos, cap, zc_arm64_movz(23u, 0u, 0u));
        pos = zc_emit_u32_le(rw, pos, cap, zc_arm64_movz(24u, 0u, 0u));
    }
    if (needs_stack) {
        pos = zc_emit_u32_le(rw, pos, cap, 0x910003FDu); /* mov x29, sp */
        if (frame_bytes <= 4095u) {
            pos = zc_emit_u32_le(rw, pos, cap, 0xD10003FFu | ((uint32_t)frame_bytes << 10u));
        } else {
            pos = zc_a64_mov_imm64(rw, pos, cap, 9u, frame_bytes);
            pos = zc_emit_u32_le(rw, pos, cap, 0xCB2963FFu);
        }
        pos = zc_emit_u32_le(rw, pos, cap, 0x910003F6u); /* mov x22, sp */
    }

    ZcA64EmitCtx ec;
    memset(&ec, 0, sizeof(ec));
    ec.buf = buf; ec.h = &h; ec.regs = regs; ec.rp = &rp;
    ec.rw = rw; ec.cap = cap; ec.pos = pos;
    ec.param0_slot = UINT32_MAX;
    ec.param1_slot = UINT32_MAX;
    ec.scratch_base = (uint32_t)h.node_count;

    uint32_t res_slot = 0u, res_reg = 0u;
    rc = zc_a64_emit_region(&ec, h.entry_region, &res_slot, &res_reg);
    if (rc != 0) return rc;
    if (res_reg != 0u) ec.pos = zc_emit_u32_le(rw, ec.pos, cap, zc_arm64_mov_reg(0u, res_reg));
    if (needs_stack) ec.pos = zc_emit_u32_le(rw, ec.pos, cap, 0x910003BFu); /* mov sp, x29 */
    if (save_27_28)  ec.pos = zc_a64_ldp_post16(rw, ec.pos, cap, 27u, 28u);
    if (save_25_26)  ec.pos = zc_a64_ldp_post16(rw, ec.pos, cap, 25u, 26u);
    if (save_theta)  ec.pos = zc_a64_ldp_post16(rw, ec.pos, cap, 23u, 24u);
    if (needs_stack) ec.pos = zc_a64_ldp_post16(rw, ec.pos, cap, 29u, 22u);
    ec.pos = zc_emit_u32_le(rw, ec.pos, cap, zc_arm64_ret());
    if (ec.pos == (size_t)-1) return -4;
    for (uint32_t li = 0u; li < ec.lut_count; ++li) {
        while ((ec.pos & 15u) != 0u) {
            ec.pos = zc_emit_u32_le(rw, ec.pos, cap, 0xD503201Fu); /* nop align 16 */
        }
        size_t lut_off = ec.pos;
        ec.pos = zc_cap3_fill_affine_lut32(rw, ec.pos, cap, ec.lut_ma[li], ec.lut_mb[li]);
        if (ec.pos == (size_t)-1) return -4;
        zc_a64_patch_adr(rw, ec.lut_adr_at[li], 9u, lut_off);
    }

    zc_dual_emit_flush(arena, start_off, ec.pos);
    arena->cursor = start_off + ec.pos;
    arena->emit_count += 1u;
    if (stats_out) {
        stats_out->code_bytes = ec.pos;
        stats_out->reg_allocated_nodes = rp.reg_allocated_nodes;
        stats_out->spilled_nodes = rp.spilled_nodes;
        stats_out->farkas_hoisted_loops = ec.farkas_hoisted;
        stats_out->unroll2_loops = ec.unroll2_loops;
        stats_out->inline_reg_helpers = ec.inline_reg_helpers;
        stats_out->affine_lut_tables = ec.lut_count;
        stats_out->leaf_frame_elided = leaf_elided ? 1u : 0u;
    }
    const void *rx_entry = (const void *)(arena->rx_base + start_off);
    ZcCap3NativeFn fn = NULL;
    memcpy(&fn, &rx_entry, sizeof(fn));
    *fn_out = fn;
    return 0;

#elif defined(__x86_64__) || defined(_M_X64)
    ZcCap3RegPlan rp;
    zc_regplan_build(buf, &h, regs, &rp, 7u, 3u);
    bool needs_stack = (rp.spilled_nodes > 0u) || rp.has_theta ||
                       (rp.has_lambda_call && !rp.all_helpers_reg_inlineable);
    bool pool_uses_rbx = false, pool_uses_r13 = false, pool_uses_r14 = false, pool_uses_r15 = false;
    for (uint32_t pk = 0u; pk < rp.max_pool_used && pk < rp.x64_pool_len; ++pk) {
        if (rp.x64_pool[pk] == 3u)  pool_uses_rbx = true;
        if (rp.x64_pool[pk] == 13u) pool_uses_r13 = true;
        if (rp.x64_pool[pk] == 14u) pool_uses_r14 = true;
        if (rp.x64_pool[pk] == 15u) pool_uses_r15 = true;
    }
    bool save_rbx = needs_stack || rp.has_theta || pool_uses_rbx;
    bool save_r13 = needs_stack || rp.has_mem_ops || pool_uses_r13;
    bool save_r14 = needs_stack || rp.has_mem_ops || pool_uses_r14;
    bool save_r15 = needs_stack || rp.has_theta || pool_uses_r15;
    size_t pos = 0u;
    if (needs_stack) {
        static const uint8_t pro_full[] = {
            0x55u, 0x48u, 0x89u, 0xE5u,
            0x53u,
            0x41u, 0x54u, 0x41u, 0x55u,
            0x41u, 0x56u, 0x41u, 0x57u,
            0x48u, 0x81u, 0xECu
        };
        uint32_t frame = (((total_slots * 8u) + 15u) & ~15u) + 8u;
        pos = zc_emit_bytes(rw, pos, cap, pro_full, sizeof(pro_full));
        pos = zc_emit_u32_le(rw, pos, cap, frame);
    } else {
        /* Shrunk leaf prologue: skip rbp/sub rsp and save ONLY used callee-saved regs */
        if (save_rbx) { static const uint8_t p[] = { 0x53u }; pos = zc_emit_bytes(rw, pos, cap, p, 1u); }
        { static const uint8_t p[] = { 0x41u, 0x54u }; pos = zc_emit_bytes(rw, pos, cap, p, 2u); } /* r12 */
        if (save_r13) { static const uint8_t p[] = { 0x41u, 0x55u }; pos = zc_emit_bytes(rw, pos, cap, p, 2u); }
        if (save_r14) { static const uint8_t p[] = { 0x41u, 0x56u }; pos = zc_emit_bytes(rw, pos, cap, p, 2u); }
        if (save_r15) { static const uint8_t p[] = { 0x41u, 0x57u }; pos = zc_emit_bytes(rw, pos, cap, p, 2u); }
    }
#  if defined(_WIN32)
    { static const uint8_t a0[] = { 0x49u, 0x89u, 0xCCu }; pos = zc_emit_bytes(rw, pos, cap, a0, 3u); } /* rcx -> r12 */
    if (rp.has_mem_ops) { static const uint8_t a12[] = { 0x49u, 0x89u, 0xD5u, 0x4Du, 0x89u, 0xC6u }; pos = zc_emit_bytes(rw, pos, cap, a12, 6u); }
#  else
    { static const uint8_t a0[] = { 0x49u, 0x89u, 0xFCu }; pos = zc_emit_bytes(rw, pos, cap, a0, 3u); } /* rdi -> r12 */
    if (rp.has_mem_ops) { static const uint8_t a12[] = { 0x49u, 0x89u, 0xF5u, 0x49u, 0x89u, 0xD6u }; pos = zc_emit_bytes(rw, pos, cap, a12, 6u); }
#  endif
    if (rp.has_theta) {
        static const uint8_t z_th[] = { 0x31u, 0xDBu, 0x45u, 0x31u, 0xFFu };
        pos = zc_emit_bytes(rw, pos, cap, z_th, sizeof(z_th));
    }

    ZcX64EmitCtx ec;
    memset(&ec, 0, sizeof(ec));
    ec.buf = buf; ec.h = &h; ec.regs = regs; ec.rp = &rp;
    ec.rw = rw; ec.cap = cap; ec.pos = pos;
    ec.param0_slot = UINT32_MAX;
    ec.param1_slot = UINT32_MAX;
    ec.scratch_base = (uint32_t)h.node_count;

    uint32_t res_slot = 0u;
    rc = zc_x64_emit_region(&ec, h.entry_region, &res_slot);
    if (rc != 0) return rc;
    zc_x64_node_to_rax(&ec, (uint16_t)res_slot);
    if (needs_stack) {
        static const uint8_t epi_full[] = {
            0x48u, 0x8Du, 0x65u, 0xD8u,
            0x41u, 0x5Fu, 0x41u, 0x5Eu,
            0x41u, 0x5Du, 0x41u, 0x5Cu,
            0x5Bu, 0x5Du, 0xC3u
        };
        ec.pos = zc_emit_bytes(rw, ec.pos, cap, epi_full, sizeof(epi_full));
    } else {
        if (save_r15) { static const uint8_t p[] = { 0x41u, 0x5Fu }; ec.pos = zc_emit_bytes(rw, ec.pos, cap, p, 2u); }
        if (save_r14) { static const uint8_t p[] = { 0x41u, 0x5Eu }; ec.pos = zc_emit_bytes(rw, ec.pos, cap, p, 2u); }
        if (save_r13) { static const uint8_t p[] = { 0x41u, 0x5Du }; ec.pos = zc_emit_bytes(rw, ec.pos, cap, p, 2u); }
        { static const uint8_t p[] = { 0x41u, 0x5Cu }; ec.pos = zc_emit_bytes(rw, ec.pos, cap, p, 2u); } /* r12 */
        if (save_rbx) { static const uint8_t p[] = { 0x5Bu }; ec.pos = zc_emit_bytes(rw, ec.pos, cap, p, 1u); }
        { static const uint8_t r[] = { 0xC3u }; ec.pos = zc_emit_bytes(rw, ec.pos, cap, r, 1u); }
    }
    if (ec.pos == (size_t)-1) return -4;
    for (uint32_t li = 0u; li < ec.lut_count; ++li) {
        static const uint8_t np = 0x90u;
        while ((ec.pos & 15u) != 0u) {
            ec.pos = zc_emit_bytes(rw, ec.pos, cap, &np, 1u);
        }
        size_t lut_off = ec.pos;
        ec.pos = zc_cap3_fill_affine_lut32(rw, ec.pos, cap, ec.lut_ma[li], ec.lut_mb[li]);
        if (ec.pos == (size_t)-1) return -4;
        zc_x64_patch_rel32(rw, ec.lut_lea_imm[li], lut_off);
    }

    zc_dual_emit_flush(arena, start_off, ec.pos);
    arena->cursor = start_off + ec.pos;
    arena->emit_count += 1u;
    if (stats_out) {
        stats_out->code_bytes = ec.pos;
        stats_out->reg_allocated_nodes = rp.reg_allocated_nodes;
        stats_out->spilled_nodes = rp.spilled_nodes;
        stats_out->farkas_hoisted_loops = ec.farkas_hoisted;
        stats_out->unroll2_loops = ec.unroll2_loops;
        stats_out->inline_reg_helpers = ec.inline_reg_helpers;
        stats_out->affine_lut_tables = ec.lut_count;
        stats_out->leaf_frame_elided = needs_stack ? 0u : 1u;
    }
    const void *rx_entry = (const void *)(arena->rx_base + start_off);
    ZcCap3NativeFn fn = NULL;
    memcpy(&fn, &rx_entry, sizeof(fn));
    *fn_out = fn;
    return 0;
#else
    (void)h; (void)regs; (void)total_slots; (void)stats_out;
    return -6;
#endif
}

static inline int zc_cap3_compile_native(
    const uint8_t *buf,
    size_t len,
    uint32_t granted_caps,
    uint32_t granted_silicon_effects,
    ZcDualCodeArena *arena,
    ZcCap3NativeFn *fn_out,
    size_t *code_bytes_out
) {
    ZcCap3NativeStats st;
    memset(&st, 0, sizeof(st));
    int rc = zc_cap3_compile_native_ex(buf, len, granted_caps, granted_silicon_effects, arena, fn_out, &st);
    if (rc == 0 && code_bytes_out) *code_bytes_out = st.code_bytes;
    return rc;
}

static inline int zc_cap3_exec_native(
    ZcCap3NativeFn fn,
    const uint8_t *buf,
    size_t len,
    ZcCap3EvalCtx *ctx,
    int64_t *out
) {
    if (!fn || !buf || !ctx) return -1;
    ZcvidCap3Header h;
    int rc = zcvid_capsule_v3_validate(
        buf, len, ctx->granted_caps | ZCVID_CAP3_PERM_DUALMAP_RX, ctx->granted_silicon_effects, &h
    );
    if (rc != 0) return rc;
    if (ctx->region_count < (uint32_t)h.mem_region_count) return -13;

    bool static_excl = ((h.flags & (ZCVID_CAP3_FLAG_RUST_MIR_PROVEN |
                                    ZCVID_CAP3_FLAG_CLANG_AST_RESTRICT)) != 0u);
    for (uint32_t i = 0u; i < (uint32_t)h.mem_region_count; ++i) {
        for (uint32_t j = i + 1u; j < (uint32_t)h.mem_region_count; ++j) {
            const ZcCap3MemRegion *ri = &ctx->regions[i];
            const ZcCap3MemRegion *rj = &ctx->regions[j];
            if (!ri->writable && !rj->writable) continue;
            ZcAliasProof tier = zc_alias_check_hierarchy(
                false, ri->base, ri->len * sizeof(int64_t), rj->base, rj->len * sizeof(int64_t)
            );
            if (tier == ZC_ALIAS_MAY_ALIAS && static_excl) {
                if ((h.law_mask & ZCVID_CAP3_LAW_EXCLUSIVE) != 0u) return -17;
                tier = ZC_ALIAS_STATIC_EXCLUSIVE;
            }
            ctx->alias_tier_counts[(int)tier] += 1u;
            if (tier == ZC_ALIAS_MAY_ALIAS && (h.law_mask & ZCVID_CAP3_LAW_EXCLUSIVE) != 0u) {
                return -17;
            }
        }
    }

    int64_t *mem_ptrs[ZCVID_CAP3_MAX_MEM_REGIONS];
    size_t mem_lens[ZCVID_CAP3_MAX_MEM_REGIONS];
    memset(mem_ptrs, 0, sizeof(mem_ptrs));
    memset(mem_lens, 0, sizeof(mem_lens));
    for (uint32_t i = 0u; i < (uint32_t)h.mem_region_count; ++i) {
        mem_ptrs[i] = ctx->regions[i].base;
        mem_lens[i] = ctx->regions[i].len;
    }

    int64_t res = fn(ctx->params, mem_ptrs, mem_lens);
    if (out) *out = res;
    return 0;
}

#ifdef __cplusplus
}
#endif

#endif /* ZC_CAPSULE_V3_NATIVE_H */
