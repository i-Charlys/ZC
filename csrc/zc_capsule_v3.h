/* zc_capsule_v3.h — Sovereign Single-Calculus RVSDG v3 Runtime & Builder (ISO C11)
 *
 * Executes sealed binary `ZcCapsule v3` payloads (hierarchical lambda/gamma/theta
 * RVSDG + 64-bit RegionID memory views + #[silicon_op] effects + egraph_opt cert):
 *   1. Linear O(R + N + len) validation via Pure Lean 4.36.0 `zcvid_capsule_v3_gen.h`.
 *   2. Out-of-loop 3-tier aliasing check (0-cycle static -> 1-cycle RegionID -> 2-cycle interval)
 *      enforcing `ZCVID_CAP3_LAW_EXCLUSIVE` across RW/RO `ZcCap3MemRegion` views.
 *   3. Zero-copy direct reads/writes on persistent `ZcLivingFiber` pages (strict-aliasing
 *      safe via `memcpy`, zero signed-overflow UB, optional 1-store `ZcCardTable` marking).
 *   4. O(log N) 2x2 matrix exponentiation for `OP_LOOP_AFFINE_CLOSED` (portable, no `__int128`).
 */
#ifndef ZC_CAPSULE_V3_H
#define ZC_CAPSULE_V3_H

#include "zc_sovereign_mmu.h"
#include "zc_living_fiber.h"
#include "zcvid_capsule_v3_gen.h"
#include "zcvid_silicon_dialect_gen.h"

#ifdef __cplusplus
extern "C" {
#endif

static inline int64_t zc_cap3_i64_from_u64(uint64_t u) {
    int64_t v = 0;
    memcpy(&v, &u, sizeof(v));
    return v;
}

static inline uint64_t zc_cap3_u64_from_i64(int64_t v) {
    uint64_t u = 0u;
    memcpy(&u, &v, sizeof(u));
    return u;
}

static inline uint64_t zc_cap3_add_mod(uint64_t a, uint64_t b, uint64_t mod) {
    uint64_t x = a % mod;
    uint64_t y = b % mod;
    return (x >= mod - y) ? (x - (mod - y)) : (x + y);
}

static inline uint64_t zc_cap3_sub_mod(uint64_t a, uint64_t b, uint64_t mod) {
    uint64_t x = a % mod;
    uint64_t y = b % mod;
    return (x >= y) ? (x - y) : (mod - (y - x));
}

/* Portable overflow-free modular multiplication (no `__int128`, strict ISO C11 -Wpedantic). */
static inline uint64_t zc_cap3_mul_mod(uint64_t a, uint64_t b, uint64_t mod) {
    uint64_t res = 0u;
    uint64_t x = a % mod;
    uint64_t y = b % mod;
    while (y > 0u) {
        if ((y & 1u) != 0u) {
            res = zc_cap3_add_mod(res, x, mod);
        }
        y >>= 1u;
        if (y > 0u) {
            x = zc_cap3_add_mod(x, x, mod);
        }
    }
    return res;
}

/* O(log N) affine recurrence x_{k+1} = a * x_k + b via 2x2 matrix exponentiation. */
static inline uint64_t zc_cap3_affine_iter(
    uint64_t count,
    uint64_t x0,
    int64_t packed_ab,
    uint64_t mod
) {
    uint64_t up = zc_cap3_u64_from_i64(packed_ab);
    uint32_t ua32 = (uint32_t)(up & UINT64_C(0xFFFFFFFF));
    uint32_t ub32 = (uint32_t)(up >> 32u);
    int32_t a32 = 0, b32 = 0;
    memcpy(&a32, &ua32, sizeof(a32));
    memcpy(&b32, &ub32, sizeof(b32));

    if (mod > 0u) {
        int64_t sa = (int64_t)a32 % (int64_t)mod;
        int64_t sb = (int64_t)b32 % (int64_t)mod;
        uint64_t ua = (uint64_t)(sa < 0 ? (sa + (int64_t)mod) : sa);
        uint64_t ub = (uint64_t)(sb < 0 ? (sb + (int64_t)mod) : sb);
        uint64_t m0 = ua, m1 = ub;
        uint64_t r0 = 1u % mod, r1 = 0u;
        uint64_t e = count;
        x0 %= mod;
        while (e > 0u) {
            if ((e & 1u) != 0u) {
                uint64_t t0 = zc_cap3_mul_mod(r0, m0, mod);
                uint64_t t1 = zc_cap3_add_mod(zc_cap3_mul_mod(r0, m1, mod), r1, mod);
                r0 = t0;
                r1 = t1;
            }
            e >>= 1u;
            if (e > 0u) {
                uint64_t t0 = zc_cap3_mul_mod(m0, m0, mod);
                uint64_t t1 = zc_cap3_add_mod(zc_cap3_mul_mod(m0, m1, mod), m1, mod);
                m0 = t0;
                m1 = t1;
            }
        }
        return zc_cap3_add_mod(zc_cap3_mul_mod(r0, x0, mod), r1, mod);
    }

    uint64_t m0 = zc_cap3_u64_from_i64((int64_t)a32);
    uint64_t m1 = zc_cap3_u64_from_i64((int64_t)b32);
    uint64_t r0 = 1u, r1 = 0u;
    uint64_t e = count;
    while (e > 0u) {
        if ((e & 1u) != 0u) {
            uint64_t t0 = r0 * m0;
            uint64_t t1 = r0 * m1 + r1;
            r0 = t0;
            r1 = t1;
        }
        e >>= 1u;
        if (e > 0u) {
            uint64_t t0 = m0 * m0;
            uint64_t t1 = m0 * m1 + m1;
            m0 = t0;
            m1 = t1;
        }
    }
    return r0 * x0 + r1;
}

/* --------------------------------------------------------------------------
 * Memory Views & Evaluation Context
 * -------------------------------------------------------------------------- */
typedef struct ZcCap3MemRegion {
    int64_t     *base;
    size_t       len;
    bool         writable;
    uint32_t     region_id;
    ZcCardTable *card_table; /* optional userland 1-store dirty tracker */
} ZcCap3MemRegion;

static inline ZcCap3MemRegion zc_cap3_mem_from_living(
    ZcLivingFiber *lf,
    bool writable,
    ZcCardTable *card_table
) {
    ZcCap3MemRegion mr;
    memset(&mr, 0, sizeof(mr));
    int64_t *ptr = NULL;
    size_t len = 0u;
    if (lf && zc_living_i64_view(lf, &ptr, &len)) {
        mr.base = ptr;
        mr.len = len;
        mr.writable = writable;
        mr.region_id = zc_ptr_region_id(ptr);
        mr.card_table = card_table;
    }
    return mr;
}

typedef struct ZcCap3EvalCtx {
    int64_t         params[ZCVID_CAP3_MAX_PARAMS];
    ZcCap3MemRegion regions[ZCVID_CAP3_MAX_MEM_REGIONS];
    uint32_t        region_count;
    uint32_t        granted_caps;
    uint32_t        granted_silicon_effects;
    /* Telemetry counters */
    uint64_t        alias_tier_counts[4];
    uint64_t        silicon_ops_executed;
    uint64_t        theta_iters_executed;
    uint64_t        gamma_branches_taken;
} ZcCap3EvalCtx;

static inline void zc_cap3_ctx_init(
    ZcCap3EvalCtx *ctx,
    uint32_t granted_caps,
    uint32_t granted_silicon_effects
) {
    memset(ctx, 0, sizeof(*ctx));
    ctx->granted_caps = granted_caps;
    ctx->granted_silicon_effects = granted_silicon_effects;
}

static inline int zc_cap3_eval_region(
    const uint8_t *buf,
    const ZcvidCap3Header *h,
    const ZcvidCap3Region *regs,
    uint16_t reg_idx,
    ZcCap3EvalCtx *ctx,
    const uint64_t *cur_params,
    uint64_t *vals,
    bool has_loop_state,
    uint64_t loop_acc,
    uint64_t loop_idx,
    uint64_t *out_res
) {
    const ZcvidCap3Region *rg = &regs[reg_idx];
    uint32_t start = (uint32_t)rg->node_start;
    uint32_t end = start + (uint32_t)rg->node_count;
    uint64_t mod = h->mod_prime;

    for (uint32_t i = start; i < end; ++i) {
        ZcvidCap3Node n;
        zcvid_cap3_decode_node(buf, h, (uint16_t)i, &n);
        switch (n.op) {
            case ZCVID_CAP3_OP_PARAM:
                vals[i] = cur_params[n.lhs];
                break;
            case ZCVID_CAP3_OP_CONST_I64: {
                uint64_t u = zc_cap3_u64_from_i64(n.imm);
                vals[i] = (mod > 0u) ? (u % mod) : u;
                break;
            }
            case ZCVID_CAP3_OP_LOOP_ACC:
                if (!has_loop_state) return -11;
                vals[i] = loop_acc;
                break;
            case ZCVID_CAP3_OP_LOOP_IDX:
                if (!has_loop_state) return -11;
                vals[i] = loop_idx;
                break;
            case ZCVID_CAP3_OP_ADD:
                vals[i] = (mod > 0u) ? zc_cap3_add_mod(vals[n.lhs], vals[n.rhs], mod)
                                     : (vals[n.lhs] + vals[n.rhs]);
                break;
            case ZCVID_CAP3_OP_SUB:
                vals[i] = (mod > 0u) ? zc_cap3_sub_mod(vals[n.lhs], vals[n.rhs], mod)
                                     : (vals[n.lhs] - vals[n.rhs]);
                break;
            case ZCVID_CAP3_OP_MUL:
                vals[i] = (mod > 0u) ? zc_cap3_mul_mod(vals[n.lhs], vals[n.rhs], mod)
                                     : (vals[n.lhs] * vals[n.rhs]);
                break;
            case ZCVID_CAP3_OP_XOR:
                vals[i] = vals[n.lhs] ^ vals[n.rhs];
                break;
            case ZCVID_CAP3_OP_SHL:
                vals[i] = vals[n.lhs] << (vals[n.rhs] & 63u);
                break;
            case ZCVID_CAP3_OP_AND:
                vals[i] = vals[n.lhs] & vals[n.rhs];
                break;
            case ZCVID_CAP3_OP_OR:
                vals[i] = vals[n.lhs] | vals[n.rhs];
                break;
            case ZCVID_CAP3_OP_SHR:
                vals[i] = vals[n.lhs] >> (vals[n.rhs] & 63u);
                break;
            case ZCVID_CAP3_OP_CMP_LT:
                vals[i] = (zc_cap3_i64_from_u64(vals[n.lhs]) < zc_cap3_i64_from_u64(vals[n.rhs])) ? 1u : 0u;
                break;
            case ZCVID_CAP3_OP_CMP_LE:
                vals[i] = (zc_cap3_i64_from_u64(vals[n.lhs]) <= zc_cap3_i64_from_u64(vals[n.rhs])) ? 1u : 0u;
                break;
            case ZCVID_CAP3_OP_CMP_EQ:
                vals[i] = (vals[n.lhs] == vals[n.rhs]) ? 1u : 0u;
                break;
            case ZCVID_CAP3_OP_CMP_GT:
                vals[i] = (zc_cap3_i64_from_u64(vals[n.lhs]) > zc_cap3_i64_from_u64(vals[n.rhs])) ? 1u : 0u;
                break;
            case ZCVID_CAP3_OP_GAMMA: {
                uint16_t chosen = (vals[n.lhs] != 0u) ? n.rhs : n.aux;
                uint64_t sub_res = 0u;
                int rc = zc_cap3_eval_region(
                    buf, h, regs, chosen, ctx, cur_params, vals,
                    has_loop_state, loop_acc, loop_idx, &sub_res
                );
                if (rc != 0) return rc;
                vals[i] = sub_res;
                ctx->gamma_branches_taken += 1u;
                break;
            }
            case ZCVID_CAP3_OP_THETA: {
                uint64_t acc = vals[n.lhs];
                int64_t signed_trip = zc_cap3_i64_from_u64(vals[n.rhs]);
                uint64_t trip = (signed_trip > 0) ? (uint64_t)signed_trip : 0u;
                bool unbounded_ok = ((h->flags & ZCVID_CAP3_FLAG_UNBOUNDED_GAS) != 0u) &&
                                    ((h->req_caps & ZCVID_CAP3_PERM_UNBOUNDED_GAS) != 0u);
                if (h->step_budget > 0u && !unbounded_ok && trip > h->step_budget) {
                    return -12;
                }
                uint16_t body_reg = n.aux;
                const ZcvidCap3Region *br = &regs[body_reg];
                for (uint64_t it = 0u; it < trip; ++it) {
                    uint64_t next_acc = acc;
                    int rc = zc_cap3_eval_region(
                        buf, h, regs, body_reg, ctx, cur_params, vals,
                        true, acc, it, &next_acc
                    );
                    if (rc != 0) return rc;
                    acc = next_acc;
                    ctx->theta_iters_executed += 1u;
                    if (br->aux_node != ZCVID_CAP3_NO_AUX_NODE && vals[br->aux_node] == 0u) {
                        break;
                    }
                }
                vals[i] = acc;
                break;
            }
            case ZCVID_CAP3_OP_LOOP_AFFINE_CLOSED: {
                int64_t scnt = zc_cap3_i64_from_u64(vals[n.lhs]);
                uint64_t ucnt = (scnt > 0) ? (uint64_t)scnt : 0u;
                vals[i] = zc_cap3_affine_iter(ucnt, vals[n.rhs], n.imm, mod);
                break;
            }
            case ZCVID_CAP3_OP_MEM_LOAD: {
                if ((uint32_t)n.region_id >= ctx->region_count) return -13;
                const ZcCap3MemRegion *mr = &ctx->regions[n.region_id];
                if (!mr->base) return -13;
                int64_t sidx = zc_cap3_i64_from_u64(vals[n.lhs]);
                if (sidx < 0 || (uint64_t)sidx >= (uint64_t)mr->len) return -13;
                int64_t v = 0;
                const uint8_t *bp = (const uint8_t *)(const void *)mr->base;
                memcpy(&v, bp + ((size_t)sidx * sizeof(int64_t)), sizeof(v));
                uint64_t uv = zc_cap3_u64_from_i64(v);
                vals[i] = (mod > 0u) ? (uv % mod) : uv;
                break;
            }
            case ZCVID_CAP3_OP_MEM_STORE: {
                if ((uint32_t)n.region_id >= ctx->region_count) return -13;
                ZcCap3MemRegion *mr = &ctx->regions[n.region_id];
                if (!mr->base || !mr->writable) return -13;
                int64_t sidx = zc_cap3_i64_from_u64(vals[n.lhs]);
                if (sidx < 0 || (uint64_t)sidx >= (uint64_t)mr->len) return -13;
                int64_t v = zc_cap3_i64_from_u64(vals[n.rhs]);
                size_t byte_off = (size_t)sidx * sizeof(int64_t);
                uint8_t *bp = (uint8_t *)(void *)mr->base;
                memcpy(bp + byte_off, &v, sizeof(v));
                if (mr->card_table) {
                    zc_card_mark_dirty(mr->card_table, byte_off);
                }
                vals[i] = vals[n.rhs];
                break;
            }
            case ZCVID_CAP3_OP_SILICON_OP: {
                /* Execute faithful barrier/pure effect; unknown opaque_asm stays gated by validator. */
                if (((uint32_t)n.aux & ZCVID_CAP3_EFF_BARRIER) != 0u) {
#if defined(__GNUC__) || defined(__clang__)
                    __asm__ __volatile__("" ::: "memory");
#endif
                }
                vals[i] = ((n.node_flags & 1u) != 0u) ? vals[n.lhs] : zc_cap3_u64_from_i64(n.imm);
                ctx->silicon_ops_executed += 1u;
                break;
            }
            case ZCVID_CAP3_OP_LAMBDA_CALL: {
                uint64_t sub_params[ZCVID_CAP3_MAX_PARAMS];
                memset(sub_params, 0, sizeof(sub_params));
                sub_params[0] = vals[n.lhs];
                if ((n.node_flags & 1u) != 0u) {
                    sub_params[1] = vals[n.rhs];
                }
                uint64_t sub_res = 0u;
                int rc = zc_cap3_eval_region(
                    buf, h, regs, n.aux, ctx, sub_params, vals,
                    false, 0u, 0u, &sub_res
                );
                if (rc != 0) return rc;
                vals[i] = sub_res;
                break;
            }
            default:
                return -10;
        }
    }

    if (out_res) *out_res = vals[rg->result_node];
    return 0;
}

static inline int zc_cap3_eval(
    const uint8_t *buf,
    size_t len,
    ZcCap3EvalCtx *ctx,
    int64_t *out
) {
    if (!ctx) return -1;
    ZcvidCap3Header h;
    int rc = zcvid_capsule_v3_validate(
        buf, len, ctx->granted_caps, ctx->granted_silicon_effects, &h
    );
    if (rc != 0) return rc;
    if (ctx->region_count < (uint32_t)h.mem_region_count) return -13;

    /* Out-of-loop 3-tier aliasing check across every writable region vs all others */
    bool static_excl = ((h.flags & (ZCVID_CAP3_FLAG_RUST_MIR_PROVEN |
                                    ZCVID_CAP3_FLAG_CLANG_AST_RESTRICT)) != 0u);
    for (uint32_t i = 0u; i < (uint32_t)h.mem_region_count; ++i) {
        for (uint32_t j = i + 1u; j < (uint32_t)h.mem_region_count; ++j) {
            const ZcCap3MemRegion *ri = &ctx->regions[i];
            const ZcCap3MemRegion *rj = &ctx->regions[j];
            if (!ri->writable && !rj->writable) continue;
            size_t bi = ri->len * sizeof(int64_t);
            size_t bj = rj->len * sizeof(int64_t);
            ZcAliasProof tier = zc_alias_check_hierarchy(false, ri->base, bi, rj->base, bj);
            if (tier == ZC_ALIAS_MAY_ALIAS && static_excl) {
                /* Even if caller asserts static exclusivity, still verify hardware disjointness! */
                if ((h.law_mask & ZCVID_CAP3_LAW_EXCLUSIVE) != 0u) return -17;
                tier = ZC_ALIAS_STATIC_EXCLUSIVE;
            }
            ctx->alias_tier_counts[(int)tier] += 1u;
            if (tier == ZC_ALIAS_MAY_ALIAS && (h.law_mask & ZCVID_CAP3_LAW_EXCLUSIVE) != 0u) {
                return -17;
            }
        }
    }

    ZcvidCap3Region regs[ZCVID_CAP3_MAX_REGIONS];
    for (uint16_t r = 0u; r < h.region_count; ++r) {
        zcvid_cap3_decode_region(buf, r, &regs[r]);
    }

    uint64_t params_u64[ZCVID_CAP3_MAX_PARAMS];
    for (uint16_t p = 0u; p < ZCVID_CAP3_MAX_PARAMS; ++p) {
        uint64_t up = zc_cap3_u64_from_i64(ctx->params[p]);
        params_u64[p] = (h.mod_prime > 0u) ? (up % h.mod_prime) : up;
    }

    uint64_t vals[ZCVID_CAP3_MAX_NODES];
    memset(vals, 0, sizeof(vals));
    uint64_t res = 0u;
    rc = zc_cap3_eval_region(
        buf, &h, regs, h.entry_region, ctx, params_u64, vals,
        false, 0u, 0u, &res
    );
    if (rc != 0) return rc;
    if (out) *out = zc_cap3_i64_from_u64(res);
    return 0;
}

static inline bool zc_cap3_extract_link_section(
    const uint8_t *buf,
    size_t len,
    const ZcvidCap3Header *h,
    char *out_buf,
    size_t out_cap
) {
    if (!buf || !h || !out_buf || out_cap == 0u) return false;
    if (h->link_section_len == 0u) {
        out_buf[0] = '\0';
        return true;
    }
    size_t pool_off = zcvid_cap3_data_pool_offset(h);
    size_t soff = pool_off + (size_t)h->link_section_off;
    size_t slen = (size_t)h->link_section_len;
    if (soff + slen > len || slen + 1u > out_cap) return false;
    memcpy(out_buf, buf + soff, slen);
    out_buf[slen] = '\0';
    return true;
}

/* --------------------------------------------------------------------------
 * Pure C11 RVSDG v3 Builder (used by C11 tests & native tools)
 * -------------------------------------------------------------------------- */
typedef struct ZcCap3Builder {
    uint8_t         buf[ZCVID_CAP3_HDR_BYTES
                        + (size_t)ZCVID_CAP3_MAX_REGIONS * ZCVID_CAP3_REGION_BYTES
                        + (size_t)ZCVID_CAP3_MAX_NODES * ZCVID_CAP3_NODE_BYTES
                        + (size_t)ZCVID_CAP3_MAX_DATA_POOL];
    ZcvidCap3Region regs[ZCVID_CAP3_MAX_REGIONS];
    ZcvidCap3Node   nodes[ZCVID_CAP3_MAX_NODES];
    uint8_t         data_pool[ZCVID_CAP3_MAX_DATA_POOL];
    uint16_t        region_count;
    uint16_t        node_count;
    uint16_t        param_count;
    uint16_t        mem_region_count;
    uint32_t        law_mask;
    uint32_t        req_caps;
    uint32_t        silicon_effect_mask;
    uint32_t        aara_budget_bytes;
    uint64_t        mod_prime;
    uint64_t        step_budget;
    uint32_t        data_pool_bytes;
    uint32_t        flags;
    uint64_t        egraph_cert_hash;
    uint32_t        link_section_off;
    uint32_t        link_section_len;
} ZcCap3Builder;

static inline void zc_cap3_builder_init(
    ZcCap3Builder *b,
    uint16_t param_count,
    uint16_t mem_region_count,
    uint32_t law_mask,
    uint32_t req_caps,
    uint32_t silicon_effect_mask,
    uint64_t mod_prime,
    uint64_t step_budget
) {
    memset(b, 0, sizeof(*b));
    b->param_count = param_count;
    b->mem_region_count = mem_region_count;
    b->law_mask = law_mask;
    b->req_caps = req_caps;
    b->silicon_effect_mask = silicon_effect_mask;
    b->aara_budget_bytes = 256u;
    b->mod_prime = mod_prime;
    b->step_budget = step_budget;
}

static inline uint16_t zc_cap3_begin_region(
    ZcCap3Builder *b,
    uint8_t kind,
    uint8_t parent_region,
    uint16_t mem_rw_mask,
    uint16_t mem_ro_mask,
    uint16_t rank_witness
) {
    if (b->region_count >= ZCVID_CAP3_MAX_REGIONS) return UINT16_MAX;
    uint16_t ridx = b->region_count++;
    ZcvidCap3Region *rg = &b->regs[ridx];
    rg->kind = kind;
    rg->parent_region = parent_region;
    rg->node_start = b->node_count;
    rg->node_count = 0u;
    rg->result_node = b->node_count;
    rg->aux_node = ZCVID_CAP3_NO_AUX_NODE;
    rg->mem_rw_mask = mem_rw_mask;
    rg->mem_ro_mask = mem_ro_mask;
    rg->rank_witness = rank_witness;
    return ridx;
}

static inline uint16_t zc_cap3_add_node(
    ZcCap3Builder *b,
    uint16_t owner_region,
    uint8_t op,
    uint8_t region_id,
    uint16_t lhs,
    uint16_t rhs,
    uint16_t aux,
    int64_t imm,
    uint32_t node_flags
) {
    if (b->node_count >= ZCVID_CAP3_MAX_NODES || owner_region >= b->region_count) return UINT16_MAX;
    uint16_t idx = b->node_count++;
    ZcvidCap3Node *nd = &b->nodes[idx];
    nd->op = op;
    nd->region_id = region_id;
    nd->lhs = lhs;
    nd->rhs = rhs;
    nd->aux = aux;
    nd->imm = imm;
    nd->owner_region = (uint32_t)owner_region;
    nd->node_flags = node_flags;
    b->regs[owner_region].node_count += 1u;
    return idx;
}

static inline void zc_cap3_end_region(
    ZcCap3Builder *b,
    uint16_t reg_idx,
    uint16_t result_node,
    uint16_t aux_node
) {
    if (reg_idx >= b->region_count) return;
    b->regs[reg_idx].result_node = result_node;
    b->regs[reg_idx].aux_node = aux_node;
}

static inline bool zc_cap3_set_link_section(ZcCap3Builder *b, const char *sec_name) {
    size_t slen = sec_name ? strlen(sec_name) : 0u;
    if (slen == 0u) return true;
    if (slen > (size_t)(ZCVID_CAP3_MAX_DATA_POOL - b->data_pool_bytes)) return false;
    uint32_t off = b->data_pool_bytes;
    memcpy(b->data_pool + off, sec_name, slen);
    b->data_pool_bytes += (uint32_t)slen;
    b->link_section_off = off;
    b->link_section_len = (uint32_t)slen;
    return true;
}

static inline size_t zc_cap3_finalize(ZcCap3Builder *b, uint16_t entry_region) {
    /* Compact nodes per region in region order 0..region_count-1 and remap node refs
     * so callers can add parent nodes before/after creating child RVSDG regions. */
    uint16_t old_to_new[ZCVID_CAP3_MAX_NODES];
    ZcvidCap3Region out_regs[ZCVID_CAP3_MAX_REGIONS];
    ZcvidCap3Node   out_nodes[ZCVID_CAP3_MAX_NODES];
    memset(old_to_new, 0, sizeof(old_to_new));
    uint16_t cursor = 0u;
    for (uint16_t r = 0u; r < b->region_count; ++r) {
        out_regs[r] = b->regs[r];
        out_regs[r].node_start = cursor;
        uint16_t cnt = 0u;
        for (uint16_t i = 0u; i < b->node_count; ++i) {
            if (b->nodes[i].owner_region == (uint32_t)r) {
                old_to_new[i] = cursor;
                out_nodes[cursor++] = b->nodes[i];
                cnt += 1u;
            }
        }
        out_regs[r].node_count = cnt;
    }
    for (uint16_t r = 0u; r < b->region_count; ++r) {
        if (out_regs[r].result_node < b->node_count) {
            out_regs[r].result_node = old_to_new[out_regs[r].result_node];
        }
        if (out_regs[r].aux_node != ZCVID_CAP3_NO_AUX_NODE &&
            out_regs[r].aux_node < b->node_count) {
            out_regs[r].aux_node = old_to_new[out_regs[r].aux_node];
        }
    }
    for (uint16_t i = 0u; i < cursor; ++i) {
        ZcvidCap3Node *nd = &out_nodes[i];
        switch (nd->op) {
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
            case ZCVID_CAP3_OP_THETA:
            case ZCVID_CAP3_OP_LOOP_AFFINE_CLOSED:
            case ZCVID_CAP3_OP_MEM_STORE:
                if (nd->lhs < b->node_count) nd->lhs = old_to_new[nd->lhs];
                if (nd->rhs < b->node_count) nd->rhs = old_to_new[nd->rhs];
                break;
            case ZCVID_CAP3_OP_GAMMA:
            case ZCVID_CAP3_OP_MEM_LOAD:
                if (nd->lhs < b->node_count) nd->lhs = old_to_new[nd->lhs];
                break;
            case ZCVID_CAP3_OP_LAMBDA_CALL:
                if (nd->lhs < b->node_count) nd->lhs = old_to_new[nd->lhs];
                if ((nd->node_flags & 1u) != 0u && nd->rhs < b->node_count) {
                    nd->rhs = old_to_new[nd->rhs];
                }
                break;
            case ZCVID_CAP3_OP_SILICON_OP:
                if ((nd->node_flags & 1u) != 0u && nd->lhs < b->node_count) {
                    nd->lhs = old_to_new[nd->lhs];
                }
                break;
            default:
                break;
        }
    }

    size_t regs_off = ZCVID_CAP3_HDR_BYTES;
    size_t nodes_off = regs_off + ((size_t)b->region_count * ZCVID_CAP3_REGION_BYTES);
    size_t pool_off = nodes_off + ((size_t)cursor * ZCVID_CAP3_NODE_BYTES);
    size_t total = pool_off + (size_t)b->data_pool_bytes;

    memset(b->buf, 0, total);
    zcvid_cap3_wr_u32(b->buf + 0u,  ZCVID_CAP3_MAGIC);
    zcvid_cap3_wr_u16(b->buf + 4u,  ZCVID_CAP3_VERSION);
    zcvid_cap3_wr_u16(b->buf + 6u,  b->region_count);
    zcvid_cap3_wr_u16(b->buf + 8u,  cursor);
    zcvid_cap3_wr_u16(b->buf + 10u, entry_region);
    zcvid_cap3_wr_u16(b->buf + 12u, b->param_count);
    zcvid_cap3_wr_u16(b->buf + 14u, b->mem_region_count);
    zcvid_cap3_wr_u32(b->buf + 16u, b->law_mask);
    zcvid_cap3_wr_u32(b->buf + 20u, b->req_caps);
    zcvid_cap3_wr_u32(b->buf + 24u, b->silicon_effect_mask);
    zcvid_cap3_wr_u32(b->buf + 28u, b->aara_budget_bytes);
    zcvid_cap3_wr_u64(b->buf + 32u, b->mod_prime);
    zcvid_cap3_wr_u64(b->buf + 40u, b->step_budget);
    zcvid_cap3_wr_u32(b->buf + 48u, b->data_pool_bytes);
    zcvid_cap3_wr_u32(b->buf + 52u, b->flags);
    zcvid_cap3_wr_u64(b->buf + 56u, b->egraph_cert_hash);
    zcvid_cap3_wr_u64(b->buf + 64u, 0u);
    zcvid_cap3_wr_u32(b->buf + 72u, b->link_section_off);
    zcvid_cap3_wr_u32(b->buf + 76u, b->link_section_len);

    for (uint16_t r = 0u; r < b->region_count; ++r) {
        uint8_t *p = b->buf + regs_off + ((size_t)r * ZCVID_CAP3_REGION_BYTES);
        const ZcvidCap3Region *rg = &out_regs[r];
        p[0] = rg->kind;
        p[1] = rg->parent_region;
        zcvid_cap3_wr_u16(p + 2u,  rg->node_start);
        zcvid_cap3_wr_u16(p + 4u,  rg->node_count);
        zcvid_cap3_wr_u16(p + 6u,  rg->result_node);
        zcvid_cap3_wr_u16(p + 8u,  rg->aux_node);
        zcvid_cap3_wr_u16(p + 10u, rg->mem_rw_mask);
        zcvid_cap3_wr_u16(p + 12u, rg->mem_ro_mask);
        zcvid_cap3_wr_u16(p + 14u, rg->rank_witness);
    }

    for (uint16_t i = 0u; i < cursor; ++i) {
        uint8_t *p = b->buf + nodes_off + ((size_t)i * ZCVID_CAP3_NODE_BYTES);
        const ZcvidCap3Node *nd = &out_nodes[i];
        p[0] = nd->op;
        p[1] = nd->region_id;
        zcvid_cap3_wr_u16(p + 2u,  nd->lhs);
        zcvid_cap3_wr_u16(p + 4u,  nd->rhs);
        zcvid_cap3_wr_u16(p + 6u,  nd->aux);
        zcvid_cap3_wr_i64(p + 8u,  nd->imm);
        zcvid_cap3_wr_u32(p + 16u, nd->owner_region);
        zcvid_cap3_wr_u32(p + 20u, nd->node_flags);
    }

    if (b->data_pool_bytes > 0u) {
        memcpy(b->buf + pool_off, b->data_pool, b->data_pool_bytes);
    }

    uint64_t seal = zcvid_cap3_fnv1a64(b->buf, total);
    zcvid_cap3_wr_u64(b->buf + ZCVID_CAP3_SEAL_OFF, seal);
    return total;
}

#ifdef __cplusplus
}
#endif

#endif /* ZC_CAPSULE_V3_H */
