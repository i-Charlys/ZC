/* zc_capsule.h — Pillar 2 of the 0.01% Sovereign Stack (ISO C11, v2)
 *
 * Self-Certifying Binary Dynamic Code Capsules (`ZcCapsule` v2):
 *   - Validated in ONE linear O(n) zero-allocation pass by the Pure Lean 4.36.0
 *     generated header `zcvid_capsule_validator_gen.h`.
 *   - Native Dual-Map RW -> RX emitters for BOTH AArch64 and x86-64 (SysV & Win64)!
 *   - Full O(1)/O(log N) certified loop opcodes (`LOOP_SUM`, `LOOP_AFFINE`,
 *     `LOOP_POLY_SUM` Faulhaber deg 0..2), zero-copy `STR_CONST` trailing data pool,
 *     O(log N) `STR_REPEAT`, and `OBJ_GET_FIELD` over `ZcDynArena` SoA Shape columns.
 */
#ifndef ZC_CAPSULE_H
#define ZC_CAPSULE_H

#include "zc_sovereign_mmu.h"
#include "zcvid_capsule_validator_gen.h"
#include "zc_fiber_dyn.h"

#ifdef __cplusplus
extern "C" {
#endif

typedef int64_t (*ZcCapsuleNativeFn)(int64_t x, int64_t y);

typedef struct ZcCapsuleBuilder {
    uint8_t  buf[ZCVID_CAPSULE_HDR_BYTES
                 + (size_t)ZCVID_CAPSULE_MAX_NODES * ZCVID_CAPSULE_NODE_BYTES
                 + (size_t)ZCVID_CAPSULE_MAX_DATA_POOL];
    uint8_t  data_pool[ZCVID_CAPSULE_MAX_DATA_POOL];
    uint16_t node_count;
    uint32_t data_pool_bytes;
    uint32_t law_mask;
    uint32_t req_caps;
    uint32_t aara_budget_bytes;
    uint64_t mod_prime;
    uint64_t step_budget;
} ZcCapsuleBuilder;

static inline void zc_capsule_builder_init(
    ZcCapsuleBuilder *b,
    uint32_t law_mask,
    uint32_t req_caps,
    uint64_t mod_prime
) {
    memset(b, 0, sizeof(*b));
    b->law_mask = law_mask;
    b->req_caps = req_caps;
    b->aara_budget_bytes = 256u;
    b->mod_prime = mod_prime;
    b->step_budget = 64u;
}

static inline uint16_t zc_capsule_add_node(
    ZcCapsuleBuilder *b,
    uint8_t op,
    uint16_t lhs,
    uint16_t rhs,
    int64_t imm
) {
    if (b->node_count >= ZCVID_CAPSULE_MAX_NODES) return UINT16_MAX;
    uint16_t idx = b->node_count++;
    uint8_t *p = b->buf + ZCVID_CAPSULE_HDR_BYTES + ((size_t)idx * ZCVID_CAPSULE_NODE_BYTES);
    p[0] = op;
    p[1] = 0u;
    zcvid_cap_wr_u16(p + 2u, lhs);
    zcvid_cap_wr_u16(p + 4u, rhs);
    zcvid_cap_wr_u16(p + 6u, 0u);
    zcvid_cap_wr_i64(p + 8u, imm);
    return idx;
}

static inline bool zc_capsule_add_data(
    ZcCapsuleBuilder *b,
    const uint8_t *bytes,
    uint32_t len,
    uint16_t *off_out
) {
    if (len > ZCVID_CAPSULE_MAX_DATA_POOL - b->data_pool_bytes) return false;
    uint32_t off = b->data_pool_bytes;
    if (len > 0u && bytes != NULL) {
        memcpy(b->data_pool + off, bytes, len);
    }
    b->data_pool_bytes += len;
    if (off_out) *off_out = (uint16_t)off;
    return true;
}

static inline size_t zc_capsule_finalize(ZcCapsuleBuilder *b, uint16_t root_idx) {
    size_t nodes_end = ZCVID_CAPSULE_HDR_BYTES + ((size_t)b->node_count * ZCVID_CAPSULE_NODE_BYTES);
    size_t total = nodes_end + (size_t)b->data_pool_bytes;
    if (b->data_pool_bytes > 0u) {
        memcpy(b->buf + nodes_end, b->data_pool, b->data_pool_bytes);
    }
    zcvid_cap_wr_u32(b->buf + 0u,  ZCVID_CAPSULE_MAGIC);
    zcvid_cap_wr_u16(b->buf + 4u,  ZCVID_CAPSULE_VERSION);
    zcvid_cap_wr_u16(b->buf + 6u,  b->node_count);
    zcvid_cap_wr_u16(b->buf + 8u,  root_idx);
    zcvid_cap_wr_u16(b->buf + 10u, 0u);
    zcvid_cap_wr_u32(b->buf + 12u, b->law_mask);
    zcvid_cap_wr_u32(b->buf + 16u, b->req_caps);
    zcvid_cap_wr_u32(b->buf + 20u, b->aara_budget_bytes);
    zcvid_cap_wr_u64(b->buf + 24u, b->mod_prime);
    zcvid_cap_wr_u64(b->buf + 32u, b->step_budget);
    zcvid_cap_wr_u32(b->buf + 40u, b->data_pool_bytes);
    zcvid_cap_wr_u32(b->buf + 44u, 0u);
    zcvid_cap_wr_u64(b->buf + 48u, 0u);
    zcvid_cap_wr_u64(b->buf + 56u, 0u);
    uint64_t seal = zcvid_capsule_fnv1a64(b->buf, total);
    zcvid_cap_wr_u64(b->buf + ZCVID_CAPSULE_SEAL_OFF, seal);
    return total;
}

static inline int64_t zc_cap_i64_from_u64(uint64_t u) {
    int64_t v = 0;
    memcpy(&v, &u, sizeof(v));
    return v;
}

static inline uint64_t zc_cap_u64_from_i64(int64_t v) {
    uint64_t u = 0u;
    memcpy(&u, &v, sizeof(u));
    return u;
}

static inline uint64_t zc_cap_pow_u64(uint64_t base, uint64_t exp, uint64_t mod_prime) {
    if (mod_prime > 0u) {
        uint64_t acc = 1u % mod_prime;
        uint64_t b = base % mod_prime;
        uint64_t e = exp;
        while (e > 0u) {
            if ((e & 1u) != 0u) acc = zc_dyn_mul_mod(acc, b, mod_prime);
            e >>= 1u;
            if (e > 0u) b = zc_dyn_mul_mod(b, b, mod_prime);
        }
        return acc;
    }
    uint64_t acc = 1u, b = base, e = exp;
    while (e > 0u) {
        if ((e & 1u) != 0u) acc *= b;
        e >>= 1u;
        if (e > 0u) b *= b;
    }
    return acc;
}

/* O(log N) affine recurrence x_{k+1} = a * x_k + b via 2x2 matrix exponentiation */
static inline uint64_t zc_cap_affine_iter(uint64_t count, uint64_t x0, int64_t packed_ab, uint64_t mod) {
    uint64_t up = zc_cap_u64_from_i64(packed_ab);
    int32_t a32 = 0, b32 = 0;
    uint32_t ua32 = (uint32_t)(up & UINT64_C(0xFFFFFFFF));
    uint32_t ub32 = (uint32_t)(up >> 32u);
    memcpy(&a32, &ua32, sizeof(a32));
    memcpy(&b32, &ub32, sizeof(b32));
    uint64_t ua = 0u, ub = 0u;
    if (mod > 0u) {
        int64_t sa = (int64_t)a32 % (int64_t)mod;
        int64_t sb = (int64_t)b32 % (int64_t)mod;
        ua = (uint64_t)(sa < 0 ? (sa + (int64_t)mod) : sa);
        ub = (uint64_t)(sb < 0 ? (sb + (int64_t)mod) : sb);
        x0 %= mod;
        uint64_t m[4] = { ua, ub, 0u, 1u % mod };
        uint64_t r[4] = { 1u % mod, 0u, 0u, 1u % mod };
        uint64_t e = count;
        while (e > 0u) {
            if ((e & 1u) != 0u) {
                uint64_t t0 = zc_dyn_mul_mod(r[0], m[0], mod);
                uint64_t t1 = zc_dyn_add_mod(zc_dyn_mul_mod(r[0], m[1], mod), r[1], mod);
                r[0] = t0; r[1] = t1;
            }
            e >>= 1u;
            if (e > 0u) {
                uint64_t t0 = zc_dyn_mul_mod(m[0], m[0], mod);
                uint64_t t1 = zc_dyn_add_mod(zc_dyn_mul_mod(m[0], m[1], mod), m[1], mod);
                m[0] = t0; m[1] = t1;
            }
        }
        return zc_dyn_add_mod(zc_dyn_mul_mod(r[0], x0, mod), r[1], mod);
    }
    ua = zc_cap_u64_from_i64((int64_t)a32);
    ub = zc_cap_u64_from_i64((int64_t)b32);
    uint64_t m0 = ua, m1 = ub, r0 = 1u, r1 = 0u, e = count;
    while (e > 0u) {
        if ((e & 1u) != 0u) {
            uint64_t t0 = r0 * m0;
            uint64_t t1 = r0 * m1 + r1;
            r0 = t0; r1 = t1;
        }
        e >>= 1u;
        if (e > 0u) {
            uint64_t t0 = m0 * m0;
            uint64_t t1 = m0 * m1 + m1;
            m0 = t0; m1 = t1;
        }
    }
    return r0 * x0 + r1;
}

/* O(1) exact Faulhaber sums sum_{i=0}^{n-1} i^deg for deg in {0, 1, 2} */
static inline uint64_t zc_cap_faulhaber_sum(uint64_t n, int64_t deg, uint64_t coeff, uint64_t mod) {
    if (n == 0u) return 0u;
    uint64_t s = 0u;
    if (deg == 0) {
        s = n;
    } else if (deg == 1) {
        uint64_t a = n, b = n - 1u;
        if ((a & 1u) == 0u) a >>= 1u; else b >>= 1u;
        s = (mod > 0u) ? zc_dyn_mul_mod(a, b, mod) : (a * b);
    } else { /* deg == 2: n*(n-1)*(2n-1)/6 */
        uint64_t a = n, b = n - 1u, c = 2u * n - 1u;
        if ((a % 2u) == 0u) a /= 2u; else b /= 2u;
        if ((a % 3u) == 0u) a /= 3u;
        else if ((b % 3u) == 0u) b /= 3u;
        else c /= 3u;
        if (mod > 0u) {
            s = zc_dyn_mul_mod(zc_dyn_mul_mod(a, b, mod), c, mod);
        } else {
            s = a * b * c;
        }
    }
    return (mod > 0u) ? zc_dyn_mul_mod(s, coeff, mod) : (s * coeff);
}

/* Path B/D: Full Dynamic Capsule Evaluator (supports loops, strings, Shape SoA) */
static inline int zc_capsule_eval_dyn(
    const uint8_t *buf,
    size_t len,
    uint32_t granted_caps,
    ZcDynArena *arena,
    int64_t x,
    int64_t y,
    ZcDynVal *out_val
) {
    ZcvidCapsuleHeader h;
    int rc = zcvid_capsule_validate(buf, len, granted_caps, &h);
    if (rc != 0) return rc;

    uint64_t vals[ZCVID_CAPSULE_MAX_NODES];
    ZcDynVal dvals[ZCVID_CAPSULE_MAX_NODES];
    uint8_t  is_dyn[ZCVID_CAPSULE_MAX_NODES];
    memset(vals, 0, sizeof(vals));
    memset(is_dyn, 0, sizeof(is_dyn));

    uint64_t mod = h.mod_prime;
    uint64_t ux = (mod > 0u) ? (zc_cap_u64_from_i64(x) % mod) : zc_cap_u64_from_i64(x);
    uint64_t uy = (mod > 0u) ? (zc_cap_u64_from_i64(y) % mod) : zc_cap_u64_from_i64(y);
    size_t pool_off = zcvid_capsule_data_pool_offset(&h);

    for (uint16_t i = 0u; i < h.node_count; ++i) {
        ZcvidCapsuleNode n;
        zcvid_cap_decode_node(buf, i, &n);
        switch (n.op) {
            case ZCVID_CAP_OP_ARG_X: vals[i] = ux; break;
            case ZCVID_CAP_OP_ARG_Y: vals[i] = uy; break;
            case ZCVID_CAP_OP_CONST_I64: {
                uint64_t uimm = zc_cap_u64_from_i64(n.imm);
                vals[i] = (mod > 0u) ? (uimm % mod) : uimm;
                break;
            }
            case ZCVID_CAP_OP_ADD:
                vals[i] = (mod > 0u) ? zc_dyn_add_mod(vals[n.lhs], vals[n.rhs], mod)
                                     : (vals[n.lhs] + vals[n.rhs]);
                break;
            case ZCVID_CAP_OP_SUB:
                if (mod > 0u) {
                    uint64_t a = vals[n.lhs] % mod, b = vals[n.rhs] % mod;
                    vals[i] = (a >= b) ? (a - b) : (mod - (b - a));
                } else {
                    vals[i] = vals[n.lhs] - vals[n.rhs];
                }
                break;
            case ZCVID_CAP_OP_MUL:
                vals[i] = (mod > 0u) ? zc_dyn_mul_mod(vals[n.lhs], vals[n.rhs], mod)
                                     : (vals[n.lhs] * vals[n.rhs]);
                break;
            case ZCVID_CAP_OP_POW_CONST:
                vals[i] = zc_cap_pow_u64(vals[n.lhs], zc_cap_u64_from_i64(n.imm), mod);
                break;
            case ZCVID_CAP_OP_REPEAT_MUL:
                vals[i] = zc_cap_pow_u64(vals[n.lhs], vals[n.rhs], mod);
                break;
            case ZCVID_CAP_OP_LOOP_SUM: {
                uint64_t uinit = zc_cap_u64_from_i64(n.imm);
                uint64_t prod = (mod > 0u) ? zc_dyn_mul_mod(vals[n.lhs], vals[n.rhs], mod)
                                           : (vals[n.lhs] * vals[n.rhs]);
                vals[i] = (mod > 0u) ? zc_dyn_add_mod(uinit, prod, mod) : (uinit + prod);
                break;
            }
            case ZCVID_CAP_OP_LOOP_AFFINE:
                vals[i] = zc_cap_affine_iter(vals[n.lhs], vals[n.rhs], n.imm, mod);
                break;
            case ZCVID_CAP_OP_LOOP_POLY_SUM:
                vals[i] = zc_cap_faulhaber_sum(vals[n.lhs], n.imm, vals[n.rhs], mod);
                break;
            case ZCVID_CAP_OP_STR_CONST: {
                if (!arena) return -7;
                const char *sp = (const char *)(buf + pool_off + (size_t)n.lhs);
                dvals[i] = zc_dyn_arena_new_str(arena, sp, (size_t)n.rhs);
                if (zc_dyn_is_err(dvals[i])) return -7;
                is_dyn[i] = 1u;
                break;
            }
            case ZCVID_CAP_OP_STR_REPEAT: {
                if (!arena || !is_dyn[n.lhs]) return -7;
                dvals[i] = zc_dyn_arena_repeat_mul(arena, dvals[n.lhs], vals[n.rhs]);
                if (zc_dyn_is_err(dvals[i])) return -7;
                is_dyn[i] = 1u;
                break;
            }
            case ZCVID_CAP_OP_OBJ_GET_FIELD: {
                if (!arena) return -7;
                double fv = 0.0;
                if (!zc_dyn_arena_get_shape_field(arena, (uint32_t)n.lhs, (uint32_t)n.rhs, &fv)) return -8;
                vals[i] = zc_cap_u64_from_i64((int64_t)fv);
                break;
            }
            default:
                return 8;
        }
    }
    if (out_val) {
        if (is_dyn[h.root_idx]) {
            *out_val = dvals[h.root_idx];
        } else {
            *out_val = zc_dyn_from_i64(zc_cap_i64_from_u64(vals[h.root_idx]));
        }
    }
    return 0;
}

static inline int zc_capsule_eval_scalar(
    const uint8_t *buf,
    size_t len,
    uint32_t granted_caps,
    int64_t x,
    int64_t y,
    int64_t *out
) {
    ZcvidCapsuleHeader h;
    int rc = zcvid_capsule_validate(buf, len, granted_caps, &h);
    if (rc != 0) return rc;

    uint64_t vals[ZCVID_CAPSULE_MAX_NODES];
    uint64_t mod = h.mod_prime;
    uint64_t ux = (mod > 0u) ? (zc_cap_u64_from_i64(x) % mod) : zc_cap_u64_from_i64(x);
    uint64_t uy = (mod > 0u) ? (zc_cap_u64_from_i64(y) % mod) : zc_cap_u64_from_i64(y);

    for (uint16_t i = 0u; i < h.node_count; ++i) {
        ZcvidCapsuleNode n;
        zcvid_cap_decode_node(buf, i, &n);
        switch (n.op) {
            case ZCVID_CAP_OP_ARG_X: vals[i] = ux; break;
            case ZCVID_CAP_OP_ARG_Y: vals[i] = uy; break;
            case ZCVID_CAP_OP_CONST_I64: {
                uint64_t uimm = zc_cap_u64_from_i64(n.imm);
                vals[i] = (mod > 0u) ? (uimm % mod) : uimm;
                break;
            }
            case ZCVID_CAP_OP_ADD:
                vals[i] = (mod > 0u) ? zc_dyn_add_mod(vals[n.lhs], vals[n.rhs], mod)
                                     : (vals[n.lhs] + vals[n.rhs]);
                break;
            case ZCVID_CAP_OP_SUB:
                if (mod > 0u) {
                    uint64_t a = vals[n.lhs] % mod, b = vals[n.rhs] % mod;
                    vals[i] = (a >= b) ? (a - b) : (mod - (b - a));
                } else {
                    vals[i] = vals[n.lhs] - vals[n.rhs];
                }
                break;
            case ZCVID_CAP_OP_MUL:
                vals[i] = (mod > 0u) ? zc_dyn_mul_mod(vals[n.lhs], vals[n.rhs], mod)
                                     : (vals[n.lhs] * vals[n.rhs]);
                break;
            case ZCVID_CAP_OP_POW_CONST:
                vals[i] = zc_cap_pow_u64(vals[n.lhs], zc_cap_u64_from_i64(n.imm), mod);
                break;
            case ZCVID_CAP_OP_REPEAT_MUL:
                vals[i] = zc_cap_pow_u64(vals[n.lhs], vals[n.rhs], mod);
                break;
            case ZCVID_CAP_OP_LOOP_SUM: {
                uint64_t uinit = zc_cap_u64_from_i64(n.imm);
                uint64_t prod = (mod > 0u) ? zc_dyn_mul_mod(vals[n.lhs], vals[n.rhs], mod)
                                           : (vals[n.lhs] * vals[n.rhs]);
                vals[i] = (mod > 0u) ? zc_dyn_add_mod(uinit, prod, mod) : (uinit + prod);
                break;
            }
            case ZCVID_CAP_OP_LOOP_AFFINE:
                vals[i] = zc_cap_affine_iter(vals[n.lhs], vals[n.rhs], n.imm, mod);
                break;
            case ZCVID_CAP_OP_LOOP_POLY_SUM:
                vals[i] = zc_cap_faulhaber_sum(vals[n.lhs], n.imm, vals[n.rhs], mod);
                break;
            default:
                return 8;
        }
    }
    if (out) *out = zc_cap_i64_from_u64(vals[h.root_idx]);
    return 0;
}

/* Path A: Emit real native machine code into Dual-Mapped RW->RX arena (AArch64 + x86-64!) */
static inline int zc_capsule_compile_native(
    const uint8_t *buf,
    size_t len,
    uint32_t granted_caps,
    ZcDualCodeArena *arena,
    ZcCapsuleNativeFn *fn_out
) {
    if (!arena || !arena->active || !fn_out) return -1;
    ZcvidCapsuleHeader h;
    int rc = zcvid_capsule_validate(buf, len, granted_caps | ZCVID_CAP_PERM_DUALMAP_RX, &h);
    if (rc != 0) return rc;
    if ((granted_caps & ZCVID_CAP_PERM_DUALMAP_RX) == 0u) return 7;
    if (h.mod_prime != 0u) return -2;

#if defined(__aarch64__)
    if (h.node_count > 14u) return -3;
    size_t start_off = (arena->cursor + 15u) & ~((size_t)15u);
    if (start_off >= arena->size) return -4;
    uint8_t *rw = arena->rw_base + start_off;
    size_t cap = arena->size - start_off;
    size_t pos = 0u;

    for (uint16_t i = 0u; i < h.node_count; ++i) {
        ZcvidCapsuleNode n;
        zcvid_cap_decode_node(buf, i, &n);
        uint32_t rd = 2u + (uint32_t)i;
        switch (n.op) {
            case ZCVID_CAP_OP_ARG_X:
                pos = zc_arm64_emit_u32(rw, pos, cap, zc_arm64_mov_reg(rd, 0u));
                break;
            case ZCVID_CAP_OP_ARG_Y:
                pos = zc_arm64_emit_u32(rw, pos, cap, zc_arm64_mov_reg(rd, 1u));
                break;
            case ZCVID_CAP_OP_CONST_I64: {
                uint64_t u = zc_cap_u64_from_i64(n.imm);
                pos = zc_arm64_emit_u32(rw, pos, cap, zc_arm64_movz(rd, (uint16_t)(u & 0xFFFFu), 0u));
                if (pos == (size_t)-1) return -4;
                if (((u >> 16u) & 0xFFFFu) != 0u) {
                    pos = zc_arm64_emit_u32(rw, pos, cap, zc_arm64_movk(rd, (uint16_t)((u >> 16u) & 0xFFFFu), 1u));
                    if (pos == (size_t)-1) return -4;
                }
                if (((u >> 32u) & 0xFFFFu) != 0u) {
                    pos = zc_arm64_emit_u32(rw, pos, cap, zc_arm64_movk(rd, (uint16_t)((u >> 32u) & 0xFFFFu), 2u));
                    if (pos == (size_t)-1) return -4;
                }
                if (((u >> 48u) & 0xFFFFu) != 0u) {
                    pos = zc_arm64_emit_u32(rw, pos, cap, zc_arm64_movk(rd, (uint16_t)((u >> 48u) & 0xFFFFu), 3u));
                    if (pos == (size_t)-1) return -4;
                }
                break;
            }
            case ZCVID_CAP_OP_ADD:
                pos = zc_arm64_emit_u32(rw, pos, cap, zc_arm64_add(rd, 2u + n.lhs, 2u + n.rhs));
                break;
            case ZCVID_CAP_OP_SUB:
                pos = zc_arm64_emit_u32(rw, pos, cap, zc_arm64_sub(rd, 2u + n.lhs, 2u + n.rhs));
                break;
            case ZCVID_CAP_OP_MUL:
                pos = zc_arm64_emit_u32(rw, pos, cap, zc_arm64_mul(rd, 2u + n.lhs, 2u + n.rhs));
                break;
            default:
                return -5;
        }
        if (pos == (size_t)-1) return -4;
    }
    pos = zc_arm64_emit_u32(rw, pos, cap, zc_arm64_mov_reg(0u, 2u + h.root_idx));
    pos = zc_arm64_emit_u32(rw, pos, cap, zc_arm64_ret());
    if (pos == (size_t)-1) return -4;

    zc_dual_emit_flush(arena, start_off, pos);
    arena->cursor = start_off + pos;
    arena->emit_count += 1u;

    const void *rx_entry = (const void *)(arena->rx_base + start_off);
    ZcCapsuleNativeFn fn = NULL;
    memcpy(&fn, &rx_entry, sizeof(fn));
    *fn_out = fn;
    return 0;

#elif defined(__x86_64__) || defined(_M_X64)
    size_t start_off = (arena->cursor + 15u) & ~((size_t)15u);
    if (start_off >= arena->size) return -4;
    uint8_t *rw = arena->rw_base + start_off;
    size_t cap = arena->size - start_off;
    size_t pos = zc_x64_prologue(rw, 0u, cap, h.node_count);

    for (uint16_t i = 0u; i < h.node_count; ++i) {
        ZcvidCapsuleNode n;
        zcvid_cap_decode_node(buf, i, &n);
        switch (n.op) {
            case ZCVID_CAP_OP_ARG_X: {
                static const uint8_t mv[] = { 0x4Cu, 0x89u, 0xD0u }; /* mov rax, r10 */
                pos = zc_emit_bytes(rw, pos, cap, mv, sizeof(mv));
                break;
            }
            case ZCVID_CAP_OP_ARG_Y: {
                static const uint8_t mv[] = { 0x4Cu, 0x89u, 0xD8u }; /* mov rax, r11 */
                pos = zc_emit_bytes(rw, pos, cap, mv, sizeof(mv));
                break;
            }
            case ZCVID_CAP_OP_CONST_I64: {
                static const uint8_t mv[] = { 0x48u, 0xB8u }; /* movabs rax, imm64 */
                pos = zc_emit_bytes(rw, pos, cap, mv, sizeof(mv));
                pos = zc_emit_u64_le(rw, pos, cap, zc_cap_u64_from_i64(n.imm));
                break;
            }
            case ZCVID_CAP_OP_ADD: {
                static const uint8_t op[] = { 0x48u, 0x03u, 0x85u }; /* add rax, [rbp+disp32] */
                pos = zc_x64_load_slot(rw, pos, cap, n.lhs);
                pos = zc_emit_bytes(rw, pos, cap, op, sizeof(op));
                pos = zc_emit_u32_le(rw, pos, cap, zc_x64_slot_disp(n.rhs));
                break;
            }
            case ZCVID_CAP_OP_SUB: {
                static const uint8_t op[] = { 0x48u, 0x2Bu, 0x85u }; /* sub rax, [rbp+disp32] */
                pos = zc_x64_load_slot(rw, pos, cap, n.lhs);
                pos = zc_emit_bytes(rw, pos, cap, op, sizeof(op));
                pos = zc_emit_u32_le(rw, pos, cap, zc_x64_slot_disp(n.rhs));
                break;
            }
            case ZCVID_CAP_OP_MUL: {
                static const uint8_t op[] = { 0x48u, 0x0Fu, 0xAFu, 0x85u }; /* imul rax, [rbp+disp32] */
                pos = zc_x64_load_slot(rw, pos, cap, n.lhs);
                pos = zc_emit_bytes(rw, pos, cap, op, sizeof(op));
                pos = zc_emit_u32_le(rw, pos, cap, zc_x64_slot_disp(n.rhs));
                break;
            }
            default:
                return -5;
        }
        pos = zc_x64_store_slot(rw, pos, cap, i);
        if (pos == (size_t)-1) return -4;
    }
    pos = zc_x64_epilogue(rw, pos, cap, h.root_idx);
    if (pos == (size_t)-1) return -4;

    zc_dual_emit_flush(arena, start_off, pos);
    arena->cursor = start_off + pos;
    arena->emit_count += 1u;

    const void *rx_entry = (const void *)(arena->rx_base + start_off);
    ZcCapsuleNativeFn fn = NULL;
    memcpy(&fn, &rx_entry, sizeof(fn));
    *fn_out = fn;
    return 0;
#else
    (void)h;
    return -6;
#endif
}

/* Path C: L1-Tile (512 elems) homomorphic fiber pushforward (0 PROT_EXEC) */
static inline int zc_capsule_eval_fiber_i64(
    const uint8_t *buf,
    size_t len,
    uint32_t granted_caps,
    const ZcDynSeq *seq,
    int64_t y_const,
    int64_t *out_buf
) {
    if (!seq || !out_buf) return -1;
    ZcvidCapsuleHeader h;
    int rc = zcvid_capsule_validate(buf, len, granted_caps, &h);
    if (rc != 0) return rc;
    if ((granted_caps & ZCVID_CAP_PERM_FIBER) == 0u) return 7;
    if (h.mod_prime != 0u) return -2;

    enum { TILE = 512 };
    size_t n = seq->len_i64;
    ZcvidCapsuleNode nodes[ZCVID_CAPSULE_MAX_NODES];
    for (uint16_t k = 0u; k < h.node_count; ++k) {
        zcvid_cap_decode_node(buf, k, &nodes[k]);
    }
    uint64_t tile_buf[16][TILE];
    if (h.node_count > 16u) return -3;

    for (size_t base = 0u; base < n; base += TILE) {
        size_t cnt = (n - base < (size_t)TILE) ? (n - base) : (size_t)TILE;
        for (uint16_t k = 0u; k < h.node_count; ++k) {
            ZcvidCapsuleNode *nd = &nodes[k];
            uint64_t *dst = tile_buf[k];
            switch (nd->op) {
                case ZCVID_CAP_OP_ARG_X: {
                    const int64_t *src = seq->fiber_i64 + base;
                    for (size_t j = 0u; j < cnt; ++j) dst[j] = zc_cap_u64_from_i64(src[j]);
                    break;
                }
                case ZCVID_CAP_OP_ARG_Y: {
                    uint64_t uy = zc_cap_u64_from_i64(y_const);
                    for (size_t j = 0u; j < cnt; ++j) dst[j] = uy;
                    break;
                }
                case ZCVID_CAP_OP_CONST_I64: {
                    uint64_t uc = zc_cap_u64_from_i64(nd->imm);
                    for (size_t j = 0u; j < cnt; ++j) dst[j] = uc;
                    break;
                }
                case ZCVID_CAP_OP_ADD: {
                    const uint64_t *a = tile_buf[nd->lhs], *b = tile_buf[nd->rhs];
                    for (size_t j = 0u; j < cnt; ++j) dst[j] = a[j] + b[j];
                    break;
                }
                case ZCVID_CAP_OP_SUB: {
                    const uint64_t *a = tile_buf[nd->lhs], *b = tile_buf[nd->rhs];
                    for (size_t j = 0u; j < cnt; ++j) dst[j] = a[j] - b[j];
                    break;
                }
                case ZCVID_CAP_OP_MUL: {
                    const uint64_t *a = tile_buf[nd->lhs], *b = tile_buf[nd->rhs];
                    for (size_t j = 0u; j < cnt; ++j) dst[j] = a[j] * b[j];
                    break;
                }
                default:
                    return -5;
            }
        }
        const uint64_t *res = tile_buf[h.root_idx];
        for (size_t j = 0u; j < cnt; ++j) out_buf[base + j] = zc_cap_i64_from_u64(res[j]);
    }
    return 0;
}

#ifdef __cplusplus
}
#endif

#endif /* ZC_CAPSULE_H */
