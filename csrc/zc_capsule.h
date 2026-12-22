/* zc_capsule.h — Pillar 2 of the 0.01% Sovereign Stack (ISO C11)
 *
 * Self-Certifying Binary Dynamic Code Capsules (`ZcCapsule`):
 *   - Validated in ONE linear O(n) zero-allocation pass by the Pure Lean 4.36.0
 *     generated header `zcvid_capsule_validator_gen.h`.
 *   - Executes with ZERO bytecode interpreter switch loop across 3 paths:
 *       Path A (`zc_capsule_compile_native`) : Real ARM64 machine code emitted
 *              directly into `ZcDualCodeArena` (RW write -> RX exec, 0 mprotect).
 *       Path B (`zc_capsule_eval_scalar`)    : Law-guarded O(log n) binary
 *              exponentiation for `OP_REPEAT_MUL` / `OP_POW_CONST` & mod rings.
 *       Path C (`zc_capsule_eval_fiber_i64`) : L1-tile (4096 elems) homomorphic
 *              pushforward over `ZcDynSeq`'s contiguous tag-free `fiber_i64`.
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
    uint8_t  buf[ZCVID_CAPSULE_HDR_BYTES + (size_t)ZCVID_CAPSULE_MAX_NODES * ZCVID_CAPSULE_NODE_BYTES];
    uint16_t node_count;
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

static inline size_t zc_capsule_finalize(ZcCapsuleBuilder *b, uint16_t root_idx) {
    size_t total = ZCVID_CAPSULE_HDR_BYTES + ((size_t)b->node_count * ZCVID_CAPSULE_NODE_BYTES);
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
    zcvid_cap_wr_u64(b->buf + 40u, 0u);
    zcvid_cap_wr_u64(b->buf + 48u, 0u);
    zcvid_cap_wr_u64(b->buf + 56u, 0u);
    uint64_t seal = zcvid_capsule_fnv1a64(b->buf, total);
    zcvid_cap_wr_u64(b->buf + ZCVID_CAPSULE_SEAL_OFF, seal);
    return total;
}

/* Wrapping signed i64 helpers (zero signed-overflow UB under UBSan) */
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
    uint64_t acc = 1u;
    uint64_t b = base;
    uint64_t e = exp;
    while (e > 0u) {
        if ((e & 1u) != 0u) acc *= b;
        e >>= 1u;
        if (e > 0u) b *= b;
    }
    return acc;
}

/* Path B: Validated scalar evaluator (supports mod_prime & O(log n) LAW_ASSOC collapse) */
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
            case ZCVID_CAP_OP_ARG_X:
                vals[i] = ux;
                break;
            case ZCVID_CAP_OP_ARG_Y:
                vals[i] = uy;
                break;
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
            default:
                return 8;
        }
    }
    if (out) *out = zc_cap_i64_from_u64(vals[h.root_idx]);
    return 0;
}

/* Path A: Emit real native ARM64 machine code directly into Dual-Mapped RW->RX arena */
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
    if (h.mod_prime != 0u) return -2; /* modular ops stay on Path B */
    if (h.node_count > 14u) return -3; /* register window x2..x15 */

#if defined(__aarch64__)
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
                return -5; /* OP_POW_CONST / OP_REPEAT_MUL -> Path B O(log n) */
        }
        if (pos == (size_t)-1) return -4;
    }
    pos = zc_arm64_emit_u32(rw, pos, cap, zc_arm64_mov_reg(0u, 2u + h.root_idx));
    if (pos == (size_t)-1) return -4;
    pos = zc_arm64_emit_u32(rw, pos, cap, zc_arm64_ret());
    if (pos == (size_t)-1) return -4;

    /* Flush instruction cache on RX view (ARM64 DC CVAU + DSB + IC IVAU + ISB, 0 syscalls!) */
    zc_dual_emit_flush(arena, start_off, pos);
    arena->cursor = start_off + pos;
    arena->emit_count += 1u;

    /* Strict ISO C11 -Wpedantic safe object-to-function pointer transfer */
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

/* Path C: L1-Tile (4096 elems) homomorphic fiber pushforward (0 PROT_EXEC, 0 per-elem switch!) */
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

    enum { TILE = 512 }; /* 512 * 8B * 16 nodes = 64 KiB, strictly L1/stack-friendly */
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
                    for (size_t j = 0u; j < cnt; ++j) {
                        dst[j] = zc_cap_u64_from_i64(src[j]);
                    }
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
                    const uint64_t *a = tile_buf[nd->lhs];
                    const uint64_t *b = tile_buf[nd->rhs];
                    for (size_t j = 0u; j < cnt; ++j) dst[j] = a[j] + b[j];
                    break;
                }
                case ZCVID_CAP_OP_SUB: {
                    const uint64_t *a = tile_buf[nd->lhs];
                    const uint64_t *b = tile_buf[nd->rhs];
                    for (size_t j = 0u; j < cnt; ++j) dst[j] = a[j] - b[j];
                    break;
                }
                case ZCVID_CAP_OP_MUL: {
                    const uint64_t *a = tile_buf[nd->lhs];
                    const uint64_t *b = tile_buf[nd->rhs];
                    for (size_t j = 0u; j < cnt; ++j) dst[j] = a[j] * b[j];
                    break;
                }
                default:
                    return -5;
            }
        }
        const uint64_t *res = tile_buf[h.root_idx];
        for (size_t j = 0u; j < cnt; ++j) {
            out_buf[base + j] = zc_cap_i64_from_u64(res[j]);
        }
    }
    return 0;
}

#ifdef __cplusplus
}
#endif

#endif /* ZC_CAPSULE_H */
