/* zc_capsule_v3_native.h — Native Dual-Map RW->RX Compiler for ZcCapsule v3 (RVSDG)
 *
 * Emits REAL native machine code directly into `ZcDualCodeArena` (RW alias ->
 * I-cache flush -> RX alias, ZERO `mprotect`, ZERO W+X window, ZERO interpreter loop)
 * for BOTH AArch64 (`__aarch64__`) AND x86-64 (`__x86_64__` / `_M_X64`, SysV & Win64).
 *
 * Covers ALL 23 RVSDG v3 opcodes (wrapping 64-bit semantics, `mod_prime == 0`):
 *   - OP_PARAM, OP_CONST_I64, ALU/bitops/shifts/cmp
 *   - OP_GAMMA (hardware conditional branch with forward backpatch)
 *   - OP_THETA + OP_LOOP_ACC + OP_LOOP_IDX (hardware loop + step_budget cap)
 *   - OP_LOOP_AFFINE_CLOSED (inline native O(log N) 2x2 binary exponentiation loop)
 *   - OP_MEM_LOAD / OP_MEM_STORE (native scaled loads/stores + hardware bounds guard)
 *   - OP_SILICON_OP (ARM64 `dmb ish` / x86-64 `mfence` for EFF_BARRIER, `nop` otherwise)
 *   - OP_LAMBDA_CALL (inlined acyclic helper region `aux < owner`, zero call overhead)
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

/* Patch helpers */
#if defined(__aarch64__)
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
/* Load/store vals[slot] using x22 as base pointer */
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

typedef struct ZcA64EmitCtx {
    const uint8_t         *buf;
    const ZcvidCap3Header *h;
    const ZcvidCap3Region *regs;
    uint8_t               *rw;
    size_t                 cap;
    size_t                 pos;
    uint32_t               param0_slot;  /* UINT32_MAX if using x19[0], else stack slot override */
    uint32_t               scratch_base; /* stack slots starting at node_count */
    uint32_t               scratch_next;
    uint32_t               depth;
} ZcA64EmitCtx;

static inline int zc_a64_emit_region(ZcA64EmitCtx *ec, uint16_t reg_idx, uint32_t *res_slot_out) {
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
                    ec->pos = zc_a64_ld_slot(ec->rw, ec->pos, ec->cap, 9u, ec->param0_slot);
                } else {
                    ec->pos = zc_a64_ld_base_imm(ec->rw, ec->pos, ec->cap, 9u, 19u, n.lhs);
                }
                ec->pos = zc_a64_st_slot(ec->rw, ec->pos, ec->cap, 9u, i);
                break;
            case ZCVID_CAP3_OP_CONST_I64:
                ec->pos = zc_a64_mov_imm64(ec->rw, ec->pos, ec->cap, 9u, zc_cap3_u64_from_i64(n.imm));
                ec->pos = zc_a64_st_slot(ec->rw, ec->pos, ec->cap, 9u, i);
                break;
            case ZCVID_CAP3_OP_LOOP_ACC:
                ec->pos = zc_a64_st_slot(ec->rw, ec->pos, ec->cap, 23u, i);
                break;
            case ZCVID_CAP3_OP_LOOP_IDX:
                ec->pos = zc_a64_st_slot(ec->rw, ec->pos, ec->cap, 24u, i);
                break;
            case ZCVID_CAP3_OP_ADD:
            case ZCVID_CAP3_OP_SUB:
            case ZCVID_CAP3_OP_MUL:
            case ZCVID_CAP3_OP_XOR:
            case ZCVID_CAP3_OP_AND:
            case ZCVID_CAP3_OP_OR:
            case ZCVID_CAP3_OP_SHL:
            case ZCVID_CAP3_OP_SHR: {
                ec->pos = zc_a64_ld_slot(ec->rw, ec->pos, ec->cap, 9u, n.lhs);
                ec->pos = zc_a64_ld_slot(ec->rw, ec->pos, ec->cap, 10u, n.rhs);
                uint32_t insn = 0u;
                if (n.op == ZCVID_CAP3_OP_ADD) insn = zc_arm64_add(9u, 9u, 10u);
                else if (n.op == ZCVID_CAP3_OP_SUB) insn = zc_arm64_sub(9u, 9u, 10u);
                else if (n.op == ZCVID_CAP3_OP_MUL) insn = zc_arm64_mul(9u, 9u, 10u);
                else if (n.op == ZCVID_CAP3_OP_XOR) insn = 0xCA000000u | (10u << 16u) | (9u << 5u) | 9u;
                else if (n.op == ZCVID_CAP3_OP_AND) insn = 0x8A000000u | (10u << 16u) | (9u << 5u) | 9u;
                else if (n.op == ZCVID_CAP3_OP_OR)  insn = 0xAA000000u | (10u << 16u) | (9u << 5u) | 9u;
                else if (n.op == ZCVID_CAP3_OP_SHL) insn = 0x9AC02000u | (10u << 16u) | (9u << 5u) | 9u;
                else                                insn = 0x9AC02400u | (10u << 16u) | (9u << 5u) | 9u;
                ec->pos = zc_emit_u32_le(ec->rw, ec->pos, ec->cap, insn);
                ec->pos = zc_a64_st_slot(ec->rw, ec->pos, ec->cap, 9u, i);
                break;
            }
            case ZCVID_CAP3_OP_CMP_LT:
            case ZCVID_CAP3_OP_CMP_LE:
            case ZCVID_CAP3_OP_CMP_EQ:
            case ZCVID_CAP3_OP_CMP_GT: {
                ec->pos = zc_a64_ld_slot(ec->rw, ec->pos, ec->cap, 9u, n.lhs);
                ec->pos = zc_a64_ld_slot(ec->rw, ec->pos, ec->cap, 10u, n.rhs);
                ec->pos = zc_a64_cmp_rr(ec->rw, ec->pos, ec->cap, 9u, 10u);
                uint32_t cond = (n.op == ZCVID_CAP3_OP_CMP_LT) ? 11u :
                                (n.op == ZCVID_CAP3_OP_CMP_LE) ? 13u :
                                (n.op == ZCVID_CAP3_OP_CMP_EQ) ? 0u  : 12u;
                ec->pos = zc_a64_cset(ec->rw, ec->pos, ec->cap, 9u, cond);
                ec->pos = zc_a64_st_slot(ec->rw, ec->pos, ec->cap, 9u, i);
                break;
            }
            case ZCVID_CAP3_OP_GAMMA: {
                ec->pos = zc_a64_ld_slot(ec->rw, ec->pos, ec->cap, 9u, n.lhs);
                size_t br_else = ec->pos;
                ec->pos = zc_emit_u32_le(ec->rw, ec->pos, ec->cap, 0u); /* cbz x9, else */
                uint32_t t_res = 0u, e_res = 0u;
                int rc = zc_a64_emit_region(ec, n.rhs, &t_res);
                if (rc != 0) { ec->depth -= 1u; return rc; }
                ec->pos = zc_a64_ld_slot(ec->rw, ec->pos, ec->cap, 9u, t_res);
                ec->pos = zc_a64_st_slot(ec->rw, ec->pos, ec->cap, 9u, i);
                size_t br_end = ec->pos;
                ec->pos = zc_emit_u32_le(ec->rw, ec->pos, ec->cap, 0u); /* b end */
                size_t else_pos = ec->pos;
                rc = zc_a64_emit_region(ec, n.aux, &e_res);
                if (rc != 0) { ec->depth -= 1u; return rc; }
                ec->pos = zc_a64_ld_slot(ec->rw, ec->pos, ec->cap, 9u, e_res);
                ec->pos = zc_a64_st_slot(ec->rw, ec->pos, ec->cap, 9u, i);
                size_t end_pos = ec->pos;
                if (end_pos == (size_t)-1) { ec->depth -= 1u; return -4; }
                zc_a64_patch_cbz(ec->rw, br_else, 9u, else_pos);
                zc_a64_patch_b(ec->rw, br_end, end_pos);
                break;
            }
            case ZCVID_CAP3_OP_THETA: {
                if (ec->scratch_next + 4u > 32u) { ec->depth -= 1u; return -4; }
                uint32_t save_acc_s = ec->scratch_base + ec->scratch_next++;
                uint32_t save_idx_s = ec->scratch_base + ec->scratch_next++;
                uint32_t trip_s     = ec->scratch_base + ec->scratch_next++;
                uint32_t cur_acc_s  = ec->scratch_base + ec->scratch_next++;
                /* Save outer loop regs (supports nested theta!) */
                ec->pos = zc_a64_st_slot(ec->rw, ec->pos, ec->cap, 23u, save_acc_s);
                ec->pos = zc_a64_st_slot(ec->rw, ec->pos, ec->cap, 24u, save_idx_s);
                /* Init acc, idx, and trip (capped at step_budget when bounded) */
                ec->pos = zc_a64_ld_slot(ec->rw, ec->pos, ec->cap, 23u, n.lhs);
                ec->pos = zc_arm64_emit_u32(ec->rw, ec->pos, ec->cap, zc_arm64_movz(24u, 0u, 0u));
                ec->pos = zc_a64_ld_slot(ec->rw, ec->pos, ec->cap, 9u, n.rhs);
                /* Clamp negative signed trip to 0 */
                ec->pos = zc_a64_cmp_rr(ec->rw, ec->pos, ec->cap, 9u, 31u);
                size_t br_pos = ec->pos;
                ec->pos = zc_emit_u32_le(ec->rw, ec->pos, ec->cap, 0u); /* b.gt ok */
                ec->pos = zc_arm64_emit_u32(ec->rw, ec->pos, ec->cap, zc_arm64_movz(9u, 0u, 0u));
                size_t ok_pos = ec->pos;
                if (ok_pos == (size_t)-1) { ec->depth -= 1u; return -4; }
                zc_a64_patch_bcond(ec->rw, br_pos, 12u, ok_pos); /* GT */
                if (ec->h->step_budget > 0u && !unbounded_ok) {
                    ec->pos = zc_a64_mov_imm64(ec->rw, ec->pos, ec->cap, 10u, ec->h->step_budget);
                    ec->pos = zc_a64_cmp_rr(ec->rw, ec->pos, ec->cap, 9u, 10u);
                    size_t br_fit = ec->pos;
                    ec->pos = zc_emit_u32_le(ec->rw, ec->pos, ec->cap, 0u); /* b.ls fit */
                    ec->pos = zc_arm64_emit_u32(ec->rw, ec->pos, ec->cap, zc_arm64_mov_reg(9u, 10u));
                    size_t fit_pos = ec->pos;
                    if (fit_pos == (size_t)-1) { ec->depth -= 1u; return -4; }
                    zc_a64_patch_bcond(ec->rw, br_fit, 9u, fit_pos); /* LS */
                }
                ec->pos = zc_a64_st_slot(ec->rw, ec->pos, ec->cap, 9u, trip_s);

                size_t loop_top = ec->pos;
                ec->pos = zc_a64_ld_slot(ec->rw, ec->pos, ec->cap, 9u, trip_s);
                ec->pos = zc_a64_cmp_rr(ec->rw, ec->pos, ec->cap, 24u, 9u);
                size_t br_exit = ec->pos;
                ec->pos = zc_emit_u32_le(ec->rw, ec->pos, ec->cap, 0u); /* b.hs exit */

                uint32_t b_res = 0u;
                int rc = zc_a64_emit_region(ec, n.aux, &b_res);
                if (rc != 0) { ec->depth -= 1u; return rc; }
                ec->pos = zc_a64_ld_slot(ec->rw, ec->pos, ec->cap, 23u, b_res);
                size_t br_early = 0u;
                bool has_early = (ec->regs[n.aux].aux_node != ZCVID_CAP3_NO_AUX_NODE);
                if (has_early) {
                    ec->pos = zc_a64_ld_slot(ec->rw, ec->pos, ec->cap, 9u, ec->regs[n.aux].aux_node);
                    br_early = ec->pos;
                    ec->pos = zc_emit_u32_le(ec->rw, ec->pos, ec->cap, 0u); /* cbz x9, exit */
                }
                ec->pos = zc_emit_u32_le(ec->rw, ec->pos, ec->cap, 0x91000400u | (24u << 5u) | 24u); /* add x24, x24, #1 */
                size_t b_back = ec->pos;
                ec->pos = zc_emit_u32_le(ec->rw, ec->pos, ec->cap, 0u); /* b loop_top */
                size_t exit_pos = ec->pos;
                if (exit_pos == (size_t)-1) { ec->depth -= 1u; return -4; }
                zc_a64_patch_bcond(ec->rw, br_exit, 2u, exit_pos); /* HS */
                if (has_early) zc_a64_patch_cbz(ec->rw, br_early, 9u, exit_pos);
                zc_a64_patch_b(ec->rw, b_back, loop_top);

                ec->pos = zc_a64_st_slot(ec->rw, ec->pos, ec->cap, 23u, cur_acc_s);
                ec->pos = zc_a64_ld_slot(ec->rw, ec->pos, ec->cap, 23u, save_acc_s);
                ec->pos = zc_a64_ld_slot(ec->rw, ec->pos, ec->cap, 24u, save_idx_s);
                ec->pos = zc_a64_ld_slot(ec->rw, ec->pos, ec->cap, 9u, cur_acc_s);
                ec->pos = zc_a64_st_slot(ec->rw, ec->pos, ec->cap, 9u, i);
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
                /* x9=r0(1), x10=r1(0), x11=m0(a), x12=m1(b), x13=count */
                ec->pos = zc_arm64_emit_u32(ec->rw, ec->pos, ec->cap, zc_arm64_movz(9u, 1u, 0u));
                ec->pos = zc_arm64_emit_u32(ec->rw, ec->pos, ec->cap, zc_arm64_movz(10u, 0u, 0u));
                ec->pos = zc_a64_mov_imm64(ec->rw, ec->pos, ec->cap, 11u, ma);
                ec->pos = zc_a64_mov_imm64(ec->rw, ec->pos, ec->cap, 12u, mb);
                ec->pos = zc_a64_ld_slot(ec->rw, ec->pos, ec->cap, 13u, n.lhs);
                ec->pos = zc_a64_cmp_rr(ec->rw, ec->pos, ec->cap, 13u, 31u);
                size_t br_done0 = ec->pos;
                ec->pos = zc_emit_u32_le(ec->rw, ec->pos, ec->cap, 0u); /* b.le done */
                size_t loop_top = ec->pos;
                size_t br_skip = ec->pos;
                ec->pos = zc_emit_u32_le(ec->rw, ec->pos, ec->cap, 0u); /* tbz x13, #0, skip */
                ec->pos = zc_emit_u32_le(ec->rw, ec->pos, ec->cap, zc_arm64_mul(14u, 9u, 11u));
                ec->pos = zc_emit_u32_le(ec->rw, ec->pos, ec->cap, zc_arm64_mul(15u, 9u, 12u));
                ec->pos = zc_emit_u32_le(ec->rw, ec->pos, ec->cap, zc_arm64_add(15u, 15u, 10u));
                ec->pos = zc_emit_u32_le(ec->rw, ec->pos, ec->cap, zc_arm64_mov_reg(9u, 14u));
                ec->pos = zc_emit_u32_le(ec->rw, ec->pos, ec->cap, zc_arm64_mov_reg(10u, 15u));
                size_t skip_pos = ec->pos;
                ec->pos = zc_emit_u32_le(ec->rw, ec->pos, ec->cap, 0xD341FC00u | (13u << 5u) | 13u); /* lsr x13, x13, #1 */
                size_t br_done1 = ec->pos;
                ec->pos = zc_emit_u32_le(ec->rw, ec->pos, ec->cap, 0u); /* cbz x13, done */
                ec->pos = zc_emit_u32_le(ec->rw, ec->pos, ec->cap, zc_arm64_mul(14u, 11u, 11u));
                ec->pos = zc_emit_u32_le(ec->rw, ec->pos, ec->cap, zc_arm64_mul(15u, 11u, 12u));
                ec->pos = zc_emit_u32_le(ec->rw, ec->pos, ec->cap, zc_arm64_add(15u, 15u, 12u));
                ec->pos = zc_emit_u32_le(ec->rw, ec->pos, ec->cap, zc_arm64_mov_reg(11u, 14u));
                ec->pos = zc_emit_u32_le(ec->rw, ec->pos, ec->cap, zc_arm64_mov_reg(12u, 15u));
                size_t b_back = ec->pos;
                ec->pos = zc_emit_u32_le(ec->rw, ec->pos, ec->cap, 0u); /* b loop_top */
                size_t done_pos = ec->pos;
                if (done_pos == (size_t)-1) { ec->depth -= 1u; return -4; }
                zc_a64_patch_bcond(ec->rw, br_done0, 13u, done_pos); /* LE */
                zc_a64_patch_tbz0(ec->rw, br_skip, 13u, skip_pos);
                zc_a64_patch_cbz(ec->rw, br_done1, 13u, done_pos);
                zc_a64_patch_b(ec->rw, b_back, loop_top);
                ec->pos = zc_a64_ld_slot(ec->rw, ec->pos, ec->cap, 14u, n.rhs);
                ec->pos = zc_emit_u32_le(ec->rw, ec->pos, ec->cap, zc_arm64_mul(9u, 9u, 14u));
                ec->pos = zc_emit_u32_le(ec->rw, ec->pos, ec->cap, zc_arm64_add(9u, 9u, 10u));
                ec->pos = zc_a64_st_slot(ec->rw, ec->pos, ec->cap, 9u, i);
                break;
            }
            case ZCVID_CAP3_OP_MEM_LOAD: {
                ec->pos = zc_a64_ld_slot(ec->rw, ec->pos, ec->cap, 9u, n.lhs);       /* idx */
                ec->pos = zc_a64_ld_base_imm(ec->rw, ec->pos, ec->cap, 10u, 21u, n.region_id); /* len */
                ec->pos = zc_a64_cmp_rr(ec->rw, ec->pos, ec->cap, 9u, 10u);
                size_t br_oob = ec->pos;
                ec->pos = zc_emit_u32_le(ec->rw, ec->pos, ec->cap, 0u); /* b.hs oob */
                ec->pos = zc_a64_ld_base_imm(ec->rw, ec->pos, ec->cap, 11u, 20u, n.region_id); /* base */
                ec->pos = zc_a64_ld_scaled(ec->rw, ec->pos, ec->cap, 9u, 11u, 9u);
                size_t br_ok = ec->pos;
                ec->pos = zc_emit_u32_le(ec->rw, ec->pos, ec->cap, 0u); /* b ok */
                size_t oob_pos = ec->pos;
                ec->pos = zc_arm64_emit_u32(ec->rw, ec->pos, ec->cap, zc_arm64_movz(9u, 0u, 0u));
                size_t ok_pos = ec->pos;
                if (ok_pos == (size_t)-1) { ec->depth -= 1u; return -4; }
                zc_a64_patch_bcond(ec->rw, br_oob, 2u, oob_pos); /* HS (unsigned >=) */
                zc_a64_patch_b(ec->rw, br_ok, ok_pos);
                ec->pos = zc_a64_st_slot(ec->rw, ec->pos, ec->cap, 9u, i);
                break;
            }
            case ZCVID_CAP3_OP_MEM_STORE: {
                ec->pos = zc_a64_ld_slot(ec->rw, ec->pos, ec->cap, 9u, n.lhs);       /* idx */
                ec->pos = zc_a64_ld_slot(ec->rw, ec->pos, ec->cap, 12u, n.rhs);      /* val */
                ec->pos = zc_a64_ld_base_imm(ec->rw, ec->pos, ec->cap, 10u, 21u, n.region_id); /* len */
                ec->pos = zc_a64_cmp_rr(ec->rw, ec->pos, ec->cap, 9u, 10u);
                size_t br_oob = ec->pos;
                ec->pos = zc_emit_u32_le(ec->rw, ec->pos, ec->cap, 0u); /* b.hs skip */
                ec->pos = zc_a64_ld_base_imm(ec->rw, ec->pos, ec->cap, 11u, 20u, n.region_id); /* base */
                ec->pos = zc_a64_st_scaled(ec->rw, ec->pos, ec->cap, 12u, 11u, 9u);
                size_t skip_pos = ec->pos;
                if (skip_pos == (size_t)-1) { ec->depth -= 1u; return -4; }
                zc_a64_patch_bcond(ec->rw, br_oob, 2u, skip_pos);
                ec->pos = zc_a64_st_slot(ec->rw, ec->pos, ec->cap, 12u, i);
                break;
            }
            case ZCVID_CAP3_OP_SILICON_OP:
                if (((uint32_t)n.aux & ZCVID_CAP3_EFF_BARRIER) != 0u) {
                    ec->pos = zc_emit_u32_le(ec->rw, ec->pos, ec->cap, 0xD5033BBFu); /* dmb ish */
                } else {
                    ec->pos = zc_emit_u32_le(ec->rw, ec->pos, ec->cap, 0xD503201Fu); /* nop */
                }
                if ((n.node_flags & 1u) != 0u) {
                    ec->pos = zc_a64_ld_slot(ec->rw, ec->pos, ec->cap, 9u, n.lhs);
                } else {
                    ec->pos = zc_a64_mov_imm64(ec->rw, ec->pos, ec->cap, 9u, zc_cap3_u64_from_i64(n.imm));
                }
                ec->pos = zc_a64_st_slot(ec->rw, ec->pos, ec->cap, 9u, i);
                break;
            case ZCVID_CAP3_OP_LAMBDA_CALL: {
                if (ec->scratch_next + 1u > 32u) { ec->depth -= 1u; return -4; }
                uint32_t arg_slot = ec->scratch_base + ec->scratch_next++;
                uint32_t prev_p0 = ec->param0_slot;
                ec->pos = zc_a64_ld_slot(ec->rw, ec->pos, ec->cap, 9u, n.lhs);
                ec->pos = zc_a64_st_slot(ec->rw, ec->pos, ec->cap, 9u, arg_slot);
                ec->param0_slot = arg_slot;
                uint32_t h_res = 0u;
                int rc = zc_a64_emit_region(ec, n.aux, &h_res);
                ec->param0_slot = prev_p0;
                ec->scratch_next -= 1u;
                if (rc != 0) { ec->depth -= 1u; return rc; }
                ec->pos = zc_a64_ld_slot(ec->rw, ec->pos, ec->cap, 9u, h_res);
                ec->pos = zc_a64_st_slot(ec->rw, ec->pos, ec->cap, 9u, i);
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
#endif /* __aarch64__ */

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
    /* mov rax/rcx/rdx, [rbp + disp32]: reg_op = 0x85(rax), 0x8D(rcx), 0x95(rdx) */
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
    static const uint8_t ins[] = { 0x49u, 0x8Bu, 0x84u, 0x24u }; /* mov rax, [r12 + disp32] */
    pos = zc_emit_bytes(buf, pos, cap, ins, sizeof(ins));
    return zc_x64_emit_d32(buf, pos, cap, (int32_t)(idx * 8u));
}
static inline size_t zc_x64_ld_r13_idx(uint8_t *buf, size_t pos, size_t cap, uint32_t idx) {
    static const uint8_t ins[] = { 0x49u, 0x8Bu, 0x95u }; /* mov rdx, [r13 + disp32] */
    pos = zc_emit_bytes(buf, pos, cap, ins, sizeof(ins));
    return zc_x64_emit_d32(buf, pos, cap, (int32_t)(idx * 8u));
}
static inline size_t zc_x64_ld_r14_idx(uint8_t *buf, size_t pos, size_t cap, uint32_t idx) {
    static const uint8_t ins[] = { 0x49u, 0x8Bu, 0x96u }; /* mov rdx, [r14 + disp32] */
    pos = zc_emit_bytes(buf, pos, cap, ins, sizeof(ins));
    return zc_x64_emit_d32(buf, pos, cap, (int32_t)(idx * 8u));
}

typedef struct ZcX64EmitCtx {
    const uint8_t         *buf;
    const ZcvidCap3Header *h;
    const ZcvidCap3Region *regs;
    uint8_t               *rw;
    size_t                 cap;
    size_t                 pos;
    uint32_t               param0_slot;
    uint32_t               scratch_base;
    uint32_t               scratch_next;
    uint32_t               depth;
} ZcX64EmitCtx;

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
                } else {
                    ec->pos = zc_x64_ld_r12_idx(ec->rw, ec->pos, ec->cap, n.lhs);
                }
                ec->pos = zc_x64_st_slot(ec->rw, ec->pos, ec->cap, 0x85u, i);
                break;
            case ZCVID_CAP3_OP_CONST_I64: {
                static const uint8_t mv[] = { 0x48u, 0xB8u }; /* movabs rax, imm64 */
                ec->pos = zc_emit_bytes(ec->rw, ec->pos, ec->cap, mv, sizeof(mv));
                ec->pos = zc_emit_u64_le(ec->rw, ec->pos, ec->cap, zc_cap3_u64_from_i64(n.imm));
                ec->pos = zc_x64_st_slot(ec->rw, ec->pos, ec->cap, 0x85u, i);
                break;
            }
            case ZCVID_CAP3_OP_LOOP_ACC: {
                static const uint8_t mv[] = { 0x48u, 0x89u, 0xD8u }; /* mov rax, rbx */
                ec->pos = zc_emit_bytes(ec->rw, ec->pos, ec->cap, mv, sizeof(mv));
                ec->pos = zc_x64_st_slot(ec->rw, ec->pos, ec->cap, 0x85u, i);
                break;
            }
            case ZCVID_CAP3_OP_LOOP_IDX: {
                static const uint8_t mv[] = { 0x4Cu, 0x89u, 0xF8u }; /* mov rax, r15 */
                ec->pos = zc_emit_bytes(ec->rw, ec->pos, ec->cap, mv, sizeof(mv));
                ec->pos = zc_x64_st_slot(ec->rw, ec->pos, ec->cap, 0x85u, i);
                break;
            }
            case ZCVID_CAP3_OP_ADD:
            case ZCVID_CAP3_OP_SUB:
            case ZCVID_CAP3_OP_MUL:
            case ZCVID_CAP3_OP_XOR:
            case ZCVID_CAP3_OP_AND:
            case ZCVID_CAP3_OP_OR: {
                ec->pos = zc_x64_ld_slot(ec->rw, ec->pos, ec->cap, 0x85u, n.lhs);
                ec->pos = zc_x64_ld_slot(ec->rw, ec->pos, ec->cap, 0x8Du, n.rhs);
                if (n.op == ZCVID_CAP3_OP_ADD) {
                    static const uint8_t op[] = { 0x48u, 0x01u, 0xC8u };
                    ec->pos = zc_emit_bytes(ec->rw, ec->pos, ec->cap, op, sizeof(op));
                } else if (n.op == ZCVID_CAP3_OP_SUB) {
                    static const uint8_t op[] = { 0x48u, 0x29u, 0xC8u };
                    ec->pos = zc_emit_bytes(ec->rw, ec->pos, ec->cap, op, sizeof(op));
                } else if (n.op == ZCVID_CAP3_OP_MUL) {
                    static const uint8_t op[] = { 0x48u, 0x0Fu, 0xAFu, 0xC1u };
                    ec->pos = zc_emit_bytes(ec->rw, ec->pos, ec->cap, op, sizeof(op));
                } else if (n.op == ZCVID_CAP3_OP_XOR) {
                    static const uint8_t op[] = { 0x48u, 0x31u, 0xC8u };
                    ec->pos = zc_emit_bytes(ec->rw, ec->pos, ec->cap, op, sizeof(op));
                } else if (n.op == ZCVID_CAP3_OP_AND) {
                    static const uint8_t op[] = { 0x48u, 0x21u, 0xC8u };
                    ec->pos = zc_emit_bytes(ec->rw, ec->pos, ec->cap, op, sizeof(op));
                } else {
                    static const uint8_t op[] = { 0x48u, 0x09u, 0xC8u };
                    ec->pos = zc_emit_bytes(ec->rw, ec->pos, ec->cap, op, sizeof(op));
                }
                ec->pos = zc_x64_st_slot(ec->rw, ec->pos, ec->cap, 0x85u, i);
                break;
            }
            case ZCVID_CAP3_OP_SHL:
            case ZCVID_CAP3_OP_SHR: {
                ec->pos = zc_x64_ld_slot(ec->rw, ec->pos, ec->cap, 0x85u, n.lhs);
                ec->pos = zc_x64_ld_slot(ec->rw, ec->pos, ec->cap, 0x8Du, n.rhs);
                uint8_t op[3] = { 0x48u, 0xD3u, (n.op == ZCVID_CAP3_OP_SHL) ? 0xE0u : 0xE8u };
                ec->pos = zc_emit_bytes(ec->rw, ec->pos, ec->cap, op, sizeof(op));
                ec->pos = zc_x64_st_slot(ec->rw, ec->pos, ec->cap, 0x85u, i);
                break;
            }
            case ZCVID_CAP3_OP_CMP_LT:
            case ZCVID_CAP3_OP_CMP_LE:
            case ZCVID_CAP3_OP_CMP_EQ:
            case ZCVID_CAP3_OP_CMP_GT: {
                static const uint8_t cmp[] = { 0x48u, 0x39u, 0xC8u }; /* cmp rax, rcx */
                uint8_t setcc = (n.op == ZCVID_CAP3_OP_CMP_LT) ? 0x9Cu :
                                (n.op == ZCVID_CAP3_OP_CMP_LE) ? 0x9Eu :
                                (n.op == ZCVID_CAP3_OP_CMP_EQ) ? 0x94u : 0x9Fu;
                uint8_t tail[6] = { 0x0Fu, setcc, 0xC0u, 0x0Fu, 0xB6u, 0xC0u }; /* setcc al; movzx eax, al */
                ec->pos = zc_x64_ld_slot(ec->rw, ec->pos, ec->cap, 0x85u, n.lhs);
                ec->pos = zc_x64_ld_slot(ec->rw, ec->pos, ec->cap, 0x8Du, n.rhs);
                ec->pos = zc_emit_bytes(ec->rw, ec->pos, ec->cap, cmp, sizeof(cmp));
                ec->pos = zc_emit_bytes(ec->rw, ec->pos, ec->cap, tail, sizeof(tail));
                ec->pos = zc_x64_st_slot(ec->rw, ec->pos, ec->cap, 0x85u, i);
                break;
            }
            case ZCVID_CAP3_OP_GAMMA: {
                static const uint8_t tst[] = { 0x48u, 0x85u, 0xC0u, 0x0Fu, 0x84u }; /* test rax, rax; jz rel32 */
                ec->pos = zc_x64_ld_slot(ec->rw, ec->pos, ec->cap, 0x85u, n.lhs);
                ec->pos = zc_emit_bytes(ec->rw, ec->pos, ec->cap, tst, sizeof(tst));
                size_t jz_imm = ec->pos;
                ec->pos = zc_emit_u32_le(ec->rw, ec->pos, ec->cap, 0u);
                uint32_t t_res = 0u, e_res = 0u;
                int rc = zc_x64_emit_region(ec, n.rhs, &t_res);
                if (rc != 0) { ec->depth -= 1u; return rc; }
                ec->pos = zc_x64_ld_slot(ec->rw, ec->pos, ec->cap, 0x85u, t_res);
                ec->pos = zc_x64_st_slot(ec->rw, ec->pos, ec->cap, 0x85u, i);
                static const uint8_t jmp[] = { 0xE9u };
                ec->pos = zc_emit_bytes(ec->rw, ec->pos, ec->cap, jmp, sizeof(jmp));
                size_t jmp_imm = ec->pos;
                ec->pos = zc_emit_u32_le(ec->rw, ec->pos, ec->cap, 0u);
                size_t else_pos = ec->pos;
                rc = zc_x64_emit_region(ec, n.aux, &e_res);
                if (rc != 0) { ec->depth -= 1u; return rc; }
                ec->pos = zc_x64_ld_slot(ec->rw, ec->pos, ec->cap, 0x85u, e_res);
                ec->pos = zc_x64_st_slot(ec->rw, ec->pos, ec->cap, 0x85u, i);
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
                /* save rbx, r15 */
                static const uint8_t sv1[] = { 0x48u, 0x89u, 0xD8u };
                static const uint8_t sv2[] = { 0x4Cu, 0x89u, 0xF8u };
                ec->pos = zc_emit_bytes(ec->rw, ec->pos, ec->cap, sv1, sizeof(sv1));
                ec->pos = zc_x64_st_slot(ec->rw, ec->pos, ec->cap, 0x85u, save_acc_s);
                ec->pos = zc_emit_bytes(ec->rw, ec->pos, ec->cap, sv2, sizeof(sv2));
                ec->pos = zc_x64_st_slot(ec->rw, ec->pos, ec->cap, 0x85u, save_idx_s);
                /* rbx = vals[lhs]; r15 = 0; rax = clamp(vals[rhs]) */
                ec->pos = zc_x64_ld_slot(ec->rw, ec->pos, ec->cap, 0x85u, n.lhs);
                static const uint8_t ld_rbx[] = { 0x48u, 0x89u, 0xC3u, 0x45u, 0x31u, 0xFFu }; /* mov rbx,rax; xor r15d,r15d */
                ec->pos = zc_emit_bytes(ec->rw, ec->pos, ec->cap, ld_rbx, sizeof(ld_rbx));
                ec->pos = zc_x64_ld_slot(ec->rw, ec->pos, ec->cap, 0x85u, n.rhs);
                static const uint8_t tst_neg[] = { 0x48u, 0x85u, 0xC0u, 0x0Fu, 0x8Fu }; /* test rax,rax; jg ok */
                ec->pos = zc_emit_bytes(ec->rw, ec->pos, ec->cap, tst_neg, sizeof(tst_neg));
                size_t jg_imm = ec->pos;
                ec->pos = zc_emit_u32_le(ec->rw, ec->pos, ec->cap, 0u);
                static const uint8_t z_rax[] = { 0x31u, 0xC0u };
                ec->pos = zc_emit_bytes(ec->rw, ec->pos, ec->cap, z_rax, sizeof(z_rax));
                size_t ok_pos = ec->pos;
                if (ok_pos == (size_t)-1) { ec->depth -= 1u; return -4; }
                zc_x64_patch_rel32(ec->rw, jg_imm, ok_pos);
                if (ec->h->step_budget > 0u && !unbounded_ok) {
                    static const uint8_t mv_bud[] = { 0x48u, 0xB9u }; /* movabs rcx, budget */
                    static const uint8_t cmp_bud[] = { 0x48u, 0x39u, 0xC8u, 0x0Fu, 0x86u }; /* cmp rax,rcx; jbe fit */
                    static const uint8_t mv_cap[] = { 0x48u, 0x89u, 0xC8u };
                    ec->pos = zc_emit_bytes(ec->rw, ec->pos, ec->cap, mv_bud, sizeof(mv_bud));
                    ec->pos = zc_emit_u64_le(ec->rw, ec->pos, ec->cap, ec->h->step_budget);
                    ec->pos = zc_emit_bytes(ec->rw, ec->pos, ec->cap, cmp_bud, sizeof(cmp_bud));
                    size_t jb_imm = ec->pos;
                    ec->pos = zc_emit_u32_le(ec->rw, ec->pos, ec->cap, 0u);
                    ec->pos = zc_emit_bytes(ec->rw, ec->pos, ec->cap, mv_cap, sizeof(mv_cap));
                    size_t fit_pos = ec->pos;
                    if (fit_pos == (size_t)-1) { ec->depth -= 1u; return -4; }
                    zc_x64_patch_rel32(ec->rw, jb_imm, fit_pos);
                }
                ec->pos = zc_x64_st_slot(ec->rw, ec->pos, ec->cap, 0x85u, trip_s);

                size_t loop_top = ec->pos;
                ec->pos = zc_x64_ld_slot(ec->rw, ec->pos, ec->cap, 0x85u, trip_s);
                static const uint8_t cmp_it[] = { 0x49u, 0x39u, 0xC7u, 0x0Fu, 0x83u }; /* cmp r15,rax; jae exit */
                ec->pos = zc_emit_bytes(ec->rw, ec->pos, ec->cap, cmp_it, sizeof(cmp_it));
                size_t jae_imm = ec->pos;
                ec->pos = zc_emit_u32_le(ec->rw, ec->pos, ec->cap, 0u);

                uint32_t b_res = 0u;
                int rc = zc_x64_emit_region(ec, n.aux, &b_res);
                if (rc != 0) { ec->depth -= 1u; return rc; }
                ec->pos = zc_x64_ld_slot(ec->rw, ec->pos, ec->cap, 0x85u, b_res);
                static const uint8_t st_rbx[] = { 0x48u, 0x89u, 0xC3u };
                ec->pos = zc_emit_bytes(ec->rw, ec->pos, ec->cap, st_rbx, sizeof(st_rbx));
                size_t jz_early_imm = 0u;
                bool has_early = (ec->regs[n.aux].aux_node != ZCVID_CAP3_NO_AUX_NODE);
                if (has_early) {
                    static const uint8_t tst_e[] = { 0x48u, 0x85u, 0xC0u, 0x0Fu, 0x84u };
                    ec->pos = zc_x64_ld_slot(ec->rw, ec->pos, ec->cap, 0x85u, ec->regs[n.aux].aux_node);
                    ec->pos = zc_emit_bytes(ec->rw, ec->pos, ec->cap, tst_e, sizeof(tst_e));
                    jz_early_imm = ec->pos;
                    ec->pos = zc_emit_u32_le(ec->rw, ec->pos, ec->cap, 0u);
                }
                static const uint8_t inc_back[] = { 0x49u, 0xFFu, 0xC7u, 0xE9u }; /* inc r15; jmp rel32 */
                ec->pos = zc_emit_bytes(ec->rw, ec->pos, ec->cap, inc_back, sizeof(inc_back));
                size_t back_imm = ec->pos;
                ec->pos = zc_emit_u32_le(ec->rw, ec->pos, ec->cap, 0u);
                size_t exit_pos = ec->pos;
                if (exit_pos == (size_t)-1) { ec->depth -= 1u; return -4; }
                zc_x64_patch_rel32(ec->rw, jae_imm, exit_pos);
                if (has_early) zc_x64_patch_rel32(ec->rw, jz_early_imm, exit_pos);
                zc_x64_patch_rel32(ec->rw, back_imm, loop_top);

                ec->pos = zc_emit_bytes(ec->rw, ec->pos, ec->cap, sv1, sizeof(sv1));
                ec->pos = zc_x64_st_slot(ec->rw, ec->pos, ec->cap, 0x85u, cur_acc_s);
                ec->pos = zc_x64_ld_slot(ec->rw, ec->pos, ec->cap, 0x85u, save_acc_s);
                ec->pos = zc_emit_bytes(ec->rw, ec->pos, ec->cap, st_rbx, sizeof(st_rbx));
                ec->pos = zc_x64_ld_slot(ec->rw, ec->pos, ec->cap, 0x85u, save_idx_s);
                static const uint8_t ld_r15[] = { 0x49u, 0x89u, 0xC7u };
                ec->pos = zc_emit_bytes(ec->rw, ec->pos, ec->cap, ld_r15, sizeof(ld_r15));
                ec->pos = zc_x64_ld_slot(ec->rw, ec->pos, ec->cap, 0x85u, cur_acc_s);
                ec->pos = zc_x64_st_slot(ec->rw, ec->pos, ec->cap, 0x85u, i);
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
                static const uint8_t init_r[] = {
                    0x41u, 0xB8u, 0x01u, 0x00u, 0x00u, 0x00u, /* mov r8d, 1 */
                    0x45u, 0x31u, 0xC9u,                      /* xor r9d, r9d */
                    0x49u, 0xBAu                              /* movabs r10, ma */
                };
                static const uint8_t init_b[] = { 0x49u, 0xBBu }; /* movabs r11, mb */
                ec->pos = zc_emit_bytes(ec->rw, ec->pos, ec->cap, init_r, sizeof(init_r));
                ec->pos = zc_emit_u64_le(ec->rw, ec->pos, ec->cap, ma);
                ec->pos = zc_emit_bytes(ec->rw, ec->pos, ec->cap, init_b, sizeof(init_b));
                ec->pos = zc_emit_u64_le(ec->rw, ec->pos, ec->cap, mb);
                ec->pos = zc_x64_ld_slot(ec->rw, ec->pos, ec->cap, 0x8Du, n.lhs); /* rcx = count */
                static const uint8_t chk0[] = { 0x48u, 0x85u, 0xC9u, 0x0Fu, 0x8Eu }; /* test rcx,rcx; jle done */
                ec->pos = zc_emit_bytes(ec->rw, ec->pos, ec->cap, chk0, sizeof(chk0));
                size_t jle_imm = ec->pos;
                ec->pos = zc_emit_u32_le(ec->rw, ec->pos, ec->cap, 0u);
                size_t loop_top = ec->pos;
                static const uint8_t odd[] = { 0xF6u, 0xC1u, 0x01u, 0x0Fu, 0x84u }; /* test cl,1; jz sq */
                ec->pos = zc_emit_bytes(ec->rw, ec->pos, ec->cap, odd, sizeof(odd));
                size_t jz_sq_imm = ec->pos;
                ec->pos = zc_emit_u32_le(ec->rw, ec->pos, ec->cap, 0u);
                static const uint8_t mul_r[] = {
                    0x4Cu, 0x89u, 0xC0u,       /* mov rax, r8 */
                    0x49u, 0x0Fu, 0xAFu, 0xC2u,/* imul rax, r10 */
                    0x4Cu, 0x89u, 0xC2u,       /* mov rdx, r8 */
                    0x49u, 0x0Fu, 0xAFu, 0xD3u,/* imul rdx, r11 */
                    0x4Cu, 0x01u, 0xCAu,       /* add rdx, r9 */
                    0x49u, 0x89u, 0xC0u,       /* mov r8, rax */
                    0x49u, 0x89u, 0xD1u        /* mov r9, rdx */
                };
                ec->pos = zc_emit_bytes(ec->rw, ec->pos, ec->cap, mul_r, sizeof(mul_r));
                size_t sq_pos = ec->pos;
                static const uint8_t shr_chk[] = { 0x48u, 0xD1u, 0xE9u, 0x0Fu, 0x84u }; /* shr rcx,1; jz done */
                ec->pos = zc_emit_bytes(ec->rw, ec->pos, ec->cap, shr_chk, sizeof(shr_chk));
                size_t jz_done_imm = ec->pos;
                ec->pos = zc_emit_u32_le(ec->rw, ec->pos, ec->cap, 0u);
                static const uint8_t sq_m[] = {
                    0x4Cu, 0x89u, 0xD0u,       /* mov rax, r10 */
                    0x49u, 0x0Fu, 0xAFu, 0xC2u,/* imul rax, r10 */
                    0x4Cu, 0x89u, 0xD2u,       /* mov rdx, r10 */
                    0x49u, 0x0Fu, 0xAFu, 0xD3u,/* imul rdx, r11 */
                    0x4Cu, 0x01u, 0xDAu,       /* add rdx, r11 */
                    0x49u, 0x89u, 0xC2u,       /* mov r10, rax */
                    0x49u, 0x89u, 0xD3u,       /* mov r11, rdx */
                    0xE9u                      /* jmp loop_top */
                };
                ec->pos = zc_emit_bytes(ec->rw, ec->pos, ec->cap, sq_m, sizeof(sq_m));
                size_t back_imm = ec->pos;
                ec->pos = zc_emit_u32_le(ec->rw, ec->pos, ec->cap, 0u);
                size_t done_pos = ec->pos;
                if (done_pos == (size_t)-1) { ec->depth -= 1u; return -4; }
                zc_x64_patch_rel32(ec->rw, jle_imm, done_pos);
                zc_x64_patch_rel32(ec->rw, jz_sq_imm, sq_pos);
                zc_x64_patch_rel32(ec->rw, jz_done_imm, done_pos);
                zc_x64_patch_rel32(ec->rw, back_imm, loop_top);
                static const uint8_t fin1[] = { 0x4Cu, 0x89u, 0xC0u, 0x48u, 0x0Fu, 0xAFu, 0x85u }; /* mov rax,r8; imul rax,[rbp+d] */
                static const uint8_t fin2[] = { 0x4Cu, 0x01u, 0xC8u }; /* add rax, r9 */
                ec->pos = zc_emit_bytes(ec->rw, ec->pos, ec->cap, fin1, sizeof(fin1));
                ec->pos = zc_x64_emit_d32(ec->rw, ec->pos, ec->cap, zc_x64_cap3_disp(n.rhs));
                ec->pos = zc_emit_bytes(ec->rw, ec->pos, ec->cap, fin2, sizeof(fin2));
                ec->pos = zc_x64_st_slot(ec->rw, ec->pos, ec->cap, 0x85u, i);
                break;
            }
            case ZCVID_CAP3_OP_MEM_LOAD: {
                static const uint8_t cmp_o[] = { 0x48u, 0x39u, 0xD0u, 0x0Fu, 0x83u }; /* cmp rax,rdx; jae oob */
                static const uint8_t ld_el[] = { 0x48u, 0x8Bu, 0x04u, 0xC2u, 0xE9u }; /* mov rax,[rdx+rax*8]; jmp ok */
                static const uint8_t z_rax[] = { 0x31u, 0xC0u };
                ec->pos = zc_x64_ld_slot(ec->rw, ec->pos, ec->cap, 0x85u, n.lhs);
                ec->pos = zc_x64_ld_r14_idx(ec->rw, ec->pos, ec->cap, n.region_id);
                ec->pos = zc_emit_bytes(ec->rw, ec->pos, ec->cap, cmp_o, sizeof(cmp_o));
                size_t jae_imm = ec->pos;
                ec->pos = zc_emit_u32_le(ec->rw, ec->pos, ec->cap, 0u);
                ec->pos = zc_x64_ld_r13_idx(ec->rw, ec->pos, ec->cap, n.region_id);
                ec->pos = zc_emit_bytes(ec->rw, ec->pos, ec->cap, ld_el, sizeof(ld_el));
                size_t jmp_imm = ec->pos;
                ec->pos = zc_emit_u32_le(ec->rw, ec->pos, ec->cap, 0u);
                size_t oob_pos = ec->pos;
                ec->pos = zc_emit_bytes(ec->rw, ec->pos, ec->cap, z_rax, sizeof(z_rax));
                size_t ok_pos = ec->pos;
                if (ok_pos == (size_t)-1) { ec->depth -= 1u; return -4; }
                zc_x64_patch_rel32(ec->rw, jae_imm, oob_pos);
                zc_x64_patch_rel32(ec->rw, jmp_imm, ok_pos);
                ec->pos = zc_x64_st_slot(ec->rw, ec->pos, ec->cap, 0x85u, i);
                break;
            }
            case ZCVID_CAP3_OP_MEM_STORE: {
                static const uint8_t cmp_o[] = { 0x48u, 0x39u, 0xD0u, 0x0Fu, 0x83u };
                static const uint8_t st_el[] = { 0x48u, 0x89u, 0x0Cu, 0xC2u }; /* mov [rdx+rax*8], rcx */
                ec->pos = zc_x64_ld_slot(ec->rw, ec->pos, ec->cap, 0x85u, n.lhs);
                ec->pos = zc_x64_ld_slot(ec->rw, ec->pos, ec->cap, 0x8Du, n.rhs);
                ec->pos = zc_x64_ld_r14_idx(ec->rw, ec->pos, ec->cap, n.region_id);
                ec->pos = zc_emit_bytes(ec->rw, ec->pos, ec->cap, cmp_o, sizeof(cmp_o));
                size_t jae_imm = ec->pos;
                ec->pos = zc_emit_u32_le(ec->rw, ec->pos, ec->cap, 0u);
                ec->pos = zc_x64_ld_r13_idx(ec->rw, ec->pos, ec->cap, n.region_id);
                ec->pos = zc_emit_bytes(ec->rw, ec->pos, ec->cap, st_el, sizeof(st_el));
                size_t skip_pos = ec->pos;
                if (skip_pos == (size_t)-1) { ec->depth -= 1u; return -4; }
                zc_x64_patch_rel32(ec->rw, jae_imm, skip_pos);
                ec->pos = zc_x64_st_slot(ec->rw, ec->pos, ec->cap, 0x8Du, i);
                break;
            }
            case ZCVID_CAP3_OP_SILICON_OP:
                if (((uint32_t)n.aux & ZCVID_CAP3_EFF_BARRIER) != 0u) {
                    static const uint8_t mf[] = { 0x0Fu, 0xAEu, 0xF0u }; /* mfence */
                    ec->pos = zc_emit_bytes(ec->rw, ec->pos, ec->cap, mf, sizeof(mf));
                } else {
                    static const uint8_t np[] = { 0x90u };
                    ec->pos = zc_emit_bytes(ec->rw, ec->pos, ec->cap, np, sizeof(np));
                }
                if ((n.node_flags & 1u) != 0u) {
                    ec->pos = zc_x64_ld_slot(ec->rw, ec->pos, ec->cap, 0x85u, n.lhs);
                } else {
                    static const uint8_t mv[] = { 0x48u, 0xB8u };
                    ec->pos = zc_emit_bytes(ec->rw, ec->pos, ec->cap, mv, sizeof(mv));
                    ec->pos = zc_emit_u64_le(ec->rw, ec->pos, ec->cap, zc_cap3_u64_from_i64(n.imm));
                }
                ec->pos = zc_x64_st_slot(ec->rw, ec->pos, ec->cap, 0x85u, i);
                break;
            case ZCVID_CAP3_OP_LAMBDA_CALL: {
                if (ec->scratch_next + 1u > 32u) { ec->depth -= 1u; return -4; }
                uint32_t arg_slot = ec->scratch_base + ec->scratch_next++;
                uint32_t prev_p0 = ec->param0_slot;
                ec->pos = zc_x64_ld_slot(ec->rw, ec->pos, ec->cap, 0x85u, n.lhs);
                ec->pos = zc_x64_st_slot(ec->rw, ec->pos, ec->cap, 0x85u, arg_slot);
                ec->param0_slot = arg_slot;
                uint32_t h_res = 0u;
                int rc = zc_x64_emit_region(ec, n.aux, &h_res);
                ec->param0_slot = prev_p0;
                ec->scratch_next -= 1u;
                if (rc != 0) { ec->depth -= 1u; return rc; }
                ec->pos = zc_x64_ld_slot(ec->rw, ec->pos, ec->cap, 0x85u, h_res);
                ec->pos = zc_x64_st_slot(ec->rw, ec->pos, ec->cap, 0x85u, i);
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

static inline int zc_cap3_compile_native(
    const uint8_t *buf,
    size_t len,
    uint32_t granted_caps,
    uint32_t granted_silicon_effects,
    ZcDualCodeArena *arena,
    ZcCap3NativeFn *fn_out,
    size_t *code_bytes_out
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
    uint64_t frame_bytes = (((uint64_t)total_slots * 8u) + 15u) & ~UINT64_C(15);
    size_t pos = 0u;
    pos = zc_emit_u32_le(rw, pos, cap, 0xA9BC7BFDu); /* stp x29, x30, [sp, #-64]! */
    pos = zc_emit_u32_le(rw, pos, cap, 0xA90153F3u); /* stp x19, x20, [sp, #16] */
    pos = zc_emit_u32_le(rw, pos, cap, 0xA9025BF5u); /* stp x21, x22, [sp, #32] */
    pos = zc_emit_u32_le(rw, pos, cap, 0xA90363F7u); /* stp x23, x24, [sp, #48] */
    pos = zc_emit_u32_le(rw, pos, cap, 0x910003FDu); /* mov x29, sp */
    pos = zc_emit_u32_le(rw, pos, cap, zc_arm64_mov_reg(19u, 0u));
    pos = zc_emit_u32_le(rw, pos, cap, zc_arm64_mov_reg(20u, 1u));
    pos = zc_emit_u32_le(rw, pos, cap, zc_arm64_mov_reg(21u, 2u));
    pos = zc_emit_u32_le(rw, pos, cap, zc_arm64_movz(23u, 0u, 0u));
    pos = zc_emit_u32_le(rw, pos, cap, zc_arm64_movz(24u, 0u, 0u));
    if (frame_bytes <= 4095u) {
        pos = zc_emit_u32_le(rw, pos, cap, 0xD10003FFu | ((uint32_t)frame_bytes << 10u));
    } else {
        pos = zc_a64_mov_imm64(rw, pos, cap, 9u, frame_bytes);
        pos = zc_emit_u32_le(rw, pos, cap, 0xCB2963FFu); /* sub sp, sp, x9 */
    }
    pos = zc_emit_u32_le(rw, pos, cap, 0x910003F6u); /* mov x22, sp (ADD x22, sp, #0) */

    ZcA64EmitCtx ec;
    ec.buf = buf;
    ec.h = &h;
    ec.regs = regs;
    ec.rw = rw;
    ec.cap = cap;
    ec.pos = pos;
    ec.param0_slot = UINT32_MAX;
    ec.scratch_base = (uint32_t)h.node_count;
    ec.scratch_next = 0u;
    ec.depth = 0u;

    uint32_t res_slot = 0u;
    rc = zc_a64_emit_region(&ec, h.entry_region, &res_slot);
    if (rc != 0) return rc;
    ec.pos = zc_a64_ld_slot(rw, ec.pos, cap, 0u, res_slot);
    ec.pos = zc_emit_u32_le(rw, ec.pos, cap, 0x910003BFu); /* mov sp, x29 */
    ec.pos = zc_emit_u32_le(rw, ec.pos, cap, 0xA94363F7u); /* ldp x23, x24, [sp, #48] */
    ec.pos = zc_emit_u32_le(rw, ec.pos, cap, 0xA9425BF5u); /* ldp x21, x22, [sp, #32] */
    ec.pos = zc_emit_u32_le(rw, ec.pos, cap, 0xA94153F3u); /* ldp x19, x20, [sp, #16] */
    ec.pos = zc_emit_u32_le(rw, ec.pos, cap, 0xA8C47BFDu); /* ldp x29, x30, [sp], #64 */
    ec.pos = zc_emit_u32_le(rw, ec.pos, cap, zc_arm64_ret());
    if (ec.pos == (size_t)-1) return -4;

    zc_dual_emit_flush(arena, start_off, ec.pos);
    arena->cursor = start_off + ec.pos;
    arena->emit_count += 1u;
    if (code_bytes_out) *code_bytes_out = ec.pos;
    const void *rx_entry = (const void *)(arena->rx_base + start_off);
    ZcCap3NativeFn fn = NULL;
    memcpy(&fn, &rx_entry, sizeof(fn));
    *fn_out = fn;
    return 0;

#elif defined(__x86_64__) || defined(_M_X64)
    static const uint8_t pro[] = {
        0x55u, 0x48u, 0x89u, 0xE5u,             /* push rbp; mov rbp, rsp */
        0x53u,                                  /* push rbx */
        0x41u, 0x54u, 0x41u, 0x55u,             /* push r12; push r13 */
        0x41u, 0x56u, 0x41u, 0x57u,             /* push r14; push r15 */
        0x48u, 0x81u, 0xECu                     /* sub rsp, imm32 */
    };
    uint32_t frame = (((total_slots * 8u) + 15u) & ~15u) + 8u;
    size_t pos = zc_emit_bytes(rw, 0u, cap, pro, sizeof(pro));
    pos = zc_emit_u32_le(rw, pos, cap, frame);
#  if defined(_WIN32)
    static const uint8_t args[] = {
        0x49u, 0x89u, 0xCCu, /* r12 = rcx */
        0x49u, 0x89u, 0xD5u, /* r13 = rdx */
        0x4Du, 0x89u, 0xC6u, /* r14 = r8 */
        0x31u, 0xDBu,        /* xor ebx, ebx */
        0x45u, 0x31u, 0xFFu  /* xor r15d, r15d */
    };
#  else
    static const uint8_t args[] = {
        0x49u, 0x89u, 0xFCu, /* r12 = rdi */
        0x49u, 0x89u, 0xF5u, /* r13 = rsi */
        0x49u, 0x89u, 0xD6u, /* r14 = rdx */
        0x31u, 0xDBu,        /* xor ebx, ebx */
        0x45u, 0x31u, 0xFFu  /* xor r15d, r15d */
    };
#  endif
    pos = zc_emit_bytes(rw, pos, cap, args, sizeof(args));

    ZcX64EmitCtx ec;
    ec.buf = buf;
    ec.h = &h;
    ec.regs = regs;
    ec.rw = rw;
    ec.cap = cap;
    ec.pos = pos;
    ec.param0_slot = UINT32_MAX;
    ec.scratch_base = (uint32_t)h.node_count;
    ec.scratch_next = 0u;
    ec.depth = 0u;

    uint32_t res_slot = 0u;
    rc = zc_x64_emit_region(&ec, h.entry_region, &res_slot);
    if (rc != 0) return rc;
    ec.pos = zc_x64_ld_slot(rw, ec.pos, cap, 0x85u, res_slot);
    static const uint8_t epi[] = {
        0x48u, 0x8Du, 0x65u, 0xD8u, /* lea rsp, [rbp - 40] */
        0x41u, 0x5Fu, 0x41u, 0x5Eu, /* pop r15; pop r14 */
        0x41u, 0x5Du, 0x41u, 0x5Cu, /* pop r13; pop r12 */
        0x5Bu, 0x5Du, 0xC3u         /* pop rbx; pop rbp; ret */
    };
    ec.pos = zc_emit_bytes(rw, ec.pos, cap, epi, sizeof(epi));
    if (ec.pos == (size_t)-1) return -4;

    zc_dual_emit_flush(arena, start_off, ec.pos);
    arena->cursor = start_off + ec.pos;
    arena->emit_count += 1u;
    if (code_bytes_out) *code_bytes_out = ec.pos;
    const void *rx_entry = (const void *)(arena->rx_base + start_off);
    ZcCap3NativeFn fn = NULL;
    memcpy(&fn, &rx_entry, sizeof(fn));
    *fn_out = fn;
    return 0;
#else
    (void)h; (void)regs; (void)total_slots;
    return -6;
#endif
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
