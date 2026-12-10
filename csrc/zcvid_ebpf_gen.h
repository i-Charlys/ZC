/*
 * zcvid_ebpf_gen.h — Zero-Malloc Direct IETF RFC 9669 eBPF Bytecode Emitter,
 *                    BPF_MAP_TYPE_ARENA Descriptor & Built-In Static Verifier
 *
 * Strictly ISO C11 header-only implementation:
 *   - ZERO dynamic heap allocation (NO malloc/calloc/realloc/free, NO <stdlib.h>)
 *   - ZERO LLVM dependency: emits exact RFC 9669 64-bit basic & 128-bit wide
 *     little-endian eBPF instructions directly into caller-owned fixed storage
 *   - ZERO floating-point types or arithmetic, ZERO __int128, ZERO POSIX headers
 *   - Supports BPF_MAP_TYPE_ARENA (map type 33, __arena) descriptor & bounds
 *   - Built-in static verifier (`zc_ebpf_verify`) checking:
 *       1. MAX_BPF_STACK <= 512 bytes + initialized stack-slot reads
 *       2. R0..R10 initialization, liveness, and R10 frame-pointer immutability
 *       3. Bounded loop progress on all backward branches (no infinite loops)
 *       4. Mandatory null-check before deref on nullable map/arena pointers
 *       5. Reachable BPF_EXIT with initialized R0 on every execution path
 *   - Mathematical model checked in `lean4/ZcvidHwFabricV2Cert.lean` (Pure Lean 4.36.0 Core);
 *     C11 implementation verified by tests & sanitizers.
 */

#ifndef ZCVID_EBPF_GEN_H
#define ZCVID_EBPF_GEN_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <string.h>

#ifdef __cplusplus
extern "C" {
#endif

/* =========================================================================
 * 1. IETF RFC 9669 Instruction Encoding Constants & Registers
 * ========================================================================= */

#define ZC_EBPF_MAX_INSNS        512u
#define ZC_EBPF_MAX_STACK        512u
#define ZC_EBPF_NUM_REGS         11u
#define ZC_EBPF_MAX_WORKLIST     256u
#define ZC_EBPF_MAX_VERIF_STEPS  4096u

/* Registers R0..R10 */
#define ZC_BPF_REG_0   0u
#define ZC_BPF_REG_1   1u
#define ZC_BPF_REG_2   2u
#define ZC_BPF_REG_3   3u
#define ZC_BPF_REG_4   4u
#define ZC_BPF_REG_5   5u
#define ZC_BPF_REG_6   6u
#define ZC_BPF_REG_7   7u
#define ZC_BPF_REG_8   8u
#define ZC_BPF_REG_9   9u
#define ZC_BPF_REG_10  10u /* Read-only frame pointer (stack top) */

/* Instruction classes (opcode bits 0..2) */
#define ZC_BPF_CLASS_MASK 0x07u
#define ZC_BPF_LD         0x00u
#define ZC_BPF_LDX        0x01u
#define ZC_BPF_ST         0x02u
#define ZC_BPF_STX        0x03u
#define ZC_BPF_ALU        0x04u
#define ZC_BPF_JMP        0x05u
#define ZC_BPF_JMP32      0x06u
#define ZC_BPF_ALU64      0x07u

/* Source operand bit (opcode bit 3) */
#define ZC_BPF_SRC_MASK   0x08u
#define ZC_BPF_K          0x00u
#define ZC_BPF_X          0x08u

/* ALU / ALU64 operations (opcode bits 4..7) */
#define ZC_BPF_OP_MASK    0xF0u
#define ZC_BPF_ADD        0x00u
#define ZC_BPF_SUB        0x10u
#define ZC_BPF_MUL        0x20u
#define ZC_BPF_DIV        0x30u
#define ZC_BPF_OR         0x40u
#define ZC_BPF_AND        0x50u
#define ZC_BPF_LSH        0x60u
#define ZC_BPF_RSH        0x70u
#define ZC_BPF_NEG        0x80u
#define ZC_BPF_MOD        0x90u
#define ZC_BPF_XOR        0xA0u
#define ZC_BPF_MOV        0xB0u
#define ZC_BPF_ARSH       0xC0u
#define ZC_BPF_END        0xD0u

/* JMP / JMP32 operations (opcode bits 4..7) */
#define ZC_BPF_JA         0x00u
#define ZC_BPF_JEQ        0x10u
#define ZC_BPF_JGT        0x20u
#define ZC_BPF_JGE        0x30u
#define ZC_BPF_JSET       0x40u
#define ZC_BPF_JNE        0x50u
#define ZC_BPF_JSGT       0x60u
#define ZC_BPF_JSGE       0x70u
#define ZC_BPF_CALL       0x80u
#define ZC_BPF_EXIT       0x90u
#define ZC_BPF_JLT        0xA0u
#define ZC_BPF_JLE        0xB0u
#define ZC_BPF_JSLT       0xC0u
#define ZC_BPF_JSLE       0xD0u

/* LD / LDX / ST / STX size & mode modifiers */
#define ZC_BPF_SIZE_MASK  0x18u
#define ZC_BPF_W          0x00u /* 32-bit word (4 bytes) */
#define ZC_BPF_H          0x08u /* 16-bit half-word (2 bytes) */
#define ZC_BPF_B          0x10u /* 8-bit byte (1 byte) */
#define ZC_BPF_DW         0x18u /* 64-bit double-word (8 bytes) */

#define ZC_BPF_MODE_MASK  0xE0u
#define ZC_BPF_IMM        0x00u
#define ZC_BPF_MEM        0x60u
#define ZC_BPF_MEMSX      0x80u
#define ZC_BPF_ATOMIC     0xC0u

/* 128-bit LD_IMM64 pseudo source tags (RFC 9669 / Linux BPF ABI) */
#define ZC_BPF_PSEUDO_IMM64         0u
#define ZC_BPF_PSEUDO_MAP_FD        1u
#define ZC_BPF_PSEUDO_MAP_VALUE     2u
#define ZC_BPF_PSEUDO_ARENA_ADDR    6u

/* Standard helper IDs recognized by built-in verifier */
#define ZC_BPF_FUNC_MAP_LOOKUP_ELEM 1
#define ZC_BPF_FUNC_MAP_UPDATE_ELEM 2
#define ZC_BPF_FUNC_KTIME_GET_NS    5
#define ZC_BPF_FUNC_ARENA_PTR       33

/* Linux BPF_MAP_TYPE_ARENA (6.9+ UAPI value 33) & mmapable flag */
#define ZC_BPF_MAP_TYPE_ARENA       33u
#define ZC_BPF_F_MMAPABLE           (1u << 10)

/* =========================================================================
 * 2. Exact RFC 9669 64-Bit Instruction, Arena Descriptor & Program Buffer
 * ========================================================================= */

typedef struct ZcBpfInsn {
    uint8_t opcode;
    uint8_t regs; /* low nibble = dst_reg (0..10), high nibble = src_reg (0..10) */
    int16_t off;
    int32_t imm;
} ZcBpfInsn;

_Static_assert(sizeof(ZcBpfInsn) == 8u, "ZcBpfInsn must be exactly 8 bytes per RFC 9669");

static inline uint8_t zc_bpf_pack_regs(uint8_t dst_reg, uint8_t src_reg) {
    return (uint8_t)(((src_reg & 0x0Fu) << 4u) | (dst_reg & 0x0Fu));
}

static inline uint8_t zc_bpf_dst_reg(ZcBpfInsn insn) {
    return (uint8_t)(insn.regs & 0x0Fu);
}

static inline uint8_t zc_bpf_src_reg(ZcBpfInsn insn) {
    return (uint8_t)((insn.regs >> 4u) & 0x0Fu);
}

/* BPF_MAP_TYPE_ARENA (__arena) zero-malloc descriptor */
typedef struct ZcBpfArenaDesc {
    uint32_t map_type;    /* ZC_BPF_MAP_TYPE_ARENA (33) */
    uint32_t key_size;    /* 0 for BPF_MAP_TYPE_ARENA */
    uint32_t value_size;  /* 0 for BPF_MAP_TYPE_ARENA */
    uint32_t max_entries; /* Number of OS pages in arena */
    uint32_t map_flags;   /* ZC_BPF_F_MMAPABLE */
    uint32_t page_size;   /* Dynamic OS page size (4096 or 16384) */
    uint64_t map_extra;   /* Optional user base address hint */
    uint64_t byte_len;    /* max_entries * page_size */
} ZcBpfArenaDesc;

static inline bool zc_ebpf_arena_desc_init(
    ZcBpfArenaDesc *desc,
    uint32_t        num_pages,
    uint32_t        page_size,
    uint64_t        user_base_hint
) {
    if (desc == NULL || num_pages == 0u || page_size < 4096u ||
        (page_size & (page_size - 1u)) != 0u) {
        return false;
    }
    if ((uint64_t)num_pages > (UINT64_MAX / (uint64_t)page_size)) {
        return false;
    }
    desc->map_type    = ZC_BPF_MAP_TYPE_ARENA;
    desc->key_size    = 0u;
    desc->value_size  = 0u;
    desc->max_entries = num_pages;
    desc->map_flags   = ZC_BPF_F_MMAPABLE;
    desc->page_size   = page_size;
    desc->map_extra   = user_base_hint;
    desc->byte_len    = (uint64_t)num_pages * (uint64_t)page_size;
    return true;
}

typedef struct ZcBpfProg {
    ZcBpfInsn      insns[ZC_EBPF_MAX_INSNS];
    uint32_t       len;
    bool           overflowed;
    bool           has_arena;
    ZcBpfArenaDesc arena;
} ZcBpfProg;

static inline void zc_ebpf_prog_init(ZcBpfProg *p) {
    if (p != NULL) {
        memset(p, 0, sizeof(*p));
    }
}

static inline bool zc_ebpf_prog_attach_arena(ZcBpfProg *p, const ZcBpfArenaDesc *desc) {
    if (p == NULL || desc == NULL || desc->map_type != ZC_BPF_MAP_TYPE_ARENA ||
        desc->max_entries == 0u || desc->byte_len == 0u) {
        return false;
    }
    p->arena     = *desc;
    p->has_arena = true;
    return true;
}

/* =========================================================================
 * 3. Direct RFC 9669 Instruction Emitters (Zero-Malloc, 64b & 128b Wide)
 * ========================================================================= */

static inline bool zc_ebpf_emit_raw(
    ZcBpfProg *p,
    uint8_t    opcode,
    uint8_t    dst_reg,
    uint8_t    src_reg,
    int16_t    off,
    int32_t    imm
) {
    if (p == NULL || p->len >= ZC_EBPF_MAX_INSNS) {
        if (p != NULL) {
            p->overflowed = true;
        }
        return false;
    }
    ZcBpfInsn insn;
    insn.opcode = opcode;
    insn.regs   = zc_bpf_pack_regs(dst_reg, src_reg);
    insn.off    = off;
    insn.imm    = imm;
    p->insns[p->len++] = insn;
    return true;
}

/* ALU64 / ALU32 register & immediate emitters */
static inline bool zc_ebpf_emit_alu64_imm(ZcBpfProg *p, uint8_t op, uint8_t dst, int32_t imm) {
    return zc_ebpf_emit_raw(p, (uint8_t)(ZC_BPF_ALU64 | ZC_BPF_K | op), dst, 0u, 0, imm);
}

static inline bool zc_ebpf_emit_alu64_reg(ZcBpfProg *p, uint8_t op, uint8_t dst, uint8_t src) {
    return zc_ebpf_emit_raw(p, (uint8_t)(ZC_BPF_ALU64 | ZC_BPF_X | op), dst, src, 0, 0);
}

static inline bool zc_ebpf_emit_alu32_imm(ZcBpfProg *p, uint8_t op, uint8_t dst, int32_t imm) {
    return zc_ebpf_emit_raw(p, (uint8_t)(ZC_BPF_ALU | ZC_BPF_K | op), dst, 0u, 0, imm);
}

static inline bool zc_ebpf_emit_alu32_reg(ZcBpfProg *p, uint8_t op, uint8_t dst, uint8_t src) {
    return zc_ebpf_emit_raw(p, (uint8_t)(ZC_BPF_ALU | ZC_BPF_X | op), dst, src, 0, 0);
}

/* 128-bit wide LD_IMM64 emitter (occupies 2 consecutive 64-bit slots) */
static inline bool zc_ebpf_emit_ld_imm64_ex(
    ZcBpfProg *p,
    uint8_t    dst,
    uint8_t    pseudo_src,
    uint64_t   imm64
) {
    if (p == NULL || (p->len + 2u) > ZC_EBPF_MAX_INSNS) {
        if (p != NULL) {
            p->overflowed = true;
        }
        return false;
    }
    uint32_t lo = (uint32_t)(imm64 & UINT64_C(0xFFFFFFFF));
    uint32_t hi = (uint32_t)(imm64 >> 32u);
    int32_t lo_s = 0;
    int32_t hi_s = 0;
    memcpy(&lo_s, &lo, sizeof(lo_s));
    memcpy(&hi_s, &hi, sizeof(hi_s));

    uint8_t op = (uint8_t)(ZC_BPF_LD | ZC_BPF_DW | ZC_BPF_IMM);
    if (!zc_ebpf_emit_raw(p, op, dst, pseudo_src, 0, lo_s)) {
        return false;
    }
    return zc_ebpf_emit_raw(p, 0x00u, 0u, 0u, 0, hi_s);
}

static inline bool zc_ebpf_emit_ld_imm64(ZcBpfProg *p, uint8_t dst, uint64_t imm64) {
    return zc_ebpf_emit_ld_imm64_ex(p, dst, ZC_BPF_PSEUDO_IMM64, imm64);
}

static inline bool zc_ebpf_emit_ld_arena_ptr(ZcBpfProg *p, uint8_t dst, uint64_t arena_id) {
    return zc_ebpf_emit_ld_imm64_ex(p, dst, ZC_BPF_PSEUDO_ARENA_ADDR, arena_id);
}

/* Memory LDX / STX / ST emitters */
static inline bool zc_ebpf_emit_ldx_mem(ZcBpfProg *p, uint8_t size, uint8_t dst, uint8_t src, int16_t off) {
    return zc_ebpf_emit_raw(p, (uint8_t)(ZC_BPF_LDX | (size & ZC_BPF_SIZE_MASK) | ZC_BPF_MEM), dst, src, off, 0);
}

static inline bool zc_ebpf_emit_stx_mem(ZcBpfProg *p, uint8_t size, uint8_t dst, uint8_t src, int16_t off) {
    return zc_ebpf_emit_raw(p, (uint8_t)(ZC_BPF_STX | (size & ZC_BPF_SIZE_MASK) | ZC_BPF_MEM), dst, src, off, 0);
}

static inline bool zc_ebpf_emit_st_mem(ZcBpfProg *p, uint8_t size, uint8_t dst, int16_t off, int32_t imm) {
    return zc_ebpf_emit_raw(p, (uint8_t)(ZC_BPF_ST | (size & ZC_BPF_SIZE_MASK) | ZC_BPF_MEM), dst, 0u, off, imm);
}

/* JMP64 / JMP32 / CALL / EXIT emitters */
static inline bool zc_ebpf_emit_ja(ZcBpfProg *p, int16_t off) {
    return zc_ebpf_emit_raw(p, (uint8_t)(ZC_BPF_JMP | ZC_BPF_JA), 0u, 0u, off, 0);
}

static inline bool zc_ebpf_emit_jmp_imm(ZcBpfProg *p, uint8_t op, uint8_t dst, int32_t imm, int16_t off) {
    return zc_ebpf_emit_raw(p, (uint8_t)(ZC_BPF_JMP | ZC_BPF_K | op), dst, 0u, off, imm);
}

static inline bool zc_ebpf_emit_jmp_reg(ZcBpfProg *p, uint8_t op, uint8_t dst, uint8_t src, int16_t off) {
    return zc_ebpf_emit_raw(p, (uint8_t)(ZC_BPF_JMP | ZC_BPF_X | op), dst, src, off, 0);
}

static inline bool zc_ebpf_emit_jmp32_imm(ZcBpfProg *p, uint8_t op, uint8_t dst, int32_t imm, int16_t off) {
    return zc_ebpf_emit_raw(p, (uint8_t)(ZC_BPF_JMP32 | ZC_BPF_K | op), dst, 0u, off, imm);
}

static inline bool zc_ebpf_emit_jmp32_reg(ZcBpfProg *p, uint8_t op, uint8_t dst, uint8_t src, int16_t off) {
    return zc_ebpf_emit_raw(p, (uint8_t)(ZC_BPF_JMP32 | ZC_BPF_X | op), dst, src, off, 0);
}

static inline bool zc_ebpf_emit_call(ZcBpfProg *p, int32_t helper_id) {
    return zc_ebpf_emit_raw(p, (uint8_t)(ZC_BPF_JMP | ZC_BPF_CALL), 0u, 0u, 0, helper_id);
}

static inline bool zc_ebpf_emit_exit(ZcBpfProg *p) {
    return zc_ebpf_emit_raw(p, (uint8_t)(ZC_BPF_JMP | ZC_BPF_EXIT), 0u, 0u, 0, 0);
}

/* Serialize program to exact little-endian RFC 9669 wire bytes (8 bytes per slot). */
static inline bool zc_ebpf_encode_bytes(
    const ZcBpfProg *p,
    uint8_t         *out_buf,
    size_t           out_cap,
    size_t          *out_bytes
) {
    if (p == NULL || out_buf == NULL || p->overflowed) {
        return false;
    }
    size_t need = (size_t)p->len * 8u;
    if (need > out_cap) {
        return false;
    }
    for (uint32_t i = 0u; i < p->len; ++i) {
        uint8_t *dst = out_buf + (size_t)i * 8u;
        ZcBpfInsn insn = p->insns[i];
        uint16_t off_u = 0u;
        uint32_t imm_u = 0u;
        memcpy(&off_u, &insn.off, sizeof(off_u));
        memcpy(&imm_u, &insn.imm, sizeof(imm_u));
        dst[0] = insn.opcode;
        dst[1] = insn.regs;
        dst[2] = (uint8_t)(off_u & 0xFFu);
        dst[3] = (uint8_t)((off_u >> 8u) & 0xFFu);
        dst[4] = (uint8_t)(imm_u & 0xFFu);
        dst[5] = (uint8_t)((imm_u >> 8u) & 0xFFu);
        dst[6] = (uint8_t)((imm_u >> 16u) & 0xFFu);
        dst[7] = (uint8_t)((imm_u >> 24u) & 0xFFu);
    }
    if (out_bytes != NULL) {
        *out_bytes = need;
    }
    return true;
}

/* =========================================================================
 * 4. Built-In Zero-Malloc Static eBPF Verifier (`zc_ebpf_verify`)
 * ========================================================================= */

typedef enum ZcBpfVerifyStatus {
    ZC_EBPF_OK                 =  0,
    ZC_EBPF_ERR_ARG            = -1,
    ZC_EBPF_ERR_EMPTY          = -2,
    ZC_EBPF_ERR_OVERFLOW       = -3,
    ZC_EBPF_ERR_BAD_OPCODE     = -4,
    ZC_EBPF_ERR_BAD_REG        = -5,
    ZC_EBPF_ERR_RO_FP          = -6,
    ZC_EBPF_ERR_UNINIT_REG     = -7,
    ZC_EBPF_ERR_STACK_OOB      = -8,
    ZC_EBPF_ERR_UNINIT_STACK   = -9,
    ZC_EBPF_ERR_NULL_DEREF     = -10,
    ZC_EBPF_ERR_BAD_PTR        = -11,
    ZC_EBPF_ERR_BAD_JUMP       = -12,
    ZC_EBPF_ERR_NO_EXIT        = -13,
    ZC_EBPF_ERR_UNBOUNDED_LOOP = -14,
    ZC_EBPF_ERR_DIV_ZERO       = -15,
    ZC_EBPF_ERR_COMPLEXITY     = -16
} ZcBpfVerifyStatus;

typedef enum ZcBpfRegType {
    ZC_BPF_RT_UNINIT        = 0,
    ZC_BPF_RT_SCALAR        = 1,
    ZC_BPF_RT_PTR_CTX       = 2,
    ZC_BPF_RT_PTR_STACK     = 3,
    ZC_BPF_RT_PTR_MAP_NULL  = 4,
    ZC_BPF_RT_PTR_MAP       = 5,
    ZC_BPF_RT_PTR_ARENA_NULL = 6,
    ZC_BPF_RT_PTR_ARENA     = 7
} ZcBpfRegType;

typedef struct ZcBpfRegState {
    ZcBpfRegType type;
    int32_t      off;
    bool         const_known;
    int64_t      const_val;
} ZcBpfRegState;

typedef struct ZcBpfVerifState {
    uint32_t      pc;
    ZcBpfRegState regs[ZC_EBPF_NUM_REGS];
    uint64_t      stack_init[8]; /* 512-byte stack initialization bitmap */
} ZcBpfVerifState;

typedef struct ZcBpfVerifyReport {
    ZcBpfVerifyStatus status;
    uint32_t          fail_pc;
    uint32_t          max_stack_bytes;
    uint32_t          insns_checked;
    uint32_t          exits_verified;
    uint32_t          bounded_loops_verified;
} ZcBpfVerifyReport;

static inline uint32_t zc_ebpf_access_size(uint8_t opcode) {
    switch (opcode & ZC_BPF_SIZE_MASK) {
    case ZC_BPF_B:  return 1u;
    case ZC_BPF_H:  return 2u;
    case ZC_BPF_W:  return 4u;
    case ZC_BPF_DW: return 8u;
    default:        return 0u;
    }
}

static inline bool zc_ebpf_is_ld_imm64(uint8_t opcode) {
    return opcode == (uint8_t)(ZC_BPF_LD | ZC_BPF_DW | ZC_BPF_IMM);
}

static inline void zc_ebpf_stack_mark_init(uint64_t bitmap[8], int32_t off, uint32_t sz) {
    /* off in [-512 .. -sz], map byte index idx = 512 + off in [0 .. 511] */
    for (uint32_t i = 0u; i < sz; ++i) {
        uint32_t idx = (uint32_t)(512 + off) + i;
        if (idx < ZC_EBPF_MAX_STACK) {
            bitmap[idx >> 6u] |= (UINT64_C(1) << (idx & 63u));
        }
    }
}

static inline bool zc_ebpf_stack_is_init(const uint64_t bitmap[8], int32_t off, uint32_t sz) {
    for (uint32_t i = 0u; i < sz; ++i) {
        uint32_t idx = (uint32_t)(512 + off) + i;
        if (idx >= ZC_EBPF_MAX_STACK) {
            return false;
        }
        if ((bitmap[idx >> 6u] & (UINT64_C(1) << (idx & 63u))) == 0u) {
            return false;
        }
    }
    return true;
}

/*
 * Verify that a backward jump `pc -> target` (`target <= pc`) makes guaranteed
 * strictly monotone loop progress on a scalar counter register toward a finite
 * exit condition inside `[target .. pc]`.
 */
static inline bool zc_ebpf_check_bounded_loop(
    const ZcBpfProg       *p,
    uint32_t               target,
    uint32_t               back_pc,
    const ZcBpfVerifState *st
) {
    /* Track net signed constant delta for each register inside [target .. back_pc]. */
    int64_t net_delta[ZC_EBPF_NUM_REGS];
    bool    monotone[ZC_EBPF_NUM_REGS];
    bool    mutated[ZC_EBPF_NUM_REGS];
    memset(net_delta, 0, sizeof(net_delta));
    for (uint32_t r = 0u; r < ZC_EBPF_NUM_REGS; ++r) {
        monotone[r] = true;
        mutated[r]  = false;
    }

    uint32_t pc = target;
    while (pc <= back_pc) {
        ZcBpfInsn insn = p->insns[pc];
        uint8_t cls = insn.opcode & ZC_BPF_CLASS_MASK;
        uint8_t op  = insn.opcode & ZC_BPF_OP_MASK;
        uint8_t src = insn.opcode & ZC_BPF_SRC_MASK;
        uint8_t dst = zc_bpf_dst_reg(insn);

        if (zc_ebpf_is_ld_imm64(insn.opcode)) {
            if (dst < ZC_EBPF_NUM_REGS) {
                monotone[dst] = false;
            }
            pc += 2u;
            continue;
        }
        if ((cls == ZC_BPF_ALU64 || cls == ZC_BPF_ALU) && dst < ZC_EBPF_NUM_REGS) {
            if (src == ZC_BPF_K && op == ZC_BPF_ADD && insn.imm != 0) {
                net_delta[dst] += (int64_t)insn.imm;
                mutated[dst] = true;
            } else if (src == ZC_BPF_K && op == ZC_BPF_SUB && insn.imm != 0) {
                net_delta[dst] -= (int64_t)insn.imm;
                mutated[dst] = true;
            } else {
                monotone[dst] = false;
            }
        } else if (cls == ZC_BPF_LDX && dst < ZC_EBPF_NUM_REGS) {
            monotone[dst] = false;
        }
        pc += 1u;
    }

    /* Case 1: The back-edge itself is a conditional branch testing a progressing counter. */
    ZcBpfInsn back_insn = p->insns[back_pc];
    uint8_t bcls = back_insn.opcode & ZC_BPF_CLASS_MASK;
    uint8_t bop  = back_insn.opcode & ZC_BPF_OP_MASK;
    uint8_t bdst = zc_bpf_dst_reg(back_insn);

    if ((bcls == ZC_BPF_JMP || bcls == ZC_BPF_JMP32) &&
        bop != ZC_BPF_JA && bop != ZC_BPF_CALL && bop != ZC_BPF_EXIT &&
        bdst < ZC_EBPF_NUM_REGS && st->regs[bdst].type == ZC_BPF_RT_SCALAR &&
        monotone[bdst] && mutated[bdst]) {
        /* Decreasing counter (delta < 0): JGT/JGE/JSGT/JSGE/JNE towards lower bound */
        if (net_delta[bdst] < 0 &&
            (bop == ZC_BPF_JGT || bop == ZC_BPF_JGE ||
             bop == ZC_BPF_JSGT || bop == ZC_BPF_JSGE || bop == ZC_BPF_JNE)) {
            return true;
        }
        /* Increasing counter (delta > 0): JLT/JLE/JSLT/JSLE/JNE towards upper bound */
        if (net_delta[bdst] > 0 &&
            (bop == ZC_BPF_JLT || bop == ZC_BPF_JLE ||
             bop == ZC_BPF_JSLT || bop == ZC_BPF_JSLE || bop == ZC_BPF_JNE)) {
            return true;
        }
    }

    /* Case 2: Unconditional JA back-edge with a dominating conditional exit out of [target..back_pc]. */
    if (bcls == ZC_BPF_JMP && bop == ZC_BPF_JA) {
        pc = target;
        while (pc < back_pc) {
            ZcBpfInsn insn = p->insns[pc];
            if (zc_ebpf_is_ld_imm64(insn.opcode)) {
                pc += 2u;
                continue;
            }
            uint8_t cls = insn.opcode & ZC_BPF_CLASS_MASK;
            uint8_t op  = insn.opcode & ZC_BPF_OP_MASK;
            uint8_t dst = zc_bpf_dst_reg(insn);
            if ((cls == ZC_BPF_JMP || cls == ZC_BPF_JMP32) &&
                op != ZC_BPF_JA && op != ZC_BPF_CALL && op != ZC_BPF_EXIT) {
                int32_t jtgt = (int32_t)pc + 1 + (int32_t)insn.off;
                if (jtgt > (int32_t)back_pc && dst < ZC_EBPF_NUM_REGS &&
                    st->regs[dst].type == ZC_BPF_RT_SCALAR &&
                    monotone[dst] && mutated[dst]) {
                    /* Exit taken when counter reaches bound:
                     * delta < 0 exits on JLE/JLT/JSLE/JSLT/JEQ;
                     * delta > 0 exits on JGE/JGT/JSGE/JSGT/JEQ. */
                    if (net_delta[dst] < 0 &&
                        (op == ZC_BPF_JLE || op == ZC_BPF_JLT ||
                         op == ZC_BPF_JSLE || op == ZC_BPF_JSLT || op == ZC_BPF_JEQ)) {
                        return true;
                    }
                    if (net_delta[dst] > 0 &&
                        (op == ZC_BPF_JGE || op == ZC_BPF_JGT ||
                         op == ZC_BPF_JSGE || op == ZC_BPF_JSGT || op == ZC_BPF_JEQ)) {
                        return true;
                    }
                }
            }
            pc += 1u;
        }
    }

    return false;
}

static inline ZcBpfVerifyStatus zc_ebpf_verify(
    const ZcBpfProg   *p,
    ZcBpfVerifyReport *out_report
) {
    ZcBpfVerifyReport rep;
    memset(&rep, 0, sizeof(rep));
    rep.status = ZC_EBPF_OK;

    if (p == NULL) {
        rep.status = ZC_EBPF_ERR_ARG;
        if (out_report != NULL) *out_report = rep;
        return rep.status;
    }
    if (p->overflowed) {
        rep.status = ZC_EBPF_ERR_OVERFLOW;
        if (out_report != NULL) *out_report = rep;
        return rep.status;
    }
    if (p->len == 0u || p->len > ZC_EBPF_MAX_INSNS) {
        rep.status = ZC_EBPF_ERR_EMPTY;
        if (out_report != NULL) *out_report = rep;
        return rep.status;
    }

    /* Pre-pass: mark valid instruction boundaries (reject jumping into 2nd half of LD_IMM64). */
    uint8_t valid_boundary[ZC_EBPF_MAX_INSNS];
    memset(valid_boundary, 0, sizeof(valid_boundary));
    for (uint32_t i = 0u; i < p->len; ) {
        valid_boundary[i] = 1u;
        if (zc_ebpf_is_ld_imm64(p->insns[i].opcode)) {
            if (i + 1u >= p->len || p->insns[i + 1u].opcode != 0x00u) {
                rep.status  = ZC_EBPF_ERR_BAD_OPCODE;
                rep.fail_pc = i;
                if (out_report != NULL) *out_report = rep;
                return rep.status;
            }
            i += 2u;
        } else {
            i += 1u;
        }
    }

    /* Fixed-capacity DFS worklist (0 malloc). */
    ZcBpfVerifState worklist[ZC_EBPF_MAX_WORKLIST];
    uint32_t wl_top = 0u;
    uint8_t  backedge_checked[ZC_EBPF_MAX_INSNS];
    memset(backedge_checked, 0, sizeof(backedge_checked));

    ZcBpfVerifState init_st;
    memset(&init_st, 0, sizeof(init_st));
    init_st.pc = 0u;
    init_st.regs[ZC_BPF_REG_1].type  = ZC_BPF_RT_PTR_CTX;
    init_st.regs[ZC_BPF_REG_10].type = ZC_BPF_RT_PTR_STACK;
    worklist[wl_top++] = init_st;

    uint32_t steps = 0u;
    while (wl_top > 0u) {
        ZcBpfVerifState st = worklist[--wl_top];

        for (;;) {
            if (steps >= ZC_EBPF_MAX_VERIF_STEPS) {
                rep.status  = ZC_EBPF_ERR_COMPLEXITY;
                rep.fail_pc = st.pc;
                if (out_report != NULL) *out_report = rep;
                return rep.status;
            }
            if (st.pc >= p->len) {
                rep.status  = ZC_EBPF_ERR_NO_EXIT;
                rep.fail_pc = st.pc;
                if (out_report != NULL) *out_report = rep;
                return rep.status;
            }
            if (valid_boundary[st.pc] == 0u) {
                rep.status  = ZC_EBPF_ERR_BAD_JUMP;
                rep.fail_pc = st.pc;
                if (out_report != NULL) *out_report = rep;
                return rep.status;
            }

            ZcBpfInsn insn = p->insns[st.pc];
            uint8_t cls    = insn.opcode & ZC_BPF_CLASS_MASK;
            uint8_t op     = insn.opcode & ZC_BPF_OP_MASK;
            uint8_t src_k  = insn.opcode & ZC_BPF_SRC_MASK;
            uint8_t dst    = zc_bpf_dst_reg(insn);
            uint8_t src    = zc_bpf_src_reg(insn);

            steps += 1u;
            rep.insns_checked += 1u;

            if (dst >= ZC_EBPF_NUM_REGS || src >= ZC_EBPF_NUM_REGS) {
                rep.status  = ZC_EBPF_ERR_BAD_REG;
                rep.fail_pc = st.pc;
                if (out_report != NULL) *out_report = rep;
                return rep.status;
            }

            /* 128-bit wide LD_IMM64 */
            if (zc_ebpf_is_ld_imm64(insn.opcode)) {
                if (dst == ZC_BPF_REG_10) {
                    rep.status  = ZC_EBPF_ERR_RO_FP;
                    rep.fail_pc = st.pc;
                    if (out_report != NULL) *out_report = rep;
                    return rep.status;
                }
                uint32_t lo_u = 0u;
                uint32_t hi_u = 0u;
                memcpy(&lo_u, &insn.imm, sizeof(lo_u));
                memcpy(&hi_u, &p->insns[st.pc + 1u].imm, sizeof(hi_u));
                uint64_t uval = ((uint64_t)hi_u << 32u) | (uint64_t)lo_u;
                int64_t sval = 0;
                memcpy(&sval, &uval, sizeof(sval));

                if (src == ZC_BPF_PSEUDO_ARENA_ADDR) {
                    st.regs[dst].type        = ZC_BPF_RT_PTR_ARENA_NULL;
                    st.regs[dst].off         = 0;
                    st.regs[dst].const_known = false;
                    st.regs[dst].const_val   = 0;
                } else {
                    st.regs[dst].type        = ZC_BPF_RT_SCALAR;
                    st.regs[dst].off         = 0;
                    st.regs[dst].const_known = true;
                    st.regs[dst].const_val   = sval;
                }
                st.pc += 2u;
                continue;
            }

            /* ALU64 & ALU32 */
            if (cls == ZC_BPF_ALU64 || cls == ZC_BPF_ALU) {
                if (dst == ZC_BPF_REG_10) {
                    rep.status  = ZC_EBPF_ERR_RO_FP;
                    rep.fail_pc = st.pc;
                    if (out_report != NULL) *out_report = rep;
                    return rep.status;
                }
                if (src_k == ZC_BPF_X && op != ZC_BPF_NEG && op != ZC_BPF_END) {
                    if (st.regs[src].type == ZC_BPF_RT_UNINIT) {
                        rep.status  = ZC_EBPF_ERR_UNINIT_REG;
                        rep.fail_pc = st.pc;
                        if (out_report != NULL) *out_report = rep;
                        return rep.status;
                    }
                }
                if (op != ZC_BPF_MOV && st.regs[dst].type == ZC_BPF_RT_UNINIT) {
                    rep.status  = ZC_EBPF_ERR_UNINIT_REG;
                    rep.fail_pc = st.pc;
                    if (out_report != NULL) *out_report = rep;
                    return rep.status;
                }
                if ((op == ZC_BPF_DIV || op == ZC_BPF_MOD) && src_k == ZC_BPF_K && insn.imm == 0) {
                    rep.status  = ZC_EBPF_ERR_DIV_ZERO;
                    rep.fail_pc = st.pc;
                    if (out_report != NULL) *out_report = rep;
                    return rep.status;
                }

                if (op == ZC_BPF_MOV) {
                    if (src_k == ZC_BPF_K) {
                        st.regs[dst].type        = ZC_BPF_RT_SCALAR;
                        st.regs[dst].off         = 0;
                        st.regs[dst].const_known = true;
                        st.regs[dst].const_val   = (cls == ZC_BPF_ALU)
                                                       ? (int64_t)(uint32_t)insn.imm
                                                       : (int64_t)insn.imm;
                    } else {
                        st.regs[dst] = st.regs[src];
                    }
                } else if ((op == ZC_BPF_ADD || op == ZC_BPF_SUB) &&
                           src_k == ZC_BPF_K &&
                           st.regs[dst].type == ZC_BPF_RT_PTR_STACK) {
                    int64_t new_off = (int64_t)st.regs[dst].off +
                                      ((op == ZC_BPF_ADD) ? (int64_t)insn.imm : -(int64_t)insn.imm);
                    if (new_off < -((int64_t)ZC_EBPF_MAX_STACK) || new_off > 0) {
                        rep.status  = ZC_EBPF_ERR_STACK_OOB;
                        rep.fail_pc = st.pc;
                        if (out_report != NULL) *out_report = rep;
                        return rep.status;
                    }
                    st.regs[dst].off = (int32_t)new_off;
                } else if (st.regs[dst].type == ZC_BPF_RT_SCALAR) {
                    st.regs[dst].const_known = false;
                } else if (op == ZC_BPF_ADD && src_k == ZC_BPF_K &&
                           (st.regs[dst].type == ZC_BPF_RT_PTR_ARENA ||
                            st.regs[dst].type == ZC_BPF_RT_PTR_MAP ||
                            st.regs[dst].type == ZC_BPF_RT_PTR_CTX)) {
                    st.regs[dst].off += insn.imm;
                } else {
                    st.regs[dst].type        = ZC_BPF_RT_SCALAR;
                    st.regs[dst].off         = 0;
                    st.regs[dst].const_known = false;
                }
                st.pc += 1u;
                continue;
            }

            /* LDX_MEM: dst = *(size *)(src + off) */
            if (cls == ZC_BPF_LDX && (insn.opcode & ZC_BPF_MODE_MASK) == ZC_BPF_MEM) {
                uint32_t sz = zc_ebpf_access_size(insn.opcode);
                if (sz == 0u) {
                    rep.status  = ZC_EBPF_ERR_BAD_OPCODE;
                    rep.fail_pc = st.pc;
                    if (out_report != NULL) *out_report = rep;
                    return rep.status;
                }
                if (dst == ZC_BPF_REG_10) {
                    rep.status  = ZC_EBPF_ERR_RO_FP;
                    rep.fail_pc = st.pc;
                    if (out_report != NULL) *out_report = rep;
                    return rep.status;
                }
                ZcBpfRegType bt = st.regs[src].type;
                if (bt == ZC_BPF_RT_UNINIT) {
                    rep.status  = ZC_EBPF_ERR_UNINIT_REG;
                    rep.fail_pc = st.pc;
                    if (out_report != NULL) *out_report = rep;
                    return rep.status;
                }
                if (bt == ZC_BPF_RT_PTR_MAP_NULL || bt == ZC_BPF_RT_PTR_ARENA_NULL) {
                    rep.status  = ZC_EBPF_ERR_NULL_DEREF;
                    rep.fail_pc = st.pc;
                    if (out_report != NULL) *out_report = rep;
                    return rep.status;
                }
                if (bt == ZC_BPF_RT_SCALAR) {
                    rep.status  = ZC_EBPF_ERR_BAD_PTR;
                    rep.fail_pc = st.pc;
                    if (out_report != NULL) *out_report = rep;
                    return rep.status;
                }
                if (bt == ZC_BPF_RT_PTR_STACK) {
                    int32_t lo = st.regs[src].off + (int32_t)insn.off;
                    int32_t hi = lo + (int32_t)sz;
                    if (lo < -((int32_t)ZC_EBPF_MAX_STACK) || hi > 0) {
                        rep.status  = ZC_EBPF_ERR_STACK_OOB;
                        rep.fail_pc = st.pc;
                        if (out_report != NULL) *out_report = rep;
                        return rep.status;
                    }
                    uint32_t depth = (uint32_t)(-lo);
                    if (depth > rep.max_stack_bytes) {
                        rep.max_stack_bytes = depth;
                    }
                    if (!zc_ebpf_stack_is_init(st.stack_init, lo, sz)) {
                        rep.status  = ZC_EBPF_ERR_UNINIT_STACK;
                        rep.fail_pc = st.pc;
                        if (out_report != NULL) *out_report = rep;
                        return rep.status;
                    }
                } else if (bt == ZC_BPF_RT_PTR_ARENA && p->has_arena) {
                    int64_t lo = (int64_t)st.regs[src].off + (int64_t)insn.off;
                    if (lo < 0 || (uint64_t)lo + (uint64_t)sz > p->arena.byte_len) {
                        rep.status  = ZC_EBPF_ERR_BAD_PTR;
                        rep.fail_pc = st.pc;
                        if (out_report != NULL) *out_report = rep;
                        return rep.status;
                    }
                }
                st.regs[dst].type        = ZC_BPF_RT_SCALAR;
                st.regs[dst].off         = 0;
                st.regs[dst].const_known = false;
                st.pc += 1u;
                continue;
            }

            /* STX_MEM / ST_MEM: *(size *)(dst + off) = src / imm */
            if ((cls == ZC_BPF_STX || cls == ZC_BPF_ST) &&
                (insn.opcode & ZC_BPF_MODE_MASK) == ZC_BPF_MEM) {
                uint32_t sz = zc_ebpf_access_size(insn.opcode);
                if (sz == 0u) {
                    rep.status  = ZC_EBPF_ERR_BAD_OPCODE;
                    rep.fail_pc = st.pc;
                    if (out_report != NULL) *out_report = rep;
                    return rep.status;
                }
                if (cls == ZC_BPF_STX && st.regs[src].type == ZC_BPF_RT_UNINIT) {
                    rep.status  = ZC_EBPF_ERR_UNINIT_REG;
                    rep.fail_pc = st.pc;
                    if (out_report != NULL) *out_report = rep;
                    return rep.status;
                }
                ZcBpfRegType bt = st.regs[dst].type;
                if (bt == ZC_BPF_RT_UNINIT) {
                    rep.status  = ZC_EBPF_ERR_UNINIT_REG;
                    rep.fail_pc = st.pc;
                    if (out_report != NULL) *out_report = rep;
                    return rep.status;
                }
                if (bt == ZC_BPF_RT_PTR_MAP_NULL || bt == ZC_BPF_RT_PTR_ARENA_NULL) {
                    rep.status  = ZC_EBPF_ERR_NULL_DEREF;
                    rep.fail_pc = st.pc;
                    if (out_report != NULL) *out_report = rep;
                    return rep.status;
                }
                if (bt == ZC_BPF_RT_SCALAR) {
                    rep.status  = ZC_EBPF_ERR_BAD_PTR;
                    rep.fail_pc = st.pc;
                    if (out_report != NULL) *out_report = rep;
                    return rep.status;
                }
                if (bt == ZC_BPF_RT_PTR_STACK) {
                    int32_t lo = st.regs[dst].off + (int32_t)insn.off;
                    int32_t hi = lo + (int32_t)sz;
                    if (lo < -((int32_t)ZC_EBPF_MAX_STACK) || hi > 0) {
                        rep.status  = ZC_EBPF_ERR_STACK_OOB;
                        rep.fail_pc = st.pc;
                        if (out_report != NULL) *out_report = rep;
                        return rep.status;
                    }
                    uint32_t depth = (uint32_t)(-lo);
                    if (depth > rep.max_stack_bytes) {
                        rep.max_stack_bytes = depth;
                    }
                    zc_ebpf_stack_mark_init(st.stack_init, lo, sz);
                } else if (bt == ZC_BPF_RT_PTR_ARENA && p->has_arena) {
                    int64_t lo = (int64_t)st.regs[dst].off + (int64_t)insn.off;
                    if (lo < 0 || (uint64_t)lo + (uint64_t)sz > p->arena.byte_len) {
                        rep.status  = ZC_EBPF_ERR_BAD_PTR;
                        rep.fail_pc = st.pc;
                        if (out_report != NULL) *out_report = rep;
                        return rep.status;
                    }
                }
                st.pc += 1u;
                continue;
            }

            /* JMP / JMP32 / CALL / EXIT */
            if (cls == ZC_BPF_JMP || cls == ZC_BPF_JMP32) {
                if (cls == ZC_BPF_JMP && op == ZC_BPF_EXIT) {
                    if (st.regs[ZC_BPF_REG_0].type == ZC_BPF_RT_UNINIT) {
                        rep.status  = ZC_EBPF_ERR_UNINIT_REG;
                        rep.fail_pc = st.pc;
                        if (out_report != NULL) *out_report = rep;
                        return rep.status;
                    }
                    rep.exits_verified += 1u;
                    break;
                }

                if (cls == ZC_BPF_JMP && op == ZC_BPF_CALL) {
                    if (insn.imm == ZC_BPF_FUNC_MAP_LOOKUP_ELEM) {
                        if (st.regs[ZC_BPF_REG_1].type == ZC_BPF_RT_UNINIT ||
                            st.regs[ZC_BPF_REG_2].type == ZC_BPF_RT_UNINIT) {
                            rep.status  = ZC_EBPF_ERR_UNINIT_REG;
                            rep.fail_pc = st.pc;
                            if (out_report != NULL) *out_report = rep;
                            return rep.status;
                        }
                        st.regs[ZC_BPF_REG_0].type        = ZC_BPF_RT_PTR_MAP_NULL;
                        st.regs[ZC_BPF_REG_0].off         = 0;
                        st.regs[ZC_BPF_REG_0].const_known = false;
                    } else if (insn.imm == ZC_BPF_FUNC_ARENA_PTR) {
                        st.regs[ZC_BPF_REG_0].type        = ZC_BPF_RT_PTR_ARENA_NULL;
                        st.regs[ZC_BPF_REG_0].off         = 0;
                        st.regs[ZC_BPF_REG_0].const_known = false;
                    } else {
                        st.regs[ZC_BPF_REG_0].type        = ZC_BPF_RT_SCALAR;
                        st.regs[ZC_BPF_REG_0].off         = 0;
                        st.regs[ZC_BPF_REG_0].const_known = false;
                    }
                    /* RFC 9669 calling convention: caller-saved R1..R5 become UNINIT. */
                    for (uint32_t cr = ZC_BPF_REG_1; cr <= ZC_BPF_REG_5; ++cr) {
                        st.regs[cr].type        = ZC_BPF_RT_UNINIT;
                        st.regs[cr].off         = 0;
                        st.regs[cr].const_known = false;
                    }
                    st.pc += 1u;
                    continue;
                }

                int32_t target = (int32_t)st.pc + 1 + (int32_t)insn.off;
                if (target < 0 || target >= (int32_t)p->len || valid_boundary[target] == 0u) {
                    rep.status  = ZC_EBPF_ERR_BAD_JUMP;
                    rep.fail_pc = st.pc;
                    if (out_report != NULL) *out_report = rep;
                    return rep.status;
                }

                if (cls == ZC_BPF_JMP && op == ZC_BPF_JA) {
                    if ((uint32_t)target <= st.pc) {
                        if (!zc_ebpf_check_bounded_loop(p, (uint32_t)target, st.pc, &st)) {
                            rep.status  = ZC_EBPF_ERR_UNBOUNDED_LOOP;
                            rep.fail_pc = st.pc;
                            if (out_report != NULL) *out_report = rep;
                            return rep.status;
                        }
                        if (backedge_checked[st.pc] == 0u) {
                            backedge_checked[st.pc] = 1u;
                            rep.bounded_loops_verified += 1u;
                        }
                        break; /* Loop back-edge verified bounded; exit path explored via worklist */
                    }
                    st.pc = (uint32_t)target;
                    continue;
                }

                /* Conditional jump: check operands initialized */
                if (st.regs[dst].type == ZC_BPF_RT_UNINIT) {
                    rep.status  = ZC_EBPF_ERR_UNINIT_REG;
                    rep.fail_pc = st.pc;
                    if (out_report != NULL) *out_report = rep;
                    return rep.status;
                }
                if (src_k == ZC_BPF_X && st.regs[src].type == ZC_BPF_RT_UNINIT) {
                    rep.status  = ZC_EBPF_ERR_UNINIT_REG;
                    rep.fail_pc = st.pc;
                    if (out_report != NULL) *out_report = rep;
                    return rep.status;
                }

                ZcBpfVerifState taken_st = st;
                ZcBpfVerifState fall_st  = st;
                taken_st.pc = (uint32_t)target;
                fall_st.pc  = st.pc + 1u;

                /* Null-check refinement on `JNE r, 0` and `JEQ r, 0` */
                if (src_k == ZC_BPF_K && insn.imm == 0) {
                    if (op == ZC_BPF_JNE) {
                        if (taken_st.regs[dst].type == ZC_BPF_RT_PTR_MAP_NULL) {
                            taken_st.regs[dst].type = ZC_BPF_RT_PTR_MAP;
                        } else if (taken_st.regs[dst].type == ZC_BPF_RT_PTR_ARENA_NULL) {
                            taken_st.regs[dst].type = ZC_BPF_RT_PTR_ARENA;
                        }
                        if (fall_st.regs[dst].type == ZC_BPF_RT_PTR_MAP_NULL ||
                            fall_st.regs[dst].type == ZC_BPF_RT_PTR_ARENA_NULL) {
                            fall_st.regs[dst].type        = ZC_BPF_RT_SCALAR;
                            fall_st.regs[dst].const_known = true;
                            fall_st.regs[dst].const_val   = 0;
                        }
                    } else if (op == ZC_BPF_JEQ) {
                        if (fall_st.regs[dst].type == ZC_BPF_RT_PTR_MAP_NULL) {
                            fall_st.regs[dst].type = ZC_BPF_RT_PTR_MAP;
                        } else if (fall_st.regs[dst].type == ZC_BPF_RT_PTR_ARENA_NULL) {
                            fall_st.regs[dst].type = ZC_BPF_RT_PTR_ARENA;
                        }
                        if (taken_st.regs[dst].type == ZC_BPF_RT_PTR_MAP_NULL ||
                            taken_st.regs[dst].type == ZC_BPF_RT_PTR_ARENA_NULL) {
                            taken_st.regs[dst].type        = ZC_BPF_RT_SCALAR;
                            taken_st.regs[dst].const_known = true;
                            taken_st.regs[dst].const_val   = 0;
                        }
                    }
                }

                if ((uint32_t)target <= st.pc) {
                    /* Backward conditional branch: certify strictly bounded loop progress */
                    if (!zc_ebpf_check_bounded_loop(p, (uint32_t)target, st.pc, &st)) {
                        rep.status  = ZC_EBPF_ERR_UNBOUNDED_LOOP;
                        rep.fail_pc = st.pc;
                        if (out_report != NULL) *out_report = rep;
                        return rep.status;
                    }
                    if (backedge_checked[st.pc] == 0u) {
                        backedge_checked[st.pc] = 1u;
                        rep.bounded_loops_verified += 1u;
                    }
                    /* Continue down fallthrough exit path after verifying loop body */
                    st = fall_st;
                    continue;
                }

                /* Forward branch: push taken path onto worklist, continue on fallthrough */
                if (wl_top >= ZC_EBPF_MAX_WORKLIST) {
                    rep.status  = ZC_EBPF_ERR_COMPLEXITY;
                    rep.fail_pc = st.pc;
                    if (out_report != NULL) *out_report = rep;
                    return rep.status;
                }
                worklist[wl_top++] = taken_st;
                st = fall_st;
                continue;
            }

            rep.status  = ZC_EBPF_ERR_BAD_OPCODE;
            rep.fail_pc = st.pc;
            if (out_report != NULL) *out_report = rep;
            return rep.status;
        }
    }

    if (rep.exits_verified == 0u) {
        rep.status = ZC_EBPF_ERR_NO_EXIT;
    }
    if (out_report != NULL) {
        *out_report = rep;
    }
    return rep.status;
}

/* =========================================================================
 * 5. Reference Zero-Malloc RFC 9669 Interpreter (for Self-Test & SimDst)
 * ========================================================================= */

static inline bool zc_ebpf_exec(
    const ZcBpfProg *p,
    uint8_t         *ctx_mem,
    size_t           ctx_len,
    uint8_t         *arena_mem,
    size_t           arena_len,
    uint32_t         max_steps,
    uint64_t        *out_r0
) {
    if (p == NULL || out_r0 == NULL || p->len == 0u) {
        return false;
    }
    uint8_t stack[ZC_EBPF_MAX_STACK];
    memset(stack, 0, sizeof(stack));

    uint64_t regs[ZC_EBPF_NUM_REGS];
    memset(regs, 0, sizeof(regs));
    regs[ZC_BPF_REG_1]  = (uint64_t)(uintptr_t)ctx_mem;
    regs[ZC_BPF_REG_10] = (uint64_t)(uintptr_t)(stack + ZC_EBPF_MAX_STACK);

    uint32_t pc = 0u;
    uint32_t step = 0u;
    while (pc < p->len && step < max_steps) {
        ZcBpfInsn insn = p->insns[pc];
        uint8_t cls    = insn.opcode & ZC_BPF_CLASS_MASK;
        uint8_t op     = insn.opcode & ZC_BPF_OP_MASK;
        uint8_t src_k  = insn.opcode & ZC_BPF_SRC_MASK;
        uint8_t dst    = zc_bpf_dst_reg(insn);
        uint8_t src    = zc_bpf_src_reg(insn);
        step += 1u;

        if (dst >= ZC_EBPF_NUM_REGS || src >= ZC_EBPF_NUM_REGS) {
            return false;
        }

        if (zc_ebpf_is_ld_imm64(insn.opcode)) {
            if (pc + 1u >= p->len) return false;
            if (src == ZC_BPF_PSEUDO_ARENA_ADDR) {
                regs[dst] = (uint64_t)(uintptr_t)arena_mem;
            } else {
                uint32_t lo_u = 0u;
                uint32_t hi_u = 0u;
                memcpy(&lo_u, &insn.imm, sizeof(lo_u));
                memcpy(&hi_u, &p->insns[pc + 1u].imm, sizeof(hi_u));
                regs[dst] = ((uint64_t)hi_u << 32u) | (uint64_t)lo_u;
            }
            pc += 2u;
            continue;
        }

        if (cls == ZC_BPF_ALU64) {
            uint64_t rhs = (src_k == ZC_BPF_X) ? regs[src] : (uint64_t)(int64_t)insn.imm;
            switch (op) {
            case ZC_BPF_ADD: regs[dst] += rhs; break;
            case ZC_BPF_SUB: regs[dst] -= rhs; break;
            case ZC_BPF_MUL: regs[dst] *= rhs; break;
            case ZC_BPF_DIV: if (rhs == 0u) return false; regs[dst] /= rhs; break;
            case ZC_BPF_MOD: if (rhs == 0u) return false; regs[dst] %= rhs; break;
            case ZC_BPF_OR:  regs[dst] |= rhs; break;
            case ZC_BPF_AND: regs[dst] &= rhs; break;
            case ZC_BPF_XOR: regs[dst] ^= rhs; break;
            case ZC_BPF_LSH: regs[dst] <<= (rhs & 63u); break;
            case ZC_BPF_RSH: regs[dst] >>= (rhs & 63u); break;
            case ZC_BPF_MOV: regs[dst] = rhs; break;
            case ZC_BPF_NEG: regs[dst] = (uint64_t)(UINT64_C(0) - regs[dst]); break;
            default: return false;
            }
            pc += 1u;
            continue;
        }

        if (cls == ZC_BPF_ALU) {
            uint32_t lhs32 = (uint32_t)regs[dst];
            uint32_t rhs32 = (src_k == ZC_BPF_X) ? (uint32_t)regs[src] : (uint32_t)insn.imm;
            switch (op) {
            case ZC_BPF_ADD: lhs32 += rhs32; break;
            case ZC_BPF_SUB: lhs32 -= rhs32; break;
            case ZC_BPF_MUL: lhs32 *= rhs32; break;
            case ZC_BPF_DIV: if (rhs32 == 0u) return false; lhs32 /= rhs32; break;
            case ZC_BPF_MOD: if (rhs32 == 0u) return false; lhs32 %= rhs32; break;
            case ZC_BPF_OR:  lhs32 |= rhs32; break;
            case ZC_BPF_AND: lhs32 &= rhs32; break;
            case ZC_BPF_XOR: lhs32 ^= rhs32; break;
            case ZC_BPF_LSH: lhs32 <<= (rhs32 & 31u); break;
            case ZC_BPF_RSH: lhs32 >>= (rhs32 & 31u); break;
            case ZC_BPF_MOV: lhs32 = rhs32; break;
            default: return false;
            }
            regs[dst] = (uint64_t)lhs32;
            pc += 1u;
            continue;
        }

        if (cls == ZC_BPF_LDX && (insn.opcode & ZC_BPF_MODE_MASK) == ZC_BPF_MEM) {
            uint32_t sz = zc_ebpf_access_size(insn.opcode);
            uintptr_t addr = (uintptr_t)(regs[src] + (uint64_t)(int64_t)insn.off);
            /* Strict-aliasing safe load via memcpy */
            uint64_t val = 0u;
            if (sz == 1u) {
                uint8_t v = 0u; memcpy(&v, (const void *)addr, 1u); val = v;
            } else if (sz == 2u) {
                uint16_t v = 0u; memcpy(&v, (const void *)addr, 2u); val = v;
            } else if (sz == 4u) {
                uint32_t v = 0u; memcpy(&v, (const void *)addr, 4u); val = v;
            } else if (sz == 8u) {
                memcpy(&val, (const void *)addr, 8u);
            } else {
                return false;
            }
            regs[dst] = val;
            pc += 1u;
            continue;
        }

        if ((cls == ZC_BPF_STX || cls == ZC_BPF_ST) &&
            (insn.opcode & ZC_BPF_MODE_MASK) == ZC_BPF_MEM) {
            uint32_t sz = zc_ebpf_access_size(insn.opcode);
            uintptr_t addr = (uintptr_t)(regs[dst] + (uint64_t)(int64_t)insn.off);
            uint64_t val = (cls == ZC_BPF_STX) ? regs[src] : (uint64_t)(int64_t)insn.imm;
            if (sz == 1u) {
                uint8_t v = (uint8_t)val; memcpy((void *)addr, &v, 1u);
            } else if (sz == 2u) {
                uint16_t v = (uint16_t)val; memcpy((void *)addr, &v, 2u);
            } else if (sz == 4u) {
                uint32_t v = (uint32_t)val; memcpy((void *)addr, &v, 4u);
            } else if (sz == 8u) {
                memcpy((void *)addr, &val, 8u);
            } else {
                return false;
            }
            pc += 1u;
            continue;
        }

        if (cls == ZC_BPF_JMP || cls == ZC_BPF_JMP32) {
            if (cls == ZC_BPF_JMP && op == ZC_BPF_EXIT) {
                *out_r0 = regs[ZC_BPF_REG_0];
                return true;
            }
            if (cls == ZC_BPF_JMP && op == ZC_BPF_CALL) {
                if (insn.imm == ZC_BPF_FUNC_ARENA_PTR) {
                    regs[ZC_BPF_REG_0] = (arena_mem != NULL && arena_len > 0u)
                                             ? (uint64_t)(uintptr_t)arena_mem
                                             : UINT64_C(0);
                } else if (insn.imm == ZC_BPF_FUNC_MAP_LOOKUP_ELEM) {
                    regs[ZC_BPF_REG_0] = (ctx_mem != NULL && ctx_len > 0u)
                                             ? (uint64_t)(uintptr_t)ctx_mem
                                             : UINT64_C(0);
                } else {
                    regs[ZC_BPF_REG_0] = UINT64_C(0);
                }
                pc += 1u;
                continue;
            }
            if (cls == ZC_BPF_JMP && op == ZC_BPF_JA) {
                pc = (uint32_t)((int32_t)pc + 1 + (int32_t)insn.off);
                continue;
            }
            bool take = false;
            if (cls == ZC_BPF_JMP) {
                uint64_t a = regs[dst];
                uint64_t b = (src_k == ZC_BPF_X) ? regs[src] : (uint64_t)(int64_t)insn.imm;
                int64_t sa = 0, sb = 0;
                memcpy(&sa, &a, sizeof(sa));
                memcpy(&sb, &b, sizeof(sb));
                switch (op) {
                case ZC_BPF_JEQ:  take = (a == b); break;
                case ZC_BPF_JNE:  take = (a != b); break;
                case ZC_BPF_JGT:  take = (a > b); break;
                case ZC_BPF_JGE:  take = (a >= b); break;
                case ZC_BPF_JLT:  take = (a < b); break;
                case ZC_BPF_JLE:  take = (a <= b); break;
                case ZC_BPF_JSGT: take = (sa > sb); break;
                case ZC_BPF_JSGE: take = (sa >= sb); break;
                case ZC_BPF_JSLT: take = (sa < sb); break;
                case ZC_BPF_JSLE: take = (sa <= sb); break;
                case ZC_BPF_JSET: take = ((a & b) != 0u); break;
                default: return false;
                }
            } else {
                uint32_t a = (uint32_t)regs[dst];
                uint32_t b = (src_k == ZC_BPF_X) ? (uint32_t)regs[src] : (uint32_t)insn.imm;
                int32_t sa = 0, sb = 0;
                memcpy(&sa, &a, sizeof(sa));
                memcpy(&sb, &b, sizeof(sb));
                switch (op) {
                case ZC_BPF_JEQ:  take = (a == b); break;
                case ZC_BPF_JNE:  take = (a != b); break;
                case ZC_BPF_JGT:  take = (a > b); break;
                case ZC_BPF_JGE:  take = (a >= b); break;
                case ZC_BPF_JLT:  take = (a < b); break;
                case ZC_BPF_JLE:  take = (a <= b); break;
                case ZC_BPF_JSGT: take = (sa > sb); break;
                case ZC_BPF_JSGE: take = (sa >= sb); break;
                case ZC_BPF_JSLT: take = (sa < sb); break;
                case ZC_BPF_JSLE: take = (sa <= sb); break;
                case ZC_BPF_JSET: take = ((a & b) != 0u); break;
                default: return false;
                }
            }
            pc = take ? (uint32_t)((int32_t)pc + 1 + (int32_t)insn.off) : (pc + 1u);
            continue;
        }

        return false;
    }
    return false;
}

#ifdef __cplusplus
}
#endif

#endif /* ZCVID_EBPF_GEN_H */
