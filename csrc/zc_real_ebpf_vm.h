#ifndef ZCVID_REAL_EBPF_VM_H
#define ZCVID_REAL_EBPF_VM_H

/*
 * ZC Wave-8 Real Linux eBPF 64-Bit ISA (RFC 9669) Static Verifier + Bytecode VM
 * + Verified Embedded Bytecode from `clang --target=bpf -O2 csrc/scx_zc_biglittle_bpf.c`.
 *
 * Formally backed by Pure Lean 4.36.0 Core proofs in:
 *   lean4/ZcvidRealEbpfIsa.lean
 *
 * Design invariants:
 *   - Strict ISO C11 (`-std=c11 -Wall -Wextra -Werror -Wpedantic`, UBSan clean)
 *   - _WIN32 / _MSC_VER / GCC / Clang / ARM64 / x86-64 portable (0 external deps)
 *   - 0 malloc, 0 dynamic allocation, 0 syscalls, 0 floating-point
 *   - `memcpy`-only strict-aliasing-safe sandboxed memory access (ctx RW, tbl RO, stack 512 B)
 *   - Static verifier checks:
 *       1. Valid Linux eBPF opcodes & register indices (`0..10`), 0 writes to `R10`,
 *       2. Jump target bounds (`0 <= target < len`) & never into `LD_IMM64` slot 2,
 *       3. Strict forward DAG / acyclic CFG (`off >= 0` on all jumps -> unconditional halt),
 *       4. Strict 512-byte stack frame bound (`-512 <= off && off + width <= 0` on all `R10`),
 *       5. Zero floating-point & zero disallowed `BPF_CALL` helper invocations,
 *       6. Zero division-by-zero (static `imm != 0` and forward dataflow non-zero `src` proof),
 *       7. Exact worst-case dynamic executed instruction count (`max_exec_insns <= len`).
 *   - Embedded `ZC_REAL_EBPF_INSNS[]` is verified byte-for-byte against live
 *     `clang --target=bpf -O2` ELF64 compilation by `python/verify_real_ebpf_elf.py`.
 */

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <string.h>

#include "zc_scx_biglittle.h"

#ifdef __cplusplus
extern "C" {
#endif

/* ============================================================================
 * 1. Linux eBPF 64-Bit ISA (RFC 9669) Constants & Instruction Decoder
 * ============================================================================ */

#define ZC_EBPF_MAX_STACK_BYTES   512U
#define ZC_EBPF_NUM_REGS          11U
#define ZC_EBPF_REG_FP            10U
#define ZC_EBPF_MAX_PROG_INSNS    8192U

/* Instruction classes (low 3 bits of opcode). */
#define ZC_BPF_CLASS(code) ((uint8_t)((code) & 0x07U))
#define ZC_BPF_LD    0x00U
#define ZC_BPF_LDX   0x01U
#define ZC_BPF_ST    0x02U
#define ZC_BPF_STX   0x03U
#define ZC_BPF_ALU   0x04U
#define ZC_BPF_JMP   0x05U
#define ZC_BPF_JMP32 0x06U
#define ZC_BPF_ALU64 0x07U

/* Memory size & mode fields. */
#define ZC_BPF_SIZE(code) ((uint8_t)((code) & 0x18U))
#define ZC_BPF_W   0x00U  /* 32-bit */
#define ZC_BPF_H   0x08U  /* 16-bit */
#define ZC_BPF_B   0x10U  /* 8-bit */
#define ZC_BPF_DW  0x18U  /* 64-bit */

#define ZC_BPF_MODE(code) ((uint8_t)((code) & 0xE0U))
#define ZC_BPF_IMM 0x00U
#define ZC_BPF_MEM 0x60U

/* ALU / JMP source & operation fields. */
#define ZC_BPF_SRC(code) ((uint8_t)((code) & 0x08U))
#define ZC_BPF_K 0x00U
#define ZC_BPF_X 0x08U

#define ZC_BPF_OP(code) ((uint8_t)((code) & 0xF0U))
/* ALU ops */
#define ZC_BPF_ADD  0x00U
#define ZC_BPF_SUB  0x10U
#define ZC_BPF_MUL  0x20U
#define ZC_BPF_DIV  0x30U
#define ZC_BPF_OR   0x40U
#define ZC_BPF_AND  0x50U
#define ZC_BPF_LSH  0x60U
#define ZC_BPF_RSH  0x70U
#define ZC_BPF_NEG  0x80U
#define ZC_BPF_MOD  0x90U
#define ZC_BPF_XOR  0xA0U
#define ZC_BPF_MOV  0xB0U
#define ZC_BPF_ARSH 0xC0U

/* JMP ops */
#define ZC_BPF_JA   0x00U
#define ZC_BPF_JEQ  0x10U
#define ZC_BPF_JGT  0x20U
#define ZC_BPF_JGE  0x30U
#define ZC_BPF_JSET 0x40U
#define ZC_BPF_JNE  0x50U
#define ZC_BPF_JSGT 0x60U
#define ZC_BPF_JSGE 0x70U
#define ZC_BPF_CALL 0x80U
#define ZC_BPF_EXIT 0x90U
#define ZC_BPF_JLT  0xA0U
#define ZC_BPF_JLE  0xB0U
#define ZC_BPF_JSLT 0xC0U
#define ZC_BPF_JSLE 0xD0U

/* Special 128-bit immediate load opcode. */
#define ZC_BPF_LD_IMM64 0x18U

/* Sandboxed virtual address bases (never dereferenced as host pointers). */
#define ZC_EBPF_VADDR_CTX   UINT64_C(0x10000000)
#define ZC_EBPF_VADDR_TBL   UINT64_C(0x20000000)
#define ZC_EBPF_VADDR_STACK UINT64_C(0x30000000)

/* Decoded Linux `struct bpf_insn` (8 bytes in little-endian wire format). */
typedef struct {
  uint8_t code;
  uint8_t dst;
  uint8_t src;
  int16_t off;
  int32_t imm;
} zc_ebpf_insn_s;

static inline zc_ebpf_insn_s zc_ebpf_decode(uint64_t raw) {
  zc_ebpf_insn_s ins;
  ins.code = (uint8_t)(raw & UINT64_C(0xFF));
  ins.dst = (uint8_t)((raw >> 8U) & UINT64_C(0x0F));
  ins.src = (uint8_t)((raw >> 12U) & UINT64_C(0x0F));
  ins.off = (int16_t)(uint16_t)((raw >> 16U) & UINT64_C(0xFFFF));
  ins.imm = (int32_t)(uint32_t)((raw >> 32U) & UINT64_C(0xFFFFFFFF));
  return ins;
}

static inline uint64_t zc_ebpf_encode(uint8_t code, uint8_t dst, uint8_t src,
                                      int16_t off, int32_t imm) {
  uint64_t b0 = (uint64_t)code;
  uint64_t b1 = (uint64_t)(((uint32_t)(dst & 0x0FU)) | (((uint32_t)(src & 0x0FU)) << 4U));
  uint64_t b23 = (uint64_t)(uint16_t)off;
  uint64_t b47 = (uint64_t)(uint32_t)imm;
  return b0 | (b1 << 8U) | (b23 << 16U) | (b47 << 32U);
}

/* ============================================================================
 * 2. Binary-Compatible 256-Byte eBPF Dispatch Context Struct (`zc_bpf_bl_ctx`)
 * ============================================================================ */

#define ZC_BPF_ERR_OK             0U
#define ZC_BPF_ERR_INVALID_TABLE  1U
#define ZC_BPF_ERR_NON_ADMISSIBLE 2U
#define ZC_BPF_ERR_INFEASIBLE     3U

#define ZC_BPF_FLAG_RESTRICT_MIG  1U
#define ZC_BPF_FLAG_ALLOWED_E     2U

typedef struct {
  /* Inputs (48 bytes) */
  uint64_t p_avail_mw;
  uint64_t dwell_count_in;
  uint64_t vol_migs_in;
  uint64_t forced_migs_in;
  uint32_t prev_mig;
  uint32_t d_mig;
  uint32_t apply_hyst;
  uint32_t input_flags;

  /* Outputs: cluster/OPP/hysteresis/power (80 bytes) */
  uint32_t feasible;
  uint32_t mig_star;
  uint32_t opp_p_star;
  uint32_t opp_e_star;
  uint32_t migrated;
  uint32_t thermal_forced_e;
  uint32_t ebpf_opt_steps;
  uint32_t mpam_steps;
  uint64_t dwell_count_out;
  uint64_t vol_migs_out;
  uint64_t forced_migs_out;
  uint64_t freq_p_mhz;
  uint64_t freq_e_mhz;
  uint64_t p_total_mw;

  /* Outputs: power breakdown + 10-knob UMA + objective (80 bytes) */
  uint64_t p_p_mw;
  uint64_t p_e_mw;
  uint64_t tau_star;
  uint64_t obj_uma4;
  uint64_t obj_10knob;
  uint32_t k_aud_star;
  uint32_t k_cpu_star;
  uint32_t k_gpu_star;
  uint32_t k_bg_star;
  uint32_t b_aud_star;
  uint32_t b_cpu_star;
  uint32_t b_gpu_star;
  uint32_t b_bg_star;
  uint32_t mpam_bwa_wd;
  uint32_t error_code;

  /* Outputs: 4-PARTID ARM MPAM v1.1 registers (48 bytes) */
  uint64_t cpbm[4];
  uint32_t mbw_max[4];
} zc_bpf_bl_ctx_s;

_Static_assert(sizeof(zc_bpf_bl_ctx_s) == 256,
               "zc_bpf_bl_ctx_s must be exactly 256 bytes (4 cachelines)");
_Static_assert(sizeof(zcvid_bl_table_s) == 1368,
               "zcvid_bl_table_s must match exact 1368-byte packed BPF table layout");

/* ============================================================================
 * 3. Static Verifier (Zero-Malloc, Strict Forward DAG, 512B Stack, Div-Safe)
 * ============================================================================ */

typedef enum {
  ZC_EBPF_VER_OK = 0,
  ZC_EBPF_VER_ERR_EMPTY = 1,
  ZC_EBPF_VER_ERR_TOO_LARGE = 2,
  ZC_EBPF_VER_ERR_INVALID_OPCODE = 3,
  ZC_EBPF_VER_ERR_INVALID_REG = 4,
  ZC_EBPF_VER_ERR_WRITE_R10 = 5,
  ZC_EBPF_VER_ERR_DISALLOWED_CALL = 6,
  ZC_EBPF_VER_ERR_BACKWARD_JUMP = 7,
  ZC_EBPF_VER_ERR_JUMP_OOB = 8,
  ZC_EBPF_VER_ERR_JUMP_MID_LD64 = 9,
  ZC_EBPF_VER_ERR_STACK_OOB = 10,
  ZC_EBPF_VER_ERR_DIV_BY_ZERO = 11,
  ZC_EBPF_VER_ERR_MISSING_EXIT = 12,
  ZC_EBPF_VER_ERR_LD64_TRUNC = 13
} zc_ebpf_ver_err_e;

typedef struct {
  zc_ebpf_ver_err_e err;
  uint32_t fail_pc;
  uint32_t num_slots;
  uint32_t num_insns;
  uint32_t num_ld64;
  uint32_t num_jumps;
  uint32_t num_backward_jumps;
  uint32_t num_calls;
  uint32_t num_divs_verified;
  uint32_t max_stack_depth_bytes;
  uint32_t max_exec_insns;
} zc_ebpf_verify_report_s;

/* Caller-allocated zero-malloc workspace for the static verifier. */
typedef struct {
  uint8_t is_second_slot[ZC_EBPF_MAX_PROG_INSNS];
  uint8_t is_jump_target[ZC_EBPF_MAX_PROG_INSNS];
  uint32_t dag_max_steps[ZC_EBPF_MAX_PROG_INSNS];
} zc_ebpf_verify_ws_s;

static inline uint32_t zc_ebpf_mem_width(uint8_t code) {
  switch (ZC_BPF_SIZE(code)) {
    case ZC_BPF_B:  return 1U;
    case ZC_BPF_H:  return 2U;
    case ZC_BPF_W:  return 4U;
    case ZC_BPF_DW: return 8U;
    default:        return 0U;
  }
}

static inline bool zc_ebpf_is_valid_alu_op(uint8_t op, uint8_t src_kind) {
  switch (op) {
    case ZC_BPF_ADD:
    case ZC_BPF_SUB:
    case ZC_BPF_MUL:
    case ZC_BPF_DIV:
    case ZC_BPF_OR:
    case ZC_BPF_AND:
    case ZC_BPF_LSH:
    case ZC_BPF_RSH:
    case ZC_BPF_MOD:
    case ZC_BPF_XOR:
    case ZC_BPF_MOV:
    case ZC_BPF_ARSH:
      return true;
    case ZC_BPF_NEG:
      return (src_kind == ZC_BPF_K);
    default:
      return false;
  }
}

static inline bool zc_ebpf_is_valid_jmp_op(uint8_t cls, uint8_t op, uint8_t src_kind) {
  switch (op) {
    case ZC_BPF_JA:
      return (cls == ZC_BPF_JMP && src_kind == ZC_BPF_K);
    case ZC_BPF_EXIT:
      return (cls == ZC_BPF_JMP && src_kind == ZC_BPF_K);
    case ZC_BPF_JEQ:
    case ZC_BPF_JGT:
    case ZC_BPF_JGE:
    case ZC_BPF_JSET:
    case ZC_BPF_JNE:
    case ZC_BPF_JSGT:
    case ZC_BPF_JSGE:
    case ZC_BPF_JLT:
    case ZC_BPF_JLE:
    case ZC_BPF_JSLT:
    case ZC_BPF_JSLE:
      return true;
    default:
      return false;
  }
}

static inline zc_ebpf_ver_err_e zc_ebpf_verify(const uint64_t *insns,
                                               uint32_t len,
                                               zc_ebpf_verify_ws_s *ws,
                                               zc_ebpf_verify_report_s *rep) {
  zc_ebpf_verify_report_s local_rep;
  memset(&local_rep, 0, sizeof(local_rep));
  if (!insns || len == 0U || !ws) {
    local_rep.err = ZC_EBPF_VER_ERR_EMPTY;
    if (rep) { *rep = local_rep; }
    return local_rep.err;
  }
  if (len > ZC_EBPF_MAX_PROG_INSNS) {
    local_rep.err = ZC_EBPF_VER_ERR_TOO_LARGE;
    if (rep) { *rep = local_rep; }
    return local_rep.err;
  }

  memset(ws->is_second_slot, 0, (size_t)len);
  memset(ws->is_jump_target, 0, (size_t)len);
  memset(ws->dag_max_steps, 0, (size_t)len * sizeof(uint32_t));
  local_rep.num_slots = len;

  /* Pass 1: Opcode legality, registers, R10 immutability, stack <= 512 B, strict forward jumps. */
  uint32_t pc = 0U;
  while (pc < len) {
    zc_ebpf_insn_s ins = zc_ebpf_decode(insns[pc]);
    uint8_t cls = ZC_BPF_CLASS(ins.code);
    uint8_t op = ZC_BPF_OP(ins.code);
    uint8_t sk = ZC_BPF_SRC(ins.code);

    if (ins.dst >= ZC_EBPF_NUM_REGS || ins.src >= ZC_EBPF_NUM_REGS) {
      local_rep.err = ZC_EBPF_VER_ERR_INVALID_REG;
      local_rep.fail_pc = pc;
      if (rep) { *rep = local_rep; }
      return local_rep.err;
    }

    local_rep.num_insns++;

    if (cls == ZC_BPF_LD) {
      if (ins.code != ZC_BPF_LD_IMM64 || ins.src != 0U || ins.off != 0) {
        local_rep.err = ZC_EBPF_VER_ERR_INVALID_OPCODE;
        local_rep.fail_pc = pc;
        if (rep) { *rep = local_rep; }
        return local_rep.err;
      }
      if (ins.dst == ZC_EBPF_REG_FP) {
        local_rep.err = ZC_EBPF_VER_ERR_WRITE_R10;
        local_rep.fail_pc = pc;
        if (rep) { *rep = local_rep; }
        return local_rep.err;
      }
      if (pc + 1U >= len) {
        local_rep.err = ZC_EBPF_VER_ERR_LD64_TRUNC;
        local_rep.fail_pc = pc;
        if (rep) { *rep = local_rep; }
        return local_rep.err;
      }
      zc_ebpf_insn_s next = zc_ebpf_decode(insns[pc + 1U]);
      if (next.code != 0U || next.dst != 0U || next.src != 0U || next.off != 0) {
        local_rep.err = ZC_EBPF_VER_ERR_LD64_TRUNC;
        local_rep.fail_pc = pc + 1U;
        if (rep) { *rep = local_rep; }
        return local_rep.err;
      }
      ws->is_second_slot[pc + 1U] = 1U;
      local_rep.num_ld64++;
      if (pc + 2U >= len) {
        local_rep.err = ZC_EBPF_VER_ERR_MISSING_EXIT;
        local_rep.fail_pc = pc;
        if (rep) { *rep = local_rep; }
        return local_rep.err;
      }
      pc += 2U;
      continue;
    } else if (cls == ZC_BPF_LDX) {
      if (ZC_BPF_MODE(ins.code) != ZC_BPF_MEM) {
        local_rep.err = ZC_EBPF_VER_ERR_INVALID_OPCODE;
        local_rep.fail_pc = pc;
        if (rep) { *rep = local_rep; }
        return local_rep.err;
      }
      if (ins.dst == ZC_EBPF_REG_FP) {
        local_rep.err = ZC_EBPF_VER_ERR_WRITE_R10;
        local_rep.fail_pc = pc;
        if (rep) { *rep = local_rep; }
        return local_rep.err;
      }
      uint32_t w = zc_ebpf_mem_width(ins.code);
      if (ins.src == ZC_EBPF_REG_FP) {
        int32_t lo = (int32_t)ins.off;
        int32_t hi = lo + (int32_t)w;
        if (lo < -(int32_t)ZC_EBPF_MAX_STACK_BYTES || hi > 0) {
          local_rep.err = ZC_EBPF_VER_ERR_STACK_OOB;
          local_rep.fail_pc = pc;
          if (rep) { *rep = local_rep; }
          return local_rep.err;
        }
        uint32_t depth = (uint32_t)(-lo);
        if (depth > local_rep.max_stack_depth_bytes) {
          local_rep.max_stack_depth_bytes = depth;
        }
      }
      if (pc + 1U >= len) {
        local_rep.err = ZC_EBPF_VER_ERR_MISSING_EXIT;
        local_rep.fail_pc = pc;
        if (rep) { *rep = local_rep; }
        return local_rep.err;
      }
    } else if (cls == ZC_BPF_ST || cls == ZC_BPF_STX) {
      if (ZC_BPF_MODE(ins.code) != ZC_BPF_MEM) {
        local_rep.err = ZC_EBPF_VER_ERR_INVALID_OPCODE;
        local_rep.fail_pc = pc;
        if (rep) { *rep = local_rep; }
        return local_rep.err;
      }
      uint32_t w = zc_ebpf_mem_width(ins.code);
      if (ins.dst == ZC_EBPF_REG_FP) {
        int32_t lo = (int32_t)ins.off;
        int32_t hi = lo + (int32_t)w;
        if (lo < -(int32_t)ZC_EBPF_MAX_STACK_BYTES || hi > 0) {
          local_rep.err = ZC_EBPF_VER_ERR_STACK_OOB;
          local_rep.fail_pc = pc;
          if (rep) { *rep = local_rep; }
          return local_rep.err;
        }
        uint32_t depth = (uint32_t)(-lo);
        if (depth > local_rep.max_stack_depth_bytes) {
          local_rep.max_stack_depth_bytes = depth;
        }
      }
      if (pc + 1U >= len) {
        local_rep.err = ZC_EBPF_VER_ERR_MISSING_EXIT;
        local_rep.fail_pc = pc;
        if (rep) { *rep = local_rep; }
        return local_rep.err;
      }
    } else if (cls == ZC_BPF_ALU || cls == ZC_BPF_ALU64) {
      if (!zc_ebpf_is_valid_alu_op(op, sk)) {
        local_rep.err = ZC_EBPF_VER_ERR_INVALID_OPCODE;
        local_rep.fail_pc = pc;
        if (rep) { *rep = local_rep; }
        return local_rep.err;
      }
      if (ins.dst == ZC_EBPF_REG_FP) {
        local_rep.err = ZC_EBPF_VER_ERR_WRITE_R10;
        local_rep.fail_pc = pc;
        if (rep) { *rep = local_rep; }
        return local_rep.err;
      }
      if (pc + 1U >= len) {
        local_rep.err = ZC_EBPF_VER_ERR_MISSING_EXIT;
        local_rep.fail_pc = pc;
        if (rep) { *rep = local_rep; }
        return local_rep.err;
      }
    } else if (cls == ZC_BPF_JMP || cls == ZC_BPF_JMP32) {
      if (op == ZC_BPF_CALL) {
        local_rep.num_calls++;
        local_rep.err = ZC_EBPF_VER_ERR_DISALLOWED_CALL;
        local_rep.fail_pc = pc;
        if (rep) { *rep = local_rep; }
        return local_rep.err;
      }
      if (!zc_ebpf_is_valid_jmp_op(cls, op, sk)) {
        local_rep.err = ZC_EBPF_VER_ERR_INVALID_OPCODE;
        local_rep.fail_pc = pc;
        if (rep) { *rep = local_rep; }
        return local_rep.err;
      }
      if (op != ZC_BPF_EXIT) {
        local_rep.num_jumps++;
        if (ins.off < 0) {
          local_rep.num_backward_jumps++;
          local_rep.err = ZC_EBPF_VER_ERR_BACKWARD_JUMP;
          local_rep.fail_pc = pc;
          if (rep) { *rep = local_rep; }
          return local_rep.err;
        }
        int64_t tgt = (int64_t)pc + 1LL + (int64_t)ins.off;
        if (tgt < 0LL || tgt >= (int64_t)len) {
          local_rep.err = ZC_EBPF_VER_ERR_JUMP_OOB;
          local_rep.fail_pc = pc;
          if (rep) { *rep = local_rep; }
          return local_rep.err;
        }
        ws->is_jump_target[(uint32_t)tgt] = 1U;
        if (op != ZC_BPF_JA && pc + 1U >= len) {
          local_rep.err = ZC_EBPF_VER_ERR_MISSING_EXIT;
          local_rep.fail_pc = pc;
          if (rep) { *rep = local_rep; }
          return local_rep.err;
        }
      }
    } else {
      local_rep.err = ZC_EBPF_VER_ERR_INVALID_OPCODE;
      local_rep.fail_pc = pc;
      if (rep) { *rep = local_rep; }
      return local_rep.err;
    }

    pc++;
  }

  /* Ensure no jump targets the continuation slot of a 128-bit LD_IMM64 instruction. */
  for (uint32_t k = 0U; k < len; ++k) {
    if (ws->is_jump_target[k] != 0U && ws->is_second_slot[k] != 0U) {
      local_rep.err = ZC_EBPF_VER_ERR_JUMP_MID_LD64;
      local_rep.fail_pc = k;
      if (rep) { *rep = local_rep; }
      return local_rep.err;
    }
  }

  /* Pass 2: Forward basic-block non-zero register dataflow proving 0 division-by-zero. */
  uint32_t nz_mask = 0U;
  pc = 0U;
  while (pc < len) {
    if (ws->is_jump_target[pc] != 0U) {
      nz_mask = 0U;
    }
    zc_ebpf_insn_s ins = zc_ebpf_decode(insns[pc]);
    uint8_t cls = ZC_BPF_CLASS(ins.code);
    uint8_t op = ZC_BPF_OP(ins.code);
    uint8_t sk = ZC_BPF_SRC(ins.code);

    if (ins.code == ZC_BPF_LD_IMM64) {
      nz_mask &= ~(1U << ins.dst);
      pc += 2U;
      continue;
    }
    if (cls == ZC_BPF_ALU || cls == ZC_BPF_ALU64) {
      if (op == ZC_BPF_DIV || op == ZC_BPF_MOD) {
        if (sk == ZC_BPF_K) {
          if (ins.imm == 0) {
            local_rep.err = ZC_EBPF_VER_ERR_DIV_BY_ZERO;
            local_rep.fail_pc = pc;
            if (rep) { *rep = local_rep; }
            return local_rep.err;
          }
        } else {
          if (cls != ZC_BPF_ALU64 || (nz_mask & (1U << ins.src)) == 0U) {
            local_rep.err = ZC_EBPF_VER_ERR_DIV_BY_ZERO;
            local_rep.fail_pc = pc;
            if (rep) { *rep = local_rep; }
            return local_rep.err;
          }
        }
        local_rep.num_divs_verified++;
      }
      if (op == ZC_BPF_MOV && sk == ZC_BPF_K && ins.imm != 0) {
        nz_mask |= (1U << ins.dst);
      } else {
        nz_mask &= ~(1U << ins.dst);
      }
    } else if (cls == ZC_BPF_LDX) {
      nz_mask &= ~(1U << ins.dst);
    } else if (cls == ZC_BPF_JMP || cls == ZC_BPF_JMP32) {
      if (op == ZC_BPF_JA || op == ZC_BPF_EXIT) {
        nz_mask = 0U;
      } else if (cls == ZC_BPF_JMP && op == ZC_BPF_JEQ && sk == ZC_BPF_K && ins.imm == 0) {
        /* If 64-bit `dst == 0` jumps away, the fallthrough edge guarantees `dst != 0`. */
        nz_mask |= (1U << ins.dst);
      }
    }
    pc++;
  }

  /* Pass 3: Exact reverse-topological DAG longest-path bound (`max_exec_insns <= len`). */
  for (uint32_t rev = len; rev > 0U; --rev) {
    uint32_t k = rev - 1U;
    if (ws->is_second_slot[k] != 0U) {
      continue;
    }
    zc_ebpf_insn_s ins = zc_ebpf_decode(insns[k]);
    uint8_t cls = ZC_BPF_CLASS(ins.code);
    uint8_t op = ZC_BPF_OP(ins.code);

    if (ins.code == ZC_BPF_LD_IMM64) {
      ws->dag_max_steps[k] = 1U + ws->dag_max_steps[k + 2U];
    } else if (cls == ZC_BPF_JMP || cls == ZC_BPF_JMP32) {
      if (op == ZC_BPF_EXIT) {
        ws->dag_max_steps[k] = 1U;
      } else if (op == ZC_BPF_JA) {
        uint32_t tgt = (uint32_t)((int32_t)k + 1 + (int32_t)ins.off);
        ws->dag_max_steps[k] = 1U + ws->dag_max_steps[tgt];
      } else {
        uint32_t tgt = (uint32_t)((int32_t)k + 1 + (int32_t)ins.off);
        uint32_t a = ws->dag_max_steps[k + 1U];
        uint32_t b = ws->dag_max_steps[tgt];
        ws->dag_max_steps[k] = 1U + ((a > b) ? a : b);
      }
    } else {
      ws->dag_max_steps[k] = 1U + ws->dag_max_steps[k + 1U];
    }
  }

  local_rep.max_exec_insns = ws->dag_max_steps[0];
  local_rep.err = ZC_EBPF_VER_OK;
  if (rep) { *rep = local_rep; }
  return ZC_EBPF_VER_OK;
}

/* ============================================================================
 * 4. Strict ISO C11 Real Linux eBPF 64-Bit ISA VM (`zc_ebpf_vm_exec`)
 * ============================================================================ */

typedef enum {
  ZC_EBPF_VM_OK = 0,
  ZC_EBPF_VM_ERR_BAD_PC = 1,
  ZC_EBPF_VM_ERR_STEP_LIMIT = 2,
  ZC_EBPF_VM_ERR_BAD_OPCODE = 3,
  ZC_EBPF_VM_ERR_BAD_REG = 4,
  ZC_EBPF_VM_ERR_MEM_FAULT = 5,
  ZC_EBPF_VM_ERR_DIV_ZERO = 6
} zc_ebpf_vm_err_e;

static inline bool zc_ebpf_mem_read(uint64_t vaddr, uint32_t width,
                                    const uint8_t *ctx_buf, size_t ctx_len,
                                    const uint8_t *tbl_buf, size_t tbl_len,
                                    const uint8_t *stack_buf,
                                    uint64_t *out_val) {
  const uint8_t *src = NULL;
  if (ctx_buf && vaddr >= ZC_EBPF_VADDR_CTX &&
      vaddr - ZC_EBPF_VADDR_CTX + (uint64_t)width <= (uint64_t)ctx_len) {
    src = ctx_buf + (size_t)(vaddr - ZC_EBPF_VADDR_CTX);
  } else if (tbl_buf && vaddr >= ZC_EBPF_VADDR_TBL &&
             vaddr - ZC_EBPF_VADDR_TBL + (uint64_t)width <= (uint64_t)tbl_len) {
    src = tbl_buf + (size_t)(vaddr - ZC_EBPF_VADDR_TBL);
  } else if (vaddr >= ZC_EBPF_VADDR_STACK &&
             vaddr - ZC_EBPF_VADDR_STACK + (uint64_t)width <= (uint64_t)ZC_EBPF_MAX_STACK_BYTES) {
    src = stack_buf + (size_t)(vaddr - ZC_EBPF_VADDR_STACK);
  } else {
    return false;
  }

  if (width == 1U) {
    uint8_t v = 0U;
    memcpy(&v, src, 1U);
    *out_val = (uint64_t)v;
  } else if (width == 2U) {
    uint16_t v = 0U;
    memcpy(&v, src, 2U);
    *out_val = (uint64_t)v;
  } else if (width == 4U) {
    uint32_t v = 0U;
    memcpy(&v, src, 4U);
    *out_val = (uint64_t)v;
  } else if (width == 8U) {
    uint64_t v = 0ULL;
    memcpy(&v, src, 8U);
    *out_val = v;
  } else {
    return false;
  }
  return true;
}

static inline bool zc_ebpf_mem_write(uint64_t vaddr, uint32_t width, uint64_t val,
                                     uint8_t *ctx_buf, size_t ctx_len,
                                     uint8_t *stack_buf) {
  uint8_t *dst = NULL;
  if (ctx_buf && vaddr >= ZC_EBPF_VADDR_CTX &&
      vaddr - ZC_EBPF_VADDR_CTX + (uint64_t)width <= (uint64_t)ctx_len) {
    dst = ctx_buf + (size_t)(vaddr - ZC_EBPF_VADDR_CTX);
  } else if (vaddr >= ZC_EBPF_VADDR_STACK &&
             vaddr - ZC_EBPF_VADDR_STACK + (uint64_t)width <= (uint64_t)ZC_EBPF_MAX_STACK_BYTES) {
    dst = stack_buf + (size_t)(vaddr - ZC_EBPF_VADDR_STACK);
  } else {
    /* Note: `tbl_buf` is strictly READ-ONLY in the sandboxed eBPF VM! */
    return false;
  }

  if (width == 1U) {
    uint8_t v = (uint8_t)val;
    memcpy(dst, &v, 1U);
  } else if (width == 2U) {
    uint16_t v = (uint16_t)val;
    memcpy(dst, &v, 2U);
  } else if (width == 4U) {
    uint32_t v = (uint32_t)val;
    memcpy(dst, &v, 4U);
  } else if (width == 8U) {
    memcpy(dst, &val, 8U);
  } else {
    return false;
  }
  return true;
}

/* Portable UB-free arithmetic right shift on unsigned 64-bit / 32-bit bit patterns. */
static inline uint64_t zc_ebpf_arsh64(uint64_t x, uint32_t sh) {
  sh &= 63U;
  if (sh == 0U) {
    return x;
  }
  if ((x & (UINT64_C(1) << 63U)) != 0ULL) {
    return (x >> sh) | (~UINT64_C(0) << (64U - sh));
  }
  return x >> sh;
}

static inline uint32_t zc_ebpf_arsh32(uint32_t x, uint32_t sh) {
  sh &= 31U;
  if (sh == 0U) {
    return x;
  }
  if ((x & (UINT32_C(1) << 31U)) != 0U) {
    return (x >> sh) | (~UINT32_C(0) << (32U - sh));
  }
  return x >> sh;
}

static inline int64_t zc_ebpf_u64_to_i64(uint64_t u) {
  int64_t s = 0;
  memcpy(&s, &u, sizeof(s));
  return s;
}

static inline int32_t zc_ebpf_u32_to_i32(uint32_t u) {
  int32_t s = 0;
  memcpy(&s, &u, sizeof(s));
  return s;
}

static inline zc_ebpf_vm_err_e zc_ebpf_vm_exec(const uint64_t *insns,
                                               uint32_t len,
                                               void *ctx_ptr, size_t ctx_len,
                                               const void *tbl_ptr, size_t tbl_len,
                                               uint32_t max_steps,
                                               uint64_t *out_r0,
                                               uint32_t *out_steps_exec) {
  uint64_t regs[ZC_EBPF_NUM_REGS];
  uint8_t stack[ZC_EBPF_MAX_STACK_BYTES];
  memset(regs, 0, sizeof(regs));
  memset(stack, 0, sizeof(stack));

  uint8_t *ctx_buf = (uint8_t *)ctx_ptr;
  const uint8_t *tbl_buf = (const uint8_t *)tbl_ptr;

  regs[1] = ctx_buf ? ZC_EBPF_VADDR_CTX : 0ULL;
  regs[2] = tbl_buf ? ZC_EBPF_VADDR_TBL : 0ULL;
  regs[ZC_EBPF_REG_FP] = ZC_EBPF_VADDR_STACK + (uint64_t)ZC_EBPF_MAX_STACK_BYTES;

  uint32_t pc = 0U;
  uint32_t steps = 0U;

  while (steps < max_steps) {
    if (pc >= len) {
      if (out_steps_exec) { *out_steps_exec = steps; }
      return ZC_EBPF_VM_ERR_BAD_PC;
    }

    zc_ebpf_insn_s ins = zc_ebpf_decode(insns[pc]);
    if (ins.dst >= ZC_EBPF_NUM_REGS || ins.src >= ZC_EBPF_NUM_REGS) {
      if (out_steps_exec) { *out_steps_exec = steps; }
      return ZC_EBPF_VM_ERR_BAD_REG;
    }

    steps++;
    uint8_t cls = ZC_BPF_CLASS(ins.code);
    uint8_t op = ZC_BPF_OP(ins.code);
    uint8_t sk = ZC_BPF_SRC(ins.code);

    if (ins.code == ZC_BPF_LD_IMM64) {
      if (pc + 1U >= len) {
        if (out_steps_exec) { *out_steps_exec = steps; }
        return ZC_EBPF_VM_ERR_BAD_PC;
      }
      zc_ebpf_insn_s hi = zc_ebpf_decode(insns[pc + 1U]);
      uint64_t lo32 = (uint64_t)(uint32_t)ins.imm;
      uint64_t hi32 = (uint64_t)(uint32_t)hi.imm;
      regs[ins.dst] = lo32 | (hi32 << 32U);
      pc += 2U;
      continue;
    }

    if (cls == ZC_BPF_LDX) {
      uint32_t w = zc_ebpf_mem_width(ins.code);
      uint64_t addr = regs[ins.src] + (uint64_t)(int64_t)ins.off;
      uint64_t val = 0ULL;
      if (!zc_ebpf_mem_read(addr, w, ctx_buf, ctx_len, tbl_buf, tbl_len, stack, &val)) {
        if (out_steps_exec) { *out_steps_exec = steps; }
        return ZC_EBPF_VM_ERR_MEM_FAULT;
      }
      regs[ins.dst] = val;
      pc++;
      continue;
    }

    if (cls == ZC_BPF_ST || cls == ZC_BPF_STX) {
      uint32_t w = zc_ebpf_mem_width(ins.code);
      uint64_t addr = regs[ins.dst] + (uint64_t)(int64_t)ins.off;
      uint64_t val = (cls == ZC_BPF_STX) ? regs[ins.src] : (uint64_t)(int64_t)ins.imm;
      if (!zc_ebpf_mem_write(addr, w, val, ctx_buf, ctx_len, stack)) {
        if (out_steps_exec) { *out_steps_exec = steps; }
        return ZC_EBPF_VM_ERR_MEM_FAULT;
      }
      pc++;
      continue;
    }

    if (cls == ZC_BPF_ALU64) {
      uint64_t d = regs[ins.dst];
      uint64_t s = (sk == ZC_BPF_X) ? regs[ins.src] : (uint64_t)(int64_t)ins.imm;
      switch (op) {
        case ZC_BPF_ADD:  regs[ins.dst] = d + s; break;
        case ZC_BPF_SUB:  regs[ins.dst] = d - s; break;
        case ZC_BPF_MUL:  regs[ins.dst] = d * s; break;
        case ZC_BPF_DIV:
          if (s == 0ULL) {
            if (out_steps_exec) { *out_steps_exec = steps; }
            return ZC_EBPF_VM_ERR_DIV_ZERO;
          }
          regs[ins.dst] = d / s;
          break;
        case ZC_BPF_OR:   regs[ins.dst] = d | s; break;
        case ZC_BPF_AND:  regs[ins.dst] = d & s; break;
        case ZC_BPF_LSH:  regs[ins.dst] = d << (uint32_t)(s & 63ULL); break;
        case ZC_BPF_RSH:  regs[ins.dst] = d >> (uint32_t)(s & 63ULL); break;
        case ZC_BPF_NEG:  regs[ins.dst] = (uint64_t)(0ULL - d); break;
        case ZC_BPF_MOD:
          if (s == 0ULL) {
            if (out_steps_exec) { *out_steps_exec = steps; }
            return ZC_EBPF_VM_ERR_DIV_ZERO;
          }
          regs[ins.dst] = d % s;
          break;
        case ZC_BPF_XOR:  regs[ins.dst] = d ^ s; break;
        case ZC_BPF_MOV:  regs[ins.dst] = s; break;
        case ZC_BPF_ARSH: regs[ins.dst] = zc_ebpf_arsh64(d, (uint32_t)s); break;
        default:
          if (out_steps_exec) { *out_steps_exec = steps; }
          return ZC_EBPF_VM_ERR_BAD_OPCODE;
      }
      pc++;
      continue;
    }

    if (cls == ZC_BPF_ALU) {
      uint32_t d = (uint32_t)regs[ins.dst];
      uint32_t s = (sk == ZC_BPF_X) ? (uint32_t)regs[ins.src] : (uint32_t)ins.imm;
      uint32_t res = 0U;
      switch (op) {
        case ZC_BPF_ADD:  res = d + s; break;
        case ZC_BPF_SUB:  res = d - s; break;
        case ZC_BPF_MUL:  res = d * s; break;
        case ZC_BPF_DIV:
          if (s == 0U) {
            if (out_steps_exec) { *out_steps_exec = steps; }
            return ZC_EBPF_VM_ERR_DIV_ZERO;
          }
          res = d / s;
          break;
        case ZC_BPF_OR:   res = d | s; break;
        case ZC_BPF_AND:  res = d & s; break;
        case ZC_BPF_LSH:  res = d << (s & 31U); break;
        case ZC_BPF_RSH:  res = d >> (s & 31U); break;
        case ZC_BPF_NEG:  res = (uint32_t)(0U - d); break;
        case ZC_BPF_MOD:
          if (s == 0U) {
            if (out_steps_exec) { *out_steps_exec = steps; }
            return ZC_EBPF_VM_ERR_DIV_ZERO;
          }
          res = d % s;
          break;
        case ZC_BPF_XOR:  res = d ^ s; break;
        case ZC_BPF_MOV:  res = s; break;
        case ZC_BPF_ARSH: res = zc_ebpf_arsh32(d, s); break;
        default:
          if (out_steps_exec) { *out_steps_exec = steps; }
          return ZC_EBPF_VM_ERR_BAD_OPCODE;
      }
      /* RFC 9669: all 32-bit ALU operations zero-extend into 64-bit destination register. */
      regs[ins.dst] = (uint64_t)res;
      pc++;
      continue;
    }

    if (cls == ZC_BPF_JMP) {
      if (op == ZC_BPF_EXIT) {
        if (out_r0) { *out_r0 = regs[0]; }
        if (out_steps_exec) { *out_steps_exec = steps; }
        return ZC_EBPF_VM_OK;
      }
      if (op == ZC_BPF_JA) {
        int64_t next_pc = (int64_t)pc + 1LL + (int64_t)ins.off;
        if (next_pc < 0LL || next_pc >= (int64_t)len) {
          if (out_steps_exec) { *out_steps_exec = steps; }
          return ZC_EBPF_VM_ERR_BAD_PC;
        }
        pc = (uint32_t)next_pc;
        continue;
      }
      uint64_t d = regs[ins.dst];
      uint64_t s = (sk == ZC_BPF_X) ? regs[ins.src] : (uint64_t)(int64_t)ins.imm;
      bool take = false;
      switch (op) {
        case ZC_BPF_JEQ:  take = (d == s); break;
        case ZC_BPF_JGT:  take = (d > s); break;
        case ZC_BPF_JGE:  take = (d >= s); break;
        case ZC_BPF_JSET: take = ((d & s) != 0ULL); break;
        case ZC_BPF_JNE:  take = (d != s); break;
        case ZC_BPF_JSGT: take = (zc_ebpf_u64_to_i64(d) > zc_ebpf_u64_to_i64(s)); break;
        case ZC_BPF_JSGE: take = (zc_ebpf_u64_to_i64(d) >= zc_ebpf_u64_to_i64(s)); break;
        case ZC_BPF_JLT:  take = (d < s); break;
        case ZC_BPF_JLE:  take = (d <= s); break;
        case ZC_BPF_JSLT: take = (zc_ebpf_u64_to_i64(d) < zc_ebpf_u64_to_i64(s)); break;
        case ZC_BPF_JSLE: take = (zc_ebpf_u64_to_i64(d) <= zc_ebpf_u64_to_i64(s)); break;
        default:
          if (out_steps_exec) { *out_steps_exec = steps; }
          return ZC_EBPF_VM_ERR_BAD_OPCODE;
      }
      if (take) {
        int64_t next_pc = (int64_t)pc + 1LL + (int64_t)ins.off;
        if (next_pc < 0LL || next_pc >= (int64_t)len) {
          if (out_steps_exec) { *out_steps_exec = steps; }
          return ZC_EBPF_VM_ERR_BAD_PC;
        }
        pc = (uint32_t)next_pc;
      } else {
        pc++;
      }
      continue;
    }

    if (cls == ZC_BPF_JMP32) {
      uint32_t d = (uint32_t)regs[ins.dst];
      uint32_t s = (sk == ZC_BPF_X) ? (uint32_t)regs[ins.src] : (uint32_t)ins.imm;
      bool take = false;
      switch (op) {
        case ZC_BPF_JEQ:  take = (d == s); break;
        case ZC_BPF_JGT:  take = (d > s); break;
        case ZC_BPF_JGE:  take = (d >= s); break;
        case ZC_BPF_JSET: take = ((d & s) != 0U); break;
        case ZC_BPF_JNE:  take = (d != s); break;
        case ZC_BPF_JSGT: take = (zc_ebpf_u32_to_i32(d) > zc_ebpf_u32_to_i32(s)); break;
        case ZC_BPF_JSGE: take = (zc_ebpf_u32_to_i32(d) >= zc_ebpf_u32_to_i32(s)); break;
        case ZC_BPF_JLT:  take = (d < s); break;
        case ZC_BPF_JLE:  take = (d <= s); break;
        case ZC_BPF_JSLT: take = (zc_ebpf_u32_to_i32(d) < zc_ebpf_u32_to_i32(s)); break;
        case ZC_BPF_JSLE: take = (zc_ebpf_u32_to_i32(d) <= zc_ebpf_u32_to_i32(s)); break;
        default:
          if (out_steps_exec) { *out_steps_exec = steps; }
          return ZC_EBPF_VM_ERR_BAD_OPCODE;
      }
      if (take) {
        int64_t next_pc = (int64_t)pc + 1LL + (int64_t)ins.off;
        if (next_pc < 0LL || next_pc >= (int64_t)len) {
          if (out_steps_exec) { *out_steps_exec = steps; }
          return ZC_EBPF_VM_ERR_BAD_PC;
        }
        pc = (uint32_t)next_pc;
      } else {
        pc++;
      }
      continue;
    }

    if (out_steps_exec) { *out_steps_exec = steps; }
    return ZC_EBPF_VM_ERR_BAD_OPCODE;
  }

  if (out_steps_exec) { *out_steps_exec = steps; }
  return ZC_EBPF_VM_ERR_STEP_LIMIT;
}

/* ============================================================================
 * 5. Verified Embedded Real Linux eBPF ELF64 Bytecode
 *    Source: `csrc/scx_zc_biglittle_bpf.c`
 *    Section: `struct_ops/zc_bl_dispatch`
 *    Compiler: `clang --target=bpf -O2 -Wall -Wextra -Werror -c`
 * ============================================================================ */

#define ZC_REAL_EBPF_INSNS_LEN 6361U
#define ZC_REAL_EBPF_BYTECODE_BYTES 50888U
#define ZC_REAL_EBPF_SHA256 "9376a8bbdad9b66ae5f13bcc436b1a1c618a8d1a59c451ec451727289e08a5c1"

static const uint64_t ZC_REAL_EBPF_INSNS[ZC_REAL_EBPF_INSNS_LEN] = {
  UINT64_C(0x00000000000000b7), UINT64_C(0x0000000018d60115), UINT64_C(0x0000000018d50215), UINT64_C(0x00000000000003b4),
  UINT64_C(0x0000000000303163), UINT64_C(0x00000010000003b4), UINT64_C(0x0000000000c83163), UINT64_C(0xffffffff000003b7),
  UINT64_C(0x0000000000a0317b), UINT64_C(0x00000000000004b7), UINT64_C(0x000000000040417b), UINT64_C(0x00000000ff981a7b),
  UINT64_C(0x00000000000003b7), UINT64_C(0x00000000ff903a7b), UINT64_C(0x000000000048417b), UINT64_C(0x00000000ffa82a7b),
  UINT64_C(0x0000000000002161), UINT64_C(0x00000001000007b4), UINT64_C(0x00000000ffa01a7b), UINT64_C(0x0000000018c10116),
  UINT64_C(0x00000000ffa0a179), UINT64_C(0x0000000418bf0126), UINT64_C(0x00000000ffa8a179), UINT64_C(0x0000000000041161),
  UINT64_C(0x00000000000012bc), UINT64_C(0xfffffffc00000204), UINT64_C(0xfffffffd18ba02a6), UINT64_C(0x00000000000002b4),
  UINT64_C(0x00000000ffa0a379), UINT64_C(0x00000002001e03a6), UINT64_C(0x00000000ffa8a479), UINT64_C(0x0000000000204279),
  UINT64_C(0x0000000000684379), UINT64_C(0x00000000000423ad), UINT64_C(0x00000000000002b4), UINT64_C(0x0000000000304379),
  UINT64_C(0x0000000000784479), UINT64_C(0x00000000000134bd), UINT64_C(0x00000001000002b4), UINT64_C(0x00000000ffa0a379),
  UINT64_C(0x0000000200130316), UINT64_C(0x00000000ffa8a579), UINT64_C(0x0000000000685379), UINT64_C(0x0000000000b05479),
  UINT64_C(0x00000000000334ad), UINT64_C(0x0000000000785379), UINT64_C(0x0000000000c05479), UINT64_C(0x00000000000134bd),
  UINT64_C(0x00000001000002b4), UINT64_C(0x00000000ffa0a379), UINT64_C(0x00000004000903a6), UINT64_C(0x00000000ffa8a479),
  UINT64_C(0x0000000000b04379), UINT64_C(0x0000000000f84479), UINT64_C(0x00000000000434ad), UINT64_C(0x00000000ffa8a479),
  UINT64_C(0x0000000000c04379), UINT64_C(0x0000000001084479), UINT64_C(0x00000000000134bd), UINT64_C(0x00000001000002b4),
  UINT64_C(0x00000002000d01a6), UINT64_C(0x00000000ffa8a379), UINT64_C(0x0000000001483479), UINT64_C(0x0000000001783579),
  UINT64_C(0x00000001000003b4), UINT64_C(0x00000000000145ad), UINT64_C(0x00000000000023bc), UINT64_C(0x00000000000032bc),
  UINT64_C(0x0000000200050116), UINT64_C(0x00000000ffa8a279), UINT64_C(0x0000000001782179), UINT64_C(0x0000000001a82479),
  UINT64_C(0x00000000000032bc), UINT64_C(0x00000000188b14ad), UINT64_C(0x00000000188a0256), UINT64_C(0x00000000ffa8a579),
  UINT64_C(0x000001c800000507), UINT64_C(0x00000000ff705a7b), UINT64_C(0x0000000000585879), UINT64_C(0x00000000000081bf),
  UINT64_C(0xfffe795f00000107), UINT64_C(0xfffe7960188301a5), UINT64_C(0x0000000000505179), UINT64_C(0x00000000ff881a7b),
  UINT64_C(0xffffffc000000107), UINT64_C(0xffffffc1187f01a5), UINT64_C(0x0000000000405179), UINT64_C(0x86a0000000000218),
  UINT64_C(0x0000000100000000), UINT64_C(0x00000000187b212d), UINT64_C(0x0000000000385179), UINT64_C(0x000000001879212d),
  UINT64_C(0x0000000000305279), UINT64_C(0x000186a018770225), UINT64_C(0x0000000018760115), UINT64_C(0x0000000000185179),
  UINT64_C(0x0000000000005479), UINT64_C(0x00000000187314ad), UINT64_C(0x00000000000042bf), UINT64_C(0xfffeffff00000207),
  UINT64_C(0xffff0000187002a5), UINT64_C(0x00000000186f0115), UINT64_C(0x0000000000285279), UINT64_C(0x00000000ff802a7b),
  UINT64_C(0x00000000186c0215), UINT64_C(0x0000000000085379), UINT64_C(0x05f5e100186a0325), UINT64_C(0x0000000000105379),
  UINT64_C(0x05f5e10018680325), UINT64_C(0x0000000000205379), UINT64_C(0x05f5e10018660325), UINT64_C(0x0000000000485379),
  UINT64_C(0x05f5e10018640325), UINT64_C(0x0000000000805079), UINT64_C(0x0000000000605379), UINT64_C(0x000000001861302d),
  UINT64_C(0x00000000ff88a279), UINT64_C(0x00000000185f32ad), UINT64_C(0x0000000001785279), UINT64_C(0x00000000ff782a7b),
  UINT64_C(0x00000000185c32ad), UINT64_C(0x0000000000685079), UINT64_C(0x00000000185a08ad), UINT64_C(0x0000000001c05679),
  UINT64_C(0x000000001858602d), UINT64_C(0x0000000000c05979), UINT64_C(0x0000000000b85679), UINT64_C(0x000000001855962d),
  UINT64_C(0x0000000000d05279), UINT64_C(0x0000000000c85979), UINT64_C(0x000000001852292d), UINT64_C(0x000000000000141f),
  UINT64_C(0x00000000ff80a179), UINT64_C(0x00000000184f412d), UINT64_C(0x000000000000081f), UINT64_C(0x0000000000b05179),
  UINT64_C(0x00000000184c18ad), UINT64_C(0x000000000000181f), UINT64_C(0x00000000184a68ad), UINT64_C(0x000000000000681f),
  UINT64_C(0x000000001848892d), UINT64_C(0x00000000ff88a079), UINT64_C(0x000000000000301f), UINT64_C(0x0000000000e85179),
  UINT64_C(0x000000000001103d), UINT64_C(0x00000000000001bf), UINT64_C(0x0000000000f85479), UINT64_C(0x000000000001403d),
  UINT64_C(0x00000000000004bf), UINT64_C(0x0000000001105279), UINT64_C(0x00000000ff78a679), UINT64_C(0x000000000001203d),
  UINT64_C(0x00000000000002bf), UINT64_C(0x000000000000361f), UINT64_C(0x0000000001205379), UINT64_C(0x000000000001303d),
  UINT64_C(0x00000000000003bf), UINT64_C(0x000000000001063d), UINT64_C(0x00000000000060bf), UINT64_C(0x00000000000114bd),
  UINT64_C(0x00000000000041bf), UINT64_C(0x00000000000123bd), UINT64_C(0x00000000000032bf), UINT64_C(0x000000000000120f),
  UINT64_C(0x00000002000007b4), UINT64_C(0x00000000182f022d), UINT64_C(0x0000000001905179), UINT64_C(0x0000000001985279),
  UINT64_C(0x00000000182c122d), UINT64_C(0x00000000ffa8a579), UINT64_C(0x0000039000000507), UINT64_C(0x00000000ff685a7b),
  UINT64_C(0x0000000000585879), UINT64_C(0x00000000000081bf), UINT64_C(0xfffe795f00000107), UINT64_C(0x00000001000007b4),
  UINT64_C(0xfffe7960182401a5), UINT64_C(0x0000000000505179), UINT64_C(0x00000000ff881a7b), UINT64_C(0xffffffc000000107),
  UINT64_C(0xffffffc1182001a5), UINT64_C(0x0000000000405179), UINT64_C(0x86a0000000000218), UINT64_C(0x0000000100000000),
  UINT64_C(0x00000000181c212d), UINT64_C(0x0000000000385179), UINT64_C(0x00000000181a212d), UINT64_C(0x0000000000305279),
  UINT64_C(0x000186a018180225), UINT64_C(0x0000000018170115), UINT64_C(0x0000000000185179), UINT64_C(0x0000000000005479),
  UINT64_C(0x00000000181414ad), UINT64_C(0x00000000000042bf), UINT64_C(0xfffeffff00000207), UINT64_C(0xffff0000181102a5),
  UINT64_C(0x0000000018100115), UINT64_C(0x0000000000285279), UINT64_C(0x00000000ff802a7b), UINT64_C(0x00000000180d0215),
  UINT64_C(0x0000000000085379), UINT64_C(0x05f5e100180b0325), UINT64_C(0x0000000000105379), UINT64_C(0x05f5e10018090325),
  UINT64_C(0x0000000000205379), UINT64_C(0x05f5e10018070325), UINT64_C(0x0000000000485379), UINT64_C(0x05f5e10018050325),
  UINT64_C(0x0000000000805079), UINT64_C(0x0000000000605379), UINT64_C(0x000000001802302d), UINT64_C(0x00000000ff88a279),
  UINT64_C(0x00000000180032ad), UINT64_C(0x0000000001785279), UINT64_C(0x00000000ff782a7b), UINT64_C(0x0000000017fd32ad),
  UINT64_C(0x0000000000685679), UINT64_C(0x0000000017fb68ad), UINT64_C(0x0000000001c05079), UINT64_C(0x0000000017f9062d),
  UINT64_C(0x0000000000c05979), UINT64_C(0x0000000000b85079), UINT64_C(0x0000000017f6902d), UINT64_C(0x0000000000d05279),
  UINT64_C(0x0000000000c85979), UINT64_C(0x0000000017f3292d), UINT64_C(0x000000000000141f), UINT64_C(0x00000000ff80a179),
  UINT64_C(0x0000000017f0412d), UINT64_C(0x000000000000681f), UINT64_C(0x0000000000b05179), UINT64_C(0x0000000017ed18ad),
  UINT64_C(0x000000000000181f), UINT64_C(0x0000000017eb08ad), UINT64_C(0x000000000000081f), UINT64_C(0x0000000017e9892d),
  UINT64_C(0x00000000ff88a079), UINT64_C(0x000000000000301f), UINT64_C(0x0000000000e85179), UINT64_C(0x000000000001103d),
  UINT64_C(0x00000000000001bf), UINT64_C(0x0000000000f85479), UINT64_C(0x000000000001403d), UINT64_C(0x00000000000004bf),
  UINT64_C(0x0000000001105279), UINT64_C(0x00000000ff78a679), UINT64_C(0x000000000001203d), UINT64_C(0x00000000000002bf),
  UINT64_C(0x000000000000361f), UINT64_C(0x0000000001205379), UINT64_C(0x000000000001303d), UINT64_C(0x00000000000003bf),
  UINT64_C(0x000000000001063d), UINT64_C(0x00000000000060bf), UINT64_C(0x00000000000114bd), UINT64_C(0x00000000000041bf),
  UINT64_C(0x00000000000123bd), UINT64_C(0x00000000000032bf), UINT64_C(0x000000000000120f), UINT64_C(0x00000002000007b4),
  UINT64_C(0x0000000017d0022d), UINT64_C(0x0000000001905179), UINT64_C(0x0000000001985279), UINT64_C(0x0000000017cd122d),
  UINT64_C(0x00000000ff98a479), UINT64_C(0x0000000000204161), UINT64_C(0x00000001000000b4), UINT64_C(0x00000000fee81a63),
  UINT64_C(0x0000000000010156), UINT64_C(0x00000000000000b4), UINT64_C(0x00000000ffa8a579), UINT64_C(0x00000000000052bf),
  UINT64_C(0x0000001800000207), UINT64_C(0x0000000000284161), UINT64_C(0x00000000ff002a7b), UINT64_C(0x00000000001e0116),
  UINT64_C(0x00000000ffa0a379), UINT64_C(0xffffffff00000304), UINT64_C(0x0000004800000327), UINT64_C(0x00000000000021bf),
  UINT64_C(0x000000000000310f), UINT64_C(0x0000000000081279), UINT64_C(0x0000000000101379), UINT64_C(0x000000000000230f),
  UINT64_C(0x0000000001405179), UINT64_C(0x000000000000130f), UINT64_C(0x0000000000085179), UINT64_C(0x000000000000130f),
  UINT64_C(0x00000000000001b4), UINT64_C(0x00000000fef81a7b), UINT64_C(0x00000001000001b4), UINT64_C(0x0000000000004279),
  UINT64_C(0x00000000000005bc), UINT64_C(0x00000001000006b4), UINT64_C(0x00000000fef06a63), UINT64_C(0x000000000018232d),
  UINT64_C(0x00000000000001b4), UINT64_C(0x00000001000005b4), UINT64_C(0x0000000000084279), UINT64_C(0x0000000000244361),
  UINT64_C(0x00000000fef00a63), UINT64_C(0x00000001000006b4), UINT64_C(0x00000000fef86a7b), UINT64_C(0x000000000010323d),
  UINT64_C(0x00000000fef00a63), UINT64_C(0x00000000000c0005), UINT64_C(0x00000000000001b4), UINT64_C(0x00000001000005b4),
  UINT64_C(0x00000000002c4261), UINT64_C(0x00000000000023bc), UINT64_C(0x0000000100000354), UINT64_C(0x00000000fef00a63),
  UINT64_C(0x00000001000006b4), UINT64_C(0x00000000fef86a7b), UINT64_C(0x0000000000050316), UINT64_C(0x0000000100000274),
  UINT64_C(0x0000000100000254), UINT64_C(0x00000000fef02a63), UINT64_C(0x00000000000002b4), UINT64_C(0x00000000fef82a7b),
  UINT64_C(0x0000000000441463), UINT64_C(0x00000000ff70a379), UINT64_C(0x000000000000a1bf), UINT64_C(0xffffffb000000107),
  UINT64_C(0x00000000ff901a7b), UINT64_C(0x00000000000001b7), UINT64_C(0x00000000ff881a7b), UINT64_C(0x0000000000103179),
  UINT64_C(0x00000000000002b7), UINT64_C(0x00000000ff802a7b), UINT64_C(0x0000000000080115), UINT64_C(0x0000000000183279),
  UINT64_C(0x00000000000004b7), UINT64_C(0x00000000ff804a7b), UINT64_C(0x0000000000040215), UINT64_C(0x0000000000003479),
  UINT64_C(0x000000000000142f), UINT64_C(0x000000000000243f), UINT64_C(0x00000000ff804a7b), UINT64_C(0x00000000fe205a63),
  UINT64_C(0x00000000fe180a63), UINT64_C(0x0000000000203179), UINT64_C(0x0000000000060115), UINT64_C(0x0000000000283279),
  UINT64_C(0x0000000000040215), UINT64_C(0x0000000000003479), UINT64_C(0x000000000000142f), UINT64_C(0x000000000000243f),
  UINT64_C(0x00000000ff884a7b), UINT64_C(0x00000000ffa03a7b), UINT64_C(0x00000000000031bf), UINT64_C(0x00000000000006b7),
  UINT64_C(0x0000000000101379), UINT64_C(0x0000000000001279), UINT64_C(0x0000000000201479), UINT64_C(0x0000000000081579),
  UINT64_C(0x00000000000009b7), UINT64_C(0x0000000000010515), UINT64_C(0x00000000000059bf), UINT64_C(0x000000000000242f),
  UINT64_C(0x000000000000232f), UINT64_C(0x0000000000010315), UINT64_C(0x00000000000036bf), UINT64_C(0x00000000000005b7),
  UINT64_C(0x00000000000003b7), UINT64_C(0x0000000000010415), UINT64_C(0x00000000000043bf), UINT64_C(0x00000000ff583a7b),
  UINT64_C(0x000000000000292f), UINT64_C(0x0000000000301879), UINT64_C(0x00000000ffa0a779), UINT64_C(0x0000000000087179),
  UINT64_C(0x0000000000107479), UINT64_C(0x0000000000007279), UINT64_C(0x00000000ff602a7b), UINT64_C(0x0000000000207279),
  UINT64_C(0x0000000000087379), UINT64_C(0x00000000000313bd), UINT64_C(0x000000000000131f), UINT64_C(0x00000000000035bf),
  UINT64_C(0x0000000000087379), UINT64_C(0x000000000000960f), UINT64_C(0x00000000000009b7), UINT64_C(0x00000000000000b7),
  UINT64_C(0x00000000ff781a7b), UINT64_C(0x00000000000431bd), UINT64_C(0x00000000ff78a079), UINT64_C(0x000000000000301f),
  UINT64_C(0x00000000ff80a179), UINT64_C(0x000000000007102d), UINT64_C(0x00000000ff60a179), UINT64_C(0x000000000000142f),
  UINT64_C(0x0000000000187379), UINT64_C(0x000000000000032f), UINT64_C(0x00000000000234bd), UINT64_C(0x000000000000341f),
  UINT64_C(0x00000000000049bf), UINT64_C(0x00000000ff58a179), UINT64_C(0x000000000000160f), UINT64_C(0x00000000000004b7),
  UINT64_C(0x00000000000003b7), UINT64_C(0x00000000ff88a179), UINT64_C(0x000000000007102d), UINT64_C(0x00000000ff60a179),
  UINT64_C(0x000000000000122f), UINT64_C(0x0000000000287179), UINT64_C(0x000000000000012f), UINT64_C(0x00000000000212bd),
  UINT64_C(0x000000000000121f), UINT64_C(0x00000000000023bf), UINT64_C(0x000000000000682f), UINT64_C(0x00000000ff60a179),
  UINT64_C(0x000000000000152f), UINT64_C(0x000000000000590f), UINT64_C(0x000000000000390f), UINT64_C(0x0000000000487179),
  UINT64_C(0x00000000ff78a379), UINT64_C(0x00000000000213bd), UINT64_C(0x00000000000034bf), UINT64_C(0x000000000000141f),
  UINT64_C(0x0000000000307179), UINT64_C(0x000000000000912f), UINT64_C(0x0000000000387679), UINT64_C(0x000000000000362f),
  UINT64_C(0x000000000000160f), UINT64_C(0x0000000000407179), UINT64_C(0x000000000000412f), UINT64_C(0x000000000000160f),
  UINT64_C(0x00000000ffa0a979), UINT64_C(0x00000000000001b7), UINT64_C(0x00000000000186ad), UINT64_C(0x00000000000003b7),
  UINT64_C(0x00000000ffa0a279), UINT64_C(0x0000000000082079), UINT64_C(0x00000000000186ad), UINT64_C(0x00000000000086bf),
  UINT64_C(0x00000000ff783a7b), UINT64_C(0x00000000ff80a279), UINT64_C(0x000000000000200f), UINT64_C(0x0000000000109479),
  UINT64_C(0x0000000000009279), UINT64_C(0x00000000ff602a7b), UINT64_C(0x0000000000209379), UINT64_C(0x0000000000089879),
  UINT64_C(0x00000000000308bd), UINT64_C(0x000000000000081f), UINT64_C(0x00000000000081bf), UINT64_C(0x0000000000089879),
  UINT64_C(0x00000000000005b7), UINT64_C(0x00000000000002bf), UINT64_C(0x00000000000000b7), UINT64_C(0x00000000000027bf),
  UINT64_C(0x00000000000482bd), UINT64_C(0x00000000000070bf), UINT64_C(0x000000000000801f), UINT64_C(0x00000000ff80a279),
  UINT64_C(0x000000000007202d), UINT64_C(0x00000000ff60a279), UINT64_C(0x000000000000242f), UINT64_C(0x0000000000189879),
  UINT64_C(0x000000000000082f), UINT64_C(0x00000000000284bd), UINT64_C(0x000000000000841f), UINT64_C(0x00000000000045bf),
  UINT64_C(0x00000000000004b7), UINT64_C(0x00000000000008b7), UINT64_C(0x00000000ff88a279), UINT64_C(0x000000000007202d),
  UINT64_C(0x00000000ff60a279), UINT64_C(0x000000000000232f), UINT64_C(0x0000000000289279), UINT64_C(0x000000000000022f),
  UINT64_C(0x00000000000223bd), UINT64_C(0x000000000000231f), UINT64_C(0x00000000000038bf), UINT64_C(0x00000000ff60a279),
  UINT64_C(0x000000000000212f), UINT64_C(0x000000000000150f), UINT64_C(0x000000000000850f), UINT64_C(0x0000000000489179),
  UINT64_C(0x00000000000072bf), UINT64_C(0x00000000000212bd), UINT64_C(0x00000000000024bf), UINT64_C(0x000000000000141f),
  UINT64_C(0x0000000000309179), UINT64_C(0x000000000000512f), UINT64_C(0x0000000000389879), UINT64_C(0x000000000000282f),
  UINT64_C(0x000000000000180f), UINT64_C(0x0000000000409179), UINT64_C(0x000000000000412f), UINT64_C(0x000000000000180f),
  UINT64_C(0x00000000ffa0a979), UINT64_C(0x00000000ff78a779), UINT64_C(0x00000000000168ad), UINT64_C(0x00000000000072bf),
  UINT64_C(0x00000000ff602a7b), UINT64_C(0x00000000ffa0a179), UINT64_C(0x0000000000081179), UINT64_C(0x00000000000168ad),
  UINT64_C(0x00000000000068bf), UINT64_C(0x00000000ff80a679), UINT64_C(0x000000000000160f), UINT64_C(0x00000000000005b7),
  UINT64_C(0x0000000000109479), UINT64_C(0x0000000000009779), UINT64_C(0x0000000000209179), UINT64_C(0x0000000100000607),
  UINT64_C(0x0000000000089079), UINT64_C(0x00000000000003b7), UINT64_C(0x00000000000360bd), UINT64_C(0x000000000000601f),
  UINT64_C(0x00000000000003bf), UINT64_C(0x0000000000089079), UINT64_C(0x00000000000506bd), UINT64_C(0x00000000000065bf),
  UINT64_C(0x000000000000051f), UINT64_C(0x00000000000000b7), UINT64_C(0x00000000ff80a279), UINT64_C(0x000000000007252d),
  UINT64_C(0x000000000000742f), UINT64_C(0x0000000000189279), UINT64_C(0x000000000000522f), UINT64_C(0x00000000000000b7),
  UINT64_C(0x00000000000224bd), UINT64_C(0x000000000000241f), UINT64_C(0x00000000000040bf), UINT64_C(0x00000000ff786a7b),
  UINT64_C(0x00000000000076bf), UINT64_C(0x00000000000004b7), UINT64_C(0x00000000000002b7), UINT64_C(0x00000000ff88a779),
  UINT64_C(0x000000000006752d), UINT64_C(0x000000000000612f), UINT64_C(0x0000000000289779), UINT64_C(0x000000000000572f),
  UINT64_C(0x00000000000271bd), UINT64_C(0x000000000000711f), UINT64_C(0x00000000000012bf), UINT64_C(0x000000000000632f),
  UINT64_C(0x000000000000300f), UINT64_C(0x000000000000200f), UINT64_C(0x0000000000489179), UINT64_C(0x00000000ff78a679),
  UINT64_C(0x00000000000216bd), UINT64_C(0x00000000000064bf), UINT64_C(0x000000000000141f), UINT64_C(0x0000000000309179),
  UINT64_C(0x000000000000012f), UINT64_C(0x0000000000389079), UINT64_C(0x000000000000602f), UINT64_C(0x000000000000100f),
  UINT64_C(0x0000000000409179), UINT64_C(0x000000000000412f), UINT64_C(0x000000000000100f), UINT64_C(0x00000000000180ad),
  UINT64_C(0x00000000ff60a679), UINT64_C(0x00000000ffa0a379), UINT64_C(0x00000000000180ad), UINT64_C(0x00000000000080bf),
  UINT64_C(0x0000000a000002b4), UINT64_C(0x0000000000203179), UINT64_C(0x0000000000830115), UINT64_C(0x0000000000083779),
  UINT64_C(0x00000000000039bf), UINT64_C(0x00000000ff88a179), UINT64_C(0x000000000000170f), UINT64_C(0x00000000000005b7),
  UINT64_C(0x0000000000109479), UINT64_C(0x0000000000009179), UINT64_C(0x00000000ff781a7b), UINT64_C(0x0000000000209179),
  UINT64_C(0x0000000000089879), UINT64_C(0x00000000000003b7), UINT64_C(0x00000000000378bd), UINT64_C(0x000000000000781f),
  UINT64_C(0x00000000000083bf), UINT64_C(0x0000000000089879), UINT64_C(0x00000000000587bd), UINT64_C(0x00000000000075bf),
  UINT64_C(0x000000000000851f), UINT64_C(0x00000000000008b7), UINT64_C(0x00000000ff80a279), UINT64_C(0x000000000008252d),
  UINT64_C(0x00000000ff78a279), UINT64_C(0x000000000000242f), UINT64_C(0x0000000000189279), UINT64_C(0x000000000000522f),
  UINT64_C(0x00000000000008b7), UINT64_C(0x00000000000224bd), UINT64_C(0x000000000000241f), UINT64_C(0x00000000000048bf),
  UINT64_C(0x00000000ff607a7b), UINT64_C(0x00000000000004b7), UINT64_C(0x00000000000002b7), UINT64_C(0x00000000ff88a779),
  UINT64_C(0x000000000008752d), UINT64_C(0x00000000ff78a279), UINT64_C(0x000000000000212f), UINT64_C(0x0000000000289779),
  UINT64_C(0x000000000000572f), UINT64_C(0x00000000000002b7), UINT64_C(0x00000000000271bd), UINT64_C(0x000000000000711f),
  UINT64_C(0x00000000000012bf), UINT64_C(0x00000000ff78a179), UINT64_C(0x000000000000132f), UINT64_C(0x000000000000380f),
  UINT64_C(0x000000000000280f), UINT64_C(0x0000000000489179), UINT64_C(0x00000000ff60a279), UINT64_C(0x00000000000212bd),
  UINT64_C(0x00000000000024bf), UINT64_C(0x000000000000141f), UINT64_C(0x0000000000309179), UINT64_C(0x000000000000812f),
  UINT64_C(0x0000000000389879), UINT64_C(0x000000000000282f), UINT64_C(0x000000000000180f), UINT64_C(0x0000000000409179),
  UINT64_C(0x000000000000412f), UINT64_C(0x000000000000180f), UINT64_C(0x00000000ffa0a979), UINT64_C(0x00000000000108ad),
  UINT64_C(0x00000000000062bf), UINT64_C(0x00000000ffa0a179), UINT64_C(0x0000000000081179), UINT64_C(0x00000000000108ad),
  UINT64_C(0x00000000000008bf), UINT64_C(0x00000000ff88a579), UINT64_C(0x000000000000150f), UINT64_C(0x00000000000006b7),
  UINT64_C(0x0000000000109479), UINT64_C(0x0000000000009779), UINT64_C(0x0000000000209179), UINT64_C(0x00000000ff581a7b),
  UINT64_C(0x0000000100000507), UINT64_C(0x0000000000089079), UINT64_C(0x00000000000003b7), UINT64_C(0x00000000000350bd),
  UINT64_C(0x000000000000501f), UINT64_C(0x00000000000003bf), UINT64_C(0x0000000000089079), UINT64_C(0x00000000ff602a7b),
  UINT64_C(0x00000000ff785a7b), UINT64_C(0x00000000000505bd), UINT64_C(0x00000000ff78a679), UINT64_C(0x000000000000061f),
  UINT64_C(0x00000000000000b7), UINT64_C(0x00000000ff80a279), UINT64_C(0x000000000007262d), UINT64_C(0x000000000000742f),
  UINT64_C(0x0000000000189279), UINT64_C(0x000000000000622f), UINT64_C(0x00000000000000b7), UINT64_C(0x00000000000224bd),
  UINT64_C(0x000000000000241f), UINT64_C(0x00000000000040bf), UINT64_C(0x00000000000071bf), UINT64_C(0x00000000000004b7),
  UINT64_C(0x00000000000002b7), UINT64_C(0x00000000ff88a779), UINT64_C(0x000000000008762d), UINT64_C(0x00000000ff58a579),
  UINT64_C(0x000000000000152f), UINT64_C(0x0000000000289779), UINT64_C(0x000000000000672f), UINT64_C(0x00000000ff585a7b),
  UINT64_C(0x00000000000275bd), UINT64_C(0x00000000ff58a279), UINT64_C(0x000000000000721f), UINT64_C(0x000000000000132f),
  UINT64_C(0x000000000000300f), UINT64_C(0x000000000000200f), UINT64_C(0x0000000000489179), UINT64_C(0x00000000ff78a679),
  UINT64_C(0x00000000000216bd), UINT64_C(0x00000000000064bf), UINT64_C(0x000000000000141f), UINT64_C(0x0000000000309179),
  UINT64_C(0x000000000000012f), UINT64_C(0x0000000000389079), UINT64_C(0x000000000000602f), UINT64_C(0x000000000000100f),
  UINT64_C(0x0000000000409179), UINT64_C(0x000000000000412f), UINT64_C(0x000000000000100f), UINT64_C(0x00000000ff60a179),
  UINT64_C(0x00000000000180ad), UINT64_C(0x00000000000016bf), UINT64_C(0x00000000ffa0a379), UINT64_C(0x00000000000180ad),
  UINT64_C(0x00000000000080bf), UINT64_C(0x0000000c000002b4), UINT64_C(0x00000000fed02a63), UINT64_C(0x0000000000483179),
  UINT64_C(0x00000000000007b7), UINT64_C(0x0000000000103479), UINT64_C(0x0000000000003279), UINT64_C(0x00000000ff782a7b),
  UINT64_C(0x0000000000203279), UINT64_C(0x0000000000083879), UINT64_C(0x00000000000005b7), UINT64_C(0x00000000000318bd),
  UINT64_C(0x000000000000181f), UINT64_C(0x00000000000085bf), UINT64_C(0x0000000000083879), UINT64_C(0x00000000ff501a7b),
  UINT64_C(0x00000000000581bd), UINT64_C(0x00000000ff50a779), UINT64_C(0x000000000000871f), UINT64_C(0x00000000000008b7),
  UINT64_C(0x00000000ff80a179), UINT64_C(0x000000000008172d), UINT64_C(0x00000000ff78a179), UINT64_C(0x000000000000142f),
  UINT64_C(0x0000000000183979), UINT64_C(0x000000000000792f), UINT64_C(0x00000000000008b7), UINT64_C(0x00000000000294bd),
  UINT64_C(0x000000000000941f), UINT64_C(0x00000000000048bf), UINT64_C(0x00000000000004b7), UINT64_C(0x00000000000009b7),
  UINT64_C(0x00000000ff88a179), UINT64_C(0x000000000007172d), UINT64_C(0x00000000ff78a179), UINT64_C(0x000000000000122f),
  UINT64_C(0x0000000000283179), UINT64_C(0x000000000000712f), UINT64_C(0x00000000000212bd), UINT64_C(0x000000000000121f),
  UINT64_C(0x00000000000029bf), UINT64_C(0x00000000ff78a179), UINT64_C(0x000000000000152f), UINT64_C(0x000000000000580f),
  UINT64_C(0x000000000000980f), UINT64_C(0x0000000000483179), UINT64_C(0x00000000ff50a779), UINT64_C(0x00000000000217bd),
  UINT64_C(0x00000000000074bf), UINT64_C(0x000000000000141f), UINT64_C(0x0000000000303179), UINT64_C(0x000000000000812f),
  UINT64_C(0x0000000000383279), UINT64_C(0x000000000000722f), UINT64_C(0x000000000000120f), UINT64_C(0x0000000000403179),
  UINT64_C(0x000000000000412f), UINT64_C(0x000000000000120f), UINT64_C(0x00000000ffa0a979), UINT64_C(0x00000000000102ad),
  UINT64_C(0x00000000000067bf), UINT64_C(0x00000000000102ad), UINT64_C(0x00000000000002bf), UINT64_C(0x00000000fe282a7b),
  UINT64_C(0x0000000000609279), UINT64_C(0x0000000000509179), UINT64_C(0x000000000000211f), UINT64_C(0x0000000000e89679),
  UINT64_C(0x000000000001613d), UINT64_C(0x00000000000016bf), UINT64_C(0x0000000000f89579), UINT64_C(0x000000000001513d),
  UINT64_C(0x00000000000015bf), UINT64_C(0x0000000001109079), UINT64_C(0x000000000001013d), UINT64_C(0x00000000000010bf),
  UINT64_C(0x00000000ff507a7b), UINT64_C(0x0000000001209279), UINT64_C(0x00000000ff882a7b), UINT64_C(0x000000000001213d),
  UINT64_C(0x00000000ff881a7b), UINT64_C(0x0000000000e09379), UINT64_C(0x0000000000e89479), UINT64_C(0x00000000000048bf),
  UINT64_C(0x000000000000382f), UINT64_C(0x0000000000d89779), UINT64_C(0x000000000000780f), UINT64_C(0x0000000000f09179),
  UINT64_C(0x0000000000f89279), UINT64_C(0x00000000000029bf), UINT64_C(0x000000000000192f), UINT64_C(0x000000000000980f),
  UINT64_C(0x00000000ff90a979), UINT64_C(0x000000000000897b), UINT64_C(0x00000000000009b7), UINT64_C(0x00000000000008b7),
  UINT64_C(0x00000000000264bd), UINT64_C(0x000000000000641f), UINT64_C(0x00000000000048bf), UINT64_C(0x000000000000382f),
  UINT64_C(0x000000000000780f), UINT64_C(0x00000000000262bd), UINT64_C(0x000000000000621f), UINT64_C(0x00000000000029bf),
  UINT64_C(0x00000000ff806a7b), UINT64_C(0x000000000000192f), UINT64_C(0x000000000000980f), UINT64_C(0x00000000ff90a179),
  UINT64_C(0x000000000008817b), UINT64_C(0x00000000000002b7), UINT64_C(0x00000000ffa0a679), UINT64_C(0x0000000000f86379),
  UINT64_C(0x0000000000f06179), UINT64_C(0x0000000000e06879), UINT64_C(0x0000000000d86479), UINT64_C(0x0000000000e86979),
  UINT64_C(0x00000000000007b7), UINT64_C(0x00000000000259bd), UINT64_C(0x000000000000591f), UINT64_C(0x00000000000097bf),
  UINT64_C(0x000000000000872f), UINT64_C(0x000000000000470f), UINT64_C(0x00000000000253bd), UINT64_C(0x000000000000531f),
  UINT64_C(0x00000000000032bf), UINT64_C(0x000000000000122f), UINT64_C(0x000000000000270f), UINT64_C(0x00000000ff90a679),
  UINT64_C(0x000000000010767b), UINT64_C(0x00000000ffa0a279), UINT64_C(0x0000000001082379), UINT64_C(0x0000000001102479),
  UINT64_C(0x00000000000048bf), UINT64_C(0x000000000000382f), UINT64_C(0x0000000001002779), UINT64_C(0x000000000000780f),
  UINT64_C(0x0000000001182179), UINT64_C(0x0000000001202279), UINT64_C(0x00000000000029bf), UINT64_C(0x000000000000192f),
  UINT64_C(0x000000000000980f), UINT64_C(0x000000000018867b), UINT64_C(0x00000000000009b7), UINT64_C(0x00000000000008b7),
  UINT64_C(0x00000000000204bd), UINT64_C(0x000000000000041f), UINT64_C(0x00000000000048bf), UINT64_C(0x000000000000382f),
  UINT64_C(0x000000000000780f), UINT64_C(0x00000000000202bd), UINT64_C(0x000000000000021f), UINT64_C(0x00000000000029bf),
  UINT64_C(0x000000000000192f), UINT64_C(0x000000000000980f), UINT64_C(0x00000000ff90a179), UINT64_C(0x000000000020817b),
  UINT64_C(0x00000000000002b7), UINT64_C(0x00000000ffa0a679), UINT64_C(0x0000000001206379), UINT64_C(0x0000000001186179),
  UINT64_C(0x0000000001086879), UINT64_C(0x0000000001006479), UINT64_C(0x0000000001106979), UINT64_C(0x00000000000007b7),
  UINT64_C(0x00000000ff88a679), UINT64_C(0x00000000000269bd), UINT64_C(0x000000000000691f), UINT64_C(0x00000000000097bf),
  UINT64_C(0x000000000000872f), UINT64_C(0x000000000000470f), UINT64_C(0x00000000ff80a479), UINT64_C(0x00000000000263bd),
  UINT64_C(0x000000000000631f), UINT64_C(0x00000000000032bf), UINT64_C(0x00000000ff90a379), UINT64_C(0x000000000048637b),
  UINT64_C(0x000000000040037b), UINT64_C(0x000000000038537b), UINT64_C(0x000000000030437b), UINT64_C(0x000000000000122f),
  UINT64_C(0x000000000000270f), UINT64_C(0x000000000028737b), UINT64_C(0x00000000ffa0a979), UINT64_C(0x0000000000689279),
  UINT64_C(0x0000000001c09179), UINT64_C(0x00000000ff481a7b), UINT64_C(0x0000000000b09179), UINT64_C(0x00000000feb02a7b),
  UINT64_C(0x000000000000120f), UINT64_C(0x0000000000589379), UINT64_C(0x000000000000231f), UINT64_C(0x0000000000c89879),
  UINT64_C(0x0000000000b89279), UINT64_C(0x00000000000031bf), UINT64_C(0x000000000000211f), UINT64_C(0x0000000000d09279),
  UINT64_C(0x000000000001213d), UINT64_C(0x00000000000012bf), UINT64_C(0x00000000feb83a7b), UINT64_C(0x00000000ff802a7b),
  UINT64_C(0x00000190000001b7), UINT64_C(0x0000000001b89279), UINT64_C(0x0000000001809379), UINT64_C(0x000000000005233d),
  UINT64_C(0x0000000001889479), UINT64_C(0x000000000000340f), UINT64_C(0x00000198000001b7), UINT64_C(0x00000000000006b7),
  UINT64_C(0x00000000000324ad), UINT64_C(0x00000000000092bf), UINT64_C(0x000000000000120f), UINT64_C(0x0000000000002679),
  UINT64_C(0x00000000000097bf), UINT64_C(0x00000000ff90a079), UINT64_C(0x00000000000085bf), UINT64_C(0x0000000000687179),
  UINT64_C(0x0000000001c07479), UINT64_C(0x000000000000141f), UINT64_C(0x00000000000052bf), UINT64_C(0x000000000000120f),
  UINT64_C(0x0000000000b07179), UINT64_C(0x000000000000120f), UINT64_C(0x0000000000587179), UINT64_C(0x000000000000211f),
  UINT64_C(0x0000000000c07379), UINT64_C(0x000000000001313d), UINT64_C(0x00000000000013bf), UINT64_C(0x00000000000001b7),
  UINT64_C(0x00000000000254bd), UINT64_C(0x00000000000041bf), UINT64_C(0x000000000000511f), UINT64_C(0x0000000001907279),
  UINT64_C(0x000000000001213d), UINT64_C(0x00000000000012bf), UINT64_C(0x00000000000061bf), UINT64_C(0x00000000000162bd),
  UINT64_C(0x00000000000021bf), UINT64_C(0x0000000000b87279), UINT64_C(0x00000000000121bd), UINT64_C(0x00000000000012bf),
  UINT64_C(0x000000000001323d), UINT64_C(0x00000000000023bf), UINT64_C(0x00000000000001b7), UINT64_C(0x00000000ff581a7b),
  UINT64_C(0x0000000001807179), UINT64_C(0x00000000fec81a7b), UINT64_C(0x0000000001907179), UINT64_C(0x00000000000002b7),
  UINT64_C(0x00000000ff202a7b), UINT64_C(0x00000000000231bd), UINT64_C(0x000000000000311f), UINT64_C(0x00000000ff201a7b),
  UINT64_C(0x0000000001887179), UINT64_C(0x00000000fe681a7b), UINT64_C(0x0000000001987179), UINT64_C(0x00000000000231bd),
  UINT64_C(0x000000000000311f), UINT64_C(0x00000000ff581a7b), UINT64_C(0x000000000000530f), UINT64_C(0x00000000000001b7),
  UINT64_C(0x00000000ff181a7b), UINT64_C(0x0000000001b87179), UINT64_C(0x00000000fe601a7b), UINT64_C(0x00000000000001b7),
  UINT64_C(0x00000000ff101a7b), UINT64_C(0x00000000000243bd), UINT64_C(0x000000000000431f), UINT64_C(0x00000000ff103a7b),
  UINT64_C(0x0000000001a07179), UINT64_C(0x00000000fe801a7b), UINT64_C(0x0000000000587179), UINT64_C(0x00000000000251bd),
  UINT64_C(0x000000000000511f), UINT64_C(0x00000000ff181a7b), UINT64_C(0x00000000000003b7), UINT64_C(0x0000000001a87179),
  UINT64_C(0x00000000fe881a7b), UINT64_C(0x0000000001b07179), UINT64_C(0x00000000000251bd), UINT64_C(0x000000000000511f),
  UINT64_C(0x00000000000012bf), UINT64_C(0x00000000ff382a7b), UINT64_C(0x00000000ff608a7b), UINT64_C(0x00000000ff886a7b),
  UINT64_C(0x0000000000a07179), UINT64_C(0x00000000fe701a7b), UINT64_C(0x0000000000907179), UINT64_C(0x00000000fe781a7b),
  UINT64_C(0x0000000000887179), UINT64_C(0x00000000fe981a7b), UINT64_C(0x0000000000987179), UINT64_C(0x00000000fec01a7b),
  UINT64_C(0x0000000001507279), UINT64_C(0x00000000000325bd), UINT64_C(0x00000000000053bf), UINT64_C(0x000000000000231f),
  UINT64_C(0x0000000001507279), UINT64_C(0x00000000fea03a7b), UINT64_C(0x0000000000707179), UINT64_C(0x00000000ff781a7b),
  UINT64_C(0x00000000000004b7), UINT64_C(0x0000000001387879), UINT64_C(0x0000000001287679), UINT64_C(0x0000000001587379),
  UINT64_C(0x0000000001687179), UINT64_C(0x00000000ff301a7b), UINT64_C(0x0000000000607179), UINT64_C(0x00000000ff401a7b),
  UINT64_C(0x0000000001307179), UINT64_C(0x000000000000512f), UINT64_C(0x00000000000225bd), UINT64_C(0x00000000000054bf),
  UINT64_C(0x000000000000241f), UINT64_C(0x000000000000842f), UINT64_C(0x000000000000610f), UINT64_C(0x000000000000410f),
  UINT64_C(0x000000000000312f), UINT64_C(0x0000000000100279), UINT64_C(0x00000000000013bf), UINT64_C(0x000000000000232f),
  UINT64_C(0x0000000000380279), UINT64_C(0x00000000ff30a679), UINT64_C(0x000000000000622f), UINT64_C(0x000000000000320f),
  UINT64_C(0x0000000000000379), UINT64_C(0x00000000000014bf), UINT64_C(0x000000000000342f), UINT64_C(0x0000000000080379),
  UINT64_C(0x000000000000312f), UINT64_C(0x0000000000300379), UINT64_C(0x000000000000632f), UINT64_C(0x000000000000310f),
  UINT64_C(0x000000000001123d), UINT64_C(0x00000000000021bf), UINT64_C(0x00000000ff58a879), UINT64_C(0x000000000001413d),
  UINT64_C(0x00000000000014bf), UINT64_C(0x00000000fea84a7b), UINT64_C(0x00000000000003b7), UINT64_C(0x0000000001487679),
  UINT64_C(0x0000000001287479), UINT64_C(0x0000000001607279), UINT64_C(0x0000000001407179), UINT64_C(0x000000000000512f),
  UINT64_C(0x0000000001507779), UINT64_C(0x00000000000275bd), UINT64_C(0x00000000000053bf), UINT64_C(0x000000000000731f),
  UINT64_C(0x000000000000632f), UINT64_C(0x000000000000410f), UINT64_C(0x000000000000310f), UINT64_C(0x000000000000212f),
  UINT64_C(0x0000000000280279), UINT64_C(0x00000000000013bf), UINT64_C(0x000000000000232f), UINT64_C(0x0000000000480279),
  UINT64_C(0x00000000ff30a679), UINT64_C(0x000000000000622f), UINT64_C(0x000000000000320f), UINT64_C(0x0000000000180379),
  UINT64_C(0x00000000000014bf), UINT64_C(0x000000000000342f), UINT64_C(0x0000000000200379), UINT64_C(0x000000000000312f),
  UINT64_C(0x0000000000400379), UINT64_C(0x000000000000632f), UINT64_C(0x000000000000310f), UINT64_C(0x000000000001123d),
  UINT64_C(0x00000000000021bf), UINT64_C(0x000000000001413d), UINT64_C(0x00000000000014bf), UINT64_C(0x00000000fe904a7b),
  UINT64_C(0x00000000ff90a179), UINT64_C(0x00000000ff081a7b), UINT64_C(0x00000000ff80a679), UINT64_C(0x0000000000689179),
  UINT64_C(0x0000000001c09479), UINT64_C(0x000000000000141f), UINT64_C(0x00000000000062bf), UINT64_C(0x000000000000120f),
  UINT64_C(0x0000000000b09179), UINT64_C(0x000000000000120f), UINT64_C(0x0000000000589179), UINT64_C(0x000000000000211f),
  UINT64_C(0x0000000000c09379), UINT64_C(0x000000000001313d), UINT64_C(0x00000000000013bf), UINT64_C(0x00000000000001b7),
  UINT64_C(0x00000000000264bd), UINT64_C(0x00000000000041bf), UINT64_C(0x000000000000611f), UINT64_C(0x0000000001909279),
  UINT64_C(0x000000000001213d), UINT64_C(0x00000000000012bf), UINT64_C(0x00000000ff88a079), UINT64_C(0x00000000000001bf),
  UINT64_C(0x00000000000102bd), UINT64_C(0x00000000000021bf), UINT64_C(0x0000000000b89279), UINT64_C(0x00000000000121bd),
  UINT64_C(0x00000000000012bf), UINT64_C(0x000000000001323d), UINT64_C(0x00000000000023bf), UINT64_C(0x00000000000002b7),
  UINT64_C(0x0000000001809179), UINT64_C(0x00000000fe581a7b), UINT64_C(0x0000000001909179), UINT64_C(0x00000000000000b7),
  UINT64_C(0x00000000fee00a7b), UINT64_C(0x00000000000231bd), UINT64_C(0x000000000000311f), UINT64_C(0x00000000fee01a7b),
  UINT64_C(0x0000000001889179), UINT64_C(0x00000000fe501a7b), UINT64_C(0x0000000001989179), UINT64_C(0x00000000000231bd),
  UINT64_C(0x000000000000311f), UINT64_C(0x00000000000012bf), UINT64_C(0x000000000000630f), UINT64_C(0x00000000000001b7),
  UINT64_C(0x00000000fed81a7b), UINT64_C(0x0000000001b89179), UINT64_C(0x00000000fe481a7b), UINT64_C(0x00000000000001b7),
  UINT64_C(0x00000000000243bd), UINT64_C(0x000000000000431f), UINT64_C(0x00000000000031bf), UINT64_C(0x00000000ff281a7b),
  UINT64_C(0x00000000ff20a379), UINT64_C(0x00000000fec8a179), UINT64_C(0x000000000000132f), UINT64_C(0x00000000fe68a179),
  UINT64_C(0x000000000000182f), UINT64_C(0x0000000001a09179), UINT64_C(0x00000000fe681a7b), UINT64_C(0x0000000000589179),
  UINT64_C(0x00000000000261bd), UINT64_C(0x000000000000611f), UINT64_C(0x00000000fed81a7b), UINT64_C(0x00000000ff10a479),
  UINT64_C(0x00000000fe60a179), UINT64_C(0x000000000000142f), UINT64_C(0x000000000000380f), UINT64_C(0x00000000000001b7),
  UINT64_C(0x00000000fec81a7b), UINT64_C(0x0000000001a89179), UINT64_C(0x00000000fe601a7b), UINT64_C(0x0000000001b09179),
  UINT64_C(0x00000000fea0a379), UINT64_C(0x00000000000261bd), UINT64_C(0x000000000000611f), UINT64_C(0x00000000000010bf),
  UINT64_C(0x00000000ff200a7b), UINT64_C(0x00000000ff582a7b), UINT64_C(0x00000000fec0a779), UINT64_C(0x000000000000572f),
  UINT64_C(0x00000000ff18a179), UINT64_C(0x00000000fe80a279), UINT64_C(0x000000000000212f), UINT64_C(0x000000000000480f),
  UINT64_C(0x0000000000a09279), UINT64_C(0x00000000fe302a7b), UINT64_C(0x0000000000909279), UINT64_C(0x00000000fe382a7b),
  UINT64_C(0x0000000000889279), UINT64_C(0x00000000fe802a7b), UINT64_C(0x0000000000989579), UINT64_C(0x0000000001509279),
  UINT64_C(0x00000000000426bd), UINT64_C(0x00000000000064bf), UINT64_C(0x000000000000241f), UINT64_C(0x00000000fec84a7b),
  UINT64_C(0x0000000001509279), UINT64_C(0x00000000fe405a7b), UINT64_C(0x00000000fe70a479), UINT64_C(0x000000000000432f),
  UINT64_C(0x00000000fe78a479), UINT64_C(0x000000000000470f), UINT64_C(0x00000000ff38a479), UINT64_C(0x00000000fe88a079),
  UINT64_C(0x000000000000042f), UINT64_C(0x00000000ff384a7b), UINT64_C(0x000000000000180f), UINT64_C(0x00000000000080bf),
  UINT64_C(0x0000000000709179), UINT64_C(0x00000000fec01a7b), UINT64_C(0x00000000000004b7), UINT64_C(0x0000000001389879),
  UINT64_C(0x0000000001289179), UINT64_C(0x00000000fea01a7b), UINT64_C(0x0000000001589579), UINT64_C(0x0000000001689179),
  UINT64_C(0x00000000ff101a7b), UINT64_C(0x0000000000609179), UINT64_C(0x00000000ff181a7b), UINT64_C(0x0000000001309179),
  UINT64_C(0x000000000000612f), UINT64_C(0x00000000000226bd), UINT64_C(0x00000000000064bf), UINT64_C(0x000000000000241f),
  UINT64_C(0x000000000000370f), UINT64_C(0x00000000ff78a279), UINT64_C(0x00000000fe98a379), UINT64_C(0x000000000000322f),
  UINT64_C(0x00000000ff782a7b), UINT64_C(0x00000000ff40a279), UINT64_C(0x00000000ff30a379), UINT64_C(0x000000000000322f),
  UINT64_C(0x00000000ff402a7b), UINT64_C(0x00000000ff38a279), UINT64_C(0x000000000000200f), UINT64_C(0x000000000000842f),
  UINT64_C(0x00000000fea0a279), UINT64_C(0x000000000000210f), UINT64_C(0x000000000000410f), UINT64_C(0x000000000000512f),
  UINT64_C(0x00000000ff08a479), UINT64_C(0x0000000000104279), UINT64_C(0x00000000000013bf), UINT64_C(0x000000000000232f),
  UINT64_C(0x0000000000384279), UINT64_C(0x00000000ff10a879), UINT64_C(0x000000000000822f), UINT64_C(0x000000000000320f),
  UINT64_C(0x0000000000004379), UINT64_C(0x00000000000015bf), UINT64_C(0x000000000000352f), UINT64_C(0x00000000ff385a7b),
  UINT64_C(0x0000000000084379), UINT64_C(0x000000000000312f), UINT64_C(0x0000000000304379), UINT64_C(0x000000000000832f),
  UINT64_C(0x000000000000310f), UINT64_C(0x000000000001123d), UINT64_C(0x00000000000021bf), UINT64_C(0x00000000ff78a279),
  UINT64_C(0x000000000000722f), UINT64_C(0x00000000000004bf), UINT64_C(0x00000000ff40a379), UINT64_C(0x000000000000340f),
  UINT64_C(0x00000000fe40a579), UINT64_C(0x000000000000652f), UINT64_C(0x00000000ff38a379), UINT64_C(0x000000000001313d),
  UINT64_C(0x00000000ff381a7b), UINT64_C(0x000000000000240f), UINT64_C(0x00000000fec8a779), UINT64_C(0x00000000fe30a179),
  UINT64_C(0x000000000000172f), UINT64_C(0x00000000fe38a179), UINT64_C(0x000000000000150f), UINT64_C(0x00000000000000b7),
  UINT64_C(0x0000000001489879), UINT64_C(0x0000000001289379), UINT64_C(0x0000000001609279), UINT64_C(0x0000000001409179),
  UINT64_C(0x000000000000612f), UINT64_C(0x0000000001509979), UINT64_C(0x00000000000296bd), UINT64_C(0x000000000000961f),
  UINT64_C(0x00000000000060bf), UINT64_C(0x00000000fea8a679), UINT64_C(0x000000000000640f), UINT64_C(0x000000000000750f),
  UINT64_C(0x00000000fec0a979), UINT64_C(0x00000000fe80a679), UINT64_C(0x000000000000692f), UINT64_C(0x000000000000802f),
  UINT64_C(0x000000000000310f), UINT64_C(0x000000000000010f), UINT64_C(0x000000000000212f), UINT64_C(0x00000000ff08a679),
  UINT64_C(0x0000000000286279), UINT64_C(0x00000000000010bf), UINT64_C(0x000000000000202f), UINT64_C(0x0000000000486379),
  UINT64_C(0x00000000ff10a779), UINT64_C(0x000000000000732f), UINT64_C(0x000000000000030f), UINT64_C(0x0000000000186079),
  UINT64_C(0x00000000000012bf), UINT64_C(0x000000000000022f), UINT64_C(0x0000000000206079), UINT64_C(0x000000000000012f),
  UINT64_C(0x0000000000406079), UINT64_C(0x000000000000702f), UINT64_C(0x000000000000010f), UINT64_C(0x000000000001133d),
  UINT64_C(0x00000000000031bf), UINT64_C(0x00000000fe90a379), UINT64_C(0x000000000000340f), UINT64_C(0x00000000fee0a679),
  UINT64_C(0x00000000fe58a379), UINT64_C(0x000000000000362f), UINT64_C(0x00000000ff58a779), UINT64_C(0x00000000fe50a379),
  UINT64_C(0x000000000000372f), UINT64_C(0x00000000ff28a379), UINT64_C(0x00000000fe48a079), UINT64_C(0x000000000000032f),
  UINT64_C(0x00000000ff283a7b), UINT64_C(0x00000000fed8a879), UINT64_C(0x00000000fe68a379), UINT64_C(0x000000000000382f),
  UINT64_C(0x00000000ff20a379), UINT64_C(0x00000000fe60a079), UINT64_C(0x000000000000032f), UINT64_C(0x00000000ff203a7b),
  UINT64_C(0x000000000000592f), UINT64_C(0x00000000ff18a379), UINT64_C(0x00000000ff10a579), UINT64_C(0x000000000000532f),
  UINT64_C(0x00000000ff183a7b), UINT64_C(0x00000000ffa0a079), UINT64_C(0x00000000ff80a379), UINT64_C(0x00000000ff88a579),
  UINT64_C(0x00000000ff60a579), UINT64_C(0x000000000001213d), UINT64_C(0x00000000000012bf), UINT64_C(0x000000000000670f),
  UINT64_C(0x00000000ff28a179), UINT64_C(0x000000000000170f), UINT64_C(0x000000000000870f), UINT64_C(0x00000000ff20a179),
  UINT64_C(0x000000000000170f), UINT64_C(0x00000000ff18a179), UINT64_C(0x000000000000170f), UINT64_C(0x000000000000970f),
  UINT64_C(0x00000000ff38a179), UINT64_C(0x000000000000170f), UINT64_C(0x000000000000270f), UINT64_C(0x00000000000031bf),
  UINT64_C(0x00000000000147ad), UINT64_C(0x00000000000051bf), UINT64_C(0x00000000fe801a7b), UINT64_C(0x00000000000147ad),
  UINT64_C(0x00000000000047bf), UINT64_C(0x0000000001500279), UINT64_C(0x00000000000051bf), UINT64_C(0x00000000000152bd),
  UINT64_C(0x00000000000021bf), UINT64_C(0x00000000000034bf), UINT64_C(0x000000000001313d), UINT64_C(0x00000000000014bf),
  UINT64_C(0x00000000000009bf), UINT64_C(0x00000000ff90a179), UINT64_C(0x00000000ff181a7b), UINT64_C(0x00000000ff084a7b),
  UINT64_C(0x0000000000689179), UINT64_C(0x0000000001c09579), UINT64_C(0x000000000000151f), UINT64_C(0x00000000000042bf),
  UINT64_C(0x000000000000120f), UINT64_C(0x0000000000b09179), UINT64_C(0x000000000000120f), UINT64_C(0x0000000000589179),
  UINT64_C(0x000000000000211f), UINT64_C(0x0000000000c09379), UINT64_C(0x000000000001313d), UINT64_C(0x00000000000013bf),
  UINT64_C(0x00000000000001b7), UINT64_C(0x00000000000245bd), UINT64_C(0x00000000000051bf), UINT64_C(0x000000000000411f),
  UINT64_C(0x0000000001909279), UINT64_C(0x000000000001213d), UINT64_C(0x00000000000012bf), UINT64_C(0x00000000ff88a079),
  UINT64_C(0x00000000000001bf), UINT64_C(0x00000000000102bd), UINT64_C(0x00000000000021bf), UINT64_C(0x0000000000b89279),
  UINT64_C(0x00000000000121bd), UINT64_C(0x00000000000012bf), UINT64_C(0x000000000001323d), UINT64_C(0x00000000000023bf),
  UINT64_C(0x00000000000002b7), UINT64_C(0x0000000001809179), UINT64_C(0x00000000fed81a7b), UINT64_C(0x0000000001909179),
  UINT64_C(0x00000000000000b7), UINT64_C(0x00000000000231bd), UINT64_C(0x000000000000311f), UINT64_C(0x00000000000010bf),
  UINT64_C(0x0000000001889179), UINT64_C(0x00000000fec81a7b), UINT64_C(0x0000000001989179), UINT64_C(0x00000000000231bd),
  UINT64_C(0x000000000000311f), UINT64_C(0x00000000000012bf), UINT64_C(0x000000000000430f), UINT64_C(0x00000000000001b7),
  UINT64_C(0x00000000ff101a7b), UINT64_C(0x0000000001b89179), UINT64_C(0x00000000fec01a7b), UINT64_C(0x00000000000001b7),
  UINT64_C(0x00000000000253bd), UINT64_C(0x000000000000531f), UINT64_C(0x00000000000031bf), UINT64_C(0x00000000ff381a7b),
  UINT64_C(0x00000000ff402a7b), UINT64_C(0x0000000001a09179), UINT64_C(0x00000000fea81a7b), UINT64_C(0x0000000000589179),
  UINT64_C(0x00000000000241bd), UINT64_C(0x000000000000411f), UINT64_C(0x00000000ff101a7b), UINT64_C(0x00000000000006b7),
  UINT64_C(0x0000000001a89179), UINT64_C(0x00000000fea01a7b), UINT64_C(0x0000000001b09179), UINT64_C(0x00000000000002b7),
  UINT64_C(0x00000000000241bd), UINT64_C(0x000000000000411f), UINT64_C(0x00000000000012bf), UINT64_C(0x00000000ff302a7b),
  UINT64_C(0x00000000fee00a7b), UINT64_C(0x00000000ff587a7b), UINT64_C(0x0000000000a09179), UINT64_C(0x00000000fe881a7b),
  UINT64_C(0x0000000000909179), UINT64_C(0x00000000fe901a7b), UINT64_C(0x0000000000889179), UINT64_C(0x00000000fe981a7b),
  UINT64_C(0x0000000000989079), UINT64_C(0x0000000001509579), UINT64_C(0x00000000000354bd), UINT64_C(0x00000000000046bf),
  UINT64_C(0x000000000000561f), UINT64_C(0x0000000001509579), UINT64_C(0x0000000000709179), UINT64_C(0x00000000ff781a7b),
  UINT64_C(0x00000000000007b7), UINT64_C(0x0000000001389179), UINT64_C(0x0000000001289879), UINT64_C(0x0000000001589379),
  UINT64_C(0x0000000001689279), UINT64_C(0x00000000ff202a7b), UINT64_C(0x0000000000609279), UINT64_C(0x00000000ff282a7b),
  UINT64_C(0x0000000001309279), UINT64_C(0x000000000000422f), UINT64_C(0x00000000000254bd), UINT64_C(0x00000000000047bf),
  UINT64_C(0x000000000000571f), UINT64_C(0x000000000000172f), UINT64_C(0x000000000000820f), UINT64_C(0x000000000000720f),
  UINT64_C(0x000000000000322f), UINT64_C(0x00000000ff18a779), UINT64_C(0x0000000000107179), UINT64_C(0x00000000000025bf),
  UINT64_C(0x000000000000152f), UINT64_C(0x0000000000387379), UINT64_C(0x00000000ff20a879), UINT64_C(0x000000000000832f),
  UINT64_C(0x000000000000530f), UINT64_C(0x0000000000007179), UINT64_C(0x00000000000025bf), UINT64_C(0x000000000000152f),
  UINT64_C(0x0000000000087179), UINT64_C(0x000000000000122f), UINT64_C(0x0000000000307179), UINT64_C(0x000000000000812f),
  UINT64_C(0x000000000000120f), UINT64_C(0x000000000001233d), UINT64_C(0x00000000000032bf), UINT64_C(0x000000000000402f),
  UINT64_C(0x000000000001523d), UINT64_C(0x00000000000025bf), UINT64_C(0x00000000fe88a179), UINT64_C(0x000000000000162f),
  UINT64_C(0x00000000fe90a179), UINT64_C(0x000000000000100f), UINT64_C(0x00000000000008b7), UINT64_C(0x0000000001489779),
  UINT64_C(0x0000000001289379), UINT64_C(0x0000000001609279), UINT64_C(0x0000000001409179), UINT64_C(0x000000000000412f),
  UINT64_C(0x0000000001509979), UINT64_C(0x00000000000294bd), UINT64_C(0x000000000000941f), UINT64_C(0x00000000000048bf),
  UINT64_C(0x000000000000600f), UINT64_C(0x00000000ff78a479), UINT64_C(0x00000000fe98a679), UINT64_C(0x000000000000642f),
  UINT64_C(0x00000000ff784a7b), UINT64_C(0x000000000000782f), UINT64_C(0x000000000000310f), UINT64_C(0x000000000000810f),
  UINT64_C(0x000000000000212f), UINT64_C(0x00000000ff18a679), UINT64_C(0x0000000000286279), UINT64_C(0x00000000000014bf),
  UINT64_C(0x000000000000242f), UINT64_C(0x0000000000486379), UINT64_C(0x00000000ff20a779), UINT64_C(0x000000000000732f),
  UINT64_C(0x000000000000430f), UINT64_C(0x0000000000186479), UINT64_C(0x00000000000012bf), UINT64_C(0x000000000000422f),
  UINT64_C(0x0000000000206479), UINT64_C(0x000000000000412f), UINT64_C(0x0000000000406479), UINT64_C(0x000000000000742f),
  UINT64_C(0x000000000000410f), UINT64_C(0x000000000001133d), UINT64_C(0x00000000000031bf), UINT64_C(0x00000000fee0a879),
  UINT64_C(0x00000000fed8a379), UINT64_C(0x000000000000382f), UINT64_C(0x00000000ff40a679), UINT64_C(0x00000000fec8a379),
  UINT64_C(0x000000000000362f), UINT64_C(0x00000000ff38a379), UINT64_C(0x00000000fec0a479), UINT64_C(0x000000000000432f),
  UINT64_C(0x00000000ff383a7b), UINT64_C(0x00000000ff10a979), UINT64_C(0x00000000fea8a379), UINT64_C(0x000000000000392f),
  UINT64_C(0x00000000ff30a379), UINT64_C(0x00000000fea0a479), UINT64_C(0x000000000000432f), UINT64_C(0x00000000ff303a7b),
  UINT64_C(0x00000000ff78a379), UINT64_C(0x000000000000032f), UINT64_C(0x00000000ff783a7b), UINT64_C(0x00000000ff28a379),
  UINT64_C(0x00000000ff20a479), UINT64_C(0x000000000000432f), UINT64_C(0x00000000ff283a7b), UINT64_C(0x00000000ffa0a779),
  UINT64_C(0x00000000ff88a479), UINT64_C(0x00000000ff60a379), UINT64_C(0x00000000ff58a079), UINT64_C(0x000000000001213d),
  UINT64_C(0x00000000000012bf), UINT64_C(0x000000000000860f), UINT64_C(0x00000000ff38a179), UINT64_C(0x000000000000160f),
  UINT64_C(0x000000000000960f), UINT64_C(0x00000000ff30a179), UINT64_C(0x000000000000160f), UINT64_C(0x00000000ff28a179),
  UINT64_C(0x000000000000160f), UINT64_C(0x00000000ff78a179), UINT64_C(0x000000000000160f), UINT64_C(0x000000000000560f),
  UINT64_C(0x000000000000260f), UINT64_C(0x00000000000206ad), UINT64_C(0x00000000fe80a179), UINT64_C(0x00000000ff081a7b),
  UINT64_C(0x00000000000106ad), UINT64_C(0x00000000000006bf), UINT64_C(0x0000000001b07279), UINT64_C(0x00000000000031bf),
  UINT64_C(0x00000000000132bd), UINT64_C(0x00000000000021bf), UINT64_C(0x00000000ff80a279), UINT64_C(0x00000000000028bf),
  UINT64_C(0x000000000001213d), UINT64_C(0x00000000000018bf), UINT64_C(0x00000000ff90a179), UINT64_C(0x00000000ff181a7b),
  UINT64_C(0x00000000fea88a7b), UINT64_C(0x0000000000687179), UINT64_C(0x0000000001c07579), UINT64_C(0x000000000000151f),
  UINT64_C(0x00000000000082bf), UINT64_C(0x000000000000120f), UINT64_C(0x0000000000b07179), UINT64_C(0x000000000000120f),
  UINT64_C(0x0000000000587179), UINT64_C(0x000000000000211f), UINT64_C(0x0000000000c07379), UINT64_C(0x000000000001313d),
  UINT64_C(0x00000000000013bf), UINT64_C(0x00000000000001b7), UINT64_C(0x00000000000285bd), UINT64_C(0x00000000000051bf),
  UINT64_C(0x000000000000811f), UINT64_C(0x0000000001907279), UINT64_C(0x000000000001213d), UINT64_C(0x00000000000012bf),
  UINT64_C(0x00000000000041bf), UINT64_C(0x00000000000142bd), UINT64_C(0x00000000000021bf), UINT64_C(0x0000000000b87279),
  UINT64_C(0x00000000000121bd), UINT64_C(0x00000000000012bf), UINT64_C(0x000000000001323d), UINT64_C(0x00000000000023bf),
  UINT64_C(0x00000000000001b7), UINT64_C(0x00000000ff781a7b), UINT64_C(0x0000000001807179), UINT64_C(0x00000000fed81a7b),
  UINT64_C(0x0000000001907179), UINT64_C(0x00000000000002b7), UINT64_C(0x00000000000231bd), UINT64_C(0x000000000000311f),
  UINT64_C(0x00000000000012bf), UINT64_C(0x0000000001887179), UINT64_C(0x00000000fec81a7b), UINT64_C(0x0000000001987179),
  UINT64_C(0x00000000000231bd), UINT64_C(0x000000000000311f), UINT64_C(0x00000000ff781a7b), UINT64_C(0x000000000000830f),
  UINT64_C(0x00000000000001b7), UINT64_C(0x00000000ff101a7b), UINT64_C(0x0000000001b87179), UINT64_C(0x00000000fec01a7b),
  UINT64_C(0x00000000000001b7), UINT64_C(0x00000000000253bd), UINT64_C(0x000000000000531f), UINT64_C(0x00000000000031bf),
  UINT64_C(0x00000000ff581a7b), UINT64_C(0x0000000001a07179), UINT64_C(0x00000000fea01a7b), UINT64_C(0x0000000000587179),
  UINT64_C(0x00000000000281bd), UINT64_C(0x000000000000811f), UINT64_C(0x00000000ff101a7b), UINT64_C(0x00000000000000b7),
  UINT64_C(0x0000000001a87179), UINT64_C(0x00000000fe981a7b), UINT64_C(0x0000000001b07179), UINT64_C(0x00000000000003b7),
  UINT64_C(0x00000000000281bd), UINT64_C(0x000000000000811f), UINT64_C(0x00000000000013bf), UINT64_C(0x00000000ff383a7b),
  UINT64_C(0x00000000fee02a7b), UINT64_C(0x00000000ff406a7b), UINT64_C(0x0000000000a07179), UINT64_C(0x00000000fe781a7b),
  UINT64_C(0x0000000000907179), UINT64_C(0x00000000fe801a7b), UINT64_C(0x0000000000887179), UINT64_C(0x00000000fe881a7b),
  UINT64_C(0x0000000000987979), UINT64_C(0x0000000001507579), UINT64_C(0x00000000000358bd), UINT64_C(0x00000000000080bf),
  UINT64_C(0x000000000000501f), UINT64_C(0x0000000001507579), UINT64_C(0x0000000000707179), UINT64_C(0x00000000ff301a7b),
  UINT64_C(0x00000000000004b7), UINT64_C(0x0000000001387179), UINT64_C(0x0000000001287679), UINT64_C(0x0000000001587379),
  UINT64_C(0x0000000001687279), UINT64_C(0x00000000ff202a7b), UINT64_C(0x0000000000607279), UINT64_C(0x00000000ff282a7b),
  UINT64_C(0x0000000001307279), UINT64_C(0x000000000000822f), UINT64_C(0x00000000000258bd), UINT64_C(0x00000000000084bf),
  UINT64_C(0x000000000000541f), UINT64_C(0x000000000000142f), UINT64_C(0x000000000000620f), UINT64_C(0x000000000000420f),
  UINT64_C(0x000000000000322f), UINT64_C(0x00000000ff18a679), UINT64_C(0x0000000000106179), UINT64_C(0x00000000000024bf),
  UINT64_C(0x000000000000142f), UINT64_C(0x0000000000386379), UINT64_C(0x00000000ff20a579), UINT64_C(0x000000000000532f),
  UINT64_C(0x000000000000430f), UINT64_C(0x0000000000006179), UINT64_C(0x00000000000024bf), UINT64_C(0x000000000000142f),
  UINT64_C(0x0000000000086179), UINT64_C(0x000000000000122f), UINT64_C(0x0000000000306179), UINT64_C(0x000000000000512f),
  UINT64_C(0x000000000000120f), UINT64_C(0x000000000001233d), UINT64_C(0x00000000000032bf), UINT64_C(0x000000000000892f),
  UINT64_C(0x000000000001423d), UINT64_C(0x00000000000024bf), UINT64_C(0x00000000fe904a7b), UINT64_C(0x00000000fe78a179),
  UINT64_C(0x000000000000102f), UINT64_C(0x00000000fe80a179), UINT64_C(0x000000000000190f), UINT64_C(0x00000000000006b7),
  UINT64_C(0x0000000001487479), UINT64_C(0x0000000001287379), UINT64_C(0x0000000001607279), UINT64_C(0x0000000001407179),
  UINT64_C(0x000000000000812f), UINT64_C(0x0000000001507779), UINT64_C(0x00000000000278bd), UINT64_C(0x000000000000781f),
  UINT64_C(0x00000000000086bf), UINT64_C(0x000000000000090f), UINT64_C(0x00000000ff30a079), UINT64_C(0x00000000fe88a579),
  UINT64_C(0x000000000000502f), UINT64_C(0x00000000ff300a7b), UINT64_C(0x000000000000462f), UINT64_C(0x000000000000310f),
  UINT64_C(0x000000000000610f), UINT64_C(0x000000000000212f), UINT64_C(0x00000000ff18a079), UINT64_C(0x0000000000280279),
  UINT64_C(0x00000000000014bf), UINT64_C(0x000000000000242f), UINT64_C(0x0000000000480379), UINT64_C(0x00000000ff20a579),
  UINT64_C(0x000000000000532f), UINT64_C(0x000000000000430f), UINT64_C(0x0000000000180479), UINT64_C(0x00000000000012bf),
  UINT64_C(0x000000000000422f), UINT64_C(0x0000000000200479), UINT64_C(0x000000000000412f), UINT64_C(0x0000000000400479),
  UINT64_C(0x000000000000542f), UINT64_C(0x000000000000410f), UINT64_C(0x000000000001133d), UINT64_C(0x00000000000031bf),
  UINT64_C(0x00000000fee0a479), UINT64_C(0x00000000fed8a379), UINT64_C(0x000000000000342f), UINT64_C(0x00000000ff78a879),
  UINT64_C(0x00000000fec8a379), UINT64_C(0x000000000000382f), UINT64_C(0x00000000ff58a379), UINT64_C(0x00000000fec0a079),
  UINT64_C(0x000000000000032f), UINT64_C(0x00000000ff583a7b), UINT64_C(0x00000000ff10a779), UINT64_C(0x00000000fea0a379),
  UINT64_C(0x000000000000372f), UINT64_C(0x00000000ff38a379), UINT64_C(0x00000000fe98a079), UINT64_C(0x000000000000032f),
  UINT64_C(0x00000000ff383a7b), UINT64_C(0x00000000ff30a379), UINT64_C(0x000000000000932f), UINT64_C(0x00000000000039bf),
  UINT64_C(0x00000000ff28a379), UINT64_C(0x00000000ff20a079), UINT64_C(0x000000000000032f), UINT64_C(0x00000000ff283a7b),
  UINT64_C(0x00000000ff88a079), UINT64_C(0x00000000ff60a379), UINT64_C(0x00000000ff40a679), UINT64_C(0x000000000001213d),
  UINT64_C(0x00000000000012bf), UINT64_C(0x000000000000480f), UINT64_C(0x00000000ff58a179), UINT64_C(0x000000000000180f),
  UINT64_C(0x000000000000780f), UINT64_C(0x00000000ff38a179), UINT64_C(0x000000000000180f), UINT64_C(0x00000000ff28a179),
  UINT64_C(0x000000000000180f), UINT64_C(0x000000000000980f), UINT64_C(0x00000000fe90a179), UINT64_C(0x000000000000180f),
  UINT64_C(0x000000000000280f), UINT64_C(0x00000000ffa0a779), UINT64_C(0x00000000000268ad), UINT64_C(0x00000000ff08a179),
  UINT64_C(0x00000000fea81a7b), UINT64_C(0x00000000feb8a479), UINT64_C(0x00000000000168ad), UINT64_C(0x00000000000068bf),
  UINT64_C(0x0000000000c07579), UINT64_C(0x0000000001907279), UINT64_C(0x0000000000b87179), UINT64_C(0x00000000000112bd),
  UINT64_C(0x00000000000021bf), UINT64_C(0x000000000001513d), UINT64_C(0x00000000000015bf), UINT64_C(0x0000000000c07679),
  UINT64_C(0x0000000001987279), UINT64_C(0x0000000000b87179), UINT64_C(0x00000000000112bd), UINT64_C(0x00000000000021bf),
  UINT64_C(0x000000000001613d), UINT64_C(0x00000000000016bf), UINT64_C(0x0000000001b87179), UINT64_C(0x0000000001807279),
  UINT64_C(0x00000000ff101a7b), UINT64_C(0x00000000ff082a7b), UINT64_C(0x000000000012123d), UINT64_C(0x0000000001887179),
  UINT64_C(0x00000000ff08a279), UINT64_C(0x000000000000210f), UINT64_C(0x00000000ff10a279), UINT64_C(0x00000000000d21ad),
  UINT64_C(0x00000000000031bf), UINT64_C(0x00000000000564bd), UINT64_C(0x00000000000042bf), UINT64_C(0x000000000000621f),
  UINT64_C(0x00000000000031bf), UINT64_C(0x00000000000132bd), UINT64_C(0x00000000000021bf), UINT64_C(0x00000001000002b4),
  UINT64_C(0x00000000fec82a63), UINT64_C(0x00000000ff80a279), UINT64_C(0x00000000000029bf), UINT64_C(0x00000000000e213d),
  UINT64_C(0x00000000000c0005), UINT64_C(0x00000000000031bf), UINT64_C(0x00000000000554bd), UINT64_C(0x00000000000042bf),
  UINT64_C(0x000000000000521f), UINT64_C(0x00000000000031bf), UINT64_C(0x00000000000132bd), UINT64_C(0x00000000000021bf),
  UINT64_C(0x00000000000002b4), UINT64_C(0x00000000fec82a63), UINT64_C(0x00000000ff80a279), UINT64_C(0x00000000000029bf),
  UINT64_C(0x000000000001213d), UINT64_C(0x00000000000019bf), UINT64_C(0x00000000ff90a179), UINT64_C(0x00000000fee01a7b),
  UINT64_C(0x00000000fec09a7b), UINT64_C(0x0000000000687179), UINT64_C(0x0000000001c07479), UINT64_C(0x000000000000141f),
  UINT64_C(0x00000000000092bf), UINT64_C(0x000000000000120f), UINT64_C(0x0000000000b07179), UINT64_C(0x000000000000120f),
  UINT64_C(0x0000000000587179), UINT64_C(0x000000000000211f), UINT64_C(0x0000000000c07379), UINT64_C(0x000000000001313d),
  UINT64_C(0x00000000000013bf), UINT64_C(0x00000000000001b7), UINT64_C(0x00000000000294bd), UINT64_C(0x00000000000041bf),
  UINT64_C(0x000000000000911f), UINT64_C(0x0000000001907279), UINT64_C(0x000000000001213d), UINT64_C(0x00000000000012bf),
  UINT64_C(0x00000000000001bf), UINT64_C(0x00000000000102bd), UINT64_C(0x00000000000021bf), UINT64_C(0x0000000000b87279),
  UINT64_C(0x00000000000121bd), UINT64_C(0x00000000000012bf), UINT64_C(0x000000000001323d), UINT64_C(0x00000000000023bf),
  UINT64_C(0x00000000000001b7), UINT64_C(0x00000000ff581a7b), UINT64_C(0x0000000001807179), UINT64_C(0x00000000fea01a7b),
  UINT64_C(0x0000000001907179), UINT64_C(0x00000000000002b7), UINT64_C(0x00000000000231bd), UINT64_C(0x000000000000311f),
  UINT64_C(0x00000000000012bf), UINT64_C(0x0000000001887179), UINT64_C(0x00000000fe981a7b), UINT64_C(0x0000000001987179),
  UINT64_C(0x00000000000231bd), UINT64_C(0x000000000000311f), UINT64_C(0x00000000ff581a7b), UINT64_C(0x000000000000930f),
  UINT64_C(0x00000000000000b7), UINT64_C(0x0000000001b87179), UINT64_C(0x00000000fe901a7b), UINT64_C(0x00000000000001b7),
  UINT64_C(0x00000000000243bd), UINT64_C(0x000000000000431f), UINT64_C(0x00000000000031bf), UINT64_C(0x00000000ff301a7b),
  UINT64_C(0x0000000001a07179), UINT64_C(0x00000000fe881a7b), UINT64_C(0x0000000000587179), UINT64_C(0x00000000000291bd),
  UINT64_C(0x000000000000911f), UINT64_C(0x00000000000010bf), UINT64_C(0x00000000ff380a7b), UINT64_C(0x00000000000000b7),
  UINT64_C(0x0000000001a87179), UINT64_C(0x00000000fe801a7b), UINT64_C(0x0000000001b07179), UINT64_C(0x00000000000003b7),
  UINT64_C(0x00000000000291bd), UINT64_C(0x000000000000911f), UINT64_C(0x00000000000013bf), UINT64_C(0x00000000ff283a7b),
  UINT64_C(0x00000000ff402a7b), UINT64_C(0x00000000ff788a7b), UINT64_C(0x00000000fe586a7b), UINT64_C(0x00000000fed85a7b),
  UINT64_C(0x0000000000a07179), UINT64_C(0x00000000fe601a7b), UINT64_C(0x0000000000907179), UINT64_C(0x00000000fe681a7b),
  UINT64_C(0x0000000000887179), UINT64_C(0x00000000fe701a7b), UINT64_C(0x0000000000987579), UINT64_C(0x0000000001507479),
  UINT64_C(0x00000000000349bd), UINT64_C(0x00000000000090bf), UINT64_C(0x000000000000401f), UINT64_C(0x0000000001507479),
  UINT64_C(0x0000000000707179), UINT64_C(0x00000000fe781a7b), UINT64_C(0x00000000000006b7), UINT64_C(0x0000000001387179),
  UINT64_C(0x0000000001287879), UINT64_C(0x0000000001587379), UINT64_C(0x0000000001687279), UINT64_C(0x00000000ff182a7b),
  UINT64_C(0x0000000000607279), UINT64_C(0x00000000ff202a7b), UINT64_C(0x0000000001307279), UINT64_C(0x000000000000922f),
  UINT64_C(0x00000000000249bd), UINT64_C(0x00000000000096bf), UINT64_C(0x000000000000461f), UINT64_C(0x000000000000162f),
  UINT64_C(0x000000000000820f), UINT64_C(0x000000000000620f), UINT64_C(0x000000000000322f), UINT64_C(0x00000000fee0a679),
  UINT64_C(0x0000000000106179), UINT64_C(0x00000000000024bf), UINT64_C(0x000000000000142f), UINT64_C(0x0000000000386379),
  UINT64_C(0x00000000ff18a879), UINT64_C(0x000000000000832f), UINT64_C(0x000000000000430f), UINT64_C(0x0000000000006179),
  UINT64_C(0x00000000000024bf), UINT64_C(0x000000000000142f), UINT64_C(0x0000000000086179), UINT64_C(0x000000000000122f),
  UINT64_C(0x0000000000306179), UINT64_C(0x000000000000812f), UINT64_C(0x000000000000120f), UINT64_C(0x000000000001233d),
  UINT64_C(0x00000000000032bf), UINT64_C(0x000000000000952f), UINT64_C(0x000000000001423d), UINT64_C(0x00000000000024bf),
  UINT64_C(0x00000000fe60a179), UINT64_C(0x000000000000102f), UINT64_C(0x00000000fe68a179), UINT64_C(0x000000000000150f),
  UINT64_C(0x00000000000008b7), UINT64_C(0x0000000001487679), UINT64_C(0x0000000001287379), UINT64_C(0x0000000001607279),
  UINT64_C(0x0000000001407179), UINT64_C(0x000000000000912f), UINT64_C(0x0000000001507779), UINT64_C(0x00000000000279bd),
  UINT64_C(0x000000000000791f), UINT64_C(0x00000000000098bf), UINT64_C(0x000000000000050f), UINT64_C(0x00000000fe78a779),
  UINT64_C(0x00000000fe70a079), UINT64_C(0x000000000000072f), UINT64_C(0x000000000000682f), UINT64_C(0x000000000000310f),
  UINT64_C(0x000000000000810f), UINT64_C(0x000000000000212f), UINT64_C(0x00000000fee0a679), UINT64_C(0x0000000000286279),
  UINT64_C(0x00000000000010bf), UINT64_C(0x000000000000202f), UINT64_C(0x0000000000486379), UINT64_C(0x00000000ff18a879),
  UINT64_C(0x000000000000832f), UINT64_C(0x000000000000030f), UINT64_C(0x0000000000186079), UINT64_C(0x00000000000012bf),
  UINT64_C(0x000000000000022f), UINT64_C(0x0000000000206079), UINT64_C(0x000000000000012f), UINT64_C(0x0000000000406079),
  UINT64_C(0x000000000000802f), UINT64_C(0x000000000000010f), UINT64_C(0x000000000001133d), UINT64_C(0x00000000000031bf),
  UINT64_C(0x00000000ff40a379), UINT64_C(0x00000000fea0a079), UINT64_C(0x000000000000032f), UINT64_C(0x00000000ff403a7b),
  UINT64_C(0x00000000ff58a979), UINT64_C(0x00000000fe98a379), UINT64_C(0x000000000000392f), UINT64_C(0x00000000ff30a379),
  UINT64_C(0x00000000fe90a079), UINT64_C(0x000000000000032f), UINT64_C(0x00000000ff303a7b), UINT64_C(0x00000000ff38a379),
  UINT64_C(0x00000000fe88a079), UINT64_C(0x000000000000032f), UINT64_C(0x00000000ff383a7b), UINT64_C(0x00000000ff28a379),
  UINT64_C(0x00000000fe80a079), UINT64_C(0x000000000000032f), UINT64_C(0x00000000ff283a7b), UINT64_C(0x000000000000572f),
  UINT64_C(0x00000000ff20a379), UINT64_C(0x00000000ff18a579), UINT64_C(0x000000000000532f), UINT64_C(0x00000000ff203a7b),
  UINT64_C(0x00000000ffa0a079), UINT64_C(0x00000000ff88a379), UINT64_C(0x00000000ff60a579), UINT64_C(0x00000000ff48a679),
  UINT64_C(0x00000000fed8a379), UINT64_C(0x00000000ff78a879), UINT64_C(0x000000000001213d), UINT64_C(0x00000000000012bf),
  UINT64_C(0x00000000ff40a179), UINT64_C(0x000000000000190f), UINT64_C(0x00000000ff30a179), UINT64_C(0x000000000000190f),
  UINT64_C(0x00000000ff38a179), UINT64_C(0x000000000000190f), UINT64_C(0x00000000ff28a179), UINT64_C(0x000000000000190f),
  UINT64_C(0x00000000ff20a179), UINT64_C(0x000000000000190f), UINT64_C(0x000000000000790f), UINT64_C(0x000000000000490f),
  UINT64_C(0x000000000000290f), UINT64_C(0x00000000000289ad), UINT64_C(0x00000000fea8a179), UINT64_C(0x00000000fec01a7b),
  UINT64_C(0x00000000000189ad), UINT64_C(0x00000000000089bf), UINT64_C(0x00000000feb0a179), UINT64_C(0x000000000000161f),
  UINT64_C(0x00000000ff10a179), UINT64_C(0x00000000ff08a279), UINT64_C(0x00000000000b12ad), UINT64_C(0x00000000000051bf),
  UINT64_C(0x00000000000536bd), UINT64_C(0x00000000000062bf), UINT64_C(0x000000000000321f), UINT64_C(0x00000000000051bf),
  UINT64_C(0x00000000000152bd), UINT64_C(0x00000000000021bf), UINT64_C(0x00000000ff80a279), UINT64_C(0x00000000000025bf),
  UINT64_C(0x00000000001a213d), UINT64_C(0x0000000000180005), UINT64_C(0x00000000fec8a161), UINT64_C(0x00000000000b0116),
  UINT64_C(0x00000000000051bf), UINT64_C(0x00000000feb8a279), UINT64_C(0x00000000000432bd), UINT64_C(0x000000000000321f),
  UINT64_C(0x00000000000051bf), UINT64_C(0x00000000000152bd), UINT64_C(0x00000000000021bf), UINT64_C(0x00000000ff80a279),
  UINT64_C(0x00000000000025bf), UINT64_C(0x00000000000d213d), UINT64_C(0x00000000000b0005), UINT64_C(0x0000000000b80379),
  UINT64_C(0x00000000000051bf), UINT64_C(0x00000000000536bd), UINT64_C(0x00000000000062bf), UINT64_C(0x000000000000321f),
  UINT64_C(0x00000000000051bf), UINT64_C(0x00000000000152bd), UINT64_C(0x00000000000021bf), UINT64_C(0x00000000ff80a279),
  UINT64_C(0x00000000000025bf), UINT64_C(0x000000000001213d), UINT64_C(0x00000000000015bf), UINT64_C(0x00000000000007bf),
  UINT64_C(0x00000000ff90a179), UINT64_C(0x00000000ff281a7b), UINT64_C(0x00000000ff305a7b), UINT64_C(0x0000000000687279),
  UINT64_C(0x0000000001c07179), UINT64_C(0x000000000000211f), UINT64_C(0x00000000000053bf), UINT64_C(0x000000000000230f),
  UINT64_C(0x0000000000b07279), UINT64_C(0x000000000000230f), UINT64_C(0x0000000000587279), UINT64_C(0x000000000000321f),
  UINT64_C(0x0000000000c07379), UINT64_C(0x000000000001323d), UINT64_C(0x00000000000023bf), UINT64_C(0x00000000000002b7),
  UINT64_C(0x00000000000251bd), UINT64_C(0x00000000000012bf), UINT64_C(0x000000000000521f), UINT64_C(0x0000000001907479),
  UINT64_C(0x000000000001423d), UINT64_C(0x00000000000024bf), UINT64_C(0x00000000ff88a079), UINT64_C(0x00000000000002bf),
  UINT64_C(0x00000000000104bd), UINT64_C(0x00000000000042bf), UINT64_C(0x0000000000b87479), UINT64_C(0x00000000000142bd),
  UINT64_C(0x00000000000024bf), UINT64_C(0x000000000001343d), UINT64_C(0x00000000000043bf), UINT64_C(0x00000000000004b7),
  UINT64_C(0x0000000001807279), UINT64_C(0x00000000feb02a7b), UINT64_C(0x0000000001907279), UINT64_C(0x00000000000000b7),
  UINT64_C(0x00000000000232bd), UINT64_C(0x000000000000321f), UINT64_C(0x00000000000020bf), UINT64_C(0x0000000001887279),
  UINT64_C(0x00000000fea82a7b), UINT64_C(0x0000000001987279), UINT64_C(0x00000000000232bd), UINT64_C(0x000000000000321f),
  UINT64_C(0x00000000000024bf), UINT64_C(0x000000000000530f), UINT64_C(0x00000000000002b7), UINT64_C(0x00000000ff202a7b),
  UINT64_C(0x0000000001b87279), UINT64_C(0x00000000fea02a7b), UINT64_C(0x00000000000002b7), UINT64_C(0x00000000ff182a7b),
  UINT64_C(0x00000000000213bd), UINT64_C(0x000000000000131f), UINT64_C(0x00000000ff183a7b), UINT64_C(0x00000000feb80a7b),
  UINT64_C(0x0000000001a07179), UINT64_C(0x00000000fe981a7b), UINT64_C(0x0000000000587179), UINT64_C(0x00000000000251bd),
  UINT64_C(0x000000000000511f), UINT64_C(0x00000000ff201a7b), UINT64_C(0x00000000ff589a7b), UINT64_C(0x00000000ff784a7b),
  UINT64_C(0x00000000000000b7), UINT64_C(0x0000000001a87179), UINT64_C(0x00000000fe901a7b), UINT64_C(0x0000000001b07179),
  UINT64_C(0x00000000fee02a7b), UINT64_C(0x00000000000251bd), UINT64_C(0x000000000000511f), UINT64_C(0x00000000fee01a7b),
  UINT64_C(0x00000000ff486a7b), UINT64_C(0x0000000000a07179), UINT64_C(0x00000000fe701a7b), UINT64_C(0x0000000000907179),
  UINT64_C(0x00000000fe781a7b), UINT64_C(0x0000000000887179), UINT64_C(0x00000000fe801a7b), UINT64_C(0x0000000000987879),
  UINT64_C(0x0000000001507979), UINT64_C(0x00000000000395bd), UINT64_C(0x00000000000050bf), UINT64_C(0x000000000000901f),
  UINT64_C(0x0000000001507979), UINT64_C(0x0000000000707179), UINT64_C(0x00000000fe881a7b), UINT64_C(0x00000000000006b7),
  UINT64_C(0x0000000001387179), UINT64_C(0x0000000001287479), UINT64_C(0x0000000001587379), UINT64_C(0x0000000001687279),
  UINT64_C(0x00000000ff382a7b), UINT64_C(0x0000000000607279), UINT64_C(0x00000000ff402a7b), UINT64_C(0x0000000001307279),
  UINT64_C(0x000000000000522f), UINT64_C(0x00000000000295bd), UINT64_C(0x00000000000056bf), UINT64_C(0x000000000000961f),
  UINT64_C(0x000000000000162f), UINT64_C(0x000000000000420f), UINT64_C(0x000000000000620f), UINT64_C(0x000000000000322f),
  UINT64_C(0x00000000ff28a679), UINT64_C(0x0000000000106179), UINT64_C(0x00000000000024bf), UINT64_C(0x000000000000142f),
  UINT64_C(0x0000000000386379), UINT64_C(0x00000000ff38a979), UINT64_C(0x000000000000932f), UINT64_C(0x000000000000430f),
  UINT64_C(0x0000000000006179), UINT64_C(0x00000000000024bf), UINT64_C(0x000000000000142f), UINT64_C(0x0000000000086179),
  UINT64_C(0x000000000000122f), UINT64_C(0x0000000000306179), UINT64_C(0x000000000000912f), UINT64_C(0x000000000000120f),
  UINT64_C(0x000000000001233d), UINT64_C(0x00000000000032bf), UINT64_C(0x000000000000582f), UINT64_C(0x000000000001423d),
  UINT64_C(0x00000000000024bf), UINT64_C(0x00000000000049bf), UINT64_C(0x00000000fe70a179), UINT64_C(0x000000000000102f),
  UINT64_C(0x00000000fe78a179), UINT64_C(0x000000000000180f), UINT64_C(0x00000000000004b7), UINT64_C(0x0000000001487679),
  UINT64_C(0x0000000001287379), UINT64_C(0x0000000001607279), UINT64_C(0x0000000001407179), UINT64_C(0x000000000000512f),
  UINT64_C(0x0000000001507779), UINT64_C(0x00000000000275bd), UINT64_C(0x000000000000751f), UINT64_C(0x00000000000054bf),
  UINT64_C(0x000000000000080f), UINT64_C(0x00000000fe88a779), UINT64_C(0x00000000fe80a579), UINT64_C(0x000000000000572f),
  UINT64_C(0x000000000000642f), UINT64_C(0x000000000000310f), UINT64_C(0x000000000000410f), UINT64_C(0x000000000000212f),
  UINT64_C(0x00000000ff28a579), UINT64_C(0x0000000000285279), UINT64_C(0x00000000000014bf), UINT64_C(0x000000000000242f),
  UINT64_C(0x0000000000485379), UINT64_C(0x00000000ff38a079), UINT64_C(0x000000000000032f), UINT64_C(0x000000000000430f),
  UINT64_C(0x0000000000185479), UINT64_C(0x00000000000012bf), UINT64_C(0x000000000000422f), UINT64_C(0x0000000000205479),
  UINT64_C(0x000000000000412f), UINT64_C(0x0000000000405479), UINT64_C(0x000000000000042f), UINT64_C(0x000000000000410f),
  UINT64_C(0x000000000001133d), UINT64_C(0x00000000000031bf), UINT64_C(0x00000000feb8a479), UINT64_C(0x00000000feb0a379),
  UINT64_C(0x000000000000342f), UINT64_C(0x00000000ff78a379), UINT64_C(0x00000000fea8a579), UINT64_C(0x000000000000532f),
  UINT64_C(0x00000000ff783a7b), UINT64_C(0x00000000ff18a579), UINT64_C(0x00000000fea0a379), UINT64_C(0x000000000000352f),
  UINT64_C(0x00000000ff20a379), UINT64_C(0x00000000fe98a079), UINT64_C(0x000000000000032f), UINT64_C(0x00000000fee0a079),
  UINT64_C(0x00000000fe90a679), UINT64_C(0x000000000000602f), UINT64_C(0x000000000000872f), UINT64_C(0x00000000ff40a679),
  UINT64_C(0x00000000ff38a879), UINT64_C(0x000000000000862f), UINT64_C(0x00000000ff406a7b), UINT64_C(0x00000000ffa8a679),
  UINT64_C(0x000000000001213d), UINT64_C(0x00000000000012bf), UINT64_C(0x00000000ff78a879), UINT64_C(0x000000000000480f),
  UINT64_C(0x000000000000580f), UINT64_C(0x000000000000380f), UINT64_C(0x000000000000080f), UINT64_C(0x00000000ff40a179),
  UINT64_C(0x000000000000180f), UINT64_C(0x000000000000780f), UINT64_C(0x000000000000980f), UINT64_C(0x000000000000280f),
  UINT64_C(0x00000000ff60a479), UINT64_C(0x00000000fec0a179), UINT64_C(0x00000000ff58a579), UINT64_C(0x00000000000158ad),
  UINT64_C(0x00000000ff301a7b), UINT64_C(0x00000000ff98a379), UINT64_C(0x00000000ffa0a779), UINT64_C(0x00000000fed0a261),
  UINT64_C(0x00000000000158ad), UINT64_C(0x00000000000058bf), UINT64_C(0x00000000ff10a179), UINT64_C(0x00000000ff08a579),
  UINT64_C(0x0000000001da153d), UINT64_C(0x00000000fec8a161), UINT64_C(0x00000000000d0116), UINT64_C(0x00000000000041bf),
  UINT64_C(0x00000000ff88a079), UINT64_C(0x00000000ff48a279), UINT64_C(0x00000000fe58a379), UINT64_C(0x00000000000432bd),
  UINT64_C(0x000000000000321f), UINT64_C(0x00000000000041bf), UINT64_C(0x00000000000142bd), UINT64_C(0x00000000000021bf),
  UINT64_C(0x00000000ff80a279), UINT64_C(0x00000000000025bf), UINT64_C(0x00000000000f213d), UINT64_C(0x00000000000d0005),
  UINT64_C(0x00000000000041bf), UINT64_C(0x00000000ff88a079), UINT64_C(0x00000000ff48a279), UINT64_C(0x00000000fed8a379),
  UINT64_C(0x00000000000532bd), UINT64_C(0x00000000fed8a179), UINT64_C(0x000000000000121f), UINT64_C(0x00000000000041bf),
  UINT64_C(0x00000000000142bd), UINT64_C(0x00000000000021bf), UINT64_C(0x00000000ff80a279), UINT64_C(0x00000000000025bf),
  UINT64_C(0x000000000001213d), UINT64_C(0x00000000000015bf), UINT64_C(0x00000000ff90a179), UINT64_C(0x00000000ff101a7b),
  UINT64_C(0x00000000ff085a7b), UINT64_C(0x0000000000687179), UINT64_C(0x0000000001c07479), UINT64_C(0x000000000000141f),
  UINT64_C(0x00000000000052bf), UINT64_C(0x000000000000120f), UINT64_C(0x0000000000b07179), UINT64_C(0x000000000000120f),
  UINT64_C(0x0000000000587179), UINT64_C(0x000000000000211f), UINT64_C(0x0000000000c07379), UINT64_C(0x000000000001313d),
  UINT64_C(0x00000000000013bf), UINT64_C(0x00000000000001b7), UINT64_C(0x00000000000254bd), UINT64_C(0x00000000000041bf),
  UINT64_C(0x000000000000511f), UINT64_C(0x0000000001907279), UINT64_C(0x000000000001213d), UINT64_C(0x00000000000012bf),
  UINT64_C(0x00000000000001bf), UINT64_C(0x00000000000102bd), UINT64_C(0x00000000000021bf), UINT64_C(0x0000000000b87279),
  UINT64_C(0x00000000000121bd), UINT64_C(0x00000000000012bf), UINT64_C(0x000000000001323d), UINT64_C(0x00000000000023bf),
  UINT64_C(0x00000000000002b7), UINT64_C(0x0000000001807179), UINT64_C(0x00000000fec01a7b), UINT64_C(0x0000000001907179),
  UINT64_C(0x00000000000006b7), UINT64_C(0x00000000000231bd), UINT64_C(0x000000000000311f), UINT64_C(0x00000000000016bf),
  UINT64_C(0x0000000001887179), UINT64_C(0x00000000feb81a7b), UINT64_C(0x0000000001987179), UINT64_C(0x00000000000231bd),
  UINT64_C(0x000000000000311f), UINT64_C(0x00000000000012bf), UINT64_C(0x000000000000530f), UINT64_C(0x00000000000000b7),
  UINT64_C(0x0000000001b87179), UINT64_C(0x00000000feb01a7b), UINT64_C(0x00000000000001b7), UINT64_C(0x00000000000243bd),
  UINT64_C(0x000000000000431f), UINT64_C(0x00000000000031bf), UINT64_C(0x00000000ff381a7b), UINT64_C(0x00000000ff582a7b),
  UINT64_C(0x0000000001a07179), UINT64_C(0x00000000fea81a7b), UINT64_C(0x0000000000587179), UINT64_C(0x00000000000251bd),
  UINT64_C(0x000000000000511f), UINT64_C(0x00000000000010bf), UINT64_C(0x00000000ff400a7b), UINT64_C(0x00000000ff788a7b),
  UINT64_C(0x00000000000000b7), UINT64_C(0x0000000001a87179), UINT64_C(0x00000000fea01a7b), UINT64_C(0x0000000001b07179),
  UINT64_C(0x00000000000002b7), UINT64_C(0x00000000000251bd), UINT64_C(0x000000000000511f), UINT64_C(0x00000000000012bf),
  UINT64_C(0x00000000ff282a7b), UINT64_C(0x00000000fee06a7b), UINT64_C(0x0000000000a07179), UINT64_C(0x00000000fe801a7b),
  UINT64_C(0x0000000000907179), UINT64_C(0x00000000fe881a7b), UINT64_C(0x0000000000887179), UINT64_C(0x00000000fe901a7b),
  UINT64_C(0x0000000000987879), UINT64_C(0x0000000001507479), UINT64_C(0x00000000000345bd), UINT64_C(0x00000000000050bf),
  UINT64_C(0x000000000000401f), UINT64_C(0x0000000001507479), UINT64_C(0x0000000000707179), UINT64_C(0x00000000fe981a7b),
  UINT64_C(0x00000000000006b7), UINT64_C(0x0000000001387179), UINT64_C(0x0000000001287979), UINT64_C(0x0000000001587379),
  UINT64_C(0x0000000001687279), UINT64_C(0x00000000ff182a7b), UINT64_C(0x0000000000607279), UINT64_C(0x00000000ff202a7b),
  UINT64_C(0x0000000001307279), UINT64_C(0x000000000000522f), UINT64_C(0x00000000000245bd), UINT64_C(0x00000000000056bf),
  UINT64_C(0x000000000000461f), UINT64_C(0x000000000000162f), UINT64_C(0x000000000000920f), UINT64_C(0x000000000000620f),
  UINT64_C(0x000000000000322f), UINT64_C(0x00000000ff10a679), UINT64_C(0x0000000000106179), UINT64_C(0x00000000000024bf),
  UINT64_C(0x000000000000142f), UINT64_C(0x0000000000386379), UINT64_C(0x00000000ff18a979), UINT64_C(0x000000000000932f),
  UINT64_C(0x000000000000430f), UINT64_C(0x0000000000006179), UINT64_C(0x00000000000024bf), UINT64_C(0x000000000000142f),
  UINT64_C(0x0000000000086179), UINT64_C(0x000000000000122f), UINT64_C(0x0000000000306179), UINT64_C(0x000000000000912f),
  UINT64_C(0x000000000000120f), UINT64_C(0x000000000001233d), UINT64_C(0x00000000000032bf), UINT64_C(0x000000000000582f),
  UINT64_C(0x000000000001423d), UINT64_C(0x00000000000024bf), UINT64_C(0x00000000fe80a179), UINT64_C(0x000000000000102f),
  UINT64_C(0x00000000fe88a179), UINT64_C(0x000000000000180f), UINT64_C(0x00000000000009b7), UINT64_C(0x0000000001487679),
  UINT64_C(0x0000000001287379), UINT64_C(0x0000000001607279), UINT64_C(0x0000000001407179), UINT64_C(0x000000000000512f),
  UINT64_C(0x0000000001507779), UINT64_C(0x00000000000275bd), UINT64_C(0x000000000000751f), UINT64_C(0x00000000000059bf),
  UINT64_C(0x000000000000080f), UINT64_C(0x00000000fe98a779), UINT64_C(0x00000000fe90a579), UINT64_C(0x000000000000572f),
  UINT64_C(0x000000000000692f), UINT64_C(0x000000000000310f), UINT64_C(0x000000000000910f), UINT64_C(0x000000000000212f),
  UINT64_C(0x00000000ff10a079), UINT64_C(0x0000000000280279), UINT64_C(0x00000000000015bf), UINT64_C(0x000000000000252f),
  UINT64_C(0x0000000000480379), UINT64_C(0x00000000ff18a679), UINT64_C(0x000000000000632f), UINT64_C(0x000000000000530f),
  UINT64_C(0x0000000000180579), UINT64_C(0x00000000000012bf), UINT64_C(0x000000000000522f), UINT64_C(0x0000000000200579),
  UINT64_C(0x000000000000512f), UINT64_C(0x0000000000400579), UINT64_C(0x000000000000652f), UINT64_C(0x000000000000510f),
  UINT64_C(0x000000000001133d), UINT64_C(0x00000000000031bf), UINT64_C(0x00000000fee0a679), UINT64_C(0x00000000fec0a379),
  UINT64_C(0x000000000000362f), UINT64_C(0x00000000ff58a079), UINT64_C(0x00000000feb8a379), UINT64_C(0x000000000000302f),
  UINT64_C(0x00000000ff38a379), UINT64_C(0x00000000feb0a579), UINT64_C(0x000000000000532f), UINT64_C(0x00000000ff383a7b),
  UINT64_C(0x00000000ff40a379), UINT64_C(0x00000000fea8a579), UINT64_C(0x000000000000532f), UINT64_C(0x00000000ff403a7b),
  UINT64_C(0x00000000ff28a379), UINT64_C(0x00000000fea0a579), UINT64_C(0x000000000000532f), UINT64_C(0x00000000ff283a7b),
  UINT64_C(0x000000000000872f), UINT64_C(0x00000000000078bf), UINT64_C(0x00000000ff20a379), UINT64_C(0x00000000ff18a579),
  UINT64_C(0x000000000000532f), UINT64_C(0x00000000ff203a7b), UINT64_C(0x00000000ffa0a979), UINT64_C(0x00000000ff80a779),
  UINT64_C(0x00000000ff88a579), UINT64_C(0x00000000ff48a379), UINT64_C(0x000000000001213d), UINT64_C(0x00000000000012bf),
  UINT64_C(0x000000000000600f), UINT64_C(0x00000000ff38a179), UINT64_C(0x000000000000100f), UINT64_C(0x00000000ff40a179),
  UINT64_C(0x000000000000100f), UINT64_C(0x00000000ff28a179), UINT64_C(0x000000000000100f), UINT64_C(0x00000000ff20a179),
  UINT64_C(0x000000000000100f), UINT64_C(0x000000000000800f), UINT64_C(0x000000000000400f), UINT64_C(0x000000000000200f),
  UINT64_C(0x00000000ff60a279), UINT64_C(0x00000000ff78a179), UINT64_C(0x00000000fed8a479), UINT64_C(0x00000000000410ad),
  UINT64_C(0x00000000000006bf), UINT64_C(0x00000000ff30a079), UINT64_C(0x00000000ff080a7b), UINT64_C(0x00000000000060bf),
  UINT64_C(0x00000000000110ad), UINT64_C(0x00000000000010bf), UINT64_C(0x00000000fec8a161), UINT64_C(0x0000000000060116),
  UINT64_C(0x00000000000343bd), UINT64_C(0x000000000000431f), UINT64_C(0x00000000000123bd), UINT64_C(0x00000000000032bf),
  UINT64_C(0x000000000008723d), UINT64_C(0x0000000000060005), UINT64_C(0x0000000001989179), UINT64_C(0x00000000000313bd),
  UINT64_C(0x000000000000131f), UINT64_C(0x00000000000123bd), UINT64_C(0x00000000000032bf), UINT64_C(0x000000000001723d),
  UINT64_C(0x00000000000027bf), UINT64_C(0x00000000ff90a179), UINT64_C(0x00000000ff901a7b), UINT64_C(0x00000000ff807a7b),
  UINT64_C(0x0000000000689279), UINT64_C(0x0000000001c09179), UINT64_C(0x000000000000211f), UINT64_C(0x00000000000073bf),
  UINT64_C(0x000000000000230f), UINT64_C(0x0000000000b09279), UINT64_C(0x000000000000230f), UINT64_C(0x0000000000589279),
  UINT64_C(0x000000000000321f), UINT64_C(0x0000000000c09379), UINT64_C(0x000000000001323d), UINT64_C(0x00000000000023bf),
  UINT64_C(0x00000000000002b7), UINT64_C(0x00000000000271bd), UINT64_C(0x00000000000012bf), UINT64_C(0x000000000000721f),
  UINT64_C(0x0000000001909479), UINT64_C(0x000000000001423d), UINT64_C(0x00000000000024bf), UINT64_C(0x00000000000154bd),
  UINT64_C(0x00000000000045bf), UINT64_C(0x0000000000b89279), UINT64_C(0x00000000000125bd), UINT64_C(0x00000000000052bf),
  UINT64_C(0x000000000001323d), UINT64_C(0x00000000000023bf), UINT64_C(0x00000000000004b7), UINT64_C(0x0000000001809279),
  UINT64_C(0x00000000ff302a7b), UINT64_C(0x0000000001909279), UINT64_C(0x00000000000005b7), UINT64_C(0x00000000ff405a7b),
  UINT64_C(0x00000000000232bd), UINT64_C(0x000000000000321f), UINT64_C(0x00000000ff402a7b), UINT64_C(0x0000000001889279),
  UINT64_C(0x00000000ff282a7b), UINT64_C(0x0000000001989279), UINT64_C(0x00000000000232bd), UINT64_C(0x000000000000321f),
  UINT64_C(0x00000000000024bf), UINT64_C(0x000000000000730f), UINT64_C(0x00000000000002b7), UINT64_C(0x00000000ff382a7b),
  UINT64_C(0x0000000001b89279), UINT64_C(0x00000000ff202a7b), UINT64_C(0x00000000000002b7), UINT64_C(0x00000000000213bd),
  UINT64_C(0x000000000000131f), UINT64_C(0x00000000000032bf), UINT64_C(0x0000000001a09179), UINT64_C(0x00000000ff181a7b),
  UINT64_C(0x0000000000589179), UINT64_C(0x00000000000271bd), UINT64_C(0x000000000000711f), UINT64_C(0x00000000ff381a7b),
  UINT64_C(0x00000000ff784a7b), UINT64_C(0x00000000000006b7), UINT64_C(0x0000000001a89179), UINT64_C(0x00000000ff101a7b),
  UINT64_C(0x0000000001b09179), UINT64_C(0x00000000000003b7), UINT64_C(0x00000000000271bd), UINT64_C(0x000000000000711f),
  UINT64_C(0x00000000000013bf), UINT64_C(0x00000000ff883a7b), UINT64_C(0x00000000ffa02a7b), UINT64_C(0x00000000ff580a7b),
  UINT64_C(0x0000000000a09179), UINT64_C(0x00000000feb81a7b), UINT64_C(0x0000000000909179), UINT64_C(0x00000000fec01a7b),
  UINT64_C(0x0000000000889179), UINT64_C(0x00000000fec81a7b), UINT64_C(0x0000000000989879), UINT64_C(0x0000000001509579),
  UINT64_C(0x00000000000357bd), UINT64_C(0x00000000000076bf), UINT64_C(0x000000000000561f), UINT64_C(0x0000000001509579),
  UINT64_C(0x0000000000709179), UINT64_C(0x00000000fee01a7b), UINT64_C(0x00000000000000b7), UINT64_C(0x0000000001389179),
  UINT64_C(0x0000000001289479), UINT64_C(0x0000000001589379), UINT64_C(0x0000000001689279), UINT64_C(0x00000000ff482a7b),
  UINT64_C(0x0000000000609279), UINT64_C(0x00000000ff602a7b), UINT64_C(0x0000000001309279), UINT64_C(0x000000000000722f),
  UINT64_C(0x00000000000257bd), UINT64_C(0x00000000000070bf), UINT64_C(0x000000000000501f), UINT64_C(0x000000000000102f),
  UINT64_C(0x000000000000420f), UINT64_C(0x000000000000020f), UINT64_C(0x000000000000322f), UINT64_C(0x00000000ff90a079),
  UINT64_C(0x0000000000100179), UINT64_C(0x00000000000024bf), UINT64_C(0x000000000000142f), UINT64_C(0x0000000000380379),
  UINT64_C(0x00000000ff48a579), UINT64_C(0x000000000000532f), UINT64_C(0x000000000000430f), UINT64_C(0x0000000000000179),
  UINT64_C(0x00000000000024bf), UINT64_C(0x000000000000142f), UINT64_C(0x0000000000080179), UINT64_C(0x000000000000122f),
  UINT64_C(0x0000000000300179), UINT64_C(0x000000000000512f), UINT64_C(0x000000000000120f), UINT64_C(0x000000000001233d),
  UINT64_C(0x00000000000032bf), UINT64_C(0x000000000000782f), UINT64_C(0x000000000001423d), UINT64_C(0x00000000000024bf),
  UINT64_C(0x00000000fed84a7b), UINT64_C(0x00000000feb8a179), UINT64_C(0x000000000000162f), UINT64_C(0x00000000fec0a179),
  UINT64_C(0x000000000000180f), UINT64_C(0x00000000000004b7), UINT64_C(0x0000000001489079), UINT64_C(0x0000000001289379),
  UINT64_C(0x0000000001609279), UINT64_C(0x0000000001409179), UINT64_C(0x000000000000712f), UINT64_C(0x0000000001509979),
  UINT64_C(0x00000000000297bd), UINT64_C(0x000000000000971f), UINT64_C(0x00000000000074bf), UINT64_C(0x000000000000680f),
  UINT64_C(0x00000000fee0a679), UINT64_C(0x00000000fec8a579), UINT64_C(0x000000000000562f), UINT64_C(0x000000000000042f),
  UINT64_C(0x000000000000310f), UINT64_C(0x000000000000410f), UINT64_C(0x000000000000212f), UINT64_C(0x00000000ff90a079),
  UINT64_C(0x0000000000280279), UINT64_C(0x00000000000014bf), UINT64_C(0x000000000000242f), UINT64_C(0x0000000000480379),
  UINT64_C(0x00000000ff48a579), UINT64_C(0x000000000000532f), UINT64_C(0x000000000000430f), UINT64_C(0x0000000000180479),
  UINT64_C(0x00000000000012bf), UINT64_C(0x000000000000422f), UINT64_C(0x0000000000200479), UINT64_C(0x000000000000412f),
  UINT64_C(0x0000000000400479), UINT64_C(0x000000000000542f), UINT64_C(0x000000000000410f), UINT64_C(0x000000000001133d),
  UINT64_C(0x00000000000031bf), UINT64_C(0x00000000ff40a779), UINT64_C(0x00000000ff30a379), UINT64_C(0x000000000000372f),
  UINT64_C(0x00000000ff78a379), UINT64_C(0x00000000ff28a479), UINT64_C(0x000000000000432f), UINT64_C(0x00000000ff783a7b),
  UINT64_C(0x00000000ffa0a379), UINT64_C(0x00000000ff20a479), UINT64_C(0x000000000000432f), UINT64_C(0x00000000ffa03a7b),
  UINT64_C(0x00000000ff38a979), UINT64_C(0x00000000ff18a379), UINT64_C(0x000000000000392f), UINT64_C(0x00000000ff88a379),
  UINT64_C(0x00000000ff10a479), UINT64_C(0x000000000000432f), UINT64_C(0x00000000ff883a7b), UINT64_C(0x000000000000862f),
  UINT64_C(0x00000000000065bf), UINT64_C(0x00000000ff60a379), UINT64_C(0x00000000ff48a479), UINT64_C(0x000000000000432f),
  UINT64_C(0x00000000ff603a7b), UINT64_C(0x00000000ff98a379), UINT64_C(0x00000000ffa8a679), UINT64_C(0x00000000ff80a479),
  UINT64_C(0x00000000ff58a079), UINT64_C(0x000000000001213d), UINT64_C(0x00000000000012bf), UINT64_C(0x00000000ff78a879),
  UINT64_C(0x000000000000780f), UINT64_C(0x00000000ffa0a179), UINT64_C(0x000000000000180f), UINT64_C(0x000000000000980f),
  UINT64_C(0x00000000ff88a179), UINT64_C(0x000000000000180f), UINT64_C(0x00000000ff60a179), UINT64_C(0x000000000000180f),
  UINT64_C(0x000000000000580f), UINT64_C(0x00000000fed8a179), UINT64_C(0x000000000000180f), UINT64_C(0x000000000000280f),
  UINT64_C(0x00000000000108ad), UINT64_C(0x00000000ff08a479), UINT64_C(0x00000000fed0a261), UINT64_C(0x00000000000108ad),
  UINT64_C(0x00000000000008bf), UINT64_C(0x0000000200000204), UINT64_C(0x00000000ff304a7b), UINT64_C(0x0000000000006461),
  UINT64_C(0x0000000000046061), UINT64_C(0x00000000000001bc), UINT64_C(0x00000000ff884a63), UINT64_C(0x000000000000412c),
  UINT64_C(0x000000000000210c), UINT64_C(0x0000000000483261), UINT64_C(0x000000000000210c), UINT64_C(0x0000000000481363),
  UINT64_C(0x00000000000005b7), UINT64_C(0x00000000fee8a161), UINT64_C(0x0000000000010116), UINT64_C(0x0000000000106579),
  UINT64_C(0x00000000fef0a161), UINT64_C(0x00000001000001a4), UINT64_C(0x00000000fef8a279), UINT64_C(0x000000000000124c),
  UINT64_C(0x0000000001750216), UINT64_C(0x00000000ff88a161), UINT64_C(0x0000000001730116), UINT64_C(0x00000000fe28a179),
  UINT64_C(0x000000000000180f), UINT64_C(0x00000000ff98a179), UINT64_C(0x0000000000001779), UINT64_C(0x0000000000301461),
  UINT64_C(0x0000000000a01979), UINT64_C(0x000000000000850f), UINT64_C(0x0000000000500016), UINT64_C(0x0000000000206179),
  UINT64_C(0x0000000000286279), UINT64_C(0x000000000000120f), UINT64_C(0x0000000001406179), UINT64_C(0x000000000000120f),
  UINT64_C(0x0000000000086179), UINT64_C(0x000000000000120f), UINT64_C(0x00000000000003b4), UINT64_C(0x00000000000e722d),
  UINT64_C(0x0000000000486279), UINT64_C(0x00000000000051bf), UINT64_C(0x000000000000210f), UINT64_C(0x0000000000506279),
  UINT64_C(0x000000000000210f), UINT64_C(0x0000000000586279), UINT64_C(0x000000000000210f), UINT64_C(0x0000000001586279),
  UINT64_C(0x000000000000210f), UINT64_C(0x0000000000010416), UINT64_C(0x000000000003913d), UINT64_C(0x00000001000003b4),
  UINT64_C(0x00000000000019bf), UINT64_C(0x00000001000004b4), UINT64_C(0x00000001003f0016), UINT64_C(0x0000000000206179),
  UINT64_C(0x0000000000286279), UINT64_C(0x000000000000120f), UINT64_C(0x0000000001706179), UINT64_C(0x000000000000120f),
  UINT64_C(0x0000000000086179), UINT64_C(0x000000000000120f), UINT64_C(0x00000000000001b4), UINT64_C(0x00000000ff901a63),
  UINT64_C(0x000000000010722d), UINT64_C(0x0000000000486279), UINT64_C(0x00000000000051bf), UINT64_C(0x000000000000210f),
  UINT64_C(0x0000000000506279), UINT64_C(0x000000000000210f), UINT64_C(0x0000000000586279), UINT64_C(0x000000000000210f),
  UINT64_C(0x0000000001886279), UINT64_C(0x000000000000210f), UINT64_C(0x0000000000010416), UINT64_C(0x000000000005913d),
  UINT64_C(0x00000001000003b4), UINT64_C(0x00000001000002b4), UINT64_C(0x00000000ff902a63), UINT64_C(0x00000000000019bf),
  UINT64_C(0x00000001000004b4), UINT64_C(0x00000003002a00a6), UINT64_C(0x0000000000206179), UINT64_C(0x0000000000286279),
  UINT64_C(0x000000000000120f), UINT64_C(0x0000000001a06179), UINT64_C(0x000000000000120f), UINT64_C(0x0000000000086179),
  UINT64_C(0x000000000000120f), UINT64_C(0x000000000010722d), UINT64_C(0x0000000000486279), UINT64_C(0x00000000000051bf),
  UINT64_C(0x000000000000210f), UINT64_C(0x0000000000506279), UINT64_C(0x000000000000210f), UINT64_C(0x0000000000586279),
  UINT64_C(0x000000000000210f), UINT64_C(0x0000000001b86279), UINT64_C(0x000000000000210f), UINT64_C(0x0000000000010416),
  UINT64_C(0x000000000005913d), UINT64_C(0x00000002000002b4), UINT64_C(0x00000000ff902a63), UINT64_C(0x00000001000003b4),
  UINT64_C(0x00000000000019bf), UINT64_C(0x00000001000004b4), UINT64_C(0x00000000000001b4), UINT64_C(0x00000000ffa01a63),
  UINT64_C(0x00000000ff88a161), UINT64_C(0x00000001010d0116), UINT64_C(0x0000000000110005), UINT64_C(0x00000000000003b4),
  UINT64_C(0x00000000000001b4), UINT64_C(0x00000000ffa01a63), UINT64_C(0x00000000ff901a63), UINT64_C(0x00000000ff88a161),
  UINT64_C(0x0000000101150116), UINT64_C(0x00000000005b0005), UINT64_C(0x00000000000001b4), UINT64_C(0x00000000ff901a63),
  UINT64_C(0x00000000ffa01a63), UINT64_C(0x00000000ff88a161), UINT64_C(0x0000000101000116), UINT64_C(0x0000000000040005),
  UINT64_C(0x00000000000001b4), UINT64_C(0x00000000ffa01a63), UINT64_C(0x00000000ff88a161), UINT64_C(0x0000000100fb0116),
  UINT64_C(0x0000000000686179), UINT64_C(0x0000000000706279), UINT64_C(0x000000000000120f), UINT64_C(0x0000000001406179),
  UINT64_C(0x000000000000120f), UINT64_C(0x0000000000086179), UINT64_C(0x000000000000120f), UINT64_C(0x00000000000001b4),
  UINT64_C(0x00000000ffa01a63), UINT64_C(0x000000000012722d), UINT64_C(0x0000000000906279), UINT64_C(0x00000000000051bf),
  UINT64_C(0x000000000000210f), UINT64_C(0x0000000000986279), UINT64_C(0x000000000000210f), UINT64_C(0x0000000000a06279),
  UINT64_C(0x000000000000210f), UINT64_C(0x0000000001586279), UINT64_C(0x000000000000210f), UINT64_C(0x0000000000010416),
  UINT64_C(0x000000000007913d), UINT64_C(0x00000000000002b4), UINT64_C(0x00000000ff902a63), UINT64_C(0x00000001000003b4),
  UINT64_C(0x00000001000002b4), UINT64_C(0x00000000ffa02a63), UINT64_C(0x00000000000019bf), UINT64_C(0x00000001000004b4),
  UINT64_C(0x0000000100380016), UINT64_C(0x0000000000686179), UINT64_C(0x0000000000706279), UINT64_C(0x000000000000120f),
  UINT64_C(0x0000000001706179), UINT64_C(0x000000000000120f), UINT64_C(0x0000000000086179), UINT64_C(0x000000000000120f),
  UINT64_C(0x000000000011722d), UINT64_C(0x0000000000906279), UINT64_C(0x00000000000051bf), UINT64_C(0x000000000000210f),
  UINT64_C(0x0000000000986279), UINT64_C(0x000000000000210f), UINT64_C(0x0000000000a06279), UINT64_C(0x000000000000210f),
  UINT64_C(0x0000000001886279), UINT64_C(0x000000000000210f), UINT64_C(0x0000000000010416), UINT64_C(0x000000000006913d),
  UINT64_C(0x00000001000003b4), UINT64_C(0x00000001000002b4), UINT64_C(0x00000000ffa02a63), UINT64_C(0x00000000ff902a63),
  UINT64_C(0x00000000000019bf), UINT64_C(0x00000001000004b4), UINT64_C(0x00000003002100a6), UINT64_C(0x0000000000686179),
  UINT64_C(0x0000000000706279), UINT64_C(0x000000000000120f), UINT64_C(0x0000000001a06179), UINT64_C(0x000000000000120f),
  UINT64_C(0x0000000000086179), UINT64_C(0x000000000000120f), UINT64_C(0x000000000012722d), UINT64_C(0x0000000000906279),
  UINT64_C(0x00000000000051bf), UINT64_C(0x000000000000210f), UINT64_C(0x0000000000986279), UINT64_C(0x000000000000210f),
  UINT64_C(0x0000000000a06279), UINT64_C(0x000000000000210f), UINT64_C(0x0000000001b86279), UINT64_C(0x000000000000210f),
  UINT64_C(0x0000000000010416), UINT64_C(0x000000000007913d), UINT64_C(0x00000002000002b4), UINT64_C(0x00000000ff902a63),
  UINT64_C(0x00000001000003b4), UINT64_C(0x00000001000002b4), UINT64_C(0x00000000ffa02a63), UINT64_C(0x00000000000019bf),
  UINT64_C(0x00000001000004b4), UINT64_C(0x00000000ff88a161), UINT64_C(0x0000000300a801a6), UINT64_C(0x0000000000a70016),
  UINT64_C(0x0000000000050005), UINT64_C(0x00000000ff88a161), UINT64_C(0x0000000200030126), UINT64_C(0x0000000000a30005),
  UINT64_C(0x00000000ff88a161), UINT64_C(0x0000000300a101a6), UINT64_C(0x0000000000b06179), UINT64_C(0x0000000000b86279),
  UINT64_C(0x000000000000120f), UINT64_C(0x0000000001406179), UINT64_C(0x000000000000120f), UINT64_C(0x0000000000086179),
  UINT64_C(0x000000000000120f), UINT64_C(0x000000000012722d), UINT64_C(0x0000000000d86279), UINT64_C(0x00000000000051bf),
  UINT64_C(0x000000000000210f), UINT64_C(0x0000000000e06279), UINT64_C(0x000000000000210f), UINT64_C(0x0000000000e86279),
  UINT64_C(0x000000000000210f), UINT64_C(0x0000000001586279), UINT64_C(0x000000000000210f), UINT64_C(0x0000000000010416),
  UINT64_C(0x000000000007913d), UINT64_C(0x00000000000002b4), UINT64_C(0x00000000ff902a63), UINT64_C(0x00000002000002b4),
  UINT64_C(0x00000000ffa02a63), UINT64_C(0x00000001000003b4), UINT64_C(0x00000000000019bf), UINT64_C(0x00000001000004b4),
  UINT64_C(0x00000002003700a6), UINT64_C(0x0000000000b06179), UINT64_C(0x0000000000b86279), UINT64_C(0x000000000000120f),
  UINT64_C(0x0000000001706179), UINT64_C(0x000000000000120f), UINT64_C(0x0000000000086179), UINT64_C(0x000000000000120f),
  UINT64_C(0x000000000012722d), UINT64_C(0x0000000000d86279), UINT64_C(0x00000000000051bf), UINT64_C(0x000000000000210f),
  UINT64_C(0x0000000000e06279), UINT64_C(0x000000000000210f), UINT64_C(0x0000000000e86279), UINT64_C(0x000000000000210f),
  UINT64_C(0x0000000001886279), UINT64_C(0x000000000000210f), UINT64_C(0x0000000000010416), UINT64_C(0x000000000007913d),
  UINT64_C(0x00000002000002b4), UINT64_C(0x00000000ffa02a63), UINT64_C(0x00000001000003b4), UINT64_C(0x00000001000002b4),
  UINT64_C(0x00000000ff902a63), UINT64_C(0x00000000000019bf), UINT64_C(0x00000001000004b4), UINT64_C(0x00000002001f0016),
  UINT64_C(0x0000000000b06179), UINT64_C(0x0000000000b86279), UINT64_C(0x000000000000120f), UINT64_C(0x0000000001a06179),
  UINT64_C(0x000000000000120f), UINT64_C(0x0000000000086179), UINT64_C(0x000000000000120f), UINT64_C(0x000000000011722d),
  UINT64_C(0x0000000000d86279), UINT64_C(0x00000000000051bf), UINT64_C(0x000000000000210f), UINT64_C(0x0000000000e06279),
  UINT64_C(0x000000000000210f), UINT64_C(0x0000000000e86279), UINT64_C(0x000000000000210f), UINT64_C(0x0000000001b86279),
  UINT64_C(0x000000000000210f), UINT64_C(0x0000000000010416), UINT64_C(0x000000000006913d), UINT64_C(0x00000002000002b4),
  UINT64_C(0x00000000ffa02a63), UINT64_C(0x00000001000003b4), UINT64_C(0x00000000ff902a63), UINT64_C(0x00000000000019bf),
  UINT64_C(0x00000001000004b4), UINT64_C(0x00000000ff88a161), UINT64_C(0x00000004005001a6), UINT64_C(0x0000000000050005),
  UINT64_C(0x00000000ff88a161), UINT64_C(0x0000000300030126), UINT64_C(0x00000000004c0005), UINT64_C(0x00000000ff88a161),
  UINT64_C(0x00000004004a01a6), UINT64_C(0x0000000000f86179), UINT64_C(0x0000000001006279), UINT64_C(0x000000000000120f),
  UINT64_C(0x0000000001406179), UINT64_C(0x000000000000120f), UINT64_C(0x0000000000086179), UINT64_C(0x000000000000120f),
  UINT64_C(0x000000000012722d), UINT64_C(0x0000000001206279), UINT64_C(0x00000000000051bf), UINT64_C(0x000000000000210f),
  UINT64_C(0x0000000001286279), UINT64_C(0x000000000000210f), UINT64_C(0x0000000001306279), UINT64_C(0x000000000000210f),
  UINT64_C(0x0000000001586279), UINT64_C(0x000000000000210f), UINT64_C(0x0000000000010416), UINT64_C(0x000000000007913d),
  UINT64_C(0x00000000000002b4), UINT64_C(0x00000000ff902a63), UINT64_C(0x00000003000002b4), UINT64_C(0x00000000ffa02a63),
  UINT64_C(0x00000001000003b4), UINT64_C(0x00000000000019bf), UINT64_C(0x00000001000004b4), UINT64_C(0x00000002002f00a6),
  UINT64_C(0x0000000000f86179), UINT64_C(0x0000000001006279), UINT64_C(0x000000000000120f), UINT64_C(0x0000000001706179),
  UINT64_C(0x000000000000120f), UINT64_C(0x0000000000086179), UINT64_C(0x000000000000120f), UINT64_C(0x000000000012722d),
  UINT64_C(0x0000000001206279), UINT64_C(0x00000000000051bf), UINT64_C(0x000000000000210f), UINT64_C(0x0000000001286279),
  UINT64_C(0x000000000000210f), UINT64_C(0x0000000001306279), UINT64_C(0x000000000000210f), UINT64_C(0x0000000001886279),
  UINT64_C(0x000000000000210f), UINT64_C(0x0000000000010416), UINT64_C(0x000000000007913d), UINT64_C(0x00000003000002b4),
  UINT64_C(0x00000000ffa02a63), UINT64_C(0x00000001000003b4), UINT64_C(0x00000001000002b4), UINT64_C(0x00000000ff902a63),
  UINT64_C(0x00000000000019bf), UINT64_C(0x00000001000004b4), UINT64_C(0x0000000200140016), UINT64_C(0x0000000000f86179),
  UINT64_C(0x0000000001006279), UINT64_C(0x000000000000120f), UINT64_C(0x0000000001a06179), UINT64_C(0x000000000000120f),
  UINT64_C(0x0000000000086179), UINT64_C(0x000000000000120f), UINT64_C(0x00000000000c722d), UINT64_C(0x0000000001206179),
  UINT64_C(0x000000000000150f), UINT64_C(0x0000000001286179), UINT64_C(0x000000000000150f), UINT64_C(0x0000000001306179),
  UINT64_C(0x000000000000150f), UINT64_C(0x0000000001b86179), UINT64_C(0x000000000000150f), UINT64_C(0x00000003000001b4),
  UINT64_C(0x00000002000002b4), UINT64_C(0x0000000000050416), UINT64_C(0x00000000000495ad), UINT64_C(0x00000000000095bf),
  UINT64_C(0x00000000ff90a261), UINT64_C(0x00000000ffa0a161), UINT64_C(0x00000000000b0316), UINT64_C(0x00000000ff98a379),
  UINT64_C(0x0000000000a0537b), UINT64_C(0x000000000098837b), UINT64_C(0x00000000ff50a479), UINT64_C(0x000000000090437b),
  UINT64_C(0x00000000003c2363), UINT64_C(0x0000000000381363), UINT64_C(0x00000001000001b7), UINT64_C(0x000000000030137b),
  UINT64_C(0x00000000ff30a179), UINT64_C(0x0000000000c41363), UINT64_C(0x00000000ff68a079), UINT64_C(0x000000000000a1bf),
  UINT64_C(0xffffffb000000107), UINT64_C(0x00000000ff901a7b), UINT64_C(0x00000000000001b7), UINT64_C(0x00000000ff881a7b),
  UINT64_C(0x0000000000100179), UINT64_C(0x00000000000002b7), UINT64_C(0x00000000ff802a7b), UINT64_C(0x0000000000080115),
  UINT64_C(0x0000000000180279), UINT64_C(0x00000000000003b7), UINT64_C(0x00000000ff803a7b), UINT64_C(0x0000000000040215),
  UINT64_C(0x0000000000000379), UINT64_C(0x000000000000132f), UINT64_C(0x000000000000233f), UINT64_C(0x00000000ff803a7b),
  UINT64_C(0x0000000000200179), UINT64_C(0x0000000000060115), UINT64_C(0x0000000000280279), UINT64_C(0x0000000000040215),
  UINT64_C(0x0000000000000379), UINT64_C(0x000000000000132f), UINT64_C(0x000000000000233f), UINT64_C(0x00000000ff883a7b),
  UINT64_C(0x00000000000001bf), UINT64_C(0x00000000000006b7), UINT64_C(0x0000000000101379), UINT64_C(0x0000000000001279),
  UINT64_C(0x0000000000201479), UINT64_C(0x0000000000081579), UINT64_C(0x00000000000009b7), UINT64_C(0x0000000000010515),
  UINT64_C(0x00000000000059bf), UINT64_C(0x000000000000242f), UINT64_C(0x000000000000232f), UINT64_C(0x0000000000010315),
  UINT64_C(0x00000000000036bf), UINT64_C(0x00000000000005b7), UINT64_C(0x00000000000003b7), UINT64_C(0x0000000000010415),
  UINT64_C(0x00000000000043bf), UINT64_C(0x00000000ff583a7b), UINT64_C(0x000000000000292f), UINT64_C(0x0000000000301879),
  UINT64_C(0x0000000000080179), UINT64_C(0x00000000ffa00a7b), UINT64_C(0x00000000000007bf), UINT64_C(0x0000000000107479),
  UINT64_C(0x0000000000007279), UINT64_C(0x00000000ff602a7b), UINT64_C(0x0000000000207279), UINT64_C(0x0000000000087379),
  UINT64_C(0x00000000000313bd), UINT64_C(0x000000000000131f), UINT64_C(0x00000000000035bf), UINT64_C(0x0000000000087379),
  UINT64_C(0x000000000000960f), UINT64_C(0x00000000000009b7), UINT64_C(0x00000000000000b7), UINT64_C(0x00000000ff781a7b),
  UINT64_C(0x00000000000431bd), UINT64_C(0x00000000ff78a079), UINT64_C(0x000000000000301f), UINT64_C(0x00000000ff80a179),
  UINT64_C(0x000000000007102d), UINT64_C(0x00000000ff60a179), UINT64_C(0x000000000000142f), UINT64_C(0x0000000000187379),
  UINT64_C(0x000000000000032f), UINT64_C(0x00000000000234bd), UINT64_C(0x000000000000341f), UINT64_C(0x00000000000049bf),
  UINT64_C(0x00000000ff58a179), UINT64_C(0x000000000000160f), UINT64_C(0x00000000000004b7), UINT64_C(0x00000000000003b7),
  UINT64_C(0x00000000ff88a179), UINT64_C(0x000000000007102d), UINT64_C(0x00000000ff60a179), UINT64_C(0x000000000000122f),
  UINT64_C(0x0000000000287179), UINT64_C(0x000000000000012f), UINT64_C(0x00000000000212bd), UINT64_C(0x000000000000121f),
  UINT64_C(0x00000000000023bf), UINT64_C(0x000000000000682f), UINT64_C(0x00000000ff60a179), UINT64_C(0x000000000000152f),
  UINT64_C(0x000000000000590f), UINT64_C(0x000000000000390f), UINT64_C(0x0000000000487179), UINT64_C(0x00000000ff78a279),
  UINT64_C(0x00000000000212bd), UINT64_C(0x00000000000024bf), UINT64_C(0x000000000000141f), UINT64_C(0x0000000000307179),
  UINT64_C(0x000000000000912f), UINT64_C(0x0000000000387679), UINT64_C(0x000000000000262f), UINT64_C(0x000000000000160f),
  UINT64_C(0x0000000000407179), UINT64_C(0x000000000000412f), UINT64_C(0x000000000000160f), UINT64_C(0x00000000ffa0a779),
  UINT64_C(0x00000000000079bf), UINT64_C(0x00000000000001b7), UINT64_C(0x00000000000186ad), UINT64_C(0x00000000000002b7),
  UINT64_C(0x0000000000087079), UINT64_C(0x00000000000186ad), UINT64_C(0x00000000000086bf), UINT64_C(0x00000000ff782a7b),
  UINT64_C(0x00000000ff80a279), UINT64_C(0x000000000000200f), UINT64_C(0x0000000000109479), UINT64_C(0x0000000000009279),
  UINT64_C(0x00000000ff582a7b), UINT64_C(0x0000000000209379), UINT64_C(0x0000000000089879), UINT64_C(0x00000000000308bd),
  UINT64_C(0x000000000000081f), UINT64_C(0x00000000000081bf), UINT64_C(0x0000000000089879), UINT64_C(0x00000000000005b7),
  UINT64_C(0x00000000000002bf), UINT64_C(0x00000000000000b7), UINT64_C(0x00000000ff602a7b), UINT64_C(0x00000000000482bd),
  UINT64_C(0x00000000ff60a079), UINT64_C(0x000000000000801f), UINT64_C(0x00000000ff80a279), UINT64_C(0x000000000007202d),
  UINT64_C(0x00000000ff58a279), UINT64_C(0x000000000000242f), UINT64_C(0x0000000000189879), UINT64_C(0x000000000000082f),
  UINT64_C(0x00000000000284bd), UINT64_C(0x000000000000841f), UINT64_C(0x00000000000045bf), UINT64_C(0x00000000000004b7),
  UINT64_C(0x00000000000008b7), UINT64_C(0x00000000ff88a279), UINT64_C(0x000000000007202d), UINT64_C(0x00000000ff58a279),
  UINT64_C(0x000000000000232f), UINT64_C(0x0000000000289279), UINT64_C(0x000000000000022f), UINT64_C(0x00000000000223bd),
  UINT64_C(0x000000000000231f), UINT64_C(0x00000000000038bf), UINT64_C(0x00000000ff58a279), UINT64_C(0x000000000000212f),
  UINT64_C(0x000000000000150f), UINT64_C(0x000000000000850f), UINT64_C(0x0000000000489179), UINT64_C(0x00000000ff60a279),
  UINT64_C(0x00000000000212bd), UINT64_C(0x00000000000024bf), UINT64_C(0x000000000000141f), UINT64_C(0x0000000000309179),
  UINT64_C(0x000000000000512f), UINT64_C(0x0000000000389879), UINT64_C(0x000000000000282f), UINT64_C(0x000000000000180f),
  UINT64_C(0x0000000000409179), UINT64_C(0x000000000000412f), UINT64_C(0x000000000000180f), UINT64_C(0x00000000000079bf),
  UINT64_C(0x00000000000168ad), UINT64_C(0x00000000ff78a279), UINT64_C(0x00000000ff602a7b), UINT64_C(0x0000000000087179),
  UINT64_C(0x00000000000168ad), UINT64_C(0x00000000000068bf), UINT64_C(0x00000000ff80a679), UINT64_C(0x000000000000160f),
  UINT64_C(0x00000000000005b7), UINT64_C(0x0000000000109479), UINT64_C(0x0000000000009779), UINT64_C(0x0000000000209179),
  UINT64_C(0x0000000100000607), UINT64_C(0x0000000000089079), UINT64_C(0x00000000000003b7), UINT64_C(0x00000000000360bd),
  UINT64_C(0x000000000000601f), UINT64_C(0x00000000000003bf), UINT64_C(0x0000000000089079), UINT64_C(0x00000000000506bd),
  UINT64_C(0x00000000000065bf), UINT64_C(0x000000000000051f), UINT64_C(0x00000000000000b7), UINT64_C(0x00000000ff80a279),
  UINT64_C(0x000000000007252d), UINT64_C(0x000000000000742f), UINT64_C(0x0000000000189279), UINT64_C(0x000000000000522f),
  UINT64_C(0x00000000000000b7), UINT64_C(0x00000000000224bd), UINT64_C(0x000000000000241f), UINT64_C(0x00000000000040bf),
  UINT64_C(0x00000000ff786a7b), UINT64_C(0x00000000000076bf), UINT64_C(0x00000000000004b7), UINT64_C(0x00000000000002b7),
  UINT64_C(0x00000000ff88a779), UINT64_C(0x000000000006752d), UINT64_C(0x000000000000612f), UINT64_C(0x0000000000289779),
  UINT64_C(0x000000000000572f), UINT64_C(0x00000000000271bd), UINT64_C(0x000000000000711f), UINT64_C(0x00000000000012bf),
  UINT64_C(0x000000000000632f), UINT64_C(0x000000000000300f), UINT64_C(0x000000000000200f), UINT64_C(0x0000000000489179),
  UINT64_C(0x00000000ff78a679), UINT64_C(0x00000000000216bd), UINT64_C(0x00000000000064bf), UINT64_C(0x000000000000141f),
  UINT64_C(0x0000000000309179), UINT64_C(0x000000000000012f), UINT64_C(0x0000000000389079), UINT64_C(0x000000000000602f),
  UINT64_C(0x000000000000100f), UINT64_C(0x0000000000409179), UINT64_C(0x000000000000412f), UINT64_C(0x000000000000100f),
  UINT64_C(0x00000000ffa0a379), UINT64_C(0x00000000000180ad), UINT64_C(0x00000000ff60a679), UINT64_C(0x00000000000180ad),
  UINT64_C(0x00000000000080bf), UINT64_C(0x0000000a000002b4), UINT64_C(0x0000000000203179), UINT64_C(0x0000000000830115),
  UINT64_C(0x0000000000083779), UINT64_C(0x00000000000039bf), UINT64_C(0x00000000ff88a179), UINT64_C(0x000000000000170f),
  UINT64_C(0x00000000000005b7), UINT64_C(0x0000000000109479), UINT64_C(0x0000000000009179), UINT64_C(0x00000000ff781a7b),
  UINT64_C(0x0000000000209179), UINT64_C(0x0000000000089879), UINT64_C(0x00000000000003b7), UINT64_C(0x00000000000378bd),
  UINT64_C(0x000000000000781f), UINT64_C(0x00000000000083bf), UINT64_C(0x0000000000089879), UINT64_C(0x00000000000587bd),
  UINT64_C(0x00000000000075bf), UINT64_C(0x000000000000851f), UINT64_C(0x00000000000008b7), UINT64_C(0x00000000ff80a279),
  UINT64_C(0x000000000008252d), UINT64_C(0x00000000ff78a279), UINT64_C(0x000000000000242f), UINT64_C(0x0000000000189279),
  UINT64_C(0x000000000000522f), UINT64_C(0x00000000000008b7), UINT64_C(0x00000000000224bd), UINT64_C(0x000000000000241f),
  UINT64_C(0x00000000000048bf), UINT64_C(0x00000000ff607a7b), UINT64_C(0x00000000000004b7), UINT64_C(0x00000000000002b7),
  UINT64_C(0x00000000ff88a779), UINT64_C(0x000000000008752d), UINT64_C(0x00000000ff78a279), UINT64_C(0x000000000000212f),
  UINT64_C(0x0000000000289779), UINT64_C(0x000000000000572f), UINT64_C(0x00000000000002b7), UINT64_C(0x00000000000271bd),
  UINT64_C(0x000000000000711f), UINT64_C(0x00000000000012bf), UINT64_C(0x00000000ff78a179), UINT64_C(0x000000000000132f),
  UINT64_C(0x000000000000380f), UINT64_C(0x000000000000280f), UINT64_C(0x0000000000489179), UINT64_C(0x00000000ff60a279),
  UINT64_C(0x00000000000212bd), UINT64_C(0x00000000000024bf), UINT64_C(0x000000000000141f), UINT64_C(0x0000000000309179),
  UINT64_C(0x000000000000812f), UINT64_C(0x0000000000389879), UINT64_C(0x000000000000282f), UINT64_C(0x000000000000180f),
  UINT64_C(0x0000000000409179), UINT64_C(0x000000000000412f), UINT64_C(0x000000000000180f), UINT64_C(0x00000000ffa0a179),
  UINT64_C(0x00000000000019bf), UINT64_C(0x00000000000108ad), UINT64_C(0x00000000000062bf), UINT64_C(0x0000000000081179),
  UINT64_C(0x00000000000108ad), UINT64_C(0x00000000000008bf), UINT64_C(0x00000000ff88a579), UINT64_C(0x000000000000150f),
  UINT64_C(0x00000000000006b7), UINT64_C(0x0000000000109479), UINT64_C(0x0000000000009779), UINT64_C(0x0000000000209179),
  UINT64_C(0x00000000ff581a7b), UINT64_C(0x0000000100000507), UINT64_C(0x0000000000089079), UINT64_C(0x00000000000003b7),
  UINT64_C(0x00000000000350bd), UINT64_C(0x000000000000501f), UINT64_C(0x00000000000003bf), UINT64_C(0x0000000000089079),
  UINT64_C(0x00000000ff602a7b), UINT64_C(0x00000000ff785a7b), UINT64_C(0x00000000000505bd), UINT64_C(0x00000000ff78a679),
  UINT64_C(0x000000000000061f), UINT64_C(0x00000000000000b7), UINT64_C(0x00000000ff80a279), UINT64_C(0x000000000007262d),
  UINT64_C(0x000000000000742f), UINT64_C(0x0000000000189279), UINT64_C(0x000000000000622f), UINT64_C(0x00000000000000b7),
  UINT64_C(0x00000000000224bd), UINT64_C(0x000000000000241f), UINT64_C(0x00000000000040bf), UINT64_C(0x00000000000071bf),
  UINT64_C(0x00000000000004b7), UINT64_C(0x00000000000002b7), UINT64_C(0x00000000ff88a779), UINT64_C(0x000000000008762d),
  UINT64_C(0x00000000ff58a579), UINT64_C(0x000000000000152f), UINT64_C(0x0000000000289779), UINT64_C(0x000000000000672f),
  UINT64_C(0x00000000ff585a7b), UINT64_C(0x00000000000275bd), UINT64_C(0x00000000ff58a279), UINT64_C(0x000000000000721f),
  UINT64_C(0x000000000000132f), UINT64_C(0x000000000000300f), UINT64_C(0x000000000000200f), UINT64_C(0x0000000000489179),
  UINT64_C(0x00000000ff78a679), UINT64_C(0x00000000000216bd), UINT64_C(0x00000000000064bf), UINT64_C(0x000000000000141f),
  UINT64_C(0x0000000000309179), UINT64_C(0x000000000000012f), UINT64_C(0x0000000000389079), UINT64_C(0x000000000000602f),
  UINT64_C(0x000000000000100f), UINT64_C(0x0000000000409179), UINT64_C(0x000000000000412f), UINT64_C(0x000000000000100f),
  UINT64_C(0x00000000ffa0a379), UINT64_C(0x00000000ff60a179), UINT64_C(0x00000000000180ad), UINT64_C(0x00000000000016bf),
  UINT64_C(0x00000000000180ad), UINT64_C(0x00000000000080bf), UINT64_C(0x0000000c000002b4), UINT64_C(0x00000000fed82a63),
  UINT64_C(0x0000000000483179), UINT64_C(0x00000000000007b7), UINT64_C(0x0000000000103479), UINT64_C(0x0000000000003279),
  UINT64_C(0x00000000ff782a7b), UINT64_C(0x0000000000203279), UINT64_C(0x0000000000083879), UINT64_C(0x00000000000005b7),
  UINT64_C(0x00000000000318bd), UINT64_C(0x000000000000181f), UINT64_C(0x00000000000085bf), UINT64_C(0x0000000000083879),
  UINT64_C(0x00000000ff501a7b), UINT64_C(0x00000000000581bd), UINT64_C(0x00000000ff50a779), UINT64_C(0x000000000000871f),
  UINT64_C(0x00000000000008b7), UINT64_C(0x00000000ff80a179), UINT64_C(0x000000000008172d), UINT64_C(0x00000000ff78a179),
  UINT64_C(0x000000000000142f), UINT64_C(0x0000000000183979), UINT64_C(0x000000000000792f), UINT64_C(0x00000000000008b7),
  UINT64_C(0x00000000000294bd), UINT64_C(0x000000000000941f), UINT64_C(0x00000000000048bf), UINT64_C(0x00000000000004b7),
  UINT64_C(0x00000000000009b7), UINT64_C(0x00000000ff88a179), UINT64_C(0x000000000007172d), UINT64_C(0x00000000ff78a179),
  UINT64_C(0x000000000000122f), UINT64_C(0x0000000000283179), UINT64_C(0x000000000000712f), UINT64_C(0x00000000000212bd),
  UINT64_C(0x000000000000121f), UINT64_C(0x00000000000029bf), UINT64_C(0x00000000ff78a179), UINT64_C(0x000000000000152f),
  UINT64_C(0x000000000000580f), UINT64_C(0x000000000000980f), UINT64_C(0x0000000000483179), UINT64_C(0x00000000ff50a779),
  UINT64_C(0x00000000000217bd), UINT64_C(0x00000000000074bf), UINT64_C(0x000000000000141f), UINT64_C(0x0000000000303179),
  UINT64_C(0x000000000000812f), UINT64_C(0x0000000000383279), UINT64_C(0x000000000000722f), UINT64_C(0x000000000000120f),
  UINT64_C(0x0000000000403179), UINT64_C(0x000000000000412f), UINT64_C(0x000000000000120f), UINT64_C(0x00000000000102ad),
  UINT64_C(0x00000000000067bf), UINT64_C(0x00000000000102ad), UINT64_C(0x00000000000002bf), UINT64_C(0x00000000fe302a7b),
  UINT64_C(0x00000000ffa0a379), UINT64_C(0x0000000000603279), UINT64_C(0x0000000000503179), UINT64_C(0x000000000000211f),
  UINT64_C(0x0000000000e83679), UINT64_C(0x000000000001613d), UINT64_C(0x00000000000016bf), UINT64_C(0x00000000ffa0a279),
  UINT64_C(0x0000000000f82579), UINT64_C(0x000000000001513d), UINT64_C(0x00000000000015bf), UINT64_C(0x00000000ffa0a279),
  UINT64_C(0x0000000001102079), UINT64_C(0x000000000001013d), UINT64_C(0x00000000000010bf), UINT64_C(0x00000000ff507a7b),
  UINT64_C(0x00000000ffa0a279), UINT64_C(0x0000000001202379), UINT64_C(0x00000000ff883a7b), UINT64_C(0x000000000001313d),
  UINT64_C(0x00000000ff881a7b), UINT64_C(0x0000000000e02379), UINT64_C(0x0000000000e82479), UINT64_C(0x00000000000048bf),
  UINT64_C(0x000000000000382f), UINT64_C(0x0000000000d82779), UINT64_C(0x000000000000780f), UINT64_C(0x0000000000f02179),
  UINT64_C(0x0000000000f82279), UINT64_C(0x00000000000029bf), UINT64_C(0x000000000000192f), UINT64_C(0x000000000000980f),
  UINT64_C(0x00000000ff90a979), UINT64_C(0x000000000000897b), UINT64_C(0x00000000000009b7), UINT64_C(0x00000000000008b7),
  UINT64_C(0x00000000000264bd), UINT64_C(0x000000000000641f), UINT64_C(0x00000000000048bf), UINT64_C(0x000000000000382f),
  UINT64_C(0x000000000000780f), UINT64_C(0x00000000000262bd), UINT64_C(0x000000000000621f), UINT64_C(0x00000000000029bf),
  UINT64_C(0x00000000ff806a7b), UINT64_C(0x000000000000192f), UINT64_C(0x000000000000980f), UINT64_C(0x00000000ff90a179),
  UINT64_C(0x000000000008817b), UINT64_C(0x00000000000002b7), UINT64_C(0x00000000ffa0a679), UINT64_C(0x0000000000f86379),
  UINT64_C(0x0000000000f06179), UINT64_C(0x0000000000e06879), UINT64_C(0x0000000000d86479), UINT64_C(0x0000000000e86979),
  UINT64_C(0x00000000000007b7), UINT64_C(0x00000000000259bd), UINT64_C(0x000000000000591f), UINT64_C(0x00000000000097bf),
  UINT64_C(0x000000000000872f), UINT64_C(0x000000000000470f), UINT64_C(0x00000000000253bd), UINT64_C(0x000000000000531f),
  UINT64_C(0x00000000000032bf), UINT64_C(0x000000000000122f), UINT64_C(0x000000000000270f), UINT64_C(0x00000000ff90a679),
  UINT64_C(0x000000000010767b), UINT64_C(0x00000000ffa0a279), UINT64_C(0x0000000001082379), UINT64_C(0x0000000001102479),
  UINT64_C(0x00000000000048bf), UINT64_C(0x000000000000382f), UINT64_C(0x0000000001002779), UINT64_C(0x000000000000780f),
  UINT64_C(0x0000000001182179), UINT64_C(0x0000000001202279), UINT64_C(0x00000000000029bf), UINT64_C(0x000000000000192f),
  UINT64_C(0x000000000000980f), UINT64_C(0x000000000018867b), UINT64_C(0x00000000000009b7), UINT64_C(0x00000000000008b7),
  UINT64_C(0x00000000000204bd), UINT64_C(0x000000000000041f), UINT64_C(0x00000000000048bf), UINT64_C(0x000000000000382f),
  UINT64_C(0x000000000000780f), UINT64_C(0x00000000000202bd), UINT64_C(0x000000000000021f), UINT64_C(0x00000000000029bf),
  UINT64_C(0x000000000000192f), UINT64_C(0x000000000000980f), UINT64_C(0x00000000ff90a179), UINT64_C(0x000000000020817b),
  UINT64_C(0x00000000000002b7), UINT64_C(0x00000000ffa0a679), UINT64_C(0x0000000001206379), UINT64_C(0x0000000001186179),
  UINT64_C(0x0000000001086879), UINT64_C(0x0000000001006479), UINT64_C(0x0000000001106979), UINT64_C(0x00000000000007b7),
  UINT64_C(0x00000000ff88a679), UINT64_C(0x00000000000269bd), UINT64_C(0x000000000000691f), UINT64_C(0x00000000000097bf),
  UINT64_C(0x000000000000872f), UINT64_C(0x000000000000470f), UINT64_C(0x00000000ff80a479), UINT64_C(0x00000000000263bd),
  UINT64_C(0x000000000000631f), UINT64_C(0x00000000000032bf), UINT64_C(0x00000000ff90a379), UINT64_C(0x000000000048637b),
  UINT64_C(0x000000000040037b), UINT64_C(0x000000000038537b), UINT64_C(0x000000000030437b), UINT64_C(0x000000000000122f),
  UINT64_C(0x000000000000270f), UINT64_C(0x000000000028737b), UINT64_C(0x00000000ffa0a079), UINT64_C(0x0000000000680279),
  UINT64_C(0x0000000001c00179), UINT64_C(0x00000000ff481a7b), UINT64_C(0x0000000000b00179), UINT64_C(0x00000000feb02a7b),
  UINT64_C(0x000000000000120f), UINT64_C(0x0000000000580179), UINT64_C(0x000000000000211f), UINT64_C(0x0000000000c80979),
  UINT64_C(0x0000000000b80279), UINT64_C(0x00000000feb81a7b), UINT64_C(0x000000000000211f), UINT64_C(0x0000000000d00779),
  UINT64_C(0x000000000001713d), UINT64_C(0x00000000000017bf), UINT64_C(0x00000190000001b7), UINT64_C(0x0000000001b80279),
  UINT64_C(0x0000000001800379), UINT64_C(0x000000000005233d), UINT64_C(0x0000000001880479), UINT64_C(0x000000000000340f),
  UINT64_C(0x00000198000001b7), UINT64_C(0x00000000000008b7), UINT64_C(0x00000000000324ad), UINT64_C(0x00000000000002bf),
  UINT64_C(0x000000000000120f), UINT64_C(0x0000000000002879), UINT64_C(0x00000000ff90a579), UINT64_C(0x00000000000096bf),
  UINT64_C(0x0000000000680179), UINT64_C(0x0000000001c00479), UINT64_C(0x000000000000141f), UINT64_C(0x00000000000062bf),
  UINT64_C(0x000000000000120f), UINT64_C(0x0000000000b00179), UINT64_C(0x000000000000120f), UINT64_C(0x0000000000580179),
  UINT64_C(0x000000000000211f), UINT64_C(0x0000000000c00379), UINT64_C(0x000000000001313d), UINT64_C(0x00000000000013bf),
  UINT64_C(0x00000000000001b7), UINT64_C(0x00000000000264bd), UINT64_C(0x00000000000041bf), UINT64_C(0x000000000000611f),
  UINT64_C(0x0000000001900279), UINT64_C(0x000000000001213d), UINT64_C(0x00000000000012bf), UINT64_C(0x00000000000081bf),
  UINT64_C(0x00000000000182bd), UINT64_C(0x00000000000021bf), UINT64_C(0x0000000000b80279), UINT64_C(0x00000000000121bd),
  UINT64_C(0x00000000000012bf), UINT64_C(0x000000000001323d), UINT64_C(0x00000000000023bf), UINT64_C(0x00000000000001b7),
  UINT64_C(0x00000000ff601a7b), UINT64_C(0x0000000001800179), UINT64_C(0x00000000fe981a7b), UINT64_C(0x0000000001900179),
  UINT64_C(0x00000000000002b7), UINT64_C(0x00000000ff582a7b), UINT64_C(0x00000000000231bd), UINT64_C(0x000000000000311f),
  UINT64_C(0x00000000ff581a7b), UINT64_C(0x0000000001880179), UINT64_C(0x00000000fe781a7b), UINT64_C(0x0000000001980179),
  UINT64_C(0x00000000000231bd), UINT64_C(0x000000000000311f), UINT64_C(0x00000000ff601a7b), UINT64_C(0x000000000000630f),
  UINT64_C(0x00000000000001b7), UINT64_C(0x00000000ff181a7b), UINT64_C(0x0000000001b80179), UINT64_C(0x00000000fe701a7b),
  UINT64_C(0x00000000000001b7), UINT64_C(0x00000000ff201a7b), UINT64_C(0x00000000000243bd), UINT64_C(0x000000000000431f),
  UINT64_C(0x00000000ff203a7b), UINT64_C(0x0000000001a00179), UINT64_C(0x00000000fe901a7b), UINT64_C(0x0000000000580179),
  UINT64_C(0x00000000000261bd), UINT64_C(0x000000000000611f), UINT64_C(0x00000000ff181a7b), UINT64_C(0x00000000000003b7),
  UINT64_C(0x0000000001a80179), UINT64_C(0x00000000fea01a7b), UINT64_C(0x0000000001b00179), UINT64_C(0x00000000000261bd),
  UINT64_C(0x000000000000611f), UINT64_C(0x00000000000012bf), UINT64_C(0x00000000ff302a7b), UINT64_C(0x00000000ff808a7b),
  UINT64_C(0x00000000ff887a7b), UINT64_C(0x0000000000a00179), UINT64_C(0x00000000fe801a7b), UINT64_C(0x0000000000900179),
  UINT64_C(0x00000000fe881a7b), UINT64_C(0x0000000000880179), UINT64_C(0x00000000fec01a7b), UINT64_C(0x0000000000980179),
  UINT64_C(0x00000000ff101a7b), UINT64_C(0x0000000001500279), UINT64_C(0x00000000000326bd), UINT64_C(0x00000000000063bf),
  UINT64_C(0x000000000000231f), UINT64_C(0x0000000001500279), UINT64_C(0x00000000ff083a7b), UINT64_C(0x0000000000700179),
  UINT64_C(0x00000000ff401a7b), UINT64_C(0x00000000000004b7), UINT64_C(0x0000000001380879), UINT64_C(0x0000000001280779),
  UINT64_C(0x0000000001580379), UINT64_C(0x0000000001680179), UINT64_C(0x00000000ff281a7b), UINT64_C(0x0000000000600179),
  UINT64_C(0x00000000ff381a7b), UINT64_C(0x0000000001300179), UINT64_C(0x000000000000612f), UINT64_C(0x00000000000226bd),
  UINT64_C(0x00000000000064bf), UINT64_C(0x000000000000241f), UINT64_C(0x000000000000842f), UINT64_C(0x000000000000710f),
  UINT64_C(0x000000000000410f), UINT64_C(0x000000000000312f), UINT64_C(0x0000000000105279), UINT64_C(0x00000000000013bf),
  UINT64_C(0x000000000000232f), UINT64_C(0x0000000000385279), UINT64_C(0x00000000ff28a779), UINT64_C(0x000000000000722f),
  UINT64_C(0x000000000000320f), UINT64_C(0x0000000000005379), UINT64_C(0x00000000000014bf), UINT64_C(0x000000000000342f),
  UINT64_C(0x0000000000085379), UINT64_C(0x000000000000312f), UINT64_C(0x0000000000305379), UINT64_C(0x000000000000732f),
  UINT64_C(0x000000000000310f), UINT64_C(0x000000000001123d), UINT64_C(0x00000000000021bf), UINT64_C(0x000000000001413d),
  UINT64_C(0x00000000000014bf), UINT64_C(0x00000000fec84a7b), UINT64_C(0x00000000000003b7), UINT64_C(0x0000000001480779),
  UINT64_C(0x0000000001280479), UINT64_C(0x0000000001600279), UINT64_C(0x0000000001400179), UINT64_C(0x000000000000612f),
  UINT64_C(0x0000000001500079), UINT64_C(0x00000000000206bd), UINT64_C(0x00000000000063bf), UINT64_C(0x000000000000031f),
  UINT64_C(0x00000000ff789a7b), UINT64_C(0x000000000000732f), UINT64_C(0x000000000000410f), UINT64_C(0x000000000000310f),
  UINT64_C(0x000000000000212f), UINT64_C(0x0000000000285279), UINT64_C(0x00000000000013bf), UINT64_C(0x000000000000232f),
  UINT64_C(0x0000000000485279), UINT64_C(0x00000000ff28a079), UINT64_C(0x000000000000022f), UINT64_C(0x000000000000320f),
  UINT64_C(0x0000000000185379), UINT64_C(0x00000000000014bf), UINT64_C(0x000000000000342f), UINT64_C(0x0000000000205379),
  UINT64_C(0x000000000000312f), UINT64_C(0x0000000000405379), UINT64_C(0x000000000000032f), UINT64_C(0x000000000000310f),
  UINT64_C(0x000000000001123d), UINT64_C(0x00000000000021bf), UINT64_C(0x00000000ffa0a979), UINT64_C(0x00000000ff60a079),
  UINT64_C(0x000000000001413d), UINT64_C(0x00000000000014bf), UINT64_C(0x00000000fea84a7b), UINT64_C(0x00000000ff90a179),
  UINT64_C(0x00000000fee01a7b), UINT64_C(0x00000000ff88a879), UINT64_C(0x0000000000689179), UINT64_C(0x0000000001c09479),
  UINT64_C(0x000000000000141f), UINT64_C(0x00000000000082bf), UINT64_C(0x000000000000120f), UINT64_C(0x0000000000b09179),
  UINT64_C(0x000000000000120f), UINT64_C(0x0000000000589179), UINT64_C(0x000000000000211f), UINT64_C(0x0000000000c09379),
  UINT64_C(0x000000000001313d), UINT64_C(0x00000000000013bf), UINT64_C(0x00000000000001b7), UINT64_C(0x00000000000284bd),
  UINT64_C(0x00000000000041bf), UINT64_C(0x000000000000811f), UINT64_C(0x0000000001909279), UINT64_C(0x000000000001213d),
  UINT64_C(0x00000000000012bf), UINT64_C(0x00000000ff80a579), UINT64_C(0x00000000000051bf), UINT64_C(0x00000000000152bd),
  UINT64_C(0x00000000000021bf), UINT64_C(0x0000000000b89279), UINT64_C(0x00000000000121bd), UINT64_C(0x00000000000012bf),
  UINT64_C(0x000000000001323d), UINT64_C(0x00000000000023bf), UINT64_C(0x00000000000002b7), UINT64_C(0x0000000001809179),
  UINT64_C(0x00000000fe681a7b), UINT64_C(0x0000000001909179), UINT64_C(0x00000000000005b7), UINT64_C(0x00000000000231bd),
  UINT64_C(0x000000000000311f), UINT64_C(0x00000000000015bf), UINT64_C(0x0000000001889179), UINT64_C(0x00000000fe601a7b),
  UINT64_C(0x0000000001989179), UINT64_C(0x00000000000231bd), UINT64_C(0x000000000000311f), UINT64_C(0x00000000000012bf),
  UINT64_C(0x000000000000830f), UINT64_C(0x00000000000007b7), UINT64_C(0x0000000001b89179), UINT64_C(0x00000000fe581a7b),
  UINT64_C(0x00000000000001b7), UINT64_C(0x00000000fed01a7b), UINT64_C(0x00000000000243bd), UINT64_C(0x000000000000431f),
  UINT64_C(0x00000000fed03a7b), UINT64_C(0x00000000ff58a379), UINT64_C(0x00000000fe98a179), UINT64_C(0x000000000000132f),
  UINT64_C(0x00000000fe78a179), UINT64_C(0x000000000000102f), UINT64_C(0x0000000001a09179), UINT64_C(0x00000000fe501a7b),
  UINT64_C(0x0000000000589179), UINT64_C(0x00000000000281bd), UINT64_C(0x000000000000811f), UINT64_C(0x00000000000017bf),
  UINT64_C(0x00000000fe787a7b), UINT64_C(0x00000000fe985a7b), UINT64_C(0x00000000ff20a479), UINT64_C(0x00000000fe70a179),
  UINT64_C(0x000000000000142f), UINT64_C(0x000000000000300f), UINT64_C(0x00000000000001b7), UINT64_C(0x00000000ff601a7b),
  UINT64_C(0x0000000001a89179), UINT64_C(0x00000000fe701a7b), UINT64_C(0x0000000001b09179), UINT64_C(0x00000000000005b7),
  UINT64_C(0x00000000ff08a379), UINT64_C(0x00000000000281bd), UINT64_C(0x000000000000811f), UINT64_C(0x00000000000015bf),
  UINT64_C(0x00000000ff205a7b), UINT64_C(0x00000000ff582a7b), UINT64_C(0x00000000ff10a779), UINT64_C(0x000000000000672f),
  UINT64_C(0x00000000ff18a179), UINT64_C(0x00000000fe90a279), UINT64_C(0x000000000000212f), UINT64_C(0x000000000000400f),
  UINT64_C(0x0000000000a09279), UINT64_C(0x00000000fe382a7b), UINT64_C(0x0000000000909279), UINT64_C(0x00000000fe402a7b),
  UINT64_C(0x0000000000889279), UINT64_C(0x00000000fe902a7b), UINT64_C(0x0000000000989579), UINT64_C(0x0000000001509279),
  UINT64_C(0x00000000000428bd), UINT64_C(0x00000000000084bf), UINT64_C(0x000000000000241f), UINT64_C(0x00000000ff604a7b),
  UINT64_C(0x0000000001509279), UINT64_C(0x00000000fe485a7b), UINT64_C(0x00000000fe80a479), UINT64_C(0x000000000000432f),
  UINT64_C(0x00000000fe88a479), UINT64_C(0x000000000000470f), UINT64_C(0x00000000ff30a479), UINT64_C(0x00000000fea0a579),
  UINT64_C(0x000000000000542f), UINT64_C(0x00000000ff304a7b), UINT64_C(0x000000000000100f), UINT64_C(0x0000000000709179),
  UINT64_C(0x00000000ff181a7b), UINT64_C(0x00000000000004b7), UINT64_C(0x0000000001389579), UINT64_C(0x0000000001289179),
  UINT64_C(0x00000000fea01a7b), UINT64_C(0x0000000001589679), UINT64_C(0x0000000001689179), UINT64_C(0x00000000ff081a7b),
  UINT64_C(0x0000000000609179), UINT64_C(0x00000000ff101a7b), UINT64_C(0x0000000001309179), UINT64_C(0x000000000000812f),
  UINT64_C(0x00000000000228bd), UINT64_C(0x00000000000084bf), UINT64_C(0x000000000000241f), UINT64_C(0x000000000000370f),
  UINT64_C(0x00000000ff40a279), UINT64_C(0x00000000fec0a379), UINT64_C(0x000000000000322f), UINT64_C(0x00000000ff402a7b),
  UINT64_C(0x00000000ff38a279), UINT64_C(0x00000000ff28a379), UINT64_C(0x000000000000322f), UINT64_C(0x00000000ff382a7b),
  UINT64_C(0x00000000ff30a279), UINT64_C(0x000000000000200f), UINT64_C(0x000000000000542f), UINT64_C(0x00000000fea0a279),
  UINT64_C(0x000000000000210f), UINT64_C(0x000000000000410f), UINT64_C(0x000000000000612f), UINT64_C(0x00000000fee0a479),
  UINT64_C(0x0000000000104279), UINT64_C(0x00000000000013bf), UINT64_C(0x000000000000232f), UINT64_C(0x0000000000384279),
  UINT64_C(0x00000000ff08a579), UINT64_C(0x000000000000522f), UINT64_C(0x000000000000320f), UINT64_C(0x0000000000004379),
  UINT64_C(0x00000000000016bf), UINT64_C(0x000000000000362f), UINT64_C(0x00000000ff306a7b), UINT64_C(0x0000000000084379),
  UINT64_C(0x000000000000312f), UINT64_C(0x0000000000304379), UINT64_C(0x000000000000532f), UINT64_C(0x000000000000310f),
  UINT64_C(0x000000000001123d), UINT64_C(0x00000000000021bf), UINT64_C(0x00000000ff40a279), UINT64_C(0x000000000000722f),
  UINT64_C(0x00000000ff38a379), UINT64_C(0x000000000000300f), UINT64_C(0x00000000fe48a679), UINT64_C(0x000000000000862f),
  UINT64_C(0x00000000ff30a379), UINT64_C(0x000000000001313d), UINT64_C(0x00000000ff301a7b), UINT64_C(0x000000000000200f),
  UINT64_C(0x00000000000004bf), UINT64_C(0x00000000ff60a179), UINT64_C(0x00000000fe38a279), UINT64_C(0x000000000000212f),
  UINT64_C(0x00000000ff601a7b), UINT64_C(0x00000000fe40a179), UINT64_C(0x000000000000160f), UINT64_C(0x00000000000000b7),
  UINT64_C(0x0000000001489579), UINT64_C(0x0000000001289379), UINT64_C(0x0000000001609279), UINT64_C(0x0000000001409179),
  UINT64_C(0x000000000000812f), UINT64_C(0x0000000001509979), UINT64_C(0x00000000000298bd), UINT64_C(0x000000000000981f),
  UINT64_C(0x00000000000080bf), UINT64_C(0x00000000fec8a779), UINT64_C(0x000000000000740f), UINT64_C(0x00000000ff60a779),
  UINT64_C(0x000000000000760f), UINT64_C(0x00000000ff18a779), UINT64_C(0x00000000fe90a879), UINT64_C(0x000000000000872f),
  UINT64_C(0x00000000ff187a7b), UINT64_C(0x000000000000502f), UINT64_C(0x000000000000310f), UINT64_C(0x000000000000010f),
  UINT64_C(0x000000000000212f), UINT64_C(0x00000000fee0a079), UINT64_C(0x0000000000280279), UINT64_C(0x00000000000015bf),
  UINT64_C(0x000000000000252f), UINT64_C(0x0000000000480379), UINT64_C(0x00000000ff08a779), UINT64_C(0x000000000000732f),
  UINT64_C(0x000000000000530f), UINT64_C(0x0000000000180579), UINT64_C(0x00000000000012bf), UINT64_C(0x000000000000522f),
  UINT64_C(0x0000000000200579), UINT64_C(0x000000000000512f), UINT64_C(0x0000000000400579), UINT64_C(0x000000000000752f),
  UINT64_C(0x000000000000510f), UINT64_C(0x000000000001133d), UINT64_C(0x00000000000031bf), UINT64_C(0x00000000fea8a379),
  UINT64_C(0x000000000000340f), UINT64_C(0x00000000fe98a079), UINT64_C(0x00000000fe68a379), UINT64_C(0x000000000000302f),
  UINT64_C(0x00000000ff58a579), UINT64_C(0x00000000fe60a379), UINT64_C(0x000000000000352f), UINT64_C(0x00000000fed0a879),
  UINT64_C(0x00000000fe58a379), UINT64_C(0x000000000000382f), UINT64_C(0x00000000fe78a779), UINT64_C(0x00000000fe50a379),
  UINT64_C(0x000000000000372f), UINT64_C(0x00000000ff20a379), UINT64_C(0x00000000fe70a979), UINT64_C(0x000000000000932f),
  UINT64_C(0x00000000ff203a7b), UINT64_C(0x00000000ff18a379), UINT64_C(0x000000000000632f), UINT64_C(0x00000000000036bf),
  UINT64_C(0x00000000ff10a379), UINT64_C(0x00000000ff08a979), UINT64_C(0x000000000000932f), UINT64_C(0x00000000ff103a7b),
  UINT64_C(0x00000000ffa0a979), UINT64_C(0x00000000ff88a379), UINT64_C(0x000000000001213d), UINT64_C(0x00000000000012bf),
  UINT64_C(0x000000000000050f), UINT64_C(0x000000000000850f), UINT64_C(0x000000000000750f), UINT64_C(0x00000000ff20a179),
  UINT64_C(0x000000000000150f), UINT64_C(0x00000000ff10a179), UINT64_C(0x000000000000150f), UINT64_C(0x000000000000650f),
  UINT64_C(0x00000000ff30a179), UINT64_C(0x000000000000150f), UINT64_C(0x000000000000250f), UINT64_C(0x00000000000031bf),
  UINT64_C(0x00000000000145ad), UINT64_C(0x00000000ff78a179), UINT64_C(0x00000000fe801a7b), UINT64_C(0x00000000000145ad),
  UINT64_C(0x00000000000045bf), UINT64_C(0x0000000001509279), UINT64_C(0x00000000ff78a479), UINT64_C(0x00000000000041bf),
  UINT64_C(0x00000000000142bd), UINT64_C(0x00000000000021bf), UINT64_C(0x00000000000038bf), UINT64_C(0x000000000001313d),
  UINT64_C(0x00000000000018bf), UINT64_C(0x00000000ff90a179), UINT64_C(0x00000000ff181a7b), UINT64_C(0x00000000fee08a7b),
  UINT64_C(0x0000000000689179), UINT64_C(0x0000000001c09479), UINT64_C(0x000000000000141f), UINT64_C(0x00000000000082bf),
  UINT64_C(0x000000000000120f), UINT64_C(0x0000000000b09179), UINT64_C(0x000000000000120f), UINT64_C(0x0000000000589179),
  UINT64_C(0x000000000000211f), UINT64_C(0x0000000000c09379), UINT64_C(0x000000000001313d), UINT64_C(0x00000000000013bf),
  UINT64_C(0x00000000000001b7), UINT64_C(0x00000000000284bd), UINT64_C(0x00000000000041bf), UINT64_C(0x000000000000811f),
  UINT64_C(0x00000000ff585a7b), UINT64_C(0x0000000001909279), UINT64_C(0x000000000001213d), UINT64_C(0x00000000000012bf),
  UINT64_C(0x00000000ff80a579), UINT64_C(0x00000000000051bf), UINT64_C(0x00000000000152bd), UINT64_C(0x00000000000021bf),
  UINT64_C(0x0000000000b89279), UINT64_C(0x00000000000121bd), UINT64_C(0x00000000000012bf), UINT64_C(0x000000000001323d),
  UINT64_C(0x00000000000023bf), UINT64_C(0x00000000000002b7), UINT64_C(0x0000000001809179), UINT64_C(0x00000000fed01a7b),
  UINT64_C(0x0000000001909179), UINT64_C(0x00000000000005b7), UINT64_C(0x00000000ff105a7b), UINT64_C(0x00000000000231bd),
  UINT64_C(0x000000000000311f), UINT64_C(0x00000000ff101a7b), UINT64_C(0x0000000001889179), UINT64_C(0x00000000fec81a7b),
  UINT64_C(0x0000000001989179), UINT64_C(0x00000000000231bd), UINT64_C(0x000000000000311f), UINT64_C(0x00000000000012bf),
  UINT64_C(0x000000000000830f), UINT64_C(0x00000000000001b7), UINT64_C(0x00000000ff081a7b), UINT64_C(0x0000000001b89179),
  UINT64_C(0x00000000fec01a7b), UINT64_C(0x00000000000001b7), UINT64_C(0x00000000000243bd), UINT64_C(0x000000000000431f),
  UINT64_C(0x00000000000031bf), UINT64_C(0x00000000ff381a7b), UINT64_C(0x00000000ff402a7b), UINT64_C(0x0000000001a09179),
  UINT64_C(0x00000000fea81a7b), UINT64_C(0x0000000000589179), UINT64_C(0x00000000000281bd), UINT64_C(0x000000000000811f),
  UINT64_C(0x00000000ff081a7b), UINT64_C(0x00000000000006b7), UINT64_C(0x0000000001a89179), UINT64_C(0x00000000fea01a7b),
  UINT64_C(0x0000000001b09179), UINT64_C(0x00000000000002b7), UINT64_C(0x00000000000281bd), UINT64_C(0x000000000000811f),
  UINT64_C(0x00000000000012bf), UINT64_C(0x00000000ff302a7b), UINT64_C(0x0000000000a09179), UINT64_C(0x00000000fe881a7b),
  UINT64_C(0x0000000000909179), UINT64_C(0x00000000fe901a7b), UINT64_C(0x0000000000889179), UINT64_C(0x00000000fe981a7b),
  UINT64_C(0x0000000000989079), UINT64_C(0x0000000001509479), UINT64_C(0x00000000000348bd), UINT64_C(0x00000000000086bf),
  UINT64_C(0x000000000000461f), UINT64_C(0x0000000001509479), UINT64_C(0x0000000000709179), UINT64_C(0x00000000ff601a7b),
  UINT64_C(0x00000000000007b7), UINT64_C(0x0000000001389179), UINT64_C(0x0000000001289579), UINT64_C(0x0000000001589379),
  UINT64_C(0x0000000001689279), UINT64_C(0x00000000ff202a7b), UINT64_C(0x0000000000609279), UINT64_C(0x00000000ff282a7b),
  UINT64_C(0x0000000001309279), UINT64_C(0x000000000000822f), UINT64_C(0x00000000000248bd), UINT64_C(0x00000000000087bf),
  UINT64_C(0x000000000000471f), UINT64_C(0x000000000000172f), UINT64_C(0x000000000000520f), UINT64_C(0x000000000000720f),
  UINT64_C(0x000000000000322f), UINT64_C(0x00000000ff18a579), UINT64_C(0x0000000000105179), UINT64_C(0x00000000000024bf),
  UINT64_C(0x000000000000142f), UINT64_C(0x0000000000385379), UINT64_C(0x00000000ff20a779), UINT64_C(0x000000000000732f),
  UINT64_C(0x000000000000430f), UINT64_C(0x0000000000005179), UINT64_C(0x00000000000024bf), UINT64_C(0x000000000000142f),
  UINT64_C(0x0000000000085179), UINT64_C(0x000000000000122f), UINT64_C(0x0000000000305179), UINT64_C(0x000000000000712f),
  UINT64_C(0x000000000000120f), UINT64_C(0x000000000001233d), UINT64_C(0x00000000000032bf), UINT64_C(0x000000000000802f),
  UINT64_C(0x000000000001423d), UINT64_C(0x00000000000024bf), UINT64_C(0x00000000fe88a179), UINT64_C(0x000000000000162f),
  UINT64_C(0x00000000fe90a179), UINT64_C(0x000000000000100f), UINT64_C(0x00000000000005b7), UINT64_C(0x0000000001489779),
  UINT64_C(0x0000000001289379), UINT64_C(0x0000000001609279), UINT64_C(0x0000000001409179), UINT64_C(0x000000000000812f),
  UINT64_C(0x0000000001509979), UINT64_C(0x00000000000298bd), UINT64_C(0x000000000000981f), UINT64_C(0x00000000000085bf),
  UINT64_C(0x000000000000600f), UINT64_C(0x00000000ff60a679), UINT64_C(0x00000000fe98a879), UINT64_C(0x000000000000862f),
  UINT64_C(0x00000000ff606a7b), UINT64_C(0x000000000000752f), UINT64_C(0x000000000000310f), UINT64_C(0x000000000000510f),
  UINT64_C(0x000000000000212f), UINT64_C(0x00000000ff18a679), UINT64_C(0x0000000000286279), UINT64_C(0x00000000000015bf),
  UINT64_C(0x000000000000252f), UINT64_C(0x0000000000486379), UINT64_C(0x00000000ff20a779), UINT64_C(0x000000000000732f),
  UINT64_C(0x000000000000530f), UINT64_C(0x0000000000186579), UINT64_C(0x00000000000012bf), UINT64_C(0x000000000000522f),
  UINT64_C(0x0000000000206579), UINT64_C(0x000000000000512f), UINT64_C(0x0000000000406579), UINT64_C(0x000000000000752f),
  UINT64_C(0x000000000000510f), UINT64_C(0x000000000001133d), UINT64_C(0x00000000000031bf), UINT64_C(0x00000000ff10a879),
  UINT64_C(0x00000000fed0a379), UINT64_C(0x000000000000382f), UINT64_C(0x00000000ff40a679), UINT64_C(0x00000000fec8a379),
  UINT64_C(0x000000000000362f), UINT64_C(0x00000000ff38a379), UINT64_C(0x00000000fec0a579), UINT64_C(0x000000000000532f),
  UINT64_C(0x00000000ff383a7b), UINT64_C(0x00000000ff08a979), UINT64_C(0x00000000fea8a379), UINT64_C(0x000000000000392f),
  UINT64_C(0x00000000ff30a379), UINT64_C(0x00000000fea0a579), UINT64_C(0x000000000000532f), UINT64_C(0x00000000ff303a7b),
  UINT64_C(0x00000000ff60a379), UINT64_C(0x000000000000032f), UINT64_C(0x00000000ff603a7b), UINT64_C(0x00000000ff28a379),
  UINT64_C(0x00000000ff20a579), UINT64_C(0x000000000000532f), UINT64_C(0x00000000ff283a7b), UINT64_C(0x00000000ffa0a779),
  UINT64_C(0x00000000ff80a079), UINT64_C(0x00000000ff78a379), UINT64_C(0x00000000ff58a579), UINT64_C(0x000000000001213d),
  UINT64_C(0x00000000000012bf), UINT64_C(0x000000000000860f), UINT64_C(0x00000000ff38a179), UINT64_C(0x000000000000160f),
  UINT64_C(0x000000000000960f), UINT64_C(0x00000000ff30a179), UINT64_C(0x000000000000160f), UINT64_C(0x00000000ff28a179),
  UINT64_C(0x000000000000160f), UINT64_C(0x00000000ff60a179), UINT64_C(0x000000000000160f), UINT64_C(0x000000000000460f),
  UINT64_C(0x000000000000260f), UINT64_C(0x00000000000256ad), UINT64_C(0x00000000fe80a179), UINT64_C(0x00000000fee01a7b),
  UINT64_C(0x00000000000156ad), UINT64_C(0x00000000000056bf), UINT64_C(0x0000000001b07279), UINT64_C(0x00000000000031bf),
  UINT64_C(0x00000000000132bd), UINT64_C(0x00000000000021bf), UINT64_C(0x00000000ff88a279), UINT64_C(0x00000000000025bf),
  UINT64_C(0x000000000001213d), UINT64_C(0x00000000000015bf), UINT64_C(0x00000000ff90a179), UINT64_C(0x00000000ff201a7b),
  UINT64_C(0x00000000fea85a7b), UINT64_C(0x0000000000687179), UINT64_C(0x0000000001c07479), UINT64_C(0x000000000000141f),
  UINT64_C(0x00000000000052bf), UINT64_C(0x000000000000120f), UINT64_C(0x0000000000b07179), UINT64_C(0x000000000000120f),
  UINT64_C(0x0000000000587179), UINT64_C(0x000000000000211f), UINT64_C(0x0000000000c07379), UINT64_C(0x000000000001313d),
  UINT64_C(0x00000000000013bf), UINT64_C(0x00000000000001b7), UINT64_C(0x00000000000254bd), UINT64_C(0x00000000000041bf),
  UINT64_C(0x000000000000511f), UINT64_C(0x0000000001907279), UINT64_C(0x000000000001213d), UINT64_C(0x00000000000012bf),
  UINT64_C(0x00000000000001bf), UINT64_C(0x00000000000102bd), UINT64_C(0x00000000000021bf), UINT64_C(0x0000000000b87279),
  UINT64_C(0x00000000000121bd), UINT64_C(0x00000000000012bf), UINT64_C(0x000000000001323d), UINT64_C(0x00000000000023bf),
  UINT64_C(0x00000000000002b7), UINT64_C(0x0000000001807179), UINT64_C(0x00000000ff081a7b), UINT64_C(0x0000000001907179),
  UINT64_C(0x00000000000008b7), UINT64_C(0x00000000000231bd), UINT64_C(0x000000000000311f), UINT64_C(0x00000000000018bf),
  UINT64_C(0x0000000001887179), UINT64_C(0x00000000fed01a7b), UINT64_C(0x0000000001987179), UINT64_C(0x00000000000231bd),
  UINT64_C(0x000000000000311f), UINT64_C(0x00000000000012bf), UINT64_C(0x000000000000530f), UINT64_C(0x00000000000001b7),
  UINT64_C(0x00000000ff181a7b), UINT64_C(0x0000000001b87179), UINT64_C(0x00000000fec81a7b), UINT64_C(0x00000000000001b7),
  UINT64_C(0x00000000000243bd), UINT64_C(0x000000000000431f), UINT64_C(0x00000000000031bf), UINT64_C(0x00000000ff601a7b),
  UINT64_C(0x0000000001a07179), UINT64_C(0x00000000fec01a7b), UINT64_C(0x0000000000587179), UINT64_C(0x00000000000251bd),
  UINT64_C(0x000000000000511f), UINT64_C(0x00000000ff181a7b), UINT64_C(0x00000000000000b7), UINT64_C(0x0000000001a87179),
  UINT64_C(0x00000000fea01a7b), UINT64_C(0x0000000001b07179), UINT64_C(0x00000000000003b7), UINT64_C(0x00000000000251bd),
  UINT64_C(0x000000000000511f), UINT64_C(0x00000000000013bf), UINT64_C(0x00000000ff383a7b), UINT64_C(0x00000000ff108a7b),
  UINT64_C(0x00000000ff406a7b), UINT64_C(0x00000000ff582a7b), UINT64_C(0x0000000000a07179), UINT64_C(0x00000000fe801a7b),
  UINT64_C(0x0000000000907179), UINT64_C(0x00000000fe881a7b), UINT64_C(0x0000000000887179), UINT64_C(0x00000000fe901a7b),
  UINT64_C(0x0000000000987979), UINT64_C(0x0000000001507479), UINT64_C(0x00000000000345bd), UINT64_C(0x00000000000050bf),
  UINT64_C(0x000000000000401f), UINT64_C(0x0000000001507479), UINT64_C(0x0000000000707179), UINT64_C(0x00000000fe981a7b),
  UINT64_C(0x00000000000008b7), UINT64_C(0x0000000001387179), UINT64_C(0x0000000001287679), UINT64_C(0x0000000001587379),
  UINT64_C(0x0000000001687279), UINT64_C(0x00000000ff282a7b), UINT64_C(0x0000000000607279), UINT64_C(0x00000000ff302a7b),
  UINT64_C(0x0000000001307279), UINT64_C(0x000000000000522f), UINT64_C(0x00000000000245bd), UINT64_C(0x00000000000058bf),
  UINT64_C(0x000000000000481f), UINT64_C(0x000000000000182f), UINT64_C(0x000000000000620f), UINT64_C(0x000000000000820f),
  UINT64_C(0x000000000000322f), UINT64_C(0x00000000ff20a679), UINT64_C(0x0000000000106179), UINT64_C(0x00000000000024bf),
  UINT64_C(0x000000000000142f), UINT64_C(0x0000000000386379), UINT64_C(0x00000000ff28a879), UINT64_C(0x000000000000832f),
  UINT64_C(0x000000000000430f), UINT64_C(0x0000000000006179), UINT64_C(0x00000000000024bf), UINT64_C(0x000000000000142f),
  UINT64_C(0x0000000000086179), UINT64_C(0x000000000000122f), UINT64_C(0x0000000000306179), UINT64_C(0x000000000000812f),
  UINT64_C(0x000000000000120f), UINT64_C(0x000000000001233d), UINT64_C(0x00000000000032bf), UINT64_C(0x000000000000592f),
  UINT64_C(0x000000000001423d), UINT64_C(0x00000000000024bf), UINT64_C(0x00000000fe80a179), UINT64_C(0x000000000000102f),
  UINT64_C(0x00000000fe88a179), UINT64_C(0x000000000000190f), UINT64_C(0x00000000000006b7), UINT64_C(0x0000000001487879),
  UINT64_C(0x0000000001287379), UINT64_C(0x0000000001607279), UINT64_C(0x0000000001407179), UINT64_C(0x000000000000512f),
  UINT64_C(0x0000000001507779), UINT64_C(0x00000000000275bd), UINT64_C(0x000000000000751f), UINT64_C(0x00000000000056bf),
  UINT64_C(0x000000000000090f), UINT64_C(0x00000000fe98a779), UINT64_C(0x00000000fe90a579), UINT64_C(0x000000000000572f),
  UINT64_C(0x000000000000862f), UINT64_C(0x000000000000310f), UINT64_C(0x000000000000610f), UINT64_C(0x000000000000212f),
  UINT64_C(0x00000000ff20a079), UINT64_C(0x0000000000280279), UINT64_C(0x00000000000015bf), UINT64_C(0x000000000000252f),
  UINT64_C(0x0000000000480379), UINT64_C(0x00000000ff28a679), UINT64_C(0x000000000000632f), UINT64_C(0x000000000000530f),
  UINT64_C(0x0000000000180579), UINT64_C(0x00000000000012bf), UINT64_C(0x000000000000522f), UINT64_C(0x0000000000200579),
  UINT64_C(0x000000000000512f), UINT64_C(0x0000000000400579), UINT64_C(0x000000000000652f), UINT64_C(0x000000000000510f),
  UINT64_C(0x000000000001133d), UINT64_C(0x00000000000031bf), UINT64_C(0x00000000ff10a379), UINT64_C(0x00000000ff08a579),
  UINT64_C(0x000000000000532f), UINT64_C(0x00000000ff58a079), UINT64_C(0x00000000fed0a579), UINT64_C(0x000000000000502f),
  UINT64_C(0x00000000ff60a579), UINT64_C(0x00000000fec8a679), UINT64_C(0x000000000000652f), UINT64_C(0x00000000ff605a7b),
  UINT64_C(0x00000000ff18a879), UINT64_C(0x00000000fec0a579), UINT64_C(0x000000000000582f), UINT64_C(0x00000000ff38a579),
  UINT64_C(0x00000000fea0a679), UINT64_C(0x000000000000652f), UINT64_C(0x00000000ff385a7b), UINT64_C(0x000000000000972f),
  UINT64_C(0x00000000000079bf), UINT64_C(0x00000000ff30a579), UINT64_C(0x00000000ff28a679), UINT64_C(0x000000000000652f),
  UINT64_C(0x00000000ff305a7b), UINT64_C(0x00000000ffa0a779), UINT64_C(0x00000000ff80a579), UINT64_C(0x00000000ff40a679),
  UINT64_C(0x000000000001213d), UINT64_C(0x00000000000012bf), UINT64_C(0x000000000000300f), UINT64_C(0x00000000ff60a179),
  UINT64_C(0x000000000000100f), UINT64_C(0x000000000000800f), UINT64_C(0x00000000ff38a179), UINT64_C(0x000000000000100f),
  UINT64_C(0x00000000ff30a179), UINT64_C(0x000000000000100f), UINT64_C(0x000000000000900f), UINT64_C(0x000000000000400f),
  UINT64_C(0x000000000000200f), UINT64_C(0x00000000ff78a379), UINT64_C(0x00000000000260ad), UINT64_C(0x00000000fee0a179),
  UINT64_C(0x00000000fea81a7b), UINT64_C(0x00000000feb8a479), UINT64_C(0x00000000000160ad), UINT64_C(0x00000000000060bf),
  UINT64_C(0x00000000ff580a7b), UINT64_C(0x0000000000c07679), UINT64_C(0x0000000001907279), UINT64_C(0x0000000000b87179),
  UINT64_C(0x00000000000112bd), UINT64_C(0x00000000000021bf), UINT64_C(0x000000000001613d), UINT64_C(0x00000000000016bf),
  UINT64_C(0x0000000000c07079), UINT64_C(0x0000000001987279), UINT64_C(0x0000000000b87179), UINT64_C(0x00000000000112bd),
  UINT64_C(0x00000000000021bf), UINT64_C(0x000000000001013d), UINT64_C(0x00000000000010bf), UINT64_C(0x0000000001b87179),
  UINT64_C(0x0000000001807279), UINT64_C(0x00000000ff181a7b), UINT64_C(0x00000000ff102a7b), UINT64_C(0x000000000012123d),
  UINT64_C(0x0000000001887179), UINT64_C(0x00000000ff10a279), UINT64_C(0x000000000000210f), UINT64_C(0x00000000ff18a279),
  UINT64_C(0x00000000000d21ad), UINT64_C(0x00000000000031bf), UINT64_C(0x00000000000504bd), UINT64_C(0x00000000000042bf),
  UINT64_C(0x000000000000021f), UINT64_C(0x00000000000031bf), UINT64_C(0x00000000000132bd), UINT64_C(0x00000000000021bf),
  UINT64_C(0x00000001000002b4), UINT64_C(0x00000000fed02a63), UINT64_C(0x00000000ff88a279), UINT64_C(0x00000000000029bf),
  UINT64_C(0x00000000000e213d), UINT64_C(0x00000000000c0005), UINT64_C(0x00000000000031bf), UINT64_C(0x00000000000564bd),
  UINT64_C(0x00000000000042bf), UINT64_C(0x000000000000621f), UINT64_C(0x00000000000031bf), UINT64_C(0x00000000000132bd),
  UINT64_C(0x00000000000021bf), UINT64_C(0x00000000000002b4), UINT64_C(0x00000000fed02a63), UINT64_C(0x00000000ff88a279),
  UINT64_C(0x00000000000029bf), UINT64_C(0x000000000001213d), UINT64_C(0x00000000000019bf), UINT64_C(0x00000000ff90a179),
  UINT64_C(0x00000000ff081a7b), UINT64_C(0x00000000fec89a7b), UINT64_C(0x0000000000687179), UINT64_C(0x0000000001c07479),
  UINT64_C(0x000000000000141f), UINT64_C(0x00000000000092bf), UINT64_C(0x000000000000120f), UINT64_C(0x0000000000b07179),
  UINT64_C(0x000000000000120f), UINT64_C(0x0000000000587179), UINT64_C(0x000000000000211f), UINT64_C(0x0000000000c07379),
  UINT64_C(0x000000000001313d), UINT64_C(0x00000000000013bf), UINT64_C(0x00000000000001b7), UINT64_C(0x00000000000294bd),
  UINT64_C(0x00000000000041bf), UINT64_C(0x000000000000911f), UINT64_C(0x0000000001907279), UINT64_C(0x000000000001213d),
  UINT64_C(0x00000000000012bf), UINT64_C(0x00000000000051bf), UINT64_C(0x00000000000152bd), UINT64_C(0x00000000000021bf),
  UINT64_C(0x0000000000b87279), UINT64_C(0x00000000000121bd), UINT64_C(0x00000000000012bf), UINT64_C(0x000000000001323d),
  UINT64_C(0x00000000000023bf), UINT64_C(0x00000000000001b7), UINT64_C(0x00000000ff601a7b), UINT64_C(0x0000000001807179),
  UINT64_C(0x00000000fea01a7b), UINT64_C(0x0000000001907179), UINT64_C(0x00000000000002b7), UINT64_C(0x00000000fec02a7b),
  UINT64_C(0x00000000000231bd), UINT64_C(0x000000000000311f), UINT64_C(0x00000000fec01a7b), UINT64_C(0x0000000001887179),
  UINT64_C(0x00000000fe981a7b), UINT64_C(0x0000000001987179), UINT64_C(0x00000000000231bd), UINT64_C(0x000000000000311f),
  UINT64_C(0x00000000ff601a7b), UINT64_C(0x000000000000930f), UINT64_C(0x0000000001b87179), UINT64_C(0x00000000fe901a7b),
  UINT64_C(0x00000000000001b7), UINT64_C(0x00000000000243bd), UINT64_C(0x000000000000431f), UINT64_C(0x00000000000031bf),
  UINT64_C(0x00000000ff381a7b), UINT64_C(0x00000000fe580a7b), UINT64_C(0x0000000001a07179), UINT64_C(0x00000000fe881a7b),
  UINT64_C(0x0000000000587179), UINT64_C(0x00000000000291bd), UINT64_C(0x000000000000911f), UINT64_C(0x00000000000012bf),
  UINT64_C(0x00000000000000b7), UINT64_C(0x0000000001a87179), UINT64_C(0x00000000fe801a7b), UINT64_C(0x0000000001b07179),
  UINT64_C(0x00000000000003b7), UINT64_C(0x00000000000291bd), UINT64_C(0x000000000000911f), UINT64_C(0x00000000000013bf),
  UINT64_C(0x00000000ff303a7b), UINT64_C(0x00000000ff402a7b), UINT64_C(0x00000000fee06a7b), UINT64_C(0x0000000000a07179),
  UINT64_C(0x00000000fe601a7b), UINT64_C(0x0000000000907179), UINT64_C(0x00000000fe681a7b), UINT64_C(0x0000000000887179),
  UINT64_C(0x00000000fe701a7b), UINT64_C(0x0000000000987879), UINT64_C(0x0000000001507479), UINT64_C(0x00000000000349bd),
  UINT64_C(0x00000000000090bf), UINT64_C(0x000000000000401f), UINT64_C(0x0000000001507479), UINT64_C(0x0000000000707179),
  UINT64_C(0x00000000fe781a7b), UINT64_C(0x00000000000006b7), UINT64_C(0x0000000001387179), UINT64_C(0x0000000001287579),
  UINT64_C(0x0000000001587379), UINT64_C(0x0000000001687279), UINT64_C(0x00000000ff202a7b), UINT64_C(0x0000000000607279),
  UINT64_C(0x00000000ff282a7b), UINT64_C(0x0000000001307279), UINT64_C(0x000000000000922f), UINT64_C(0x00000000000249bd),
  UINT64_C(0x00000000000096bf), UINT64_C(0x000000000000461f), UINT64_C(0x000000000000162f), UINT64_C(0x000000000000520f),
  UINT64_C(0x000000000000620f), UINT64_C(0x000000000000322f), UINT64_C(0x00000000ff08a579), UINT64_C(0x0000000000105179),
  UINT64_C(0x00000000000024bf), UINT64_C(0x000000000000142f), UINT64_C(0x0000000000385379), UINT64_C(0x00000000ff20a679),
  UINT64_C(0x000000000000632f), UINT64_C(0x000000000000430f), UINT64_C(0x0000000000005179), UINT64_C(0x00000000000024bf),
  UINT64_C(0x000000000000142f), UINT64_C(0x0000000000085179), UINT64_C(0x000000000000122f), UINT64_C(0x0000000000305179),
  UINT64_C(0x000000000000612f), UINT64_C(0x000000000000120f), UINT64_C(0x000000000001233d), UINT64_C(0x00000000000032bf),
  UINT64_C(0x000000000000982f), UINT64_C(0x000000000001423d), UINT64_C(0x00000000000024bf), UINT64_C(0x00000000fe60a179),
  UINT64_C(0x000000000000102f), UINT64_C(0x00000000fe68a179), UINT64_C(0x000000000000180f), UINT64_C(0x00000000000005b7),
  UINT64_C(0x0000000001487679), UINT64_C(0x0000000001287379), UINT64_C(0x0000000001607279), UINT64_C(0x0000000001407179),
  UINT64_C(0x000000000000912f), UINT64_C(0x0000000001507779), UINT64_C(0x00000000000279bd), UINT64_C(0x000000000000791f),
  UINT64_C(0x00000000000095bf), UINT64_C(0x000000000000080f), UINT64_C(0x00000000fe78a779), UINT64_C(0x00000000fe70a079),
  UINT64_C(0x000000000000072f), UINT64_C(0x000000000000652f), UINT64_C(0x000000000000310f), UINT64_C(0x000000000000510f),
  UINT64_C(0x000000000000212f), UINT64_C(0x00000000ff08a079), UINT64_C(0x0000000000280279), UINT64_C(0x00000000000015bf),
  UINT64_C(0x000000000000252f), UINT64_C(0x0000000000480379), UINT64_C(0x00000000ff20a679), UINT64_C(0x000000000000632f),
  UINT64_C(0x000000000000530f), UINT64_C(0x0000000000180579), UINT64_C(0x00000000000012bf), UINT64_C(0x000000000000522f),
  UINT64_C(0x0000000000200579), UINT64_C(0x000000000000512f), UINT64_C(0x0000000000400579), UINT64_C(0x000000000000652f),
  UINT64_C(0x000000000000510f), UINT64_C(0x000000000001133d), UINT64_C(0x00000000000031bf), UINT64_C(0x00000000fec0a079),
  UINT64_C(0x00000000fea0a379), UINT64_C(0x000000000000302f), UINT64_C(0x00000000ff60a979), UINT64_C(0x00000000fe98a379),
  UINT64_C(0x000000000000392f), UINT64_C(0x00000000ff38a379), UINT64_C(0x00000000fe90a579), UINT64_C(0x000000000000532f),
  UINT64_C(0x00000000ff383a7b), UINT64_C(0x00000000ff40a379), UINT64_C(0x00000000fe88a579), UINT64_C(0x000000000000532f),
  UINT64_C(0x00000000ff403a7b), UINT64_C(0x00000000ff30a379), UINT64_C(0x00000000fe80a579), UINT64_C(0x000000000000532f),
  UINT64_C(0x00000000ff303a7b), UINT64_C(0x000000000000872f), UINT64_C(0x00000000000078bf), UINT64_C(0x00000000ff28a379),
  UINT64_C(0x00000000ff20a579), UINT64_C(0x000000000000532f), UINT64_C(0x00000000ff283a7b), UINT64_C(0x00000000ffa0a779),
  UINT64_C(0x00000000ff78a579), UINT64_C(0x00000000fee0a379), UINT64_C(0x00000000ff58a679), UINT64_C(0x000000000001213d),
  UINT64_C(0x00000000000012bf), UINT64_C(0x000000000000090f), UINT64_C(0x00000000ff38a179), UINT64_C(0x000000000000190f),
  UINT64_C(0x00000000ff40a179), UINT64_C(0x000000000000190f), UINT64_C(0x00000000ff30a179), UINT64_C(0x000000000000190f),
  UINT64_C(0x00000000ff28a179), UINT64_C(0x000000000000190f), UINT64_C(0x000000000000890f), UINT64_C(0x000000000000490f),
  UINT64_C(0x000000000000290f), UINT64_C(0x00000000ff80a079), UINT64_C(0x00000000000269ad), UINT64_C(0x00000000fea8a179),
  UINT64_C(0x00000000fec81a7b), UINT64_C(0x00000000ff48a479), UINT64_C(0x00000000000169ad), UINT64_C(0x00000000000069bf),
  UINT64_C(0x00000000feb0a179), UINT64_C(0x000000000000141f), UINT64_C(0x00000000ff18a179), UINT64_C(0x00000000ff10a279),
  UINT64_C(0x00000000000b12ad), UINT64_C(0x00000000000051bf), UINT64_C(0x00000000000534bd), UINT64_C(0x00000000000042bf),
  UINT64_C(0x000000000000321f), UINT64_C(0x00000000000051bf), UINT64_C(0x00000000000152bd), UINT64_C(0x00000000000021bf),
  UINT64_C(0x00000000ff88a279), UINT64_C(0x00000000000025bf), UINT64_C(0x00000000001a213d), UINT64_C(0x0000000000180005),
  UINT64_C(0x00000000fed0a161), UINT64_C(0x00000000000b0116), UINT64_C(0x00000000000051bf), UINT64_C(0x00000000feb8a279),
  UINT64_C(0x00000000000432bd), UINT64_C(0x000000000000321f), UINT64_C(0x00000000000051bf), UINT64_C(0x00000000000152bd),
  UINT64_C(0x00000000000021bf), UINT64_C(0x00000000ff88a279), UINT64_C(0x00000000000025bf), UINT64_C(0x00000000000d213d),
  UINT64_C(0x00000000000b0005), UINT64_C(0x0000000000b87379), UINT64_C(0x00000000000051bf), UINT64_C(0x00000000000534bd),
  UINT64_C(0x00000000000042bf), UINT64_C(0x000000000000321f), UINT64_C(0x00000000000051bf), UINT64_C(0x00000000000152bd),
  UINT64_C(0x00000000000021bf), UINT64_C(0x00000000ff88a279), UINT64_C(0x00000000000025bf), UINT64_C(0x000000000001213d),
  UINT64_C(0x00000000000015bf), UINT64_C(0x00000000ff90a179), UINT64_C(0x00000000ff081a7b), UINT64_C(0x00000000ff205a7b),
  UINT64_C(0x0000000000687279), UINT64_C(0x0000000001c07179), UINT64_C(0x000000000000211f), UINT64_C(0x00000000000053bf),
  UINT64_C(0x000000000000230f), UINT64_C(0x0000000000b07279), UINT64_C(0x000000000000230f), UINT64_C(0x0000000000587279),
  UINT64_C(0x000000000000321f), UINT64_C(0x0000000000c07379), UINT64_C(0x000000000001323d), UINT64_C(0x00000000000023bf),
  UINT64_C(0x00000000ff484a7b), UINT64_C(0x00000000000002b7), UINT64_C(0x00000000000251bd), UINT64_C(0x00000000000012bf),
  UINT64_C(0x000000000000521f), UINT64_C(0x0000000001907479), UINT64_C(0x000000000001423d), UINT64_C(0x00000000000024bf),
  UINT64_C(0x00000000000002bf), UINT64_C(0x00000000000104bd), UINT64_C(0x00000000000042bf), UINT64_C(0x0000000000b87479),
  UINT64_C(0x00000000000142bd), UINT64_C(0x00000000000024bf), UINT64_C(0x000000000001343d), UINT64_C(0x00000000000043bf),
  UINT64_C(0x00000000000004b7), UINT64_C(0x0000000001807279), UINT64_C(0x00000000fea82a7b), UINT64_C(0x0000000001907279),
  UINT64_C(0x00000000000000b7), UINT64_C(0x00000000000232bd), UINT64_C(0x000000000000321f), UINT64_C(0x00000000000020bf),
  UINT64_C(0x0000000001887279), UINT64_C(0x00000000fea02a7b), UINT64_C(0x0000000001987279), UINT64_C(0x00000000000232bd),
  UINT64_C(0x000000000000321f), UINT64_C(0x00000000000024bf), UINT64_C(0x000000000000530f), UINT64_C(0x00000000000002b7),
  UINT64_C(0x00000000fec02a7b), UINT64_C(0x0000000001b87279), UINT64_C(0x00000000fe982a7b), UINT64_C(0x00000000000002b7),
  UINT64_C(0x00000000feb82a7b), UINT64_C(0x00000000000213bd), UINT64_C(0x000000000000131f), UINT64_C(0x00000000feb83a7b),
  UINT64_C(0x00000000feb00a7b), UINT64_C(0x0000000001a07179), UINT64_C(0x00000000fe901a7b), UINT64_C(0x0000000000587179),
  UINT64_C(0x00000000000251bd), UINT64_C(0x000000000000511f), UINT64_C(0x00000000fec01a7b), UINT64_C(0x00000000ff609a7b),
  UINT64_C(0x00000000000000b7), UINT64_C(0x0000000001a87179), UINT64_C(0x00000000fe881a7b), UINT64_C(0x0000000001b07179),
  UINT64_C(0x00000000000251bd), UINT64_C(0x000000000000511f), UINT64_C(0x00000000000012bf), UINT64_C(0x00000000ff402a7b),
  UINT64_C(0x00000000ff584a7b), UINT64_C(0x0000000000a07179), UINT64_C(0x00000000fe701a7b), UINT64_C(0x0000000000907179),
  UINT64_C(0x00000000fe781a7b), UINT64_C(0x0000000000887179), UINT64_C(0x00000000fe801a7b), UINT64_C(0x0000000000987879),
  UINT64_C(0x0000000001507979), UINT64_C(0x00000000000395bd), UINT64_C(0x00000000000050bf), UINT64_C(0x000000000000901f),
  UINT64_C(0x0000000001507979), UINT64_C(0x0000000000707179), UINT64_C(0x00000000ff381a7b), UINT64_C(0x00000000000006b7),
  UINT64_C(0x0000000001387179), UINT64_C(0x0000000001287479), UINT64_C(0x0000000001587379), UINT64_C(0x0000000001687279),
  UINT64_C(0x00000000ff282a7b), UINT64_C(0x0000000000607279), UINT64_C(0x00000000ff302a7b), UINT64_C(0x0000000001307279),
  UINT64_C(0x000000000000522f), UINT64_C(0x00000000000295bd), UINT64_C(0x00000000000056bf), UINT64_C(0x000000000000961f),
  UINT64_C(0x000000000000162f), UINT64_C(0x000000000000420f), UINT64_C(0x000000000000620f), UINT64_C(0x000000000000322f),
  UINT64_C(0x00000000ff08a679), UINT64_C(0x0000000000106179), UINT64_C(0x00000000000024bf), UINT64_C(0x000000000000142f),
  UINT64_C(0x0000000000386379), UINT64_C(0x00000000ff28a979), UINT64_C(0x000000000000932f), UINT64_C(0x000000000000430f),
  UINT64_C(0x0000000000006179), UINT64_C(0x00000000000024bf), UINT64_C(0x000000000000142f), UINT64_C(0x0000000000086179),
  UINT64_C(0x000000000000122f), UINT64_C(0x0000000000306179), UINT64_C(0x000000000000912f), UINT64_C(0x000000000000120f),
  UINT64_C(0x000000000001233d), UINT64_C(0x00000000000032bf), UINT64_C(0x000000000000582f), UINT64_C(0x000000000001423d),
  UINT64_C(0x00000000000024bf), UINT64_C(0x00000000000049bf), UINT64_C(0x00000000fe70a179), UINT64_C(0x000000000000102f),
  UINT64_C(0x00000000fe78a179), UINT64_C(0x000000000000180f), UINT64_C(0x00000000000004b7), UINT64_C(0x0000000001487679),
  UINT64_C(0x0000000001287379), UINT64_C(0x0000000001607279), UINT64_C(0x0000000001407179), UINT64_C(0x000000000000512f),
  UINT64_C(0x0000000001507779), UINT64_C(0x00000000000275bd), UINT64_C(0x000000000000751f), UINT64_C(0x00000000000054bf),
  UINT64_C(0x000000000000080f), UINT64_C(0x00000000ff38a579), UINT64_C(0x00000000fe80a079), UINT64_C(0x000000000000052f),
  UINT64_C(0x00000000ff385a7b), UINT64_C(0x000000000000642f), UINT64_C(0x000000000000310f), UINT64_C(0x000000000000410f),
  UINT64_C(0x000000000000212f), UINT64_C(0x00000000ff08a579), UINT64_C(0x0000000000285279), UINT64_C(0x00000000000014bf),
  UINT64_C(0x000000000000242f), UINT64_C(0x0000000000485379), UINT64_C(0x00000000ff28a079), UINT64_C(0x000000000000032f),
  UINT64_C(0x000000000000430f), UINT64_C(0x0000000000185479), UINT64_C(0x00000000000012bf), UINT64_C(0x000000000000422f),
  UINT64_C(0x0000000000205479), UINT64_C(0x000000000000412f), UINT64_C(0x0000000000405479), UINT64_C(0x000000000000042f),
  UINT64_C(0x000000000000410f), UINT64_C(0x000000000001133d), UINT64_C(0x00000000000031bf), UINT64_C(0x00000000feb0a379),
  UINT64_C(0x00000000fea8a479), UINT64_C(0x000000000000432f), UINT64_C(0x00000000ff58a679), UINT64_C(0x00000000fea0a479),
  UINT64_C(0x000000000000462f), UINT64_C(0x00000000feb8a079), UINT64_C(0x00000000fe98a479), UINT64_C(0x000000000000402f),
  UINT64_C(0x00000000fec0a479), UINT64_C(0x00000000fe90a579), UINT64_C(0x000000000000542f), UINT64_C(0x00000000ff40a579),
  UINT64_C(0x00000000fe88a779), UINT64_C(0x000000000000752f), UINT64_C(0x00000000ff405a7b), UINT64_C(0x00000000ff38a579),
  UINT64_C(0x000000000000852f), UINT64_C(0x00000000000058bf), UINT64_C(0x00000000ff30a579), UINT64_C(0x00000000ff28a779),
  UINT64_C(0x000000000000752f), UINT64_C(0x00000000ff305a7b), UINT64_C(0x00000000ffa8a579), UINT64_C(0x00000000ffa0a779),
  UINT64_C(0x000000000001213d), UINT64_C(0x00000000000012bf), UINT64_C(0x000000000000360f), UINT64_C(0x000000000000060f),
  UINT64_C(0x000000000000460f), UINT64_C(0x00000000ff40a179), UINT64_C(0x000000000000160f), UINT64_C(0x00000000ff30a179),
  UINT64_C(0x000000000000160f), UINT64_C(0x000000000000860f), UINT64_C(0x000000000000960f), UINT64_C(0x000000000000260f),
  UINT64_C(0x00000000ff80a079), UINT64_C(0x00000000fec8a179), UINT64_C(0x00000000ff60a879), UINT64_C(0x00000000000186ad),
  UINT64_C(0x00000000ff201a7b), UINT64_C(0x00000000ff98a379), UINT64_C(0x00000000fed8a261), UINT64_C(0x00000000ff78a479),
  UINT64_C(0x00000000000186ad), UINT64_C(0x00000000000086bf), UINT64_C(0x00000000ff18a179), UINT64_C(0x00000000ff10a879),
  UINT64_C(0x0000000001dc183d), UINT64_C(0x00000000fed0a161), UINT64_C(0x00000000000d0116), UINT64_C(0x00000000000041bf),
  UINT64_C(0x00000000ff48a279), UINT64_C(0x00000000fe58a379), UINT64_C(0x00000000000532bd), UINT64_C(0x00000000ff48a279),
  UINT64_C(0x000000000000321f), UINT64_C(0x00000000000041bf), UINT64_C(0x00000000000142bd), UINT64_C(0x00000000000021bf),
  UINT64_C(0x00000000ff88a279), UINT64_C(0x00000000000025bf), UINT64_C(0x00000000000f213d), UINT64_C(0x00000000000d0005),
  UINT64_C(0x00000000000041bf), UINT64_C(0x00000000ff48a279), UINT64_C(0x00000000fee0a379), UINT64_C(0x00000000000632bd),
  UINT64_C(0x00000000ff48a279), UINT64_C(0x00000000fee0a179), UINT64_C(0x000000000000121f), UINT64_C(0x00000000000041bf),
  UINT64_C(0x00000000000142bd), UINT64_C(0x00000000000021bf), UINT64_C(0x00000000ff88a279), UINT64_C(0x00000000000025bf),
  UINT64_C(0x000000000001213d), UINT64_C(0x00000000000015bf), UINT64_C(0x00000000ff90a179), UINT64_C(0x00000000ff101a7b),
  UINT64_C(0x00000000ff085a7b), UINT64_C(0x0000000000687179), UINT64_C(0x0000000001c07479), UINT64_C(0x000000000000141f),
  UINT64_C(0x00000000000052bf), UINT64_C(0x000000000000120f), UINT64_C(0x0000000000b07179), UINT64_C(0x000000000000120f),
  UINT64_C(0x0000000000587179), UINT64_C(0x000000000000211f), UINT64_C(0x0000000000c07379), UINT64_C(0x000000000001313d),
  UINT64_C(0x00000000000013bf), UINT64_C(0x00000000000001b7), UINT64_C(0x00000000000254bd), UINT64_C(0x00000000000041bf),
  UINT64_C(0x000000000000511f), UINT64_C(0x0000000001907279), UINT64_C(0x000000000001213d), UINT64_C(0x00000000000012bf),
  UINT64_C(0x00000000000001bf), UINT64_C(0x00000000000102bd), UINT64_C(0x00000000000021bf), UINT64_C(0x0000000000b87279),
  UINT64_C(0x00000000000121bd), UINT64_C(0x00000000000012bf), UINT64_C(0x000000000001323d), UINT64_C(0x00000000000023bf),
  UINT64_C(0x00000000000002b7), UINT64_C(0x0000000001807179), UINT64_C(0x00000000fec01a7b), UINT64_C(0x0000000001907179),
  UINT64_C(0x00000000000008b7), UINT64_C(0x00000000000231bd), UINT64_C(0x000000000000311f), UINT64_C(0x00000000000018bf),
  UINT64_C(0x0000000001887179), UINT64_C(0x00000000feb01a7b), UINT64_C(0x0000000001987179), UINT64_C(0x00000000000231bd),
  UINT64_C(0x000000000000311f), UINT64_C(0x00000000000012bf), UINT64_C(0x000000000000530f), UINT64_C(0x00000000000009b7),
  UINT64_C(0x0000000001b87179), UINT64_C(0x00000000fea81a7b), UINT64_C(0x00000000000001b7), UINT64_C(0x00000000000243bd),
  UINT64_C(0x000000000000431f), UINT64_C(0x00000000000031bf), UINT64_C(0x00000000ff381a7b), UINT64_C(0x0000000001a07179),
  UINT64_C(0x00000000fea01a7b), UINT64_C(0x0000000000587179), UINT64_C(0x00000000000251bd), UINT64_C(0x000000000000511f),
  UINT64_C(0x00000000000019bf), UINT64_C(0x00000000000000b7), UINT64_C(0x0000000001a87179), UINT64_C(0x00000000fe981a7b),
  UINT64_C(0x0000000001b07179), UINT64_C(0x00000000000003b7), UINT64_C(0x00000000000251bd), UINT64_C(0x000000000000511f),
  UINT64_C(0x00000000000013bf), UINT64_C(0x00000000ff303a7b), UINT64_C(0x00000000feb89a7b), UINT64_C(0x00000000fec88a7b),
  UINT64_C(0x00000000ff402a7b), UINT64_C(0x00000000ff586a7b), UINT64_C(0x0000000000a07179), UINT64_C(0x00000000fe801a7b),
  UINT64_C(0x0000000000907179), UINT64_C(0x00000000fe881a7b), UINT64_C(0x0000000000887179), UINT64_C(0x00000000fe901a7b),
  UINT64_C(0x0000000000987479), UINT64_C(0x0000000001507879), UINT64_C(0x00000000000385bd), UINT64_C(0x00000000000050bf),
  UINT64_C(0x000000000000801f), UINT64_C(0x0000000001507879), UINT64_C(0x0000000000707179), UINT64_C(0x00000000ff601a7b),
  UINT64_C(0x00000000000006b7), UINT64_C(0x0000000001387179), UINT64_C(0x0000000001287979), UINT64_C(0x0000000001587379),
  UINT64_C(0x0000000001687279), UINT64_C(0x00000000ff182a7b), UINT64_C(0x0000000000607279), UINT64_C(0x00000000ff282a7b),
  UINT64_C(0x0000000001307279), UINT64_C(0x000000000000522f), UINT64_C(0x00000000000285bd), UINT64_C(0x00000000000056bf),
  UINT64_C(0x000000000000861f), UINT64_C(0x000000000000162f), UINT64_C(0x000000000000920f), UINT64_C(0x000000000000620f),
  UINT64_C(0x000000000000322f), UINT64_C(0x00000000ff10a979), UINT64_C(0x0000000000109179), UINT64_C(0x00000000000026bf),
  UINT64_C(0x000000000000162f), UINT64_C(0x0000000000389379), UINT64_C(0x00000000ff18a879), UINT64_C(0x000000000000832f),
  UINT64_C(0x000000000000630f), UINT64_C(0x0000000000009179), UINT64_C(0x00000000000026bf), UINT64_C(0x000000000000162f),
  UINT64_C(0x0000000000089179), UINT64_C(0x000000000000122f), UINT64_C(0x0000000000309179), UINT64_C(0x000000000000812f),
  UINT64_C(0x000000000000120f), UINT64_C(0x000000000001233d), UINT64_C(0x00000000000032bf), UINT64_C(0x000000000000542f),
  UINT64_C(0x000000000001623d), UINT64_C(0x00000000000026bf), UINT64_C(0x00000000000068bf), UINT64_C(0x00000000fe80a179),
  UINT64_C(0x000000000000102f), UINT64_C(0x00000000fe88a179), UINT64_C(0x000000000000140f), UINT64_C(0x00000000000009b7),
  UINT64_C(0x0000000001487679), UINT64_C(0x0000000001287379), UINT64_C(0x0000000001607279), UINT64_C(0x0000000001407179),
  UINT64_C(0x000000000000512f), UINT64_C(0x0000000001507779), UINT64_C(0x00000000000275bd), UINT64_C(0x000000000000751f),
  UINT64_C(0x00000000000059bf), UINT64_C(0x000000000000040f), UINT64_C(0x00000000ff60a579), UINT64_C(0x00000000fe90a079),
  UINT64_C(0x000000000000052f), UINT64_C(0x00000000ff605a7b), UINT64_C(0x000000000000692f), UINT64_C(0x000000000000310f),
  UINT64_C(0x000000000000910f), UINT64_C(0x000000000000212f), UINT64_C(0x00000000ff10a079), UINT64_C(0x0000000000280279),
  UINT64_C(0x00000000000015bf), UINT64_C(0x000000000000252f), UINT64_C(0x0000000000480379), UINT64_C(0x00000000ff18a679),
  UINT64_C(0x000000000000632f), UINT64_C(0x000000000000530f), UINT64_C(0x0000000000180579), UINT64_C(0x00000000000012bf),
  UINT64_C(0x000000000000522f), UINT64_C(0x0000000000200579), UINT64_C(0x000000000000512f), UINT64_C(0x0000000000400579),
  UINT64_C(0x000000000000652f), UINT64_C(0x000000000000510f), UINT64_C(0x000000000001133d), UINT64_C(0x00000000000031bf),
  UINT64_C(0x00000000fec8a679), UINT64_C(0x00000000fec0a379), UINT64_C(0x000000000000362f), UINT64_C(0x00000000ff40a779),
  UINT64_C(0x00000000feb0a379), UINT64_C(0x000000000000372f), UINT64_C(0x00000000ff38a379), UINT64_C(0x00000000fea8a579),
  UINT64_C(0x000000000000532f), UINT64_C(0x00000000ff383a7b), UINT64_C(0x00000000feb8a979), UINT64_C(0x00000000fea0a379),
  UINT64_C(0x000000000000392f), UINT64_C(0x00000000ff30a379), UINT64_C(0x00000000fe98a579), UINT64_C(0x000000000000532f),
  UINT64_C(0x00000000ff303a7b), UINT64_C(0x00000000ff60a379), UINT64_C(0x000000000000432f), UINT64_C(0x00000000ff603a7b),
  UINT64_C(0x00000000ff28a379), UINT64_C(0x00000000ff18a479), UINT64_C(0x000000000000432f), UINT64_C(0x00000000ff283a7b),
  UINT64_C(0x00000000ffa0a579), UINT64_C(0x00000000ff88a079), UINT64_C(0x00000000ff78a379), UINT64_C(0x00000000ff58a479),
  UINT64_C(0x000000000001213d), UINT64_C(0x00000000000012bf), UINT64_C(0x000000000000670f), UINT64_C(0x00000000ff38a179),
  UINT64_C(0x000000000000170f), UINT64_C(0x000000000000970f), UINT64_C(0x00000000ff30a179), UINT64_C(0x000000000000170f),
  UINT64_C(0x00000000ff28a179), UINT64_C(0x000000000000170f), UINT64_C(0x00000000ff60a179), UINT64_C(0x000000000000170f),
  UINT64_C(0x000000000000870f), UINT64_C(0x000000000000270f), UINT64_C(0x00000000ff48a279), UINT64_C(0x00000000000247ad),
  UINT64_C(0x00000000ff20a179), UINT64_C(0x00000000ff081a7b), UINT64_C(0x00000000ff80a679), UINT64_C(0x00000000ff58a179),
  UINT64_C(0x00000000000117ad), UINT64_C(0x00000000000017bf), UINT64_C(0x00000000fed0a161), UINT64_C(0x00000000ff407a7b),
  UINT64_C(0x0000000000070116), UINT64_C(0x00000000fee0a179), UINT64_C(0x00000000000312bd), UINT64_C(0x000000000000121f),
  UINT64_C(0x00000000000132bd), UINT64_C(0x00000000000023bf), UINT64_C(0x000000000008033d), UINT64_C(0x0000000000060005),
  UINT64_C(0x0000000001985179), UINT64_C(0x00000000000312bd), UINT64_C(0x000000000000121f), UINT64_C(0x00000000000132bd),
  UINT64_C(0x00000000000023bf), UINT64_C(0x000000000001033d), UINT64_C(0x00000000000030bf), UINT64_C(0x00000000ff90a179),
  UINT64_C(0x00000000ff901a7b), UINT64_C(0x00000000000009bf), UINT64_C(0x0000000000685179), UINT64_C(0x0000000001c05479),
  UINT64_C(0x000000000000141f), UINT64_C(0x00000000000092bf), UINT64_C(0x000000000000120f), UINT64_C(0x0000000000b05179),
  UINT64_C(0x000000000000120f), UINT64_C(0x0000000000585179), UINT64_C(0x000000000000211f), UINT64_C(0x0000000000c05379),
  UINT64_C(0x000000000001313d), UINT64_C(0x00000000000013bf), UINT64_C(0x00000000000001b7), UINT64_C(0x00000000000294bd),
  UINT64_C(0x00000000000041bf), UINT64_C(0x000000000000911f), UINT64_C(0x0000000001905279), UINT64_C(0x000000000001213d),
  UINT64_C(0x00000000000012bf), UINT64_C(0x00000000000162bd), UINT64_C(0x00000000000026bf), UINT64_C(0x0000000000b85179),
  UINT64_C(0x00000000000116bd), UINT64_C(0x00000000000061bf), UINT64_C(0x000000000001313d), UINT64_C(0x00000000000013bf),
  UINT64_C(0x00000000000002b7), UINT64_C(0x0000000001805179), UINT64_C(0x00000000ff201a7b), UINT64_C(0x0000000001905179),
  UINT64_C(0x00000000000007b7), UINT64_C(0x00000000000231bd), UINT64_C(0x000000000000311f), UINT64_C(0x00000000000017bf),
  UINT64_C(0x0000000001885179), UINT64_C(0x00000000ff181a7b), UINT64_C(0x0000000001985179), UINT64_C(0x00000000000231bd),
  UINT64_C(0x000000000000311f), UINT64_C(0x00000000000012bf), UINT64_C(0x000000000000930f), UINT64_C(0x00000000000001b7),
  UINT64_C(0x00000000ff301a7b), UINT64_C(0x0000000001b85179), UINT64_C(0x00000000ff101a7b), UINT64_C(0x00000000000001b7),
  UINT64_C(0x00000000000243bd), UINT64_C(0x000000000000431f), UINT64_C(0x00000000000031bf), UINT64_C(0x00000000ff801a7b),
  UINT64_C(0x00000000ff582a7b), UINT64_C(0x0000000001a05179), UINT64_C(0x00000000fee01a7b), UINT64_C(0x0000000000585179),
  UINT64_C(0x00000000000291bd), UINT64_C(0x000000000000911f), UINT64_C(0x00000000ff301a7b), UINT64_C(0x00000000ff880a7b),
  UINT64_C(0x00000000000006b7), UINT64_C(0x0000000001a85179), UINT64_C(0x00000000fed01a7b), UINT64_C(0x0000000001b05179),
  UINT64_C(0x00000000000002b7), UINT64_C(0x00000000000291bd), UINT64_C(0x000000000000911f), UINT64_C(0x00000000000012bf),
  UINT64_C(0x00000000ff782a7b), UINT64_C(0x00000000ff287a7b), UINT64_C(0x0000000000a05179), UINT64_C(0x00000000feb81a7b),
  UINT64_C(0x0000000000905179), UINT64_C(0x00000000fec01a7b), UINT64_C(0x0000000000885179), UINT64_C(0x00000000fec81a7b),
  UINT64_C(0x0000000000985779), UINT64_C(0x0000000001505479), UINT64_C(0x00000000000349bd), UINT64_C(0x00000000000096bf),
  UINT64_C(0x000000000000461f), UINT64_C(0x0000000001505479), UINT64_C(0x0000000000705179), UINT64_C(0x00000000ff601a7b),
  UINT64_C(0x00000000000000b7), UINT64_C(0x0000000001385179), UINT64_C(0x0000000001285879), UINT64_C(0x0000000001585379),
  UINT64_C(0x0000000001685279), UINT64_C(0x00000000ff382a7b), UINT64_C(0x0000000000605279), UINT64_C(0x00000000ff482a7b),
  UINT64_C(0x00000000ffa05a7b), UINT64_C(0x0000000001305279), UINT64_C(0x000000000000922f), UINT64_C(0x00000000000249bd),
  UINT64_C(0x00000000000090bf), UINT64_C(0x000000000000401f), UINT64_C(0x000000000000102f), UINT64_C(0x000000000000820f),
  UINT64_C(0x000000000000020f), UINT64_C(0x000000000000322f), UINT64_C(0x00000000ff90a579), UINT64_C(0x0000000000105179),
  UINT64_C(0x00000000000024bf), UINT64_C(0x000000000000142f), UINT64_C(0x0000000000385379), UINT64_C(0x00000000ff38a079),
  UINT64_C(0x000000000000032f), UINT64_C(0x000000000000430f), UINT64_C(0x0000000000005179), UINT64_C(0x00000000000024bf),
  UINT64_C(0x000000000000142f), UINT64_C(0x0000000000085179), UINT64_C(0x000000000000122f), UINT64_C(0x0000000000305179),
  UINT64_C(0x000000000000012f), UINT64_C(0x000000000000120f), UINT64_C(0x000000000001233d), UINT64_C(0x00000000000032bf),
  UINT64_C(0x000000000000972f), UINT64_C(0x000000000001423d), UINT64_C(0x00000000000024bf), UINT64_C(0x00000000feb8a179),
  UINT64_C(0x000000000000162f), UINT64_C(0x00000000fec0a179), UINT64_C(0x000000000000170f), UINT64_C(0x00000000000008b7),
  UINT64_C(0x00000000ffa0a579), UINT64_C(0x0000000001485079), UINT64_C(0x0000000001285379), UINT64_C(0x0000000001605279),
  UINT64_C(0x0000000001405179), UINT64_C(0x000000000000912f), UINT64_C(0x0000000001505579), UINT64_C(0x00000000000259bd),
  UINT64_C(0x000000000000591f), UINT64_C(0x00000000000098bf), UINT64_C(0x000000000000670f), UINT64_C(0x00000000ff60a579),
  UINT64_C(0x00000000fec8a679), UINT64_C(0x000000000000652f), UINT64_C(0x00000000ff605a7b), UINT64_C(0x000000000000082f),
  UINT64_C(0x000000000000310f), UINT64_C(0x000000000000810f), UINT64_C(0x000000000000212f), UINT64_C(0x00000000ff90a079),
  UINT64_C(0x0000000000280279), UINT64_C(0x00000000000015bf), UINT64_C(0x000000000000252f), UINT64_C(0x0000000000480379),
  UINT64_C(0x00000000ff38a679), UINT64_C(0x000000000000632f), UINT64_C(0x000000000000530f), UINT64_C(0x0000000000180579),
  UINT64_C(0x00000000000012bf), UINT64_C(0x000000000000522f), UINT64_C(0x0000000000200579), UINT64_C(0x000000000000512f),
  UINT64_C(0x0000000000400579), UINT64_C(0x000000000000652f), UINT64_C(0x000000000000510f), UINT64_C(0x000000000001133d),
  UINT64_C(0x00000000000031bf), UINT64_C(0x00000000ff28a879), UINT64_C(0x00000000ff20a379), UINT64_C(0x000000000000382f),
  UINT64_C(0x00000000ff58a679), UINT64_C(0x00000000ff18a379), UINT64_C(0x000000000000362f), UINT64_C(0x00000000ff80a379),
  UINT64_C(0x00000000ff10a579), UINT64_C(0x000000000000532f), UINT64_C(0x00000000ff803a7b), UINT64_C(0x00000000ff30a979),
  UINT64_C(0x00000000fee0a379), UINT64_C(0x000000000000392f), UINT64_C(0x00000000ff78a379), UINT64_C(0x00000000fed0a579),
  UINT64_C(0x000000000000532f), UINT64_C(0x00000000ff783a7b), UINT64_C(0x00000000ff60a379), UINT64_C(0x000000000000732f),
  UINT64_C(0x00000000000037bf), UINT64_C(0x00000000ff48a379), UINT64_C(0x00000000ff38a579), UINT64_C(0x000000000000532f),
  UINT64_C(0x00000000ff483a7b), UINT64_C(0x00000000ff98a379), UINT64_C(0x00000000ffa8a579), UINT64_C(0x00000000ff40a079),
  UINT64_C(0x000000000001213d), UINT64_C(0x00000000000012bf), UINT64_C(0x000000000000860f), UINT64_C(0x00000000ff80a179),
  UINT64_C(0x000000000000160f), UINT64_C(0x000000000000960f), UINT64_C(0x00000000ff78a179), UINT64_C(0x000000000000160f),
  UINT64_C(0x00000000ff48a179), UINT64_C(0x000000000000160f), UINT64_C(0x000000000000760f), UINT64_C(0x000000000000460f),
  UINT64_C(0x000000000000260f), UINT64_C(0x00000000ff88a179), UINT64_C(0x00000000000106ad), UINT64_C(0x00000000ff08a179),
  UINT64_C(0x00000000fed8a261), UINT64_C(0x00000000000106ad), UINT64_C(0x00000000000006bf), UINT64_C(0x0000000200000204),
  UINT64_C(0x00000000ff201a7b), UINT64_C(0x0000000000005461), UINT64_C(0x0000000000045061), UINT64_C(0x00000000000001bc),
  UINT64_C(0x00000000ff884a63), UINT64_C(0x000000000000412c), UINT64_C(0x000000000000210c), UINT64_C(0x0000000000483261),
  UINT64_C(0x000000000000210c), UINT64_C(0x0000000000481363), UINT64_C(0x00000000000004b7), UINT64_C(0x00000000fee8a161),
  UINT64_C(0x0000000000010156), UINT64_C(0x0000000000105479), UINT64_C(0x00000000fef8a179), UINT64_C(0x00000000fef0a261),
  UINT64_C(0x000000000000214c), UINT64_C(0x0000000001410116), UINT64_C(0x00000000ff88a161), UINT64_C(0x00000000013f0116),
  UINT64_C(0x00000000fe30a179), UINT64_C(0x00000000000065bf), UINT64_C(0x000000000000150f), UINT64_C(0x00000000ff98a179),
  UINT64_C(0x0000000000001779), UINT64_C(0x0000000000301861), UINT64_C(0x0000000000a01979), UINT64_C(0x000000000000540f),
  UINT64_C(0x00000000003f0016), UINT64_C(0x00000000ffa8a379), UINT64_C(0x0000000000203179), UINT64_C(0x0000000001483279),
  UINT64_C(0x000000000000120f), UINT64_C(0x0000000000083179), UINT64_C(0x000000000000120f), UINT64_C(0x00000000000006b4),
  UINT64_C(0x00000000000a722d), UINT64_C(0x0000000000483279), UINT64_C(0x00000000000041bf), UINT64_C(0x000000000000210f),
  UINT64_C(0x0000000001603279), UINT64_C(0x000000000000210f), UINT64_C(0x0000000000010816), UINT64_C(0x000000000003913d),
  UINT64_C(0x00000001000006b4), UINT64_C(0x00000000000019bf), UINT64_C(0x00000001000008b4), UINT64_C(0x0000000100330016),
  UINT64_C(0x0000000000203179), UINT64_C(0x0000000001783279), UINT64_C(0x000000000000120f), UINT64_C(0x0000000000083179),
  UINT64_C(0x000000000000120f), UINT64_C(0x00000000000001b4), UINT64_C(0x00000000ffa01a63), UINT64_C(0x00000000000c722d),
  UINT64_C(0x0000000000483279), UINT64_C(0x00000000000041bf), UINT64_C(0x000000000000210f), UINT64_C(0x0000000001903279),
  UINT64_C(0x000000000000210f), UINT64_C(0x0000000000010816), UINT64_C(0x000000000005913d), UINT64_C(0x00000001000006b4),
  UINT64_C(0x00000001000002b4), UINT64_C(0x00000000ffa02a63), UINT64_C(0x00000000000019bf), UINT64_C(0x00000001000008b4),
  UINT64_C(0x00000003002500a6), UINT64_C(0x0000000000203179), UINT64_C(0x0000000001a83279), UINT64_C(0x000000000000120f),
  UINT64_C(0x0000000000083179), UINT64_C(0x000000000000120f), UINT64_C(0x00000000000c722d), UINT64_C(0x0000000000483279),
  UINT64_C(0x00000000000041bf), UINT64_C(0x000000000000210f), UINT64_C(0x0000000001c03279), UINT64_C(0x000000000000210f),
  UINT64_C(0x0000000000010816), UINT64_C(0x000000000005913d), UINT64_C(0x00000002000002b4), UINT64_C(0x00000000ffa02a63),
  UINT64_C(0x00000001000006b4), UINT64_C(0x00000000000019bf), UINT64_C(0x00000001000008b4), UINT64_C(0x00000000ff906a63),
  UINT64_C(0x00000000000006b4), UINT64_C(0x00000000ff88a161), UINT64_C(0x0000000100e70116), UINT64_C(0x0000000000120005),
  UINT64_C(0x00000000000001b4), UINT64_C(0x00000000ff901a63), UINT64_C(0x00000000000006b4), UINT64_C(0x00000000ffa01a63),
  UINT64_C(0x00000000ff88a161), UINT64_C(0x0000000100f10116), UINT64_C(0x00000000004e0005), UINT64_C(0x00000000ff906a63),
  UINT64_C(0x00000000000001b4), UINT64_C(0x00000000ffa01a63), UINT64_C(0x00000000000006b4), UINT64_C(0x00000000ff88a161),
  UINT64_C(0x0000000100d90116), UINT64_C(0x0000000000040005), UINT64_C(0x00000000ff906a63), UINT64_C(0x00000000000006b4),
  UINT64_C(0x00000000ff88a161), UINT64_C(0x0000000100d40116), UINT64_C(0x00000000ffa8a379), UINT64_C(0x0000000000683179),
  UINT64_C(0x0000000001483279), UINT64_C(0x000000000000120f), UINT64_C(0x0000000000083179), UINT64_C(0x000000000000120f),
  UINT64_C(0x00000000000f722d), UINT64_C(0x00000000ffa8a379), UINT64_C(0x0000000000903279), UINT64_C(0x00000000000041bf),
  UINT64_C(0x000000000000210f), UINT64_C(0x0000000001603279), UINT64_C(0x000000000000210f), UINT64_C(0x0000000000010816),
  UINT64_C(0x000000000007913d), UINT64_C(0x00000000000002b4), UINT64_C(0x00000000ffa02a63), UINT64_C(0x00000001000002b4),
  UINT64_C(0x00000000ff902a63), UINT64_C(0x00000001000006b4), UINT64_C(0x00000000000019bf), UINT64_C(0x00000001000008b4),
  UINT64_C(0x0000000100300016), UINT64_C(0x00000000ffa8a379), UINT64_C(0x0000000000683179), UINT64_C(0x0000000001783279),
  UINT64_C(0x000000000000120f), UINT64_C(0x0000000000083179), UINT64_C(0x000000000000120f), UINT64_C(0x00000000000e722d),
  UINT64_C(0x00000000ffa8a379), UINT64_C(0x0000000000903279), UINT64_C(0x00000000000041bf), UINT64_C(0x000000000000210f),
  UINT64_C(0x0000000001903279), UINT64_C(0x000000000000210f), UINT64_C(0x0000000000010816), UINT64_C(0x000000000006913d),
  UINT64_C(0x00000001000002b4), UINT64_C(0x00000000ff902a63), UINT64_C(0x00000001000006b4), UINT64_C(0x00000000ffa02a63),
  UINT64_C(0x00000000000019bf), UINT64_C(0x00000001000008b4), UINT64_C(0x00000003001d00a6), UINT64_C(0x00000000ffa8a379),
  UINT64_C(0x0000000000683179), UINT64_C(0x0000000001a83279), UINT64_C(0x000000000000120f), UINT64_C(0x0000000000083179),
  UINT64_C(0x000000000000120f), UINT64_C(0x00000000000f722d), UINT64_C(0x00000000ffa8a379), UINT64_C(0x0000000000903279),
  UINT64_C(0x00000000000041bf), UINT64_C(0x000000000000210f), UINT64_C(0x0000000001c03279), UINT64_C(0x000000000000210f),
  UINT64_C(0x0000000000010816), UINT64_C(0x000000000007913d), UINT64_C(0x00000002000002b4), UINT64_C(0x00000000ffa02a63),
  UINT64_C(0x00000001000002b4), UINT64_C(0x00000000ff902a63), UINT64_C(0x00000001000006b4), UINT64_C(0x00000000000019bf),
  UINT64_C(0x00000001000008b4), UINT64_C(0x00000000ff88a161), UINT64_C(0x00000003008f01a6), UINT64_C(0x00000000008e0016),
  UINT64_C(0x0000000000050005), UINT64_C(0x00000000ff88a161), UINT64_C(0x0000000200030126), UINT64_C(0x00000000008a0005),
  UINT64_C(0x00000000ff88a161), UINT64_C(0x00000003008801a6), UINT64_C(0x00000000ffa8a379), UINT64_C(0x0000000000b03179),
  UINT64_C(0x0000000001483279), UINT64_C(0x000000000000120f), UINT64_C(0x0000000000083179), UINT64_C(0x000000000000120f),
  UINT64_C(0x00000000000f722d), UINT64_C(0x00000000ffa8a379), UINT64_C(0x0000000000d83279), UINT64_C(0x00000000000041bf),
  UINT64_C(0x000000000000210f), UINT64_C(0x0000000001603279), UINT64_C(0x000000000000210f), UINT64_C(0x0000000000010816),
  UINT64_C(0x000000000007913d), UINT64_C(0x00000000000002b4), UINT64_C(0x00000000ffa02a63), UINT64_C(0x00000002000006b4),
  UINT64_C(0x00000001000002b4), UINT64_C(0x00000000ff902a63), UINT64_C(0x00000000000019bf), UINT64_C(0x00000001000008b4),
  UINT64_C(0x00000002002f00a6), UINT64_C(0x00000000ffa8a379), UINT64_C(0x0000000000b03179), UINT64_C(0x0000000001783279),
  UINT64_C(0x000000000000120f), UINT64_C(0x0000000000083179), UINT64_C(0x000000000000120f), UINT64_C(0x00000000000e722d),
  UINT64_C(0x00000000ffa8a379), UINT64_C(0x0000000000d83279), UINT64_C(0x00000000000041bf), UINT64_C(0x000000000000210f),
  UINT64_C(0x0000000001903279), UINT64_C(0x000000000000210f), UINT64_C(0x0000000000010816), UINT64_C(0x000000000006913d),
  UINT64_C(0x00000002000006b4), UINT64_C(0x00000001000002b4), UINT64_C(0x00000000ff902a63), UINT64_C(0x00000000ffa02a63),
  UINT64_C(0x00000000000019bf), UINT64_C(0x00000001000008b4), UINT64_C(0x00000002001c0016), UINT64_C(0x00000000ffa8a379),
  UINT64_C(0x0000000000b03179), UINT64_C(0x0000000001a83279), UINT64_C(0x000000000000120f), UINT64_C(0x0000000000083179),
  UINT64_C(0x000000000000120f), UINT64_C(0x00000000000f722d), UINT64_C(0x00000000ffa8a379), UINT64_C(0x0000000000d83279),
  UINT64_C(0x00000000000041bf), UINT64_C(0x000000000000210f), UINT64_C(0x0000000001c03279), UINT64_C(0x000000000000210f),
  UINT64_C(0x0000000000010816), UINT64_C(0x000000000007913d), UINT64_C(0x00000002000006b4), UINT64_C(0x00000001000002b4),
  UINT64_C(0x00000000ff902a63), UINT64_C(0x00000002000002b4), UINT64_C(0x00000000ffa02a63), UINT64_C(0x00000000000019bf),
  UINT64_C(0x00000001000008b4), UINT64_C(0x00000000ff88a161), UINT64_C(0x00000004004301a6), UINT64_C(0x0000000000050005),
  UINT64_C(0x00000000ff88a161), UINT64_C(0x0000000300030126), UINT64_C(0x00000000003f0005), UINT64_C(0x00000000ff88a161),
  UINT64_C(0x00000004003d01a6), UINT64_C(0x00000000ffa8a379), UINT64_C(0x0000000000f83179), UINT64_C(0x0000000001483279),
  UINT64_C(0x000000000000120f), UINT64_C(0x0000000000083179), UINT64_C(0x000000000000120f), UINT64_C(0x00000000000f722d),
  UINT64_C(0x00000000ffa8a379), UINT64_C(0x0000000001203279), UINT64_C(0x00000000000041bf), UINT64_C(0x000000000000210f),
  UINT64_C(0x0000000001603279), UINT64_C(0x000000000000210f), UINT64_C(0x0000000000010816), UINT64_C(0x000000000007913d),
  UINT64_C(0x00000000000002b4), UINT64_C(0x00000000ffa02a63), UINT64_C(0x00000003000006b4), UINT64_C(0x00000001000002b4),
  UINT64_C(0x00000000ff902a63), UINT64_C(0x00000000000019bf), UINT64_C(0x00000001000008b4), UINT64_C(0x00000002002600a6),
  UINT64_C(0x00000000ffa8a379), UINT64_C(0x0000000000f83179), UINT64_C(0x0000000001783279), UINT64_C(0x000000000000120f),
  UINT64_C(0x0000000000083179), UINT64_C(0x000000000000120f), UINT64_C(0x00000000000e722d), UINT64_C(0x00000000ffa8a379),
  UINT64_C(0x0000000001203279), UINT64_C(0x00000000000041bf), UINT64_C(0x000000000000210f), UINT64_C(0x0000000001903279),
  UINT64_C(0x000000000000210f), UINT64_C(0x0000000000010816), UINT64_C(0x000000000006913d), UINT64_C(0x00000003000006b4),
  UINT64_C(0x00000001000002b4), UINT64_C(0x00000000ff902a63), UINT64_C(0x00000000ffa02a63), UINT64_C(0x00000000000019bf),
  UINT64_C(0x00000001000008b4), UINT64_C(0x0000000200100016), UINT64_C(0x00000000ffa8a379), UINT64_C(0x0000000000f83179),
  UINT64_C(0x0000000001a83279), UINT64_C(0x000000000000120f), UINT64_C(0x0000000000083179), UINT64_C(0x000000000000120f),
  UINT64_C(0x000000000009722d), UINT64_C(0x00000000ffa8a279), UINT64_C(0x0000000001202179), UINT64_C(0x000000000000140f),
  UINT64_C(0x0000000001c02179), UINT64_C(0x000000000000140f), UINT64_C(0x00000003000001b4), UINT64_C(0x00000002000002b4),
  UINT64_C(0x0000000000060816), UINT64_C(0x00000000000594ad), UINT64_C(0x00000000000094bf), UINT64_C(0x00000000ffa0a261),
  UINT64_C(0x00000000000061bc), UINT64_C(0x00000000ff90a361), UINT64_C(0x00000000000c0316), UINT64_C(0x00000000ff98a379),
  UINT64_C(0x0000000000a0437b), UINT64_C(0x000000000098537b), UINT64_C(0x00000000ff50a479), UINT64_C(0x000000000090437b),
  UINT64_C(0x00000000003c2363), UINT64_C(0x0000000000381363), UINT64_C(0x0000000100000118), UINT64_C(0x0000000100000000),
  UINT64_C(0x000000000030137b), UINT64_C(0x00000000ff20a179), UINT64_C(0x0000000000c41363), UINT64_C(0x00000000ff98a979),
  UINT64_C(0x0000000000309161), UINT64_C(0x00000000000a0156), UINT64_C(0x0000000000089179), UINT64_C(0x000000000050197b),
  UINT64_C(0x0000000000109179), UINT64_C(0x000000000058197b), UINT64_C(0x0000000000189179), UINT64_C(0x000000000060197b),
  UINT64_C(0x00000000000001b7), UINT64_C(0x00000000ff901a7b), UINT64_C(0x00000003000007b4), UINT64_C(0x0000000001950005),
  UINT64_C(0x0000000000349161), UINT64_C(0x00000000ff581a63), UINT64_C(0x0000000000020116), UINT64_C(0x00000000ff68a179),
  UINT64_C(0x00000000ff701a7b), UINT64_C(0x00000190000000b7), UINT64_C(0x0000000000c49161), UINT64_C(0x00000000ff881a7b),
  UINT64_C(0x00000000ff70a779), UINT64_C(0x0000000000b07579), UINT64_C(0x0000000000687479), UINT64_C(0x0000000001c07279),
  UINT64_C(0x0000000000587379), UINT64_C(0x0000000001b87679), UINT64_C(0x0000000001807179), UINT64_C(0x000000000005613d),
  UINT64_C(0x0000000001887879), UINT64_C(0x000000000000180f), UINT64_C(0x00000198000000b7), UINT64_C(0x00000000000001b7),
  UINT64_C(0x00000000000368ad), UINT64_C(0x00000000000071bf), UINT64_C(0x000000000000010f), UINT64_C(0x0000000000001179),
  UINT64_C(0x00000000003c9061), UINT64_C(0x0000000000389661), UINT64_C(0x00000000ff606a7b), UINT64_C(0x000000000000421f),
  UINT64_C(0x00000000ff88a979), UINT64_C(0x000000000000940f), UINT64_C(0x000000000000540f), UINT64_C(0x000000000000431f),
  UINT64_C(0x0000000000c07479), UINT64_C(0x000000000001433d), UINT64_C(0x00000000000034bf), UINT64_C(0x00000000000003b7),
  UINT64_C(0x00000000000292bd), UINT64_C(0x000000000000921f), UINT64_C(0x00000000000023bf), UINT64_C(0x0000000001907279),
  UINT64_C(0x000000000001233d), UINT64_C(0x00000000000032bf), UINT64_C(0x00000000000112bd), UINT64_C(0x00000000000021bf),
  UINT64_C(0x0000000000b87279), UINT64_C(0x00000000000121bd), UINT64_C(0x00000000000012bf), UINT64_C(0x000000000001423d),
  UINT64_C(0x00000000000024bf), UINT64_C(0x0000000000607179), UINT64_C(0x0000000000507279), UINT64_C(0x000000000000121f),
  UINT64_C(0x0000000000e87179), UINT64_C(0x000000000001123d), UINT64_C(0x00000000000021bf), UINT64_C(0x00000000ff901a7b),
  UINT64_C(0x00000000ff780a7b), UINT64_C(0x00000000ff684a7b), UINT64_C(0x0000000000f87179), UINT64_C(0x000000000001123d),
  UINT64_C(0x00000000000021bf), UINT64_C(0x00000000ff502a7b), UINT64_C(0x00000000ffa01a7b), UINT64_C(0x00000000000006b7),
  UINT64_C(0x0000000001387379), UINT64_C(0x0000000001287279), UINT64_C(0x0000000001587179), UINT64_C(0x0000000001307079),
  UINT64_C(0x000000000000902f), UINT64_C(0x0000000001507879), UINT64_C(0x00000000000004b7), UINT64_C(0x00000000000289bd),
  UINT64_C(0x00000000000094bf), UINT64_C(0x000000000000841f), UINT64_C(0x000000000000342f), UINT64_C(0x000000000000200f),
  UINT64_C(0x000000000000400f), UINT64_C(0x000000000000102f), UINT64_C(0x0000000000e07179), UINT64_C(0x0000000000e87479),
  UINT64_C(0x00000000000042bf), UINT64_C(0x000000000000122f), UINT64_C(0x0000000000d87979), UINT64_C(0x000000000000920f),
  UINT64_C(0x0000000000f07379), UINT64_C(0x0000000000f87579), UINT64_C(0x00000000000058bf), UINT64_C(0x000000000000382f),
  UINT64_C(0x000000000000820f), UINT64_C(0x00000000ff90a879), UINT64_C(0x00000000000284bd), UINT64_C(0x000000000000841f),
  UINT64_C(0x00000000000046bf), UINT64_C(0x000000000000022f), UINT64_C(0x000000000000162f), UINT64_C(0x000000000000960f),
  UINT64_C(0x00000000000001b7), UINT64_C(0x00000000000004b7), UINT64_C(0x00000000000285bd), UINT64_C(0x000000000000851f),
  UINT64_C(0x00000000000054bf), UINT64_C(0x000000000000342f), UINT64_C(0x000000000000460f), UINT64_C(0x000000000000062f),
  UINT64_C(0x0000000001687379), UINT64_C(0x000000000000832f), UINT64_C(0x000000000000360f), UINT64_C(0x00000000000126ad),
  UINT64_C(0x00000000000008b7), UINT64_C(0x00000000ff908a7b), UINT64_C(0x00000000ffa0a579), UINT64_C(0x00000000000126ad),
  UINT64_C(0x00000000000026bf), UINT64_C(0x0000000000f87379), UINT64_C(0x0000000000f07279), UINT64_C(0x0000000000e07879),
  UINT64_C(0x0000000000d87479), UINT64_C(0x0000000000e87979), UINT64_C(0x00000000000259bd), UINT64_C(0x000000000000591f),
  UINT64_C(0x00000000000091bf), UINT64_C(0x000000000000812f), UINT64_C(0x000000000000410f), UINT64_C(0x00000000000004b7),
  UINT64_C(0x00000000000253bd), UINT64_C(0x000000000000531f), UINT64_C(0x00000000000034bf), UINT64_C(0x000000000000242f),
  UINT64_C(0x000000000000410f), UINT64_C(0x000000000000012f), UINT64_C(0x0000000001687279), UINT64_C(0x000000000000522f),
  UINT64_C(0x000000000000210f), UINT64_C(0x00000000ff88a979), UINT64_C(0x00000000ff90a279), UINT64_C(0x00000000000161ad),
  UINT64_C(0x00000000000025bf), UINT64_C(0x0000000001107179), UINT64_C(0x00000000ff50a279), UINT64_C(0x000000000001123d),
  UINT64_C(0x00000000000021bf), UINT64_C(0x00000000ff801a7b), UINT64_C(0x00000000ffa05a7b), UINT64_C(0x0000000001207179),
  UINT64_C(0x000000000001123d), UINT64_C(0x00000000000021bf), UINT64_C(0x00000000ff901a7b), UINT64_C(0x00000000000005b7),
  UINT64_C(0x0000000001487379), UINT64_C(0x0000000001287279), UINT64_C(0x0000000001607179), UINT64_C(0x0000000001407479),
  UINT64_C(0x000000000000942f), UINT64_C(0x0000000001507879), UINT64_C(0x00000000000000b7), UINT64_C(0x00000000000289bd),
  UINT64_C(0x00000000000090bf), UINT64_C(0x000000000000801f), UINT64_C(0x000000000000302f), UINT64_C(0x000000000000240f),
  UINT64_C(0x000000000000040f), UINT64_C(0x000000000000142f), UINT64_C(0x0000000001087179), UINT64_C(0x0000000001107979),
  UINT64_C(0x00000000000092bf), UINT64_C(0x000000000000122f), UINT64_C(0x0000000001007879), UINT64_C(0x000000000000820f),
  UINT64_C(0x0000000001187379), UINT64_C(0x0000000001207679), UINT64_C(0x00000000000060bf), UINT64_C(0x000000000000302f),
  UINT64_C(0x000000000000020f), UINT64_C(0x00000000ff80a079), UINT64_C(0x00000000000209bd), UINT64_C(0x000000000000091f),
  UINT64_C(0x00000000000095bf), UINT64_C(0x000000000000422f), UINT64_C(0x000000000000152f), UINT64_C(0x000000000000850f),
  UINT64_C(0x00000000000001b7), UINT64_C(0x00000000000008b7), UINT64_C(0x00000000000206bd), UINT64_C(0x000000000000061f),
  UINT64_C(0x00000000000068bf), UINT64_C(0x000000000000382f), UINT64_C(0x000000000000850f), UINT64_C(0x000000000000452f),
  UINT64_C(0x0000000001687379), UINT64_C(0x000000000000032f), UINT64_C(0x000000000000350f), UINT64_C(0x00000000000125ad),
  UINT64_C(0x00000000000000b7), UINT64_C(0x00000000ff800a7b), UINT64_C(0x00000000ffa8a379), UINT64_C(0x00000000000125ad),
  UINT64_C(0x00000000000025bf), UINT64_C(0x0000000001207379), UINT64_C(0x0000000001187279), UINT64_C(0x0000000001087879),
  UINT64_C(0x0000000001007079), UINT64_C(0x0000000001107979), UINT64_C(0x00000000ff90a679), UINT64_C(0x00000000000269bd),
  UINT64_C(0x000000000000691f), UINT64_C(0x00000000000091bf), UINT64_C(0x00000000ff60a979), UINT64_C(0x0000004800000927),
  UINT64_C(0x000000000000812f), UINT64_C(0x000000000000010f), UINT64_C(0x00000000000000b7), UINT64_C(0x00000000000263bd),
  UINT64_C(0x000000000000631f), UINT64_C(0x00000000000030bf), UINT64_C(0x00000000ff78a879), UINT64_C(0x0000003000000827),
  UINT64_C(0x00000000ff00a379), UINT64_C(0x000000000000930f), UINT64_C(0x000000000000202f), UINT64_C(0x000000000000010f),
  UINT64_C(0x000000000000412f), UINT64_C(0x0000000001687279), UINT64_C(0x000000000000622f), UINT64_C(0x000000000000210f),
  UINT64_C(0x00000000ff98a979), UINT64_C(0x00000000000060bf), UINT64_C(0x00000000000151ad), UINT64_C(0x00000000ff80a079),
  UINT64_C(0x00000000ffa8a679), UINT64_C(0x000000000000860f), UINT64_C(0x00000010000001b7), UINT64_C(0x0000000000083579),
  UINT64_C(0x00000000ff58a461), UINT64_C(0x0000000000040456), UINT64_C(0x0000000000103279), UINT64_C(0x000000000000520f),
  UINT64_C(0x00000008000001b7), UINT64_C(0x00000000000025bf), UINT64_C(0x0000013800000607), UINT64_C(0x00000000000007b4),
  UINT64_C(0x0000000000189279), UINT64_C(0x00000000ff602a7b), UINT64_C(0x0000000000109879), UINT64_C(0x0000000000089279),
  UINT64_C(0x00000000ff782a7b), UINT64_C(0x0000000000289261), UINT64_C(0x0000000000170216), UINT64_C(0x00000000fe20a261),
  UINT64_C(0x0000000100000254), UINT64_C(0x0000000000070256), UINT64_C(0x00000001000007b4), UINT64_C(0x00000001000002b7),
  UINT64_C(0x00000000ff782a7b), UINT64_C(0x00000000ff60a279), UINT64_C(0x0000000100000207), UINT64_C(0x00000000ff602a7b),
  UINT64_C(0x00000000000d0005), UINT64_C(0x00000000fe18a261), UINT64_C(0x000000000008241e), UINT64_C(0x0000000000249261),
  UINT64_C(0x00000000ff78a479), UINT64_C(0x00000000000524ad), UINT64_C(0x00000001000007b4), UINT64_C(0x00000001000002b7),
  UINT64_C(0x00000000ff782a7b), UINT64_C(0x0000000100000807), UINT64_C(0x0000000000030005), UINT64_C(0x00000000ff78a279),
  UINT64_C(0x0000000100000207), UINT64_C(0x00000000ff782a7b), UINT64_C(0x00000000ff408a7b), UINT64_C(0x00000000ff900a7b),
  UINT64_C(0x00000000ff003a7b), UINT64_C(0x00000000000063bf), UINT64_C(0x000000000000130f), UINT64_C(0x00000000000001b7),
  UINT64_C(0x00000000ff70a279), UINT64_C(0x0000000000602879), UINT64_C(0x00000000000004b7), UINT64_C(0x0000000000040815),
  UINT64_C(0xffffffff000004b7), UINT64_C(0x0000003f00020825), UINT64_C(0x000000000000846f), UINT64_C(0xffffffff000004a7),
  UINT64_C(0x00000000ff506a7b), UINT64_C(0x00000000ff585a7b), UINT64_C(0x00000000ff70a279), UINT64_C(0x0000000000682579),
  UINT64_C(0x00000000ff805a7b), UINT64_C(0x00000000000085bf), UINT64_C(0x00000000ffa0a079), UINT64_C(0x000000000000050f),
  UINT64_C(0x0000000000582679), UINT64_C(0x00000000ff306a7b), UINT64_C(0x0000000000502279), UINT64_C(0x0000000000003379),
  UINT64_C(0x00000000ff283a7b), UINT64_C(0x0000000000d0497b), UINT64_C(0x00000000ff68a379), UINT64_C(0x0000000000070015),
  UINT64_C(0xffffffff000001b7), UINT64_C(0x00000000ffa0a479), UINT64_C(0x0000003f00030425), UINT64_C(0x00000000ffa0a479),
  UINT64_C(0x000000000000416f), UINT64_C(0xffffffff000001a7), UINT64_C(0x000000000000816f), UINT64_C(0x00000000ff487a63),
  UINT64_C(0x00000000ff88a479), UINT64_C(0x000000000000430f), UINT64_C(0x00000000000057bf), UINT64_C(0x00000000ff90a079),
  UINT64_C(0x000000000000070f), UINT64_C(0x0000000000d8197b), UINT64_C(0x00000000000004b7), UINT64_C(0x00000000000009b7),
  UINT64_C(0x00000000ff80a179), UINT64_C(0x0000000000050015), UINT64_C(0xffffffff000009b7), UINT64_C(0x0000003f00020025),
  UINT64_C(0x000000000000096f), UINT64_C(0xffffffff000009a7), UINT64_C(0x000000000000596f), UINT64_C(0x000000000000130f),
  UINT64_C(0x00000000000021bf), UINT64_C(0x000000000000711f), UINT64_C(0x00000000ff98a579), UINT64_C(0x0000000000e0957b),
  UINT64_C(0x00000000ff30a079), UINT64_C(0x000000000005721d), UINT64_C(0xffffffff000004b7), UINT64_C(0x0000003f00020125),
  UINT64_C(0x000000000000146f), UINT64_C(0xffffffff000004a7), UINT64_C(0x000000000000746f), UINT64_C(0x00000000ff388a7b),
  UINT64_C(0x000000000000301f), UINT64_C(0x0000000000e8457b), UINT64_C(0x00000000000007b4), UINT64_C(0x00000000ff70a279),
  UINT64_C(0x0000000000582579), UINT64_C(0x00000000000002b4), UINT64_C(0x00000000000003b4), UINT64_C(0x00000000000004b4),
  UINT64_C(0x00000000000009b4), UINT64_C(0x00000000ff68a679), UINT64_C(0x00000000ff80a879), UINT64_C(0x00000000000c0515),
  UINT64_C(0x00000000000064bf), UINT64_C(0x0000001000000467), UINT64_C(0x00000000000003bf), UINT64_C(0x0000001000000367),
  UINT64_C(0x00000000ff80a279), UINT64_C(0x0000001000000267), UINT64_C(0x000000000000523f), UINT64_C(0x000000000000533f),
  UINT64_C(0x000000000000543f), UINT64_C(0x00000000ff88a979), UINT64_C(0x0000001000000967), UINT64_C(0x000000000000593f),
  UINT64_C(0x00000000ff98a579), UINT64_C(0x0000000000fc9563), UINT64_C(0x0000000000f84563), UINT64_C(0x0000000000f43563),
  UINT64_C(0x0000000000f02563), UINT64_C(0x00000000ff60a279), UINT64_C(0x000000000060257b), UINT64_C(0x00000000ff40a279),
  UINT64_C(0x000000000058257b), UINT64_C(0x00000000ff78a279), UINT64_C(0x000000000050257b), UINT64_C(0x00000004000002b4),
  UINT64_C(0x00000000004c2563), UINT64_C(0x00000000ff48a261), UINT64_C(0x0000000000402563), UINT64_C(0x00000000ff00a279),
  UINT64_C(0x0000000000002279), UINT64_C(0x000000000068257b), UINT64_C(0x00000000ff50a279), UINT64_C(0x0000000000002279),
  UINT64_C(0x000000000070257b), UINT64_C(0x00000000ffa8a279), UINT64_C(0x0000000000082279), UINT64_C(0x00000010000003b4),
  UINT64_C(0x0000000000c83563), UINT64_C(0x0000000000c06563), UINT64_C(0x0000000000bc0563), UINT64_C(0x00000000ff80a379),
  UINT64_C(0x0000000000b83563), UINT64_C(0x0000000000b41563), UINT64_C(0x00000000ff90a179), UINT64_C(0x0000000000b01563),
  UINT64_C(0x00000000ffa0a179), UINT64_C(0x0000000000ac1563), UINT64_C(0x00000000ff38a179), UINT64_C(0x0000000000a81563),
  UINT64_C(0x00000000ff28a379), UINT64_C(0x000000000088357b), UINT64_C(0x00000000ff58a179), UINT64_C(0x000000000080157b),
  UINT64_C(0x000000000000130f), UINT64_C(0x000000000000230f), UINT64_C(0x000000000078357b), UINT64_C(0x00000001000001b7),
  UINT64_C(0x00000000ff901a7b), UINT64_C(0x00000000ff98a179), UINT64_C(0x0000000000cc7163), UINT64_C(0x00000000ff90a079),
  UINT64_C(0x0000000000000095)
};

#ifdef __cplusplus
}
#endif

#endif /* ZCVID_REAL_EBPF_VM_H */
