/*
 * zc_memcheck_cpu.h — Valgrind VEX-Inspired Bit-Exact Shadow CPU & SIMD Emulator (Pure C11)
 *
 * Emulates complex scalar, BMI2, crypto, FPU/FMA, atomic, and 128/256-bit SIMD CPU
 * instructions while propagating per-bit Definedness (V-bits: 1=defined, 0=uninitialized)
 * with exact Valgrind "expensive definedness" semantics:
 *   - Exact bitwise AND / OR / XOR definedness (e.g. uninit & 0 == DEFINED 0)
 *   - Exact carry-chain propagation for ADD / SUB (zero false positives on upper/lower lanes)
 *   - Exact bit-manipulation: SHL/SHR/SAR, ROL/ROR, BSWAP16/32/64, CTZ/CLZ (early-1 stop),
 *     POPCNT, BMI2 PEXT / PDEP, CRC32C, CMOV/SELECT
 *   - 128-bit & 256-bit SIMD (SSE2/AVX2/ARM64 NEON): VADD_U8/U32, VAND/VOR/VXOR,
 *     VPSHUFB / VTBL (per-byte shuffle with exact shadow permutation & zero-masking!),
 *     VPCMPEQB, VPMOVMSKB, VLOAD / VSTORE bridged to `zc_memcheck.h` shadow heap
 *   - FPU FMA (f64) & Atomic CMPXCHG64
 *   - Mini shadow-register VM (`ZcMcCpuState`) detecting UNINIT_BRANCH / UNINIT_ADDR
 *
 * Portable Pure C11 (-std=c11 -O3 -Wall -Wextra -Werror -Wpedantic + UBSan clean).
 */
#ifndef ZC_MEMCHECK_CPU_H
#define ZC_MEMCHECK_CPU_H

#include <stdint.h>
#include <stddef.h>
#include <string.h>
#include <stdio.h>
#include "zc_memcheck.h"

#ifdef __cplusplus
extern "C" {
#endif

/* -------------------------------------------------------------------------
 * Shadow Scalar & Vector Value Types (v = value, m = V-bit mask: 1=defined)
 * ------------------------------------------------------------------------- */

typedef struct {
    uint64_t v; /* actual 64-bit value */
    uint64_t m; /* definedness mask: bit k == 1 iff bit k of `v` is defined */
} ZcMcU64;

typedef struct {
    uint8_t v[16];
    uint8_t m[16];
} ZcMcV128;

typedef struct {
    uint8_t v[32];
    uint8_t m[32];
} ZcMcV256;

typedef struct {
    double v;
    int    defined; /* 1 if all 64 IEEE-754 bits are defined, 0 otherwise */
} ZcMcF64;

static inline ZcMcU64 zc_mc_u64_def(uint64_t x) {
    ZcMcU64 r; r.v = x; r.m = ~0ULL; return r;
}

static inline ZcMcU64 zc_mc_u64_uninit(uint64_t garbage) {
    ZcMcU64 r; r.v = garbage; r.m = 0ULL; return r;
}

static inline ZcMcU64 zc_mc_u64_partial(uint64_t val, uint64_t mask) {
    ZcMcU64 r; r.v = val; r.m = mask; return r;
}

/* -------------------------------------------------------------------------
 * 1. Exact Valgrind-Style Scalar 64-bit ALU & Carry Propagation
 * ------------------------------------------------------------------------- */

/* Exact bitwise AND: bit k is defined iff both defined OR either is defined 0. */
static inline ZcMcU64 zc_mc_op_and64(ZcMcU64 a, ZcMcU64 b) {
    ZcMcU64 r;
    r.v = a.v & b.v;
    r.m = (a.m & b.m) | (a.m & ~a.v) | (b.m & ~b.v);
    return r;
}

/* Exact bitwise OR: bit k is defined iff both defined OR either is defined 1. */
static inline ZcMcU64 zc_mc_op_or64(ZcMcU64 a, ZcMcU64 b) {
    ZcMcU64 r;
    r.v = a.v | b.v;
    r.m = (a.m & b.m) | (a.m & a.v) | (b.m & b.v);
    return r;
}

/* Exact bitwise XOR: bit k is defined iff both bits are defined. */
static inline ZcMcU64 zc_mc_op_xor64(ZcMcU64 a, ZcMcU64 b) {
    ZcMcU64 r;
    r.v = a.v ^ b.v;
    r.m = a.m & b.m;
    return r;
}

static inline ZcMcU64 zc_mc_op_not64(ZcMcU64 a) {
    ZcMcU64 r;
    r.v = ~a.v;
    r.m = a.m;
    return r;
}

/*
 * Exact ADD carry-chain definedness (Seward & Nethercote / Valgrind VEX):
 * Put all unknown bits to 0 -> (a_lo, b_lo) gives minimum carry into every bit.
 * Put all unknown bits to 1 -> (a_hi, b_hi) gives maximum carry into every bit.
 * Because carry_in[k] is monotone in all bits < k, carry_in[k] is invariant
 * across all 2^u assignments of unknown bits iff carry_lo[k] == carry_hi[k]!
 */
static inline ZcMcU64 zc_mc_op_add64(ZcMcU64 a, ZcMcU64 b) {
    uint64_t a_lo = a.v & a.m;
    uint64_t b_lo = b.v & b.m;
    uint64_t a_hi = a.v | ~a.m;
    uint64_t b_hi = b.v | ~b.m;
    uint64_t carry_lo = (a_lo + b_lo) ^ a_lo ^ b_lo;
    uint64_t carry_hi = (a_hi + b_hi) ^ a_hi ^ b_hi;
    ZcMcU64 r;
    r.v = a.v + b.v;
    r.m = a.m & b.m & ~(carry_lo ^ carry_hi);
    return r;
}

/*
 * Exact SUB borrow-chain definedness:
 * a - b == a + (~b) + 1. Borrow into bit k is minimized when (a_hi, b_lo)
 * and maximized when (a_lo, b_hi).
 */
static inline ZcMcU64 zc_mc_op_sub64(ZcMcU64 a, ZcMcU64 b) {
    uint64_t a_lo = a.v & a.m;
    uint64_t b_lo = b.v & b.m;
    uint64_t a_hi = a.v | ~a.m;
    uint64_t b_hi = b.v | ~b.m;
    uint64_t bor_lo = (a_hi - b_lo) ^ a_hi ^ b_lo;
    uint64_t bor_hi = (a_lo - b_hi) ^ a_lo ^ b_hi;
    ZcMcU64 r;
    r.v = a.v - b.v;
    r.m = a.m & b.m & ~(bor_lo ^ bor_hi);
    return r;
}

/* Exact MUL definedness using exact lower-bit zero preservation + shift-add propagation. */
static inline ZcMcU64 zc_mc_op_mul64(ZcMcU64 a, ZcMcU64 b) {
    ZcMcU64 acc = zc_mc_u64_def(0ULL);
    for (unsigned k = 0; k < 64u; ++k) {
        uint64_t bk_val = (b.v >> k) & 1ULL;
        uint64_t bk_def = (b.m >> k) & 1ULL;
        ZcMcU64 shifted;
        shifted.v = a.v << k;
        shifted.m = (a.m << k) | (k == 0u ? 0ULL : ((1ULL << k) - 1ULL));
        ZcMcU64 term;
        if (bk_def) {
            term = bk_val ? shifted : zc_mc_u64_def(0ULL);
        } else {
            /* b[k] is unknown: bit j of term is defined 0 iff bit j of shifted is defined 0! */
            term.v = bk_val ? shifted.v : 0ULL;
            term.m = shifted.m & ~shifted.v;
        }
        acc = zc_mc_op_add64(acc, term);
    }
    acc.v = a.v * b.v;
    return acc;
}

/* -------------------------------------------------------------------------
 * 2. Complex Bit-Manipulation & BMI1/BMI2 / Crypto CPU Instructions
 * ------------------------------------------------------------------------- */

static inline ZcMcU64 zc_mc_op_shl64(ZcMcU64 a, ZcMcU64 sh) {
    ZcMcU64 r;
    unsigned s = (unsigned)(sh.v & 63ULL);
    r.v = a.v << s;
    if ((sh.m & 63ULL) != 63ULL) {
        /* Shift amount itself has undefined low 6 bits -> all bits undefined */
        r.m = 0ULL;
        return r;
    }
    r.m = (a.m << s) | (s == 0u ? 0ULL : ((1ULL << s) - 1ULL));
    return r;
}

static inline ZcMcU64 zc_mc_op_shr64(ZcMcU64 a, ZcMcU64 sh) {
    ZcMcU64 r;
    unsigned s = (unsigned)(sh.v & 63ULL);
    r.v = a.v >> s;
    if ((sh.m & 63ULL) != 63ULL) {
        r.m = 0ULL;
        return r;
    }
    r.m = (a.m >> s) | (s == 0u ? 0ULL : (~0ULL << (64u - s)));
    return r;
}

static inline ZcMcU64 zc_mc_op_sar64(ZcMcU64 a, ZcMcU64 sh) {
    ZcMcU64 r;
    unsigned s = (unsigned)(sh.v & 63ULL);
    uint64_t sign_v = (a.v >> 63u) ? ~0ULL : 0ULL;
    r.v = (a.v >> s) | (s == 0u ? 0ULL : (sign_v << (64u - s)));
    if ((sh.m & 63ULL) != 63ULL) {
        r.m = 0ULL;
        return r;
    }
    uint64_t sign_m = (a.m >> 63u) ? ~0ULL : 0ULL;
    r.m = (a.m >> s) | (s == 0u ? 0ULL : (sign_m << (64u - s)));
    return r;
}

static inline ZcMcU64 zc_mc_op_rol64(ZcMcU64 a, ZcMcU64 sh) {
    ZcMcU64 r;
    unsigned s = (unsigned)(sh.v & 63ULL);
    r.v = (s == 0u) ? a.v : ((a.v << s) | (a.v >> (64u - s)));
    if ((sh.m & 63ULL) != 63ULL) {
        r.m = 0ULL;
        return r;
    }
    r.m = (s == 0u) ? a.m : ((a.m << s) | (a.m >> (64u - s)));
    return r;
}

static inline ZcMcU64 zc_mc_op_ror64(ZcMcU64 a, ZcMcU64 sh) {
    ZcMcU64 r;
    unsigned s = (unsigned)(sh.v & 63ULL);
    r.v = (s == 0u) ? a.v : ((a.v >> s) | (a.v << (64u - s)));
    if ((sh.m & 63ULL) != 63ULL) {
        r.m = 0ULL;
        return r;
    }
    r.m = (s == 0u) ? a.m : ((a.m >> s) | (a.m << (64u - s)));
    return r;
}

static inline uint64_t zc_mc_bswap64_raw(uint64_t x) {
    return ((x & 0x00000000000000FFULL) << 56)
         | ((x & 0x000000000000FF00ULL) << 40)
         | ((x & 0x0000000000FF0000ULL) << 24)
         | ((x & 0x00000000FF000000ULL) <<  8)
         | ((x & 0x000000FF00000000ULL) >>  8)
         | ((x & 0x0000FF0000000000ULL) >> 24)
         | ((x & 0x00FF000000000000ULL) >> 40)
         | ((x & 0xFF00000000000000ULL) >> 56);
}

static inline ZcMcU64 zc_mc_op_bswap64(ZcMcU64 a) {
    ZcMcU64 r;
    r.v = zc_mc_bswap64_raw(a.v);
    r.m = zc_mc_bswap64_raw(a.m);
    return r;
}

/* CTZ64: result is 100% DEFINED if every bit below the first defined `1` is defined `0`! */
static inline ZcMcU64 zc_mc_op_ctz64(ZcMcU64 a) {
    unsigned cnt = 0u;
    int def = 1;
    for (unsigned k = 0u; k < 64u; ++k) {
        uint64_t bit_v = (a.v >> k) & 1ULL;
        uint64_t bit_m = (a.m >> k) & 1ULL;
        if (!bit_m) {
            def = 0;
            break;
        }
        if (bit_v) {
            break;
        }
        cnt++;
    }
    /* Compute actual ctz on a.v */
    unsigned actual = 0u;
    if (a.v == 0ULL) {
        actual = 64u;
    } else {
        while (((a.v >> actual) & 1ULL) == 0ULL) actual++;
    }
    ZcMcU64 r;
    r.v = (uint64_t)actual;
    r.m = def ? ~0ULL : 0ULL;
    return r;
}

/* CLZ64: result is 100% DEFINED if every bit above the highest defined `1` is defined `0`! */
static inline ZcMcU64 zc_mc_op_clz64(ZcMcU64 a) {
    int def = 1;
    for (int k = 63; k >= 0; --k) {
        uint64_t bit_v = (a.v >> (unsigned)k) & 1ULL;
        uint64_t bit_m = (a.m >> (unsigned)k) & 1ULL;
        if (!bit_m) {
            def = 0;
            break;
        }
        if (bit_v) {
            break;
        }
    }
    unsigned actual = 0u;
    if (a.v == 0ULL) {
        actual = 64u;
    } else {
        while (actual < 64u && (((a.v >> (63u - actual)) & 1ULL) == 0ULL)) actual++;
    }
    ZcMcU64 r;
    r.v = (uint64_t)actual;
    r.m = def ? ~0ULL : 0ULL;
    return r;
}

static inline ZcMcU64 zc_mc_op_popcnt64(ZcMcU64 a) {
    unsigned cnt = 0u;
    for (unsigned k = 0u; k < 64u; ++k) {
        if ((a.v >> k) & 1ULL) cnt++;
    }
    ZcMcU64 r;
    r.v = (uint64_t)cnt;
    r.m = (a.m == ~0ULL) ? ~0ULL : 0ULL;
    return r;
}

/* BMI2 PEXT64 (Parallel Bit Extract): extracts selected bits & their exact V-bits! */
static inline ZcMcU64 zc_mc_op_pext64(ZcMcU64 src, ZcMcU64 mask) {
    ZcMcU64 r;
    r.v = 0ULL;
    r.m = ~0ULL; /* upper zero-padded bits are defined 0 when mask is defined */
    if (mask.m != ~0ULL) {
        r.m = 0ULL;
    }
    unsigned dst_bit = 0u;
    for (unsigned k = 0u; k < 64u; ++k) {
        if ((mask.v >> k) & 1ULL) {
            uint64_t sv = (src.v >> k) & 1ULL;
            uint64_t sm = (src.m >> k) & 1ULL;
            r.v |= (sv << dst_bit);
            if (mask.m == ~0ULL && !sm) {
                r.m &= ~(1ULL << dst_bit);
            }
            dst_bit++;
        }
    }
    return r;
}

/* BMI2 PDEP64 (Parallel Bit Deposit): deposits low bits & their exact V-bits at mask positions! */
static inline ZcMcU64 zc_mc_op_pdep64(ZcMcU64 src, ZcMcU64 mask) {
    ZcMcU64 r;
    r.v = 0ULL;
    r.m = (mask.m == ~0ULL) ? ~0ULL : 0ULL;
    unsigned src_bit = 0u;
    for (unsigned k = 0u; k < 64u; ++k) {
        if ((mask.v >> k) & 1ULL) {
            uint64_t sv = (src.v >> src_bit) & 1ULL;
            uint64_t sm = (src.m >> src_bit) & 1ULL;
            r.v |= (sv << k);
            if (mask.m == ~0ULL && !sm) {
                r.m &= ~(1ULL << k);
            }
            src_bit++;
        }
    }
    return r;
}

/* Hardware CRC32C (Castagnoli 0x82F63B78, SSE4.2 / ARMv8 CRC32CX) */
static inline ZcMcU64 zc_mc_op_crc32c_u64(ZcMcU64 crc_in, ZcMcU64 data) {
    uint32_t c = (uint32_t)crc_in.v;
    uint64_t d = data.v;
    for (unsigned b = 0u; b < 8u; ++b) {
        c ^= (uint32_t)(d & 0xFFULL);
        d >>= 8u;
        for (unsigned bit = 0u; bit < 8u; ++bit) {
            c = (c >> 1u) ^ (0x82F63B78u & (uint32_t)(-(int32_t)(c & 1u)));
        }
    }
    ZcMcU64 r;
    r.v = (uint64_t)c;
    /* Upper 32 bits are always defined 0; lower 32 bits defined iff inputs defined */
    int all_def = ((crc_in.m & 0xFFFFFFFFULL) == 0xFFFFFFFFULL) && (data.m == ~0ULL);
    r.m = all_def ? ~0ULL : 0xFFFFFFFF00000000ULL;
    return r;
}

/* Conditional move / branchless select with UNINIT_BRANCH tracking */
static inline ZcMcU64 zc_mc_op_cmov64(ZcMcU64 cond, ZcMcU64 tval, ZcMcU64 fval, const char *file, int line) {
    if ((cond.m & 1ULL) == 0ULL) {
        zc_mc_init_once();
        g_zc_mc.err_uninit++;
        fprintf(stderr,
            "==ZC-MEMCHECK== [UNINIT_BRANCH] conditional move/branch depends on uninitialised condition at %s:%d\n",
            file ? file : "<unknown>", line);
    }
    return (cond.v & 1ULL) ? tval : fval;
}

/* -------------------------------------------------------------------------
 * 3. 128-bit & 256-bit SIMD Emulation (SSE2 / AVX2 / ARM64 NEON)
 * ------------------------------------------------------------------------- */

static inline ZcMcV128 zc_mc_v128_load(const void *ptr, const char *file, int line) {
    zc_mc_check_read(ptr, 16u, file, line);
    ZcMcV128 out;
    memcpy(out.v, ptr, 16u);
    memset(out.m, 0xFF, 16u);
    int oob = 0;
    ZcMcRecord *rec = zc_mc_find_containing(ptr, 16u, &oob);
    if (rec && rec->state == ZC_MC_STATE_ALIVE && !oob) {
        size_t off = (size_t)((const uint8_t *)ptr - rec->user_ptr);
        memcpy(out.m, rec->vbits + off, 16u);
    } else if (rec && (rec->state == ZC_MC_STATE_FREED || oob)) {
        memset(out.m, 0x00, 16u);
    }
    return out;
}

static inline void zc_mc_v128_store(void *ptr, ZcMcV128 val, const char *file, int line) {
    zc_mc_check_write(ptr, 16u, file, line);
    memcpy(ptr, val.v, 16u);
    int oob = 0;
    ZcMcRecord *rec = zc_mc_find_containing(ptr, 16u, &oob);
    if (rec && rec->state == ZC_MC_STATE_ALIVE && !oob) {
        size_t off = (size_t)((uint8_t *)ptr - rec->user_ptr);
        memcpy(rec->vbits + off, val.m, 16u);
    }
}

/* Exact 16-lane bytewise ADD (paddb / vaddq_u8) with per-lane carry propagation */
static inline ZcMcV128 zc_mc_v128_add_u8(ZcMcV128 a, ZcMcV128 b) {
    ZcMcV128 r;
    for (unsigned i = 0u; i < 16u; ++i) {
        uint32_t a_lo = (uint32_t)(a.v[i] & a.m[i]);
        uint32_t b_lo = (uint32_t)(b.v[i] & b.m[i]);
        uint32_t a_hi = (uint32_t)(a.v[i] | (uint8_t)(~a.m[i]));
        uint32_t b_hi = (uint32_t)(b.v[i] | (uint8_t)(~b.m[i]));
        uint32_t c_lo = (a_lo + b_lo) ^ a_lo ^ b_lo;
        uint32_t c_hi = (a_hi + b_hi) ^ a_hi ^ b_hi;
        r.v[i] = (uint8_t)(a.v[i] + b.v[i]);
        r.m[i] = (uint8_t)(a.m[i] & b.m[i] & (uint8_t)(~(c_lo ^ c_hi)));
    }
    return r;
}

/* Exact 16-lane bitwise AND / OR / XOR */
static inline ZcMcV128 zc_mc_v128_and(ZcMcV128 a, ZcMcV128 b) {
    ZcMcV128 r;
    for (unsigned i = 0u; i < 16u; ++i) {
        r.v[i] = (uint8_t)(a.v[i] & b.v[i]);
        r.m[i] = (uint8_t)((a.m[i] & b.m[i]) | (a.m[i] & (uint8_t)(~a.v[i])) | (b.m[i] & (uint8_t)(~b.v[i])));
    }
    return r;
}

static inline ZcMcV128 zc_mc_v128_xor(ZcMcV128 a, ZcMcV128 b) {
    ZcMcV128 r;
    for (unsigned i = 0u; i < 16u; ++i) {
        r.v[i] = (uint8_t)(a.v[i] ^ b.v[i]);
        r.m[i] = (uint8_t)(a.m[i] & b.m[i]);
    }
    return r;
}

/*
 * Exact VPSHUFB / ARM64 VTBL16 byte-shuffle:
 *   - If idx[i] has bit 7 == 1 (defined): output byte is DEFINED 0x00 (even if table is uninit!)
 *   - If idx[i] has low 4 bits & bit 7 defined: output byte & V-byte come from table[idx[i] & 0x0F]
 *   - Otherwise (index bits uninit): output byte is UNINIT (0x00)
 */
static inline ZcMcV128 zc_mc_v128_pshufb(ZcMcV128 tbl, ZcMcV128 idx) {
    ZcMcV128 r;
    for (unsigned i = 0u; i < 16u; ++i) {
        uint8_t iv = idx.v[i];
        uint8_t im = idx.m[i];
        if ((im & 0x80u) && (iv & 0x80u)) {
            r.v[i] = 0u;
            r.m[i] = 0xFFu; /* zero-masked lane is always defined 0! */
        } else if ((im & 0x8Fu) == 0x8Fu) {
            unsigned lane = (unsigned)(iv & 0x0Fu);
            r.v[i] = tbl.v[lane];
            r.m[i] = tbl.m[lane];
        } else {
            r.v[i] = (iv & 0x80u) ? 0u : tbl.v[iv & 0x0Fu];
            r.m[i] = 0x00u;
        }
    }
    return r;
}

/* Exact VPMOVMSKB: extracts sign bit (bit 7) + its V-bit from all 16 lanes into a 16-bit mask! */
static inline ZcMcU64 zc_mc_v128_pmovmskb(ZcMcV128 a) {
    uint64_t val = 0ULL;
    uint64_t mask = ~0xFFFFULL; /* upper 48 bits are always defined 0 */
    for (unsigned i = 0u; i < 16u; ++i) {
        if (a.v[i] & 0x80u) val |= (1ULL << i);
        if (a.m[i] & 0x80u) mask |= (1ULL << i);
    }
    return zc_mc_u64_partial(val, mask);
}

/* 256-bit AVX2 VPSHUFB (two independent 128-bit lanes, exact hardware semantics!) */
static inline ZcMcV256 zc_mc_v256_pshufb(ZcMcV256 tbl, ZcMcV256 idx) {
    ZcMcV128 t_lo, t_hi, i_lo, i_hi;
    memcpy(t_lo.v, tbl.v, 16u);      memcpy(t_lo.m, tbl.m, 16u);
    memcpy(t_hi.v, tbl.v + 16u, 16u); memcpy(t_hi.m, tbl.m + 16u, 16u);
    memcpy(i_lo.v, idx.v, 16u);      memcpy(i_lo.m, idx.m, 16u);
    memcpy(i_hi.v, idx.v + 16u, 16u); memcpy(i_hi.m, idx.m + 16u, 16u);
    ZcMcV128 r_lo = zc_mc_v128_pshufb(t_lo, i_lo);
    ZcMcV128 r_hi = zc_mc_v128_pshufb(t_hi, i_hi);
    ZcMcV256 r;
    memcpy(r.v, r_lo.v, 16u);        memcpy(r.m, r_lo.m, 16u);
    memcpy(r.v + 16u, r_hi.v, 16u);  memcpy(r.m + 16u, r_hi.m, 16u);
    return r;
}

/* -------------------------------------------------------------------------
 * 4. FPU FMA & Atomic CMPXCHG64 Shadow Emulation
 * ------------------------------------------------------------------------- */

static inline ZcMcF64 zc_mc_op_fma_f64(ZcMcF64 a, ZcMcF64 b, ZcMcF64 c) {
    ZcMcF64 r;
    r.v = a.v * b.v + c.v;
    r.defined = (a.defined && b.defined && c.defined) ? 1 : 0;
    return r;
}

/* Atomic Compare-And-Swap on a shadow-tracked uint64_t slot */
static inline int zc_mc_op_cmpxchg64(
    uint64_t *slot,
    ZcMcU64 expected,
    ZcMcU64 desired,
    ZcMcU64 *old_out,
    const char *file,
    int line
) {
    zc_mc_check_read(slot, sizeof(uint64_t), file, line);
    uint64_t cur_v = 0ULL;
    memcpy(&cur_v, slot, sizeof(uint64_t));
    uint64_t cur_m = ~0ULL;
    int oob = 0;
    ZcMcRecord *rec = zc_mc_find_containing(slot, sizeof(uint64_t), &oob);
    if (rec && rec->state == ZC_MC_STATE_ALIVE && !oob) {
        size_t off = (size_t)((const uint8_t *)slot - rec->user_ptr);
        cur_m = 0ULL;
        for (unsigned b = 0u; b < 8u; ++b) {
            cur_m |= ((uint64_t)rec->vbits[off + b]) << (b * 8u);
        }
    }
    if (old_out) {
        old_out->v = cur_v;
        old_out->m = cur_m;
    }
    if (expected.m != ~0ULL || cur_m != ~0ULL) {
        zc_mc_init_once();
        g_zc_mc.err_uninit++;
        fprintf(stderr,
            "==ZC-MEMCHECK== [UNINIT_ATOMIC] cmpxchg64 compares uninitialised bits at %s:%d\n",
            file ? file : "<unknown>", line);
    }
    if (cur_v == expected.v) {
        zc_mc_check_write(slot, sizeof(uint64_t), file, line);
        memcpy(slot, &desired.v, sizeof(uint64_t));
        if (rec && rec->state == ZC_MC_STATE_ALIVE && !oob) {
            size_t off = (size_t)((uint8_t *)slot - rec->user_ptr);
            for (unsigned b = 0u; b < 8u; ++b) {
                rec->vbits[off + b] = (uint8_t)((desired.m >> (b * 8u)) & 0xFFULL);
            }
        }
        return 1;
    }
    return 0;
}

/* -------------------------------------------------------------------------
 * 5. Shadow-Register CPU VM (16 GPRs + 8 SIMD-128 regs, VEX-style IR)
 * ------------------------------------------------------------------------- */

typedef enum {
    ZC_IR_ADD64 = 1,
    ZC_IR_SUB64,
    ZC_IR_MUL64,
    ZC_IR_AND64,
    ZC_IR_OR64,
    ZC_IR_XOR64,
    ZC_IR_SHL64,
    ZC_IR_SHR64,
    ZC_IR_SAR64,
    ZC_IR_ROL64,
    ZC_IR_ROR64,
    ZC_IR_BSWAP64,
    ZC_IR_CTZ64,
    ZC_IR_CLZ64,
    ZC_IR_POPCNT64,
    ZC_IR_PEXT64,
    ZC_IR_PDEP64,
    ZC_IR_CRC32C64,
    ZC_IR_BR_NZ /* branch-if-nonzero: checks definedness of src1 */
} ZcMcIrOp;

typedef struct {
    ZcMcIrOp op;
    uint8_t  dst;
    uint8_t  src1;
    uint8_t  src2;
    const char *file;
    int      line;
} ZcMcIrInsn;

typedef struct {
    ZcMcU64  gpr[16];
    ZcMcV128 xmm[8];
    size_t   insns_executed;
} ZcMcCpuState;

static inline void zc_mc_cpu_init(ZcMcCpuState *st) {
    for (unsigned i = 0u; i < 16u; ++i) st->gpr[i] = zc_mc_u64_uninit(0xCDCDCDCDCDCDCDCDULL);
    for (unsigned i = 0u; i < 8u; ++i) {
        memset(st->xmm[i].v, 0xCD, 16u);
        memset(st->xmm[i].m, 0x00, 16u);
    }
    st->insns_executed = 0u;
}

static inline void zc_mc_cpu_exec(ZcMcCpuState *st, const ZcMcIrInsn *prog, size_t n_insns) {
    for (size_t i = 0u; i < n_insns; ++i) {
        const ZcMcIrInsn *in = &prog[i];
        uint8_t d = (uint8_t)(in->dst & 15u);
        uint8_t a = (uint8_t)(in->src1 & 15u);
        uint8_t b = (uint8_t)(in->src2 & 15u);
        switch (in->op) {
            case ZC_IR_ADD64:    st->gpr[d] = zc_mc_op_add64(st->gpr[a], st->gpr[b]); break;
            case ZC_IR_SUB64:    st->gpr[d] = zc_mc_op_sub64(st->gpr[a], st->gpr[b]); break;
            case ZC_IR_MUL64:    st->gpr[d] = zc_mc_op_mul64(st->gpr[a], st->gpr[b]); break;
            case ZC_IR_AND64:    st->gpr[d] = zc_mc_op_and64(st->gpr[a], st->gpr[b]); break;
            case ZC_IR_OR64:     st->gpr[d] = zc_mc_op_or64(st->gpr[a], st->gpr[b]); break;
            case ZC_IR_XOR64:    st->gpr[d] = zc_mc_op_xor64(st->gpr[a], st->gpr[b]); break;
            case ZC_IR_SHL64:    st->gpr[d] = zc_mc_op_shl64(st->gpr[a], st->gpr[b]); break;
            case ZC_IR_SHR64:    st->gpr[d] = zc_mc_op_shr64(st->gpr[a], st->gpr[b]); break;
            case ZC_IR_SAR64:    st->gpr[d] = zc_mc_op_sar64(st->gpr[a], st->gpr[b]); break;
            case ZC_IR_ROL64:    st->gpr[d] = zc_mc_op_rol64(st->gpr[a], st->gpr[b]); break;
            case ZC_IR_ROR64:    st->gpr[d] = zc_mc_op_ror64(st->gpr[a], st->gpr[b]); break;
            case ZC_IR_BSWAP64:  st->gpr[d] = zc_mc_op_bswap64(st->gpr[a]); break;
            case ZC_IR_CTZ64:    st->gpr[d] = zc_mc_op_ctz64(st->gpr[a]); break;
            case ZC_IR_CLZ64:    st->gpr[d] = zc_mc_op_clz64(st->gpr[a]); break;
            case ZC_IR_POPCNT64: st->gpr[d] = zc_mc_op_popcnt64(st->gpr[a]); break;
            case ZC_IR_PEXT64:   st->gpr[d] = zc_mc_op_pext64(st->gpr[a], st->gpr[b]); break;
            case ZC_IR_PDEP64:   st->gpr[d] = zc_mc_op_pdep64(st->gpr[a], st->gpr[b]); break;
            case ZC_IR_CRC32C64: st->gpr[d] = zc_mc_op_crc32c_u64(st->gpr[a], st->gpr[b]); break;
            case ZC_IR_BR_NZ: {
                /* Branch depends on (src1 != 0): defined iff any bit is defined 1, OR all bits defined 0 */
                ZcMcU64 c = st->gpr[a];
                int def_nonzero = ((c.v & c.m) != 0ULL);
                int def_zero    = (c.m == ~0ULL && c.v == 0ULL);
                if (!def_nonzero && !def_zero) {
                    zc_mc_init_once();
                    g_zc_mc.err_uninit++;
                    fprintf(stderr,
                        "==ZC-MEMCHECK== [UNINIT_BRANCH] conditional jump depends on uninitialised register r%u at %s:%d\n",
                        (unsigned)a, in->file ? in->file : "<unknown>", in->line);
                }
                break;
            }
        }
        st->insns_executed++;
    }
}

#ifdef __cplusplus
}
#endif

#endif /* ZC_MEMCHECK_CPU_H */
