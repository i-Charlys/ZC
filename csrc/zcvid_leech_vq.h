/*
 * zcvid_leech_vq.h — ZC Zero-Malloc Leech Lattice (Lambda_24) 24D Vector Quantizer
 *                    & Exact Extended Binary Golay Code G_24 ([24, 12, 8]).
 *
 * Inspired by `mathinc_sphere_packing_8_24` (Viazovska dim 8 & 24, GolayConcrete)
 * and `anthropic_lattices` (IsLeechWord / √8 * Lambda_24 characterization).
 *
 * Strictly ISO C11 header-only runtime:
 *   - ZERO dynamic heap allocation (0 malloc/calloc/realloc/free, 0 <stdlib.h>)
 *   - ZERO <math.h> / -lm dependency (self-contained IEEE-754 bit helpers)
 *   - ZERO POSIX-only headers, ZERO __int128, ZERO 0b literals, ZERO GNU extensions, ZERO VLAs
 *   - Strict-aliasing-safe (memcpy / byte shifts only, no raw pointer casts)
 *   - Stack-usage safe (-Wstack-usage=65536), -Wconversion -Wsign-conversion -Wpedantic clean
 *   - Portable to GCC, Clang, MSVC, MinGW on ARM64 & x86-64
 *
 * TRUST BOUNDARY (HONEST SEPARATION):
 *   - Mathematically PROVED in `lean4/ZcvidLeechLatticeCert.lean` (Pure Lean 4.36.0 Core,
 *     0 Mathlib, 0 sorry, 0 native_decide, axioms <= {propext, Classical.choice, Quot.sound}):
 *       * Canonical Paley-11 bordered circulant 12x12 parity matrix B (identical bit-for-bit
 *         to ZC_GOLAY_B below): generator self-orthogonality G * G^T = 0 (mod 2),
 *         doubly-even property (4 | wt(c) for all 4096 codewords), exact minimum distance
 *         d_min = 8, exact weight enumerator (1, 759, 2576, 759, 1), and 3-error unique
 *         decoding radius.
 *       * Leech lattice Lambda_24 (scaled by sqrt(8)): even-norm theorem (16 | sum x_i^2),
 *         integral inner-product theorem (8 | sum x_i y_i), no-roots theorem (sum x_i^2 != 16),
 *         exact kissing number 1104 + 97152 + 98304 = 196560, exact membership & norm-32 of
 *         all three minimal-shell shapes (Type-2, Type-3, Type-4), and pair-24 bijection.
 *   - Empirically VERIFIED by `csrc/test_leech_vq.c` (CTest + UBSan + --wrap=malloc):
 *       * C11 encoding/decoding/GEMV/uBF14 arithmetic, exhaustive 4096 Golay codeword &
 *         2325 3-error correction checks, exhaustive 196,560 minimal-vector bijection &
 *         exact Leech membership checks, and honest Gaussian distortion vs E8-240 & FP32.
 *
 * TRUE EFFECTIVE BIT-BUDGET HONESTY:
 *   All three storage modes account for EVERY bit (codes + block scales + row scales):
 *     - Mode 0 (`ZC_LEECH_MODE_1S_32B`): 1-shell self-contained uint32_t / 24 weights
 *         (18-bit Leech code + 14-bit uBF14 float scale, 0 row scales) = EXACTLY 1.3333 true bpw.
 *     - Mode 1 (`ZC_LEECH_MODE_2S_36B`): 2-stage residual 36 bits / 24 weights + 2 row FP32 scales
 *         = 1.5000 payload bpw (+ 64/cols true row-scale overhead, e.g. 1.667 bpw @ cols=384).
 *     - Mode 2 (`ZC_LEECH_MODE_2S_48B`): 2-stage residual 48 bits / 24 weights (6 bytes:
 *         18b code1 + 18b code2 + 6b scale1 + 6b scale2) + 2 row FP32 scales
 *         = 2.0000 payload bpw (+ 64/cols true row-scale overhead, e.g. 2.167 bpw @ cols=384).
 */

#ifndef ZCVID_LEECH_VQ_H
#define ZCVID_LEECH_VQ_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <string.h>

#if !defined(ZC_LEECH_FORCE_SWAR) && defined(_MSC_VER) && (defined(_M_X64) || defined(_M_IX86) || defined(_M_ARM64))
#  include <intrin.h>
#endif

#ifdef __cplusplus
extern "C" {
#endif

/* ============================================================================
 * Constants & Error Codes
 * ============================================================================ */

#define ZC_LEECH_OK               0
#define ZC_LEECH_ERR_ARG        (-1)
#define ZC_LEECH_ERR_DIM        (-2)
#define ZC_LEECH_ERR_CODE       (-3)
#define ZC_LEECH_ERR_DECODE     (-4)

#define ZC_LEECH_DIM              24u
#define ZC_GOLAY_N                24u
#define ZC_GOLAY_K                12u
#define ZC_GOLAY_CODEWORDS        4096u
#define ZC_GOLAY_OCTADS           759u
#define ZC_GOLAY_DMIN             8u

#define ZC_LEECH_PAIR24_COUNT     276u     /* C(24, 2) */
#define ZC_LEECH_TYPE2_COUNT      1104u    /* 276 * 4 */
#define ZC_LEECH_TYPE3_COUNT      97152u   /* 759 * 128 */
#define ZC_LEECH_TYPE4_COUNT      98304u   /* 4096 * 24 */
#define ZC_LEECH_MIN_VECTORS      196560u  /* 1104 + 97152 + 98304 */
#define ZC_LEECH_MIN_NORM_SQ      32u      /* ||x||_2^2 in sqrt(8) * Lambda_24 */

#define ZC_LEECH_TYPE3_OFFSET     1104u
#define ZC_LEECH_TYPE4_OFFSET     98256u   /* 1104 + 97152 */

#define ZC_LEECH_MODE_1S_32B      0u       /* 32 bits / 24 weights = 1.3333 true bpw (0 row scales) */
#define ZC_LEECH_MODE_2S_36B      1u       /* 36 bits / 24 weights + 2 row FP32 = 1.500 bpw + 64/cols */
#define ZC_LEECH_MODE_2S_48B      2u       /* 48 bits / 24 weights + 2 row FP32 = 2.000 bpw + 64/cols */

/* ============================================================================
 * Portable Zero-<math.h> IEEE-754, Bit-Scan, & uBF14 Helpers
 * ============================================================================ */

static inline uint32_t zc_leech_f32_to_u32(float f) {
    uint32_t u = 0u;
    memcpy(&u, &f, sizeof(u));
    return u;
}

static inline float zc_leech_u32_to_f32(uint32_t u) {
    float f = 0.0f;
    memcpy(&f, &u, sizeof(f));
    return f;
}

static inline float zc_leech_fabsf(float x) {
    return zc_leech_u32_to_f32(zc_leech_f32_to_u32(x) & 0x7FFFFFFFu);
}

static inline bool zc_leech_isfinite_f32(float x) {
    return (zc_leech_f32_to_u32(x) & 0x7F800000u) != 0x7F800000u;
}

/* Portable branchless 32-bit SWAR popcount (zero intrinsics). */
static inline uint32_t zc_leech_popcnt32_swar(uint32_t x) {
    x = x - ((x >> 1u) & 0x55555555u);
    x = (x & 0x33333333u) + ((x >> 2u) & 0x33333333u);
    x = (x + (x >> 4u)) & 0x0F0F0F0Fu;
    return (x * 0x01010101u) >> 24u;
}

static inline uint32_t zc_leech_popcnt32(uint32_t x) {
#if !defined(ZC_LEECH_FORCE_SWAR) && defined(_MSC_VER) && (defined(_M_X64) || defined(_M_IX86))
    return (uint32_t)__popcnt(x);
#elif !defined(ZC_LEECH_FORCE_SWAR) && (defined(__GNUC__) || defined(__clang__))
    return (uint32_t)__builtin_popcount(x);
#else
    return zc_leech_popcnt32_swar(x);
#endif
}

/* Portable count-trailing-zeros for nonzero 32-bit unsigned x. */
static inline uint32_t zc_leech_ctz32_swar(uint32_t x) {
    static const uint8_t debruijn[32] = {
         0u,  1u, 28u,  2u, 29u, 14u, 24u,  3u,
        30u, 22u, 20u, 15u, 25u, 17u,  4u,  8u,
        31u, 27u, 13u, 23u, 21u, 19u, 16u,  7u,
        26u, 12u, 18u,  6u, 11u,  5u, 10u,  9u
    };
    uint32_t lsb = x & (UINT32_C(0) - x);
    return (uint32_t)debruijn[(lsb * UINT32_C(0x077CB531)) >> 27u];
}

static inline uint32_t zc_leech_ctz32(uint32_t x) {
    if (x == 0u) {
        return 32u;
    }
#if !defined(ZC_LEECH_FORCE_SWAR) && defined(_MSC_VER)
    {
        unsigned long idx = 0ul;
        (void)_BitScanForward(&idx, (unsigned long)x);
        return (uint32_t)idx;
    }
#elif !defined(ZC_LEECH_FORCE_SWAR) && (defined(__GNUC__) || defined(__clang__))
    return (uint32_t)__builtin_ctz(x);
#else
    return zc_leech_ctz32_swar(x);
#endif
}

/* Unsigned 14-bit brain-float (uBF14): 0 sign bit, 8-bit IEEE exponent, 6-bit mantissa.
 * Represents non-negative scales over full FP32 exponent range [2^-126, ~3.4e38]
 * with <0.78% relative error and 1-shift decode (0 <math.h> dependency). */
static inline uint32_t zc_leech_ubf14_encode(float s) {
    uint32_t bits;
    uint32_t rounded;
    uint32_t u14;
    if (!zc_leech_isfinite_f32(s) || s <= 0.0f) {
        return 0u;
    }
    bits = zc_leech_f32_to_u32(s);
    if ((bits & 0x7F800000u) == 0u) {
        /* Flush subnormals cleanly to 0. */
        return 0u;
    }
    /* Round-to-nearest-even at bit 17. */
    rounded = bits + 0x0000FFFFu + ((bits >> 17u) & 1u);
    u14 = (rounded >> 17u) & 0x3FFFu;
    /* Clamp away from Inf/NaN exponent (0xFF << 6 = 0x3FC0). */
    if (u14 >= 0x3FC0u) {
        u14 = 0x3FBFu;
    }
    return u14;
}

static inline float zc_leech_ubf14_decode(uint32_t u14) {
    uint32_t v = u14 & 0x3FFFu;
    if (v >= 0x3FC0u) {
        v = 0x3FBFu;
    }
    return zc_leech_u32_to_f32(v << 17u);
}

/* ============================================================================
 * PART 1 — Exact Extended Binary Golay Code G_24 ([24, 12, 8])
 *
 *   Canonical bordered Paley-11 circulant 12x12 parity matrix B
 *   (exact match with `mathinc_sphere_packing_8_24:GolayConcrete` and
 *   `lean4/ZcvidLeechLatticeCert.lean`):
 *     - Generator matrix G = [I_12 | B]  (rows G[0..11], 24-bit words)
 *     - B * B^T = I_12 (mod 2)  =>  G * G^T = 0 (mod 2) (self-dual, doubly-even)
 *     - Weight enumerator: 1 + 759 z^8 + 2576 z^12 + 759 z^16 + z^24
 *     - Minimum distance d_min = 8  =>  exact 3-error algebraic correction
 * ============================================================================ */

static const uint16_t ZC_GOLAY_B[12] = {
    0xFFEu, 0xB8Bu, 0x717u, 0xE2Du, 0xC5Bu, 0x8B7u,
    0x16Fu, 0x2DDu, 0x5B9u, 0xB71u, 0x6E3u, 0xDC5u
};

static const uint16_t ZC_GOLAY_BT[12] = {
    0xFFEu, 0x477u, 0x8EDu, 0x1DBu, 0x3B5u, 0x769u,
    0xED1u, 0xDA3u, 0xB47u, 0x68Fu, 0xD1Du, 0xA3Bu
};

static const uint16_t ZC_GOLAY_PARITY_LO6[64] = {
    0x000u, 0xFFEu, 0xB8Bu, 0x475u, 0x717u, 0x8E9u, 0xC9Cu, 0x362u,
    0xE2Du, 0x1D3u, 0x5A6u, 0xA58u, 0x93Au, 0x6C4u, 0x2B1u, 0xD4Fu,
    0xC5Bu, 0x3A5u, 0x7D0u, 0x82Eu, 0xB4Cu, 0x4B2u, 0x0C7u, 0xF39u,
    0x276u, 0xD88u, 0x9FDu, 0x603u, 0x561u, 0xA9Fu, 0xEEAu, 0x114u,
    0x8B7u, 0x749u, 0x33Cu, 0xCC2u, 0xFA0u, 0x05Eu, 0x42Bu, 0xBD5u,
    0x69Au, 0x964u, 0xD11u, 0x2EFu, 0x18Du, 0xE73u, 0xA06u, 0x5F8u,
    0x4ECu, 0xB12u, 0xF67u, 0x099u, 0x3FBu, 0xC05u, 0x870u, 0x78Eu,
    0xAC1u, 0x53Fu, 0x14Au, 0xEB4u, 0xDD6u, 0x228u, 0x65Du, 0x9A3u
};

static const uint16_t ZC_GOLAY_PARITY_HI6[64] = {
    0x000u, 0x16Fu, 0x2DDu, 0x3B2u, 0x5B9u, 0x4D6u, 0x764u, 0x60Bu,
    0xB71u, 0xA1Eu, 0x9ACu, 0x8C3u, 0xEC8u, 0xFA7u, 0xC15u, 0xD7Au,
    0x6E3u, 0x78Cu, 0x43Eu, 0x551u, 0x35Au, 0x235u, 0x187u, 0x0E8u,
    0xD92u, 0xCFDu, 0xF4Fu, 0xE20u, 0x82Bu, 0x944u, 0xAF6u, 0xB99u,
    0xDC5u, 0xCAAu, 0xF18u, 0xE77u, 0x87Cu, 0x913u, 0xAA1u, 0xBCEu,
    0x6B4u, 0x7DBu, 0x469u, 0x506u, 0x30Du, 0x262u, 0x1D0u, 0x0BFu,
    0xB26u, 0xA49u, 0x9FBu, 0x894u, 0xE9Fu, 0xFF0u, 0xC42u, 0xD2Du,
    0x057u, 0x138u, 0x28Au, 0x3E5u, 0x5EEu, 0x481u, 0x733u, 0x65Cu
};

/* All 759 strictly sorted 12-bit Golay messages whose G_24 codeword has weight 8 (octads). */
static const uint16_t ZC_LEECH_OCTAD_MSG[ZC_GOLAY_OCTADS] = {
    0x002u, 0x003u, 0x004u, 0x005u, 0x006u, 0x007u, 0x008u, 0x009u, 0x00Au, 0x00Bu, 0x00Cu, 0x00Du,
    0x00Eu, 0x010u, 0x011u, 0x012u, 0x013u, 0x014u, 0x015u, 0x016u, 0x018u, 0x019u, 0x01Bu, 0x01Cu,
    0x01Fu, 0x020u, 0x021u, 0x022u, 0x023u, 0x024u, 0x025u, 0x026u, 0x028u, 0x029u, 0x02Au, 0x02Cu,
    0x02Eu, 0x030u, 0x031u, 0x033u, 0x035u, 0x036u, 0x038u, 0x03Au, 0x03Du, 0x040u, 0x041u, 0x042u,
    0x043u, 0x044u, 0x045u, 0x047u, 0x048u, 0x049u, 0x04Au, 0x04Cu, 0x04Fu, 0x050u, 0x051u, 0x053u,
    0x054u, 0x056u, 0x058u, 0x05Au, 0x05Cu, 0x060u, 0x061u, 0x062u, 0x065u, 0x066u, 0x069u, 0x06Bu,
    0x06Cu, 0x070u, 0x072u, 0x074u, 0x079u, 0x07Au, 0x080u, 0x081u, 0x082u, 0x083u, 0x084u, 0x085u,
    0x086u, 0x088u, 0x089u, 0x08Bu, 0x08Du, 0x08Eu, 0x090u, 0x091u, 0x092u, 0x094u, 0x096u, 0x098u,
    0x09Au, 0x09Du, 0x0A0u, 0x0A1u, 0x0A2u, 0x0A5u, 0x0A7u, 0x0A8u, 0x0ABu, 0x0ACu, 0x0B0u, 0x0B3u,
    0x0B4u, 0x0B8u, 0x0BEu, 0x0C0u, 0x0C1u, 0x0C2u, 0x0C4u, 0x0C7u, 0x0C9u, 0x0CAu, 0x0CCu, 0x0CEu,
    0x0D1u, 0x0D2u, 0x0D5u, 0x0D8u, 0x0E0u, 0x0E2u, 0x0E4u, 0x0E8u, 0x0F1u, 0x0F4u, 0x100u, 0x101u,
    0x102u, 0x103u, 0x104u, 0x105u, 0x106u, 0x108u, 0x109u, 0x10Au, 0x10Cu, 0x10Eu, 0x110u, 0x111u,
    0x112u, 0x115u, 0x117u, 0x119u, 0x11Au, 0x11Cu, 0x120u, 0x121u, 0x122u, 0x124u, 0x126u, 0x128u,
    0x12Au, 0x12Cu, 0x12Fu, 0x130u, 0x133u, 0x134u, 0x139u, 0x140u, 0x141u, 0x143u, 0x144u, 0x146u,
    0x149u, 0x14Au, 0x14Du, 0x150u, 0x152u, 0x155u, 0x156u, 0x158u, 0x160u, 0x163u, 0x165u, 0x168u,
    0x170u, 0x17Cu, 0x180u, 0x181u, 0x183u, 0x184u, 0x187u, 0x188u, 0x18Au, 0x18Du, 0x191u, 0x192u,
    0x194u, 0x198u, 0x19Cu, 0x1A1u, 0x1A2u, 0x1A4u, 0x1A9u, 0x1B0u, 0x1B2u, 0x1C0u, 0x1C2u, 0x1C4u,
    0x1C8u, 0x1D0u, 0x1DBu, 0x1E1u, 0x1E6u, 0x1E8u, 0x200u, 0x201u, 0x202u, 0x203u, 0x204u, 0x205u,
    0x207u, 0x208u, 0x209u, 0x20Bu, 0x20Cu, 0x20Eu, 0x210u, 0x211u, 0x212u, 0x214u, 0x217u, 0x218u,
    0x21Au, 0x21Cu, 0x220u, 0x221u, 0x222u, 0x224u, 0x227u, 0x229u, 0x22Au, 0x22Du, 0x231u, 0x232u,
    0x234u, 0x236u, 0x238u, 0x240u, 0x241u, 0x242u, 0x244u, 0x246u, 0x248u, 0x24Bu, 0x24Cu, 0x250u,
    0x253u, 0x254u, 0x258u, 0x25Du, 0x260u, 0x262u, 0x265u, 0x268u, 0x26Eu, 0x271u, 0x280u, 0x281u,
    0x282u, 0x285u, 0x286u, 0x288u, 0x28Au, 0x28Cu, 0x291u, 0x293u, 0x294u, 0x299u, 0x29Au, 0x2A0u,
    0x2A2u, 0x2A4u, 0x2A9u, 0x2ACu, 0x2B0u, 0x2C0u, 0x2C2u, 0x2C5u, 0x2C9u, 0x2D0u, 0x2D6u, 0x2E0u,
    0x2E3u, 0x2F8u, 0x300u, 0x301u, 0x302u, 0x305u, 0x306u, 0x308u, 0x30Bu, 0x30Du, 0x310u, 0x312u,
    0x314u, 0x319u, 0x31Eu, 0x321u, 0x323u, 0x324u, 0x328u, 0x330u, 0x338u, 0x341u, 0x342u, 0x344u,
    0x348u, 0x34Au, 0x351u, 0x360u, 0x364u, 0x372u, 0x380u, 0x383u, 0x384u, 0x386u, 0x388u, 0x390u,
    0x3A0u, 0x3AAu, 0x3B5u, 0x3C1u, 0x3CCu, 0x3D0u, 0x400u, 0x401u, 0x402u, 0x403u, 0x404u, 0x405u,
    0x407u, 0x408u, 0x409u, 0x40Au, 0x40Du, 0x40Eu, 0x410u, 0x411u, 0x412u, 0x415u, 0x416u, 0x418u,
    0x41Bu, 0x41Cu, 0x41Eu, 0x420u, 0x421u, 0x423u, 0x424u, 0x426u, 0x428u, 0x42Bu, 0x42Du, 0x430u,
    0x432u, 0x434u, 0x438u, 0x440u, 0x441u, 0x442u, 0x444u, 0x446u, 0x448u, 0x44Au, 0x44Du, 0x451u,
    0x452u, 0x454u, 0x459u, 0x461u, 0x462u, 0x464u, 0x468u, 0x46Cu, 0x470u, 0x477u, 0x480u, 0x481u,
    0x483u, 0x484u, 0x486u, 0x488u, 0x48Au, 0x48Cu, 0x490u, 0x493u, 0x495u, 0x498u, 0x4A0u, 0x4A2u,
    0x4A5u, 0x4A6u, 0x4A8u, 0x4B0u, 0x4B9u, 0x4C0u, 0x4C3u, 0x4C4u, 0x4C9u, 0x4D0u, 0x4D2u, 0x4DCu,
    0x4E1u, 0x4EAu, 0x500u, 0x501u, 0x502u, 0x504u, 0x507u, 0x509u, 0x50Bu, 0x50Cu, 0x510u, 0x512u,
    0x514u, 0x518u, 0x521u, 0x522u, 0x525u, 0x528u, 0x531u, 0x534u, 0x53Au, 0x540u, 0x543u, 0x544u,
    0x548u, 0x54Eu, 0x551u, 0x558u, 0x560u, 0x562u, 0x580u, 0x582u, 0x584u, 0x589u, 0x58Au, 0x591u,
    0x596u, 0x5A0u, 0x5ACu, 0x5C0u, 0x5C5u, 0x5F0u, 0x600u, 0x601u, 0x602u, 0x604u, 0x606u, 0x609u,
    0x60Au, 0x60Cu, 0x610u, 0x612u, 0x615u, 0x619u, 0x620u, 0x623u, 0x624u, 0x628u, 0x62Au, 0x631u,
    0x63Cu, 0x641u, 0x643u, 0x645u, 0x646u, 0x648u, 0x650u, 0x65Au, 0x660u, 0x670u, 0x681u, 0x682u,
    0x684u, 0x688u, 0x68Fu, 0x690u, 0x694u, 0x6A1u, 0x6B2u, 0x6C0u, 0x6C8u, 0x6E4u, 0x700u, 0x702u,
    0x705u, 0x708u, 0x70Cu, 0x710u, 0x713u, 0x720u, 0x726u, 0x740u, 0x754u, 0x769u, 0x781u, 0x798u,
    0x7A0u, 0x7C2u, 0x800u, 0x801u, 0x802u, 0x803u, 0x804u, 0x805u, 0x806u, 0x808u, 0x809u, 0x80Au,
    0x80Du, 0x80Fu, 0x810u, 0x811u, 0x812u, 0x814u, 0x816u, 0x819u, 0x81Au, 0x81Cu, 0x820u, 0x821u,
    0x823u, 0x824u, 0x827u, 0x829u, 0x82Au, 0x82Cu, 0x830u, 0x832u, 0x835u, 0x838u, 0x83Cu, 0x840u,
    0x841u, 0x842u, 0x845u, 0x846u, 0x848u, 0x84Au, 0x84Cu, 0x850u, 0x853u, 0x855u, 0x859u, 0x85Eu,
    0x860u, 0x863u, 0x864u, 0x866u, 0x868u, 0x870u, 0x880u, 0x881u, 0x882u, 0x884u, 0x886u, 0x888u,
    0x88Bu, 0x88Cu, 0x890u, 0x892u, 0x894u, 0x897u, 0x899u, 0x8A1u, 0x8A2u, 0x8A4u, 0x8A8u, 0x8AAu,
    0x8B1u, 0x8C1u, 0x8C3u, 0x8C4u, 0x8C8u, 0x8D0u, 0x8D8u, 0x8E0u, 0x8EDu, 0x8F2u, 0x900u, 0x901u,
    0x903u, 0x905u, 0x906u, 0x908u, 0x90Bu, 0x90Cu, 0x910u, 0x913u, 0x914u, 0x918u, 0x91Au, 0x920u,
    0x922u, 0x925u, 0x929u, 0x930u, 0x936u, 0x940u, 0x942u, 0x944u, 0x949u, 0x94Cu, 0x950u, 0x960u,
    0x96Au, 0x971u, 0x980u, 0x982u, 0x985u, 0x988u, 0x98Eu, 0x991u, 0x9A0u, 0x9A4u, 0x9B8u, 0x9C1u,
    0x9C2u, 0x9D4u, 0xA00u, 0xA01u, 0xA03u, 0xA04u, 0xA06u, 0xA08u, 0xA0Au, 0xA0Du, 0xA0Eu, 0xA11u,
    0xA12u, 0xA15u, 0xA18u, 0xA20u, 0xA22u, 0xA24u, 0xA28u, 0xA30u, 0xA3Bu, 0xA41u, 0xA42u, 0xA44u,
    0xA49u, 0xA50u, 0xA52u, 0xA61u, 0xA68u, 0xA74u, 0xA80u, 0xA83u, 0xA85u, 0xA88u, 0xA90u, 0xA9Cu,
    0xAA1u, 0xAA6u, 0xAB0u, 0xAC0u, 0xAC4u, 0xACAu, 0xB00u, 0xB02u, 0xB04u, 0xB08u, 0xB11u, 0xB14u,
    0xB21u, 0xB22u, 0xB2Cu, 0xB40u, 0xB47u, 0xB58u, 0xB80u, 0xB89u, 0xB92u, 0xBE0u, 0xC00u, 0xC01u,
    0xC02u, 0xC04u, 0xC07u, 0xC08u, 0xC0Au, 0xC0Cu, 0xC11u, 0xC13u, 0xC14u, 0xC18u, 0xC20u, 0xC22u,
    0xC24u, 0xC29u, 0xC2Eu, 0xC31u, 0xC32u, 0xC40u, 0xC42u, 0xC45u, 0xC48u, 0xC4Bu, 0xC50u, 0xC54u,
    0xC61u, 0xC78u, 0xC81u, 0xC82u, 0xC85u, 0xC89u, 0xC8Cu, 0xC90u, 0xC9Au, 0xCA0u, 0xCB4u, 0xCC0u,
    0xCC6u, 0xCE0u, 0xD01u, 0xD02u, 0xD04u, 0xD06u, 0xD08u, 0xD10u, 0xD1Du, 0xD20u, 0xD28u, 0xD41u,
    0xD52u, 0xD64u, 0xD80u, 0xD90u, 0xDA3u, 0xDC8u, 0xE00u, 0xE03u, 0xE04u, 0xE09u, 0xE10u, 0xE16u,
    0xE18u, 0xE20u, 0xE25u, 0xE40u, 0xE4Cu, 0xE62u, 0xE80u, 0xE82u, 0xEA8u, 0xED1u, 0xF01u, 0xF0Au,
    0xF30u, 0xF40u, 0xF84u
};

/* O(1) 12-bit Golay parity: m * B over GF(2) using two 64-entry tables (256 B total). */
static inline uint32_t zc_golay24_parity(uint32_t msg12) {
    uint32_t m = msg12 & 0xFFFu;
    return (uint32_t)(ZC_GOLAY_PARITY_LO6[m & 0x3Fu] ^ ZC_GOLAY_PARITY_HI6[(m >> 6u) & 0x3Fu]);
}

/* Direct row-by-row transpose parity: r * B^T over GF(2) (used in 3-error decoder). */
static inline uint32_t zc_golay24_parity_transpose(uint32_t rhs12) {
    uint32_t r = rhs12 & 0xFFFu;
    uint32_t acc = 0u;
    uint32_t j;
    for (j = 0u; j < 12u; ++j) {
        if (((r >> j) & 1u) != 0u) {
            acc ^= (uint32_t)ZC_GOLAY_BT[j];
        }
    }
    return acc;
}

/* Encode 12-bit message m in [0, 4095] into 24-bit G_24 codeword [m | m*B]. */
static inline uint32_t zc_golay24_encode(uint32_t msg12) {
    uint32_t m = msg12 & 0xFFFu;
    return m | (zc_golay24_parity(m) << 12u);
}

/* 12-bit syndrome of 24-bit word (zero iff word is a valid G_24 codeword). */
static inline uint32_t zc_golay24_syndrome(uint32_t word24) {
    uint32_t lo = word24 & 0xFFFu;
    uint32_t hi = (word24 >> 12u) & 0xFFFu;
    return hi ^ zc_golay24_parity(lo);
}

static inline bool zc_golay24_is_codeword(uint32_t word24) {
    return (word24 <= 0xFFFFFFu) && (zc_golay24_syndrome(word24) == 0u);
}

/* Exact Kasami/Conway-Sloane 3-error algebraic decoder for G_24 ([24, 12, 8]).
 * Corrects EVERY error pattern of Hamming weight <= 3 (all 1 + 24 + 276 + 2024 = 2325).
 * Returns ZC_LEECH_OK on unique <=3-error decode, ZC_LEECH_ERR_DECODE on weight-4 coset. */
static inline int zc_golay24_decode_3err(
    uint32_t  rx24,
    uint32_t *out_cw24,
    uint32_t *out_err_wt
) {
    uint32_t w = rx24 & 0xFFFFFFu;
    uint32_t rL = w & 0xFFFu;
    uint32_t rR = (w >> 12u) & 0xFFFu;
    uint32_t s1 = rR ^ zc_golay24_parity(rL);
    uint32_t w1 = zc_leech_popcnt32(s1);
    uint32_t i;
    uint32_t s2;
    uint32_t w2;

    if (out_cw24 == NULL) {
        return ZC_LEECH_ERR_ARG;
    }

    /* Case 1: wt(e_L) == 0, wt(e_R) <= 3 */
    if (w1 <= 3u) {
        *out_cw24 = w ^ (s1 << 12u);
        if (out_err_wt != NULL) {
            *out_err_wt = w1;
        }
        return ZC_LEECH_OK;
    }

    /* Case 2: wt(e_L) == 1, wt(e_R) <= 2 */
    for (i = 0u; i < 12u; ++i) {
        uint32_t t = s1 ^ (uint32_t)ZC_GOLAY_B[i];
        uint32_t wt = zc_leech_popcnt32(t);
        if (wt <= 2u) {
            *out_cw24 = w ^ (1u << i) ^ (t << 12u);
            if (out_err_wt != NULL) {
                *out_err_wt = wt + 1u;
            }
            return ZC_LEECH_OK;
        }
    }

    /* Case 3: wt(e_R) == 0, wt(e_L) <= 3 */
    s2 = rL ^ zc_golay24_parity_transpose(rR);
    w2 = zc_leech_popcnt32(s2);
    if (w2 <= 3u) {
        *out_cw24 = w ^ s2;
        if (out_err_wt != NULL) {
            *out_err_wt = w2;
        }
        return ZC_LEECH_OK;
    }

    /* Case 4: wt(e_R) == 1, wt(e_L) <= 2 */
    for (i = 0u; i < 12u; ++i) {
        uint32_t t = s2 ^ (uint32_t)ZC_GOLAY_BT[i];
        uint32_t wt = zc_leech_popcnt32(t);
        if (wt <= 2u) {
            *out_cw24 = w ^ t ^ (1u << (12u + i));
            if (out_err_wt != NULL) {
                *out_err_wt = wt + 1u;
            }
            return ZC_LEECH_OK;
        }
    }

    *out_cw24 = 0u;
    if (out_err_wt != NULL) {
        *out_err_wt = 4u;
    }
    return ZC_LEECH_ERR_DECODE;
}

/* ============================================================================
 * PART 2 — Exact Leech Lattice Lambda_24 Membership & Minimal-Shell Bijection
 *
 *   Integer Leech Lattice (sqrt(8) * Lambda_24):
 *     x in Z^24 belongs to sqrt(8) * Lambda_24 iff there exists m in {0, 1} such that:
 *       1. x[k] == m (mod 2)  for all k in 0..23
 *       2. y[k] = (x[k] - m) / 2  satisfies  (y mod 2) in G_24
 *       3. sum_{k=0..23} x[k] == 4 * m (mod 8)
 *
 *   Exact bijective 18-bit index `code in [0, 196559]` covering all 196,560 minimal vectors
 *   (||x||_2^2 = 32, corresponding to Euclidean squared norm 32/8 = 4):
 *     - [    0 ..   1103] ( 1,104): Type-2  (+/-4^2, 0^22)
 *     - [ 1104 ..  98255] (97,152): Type-3  (+/-2^8, 0^16) on 759 octads, even minus count
 *     - [98256 .. 196559] (98,304): Type-4  (-/+3^1, +/-1^23) on 4096 G_24 codewords x 24
 * ============================================================================ */

/* Exact non-negative remainder modulo d > 0 (safe for negative int64_t). */
static inline uint32_t zc_leech_mod_pos(int64_t v, int64_t d) {
    int64_t r = v % d;
    if (r < 0) {
        r += d;
    }
    return (uint32_t)r;
}

/* Exact integer membership predicate for ALL of sqrt(8) * Lambda_24 (`IsLeechWord`). */
static inline bool zc_leech_is_member_i32(const int32_t x[24]) {
    uint32_t m;
    uint32_t cw = 0u;
    int64_t  sum = 0;
    uint32_t k;

    if (x == NULL) {
        return false;
    }

    m = zc_leech_mod_pos((int64_t)x[0], 2);
    for (k = 0u; k < 24u; ++k) {
        int64_t xi = (int64_t)x[k];
        int64_t yi;
        if (zc_leech_mod_pos(xi, 2) != m) {
            return false;
        }
        yi = (xi - (int64_t)m) / 2;
        if (zc_leech_mod_pos(yi, 2) != 0u) {
            cw |= (1u << k);
        }
        sum += xi;
    }

    if (!zc_golay24_is_codeword(cw)) {
        return false;
    }
    return zc_leech_mod_pos(sum, 8) == (4u * m);
}

/* Exact zero-LUT bijection between pairs 0 <= i < j < 24 and pair_idx in 0..275. */
static inline uint32_t zc_leech_pair24_encode(uint32_t i, uint32_t j) {
    return ((i * (47u - i)) >> 1u) + (j - i - 1u);
}

static inline void zc_leech_pair24_decode(uint32_t pair_idx, uint32_t *out_i, uint32_t *out_j) {
    uint32_t i = 0u;
    uint32_t rem = pair_idx;
    while (i < 22u && rem >= (23u - i)) {
        rem -= (23u - i);
        ++i;
    }
    *out_i = i;
    *out_j = i + 1u + rem;
}

/* Binary search on sorted ZC_LEECH_OCTAD_MSG[759]; returns index in 0..758 or -1 if absent. */
static inline int32_t zc_leech_find_octad_idx(uint32_t msg12) {
    uint32_t lo = 0u;
    uint32_t hi = ZC_GOLAY_OCTADS;
    while (lo < hi) {
        uint32_t mid = lo + ((hi - lo) >> 1u);
        uint32_t val = (uint32_t)ZC_LEECH_OCTAD_MSG[mid];
        if (val == msg12) {
            return (int32_t)mid;
        }
        if (val < msg12) {
            lo = mid + 1u;
        } else {
            hi = mid;
        }
    }
    return -1;
}

/* Decode any minimal-shell code in [0, 196559] into exact sqrt(8)*Lambda_24 int8 coordinates. */
static inline int zc_leech_decode_code_i8(uint32_t code, int8_t out_x[24]) {
    uint32_t k;
    if (out_x == NULL || code >= ZC_LEECH_MIN_VECTORS) {
        if (out_x != NULL) {
            memset(out_x, 0, 24u);
        }
        return ZC_LEECH_ERR_CODE;
    }

    if (code < ZC_LEECH_TYPE3_OFFSET) {
        /* Type-2: (+/-4^2, 0^22) */
        uint32_t i = 0u;
        uint32_t j = 1u;
        memset(out_x, 0, 24u);
        zc_leech_pair24_decode(code >> 2u, &i, &j);
        out_x[i] = ((code >> 1u) & 1u) ? (int8_t)-4 : (int8_t)4;
        out_x[j] = (code & 1u) ? (int8_t)-4 : (int8_t)4;
    } else if (code < ZC_LEECH_TYPE4_OFFSET) {
        /* Type-3: (+/-2^8, 0^16) on Golay octad with even minus parity */
        uint32_t off = code - ZC_LEECH_TYPE3_OFFSET;
        uint32_t oct_idx = off >> 7u;
        uint32_t lo7 = off & 0x7Fu;
        uint32_t sign8 = lo7 | ((zc_leech_popcnt32(lo7) & 1u) << 7u);
        uint32_t mask = zc_golay24_encode((uint32_t)ZC_LEECH_OCTAD_MSG[oct_idx]);
        uint32_t bit_ord = 0u;
        memset(out_x, 0, 24u);
        while (mask != 0u) {
            uint32_t pos = zc_leech_ctz32(mask);
            out_x[pos] = ((sign8 >> bit_ord) & 1u) ? (int8_t)-2 : (int8_t)2;
            mask &= (mask - 1u);
            ++bit_ord;
        }
    } else {
        /* Type-4: (-/+3^1, +/-1^23) on 4096 Golay codewords */
        uint32_t off = code - ZC_LEECH_TYPE4_OFFSET;
        uint32_t m = off / 24u;
        uint32_t p = off % 24u;
        uint32_t cw = zc_golay24_encode(m);
        for (k = 0u; k < 24u; ++k) {
            out_x[k] = ((cw >> k) & 1u) ? (int8_t)-1 : (int8_t)1;
        }
        out_x[p] = ((cw >> p) & 1u) ? (int8_t)3 : (int8_t)-3;
    }
    return ZC_LEECH_OK;
}

static inline int zc_leech_decode_code_f32(uint32_t code, float scale, float out[24]) {
    int8_t xi[24];
    uint32_t k;
    int rc;
    if (out == NULL) {
        return ZC_LEECH_ERR_ARG;
    }
    rc = zc_leech_decode_code_i8(code, xi);
    for (k = 0u; k < 24u; ++k) {
        out[k] = (float)xi[k] * scale;
    }
    return rc;
}

/* Exact algebraic inverse: maps ANY valid norm-32 Leech minimal vector back to its unique
 * code in [0, 196559]. Rejects non-minimal or non-Leech vectors with ZC_LEECH_ERR_CODE. */
static inline int zc_leech_encode_exact_i8(const int8_t x[24], uint32_t *out_code) {
    int32_t  x32[24];
    int32_t  norm_sq = 0;
    uint32_t k;
    uint32_t max_abs = 0u;

    if (x == NULL || out_code == NULL) {
        return ZC_LEECH_ERR_ARG;
    }
    for (k = 0u; k < 24u; ++k) {
        int32_t v = (int32_t)x[k];
        uint32_t av = (v < 0) ? (uint32_t)(-v) : (uint32_t)v;
        x32[k] = v;
        norm_sq += v * v;
        if (av > max_abs) {
            max_abs = av;
        }
    }
    if (norm_sq != (int32_t)ZC_LEECH_MIN_NORM_SQ || !zc_leech_is_member_i32(x32)) {
        return ZC_LEECH_ERR_CODE;
    }

    if (max_abs == 4u) {
        /* Type-2 */
        uint32_t idxs[2] = { 0u, 0u };
        uint32_t found = 0u;
        uint32_t s_lo;
        uint32_t s_hi;
        for (k = 0u; k < 24u; ++k) {
            if (x[k] != 0) {
                if (found >= 2u) {
                    return ZC_LEECH_ERR_CODE;
                }
                idxs[found++] = k;
            }
        }
        if (found != 2u) {
            return ZC_LEECH_ERR_CODE;
        }
        s_lo = (x[idxs[0]] < 0) ? 1u : 0u;
        s_hi = (x[idxs[1]] < 0) ? 1u : 0u;
        *out_code = (zc_leech_pair24_encode(idxs[0], idxs[1]) << 2u) | (s_lo << 1u) | s_hi;
        return ZC_LEECH_OK;
    } else if (max_abs == 2u) {
        /* Type-3 */
        uint32_t cw = 0u;
        uint32_t sign8 = 0u;
        uint32_t bit_ord = 0u;
        int32_t  oct_idx;
        for (k = 0u; k < 24u; ++k) {
            if (x[k] != 0) {
                cw |= (1u << k);
                if (x[k] < 0) {
                    sign8 |= (1u << bit_ord);
                }
                ++bit_ord;
            }
        }
        if (bit_ord != 8u || (zc_leech_popcnt32(sign8) & 1u) != 0u) {
            return ZC_LEECH_ERR_CODE;
        }
        oct_idx = zc_leech_find_octad_idx(cw & 0xFFFu);
        if (oct_idx < 0) {
            return ZC_LEECH_ERR_CODE;
        }
        *out_code = ZC_LEECH_TYPE3_OFFSET + ((uint32_t)oct_idx << 7u) + (sign8 & 0x7Fu);
        return ZC_LEECH_OK;
    } else if (max_abs == 3u) {
        /* Type-4 */
        uint32_t cw = 0u;
        uint32_t p = 24u;
        for (k = 0u; k < 24u; ++k) {
            int32_t v = (int32_t)x[k];
            if (v == -1 || v == 3) {
                cw |= (1u << k);
            }
            if (v == 3 || v == -3) {
                if (p != 24u) {
                    return ZC_LEECH_ERR_CODE;
                }
                p = k;
            }
        }
        if (p >= 24u || !zc_golay24_is_codeword(cw)) {
            return ZC_LEECH_ERR_CODE;
        }
        *out_code = ZC_LEECH_TYPE4_OFFSET + (cw & 0xFFFu) * 24u + p;
        return ZC_LEECH_OK;
    }
    return ZC_LEECH_ERR_CODE;
}

/* ============================================================================
 * PART 3 — Exact Fast Zero-Malloc Nearest Minimal-Shell Quantizer (196,560 vectors)
 *
 *   Finds the EXACT global argmax of <v, x> over ALL 196,560 norm-32 minimal vectors
 *   of Lambda_24 (zero approximation, zero malloc, ~4.6 KB stack via 4x64 chunk tables).
 * ============================================================================ */

static inline uint32_t zc_leech_quantize_shell1_f32(
    const float v[24],
    float      *out_opt_scale,
    uint32_t   *out_type
) {
    float    abs_v[24];
    float    sum_t[4][64];
    float    max_t[4][64];
    uint8_t  arg_t[4][64];
    float    abs_sum_t[4][64];
    float    min_abs_t[4][64];
    uint8_t  neg_par_t[4][64];

    uint32_t k;
    uint32_t ch;
    uint32_t i1 = 0u;
    uint32_t i2 = 1u;
    float    a1 = -1.0f;
    float    a2 = -1.0f;
    float    best_dot;
    uint32_t best_type = 2u;
    uint32_t best_oct_idx = 0u;
    uint32_t best_m4 = 0u;
    uint32_t best_p4 = 0u;
    uint32_t oct_idx;
    uint32_t m;

    if (v == NULL) {
        if (out_opt_scale != NULL) {
            *out_opt_scale = 0.0f;
        }
        if (out_type != NULL) {
            *out_type = 2u;
        }
        return 0u;
    }

    /* Pass 0: validate finiteness, compute |v[k]| and exact O(24) Type-2 optimum. */
    for (k = 0u; k < 24u; ++k) {
        float vk = zc_leech_isfinite_f32(v[k]) ? v[k] : 0.0f;
        float av = zc_leech_fabsf(vk);
        abs_v[k] = av;
        if (av > a1) {
            a2 = a1;
            i2 = i1;
            a1 = av;
            i1 = k;
        } else if (av > a2) {
            a2 = av;
            i2 = k;
        }
    }

    best_dot = 4.0f * (a1 + a2);
    if (best_dot <= 0.0f) {
        if (out_opt_scale != NULL) {
            *out_opt_scale = 0.0f;
        }
        if (out_type != NULL) {
            *out_type = 2u;
        }
        return 0u;
    }

    /* Build 4 x 64 chunk tables on stack (~4.6 KB total, zero malloc). */
    for (ch = 0u; ch < 4u; ++ch) {
        uint32_t base = ch * 6u;
        uint32_t bits;
        for (bits = 0u; bits < 64u; ++bits) {
            float    s4 = 0.0f;
            float    mx4 = -3.4e38f;
            uint32_t ag4 = base;
            float    as3 = 0.0f;
            float    mn3 = 3.4e38f;
            uint8_t  np3 = 0u;
            uint32_t b;
            for (b = 0u; b < 6u; ++b) {
                uint32_t idx = base + b;
                float    vk = zc_leech_isfinite_f32(v[idx]) ? v[idx] : 0.0f;
                float    av = abs_v[idx];
                float    boost;
                if (((bits >> b) & 1u) != 0u) {
                    s4 -= vk;
                    boost = vk;
                    as3 += av;
                    if (vk < 0.0f) {
                        np3 ^= 1u;
                    }
                    if (av < mn3) {
                        mn3 = av;
                    }
                } else {
                    s4 += vk;
                    boost = -vk;
                }
                if (boost > mx4) {
                    mx4 = boost;
                    ag4 = idx;
                }
            }
            sum_t[ch][bits]     = s4;
            max_t[ch][bits]     = mx4;
            arg_t[ch][bits]     = (uint8_t)ag4;
            abs_sum_t[ch][bits] = as3;
            min_abs_t[ch][bits] = mn3;
            neg_par_t[ch][bits] = np3;
        }
    }

    /* Pass 1: EXACT Type-3 search over ALL 759 Golay octads (97,152 vectors). */
    for (oct_idx = 0u; oct_idx < ZC_GOLAY_OCTADS; ++oct_idx) {
        uint32_t om = (uint32_t)ZC_LEECH_OCTAD_MSG[oct_idx];
        uint32_t b0 = om & 0x3Fu;
        uint32_t b1 = (om >> 6u) & 0x3Fu;
        uint32_t cr = (uint32_t)(ZC_GOLAY_PARITY_LO6[b0] ^ ZC_GOLAY_PARITY_HI6[b1]);
        uint32_t b2 = cr & 0x3Fu;
        uint32_t b3 = (cr >> 6u) & 0x3Fu;
        float    s  = abs_sum_t[0][b0] + abs_sum_t[1][b1] + abs_sum_t[2][b2] + abs_sum_t[3][b3];
        if (2.0f * s > best_dot) {
            uint8_t par = (uint8_t)(neg_par_t[0][b0] ^ neg_par_t[1][b1] ^
                                    neg_par_t[2][b2] ^ neg_par_t[3][b3]);
            float dot3;
            if (par != 0u) {
                float mn = min_abs_t[0][b0];
                if (min_abs_t[1][b1] < mn) { mn = min_abs_t[1][b1]; }
                if (min_abs_t[2][b2] < mn) { mn = min_abs_t[2][b2]; }
                if (min_abs_t[3][b3] < mn) { mn = min_abs_t[3][b3]; }
                dot3 = 2.0f * (s - 2.0f * mn);
            } else {
                dot3 = 2.0f * s;
            }
            if (dot3 > best_dot) {
                best_dot = dot3;
                best_type = 3u;
                best_oct_idx = oct_idx;
            }
        }
    }

    /* Pass 2: EXACT Type-4 search over ALL 4,096 Golay codewords (98,304 vectors). */
    for (m = 0u; m < ZC_GOLAY_CODEWORDS; ++m) {
        uint32_t b0 = m & 0x3Fu;
        uint32_t b1 = (m >> 6u) & 0x3Fu;
        uint32_t cr = (uint32_t)(ZC_GOLAY_PARITY_LO6[b0] ^ ZC_GOLAY_PARITY_HI6[b1]);
        uint32_t b2 = cr & 0x3Fu;
        uint32_t b3 = (cr >> 6u) & 0x3Fu;
        float    s  = sum_t[0][b0] + sum_t[1][b1] + sum_t[2][b2] + sum_t[3][b3];
        float    mx = max_t[0][b0];
        uint32_t ag = (uint32_t)arg_t[0][b0];
        float    dot4;
        if (max_t[1][b1] > mx) { mx = max_t[1][b1]; ag = (uint32_t)arg_t[1][b1]; }
        if (max_t[2][b2] > mx) { mx = max_t[2][b2]; ag = (uint32_t)arg_t[2][b2]; }
        if (max_t[3][b3] > mx) { mx = max_t[3][b3]; ag = (uint32_t)arg_t[3][b3]; }
        dot4 = s + 4.0f * mx;
        if (dot4 > best_dot) {
            best_dot = dot4;
            best_type = 4u;
            best_m4 = m;
            best_p4 = ag;
        }
    }

    if (out_opt_scale != NULL) {
        *out_opt_scale = best_dot * (1.0f / 32.0f);
    }
    if (out_type != NULL) {
        *out_type = best_type;
    }

    if (best_type == 2u) {
        uint32_t lo_i = (i1 < i2) ? i1 : i2;
        uint32_t hi_i = (i1 < i2) ? i2 : i1;
        float    v_lo = zc_leech_isfinite_f32(v[lo_i]) ? v[lo_i] : 0.0f;
        float    v_hi = zc_leech_isfinite_f32(v[hi_i]) ? v[hi_i] : 0.0f;
        uint32_t s_lo = (v_lo < 0.0f) ? 1u : 0u;
        uint32_t s_hi = (v_hi < 0.0f) ? 1u : 0u;
        return (zc_leech_pair24_encode(lo_i, hi_i) << 2u) | (s_lo << 1u) | s_hi;
    } else if (best_type == 3u) {
        uint32_t mask = zc_golay24_encode((uint32_t)ZC_LEECH_OCTAD_MSG[best_oct_idx]);
        uint32_t sign8 = 0u;
        uint32_t neg_par = 0u;
        uint32_t bit_ord = 0u;
        uint32_t min_ord = 0u;
        float    min_a = 3.4e38f;
        while (mask != 0u) {
            uint32_t pos = zc_leech_ctz32(mask);
            float    vk  = zc_leech_isfinite_f32(v[pos]) ? v[pos] : 0.0f;
            float    av  = abs_v[pos];
            if (vk < 0.0f) {
                sign8 |= (1u << bit_ord);
                neg_par ^= 1u;
            }
            if (av < min_a) {
                min_a = av;
                min_ord = bit_ord;
            }
            mask &= (mask - 1u);
            ++bit_ord;
        }
        if (neg_par != 0u) {
            sign8 ^= (1u << min_ord);
        }
        return ZC_LEECH_TYPE3_OFFSET + (best_oct_idx << 7u) + (sign8 & 0x7Fu);
    } else {
        return ZC_LEECH_TYPE4_OFFSET + best_m4 * 24u + best_p4;
    }
}

/* ============================================================================
 * PART 4 — Fused 24D Dot Product & Packed Block Codecs (32-bit, 36-bit, 48-bit)
 * ============================================================================ */

/* Fused 24D dot product <q(code), xb> with ZERO dequantization buffer & ZERO weight muls:
 *   - Type-2 (2-sparse): 2 loads + 1 add/sub + 1 scale (*4)
 *   - Type-3 (8-sparse): 8 loads + 8 add/subs + 1 scale (*2)
 *   - Type-4 (dense):    24 add/subs + 1 boost (*4) */
static inline float zc_leech_block_dot_f32(uint32_t code, const float xb[24]) {
    if (code < ZC_LEECH_TYPE3_OFFSET) {
        uint32_t i = 0u;
        uint32_t j = 1u;
        float a;
        float b;
        zc_leech_pair24_decode(code >> 2u, &i, &j);
        a = ((code >> 1u) & 1u) ? -xb[i] : xb[i];
        b = (code & 1u) ? -xb[j] : xb[j];
        return 4.0f * (a + b);
    } else if (code < ZC_LEECH_TYPE4_OFFSET) {
        uint32_t off = code - ZC_LEECH_TYPE3_OFFSET;
        uint32_t oct_idx = off >> 7u;
        uint32_t lo7 = off & 0x7Fu;
        uint32_t sign8 = lo7 | ((zc_leech_popcnt32(lo7) & 1u) << 7u);
        uint32_t mask = zc_golay24_encode((uint32_t)ZC_LEECH_OCTAD_MSG[oct_idx]);
        uint32_t bit_ord = 0u;
        float    acc = 0.0f;
        while (mask != 0u) {
            uint32_t pos = zc_leech_ctz32(mask);
            acc += ((sign8 >> bit_ord) & 1u) ? -xb[pos] : xb[pos];
            mask &= (mask - 1u);
            ++bit_ord;
        }
        return 2.0f * acc;
    } else if (code < ZC_LEECH_MIN_VECTORS) {
        uint32_t off = code - ZC_LEECH_TYPE4_OFFSET;
        uint32_t m = off / 24u;
        uint32_t p = off % 24u;
        uint32_t cw = zc_golay24_encode(m);
        float    acc = 0.0f;
        uint32_t k;
        for (k = 0u; k < 24u; ++k) {
            acc += ((cw >> k) & 1u) ? -xb[k] : xb[k];
        }
        acc += ((cw >> p) & 1u) ? (4.0f * xb[p]) : (-4.0f * xb[p]);
        return acc;
    }
    return 0.0f;
}

/* --- Mode 0: 32-bit Self-Contained Block (18b code + 14b uBF14 scale = 1.3333 true bpw) --- */

static inline uint32_t zc_leech32_pack(uint32_t code, float scale) {
    uint32_t c = (code < ZC_LEECH_MIN_VECTORS) ? code : 0u;
    uint32_t u14 = zc_leech_ubf14_encode(scale);
    return (c & 0x3FFFFu) | (u14 << 18u);
}

static inline void zc_leech32_unpack(uint32_t blk, uint32_t *out_code, float *out_scale) {
    if (out_code != NULL) {
        *out_code = blk & 0x3FFFFu;
    }
    if (out_scale != NULL) {
        *out_scale = zc_leech_ubf14_decode(blk >> 18u);
    }
}

static inline int zc_leech32_dequantize_block_f32(uint32_t blk, float out[24]) {
    uint32_t code = 0u;
    float    scale = 0.0f;
    zc_leech32_unpack(blk, &code, &scale);
    return zc_leech_decode_code_f32(code, scale, out);
}

/* --- Mode 1: 36-bit Packed 2-Shell Block (18b code1 + 18b code2; 9 bytes per 2 blocks) --- */

static inline uint32_t zc_leech36_row_bytes(uint32_t blocks_per_row) {
    return (blocks_per_row * 9u + 1u) >> 1u;
}

static inline void zc_leech36_write_pair(
    uint8_t  out9[9],
    uint32_t c1_a,
    uint32_t c2_a,
    uint32_t c1_b,
    uint32_t c2_b
) {
    /* 72 bits total:
     *   bits [17: 0] = c1_a (18b)
     *   bits [35:18] = c2_a (18b)
     *   bits [53:36] = c1_b (18b)
     *   bits [71:54] = c2_b (18b) */
    uint64_t lo64 = ((uint64_t)(c1_a & 0x3FFFFu))
                  | ((uint64_t)(c2_a & 0x3FFFFu) << 18u)
                  | ((uint64_t)(c1_b & 0x3FFFFu) << 36u)
                  | ((uint64_t)(c2_b & 0x3FFu)   << 54u);
    uint8_t  hi8  = (uint8_t)((c2_b >> 10u) & 0xFFu);
    uint32_t i;
    for (i = 0u; i < 8u; ++i) {
        out9[i] = (uint8_t)((lo64 >> (i * 8u)) & 0xFFu);
    }
    out9[8] = hi8;
}

static inline void zc_leech36_read_pair(
    const uint8_t in9[9],
    uint32_t     *c1_a,
    uint32_t     *c2_a,
    uint32_t     *c1_b,
    uint32_t     *c2_b
) {
    uint64_t lo64 = 0u;
    uint32_t i;
    for (i = 0u; i < 8u; ++i) {
        lo64 |= ((uint64_t)in9[i]) << (i * 8u);
    }
    *c1_a = (uint32_t)(lo64 & 0x3FFFFu);
    *c2_a = (uint32_t)((lo64 >> 18u) & 0x3FFFFu);
    *c1_b = (uint32_t)((lo64 >> 36u) & 0x3FFFFu);
    *c2_b = (uint32_t)(((lo64 >> 54u) & 0x3FFu) | (((uint64_t)in9[8]) << 10u));
}

static inline void zc_leech36_write_single(uint8_t out5[5], uint32_t c1, uint32_t c2) {
    uint64_t v = ((uint64_t)(c1 & 0x3FFFFu)) | ((uint64_t)(c2 & 0x3FFFFu) << 18u);
    uint32_t i;
    for (i = 0u; i < 5u; ++i) {
        out5[i] = (uint8_t)((v >> (i * 8u)) & 0xFFu);
    }
}

static inline void zc_leech36_read_single(const uint8_t in5[5], uint32_t *c1, uint32_t *c2) {
    uint64_t v = 0u;
    uint32_t i;
    for (i = 0u; i < 5u; ++i) {
        v |= ((uint64_t)in5[i]) << (i * 8u);
    }
    *c1 = (uint32_t)(v & 0x3FFFFu);
    *c2 = (uint32_t)((v >> 18u) & 0x3FFFFu);
}

/* --- Mode 2: 48-bit (6-Byte) 2-Shell Block (18b c1 + 18b c2 + 6b qs1 + 6b qs2) --- */

static inline void zc_leech48_pack(
    uint8_t  out6[6],
    uint32_t code1,
    uint32_t code2,
    uint32_t qs1,
    uint32_t qs2
) {
    uint64_t v = ((uint64_t)(code1 & 0x3FFFFu))
               | ((uint64_t)(code2 & 0x3FFFFu) << 18u)
               | ((uint64_t)(qs1 & 0x3Fu)      << 36u)
               | ((uint64_t)(qs2 & 0x3Fu)      << 42u);
    uint32_t i;
    for (i = 0u; i < 6u; ++i) {
        out6[i] = (uint8_t)((v >> (i * 8u)) & 0xFFu);
    }
}

static inline void zc_leech48_unpack(
    const uint8_t in6[6],
    uint32_t     *out_code1,
    uint32_t     *out_code2,
    uint32_t     *out_qs1,
    uint32_t     *out_qs2
) {
    uint64_t v = 0u;
    uint32_t i;
    for (i = 0u; i < 6u; ++i) {
        v |= ((uint64_t)in6[i]) << (i * 8u);
    }
    if (out_code1 != NULL) { *out_code1 = (uint32_t)(v & 0x3FFFFu); }
    if (out_code2 != NULL) { *out_code2 = (uint32_t)((v >> 18u) & 0x3FFFFu); }
    if (out_qs1   != NULL) { *out_qs1   = (uint32_t)((v >> 36u) & 0x3Fu); }
    if (out_qs2   != NULL) { *out_qs2   = (uint32_t)((v >> 42u) & 0x3Fu); }
}

/* Helper: 2-stage residual Leech quantization of a single 24D block with joint 2x2 LS refinement. */
static inline void zc_leech_quantize_shell2_f32(
    const float v[24],
    uint32_t   *out_code1,
    uint32_t   *out_code2,
    float      *out_a1,
    float      *out_a2,
    uint32_t    type_counts[3]
) {
    float    a1 = 0.0f;
    float    a2 = 0.0f;
    uint32_t t1 = 2u;
    uint32_t t2 = 2u;
    uint32_t c1;
    uint32_t c2;
    int8_t   q1[24];
    int8_t   q2[24];
    float    res[24];
    int32_t  g12 = 0;
    float    b1 = 0.0f;
    float    b2 = 0.0f;
    float    det;
    uint32_t k;

    c1 = zc_leech_quantize_shell1_f32(v, &a1, &t1);
    (void)zc_leech_decode_code_i8(c1, q1);
    for (k = 0u; k < 24u; ++k) {
        float vk = zc_leech_isfinite_f32(v[k]) ? v[k] : 0.0f;
        res[k] = vk - a1 * (float)q1[k];
    }

    c2 = zc_leech_quantize_shell1_f32(res, &a2, &t2);
    (void)zc_leech_decode_code_i8(c2, q2);

    /* Exact 2x2 least-squares refinement for (a1, a2) when both stay non-negative. */
    for (k = 0u; k < 24u; ++k) {
        float vk = zc_leech_isfinite_f32(v[k]) ? v[k] : 0.0f;
        g12 += (int32_t)q1[k] * (int32_t)q2[k];
        b1  += vk * (float)q1[k];
        b2  += vk * (float)q2[k];
    }
    det = 1024.0f - (float)(g12 * g12);
    if (det > 1e-3f) {
        float a1_ls = (32.0f * b1 - (float)g12 * b2) / det;
        float a2_ls = (32.0f * b2 - (float)g12 * b1) / det;
        if (zc_leech_isfinite_f32(a1_ls) && zc_leech_isfinite_f32(a2_ls) &&
            a1_ls >= 0.0f && a2_ls >= 0.0f) {
            a1 = a1_ls;
            a2 = a2_ls;
        }
    }

    if (type_counts != NULL) {
        if (t1 >= 2u && t1 <= 4u) { ++type_counts[t1 - 2u]; }
        if (t2 >= 2u && t2 <= 4u) { ++type_counts[t2 - 2u]; }
    }
    *out_code1 = c1;
    *out_code2 = c2;
    *out_a1 = a1;
    *out_a2 = a2;
}

/* ============================================================================
 * PART 5 — Matrix Quantization, Honest True-bpw Accounting, & Fused GEMV
 * ============================================================================ */

typedef struct ZcLeechMatrix {
    const uint32_t *blocks32;       /* Mode 0: rows * blocks_per_row uint32_t (NULL otherwise) */
    const uint8_t  *packed_bytes;   /* Mode 1/2: rows * row_bytes bytes (NULL in Mode 0) */
    const float    *row_scale1;     /* Mode 1/2: rows floats (NULL in Mode 0) */
    const float    *row_scale2;     /* Mode 1/2: rows floats (NULL in Mode 0) */
    uint32_t        rows;
    uint32_t        cols;           /* must be multiple of 24 */
    uint32_t        blocks_per_row; /* cols / 24 */
    uint32_t        row_bytes;      /* byte stride per row of packed_bytes (0 in Mode 0) */
    uint8_t         mode;           /* ZC_LEECH_MODE_1S_32B / _2S_36B / _2S_48B */
} ZcLeechMatrix;

static inline uint32_t zc_leech_blocks_per_row(uint32_t cols) {
    return cols / ZC_LEECH_DIM;
}

/* Exact total memory footprint in bytes (INCLUDING EVERY scale/metadata byte!). */
static inline size_t zc_leech_total_bytes(const ZcLeechMatrix *m) {
    if (m == NULL) {
        return 0u;
    }
    if (m->mode == ZC_LEECH_MODE_1S_32B) {
        return (size_t)m->rows * (size_t)m->blocks_per_row * sizeof(uint32_t);
    }
    if (m->mode == ZC_LEECH_MODE_2S_36B || m->mode == ZC_LEECH_MODE_2S_48B) {
        size_t data_bytes = (size_t)m->rows * (size_t)m->row_bytes;
        size_t scale_bytes = (size_t)m->rows * 2u * sizeof(float);
        return data_bytes + scale_bytes;
    }
    return 0u;
}

/* Exact honest true effective bits-per-weight (EVERY code + block-scale + row-scale bit). */
static inline float zc_leech_honest_true_bpw(const ZcLeechMatrix *m) {
    size_t total_weights;
    if (m == NULL || m->rows == 0u || m->cols == 0u) {
        return 0.0f;
    }
    total_weights = (size_t)m->rows * (size_t)m->cols;
    return (8.0f * (float)zc_leech_total_bytes(m)) / (float)total_weights;
}

/* Quantize dense row-major FP32 matrix into Mode 0: self-contained 32-bit blocks (1.3333 true bpw). */
static inline int zc_leech_quantize_1s32_f32(
    const float *w_f32,
    uint32_t     rows,
    uint32_t     cols,
    uint32_t    *out_blocks32,
    uint32_t     out_type_counts[3]
) {
    uint32_t bpr;
    uint32_t r;
    if (w_f32 == NULL || out_blocks32 == NULL ||
        rows == 0u || cols == 0u || (cols % ZC_LEECH_DIM) != 0u) {
        return ZC_LEECH_ERR_ARG;
    }
    if (out_type_counts != NULL) {
        out_type_counts[0] = 0u;
        out_type_counts[1] = 0u;
        out_type_counts[2] = 0u;
    }
    bpr = zc_leech_blocks_per_row(cols);
    for (r = 0u; r < rows; ++r) {
        const float *wrow = w_f32 + (size_t)r * (size_t)cols;
        uint32_t    *brow = out_blocks32 + (size_t)r * (size_t)bpr;
        uint32_t     b;
        for (b = 0u; b < bpr; ++b) {
            float    alpha = 0.0f;
            uint32_t ty = 2u;
            uint32_t code = zc_leech_quantize_shell1_f32(wrow + (size_t)b * ZC_LEECH_DIM, &alpha, &ty);
            brow[b] = zc_leech32_pack(code, alpha);
            if (out_type_counts != NULL && ty >= 2u && ty <= 4u) {
                ++out_type_counts[ty - 2u];
            }
        }
    }
    return ZC_LEECH_OK;
}

/* Quantize dense row-major FP32 matrix into Mode 1: 2-stage 36-bit blocks + per-row FP32 scales. */
static inline int zc_leech_quantize_2s36_f32(
    const float *w_f32,
    uint32_t     rows,
    uint32_t     cols,
    uint8_t     *out_packed,
    float       *out_row_scale1,
    float       *out_row_scale2,
    uint32_t     out_type_counts[3]
) {
    uint32_t bpr;
    uint32_t rbytes;
    uint32_t r;
    if (w_f32 == NULL || out_packed == NULL || out_row_scale1 == NULL || out_row_scale2 == NULL ||
        rows == 0u || cols == 0u || (cols % ZC_LEECH_DIM) != 0u) {
        return ZC_LEECH_ERR_ARG;
    }
    if (out_type_counts != NULL) {
        out_type_counts[0] = 0u;
        out_type_counts[1] = 0u;
        out_type_counts[2] = 0u;
    }
    bpr = zc_leech_blocks_per_row(cols);
    rbytes = zc_leech36_row_bytes(bpr);

    for (r = 0u; r < rows; ++r) {
        const float *wrow = w_f32 + (size_t)r * (size_t)cols;
        uint8_t     *prow = out_packed + (size_t)r * (size_t)rbytes;
        float        sum_a1 = 0.0f;
        float        sum_a2 = 0.0f;
        uint32_t     b = 0u;
        size_t       byte_off = 0u;

        while (b + 1u < bpr) {
            uint32_t c1_a = 0u, c2_a = 0u, c1_b = 0u, c2_b = 0u;
            float    a1_a = 0.0f, a2_a = 0.0f, a1_b = 0.0f, a2_b = 0.0f;
            zc_leech_quantize_shell2_f32(wrow + (size_t)b * ZC_LEECH_DIM,
                                         &c1_a, &c2_a, &a1_a, &a2_a, out_type_counts);
            zc_leech_quantize_shell2_f32(wrow + (size_t)(b + 1u) * ZC_LEECH_DIM,
                                         &c1_b, &c2_b, &a1_b, &a2_b, out_type_counts);
            zc_leech36_write_pair(prow + byte_off, c1_a, c2_a, c1_b, c2_b);
            sum_a1 += a1_a + a1_b;
            sum_a2 += a2_a + a2_b;
            b += 2u;
            byte_off += 9u;
        }
        if (b < bpr) {
            uint32_t c1 = 0u, c2 = 0u;
            float    a1 = 0.0f, a2 = 0.0f;
            zc_leech_quantize_shell2_f32(wrow + (size_t)b * ZC_LEECH_DIM,
                                         &c1, &c2, &a1, &a2, out_type_counts);
            zc_leech36_write_single(prow + byte_off, c1, c2);
            sum_a1 += a1;
            sum_a2 += a2;
        }
        out_row_scale1[r] = sum_a1 / (float)bpr;
        out_row_scale2[r] = sum_a2 / (float)bpr;
    }
    return ZC_LEECH_OK;
}

/* Quantize dense row-major FP32 matrix into Mode 2: 2-stage 48-bit (6B) blocks + per-row FP32 scales.
 * Zero-malloc: performs a 2-pass row scan (Pass 1 finds max_a1/max_a2; Pass 2 packs 6-bit scales). */
static inline int zc_leech_quantize_2s48_f32(
    const float *w_f32,
    uint32_t     rows,
    uint32_t     cols,
    uint8_t     *out_packed48,
    float       *out_row_scale1,
    float       *out_row_scale2,
    uint32_t     out_type_counts[3]
) {
    uint32_t bpr;
    uint32_t rbytes;
    uint32_t r;
    if (w_f32 == NULL || out_packed48 == NULL || out_row_scale1 == NULL || out_row_scale2 == NULL ||
        rows == 0u || cols == 0u || (cols % ZC_LEECH_DIM) != 0u) {
        return ZC_LEECH_ERR_ARG;
    }
    if (out_type_counts != NULL) {
        out_type_counts[0] = 0u;
        out_type_counts[1] = 0u;
        out_type_counts[2] = 0u;
    }
    bpr = zc_leech_blocks_per_row(cols);
    rbytes = bpr * 6u;

    for (r = 0u; r < rows; ++r) {
        const float *wrow = w_f32 + (size_t)r * (size_t)cols;
        uint8_t     *prow = out_packed48 + (size_t)r * (size_t)rbytes;
        float        max_a1 = 0.0f;
        float        max_a2 = 0.0f;
        float        inv_s1 = 0.0f;
        float        inv_s2 = 0.0f;
        uint32_t     b;

        /* Pass 1: quantize codes into output buffer temporarily (qs1=qs2=0) and track max scales. */
        for (b = 0u; b < bpr; ++b) {
            uint32_t c1 = 0u, c2 = 0u;
            float    a1 = 0.0f, a2 = 0.0f;
            zc_leech_quantize_shell2_f32(wrow + (size_t)b * ZC_LEECH_DIM,
                                         &c1, &c2, &a1, &a2, out_type_counts);
            zc_leech48_pack(prow + (size_t)b * 6u, c1, c2, 0u, 0u);
            if (a1 > max_a1) { max_a1 = a1; }
            if (a2 > max_a2) { max_a2 = a2; }
        }

        if (max_a1 > 1e-30f && zc_leech_isfinite_f32(max_a1)) {
            out_row_scale1[r] = max_a1 / 63.0f;
            inv_s1 = 63.0f / max_a1;
        } else {
            out_row_scale1[r] = 0.0f;
        }
        if (max_a2 > 1e-30f && zc_leech_isfinite_f32(max_a2)) {
            out_row_scale2[r] = max_a2 / 63.0f;
            inv_s2 = 63.0f / max_a2;
        } else {
            out_row_scale2[r] = 0.0f;
        }

        /* Pass 2: fast O(24) scale recomputation from already-stored (c1, c2) -> pack 6-bit scales! */
        for (b = 0u; b < bpr; ++b) {
            const float *vb = wrow + (size_t)b * ZC_LEECH_DIM;
            uint8_t     *pb = prow + (size_t)b * 6u;
            uint32_t     c1 = 0u, c2 = 0u;
            int8_t       q1[24], q2[24];
            int32_t      g12 = 0;
            float        b1 = 0.0f, b2 = 0.0f;
            float        a1, a2, det;
            uint32_t     qs1 = 0u, qs2 = 0u;
            uint32_t     k;

            zc_leech48_unpack(pb, &c1, &c2, NULL, NULL);
            (void)zc_leech_decode_code_i8(c1, q1);
            (void)zc_leech_decode_code_i8(c2, q2);
            for (k = 0u; k < 24u; ++k) {
                float vk = zc_leech_isfinite_f32(vb[k]) ? vb[k] : 0.0f;
                g12 += (int32_t)q1[k] * (int32_t)q2[k];
                b1  += vk * (float)q1[k];
                b2  += vk * (float)q2[k];
            }
            a1 = b1 * (1.0f / 32.0f);
            a2 = (b2 - a1 * (float)g12) * (1.0f / 32.0f);
            det = 1024.0f - (float)(g12 * g12);
            if (det > 1e-3f) {
                float a1_ls = (32.0f * b1 - (float)g12 * b2) / det;
                float a2_ls = (32.0f * b2 - (float)g12 * b1) / det;
                if (zc_leech_isfinite_f32(a1_ls) && zc_leech_isfinite_f32(a2_ls) &&
                    a1_ls >= 0.0f && a2_ls >= 0.0f) {
                    a1 = a1_ls;
                    a2 = a2_ls;
                }
            }
            if (inv_s1 > 0.0f && a1 > 0.0f) {
                float qf = a1 * inv_s1 + 0.5f;
                qs1 = (qf >= 63.0f) ? 63u : (uint32_t)qf;
            }
            if (inv_s2 > 0.0f && a2 > 0.0f) {
                float qf = a2 * inv_s2 + 0.5f;
                qs2 = (qf >= 63.0f) ? 63u : (uint32_t)qf;
            }
            zc_leech48_pack(pb, c1, c2, qs1, qs2);
        }
    }
    return ZC_LEECH_OK;
}

/* Dequantize a full matrix row r into out_row[cols] (reference & distortion checker). */
static inline int zc_leech_dequantize_row_f32(
    const ZcLeechMatrix *m,
    uint32_t             r,
    float               *out_row
) {
    uint32_t bpr;
    uint32_t b;
    if (m == NULL || out_row == NULL || r >= m->rows ||
        m->cols == 0u || (m->cols % ZC_LEECH_DIM) != 0u ||
        m->blocks_per_row != (m->cols / ZC_LEECH_DIM)) {
        return ZC_LEECH_ERR_ARG;
    }
    bpr = m->blocks_per_row;

    if (m->mode == ZC_LEECH_MODE_1S_32B) {
        const uint32_t *brow;
        if (m->blocks32 == NULL) {
            return ZC_LEECH_ERR_ARG;
        }
        brow = m->blocks32 + (size_t)r * (size_t)bpr;
        for (b = 0u; b < bpr; ++b) {
            int rc = zc_leech32_dequantize_block_f32(brow[b], out_row + (size_t)b * ZC_LEECH_DIM);
            if (rc != ZC_LEECH_OK) {
                return rc;
            }
        }
        return ZC_LEECH_OK;
    } else if (m->mode == ZC_LEECH_MODE_2S_36B) {
        const uint8_t *prow;
        float          s1;
        float          s2;
        size_t         byte_off = 0u;
        if (m->packed_bytes == NULL || m->row_scale1 == NULL || m->row_scale2 == NULL ||
            m->row_bytes != zc_leech36_row_bytes(bpr)) {
            return ZC_LEECH_ERR_ARG;
        }
        prow = m->packed_bytes + (size_t)r * (size_t)m->row_bytes;
        s1 = m->row_scale1[r];
        s2 = m->row_scale2[r];
        b = 0u;
        while (b + 1u < bpr) {
            uint32_t c1_a = 0u, c2_a = 0u, c1_b = 0u, c2_b = 0u;
            int8_t   q1[24], q2[24];
            uint32_t k;
            zc_leech36_read_pair(prow + byte_off, &c1_a, &c2_a, &c1_b, &c2_b);
            if (zc_leech_decode_code_i8(c1_a, q1) != ZC_LEECH_OK ||
                zc_leech_decode_code_i8(c2_a, q2) != ZC_LEECH_OK) {
                return ZC_LEECH_ERR_CODE;
            }
            for (k = 0u; k < 24u; ++k) {
                out_row[(size_t)b * 24u + k] = s1 * (float)q1[k] + s2 * (float)q2[k];
            }
            if (zc_leech_decode_code_i8(c1_b, q1) != ZC_LEECH_OK ||
                zc_leech_decode_code_i8(c2_b, q2) != ZC_LEECH_OK) {
                return ZC_LEECH_ERR_CODE;
            }
            for (k = 0u; k < 24u; ++k) {
                out_row[(size_t)(b + 1u) * 24u + k] = s1 * (float)q1[k] + s2 * (float)q2[k];
            }
            b += 2u;
            byte_off += 9u;
        }
        if (b < bpr) {
            uint32_t c1 = 0u, c2 = 0u;
            int8_t   q1[24], q2[24];
            uint32_t k;
            zc_leech36_read_single(prow + byte_off, &c1, &c2);
            if (zc_leech_decode_code_i8(c1, q1) != ZC_LEECH_OK ||
                zc_leech_decode_code_i8(c2, q2) != ZC_LEECH_OK) {
                return ZC_LEECH_ERR_CODE;
            }
            for (k = 0u; k < 24u; ++k) {
                out_row[(size_t)b * 24u + k] = s1 * (float)q1[k] + s2 * (float)q2[k];
            }
        }
        return ZC_LEECH_OK;
    } else if (m->mode == ZC_LEECH_MODE_2S_48B) {
        const uint8_t *prow;
        float          rs1;
        float          rs2;
        if (m->packed_bytes == NULL || m->row_scale1 == NULL || m->row_scale2 == NULL ||
            m->row_bytes != bpr * 6u) {
            return ZC_LEECH_ERR_ARG;
        }
        prow = m->packed_bytes + (size_t)r * (size_t)m->row_bytes;
        rs1 = m->row_scale1[r];
        rs2 = m->row_scale2[r];
        for (b = 0u; b < bpr; ++b) {
            uint32_t c1 = 0u, c2 = 0u, qs1 = 0u, qs2 = 0u;
            int8_t   q1[24], q2[24];
            float    s1, s2;
            uint32_t k;
            zc_leech48_unpack(prow + (size_t)b * 6u, &c1, &c2, &qs1, &qs2);
            if (zc_leech_decode_code_i8(c1, q1) != ZC_LEECH_OK ||
                zc_leech_decode_code_i8(c2, q2) != ZC_LEECH_OK) {
                return ZC_LEECH_ERR_CODE;
            }
            s1 = rs1 * (float)qs1;
            s2 = rs2 * (float)qs2;
            for (k = 0u; k < 24u; ++k) {
                out_row[(size_t)b * 24u + k] = s1 * (float)q1[k] + s2 * (float)q2[k];
            }
        }
        return ZC_LEECH_OK;
    }
    return ZC_LEECH_ERR_ARG;
}

/* Fused zero-malloc Leech Lattice GEMV: y = W_leech * x across all 3 packed modes. */
static inline int zc_leech_gemv_f32(
    const ZcLeechMatrix *m,
    const float         *x,
    float               *y
) {
    uint32_t bpr;
    uint32_t r;

    if (m == NULL || x == NULL || y == NULL ||
        m->rows == 0u || m->cols == 0u || (m->cols % ZC_LEECH_DIM) != 0u ||
        m->blocks_per_row != (m->cols / ZC_LEECH_DIM)) {
        return ZC_LEECH_ERR_ARG;
    }
    bpr = m->blocks_per_row;

    if (m->mode == ZC_LEECH_MODE_1S_32B) {
        if (m->blocks32 == NULL) {
            return ZC_LEECH_ERR_ARG;
        }
        for (r = 0u; r < m->rows; ++r) {
            const uint32_t *brow = m->blocks32 + (size_t)r * (size_t)bpr;
            float           acc = 0.0f;
            uint32_t        b;
            for (b = 0u; b < bpr; ++b) {
                uint32_t code = 0u;
                float    scale = 0.0f;
                zc_leech32_unpack(brow[b], &code, &scale);
                acc += scale * zc_leech_block_dot_f32(code, x + (size_t)b * ZC_LEECH_DIM);
            }
            y[r] = acc;
        }
        return ZC_LEECH_OK;
    } else if (m->mode == ZC_LEECH_MODE_2S_36B) {
        if (m->packed_bytes == NULL || m->row_scale1 == NULL || m->row_scale2 == NULL ||
            m->row_bytes != zc_leech36_row_bytes(bpr)) {
            return ZC_LEECH_ERR_ARG;
        }
        for (r = 0u; r < m->rows; ++r) {
            const uint8_t *prow = m->packed_bytes + (size_t)r * (size_t)m->row_bytes;
            float          acc1 = 0.0f;
            float          acc2 = 0.0f;
            uint32_t       b = 0u;
            size_t         byte_off = 0u;
            while (b + 1u < bpr) {
                uint32_t c1_a = 0u, c2_a = 0u, c1_b = 0u, c2_b = 0u;
                const float *xa = x + (size_t)b * ZC_LEECH_DIM;
                const float *xb = xa + ZC_LEECH_DIM;
                zc_leech36_read_pair(prow + byte_off, &c1_a, &c2_a, &c1_b, &c2_b);
                acc1 += zc_leech_block_dot_f32(c1_a, xa) + zc_leech_block_dot_f32(c1_b, xb);
                acc2 += zc_leech_block_dot_f32(c2_a, xa) + zc_leech_block_dot_f32(c2_b, xb);
                b += 2u;
                byte_off += 9u;
            }
            if (b < bpr) {
                uint32_t c1 = 0u, c2 = 0u;
                const float *xb = x + (size_t)b * ZC_LEECH_DIM;
                zc_leech36_read_single(prow + byte_off, &c1, &c2);
                acc1 += zc_leech_block_dot_f32(c1, xb);
                acc2 += zc_leech_block_dot_f32(c2, xb);
            }
            y[r] = m->row_scale1[r] * acc1 + m->row_scale2[r] * acc2;
        }
        return ZC_LEECH_OK;
    } else if (m->mode == ZC_LEECH_MODE_2S_48B) {
        if (m->packed_bytes == NULL || m->row_scale1 == NULL || m->row_scale2 == NULL ||
            m->row_bytes != bpr * 6u) {
            return ZC_LEECH_ERR_ARG;
        }
        for (r = 0u; r < m->rows; ++r) {
            const uint8_t *prow = m->packed_bytes + (size_t)r * (size_t)m->row_bytes;
            float          rs1 = m->row_scale1[r];
            float          rs2 = m->row_scale2[r];
            float          acc1 = 0.0f;
            float          acc2 = 0.0f;
            uint32_t       b;
            for (b = 0u; b < bpr; ++b) {
                uint32_t c1 = 0u, c2 = 0u, qs1 = 0u, qs2 = 0u;
                const float *xb = x + (size_t)b * ZC_LEECH_DIM;
                zc_leech48_unpack(prow + (size_t)b * 6u, &c1, &c2, &qs1, &qs2);
                acc1 += (float)qs1 * zc_leech_block_dot_f32(c1, xb);
                acc2 += (float)qs2 * zc_leech_block_dot_f32(c2, xb);
            }
            y[r] = rs1 * acc1 + rs2 * acc2;
        }
        return ZC_LEECH_OK;
    }
    return ZC_LEECH_ERR_ARG;
}

#ifdef __cplusplus
}
#endif

#endif /* ZCVID_LEECH_VQ_H */
