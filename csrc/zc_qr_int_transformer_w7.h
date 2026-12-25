#ifndef ZCVID_QR_INT_TRANSFORMER_W7_H
#define ZCVID_QR_INT_TRANSFORMER_W7_H

/*
 * ZC — Wave 7: Ultra-Sub-Bit `0.250000 bpw` (`1-vqtbl4q`, `Q025-HYPER128-K6`)
 * & `0.375000 bpw` (`2-vqtbl4q`, `Q0375-MCRT4D-K6`) Codebooks (>96% Shannon)
 * + 100% Zero-FP Pure-Integer (`int16`/`int32`/`int64` ONLY) `2,888 <= 2,953`-Byte
 * `"ZCI7"` QR v40-L Causal Multi-Head Self-Attention Transformer with
 * Certified Integer LUT-Exp Softmax, Exact `isqrt64` RMSNorm, Live `512 B`
 * `0.50 bpw` KV-Cache (`32x` vs fp16), and Joint Matryoshka Preview+Full!
 *
 * Strict ISO C11, ZERO FP types, ZERO libm headers, ZERO `-lm`, ZERO heap
 * allocations (`0 malloc/free`), `memcpy`-only wire deserialization,
 * `_Alignas(16)` (MSVC `__declspec(align(16))`), bit-exact ARM64 NEON vs
 * scalar (`-DZC_QR_W7_FORCE_SCALAR`) determinism across compilers & ISAs.
 */

#include <stddef.h>
#include <stdint.h>
#include <string.h>

#if defined(__aarch64__) && !defined(ZC_QR_W7_FORCE_SCALAR)
#include <arm_neon.h>
#define ZC_W7_USE_NEON 1
#else
#define ZC_W7_USE_NEON 0
#endif

#if defined(_MSC_VER)
#define ZC_W7_ALIGN16 __declspec(align(16))
#else
#define ZC_W7_ALIGN16 _Alignas(16)
#endif

#ifdef __cplusplus
extern "C" {
#endif

/* ============================================================================
 * 1. Canonical Wave-7 Constants & `"ZCI7"` QR v40-L Capsule Budget
 *    (Bit-Exact with `lean4/ZcvidSubBitVqIntTransformer.lean`)
 * ============================================================================ */

#define ZC_W7_QR_V40L_MAX_BYTES 2953u

#define ZC_W7_VOCAB             64u
#define ZC_W7_CTX               64u
#define ZC_W7_EDIM              8u
#define ZC_W7_STEM              16u    /* Causal 2-token stem [E[t], E[t-1]] */
#define ZC_W7_DMODEL            64u    /* 4 heads x 16 dims */
#define ZC_W7_NHEADS            4u
#define ZC_W7_DHEAD             16u
#define ZC_W7_DFF_IN            96u    /* [0.4*XS(16)+WO@ctx(64), ctx_h2(16), ctx_h3(16)] */
#define ZC_W7_DFF               176u   /* 11 strips of 16 */

#define ZC_W7_HEADER_BYTES      32u
#define ZC_W7_SCALES_Q16_COUNT  11u
#define ZC_W7_EMB_BYTES         256u   /* 64 * 8 / 2 signed int4 nibbles */
#define ZC_W7_W1_SCALES         44u    /* 176 / 4 uint8 group scales */
#define ZC_W7_WH_SCALES         64u    /* 64 uint8 output channel scales */
#define ZC_W7_B1_BYTES          176u   /* 176 int8 FFN biases */
#define ZC_W7_BH_BYTES          64u    /* 64 int8 head biases */
#define ZC_W7_META_BYTES        648u   /* 44 + 256 + 44 + 64 + 176 + 64 */

#define ZC_W7_WQ_BYTES          64u    /* 64 * 16 / 16 (exact 0.50 bpw) */
#define ZC_W7_WK_BYTES          64u    /* 64 * 16 / 16 (exact 0.50 bpw) */
#define ZC_W7_WV_BYTES          64u    /* 64 * 16 / 16 (exact 0.50 bpw) */
#define ZC_W7_WO_BYTES          256u   /* 64 * 64 / 16 (exact 0.50 bpw) */
#define ZC_W7_ATTN_BYTES        448u   /* 64 + 64 + 64 + 256 */

#define ZC_W7_W1_STREAM_BYTES   528u   /* 176 * 96 / 32 (exact 0.25 bpw per stream) */
#define ZC_W7_WH_STREAM_BYTES   352u   /* 64 * 176 / 32 (exact 0.25 bpw per stream) */
#define ZC_W7_STREAM_A_BYTES    880u   /* 528 + 352 */
#define ZC_W7_STREAM_B_BYTES    880u   /* 528 + 352 */

#define ZC_W7_PREVIEW_BYTES     2008u  /* 32 + 648 + 448 + 880 */
#define ZC_W7_CAPSULE_BYTES     2888u  /* 32 + 648 + 448 + 880 + 880 <= 2,953 B (65 B margin!) */
#define ZC_W7_KV_CACHE_BYTES    512u   /* 2 * 64 * 4 * 1 B (32x vs 16,384 B fp16!) */

#define ZC_W7_MAGIC_ZCI7        0x3749435Au /* "ZCI7" little-endian */
#define ZC_W7_FORMAT_VERSION    7u
#define ZC_W7_FLAG_HAS_STREAM_B 1u
#define ZC_W7_FLAG_LIVE_KV_050  2u
#define ZC_W7_FLAG_ZERO_FP      4u

#define ZC_W7_Q15_ONE           32768
#define ZC_W7_Q16_ONE           65536u
#define ZC_W7_SCALE_Q16_MAX     (1u << 24)
#define ZC_W7_RMSNORM_GAIN      256
#define ZC_W7_ACT_I10_MAX       1023
#define ZC_W7_Q12_CLAMP         (1 << 24)

/* Ultra-sub-bit QR v40-L weight capacities (32 B header -> 2,921 B payload) */
#define ZC_W7_QR_PAYLOAD_BYTES  (ZC_W7_QR_V40L_MAX_BYTES - ZC_W7_HEADER_BYTES)
#define ZC_W7_QR_CAP_W_025      (ZC_W7_QR_PAYLOAD_BYTES * 32u)       /* 93,472 > 90,000 weights */
#define ZC_W7_QR_CAP_W_0375     (((ZC_W7_QR_PAYLOAD_BYTES * 8u) / 3u) * 8u) /* 62,312 > 60,000 weights */

enum ZcW7Err {
    ZC_W7_OK               =  0,
    ZC_W7_ERR_BAD_ARGS     = -1,
    ZC_W7_ERR_TRUNCATED    = -2,
    ZC_W7_ERR_BAD_MAGIC    = -3,
    ZC_W7_ERR_BAD_HEADER   = -4,
    ZC_W7_ERR_OVERSIZED    = -5,
    ZC_W7_ERR_CRC_A        = -6,
    ZC_W7_ERR_CRC_B        = -7,
    ZC_W7_ERR_PARTIAL_B    = -8,
    ZC_W7_ERR_BAD_RESERVED = -9
};

static const char ZC_W7_VOCAB64[65] =
    " \nabcdefghijklmnopqrstuvwxyz0123456789_:=+-*/<>!?,.;()[]{}#%@&^";

/* Target A1: `0.250000 bpw` `Q025-HYPER128-K6` (`1-vqtbl4q` + sign bit, L=21, per=2,097,151) */
#define ZC_W7_Q025_BITS         21u
#define ZC_W7_Q025_FB21         0x155A67u
static const int8_t ZC_W7_Q025_T[4][64] = {
    {0,4,5,0,-4,2,-6,-4,0,-2,0,0,4,-2,-4,-4,0,0,4,0,0,0,0,6,4,0,-4,0,0,4,-4,0,
     -6,0,-5,-6,5,2,-4,6,2,-5,4,0,0,0,5,0,5,-5,0,-4,-5,2,-6,-4,4,2,-2,4,4,-10,-5,0},
    {-6,0,0,4,4,2,0,-4,6,2,0,4,4,2,4,0,4,0,0,-5,0,0,-10,0,0,0,0,0,0,4,0,6,
     0,4,5,6,-5,-2,0,6,-2,5,4,-6,0,-4,5,4,5,5,4,0,-5,2,0,-4,-4,2,-2,-4,-4,0,-5,4},
    {0,-4,0,-4,0,-2,6,0,6,-2,0,4,-4,-2,0,0,0,6,4,0,5,-4,0,0,-4,4,4,-10,0,4,-4,-6,
     -6,4,5,0,5,-2,-4,0,-2,5,0,0,-6,4,5,0,-5,-5,-4,0,-5,2,0,0,0,-2,-2,4,-4,0,5,4},
    {6,0,0,0,0,2,0,4,0,-2,-5,-4,0,2,-4,-4,4,6,4,0,0,4,0,-6,-4,4,-4,0,10,0,0,0,
     0,0,5,0,-5,2,4,0,-2,-5,4,-6,6,-4,-5,-4,-5,-5,-4,4,-5,2,-6,0,-4,-2,2,0,0,0,-5,4}
};

/* Target A2: `0.375000 bpw` `Q0375-MCRT4D-K6` (`2-vqtbl4q + 1 vadd`, 13b x 8b, lcm=2,088,705) */
#define ZC_W7_Q0375_FBA13       0x15D5u
#define ZC_W7_Q0375_FBB8        0xE7u
static const int8_t ZC_W7_Q0375_A[4][64] = {
    {-2,2,0,0,-2,2,0,0,0,0,-2,2,-4,4,5,-5,-4,4,-2,2,-4,4,-4,4,0,0,4,-4,5,-5,2,-2,
     0,0,-5,5,-4,4,-2,2,0,0,5,-5,0,0,4,-4,0,0,2,-2,-5,5,-5,5,0,0,-6,6,-2,2,-4,4},
    {-2,2,5,-5,2,-2,0,0,0,0,2,-2,-4,4,0,0,-4,4,2,-2,-4,4,4,-4,6,-6,-4,4,0,0,-2,2,
     -5,5,0,0,4,-4,-2,2,5,-5,0,0,0,0,4,-4,0,0,2,-2,-5,5,5,-5,5,-5,0,0,-2,2,4,-4},
    {-2,2,-5,5,2,-2,5,-5,0,0,-2,2,4,-4,-5,5,-4,4,2,-2,-4,4,-4,4,0,0,-4,4,0,0,2,-2,
     0,0,0,0,-4,4,2,-2,5,-5,5,-5,6,-6,-4,4,-5,5,-2,2,0,0,0,0,0,0,0,0,-2,2,4,-4},
    {-2,2,0,0,2,-2,5,-5,-6,6,2,-2,4,-4,0,0,-4,4,-2,2,4,-4,4,-4,0,0,-4,4,-5,5,2,-2,
     5,-5,-5,5,-4,4,2,-2,0,0,0,0,0,0,4,-4,5,-5,2,-2,0,0,0,0,5,-5,0,0,2,-2,-4,4}
};
static const int8_t ZC_W7_Q0375_B[4][64] = {
    {0,0,3,-3,0,0,0,0,0,0,1,-1,3,-3,0,0,0,0,0,0,-1,1,-1,1,0,0,3,-3,3,-3,-1,1,
     3,-3,-3,3,-3,3,0,0,-3,3,-3,3,1,-1,3,-3,3,-3,-1,1,4,-4,3,-3,1,-1,3,-3,-1,1,-3,3},
    {0,0,3,-3,-3,3,3,-3,4,-4,-1,1,3,-3,0,0,-3,3,0,0,1,-1,-1,1,-3,3,-3,3,-3,3,1,-1,
     -3,3,0,0,0,0,0,0,0,0,3,-3,1,-1,0,0,3,-3,-1,1,0,0,3,-3,-1,1,-3,3,-1,1,-3,3},
    {3,-3,0,0,-3,3,-3,3,0,0,1,-1,-3,3,4,-4,0,0,-3,3,-1,1,-1,1,0,0,3,-3,-3,3,1,-1,
     -3,3,0,0,0,0,0,0,3,-3,-3,3,1,-1,3,-3,3,-3,1,-1,0,0,-3,3,-1,1,0,0,1,-1,-3,3},
    {3,-3,0,0,0,0,0,0,0,0,-1,1,3,-3,0,0,-3,3,3,-3,-1,1,1,-1,3,-3,3,-3,3,-3,1,-1,
     -3,3,3,-3,-3,3,-4,4,0,0,3,-3,1,-1,0,0,-3,3,1,-1,0,0,-3,3,1,-1,0,0,-1,1,-3,3}
};

/* Portable 16-Byte NONUNIF54-MCRT-K4 (4b x 4b for Attn & Live KV-Cache) */
#define ZC_W7_NU54_K4_FBA4      0x03u
#define ZC_W7_NU54_K4_FBB4      0x09u
static const uint8_t ZC_W7_NU54_M[8] = {
    0x09u, 0x0Au, 0x09u, 0x0Du, 0x0Fu, 0x0Du, 0x0Du, 0x0Cu
};

/* Multi-Scale Shift-Invariant Causal ALiBi Slopes in exact Q8 (256 = 1.0 nat) */
static const int32_t ZC_W7_ALIBI_Q8[ZC_W7_NHEADS] = { 461, 128, 31, 0 };

/* Certified Monotone Integer Exp LUT in Q15: round(32768 * exp(-k / 32)) for k in 0..255 */
static const uint16_t ZC_W7_EXP_LUT_Q15[256] = {
    32768u, 31760u, 30783u, 29836u, 28918u, 28028u, 27166u, 26330u, 25520u, 24735u, 23974u, 23236u, 22521u, 21828u, 21157u, 20506u,
    19875u, 19263u, 18671u, 18096u, 17539u, 17000u, 16477u, 15970u, 15479u, 15002u, 14541u, 14093u, 13660u, 13239u, 12832u, 12437u,
    12055u, 11684u, 11324u, 10976u, 10638u, 10311u,  9994u,  9686u,  9388u,  9099u,  8819u,  8548u,  8285u,  8030u,  7783u,  7544u,
     7312u,  7087u,  6869u,  6657u,  6452u,  6254u,  6061u,  5875u,  5694u,  5519u,  5349u,  5185u,  5025u,  4871u,  4721u,  4575u,
     4435u,  4298u,  4166u,  4038u,  3914u,  3793u,  3676u,  3563u,  3454u,  3347u,  3244u,  3145u,  3048u,  2954u,  2863u,  2775u,
     2690u,  2607u,  2527u,  2449u,  2374u,  2301u,  2230u,  2161u,  2095u,  2030u,  1968u,  1907u,  1849u,  1792u,  1737u,  1683u,
     1631u,  1581u,  1533u,  1485u,  1440u,  1395u,  1352u,  1311u,  1271u,  1231u,  1194u,  1157u,  1121u,  1087u,  1053u,  1021u,
      990u,   959u,   930u,   901u,   873u,   846u,   820u,   795u,   771u,   747u,   724u,   702u,   680u,   659u,   639u,   619u,
      600u,   582u,   564u,   546u,   530u,   513u,   498u,   482u,   467u,   453u,   439u,   426u,   412u,   400u,   387u,   376u,
      364u,   353u,   342u,   331u,   321u,   311u,   302u,   292u,   283u,   275u,   266u,   258u,   250u,   242u,   235u,   228u,
      221u,   214u,   207u,   201u,   195u,   189u,   183u,   177u,   172u,   167u,   162u,   157u,   152u,   147u,   143u,   138u,
      134u,   130u,   126u,   122u,   118u,   115u,   111u,   108u,   104u,   101u,    98u,    95u,    92u,    89u,    86u,    84u,
       81u,    79u,    76u,    74u,    72u,    69u,    67u,    65u,    63u,    61u,    59u,    58u,    56u,    54u,    52u,    51u,
       49u,    48u,    46u,    45u,    43u,    42u,    41u,    40u,    38u,    37u,    36u,    35u,    34u,    33u,    32u,    31u,
       30u,    29u,    28u,    27u,    26u,    26u,    25u,    24u,    23u,    23u,    22u,    21u,    21u,    20u,    19u,    19u,
       18u,    18u,    17u,    17u,    16u,    16u,    15u,    15u,    14u,    14u,    13u,    13u,    12u,    12u,    12u,    11u
};

/* ============================================================================
 * 2. Pure-Integer Portable Helpers, Exact `isqrt64`, RMSNorm & LUT-Exp Softmax
 *    (100% ISO C11 Standard-Defined, Bit-Exact Across Every Compiler & ISA!)
 * ============================================================================ */

static inline uint32_t zc_w7_parity8(uint32_t x) {
    x ^= x >> 4;
    x ^= x >> 2;
    x ^= x >> 1;
    return x & 1u;
}

static inline uint32_t zc_w7_lfsr_step32(uint32_t r, uint32_t u, uint32_t bits, uint32_t fb) {
    uint32_t top = (r >> (bits - 1u)) & 1u;
    uint32_t mask = (1u << bits) - 1u;
    return (((r << 1) & mask) ^ (top ? fb : 0u) ^ (u & 1u));
}

static inline int zc_w7_char_to_id(char ch) {
    for (int i = 0; i < (int)ZC_W7_VOCAB; ++i) {
        if (ZC_W7_VOCAB64[i] == ch) return i;
    }
    return 0;
}

/* Portable ISO C11 truncating power-of-2 division (zero impl-defined negative shift!) */
static inline int64_t zc_w7_div_pow2_i64(int64_t v, unsigned sh) {
    if (v >= 0) return (int64_t)((uint64_t)v >> sh);
    return -(int64_t)((uint64_t)(-v) >> sh);
}

static inline int32_t zc_w7_clamp_i32(int64_t v, int32_t lo, int32_t hi) {
    if (v < (int64_t)lo) return lo;
    if (v > (int64_t)hi) return hi;
    return (int32_t)v;
}

/* Exact restoring integer square root: returns r such that r^2 <= n < (r+1)^2 for ALL uint64_t n */
static inline uint64_t zc_w7_isqrt64(uint64_t n) {
    uint64_t res = 0u;
    uint64_t bit = 1ULL << 62;
    while (bit > n) bit >>= 2;
    while (bit != 0u) {
        if (n >= res + bit) {
            n -= res + bit;
            res = (res >> 1) + bit;
        } else {
            res >>= 1;
        }
        bit >>= 2;
    }
    return res;
}

/* Certified Pure-Integer RMSNorm: maps int32_t x[n] -> int16_t y[n] in [-1023, +1023]
   with exact denom = isqrt64(mean_sq + 1) >= 1 (0 div-by-zero even on the zero vector!) */
static inline void zc_w7_int_rmsnorm_i16(const int32_t *x, size_t n, int16_t *y_out) {
    if (n == 0u) return;
    uint64_t sum_sq = 0u;
    for (size_t i = 0u; i < n; ++i) {
        int64_t xi = (int64_t)x[i];
        int64_t sq = xi * xi;
        sum_sq += (uint64_t)sq;
    }
    uint64_t mean_sq = sum_sq / (uint64_t)n;
    uint64_t denom = zc_w7_isqrt64(mean_sq + 1ULL);
    if (denom == 0u) denom = 1u;
    for (size_t i = 0u; i < n; ++i) {
        int64_t num = (int64_t)x[i] * (int64_t)ZC_W7_RMSNORM_GAIN;
        int64_t q = num / (int64_t)denom;
        if (q < -(int64_t)ZC_W7_ACT_I10_MAX) q = -(int64_t)ZC_W7_ACT_I10_MAX;
        if (q >  (int64_t)ZC_W7_ACT_I10_MAX) q =  (int64_t)ZC_W7_ACT_I10_MAX;
        y_out[i] = (int16_t)q;
    }
}

/* Certified Monotone Pure-Integer LUT-Exp Softmax in Q15 (0 <= p_i <= 32768, sum p_i <= 32768) */
static inline uint64_t zc_w7_int_softmax_q15(
    const int32_t *logits_q8, size_t n, int32_t *probs_q15
) {
    if (n == 0u) return 0u;
    int32_t mx = logits_q8[0];
    for (size_t i = 1u; i < n; ++i) {
        if (logits_q8[i] > mx) mx = logits_q8[i];
    }
    uint64_t denom = 0u;
    for (size_t i = 0u; i < n; ++i) {
        int64_t delta = (int64_t)mx - (int64_t)logits_q8[i];
        uint32_t w = 0u;
        if (delta < 2048LL) {
            w = (uint32_t)ZC_W7_EXP_LUT_Q15[(uint32_t)((uint64_t)delta >> 3)];
        }
        probs_q15[i] = (int32_t)w;
        denom += (uint64_t)w;
    }
    for (size_t i = 0u; i < n; ++i) {
        uint64_t num = (uint64_t)(uint32_t)probs_q15[i] * (uint64_t)ZC_W7_Q15_ONE;
        probs_q15[i] = (int32_t)(num / denom);
    }
    return denom;
}

/* Pure-Integer 10-Bit Activation Quantizer: maps x_q12[n] -> q_out[n] in [-1023, +1023],
   returning scale_q20 >= 1 such that x_q12[i] / 4096 ~= q_out[i] * scale_q20 / 2^20 */
static inline int32_t zc_w7_quant_act_i10_i32(const int32_t *x_q12, size_t n, int16_t *q_out) {
    int64_t mx = 0;
    for (size_t i = 0u; i < n; ++i) {
        int64_t a = (x_q12[i] >= 0) ? (int64_t)x_q12[i] : -(int64_t)x_q12[i];
        if (a > mx) mx = a;
    }
    if (mx == 0) {
        for (size_t i = 0u; i < n; ++i) q_out[i] = 0;
        return 1;
    }
    for (size_t i = 0u; i < n; ++i) {
        int64_t v = ((int64_t)x_q12[i] * (int64_t)ZC_W7_ACT_I10_MAX) / mx;
        if (v < -(int64_t)ZC_W7_ACT_I10_MAX) v = -(int64_t)ZC_W7_ACT_I10_MAX;
        if (v >  (int64_t)ZC_W7_ACT_I10_MAX) v =  (int64_t)ZC_W7_ACT_I10_MAX;
        q_out[i] = (int16_t)v;
    }
    int64_t sc_q20 = (mx * 256LL + 511LL) / (int64_t)ZC_W7_ACT_I10_MAX;
    if (sc_q20 < 1LL) sc_q20 = 1LL;
    if (sc_q20 > (int64_t)ZC_W7_SCALE_Q16_MAX) sc_q20 = (int64_t)ZC_W7_SCALE_Q16_MAX;
    return (int32_t)sc_q20;
}

/* ============================================================================
 * 3. Wave-7 Exact Integer Codebook & Live KV-Cache Tables (ZERO FP!)
 * ============================================================================ */

typedef struct {
    int8_t  nu54_a[2][16];
    int8_t  nu54_b[2][16];
    int8_t  walsh_a[16][16];  /* Orthogonal Split-Hadamard H16 Stream A (0.25 bpw, +-5 * H_even) */
    int8_t  walsh_b[16][16];  /* Orthogonal Split-Hadamard H16 Stream B (+0.25 bpw, {0} + +-3 * H_odd + +-2 * H_15) */
    uint8_t step4_a[16][2];
    uint8_t step4_b[16][2];
    uint8_t prev4_a[16][2];
    uint8_t prev4_b[16][2];
    int8_t  kv_vec[256][16];  /* Exact 256-codeword 0.50 bpw 2-vqtbl KV dictionary */
    int32_t kv_norm2_i32[256];
} ZcW7Tables;

static inline void zc_w7_tables_init(ZcW7Tables *t) {
    /* Orthogonal Split-Hadamard H16 Matryoshka (Stream A _|_ Stream B identically!) */
    for (uint32_t k = 0u; k < 8u; ++k) {
        uint32_t ra = 2u * k;
        for (uint32_t c = 0u; c < 16u; ++c) {
            int pa = zc_w7_parity8(ra & c) ? -5 : 5;
            t->walsh_a[2u * k + 0u][c] = (int8_t)pa;
            t->walsh_a[2u * k + 1u][c] = (int8_t)(-pa);
        }
    }
    for (uint32_t c = 0u; c < 16u; ++c) t->walsh_b[0][c] = 0;
    for (uint32_t k = 0u; k < 7u; ++k) {
        uint32_t rb = 2u * k + 1u;
        for (uint32_t c = 0u; c < 16u; ++c) {
            int pb = zc_w7_parity8(rb & c) ? -3 : 3;
            t->walsh_b[1u + 2u * k + 0u][c] = (int8_t)pb;
            t->walsh_b[1u + 2u * k + 1u][c] = (int8_t)(-pb);
        }
    }
    for (uint32_t c = 0u; c < 16u; ++c) {
        t->walsh_b[15][c] = (int8_t)(zc_w7_parity8(15u & c) ? -2 : 2);
    }
    for (uint32_t i = 0u; i < 16u; ++i) {
        t->nu54_a[0][i] = (int8_t)(5 * ((int)zc_w7_parity8(i & ZC_W7_NU54_M[0]) - (int)zc_w7_parity8(i & ZC_W7_NU54_M[1])));
        t->nu54_a[1][i] = (int8_t)(5 * ((int)zc_w7_parity8(i & ZC_W7_NU54_M[2]) - (int)zc_w7_parity8(i & ZC_W7_NU54_M[3])));
        t->nu54_b[0][i] = (int8_t)(4 * ((int)zc_w7_parity8(i & ZC_W7_NU54_M[4]) - (int)zc_w7_parity8(i & ZC_W7_NU54_M[5])));
        t->nu54_b[1][i] = (int8_t)(4 * ((int)zc_w7_parity8(i & ZC_W7_NU54_M[6]) - (int)zc_w7_parity8(i & ZC_W7_NU54_M[7])));
        for (uint32_t u = 0u; u < 2u; ++u) {
            uint8_t na = (uint8_t)zc_w7_lfsr_step32(i, u, 4u, ZC_W7_NU54_K4_FBA4);
            uint8_t nb = (uint8_t)zc_w7_lfsr_step32(i, u, 4u, ZC_W7_NU54_K4_FBB4);
            t->step4_a[i][u] = na;
            t->step4_b[i][u] = nb;
            t->prev4_a[na][u] = (uint8_t)i;
            t->prev4_b[nb][u] = (uint8_t)i;
        }
    }
    for (uint32_t code = 0u; code < 256u; ++code) {
        uint8_t ra = 1u, rb = 1u;
        int32_t n2 = 0;
        for (int st = 0; st < 8; ++st) {
            uint8_t u = (uint8_t)((code >> st) & 1u);
            ra = t->step4_a[ra][u];
            rb = t->step4_b[rb][u];
            int8_t w0 = (int8_t)(t->nu54_a[0][ra] + t->nu54_b[0][rb]);
            int8_t w1 = (int8_t)(t->nu54_a[1][ra] + t->nu54_b[1][rb]);
            t->kv_vec[code][st * 2 + 0] = w0;
            t->kv_vec[code][st * 2 + 1] = w1;
            n2 += (int32_t)w0 * (int32_t)w0 + (int32_t)w1 * (int32_t)w1;
        }
        t->kv_norm2_i32[code] = n2;
    }
}

/* ============================================================================
 * 4. Strict-Aliasing-Safe Split-Byte `int16` `1-vqtbl` & `2-vqtbl` Kernels
 *    (Bit-Exact ARM64 NEON vs Scalar Parity!)
 * ============================================================================ */

static inline void zc_w7_split_i16_pack(const int16_t *src, size_t n, uint8_t *lo, uint8_t *hi) {
    for (size_t i = 0u; i < n; ++i) {
        uint16_t u;
        memcpy(&u, &src[i], sizeof(u));
        lo[i] = (uint8_t)(u & 0xFFu);
        hi[i] = (uint8_t)((u >> 8) & 0xFFu);
    }
}

/* 4.1 Target A1: `0.250000 bpw` `Q025-HYPER128-K6` (`1-vqtbl4q` + sign bit, d=4, L=21) */
static inline void zc_w7_q025_matvec_i8(
    const uint8_t *w_bytes, const int8_t *x, int32_t *y,
    size_t M, size_t K
) {
    const size_t nsteps = K / 4u;
    const size_t row_bytes = K / 32u;
    for (size_t r = 0u; r < M; ++r) y[r] = 0;

    for (size_t r0 = 0u; r0 < M; r0 += 64u) {
        const size_t rcnt = (r0 + 64u <= M) ? 64u : (M - r0);
        uint32_t st_r[64];
        int32_t acc[64];
        for (size_t i = 0u; i < 64u; ++i) { st_r[i] = 0u; acc[i] = 0; }

        for (size_t st = 0u; st < nsteps; ++st) {
            int32_t x0 = (int32_t)x[st * 4u + 0u];
            int32_t x1 = (int32_t)x[st * 4u + 1u];
            int32_t x2 = (int32_t)x[st * 4u + 2u];
            int32_t x3 = (int32_t)x[st * 4u + 3u];
            int16_t lut[64];
            for (uint32_t j = 0u; j < 64u; ++j) {
                lut[j] = (int16_t)((int32_t)ZC_W7_Q025_T[0][j] * x0 +
                                   (int32_t)ZC_W7_Q025_T[1][j] * x1 +
                                   (int32_t)ZC_W7_Q025_T[2][j] * x2 +
                                   (int32_t)ZC_W7_Q025_T[3][j] * x3);
            }
            ZC_W7_ALIGN16 uint8_t a_lo[64], a_hi[64];
            zc_w7_split_i16_pack(lut, 64u, a_lo, a_hi);
#if ZC_W7_USE_NEON
            uint8x16x4_t ta_lo = vld1q_u8_x4(a_lo);
            uint8x16x4_t ta_hi = vld1q_u8_x4(a_hi);
#endif
            const size_t byte_i = st >> 3;
            const uint32_t bit_i = (uint32_t)(st & 7u);
            for (size_t blk = 0u; blk < rcnt; blk += 16u) {
                const size_t bcnt = (blk + 16u <= rcnt) ? 16u : (rcnt - blk);
                ZC_W7_ALIGN16 uint8_t idx[16];
                ZC_W7_ALIGN16 int16_t sgn[16];
                for (size_t i = 0u; i < 16u; ++i) {
                    if (i < bcnt) {
                        size_t ri = blk + i;
                        uint32_t u = (uint32_t)((w_bytes[(r0 + ri) * row_bytes + byte_i] >> bit_i) & 1u);
                        uint32_t nr = zc_w7_lfsr_step32(st_r[ri], u, ZC_W7_Q025_BITS, ZC_W7_Q025_FB21);
                        st_r[ri] = nr;
                        idx[i] = (uint8_t)((nr >> 1) & 63u);
                        sgn[i] = (int16_t)(-(int16_t)(nr & 1u));
                    } else {
                        idx[i] = 0u;
                        sgn[i] = 0;
                    }
                }
#if ZC_W7_USE_NEON
                uint8x16_t vi = vld1q_u8(idx);
                uint8x16_t alo = vqtbl4q_u8(ta_lo, vi);
                uint8x16_t ahi = vqtbl4q_u8(ta_hi, vi);
                int16x8_t v0 = vreinterpretq_s16_u8(vzip1q_u8(alo, ahi));
                int16x8_t v1 = vreinterpretq_s16_u8(vzip2q_u8(alo, ahi));
                int16x8_t m0 = vld1q_s16(sgn + 0);
                int16x8_t m1 = vld1q_s16(sgn + 8);
                v0 = vsubq_s16(veorq_s16(v0, m0), m0);
                v1 = vsubq_s16(veorq_s16(v1, m1), m1);
                int16_t tmp[16];
                vst1q_s16(tmp + 0, v0);
                vst1q_s16(tmp + 8, v1);
                for (size_t i = 0u; i < bcnt; ++i) acc[blk + i] += (int32_t)tmp[i];
#else
                for (size_t i = 0u; i < bcnt; ++i) {
                    uint16_t ua = (uint16_t)((uint16_t)a_lo[idx[i]] | ((uint16_t)a_hi[idx[i]] << 8));
                    int16_t sa;
                    memcpy(&sa, &ua, sizeof(sa));
                    acc[blk + i] += (sgn[i] != 0) ? -(int32_t)sa : (int32_t)sa;
                }
#endif
            }
        }
        for (size_t i = 0u; i < rcnt; ++i) y[r0 + i] = acc[i];
    }
}

/* 4.2 Target A2: `0.375000 bpw` `Q0375-MCRT4D-K6` (`2-vqtbl4q + 1 vadd`, d=4, 13b x 8b MCRT)
       Alternates 1-bit (even step) + 2-bit (odd step) -> exact 3 bits per 8 weights! */
static inline void zc_w7_q0375_matvec_i8(
    const uint8_t *w_bytes, const int8_t *x, int32_t *y,
    size_t M, size_t K
) {
    const size_t nsteps = K / 4u;
    const size_t row_bytes = (K * 3u) / 64u;
    for (size_t r = 0u; r < M; ++r) y[r] = 0;

    for (size_t r0 = 0u; r0 < M; r0 += 64u) {
        const size_t rcnt = (r0 + 64u <= M) ? 64u : (M - r0);
        uint16_t ra[64], rb[64];
        int32_t acc[64];
        for (size_t i = 0u; i < 64u; ++i) { ra[i] = 0u; rb[i] = 0u; acc[i] = 0; }

        for (size_t st = 0u; st < nsteps; ++st) {
            int32_t x0 = (int32_t)x[st * 4u + 0u];
            int32_t x1 = (int32_t)x[st * 4u + 1u];
            int32_t x2 = (int32_t)x[st * 4u + 2u];
            int32_t x3 = (int32_t)x[st * 4u + 3u];
            int16_t lut_a[64], lut_b[64];
            for (uint32_t j = 0u; j < 64u; ++j) {
                lut_a[j] = (int16_t)((int32_t)ZC_W7_Q0375_A[0][j] * x0 + (int32_t)ZC_W7_Q0375_A[1][j] * x1 +
                                     (int32_t)ZC_W7_Q0375_A[2][j] * x2 + (int32_t)ZC_W7_Q0375_A[3][j] * x3);
                lut_b[j] = (int16_t)((int32_t)ZC_W7_Q0375_B[0][j] * x0 + (int32_t)ZC_W7_Q0375_B[1][j] * x1 +
                                     (int32_t)ZC_W7_Q0375_B[2][j] * x2 + (int32_t)ZC_W7_Q0375_B[3][j] * x3);
            }
            ZC_W7_ALIGN16 uint8_t a_lo[64], a_hi[64], b_lo[64], b_hi[64];
            zc_w7_split_i16_pack(lut_a, 64u, a_lo, a_hi);
            zc_w7_split_i16_pack(lut_b, 64u, b_lo, b_hi);
#if ZC_W7_USE_NEON
            uint8x16x4_t ta_lo = vld1q_u8_x4(a_lo);
            uint8x16x4_t ta_hi = vld1q_u8_x4(a_hi);
            uint8x16x4_t tb_lo = vld1q_u8_x4(b_lo);
            uint8x16x4_t tb_hi = vld1q_u8_x4(b_hi);
#endif
            const size_t pair_i = st >> 1;
            const int is_odd = (int)(st & 1u);
            const size_t bpos0 = pair_i * 3u + (is_odd ? 1u : 0u);
            for (size_t blk = 0u; blk < rcnt; blk += 16u) {
                const size_t bcnt = (blk + 16u <= rcnt) ? 16u : (rcnt - blk);
                ZC_W7_ALIGN16 uint8_t idx_a[16], idx_b[16];
                for (size_t i = 0u; i < 16u; ++i) {
                    if (i < bcnt) {
                        size_t ri = blk + i;
                        const uint8_t *row_p = w_bytes + (r0 + ri) * row_bytes;
                        uint32_t u0 = (uint32_t)((row_p[bpos0 >> 3] >> (bpos0 & 7u)) & 1u);
                        uint32_t nra = zc_w7_lfsr_step32((uint32_t)ra[ri], u0, 13u, ZC_W7_Q0375_FBA13);
                        uint32_t nrb = zc_w7_lfsr_step32((uint32_t)rb[ri], u0,  8u, ZC_W7_Q0375_FBB8);
                        if (is_odd) {
                            size_t bpos1 = bpos0 + 1u;
                            uint32_t u1 = (uint32_t)((row_p[bpos1 >> 3] >> (bpos1 & 7u)) & 1u);
                            nra = zc_w7_lfsr_step32(nra, u1, 13u, ZC_W7_Q0375_FBA13);
                            nrb = zc_w7_lfsr_step32(nrb, u1,  8u, ZC_W7_Q0375_FBB8);
                        }
                        ra[ri] = (uint16_t)nra;
                        rb[ri] = (uint16_t)nrb;
                        idx_a[i] = (uint8_t)(nra & 63u);
                        idx_b[i] = (uint8_t)(nrb & 63u);
                    } else {
                        idx_a[i] = 0u;
                        idx_b[i] = 0u;
                    }
                }
#if ZC_W7_USE_NEON
                uint8x16_t via = vld1q_u8(idx_a);
                uint8x16_t vib = vld1q_u8(idx_b);
                uint8x16_t alo = vqtbl4q_u8(ta_lo, via);
                uint8x16_t ahi = vqtbl4q_u8(ta_hi, via);
                uint8x16_t blo = vqtbl4q_u8(tb_lo, vib);
                uint8x16_t bhi = vqtbl4q_u8(tb_hi, vib);
                int16x8_t s0 = vaddq_s16(vreinterpretq_s16_u8(vzip1q_u8(alo, ahi)),
                                         vreinterpretq_s16_u8(vzip1q_u8(blo, bhi)));
                int16x8_t s1 = vaddq_s16(vreinterpretq_s16_u8(vzip2q_u8(alo, ahi)),
                                         vreinterpretq_s16_u8(vzip2q_u8(blo, bhi)));
                int16_t tmp[16];
                vst1q_s16(tmp + 0, s0);
                vst1q_s16(tmp + 8, s1);
                for (size_t i = 0u; i < bcnt; ++i) acc[blk + i] += (int32_t)tmp[i];
#else
                for (size_t i = 0u; i < bcnt; ++i) {
                    uint16_t ua = (uint16_t)((uint16_t)a_lo[idx_a[i]] | ((uint16_t)a_hi[idx_a[i]] << 8));
                    uint16_t ub = (uint16_t)((uint16_t)b_lo[idx_b[i]] | ((uint16_t)b_hi[idx_b[i]] << 8));
                    int16_t sa, sb;
                    memcpy(&sa, &ua, sizeof(sa));
                    memcpy(&sb, &ub, sizeof(sb));
                    acc[blk + i] += (int32_t)sa + (int32_t)sb;
                }
#endif
            }
        }
        for (size_t i = 0u; i < rcnt; ++i) y[r0 + i] = acc[i];
    }
}

/* 4.3 Portable 16-Byte `NONUNIF54-MCRT-K4` (`4b x 4b` for Attn, `2 vqtbl1q + 1 vadd`) */
static inline void zc_w7_nu54_matvec_4x4_i8(
    const ZcW7Tables *t, const uint8_t *w_bytes, const int8_t *x, int32_t *y,
    size_t M, size_t K
) {
    const size_t nsteps = K / 2u;
    const size_t row_bytes = K / 16u;
    for (size_t r0 = 0u; r0 < M; r0 += 64u) {
        const size_t rcnt = (r0 + 64u <= M) ? 64u : (M - r0);
        uint8_t ra[64], rb[64];
        int32_t acc[64];
        for (size_t i = 0u; i < 64u; ++i) { ra[i] = 1u; rb[i] = 1u; acc[i] = 0; }

        for (size_t st = 0u; st < nsteps; ++st) {
            int16_t x0 = (int16_t)x[st * 2u + 0u];
            int16_t x1 = (int16_t)x[st * 2u + 1u];
            int16_t lut_a[16], lut_b[16];
            for (uint32_t j = 0u; j < 16u; ++j) {
                lut_a[j] = (int16_t)((int32_t)t->nu54_a[0][j] * x0 + (int32_t)t->nu54_a[1][j] * x1);
                lut_b[j] = (int16_t)((int32_t)t->nu54_b[0][j] * x0 + (int32_t)t->nu54_b[1][j] * x1);
            }
            ZC_W7_ALIGN16 uint8_t a_lo[16], a_hi[16], b_lo[16], b_hi[16];
            zc_w7_split_i16_pack(lut_a, 16u, a_lo, a_hi);
            zc_w7_split_i16_pack(lut_b, 16u, b_lo, b_hi);
#if ZC_W7_USE_NEON
            uint8x16_t ta_lo = vld1q_u8(a_lo), ta_hi = vld1q_u8(a_hi);
            uint8x16_t tb_lo = vld1q_u8(b_lo), tb_hi = vld1q_u8(b_hi);
#endif
            const size_t byte_i = st >> 3;
            const uint32_t bit_i = (uint32_t)(st & 7u);
            for (size_t blk = 0u; blk < rcnt; blk += 16u) {
                const size_t bcnt = (blk + 16u <= rcnt) ? 16u : (rcnt - blk);
                ZC_W7_ALIGN16 uint8_t idx_a[16], idx_b[16];
                for (size_t i = 0u; i < 16u; ++i) {
                    if (i < bcnt) {
                        size_t ri = blk + i;
                        uint8_t u = (uint8_t)((w_bytes[(r0 + ri) * row_bytes + byte_i] >> bit_i) & 1u);
                        ra[ri] = t->step4_a[ra[ri]][u];
                        rb[ri] = t->step4_b[rb[ri]][u];
                        idx_a[i] = ra[ri];
                        idx_b[i] = rb[ri];
                    } else {
                        idx_a[i] = 0u;
                        idx_b[i] = 0u;
                    }
                }
#if ZC_W7_USE_NEON
                uint8x16_t via = vld1q_u8(idx_a), vib = vld1q_u8(idx_b);
                uint8x16_t alo = vqtbl1q_u8(ta_lo, via), ahi = vqtbl1q_u8(ta_hi, via);
                uint8x16_t blo = vqtbl1q_u8(tb_lo, vib), bhi = vqtbl1q_u8(tb_hi, vib);
                int16x8_t s0 = vaddq_s16(vreinterpretq_s16_u8(vzip1q_u8(alo, ahi)),
                                         vreinterpretq_s16_u8(vzip1q_u8(blo, bhi)));
                int16x8_t s1 = vaddq_s16(vreinterpretq_s16_u8(vzip2q_u8(alo, ahi)),
                                         vreinterpretq_s16_u8(vzip2q_u8(blo, bhi)));
                int16_t tmp[16];
                vst1q_s16(tmp + 0, s0);
                vst1q_s16(tmp + 8, s1);
                for (size_t i = 0u; i < bcnt; ++i) acc[blk + i] += (int32_t)tmp[i];
#else
                for (size_t i = 0u; i < bcnt; ++i) {
                    uint16_t ua = (uint16_t)((uint16_t)a_lo[idx_a[i]] | ((uint16_t)a_hi[idx_a[i]] << 8));
                    uint16_t ub = (uint16_t)((uint16_t)b_lo[idx_b[i]] | ((uint16_t)b_hi[idx_b[i]] << 8));
                    int16_t sa, sb;
                    memcpy(&sa, &ua, sizeof(sa));
                    memcpy(&sb, &ub, sizeof(sb));
                    acc[blk + i] += (int32_t)sa + (int32_t)sb;
                }
#endif
            }
        }
        for (size_t i = 0u; i < rcnt; ++i) y[r0 + i] = acc[i];
    }
}

static inline void zc_w7_nu54_matvec_4x4_i16(
    const ZcW7Tables *t, const uint8_t *w_bytes, const int16_t *x, int32_t *y,
    size_t M, size_t K
) {
    const size_t nsteps = K / 2u;
    const size_t row_bytes = K / 16u;
    for (size_t r0 = 0u; r0 < M; r0 += 64u) {
        const size_t rcnt = (r0 + 64u <= M) ? 64u : (M - r0);
        uint8_t ra[64], rb[64];
        int32_t acc[64];
        for (size_t i = 0u; i < 64u; ++i) { ra[i] = 1u; rb[i] = 1u; acc[i] = 0; }
        for (size_t st = 0u; st < nsteps; ++st) {
            int32_t x0 = (int32_t)x[st * 2u + 0u], x1 = (int32_t)x[st * 2u + 1u];
            int16_t lut_a[16], lut_b[16];
            for (uint32_t j = 0u; j < 16u; ++j) {
                lut_a[j] = (int16_t)((int32_t)t->nu54_a[0][j] * x0 + (int32_t)t->nu54_a[1][j] * x1);
                lut_b[j] = (int16_t)((int32_t)t->nu54_b[0][j] * x0 + (int32_t)t->nu54_b[1][j] * x1);
            }
            ZC_W7_ALIGN16 uint8_t a_lo[16], a_hi[16], b_lo[16], b_hi[16];
            zc_w7_split_i16_pack(lut_a, 16u, a_lo, a_hi);
            zc_w7_split_i16_pack(lut_b, 16u, b_lo, b_hi);
#if ZC_W7_USE_NEON
            uint8x16_t ta_lo = vld1q_u8(a_lo), ta_hi = vld1q_u8(a_hi);
            uint8x16_t tb_lo = vld1q_u8(b_lo), tb_hi = vld1q_u8(b_hi);
#endif
            const size_t byte_i = st >> 3;
            const uint32_t bit_i = (uint32_t)(st & 7u);
            for (size_t blk = 0u; blk < rcnt; blk += 16u) {
                const size_t bcnt = (blk + 16u <= rcnt) ? 16u : (rcnt - blk);
                ZC_W7_ALIGN16 uint8_t idx_a[16], idx_b[16];
                for (size_t i = 0u; i < 16u; ++i) {
                    if (i < bcnt) {
                        size_t ri = blk + i;
                        uint8_t u = (uint8_t)((w_bytes[(r0 + ri) * row_bytes + byte_i] >> bit_i) & 1u);
                        ra[ri] = t->step4_a[ra[ri]][u];
                        rb[ri] = t->step4_b[rb[ri]][u];
                        idx_a[i] = ra[ri];
                        idx_b[i] = rb[ri];
                    } else { idx_a[i] = 0u; idx_b[i] = 0u; }
                }
#if ZC_W7_USE_NEON
                uint8x16_t via = vld1q_u8(idx_a), vib = vld1q_u8(idx_b);
                uint8x16_t alo = vqtbl1q_u8(ta_lo, via), ahi = vqtbl1q_u8(ta_hi, via);
                uint8x16_t blo = vqtbl1q_u8(tb_lo, vib), bhi = vqtbl1q_u8(tb_hi, vib);
                int16x8_t s0 = vaddq_s16(vreinterpretq_s16_u8(vzip1q_u8(alo, ahi)),
                                         vreinterpretq_s16_u8(vzip1q_u8(blo, bhi)));
                int16x8_t s1 = vaddq_s16(vreinterpretq_s16_u8(vzip2q_u8(alo, ahi)),
                                         vreinterpretq_s16_u8(vzip2q_u8(blo, bhi)));
                int16_t tmp[16];
                vst1q_s16(tmp + 0, s0);
                vst1q_s16(tmp + 8, s1);
                for (size_t i = 0u; i < bcnt; ++i) acc[blk + i] += (int32_t)tmp[i];
#else
                for (size_t i = 0u; i < bcnt; ++i) {
                    uint16_t ua = (uint16_t)((uint16_t)a_lo[idx_a[i]] | ((uint16_t)a_hi[idx_a[i]] << 8));
                    uint16_t ub = (uint16_t)((uint16_t)b_lo[idx_b[i]] | ((uint16_t)b_hi[idx_b[i]] << 8));
                    int16_t sa, sb;
                    memcpy(&sa, &ua, sizeof(sa));
                    memcpy(&sb, &ub, sizeof(sb));
                    acc[blk + i] += (int32_t)sa + (int32_t)sb;
                }
#endif
            }
        }
        for (size_t i = 0u; i < rcnt; ++i) y[r0 + i] = acc[i];
    }
}

/* 4.4 Orthogonal Split-Hadamard `WALSH16-ORTHO-MAT` (`0.25 -> 0.50 bpw`, `1-vqtbl1q` / `2-vqtbl1q + 1 vadd`)
       Each 4-bit nibble selects a 16D orthogonal Walsh-Hadamard basis vector (`0.250000 bpw` per stream).
       Evaluated in 4 sub-steps of 4 weights so `|lut_a| <= 20,460`, `|lut_b| <= 12,276`,
       and `|lut_a + lut_b| <= 32,736 <= 32,767` (strictly ZERO `int16` overflow!). */
static inline void zc_w7_walsh16_matvec_i16(
    const ZcW7Tables *t,
    const uint8_t *stream_a, const uint8_t *stream_b, int has_stream_b,
    const int16_t *x, int32_t *y, size_t M, size_t K
) {
    const size_t nblk = K / 16u;
    for (size_t r0 = 0u; r0 < M; r0 += 192u) {
        const size_t rcnt = (r0 + 192u <= M) ? 192u : (M - r0);
        int32_t acc[192];
        for (size_t i = 0u; i < rcnt; ++i) acc[i] = 0;

        for (size_t b = 0u; b < nblk; ++b) {
            const int16_t *xb = x + b * 16u;
            ZC_W7_ALIGN16 uint8_t a_lo[4][16], a_hi[4][16];
            ZC_W7_ALIGN16 uint8_t b_lo[4][16], b_hi[4][16];
            for (size_t sub = 0u; sub < 4u; ++sub) {
                int32_t x0 = (int32_t)xb[sub * 4u + 0u];
                int32_t x1 = (int32_t)xb[sub * 4u + 1u];
                int32_t x2 = (int32_t)xb[sub * 4u + 2u];
                int32_t x3 = (int32_t)xb[sub * 4u + 3u];
                int16_t la[16], lb[16];
                for (uint32_t c = 0u; c < 16u; ++c) {
                    la[c] = (int16_t)((int32_t)t->walsh_a[c][sub * 4u + 0u] * x0 +
                                      (int32_t)t->walsh_a[c][sub * 4u + 1u] * x1 +
                                      (int32_t)t->walsh_a[c][sub * 4u + 2u] * x2 +
                                      (int32_t)t->walsh_a[c][sub * 4u + 3u] * x3);
                    if (has_stream_b) {
                        lb[c] = (int16_t)((int32_t)t->walsh_b[c][sub * 4u + 0u] * x0 +
                                          (int32_t)t->walsh_b[c][sub * 4u + 1u] * x1 +
                                          (int32_t)t->walsh_b[c][sub * 4u + 2u] * x2 +
                                          (int32_t)t->walsh_b[c][sub * 4u + 3u] * x3);
                    } else {
                        lb[c] = 0;
                    }
                }
                zc_w7_split_i16_pack(la, 16u, a_lo[sub], a_hi[sub]);
                if (has_stream_b) zc_w7_split_i16_pack(lb, 16u, b_lo[sub], b_hi[sub]);
            }
#if ZC_W7_USE_NEON
            uint8x16_t ta_lo0 = vld1q_u8(a_lo[0]), ta_hi0 = vld1q_u8(a_hi[0]);
            uint8x16_t ta_lo1 = vld1q_u8(a_lo[1]), ta_hi1 = vld1q_u8(a_hi[1]);
            uint8x16_t ta_lo2 = vld1q_u8(a_lo[2]), ta_hi2 = vld1q_u8(a_hi[2]);
            uint8x16_t ta_lo3 = vld1q_u8(a_lo[3]), ta_hi3 = vld1q_u8(a_hi[3]);
            uint8x16_t tb_lo0 = vdupq_n_u8(0), tb_hi0 = vdupq_n_u8(0);
            uint8x16_t tb_lo1 = vdupq_n_u8(0), tb_hi1 = vdupq_n_u8(0);
            uint8x16_t tb_lo2 = vdupq_n_u8(0), tb_hi2 = vdupq_n_u8(0);
            uint8x16_t tb_lo3 = vdupq_n_u8(0), tb_hi3 = vdupq_n_u8(0);
            if (has_stream_b) {
                tb_lo0 = vld1q_u8(b_lo[0]); tb_hi0 = vld1q_u8(b_hi[0]);
                tb_lo1 = vld1q_u8(b_lo[1]); tb_hi1 = vld1q_u8(b_hi[1]);
                tb_lo2 = vld1q_u8(b_lo[2]); tb_hi2 = vld1q_u8(b_hi[2]);
                tb_lo3 = vld1q_u8(b_lo[3]); tb_hi3 = vld1q_u8(b_hi[3]);
            }
#endif
            for (size_t blk = 0u; blk < rcnt; blk += 16u) {
                const size_t bcnt = (blk + 16u <= rcnt) ? 16u : (rcnt - blk);
                ZC_W7_ALIGN16 uint8_t idx_a[16], idx_b[16];
                for (size_t i = 0u; i < 16u; ++i) {
                    if (i < bcnt) {
                        size_t nib_i = (r0 + blk + i) * nblk + b;
                        uint8_t ba = stream_a[nib_i >> 1];
                        idx_a[i] = (uint8_t)((nib_i & 1u) ? ((ba >> 4) & 0xFu) : (ba & 0xFu));
                        if (has_stream_b && stream_b) {
                            uint8_t bb = stream_b[nib_i >> 1];
                            idx_b[i] = (uint8_t)((nib_i & 1u) ? ((bb >> 4) & 0xFu) : (bb & 0xFu));
                        } else {
                            idx_b[i] = 0u;
                        }
                    } else {
                        idx_a[i] = 0u;
                        idx_b[i] = 0u;
                    }
                }
#if ZC_W7_USE_NEON
                uint8x16_t via = vld1q_u8(idx_a);
                int32x4_t a0 = vdupq_n_s32(0), a1 = vdupq_n_s32(0), a2 = vdupq_n_s32(0), a3 = vdupq_n_s32(0);
                uint8x16_t lo, hi; int16x8_t s0, s1;
                /* Sub-block 0 */
                lo = vqtbl1q_u8(ta_lo0, via); hi = vqtbl1q_u8(ta_hi0, via);
                s0 = vreinterpretq_s16_u8(vzip1q_u8(lo, hi)); s1 = vreinterpretq_s16_u8(vzip2q_u8(lo, hi));
                a0 = vaddw_s16(a0, vget_low_s16(s0)); a1 = vaddw_s16(a1, vget_high_s16(s0));
                a2 = vaddw_s16(a2, vget_low_s16(s1)); a3 = vaddw_s16(a3, vget_high_s16(s1));
                /* Sub-block 1 */
                lo = vqtbl1q_u8(ta_lo1, via); hi = vqtbl1q_u8(ta_hi1, via);
                s0 = vreinterpretq_s16_u8(vzip1q_u8(lo, hi)); s1 = vreinterpretq_s16_u8(vzip2q_u8(lo, hi));
                a0 = vaddw_s16(a0, vget_low_s16(s0)); a1 = vaddw_s16(a1, vget_high_s16(s0));
                a2 = vaddw_s16(a2, vget_low_s16(s1)); a3 = vaddw_s16(a3, vget_high_s16(s1));
                /* Sub-block 2 */
                lo = vqtbl1q_u8(ta_lo2, via); hi = vqtbl1q_u8(ta_hi2, via);
                s0 = vreinterpretq_s16_u8(vzip1q_u8(lo, hi)); s1 = vreinterpretq_s16_u8(vzip2q_u8(lo, hi));
                a0 = vaddw_s16(a0, vget_low_s16(s0)); a1 = vaddw_s16(a1, vget_high_s16(s0));
                a2 = vaddw_s16(a2, vget_low_s16(s1)); a3 = vaddw_s16(a3, vget_high_s16(s1));
                /* Sub-block 3 */
                lo = vqtbl1q_u8(ta_lo3, via); hi = vqtbl1q_u8(ta_hi3, via);
                s0 = vreinterpretq_s16_u8(vzip1q_u8(lo, hi)); s1 = vreinterpretq_s16_u8(vzip2q_u8(lo, hi));
                a0 = vaddw_s16(a0, vget_low_s16(s0)); a1 = vaddw_s16(a1, vget_high_s16(s0));
                a2 = vaddw_s16(a2, vget_low_s16(s1)); a3 = vaddw_s16(a3, vget_high_s16(s1));
                if (has_stream_b) {
                    uint8x16_t vib = vld1q_u8(idx_b);
                    lo = vqtbl1q_u8(tb_lo0, vib); hi = vqtbl1q_u8(tb_hi0, vib);
                    s0 = vreinterpretq_s16_u8(vzip1q_u8(lo, hi)); s1 = vreinterpretq_s16_u8(vzip2q_u8(lo, hi));
                    a0 = vaddw_s16(a0, vget_low_s16(s0)); a1 = vaddw_s16(a1, vget_high_s16(s0));
                    a2 = vaddw_s16(a2, vget_low_s16(s1)); a3 = vaddw_s16(a3, vget_high_s16(s1));
                    lo = vqtbl1q_u8(tb_lo1, vib); hi = vqtbl1q_u8(tb_hi1, vib);
                    s0 = vreinterpretq_s16_u8(vzip1q_u8(lo, hi)); s1 = vreinterpretq_s16_u8(vzip2q_u8(lo, hi));
                    a0 = vaddw_s16(a0, vget_low_s16(s0)); a1 = vaddw_s16(a1, vget_high_s16(s0));
                    a2 = vaddw_s16(a2, vget_low_s16(s1)); a3 = vaddw_s16(a3, vget_high_s16(s1));
                    lo = vqtbl1q_u8(tb_lo2, vib); hi = vqtbl1q_u8(tb_hi2, vib);
                    s0 = vreinterpretq_s16_u8(vzip1q_u8(lo, hi)); s1 = vreinterpretq_s16_u8(vzip2q_u8(lo, hi));
                    a0 = vaddw_s16(a0, vget_low_s16(s0)); a1 = vaddw_s16(a1, vget_high_s16(s0));
                    a2 = vaddw_s16(a2, vget_low_s16(s1)); a3 = vaddw_s16(a3, vget_high_s16(s1));
                    lo = vqtbl1q_u8(tb_lo3, vib); hi = vqtbl1q_u8(tb_hi3, vib);
                    s0 = vreinterpretq_s16_u8(vzip1q_u8(lo, hi)); s1 = vreinterpretq_s16_u8(vzip2q_u8(lo, hi));
                    a0 = vaddw_s16(a0, vget_low_s16(s0)); a1 = vaddw_s16(a1, vget_high_s16(s0));
                    a2 = vaddw_s16(a2, vget_low_s16(s1)); a3 = vaddw_s16(a3, vget_high_s16(s1));
                }
                int32_t tmp[16];
                vst1q_s32(tmp +  0, a0); vst1q_s32(tmp +  4, a1);
                vst1q_s32(tmp +  8, a2); vst1q_s32(tmp + 12, a3);
                for (size_t i = 0u; i < bcnt; ++i) acc[blk + i] += tmp[i];
#else
                for (size_t i = 0u; i < bcnt; ++i) {
                    int32_t v = 0;
                    uint8_t ia = idx_a[i], ib = idx_b[i];
                    for (size_t sub = 0u; sub < 4u; ++sub) {
                        uint16_t ua = (uint16_t)((uint16_t)a_lo[sub][ia] | ((uint16_t)a_hi[sub][ia] << 8));
                        int16_t sa;
                        memcpy(&sa, &ua, sizeof(sa));
                        v += (int32_t)sa;
                        if (has_stream_b) {
                            uint16_t ub = (uint16_t)((uint16_t)b_lo[sub][ib] | ((uint16_t)b_hi[sub][ib] << 8));
                            int16_t sb;
                            memcpy(&sb, &ub, sizeof(sb));
                            v += (int32_t)sb;
                        }
                    }
                    acc[blk + i] += v;
                }
#endif
            }
        }
        for (size_t i = 0u; i < rcnt; ++i) y[r0 + i] = acc[i];
    }
}

/* ============================================================================
 * 5. Pure-Integer Live `0.50 bpw` 2-`vqtbl` Compressed KV-Cache (`512 B`!)
 * ============================================================================ */

typedef struct {
    uint8_t  k_codes[ZC_W7_CTX][ZC_W7_NHEADS]; /* 256 B */
    uint8_t  v_codes[ZC_W7_CTX][ZC_W7_NHEADS]; /* 256 B -> Total = 512 B (32x vs 16,384 B fp16!) */
    uint32_t pos;
} ZcW7KvCache;

static inline void zc_w7_kv_reset(ZcW7KvCache *kv) {
    memset(kv, 0, sizeof(*kv));
}

/* Pure-integer online 0.50 bpw KV quantization (16 Q12 dims -> 1 byte codeword, NEON == Scalar!) */
static inline uint8_t zc_w7_kv_quant16_exact256_i32(
    const ZcW7Tables *t, const int32_t x_q12[ZC_W7_DHEAD], uint32_t scale_q16
) {
    int16_t xq[ZC_W7_DHEAD];
    uint32_t sc = (scale_q16 > 0u) ? scale_q16 : 1u;
    for (size_t j = 0u; j < ZC_W7_DHEAD; ++j) {
        int64_t v = ((int64_t)x_q12[j] * 4096LL) / (int64_t)sc;
        if (v >  16000LL) v =  16000LL;
        if (v < -16000LL) v = -16000LL;
        xq[j] = (int16_t)v;
    }
#if ZC_W7_USE_NEON
    int16x8_t x0 = vld1q_s16(xq + 0);
    int16x8_t x1 = vld1q_s16(xq + 8);
#endif
    uint32_t best = 0u;
    int32_t best_cost = 0x7FFFFFFF;
    for (uint32_t code = 0u; code < 256u; ++code) {
        const int8_t *v = t->kv_vec[code];
        int32_t dot;
#if ZC_W7_USE_NEON
        int8x16_t vv = vld1q_s8(v);
        int16x8_t v0 = vmovl_s8(vget_low_s8(vv));
        int16x8_t v1 = vmovl_s8(vget_high_s8(vv));
        int32x4_t p0 = vmull_s16(vget_low_s16(x0),  vget_low_s16(v0));
        p0 = vmlal_s16(p0, vget_high_s16(x0), vget_high_s16(v0));
        p0 = vmlal_s16(p0, vget_low_s16(x1),  vget_low_s16(v1));
        p0 = vmlal_s16(p0, vget_high_s16(x1), vget_high_s16(v1));
        dot = vaddvq_s32(p0);
#else
        dot = 0;
        for (size_t j = 0u; j < ZC_W7_DHEAD; ++j) dot += (int32_t)xq[j] * (int32_t)v[j];
#endif
        int32_t c = t->kv_norm2_i32[code] * 128 - dot;
        if (c < best_cost) {
            best_cost = c;
            best = code;
        }
    }
    return (uint8_t)best;
}

static inline int32_t zc_w7_kv_dot16_i16(
    const ZcW7Tables *t, const int16_t q[ZC_W7_DHEAD], uint8_t code
) {
#if ZC_W7_USE_NEON
    int16x8_t q0 = vld1q_s16(q + 0), q1 = vld1q_s16(q + 8);
    int8x16_t vk = vld1q_s8(t->kv_vec[code]);
    int16x8_t k0 = vmovl_s8(vget_low_s8(vk)), k1 = vmovl_s8(vget_high_s8(vk));
    int32x4_t acc = vmull_s16(vget_low_s16(q0), vget_low_s16(k0));
    acc = vmlal_s16(acc, vget_high_s16(q0), vget_high_s16(k0));
    acc = vmlal_s16(acc, vget_low_s16(q1),  vget_low_s16(k1));
    acc = vmlal_s16(acc, vget_high_s16(q1), vget_high_s16(k1));
    return vaddvq_s32(acc);
#else
    int32_t acc = 0;
    const int8_t *k = t->kv_vec[code];
    for (size_t j = 0u; j < ZC_W7_DHEAD; ++j) acc += (int32_t)q[j] * (int32_t)k[j];
    return acc;
#endif
}

/* ============================================================================
 * 6. Dual-CRC-32 `"ZCI7"` Pure-Integer QR v40-L Capsule (`2,888 <= 2,953 B`)
 * ============================================================================ */

static inline uint32_t zc_w7_crc32_ieee(const uint8_t *data, size_t len) {
    uint32_t crc = 0xFFFFFFFFu;
    for (size_t i = 0u; i < len; ++i) {
        crc ^= (uint32_t)data[i];
        for (int b = 0; b < 8; ++b) {
            uint32_t mask = (uint32_t)(-(int32_t)(crc & 1u));
            crc = (crc >> 1) ^ (0xEDB88320u & mask);
        }
    }
    return ~crc;
}

static inline void zc_w7_put_u32_le(uint8_t *p, uint32_t v) {
    p[0] = (uint8_t)(v & 0xFFu);
    p[1] = (uint8_t)((v >> 8) & 0xFFu);
    p[2] = (uint8_t)((v >> 16) & 0xFFu);
    p[3] = (uint8_t)((v >> 24) & 0xFFu);
}

static inline uint32_t zc_w7_get_u32_le(const uint8_t *p) {
    return (uint32_t)p[0] | ((uint32_t)p[1] << 8) |
           ((uint32_t)p[2] << 16) | ((uint32_t)p[3] << 24);
}

typedef struct {
    uint8_t  has_stream_b;
    uint32_t emb_scale_q16;
    uint32_t wq_scale_q16;
    uint32_t wk_scale_q16;
    uint32_t wv_scale_q16;
    uint32_t wo_scale_q16;
    uint32_t kv_k_scale_q16;
    uint32_t kv_v_scale_q16;
    uint32_t w1_scale_max_q16;
    uint32_t wh_scale_max_q16;
    uint32_t b1_scale_q16;
    uint32_t bh_scale_q16;
    uint8_t  emb_i4[ZC_W7_EMB_BYTES];           /* 256 B packed signed int4 */
    uint8_t  w1_grp_sc[ZC_W7_W1_SCALES];        /* 44 B */
    uint8_t  wh_ch_sc[ZC_W7_WH_SCALES];         /* 64 B */
    int8_t   b1_i8[ZC_W7_B1_BYTES];             /* 176 B */
    int8_t   bh_i8[ZC_W7_BH_BYTES];             /* 64 B */
    uint8_t  wq_bits[ZC_W7_WQ_BYTES];           /* 64 B */
    uint8_t  wk_bits[ZC_W7_WK_BYTES];           /* 64 B */
    uint8_t  wv_bits[ZC_W7_WV_BYTES];           /* 64 B */
    uint8_t  wo_bits[ZC_W7_WO_BYTES];           /* 256 B */
    uint8_t  w1_stream_a[ZC_W7_W1_STREAM_BYTES];/* 528 B */
    uint8_t  wh_stream_a[ZC_W7_WH_STREAM_BYTES];/* 352 B */
    uint8_t  w1_stream_b[ZC_W7_W1_STREAM_BYTES];/* 528 B */
    uint8_t  wh_stream_b[ZC_W7_WH_STREAM_BYTES];/* 352 B */
} ZcW7IntTransformerCapsule;

static inline int zc_w7_scale_q16_valid(uint32_t s) {
    return (s >= 1u && s <= ZC_W7_SCALE_Q16_MAX) ? 1 : 0;
}

static inline int zc_w7_tf_serialize(
    const ZcW7IntTransformerCapsule *cap, int include_stream_b,
    uint8_t *out, size_t cap_len, size_t *written_len
) {
    if (!cap || !out || !written_len) return ZC_W7_ERR_BAD_ARGS;
    const size_t total = include_stream_b ? ZC_W7_CAPSULE_BYTES : ZC_W7_PREVIEW_BYTES;
    if (total > ZC_W7_QR_V40L_MAX_BYTES) return ZC_W7_ERR_OVERSIZED;
    if (cap_len < total) return ZC_W7_ERR_TRUNCATED;

    memset(out, 0, ZC_W7_HEADER_BYTES);
    zc_w7_put_u32_le(out + 0u, ZC_W7_MAGIC_ZCI7);
    out[4]  = (uint8_t)ZC_W7_FORMAT_VERSION;
    out[5]  = (uint8_t)(ZC_W7_FLAG_LIVE_KV_050 | ZC_W7_FLAG_ZERO_FP |
                        (include_stream_b ? ZC_W7_FLAG_HAS_STREAM_B : 0u));
    out[6]  = (uint8_t)ZC_W7_VOCAB;
    out[7]  = (uint8_t)ZC_W7_CTX;
    out[8]  = (uint8_t)ZC_W7_EDIM;
    out[9]  = (uint8_t)ZC_W7_DMODEL;
    out[10] = (uint8_t)ZC_W7_NHEADS;
    out[11] = (uint8_t)ZC_W7_DFF;
    zc_w7_put_u32_le(out + 12u, (uint32_t)total);

    size_t off = ZC_W7_HEADER_BYTES;
    zc_w7_put_u32_le(out + off +  0u, cap->emb_scale_q16);
    zc_w7_put_u32_le(out + off +  4u, cap->wq_scale_q16);
    zc_w7_put_u32_le(out + off +  8u, cap->wk_scale_q16);
    zc_w7_put_u32_le(out + off + 12u, cap->wv_scale_q16);
    zc_w7_put_u32_le(out + off + 16u, cap->wo_scale_q16);
    zc_w7_put_u32_le(out + off + 20u, cap->kv_k_scale_q16);
    zc_w7_put_u32_le(out + off + 24u, cap->kv_v_scale_q16);
    zc_w7_put_u32_le(out + off + 28u, cap->w1_scale_max_q16);
    zc_w7_put_u32_le(out + off + 32u, cap->wh_scale_max_q16);
    zc_w7_put_u32_le(out + off + 36u, cap->b1_scale_q16);
    zc_w7_put_u32_le(out + off + 40u, cap->bh_scale_q16);
    off += 44u;
    memcpy(out + off, cap->emb_i4,      ZC_W7_EMB_BYTES);       off += ZC_W7_EMB_BYTES;
    memcpy(out + off, cap->w1_grp_sc,   ZC_W7_W1_SCALES);       off += ZC_W7_W1_SCALES;
    memcpy(out + off, cap->wh_ch_sc,    ZC_W7_WH_SCALES);       off += ZC_W7_WH_SCALES;
    memcpy(out + off, cap->b1_i8,       ZC_W7_B1_BYTES);        off += ZC_W7_B1_BYTES;
    memcpy(out + off, cap->bh_i8,       ZC_W7_BH_BYTES);        off += ZC_W7_BH_BYTES;
    memcpy(out + off, cap->wq_bits,     ZC_W7_WQ_BYTES);        off += ZC_W7_WQ_BYTES;
    memcpy(out + off, cap->wk_bits,     ZC_W7_WK_BYTES);        off += ZC_W7_WK_BYTES;
    memcpy(out + off, cap->wv_bits,     ZC_W7_WV_BYTES);        off += ZC_W7_WV_BYTES;
    memcpy(out + off, cap->wo_bits,     ZC_W7_WO_BYTES);        off += ZC_W7_WO_BYTES;
    memcpy(out + off, cap->w1_stream_a, ZC_W7_W1_STREAM_BYTES); off += ZC_W7_W1_STREAM_BYTES;
    memcpy(out + off, cap->wh_stream_a, ZC_W7_WH_STREAM_BYTES); off += ZC_W7_WH_STREAM_BYTES;

    uint8_t crc_buf[16u + ZC_W7_META_BYTES + ZC_W7_ATTN_BYTES + ZC_W7_STREAM_A_BYTES];
    memcpy(crc_buf, out, 16u);
    memcpy(crc_buf + 16u, out + ZC_W7_HEADER_BYTES,
           ZC_W7_META_BYTES + ZC_W7_ATTN_BYTES + ZC_W7_STREAM_A_BYTES);
    uint32_t crc_a = zc_w7_crc32_ieee(crc_buf, sizeof(crc_buf));
    uint32_t crc_b = 0u;
    if (include_stream_b) {
        size_t b_start = off;
        memcpy(out + off, cap->w1_stream_b, ZC_W7_W1_STREAM_BYTES); off += ZC_W7_W1_STREAM_BYTES;
        memcpy(out + off, cap->wh_stream_b, ZC_W7_WH_STREAM_BYTES); off += ZC_W7_WH_STREAM_BYTES;
        crc_b = zc_w7_crc32_ieee(out + b_start, ZC_W7_STREAM_B_BYTES);
    }
    zc_w7_put_u32_le(out + 16u, crc_a);
    zc_w7_put_u32_le(out + 20u, crc_b);
    *written_len = off;
    return ZC_W7_OK;
}

static inline int zc_w7_tf_deserialize(
    const uint8_t *buf, size_t len, ZcW7IntTransformerCapsule *out
) {
    if (!buf || !out) return ZC_W7_ERR_BAD_ARGS;
    if (len < ZC_W7_HEADER_BYTES) return ZC_W7_ERR_TRUNCATED;
    if (len > ZC_W7_QR_V40L_MAX_BYTES) return ZC_W7_ERR_OVERSIZED;
    if (zc_w7_get_u32_le(buf + 0u) != ZC_W7_MAGIC_ZCI7) return ZC_W7_ERR_BAD_MAGIC;
    if (buf[4] != (uint8_t)ZC_W7_FORMAT_VERSION) return ZC_W7_ERR_BAD_HEADER;

    uint8_t flags = buf[5];
    uint8_t req_flags = (uint8_t)(ZC_W7_FLAG_LIVE_KV_050 | ZC_W7_FLAG_ZERO_FP);
    if ((flags & (uint8_t)~(req_flags | ZC_W7_FLAG_HAS_STREAM_B)) != 0u) return ZC_W7_ERR_BAD_HEADER;
    if ((flags & req_flags) != req_flags) return ZC_W7_ERR_BAD_HEADER;
    if (buf[6] != (uint8_t)ZC_W7_VOCAB || buf[7] != (uint8_t)ZC_W7_CTX ||
        buf[8] != (uint8_t)ZC_W7_EDIM  || buf[9] != (uint8_t)ZC_W7_DMODEL ||
        buf[10] != (uint8_t)ZC_W7_NHEADS || buf[11] != (uint8_t)ZC_W7_DFF) {
        return ZC_W7_ERR_BAD_HEADER;
    }
    for (size_t i = 24u; i < 32u; ++i) {
        if (buf[i] != 0u) return ZC_W7_ERR_BAD_RESERVED;
    }

    int has_b = (flags & ZC_W7_FLAG_HAS_STREAM_B) ? 1 : 0;
    uint32_t declared = zc_w7_get_u32_le(buf + 12u);
    uint32_t expected = has_b ? ZC_W7_CAPSULE_BYTES : ZC_W7_PREVIEW_BYTES;
    if (declared != expected) return ZC_W7_ERR_BAD_HEADER;
    if (len < ZC_W7_PREVIEW_BYTES) return ZC_W7_ERR_TRUNCATED;
    if (has_b && len < ZC_W7_CAPSULE_BYTES) return ZC_W7_ERR_PARTIAL_B;
    if (!has_b && len != ZC_W7_PREVIEW_BYTES) return ZC_W7_ERR_PARTIAL_B;
    if (has_b && len != ZC_W7_CAPSULE_BYTES) return ZC_W7_ERR_BAD_HEADER;

    uint32_t want_crc_a = zc_w7_get_u32_le(buf + 16u);
    uint32_t want_crc_b = zc_w7_get_u32_le(buf + 20u);
    uint8_t crc_buf[16u + ZC_W7_META_BYTES + ZC_W7_ATTN_BYTES + ZC_W7_STREAM_A_BYTES];
    memcpy(crc_buf, buf, 16u);
    memcpy(crc_buf + 16u, buf + ZC_W7_HEADER_BYTES,
           ZC_W7_META_BYTES + ZC_W7_ATTN_BYTES + ZC_W7_STREAM_A_BYTES);
    if (zc_w7_crc32_ieee(crc_buf, sizeof(crc_buf)) != want_crc_a) return ZC_W7_ERR_CRC_A;

    if (has_b) {
        uint32_t got_b = zc_w7_crc32_ieee(buf + ZC_W7_PREVIEW_BYTES, ZC_W7_STREAM_B_BYTES);
        if (got_b != want_crc_b) return ZC_W7_ERR_CRC_B;
    } else {
        if (want_crc_b != 0u) return ZC_W7_ERR_CRC_B;
    }

    memset(out, 0, sizeof(*out));
    out->has_stream_b = (uint8_t)has_b;
    size_t off = ZC_W7_HEADER_BYTES;
    out->emb_scale_q16    = zc_w7_get_u32_le(buf + off +  0u);
    out->wq_scale_q16     = zc_w7_get_u32_le(buf + off +  4u);
    out->wk_scale_q16     = zc_w7_get_u32_le(buf + off +  8u);
    out->wv_scale_q16     = zc_w7_get_u32_le(buf + off + 12u);
    out->wo_scale_q16     = zc_w7_get_u32_le(buf + off + 16u);
    out->kv_k_scale_q16   = zc_w7_get_u32_le(buf + off + 20u);
    out->kv_v_scale_q16   = zc_w7_get_u32_le(buf + off + 24u);
    out->w1_scale_max_q16 = zc_w7_get_u32_le(buf + off + 28u);
    out->wh_scale_max_q16 = zc_w7_get_u32_le(buf + off + 32u);
    out->b1_scale_q16     = zc_w7_get_u32_le(buf + off + 36u);
    out->bh_scale_q16     = zc_w7_get_u32_le(buf + off + 40u);
    if (!zc_w7_scale_q16_valid(out->emb_scale_q16)    || !zc_w7_scale_q16_valid(out->wq_scale_q16) ||
        !zc_w7_scale_q16_valid(out->wk_scale_q16)     || !zc_w7_scale_q16_valid(out->wv_scale_q16) ||
        !zc_w7_scale_q16_valid(out->wo_scale_q16)     || !zc_w7_scale_q16_valid(out->kv_k_scale_q16) ||
        !zc_w7_scale_q16_valid(out->kv_v_scale_q16)   || !zc_w7_scale_q16_valid(out->w1_scale_max_q16) ||
        !zc_w7_scale_q16_valid(out->wh_scale_max_q16) || !zc_w7_scale_q16_valid(out->b1_scale_q16) ||
        !zc_w7_scale_q16_valid(out->bh_scale_q16)) {
        return ZC_W7_ERR_BAD_HEADER;
    }
    off += 44u;
    memcpy(out->emb_i4,      buf + off, ZC_W7_EMB_BYTES);       off += ZC_W7_EMB_BYTES;
    memcpy(out->w1_grp_sc,   buf + off, ZC_W7_W1_SCALES);       off += ZC_W7_W1_SCALES;
    memcpy(out->wh_ch_sc,    buf + off, ZC_W7_WH_SCALES);       off += ZC_W7_WH_SCALES;
    memcpy(out->b1_i8,       buf + off, ZC_W7_B1_BYTES);        off += ZC_W7_B1_BYTES;
    memcpy(out->bh_i8,       buf + off, ZC_W7_BH_BYTES);        off += ZC_W7_BH_BYTES;
    memcpy(out->wq_bits,     buf + off, ZC_W7_WQ_BYTES);        off += ZC_W7_WQ_BYTES;
    memcpy(out->wk_bits,     buf + off, ZC_W7_WK_BYTES);        off += ZC_W7_WK_BYTES;
    memcpy(out->wv_bits,     buf + off, ZC_W7_WV_BYTES);        off += ZC_W7_WV_BYTES;
    memcpy(out->wo_bits,     buf + off, ZC_W7_WO_BYTES);        off += ZC_W7_WO_BYTES;
    memcpy(out->w1_stream_a, buf + off, ZC_W7_W1_STREAM_BYTES); off += ZC_W7_W1_STREAM_BYTES;
    memcpy(out->wh_stream_a, buf + off, ZC_W7_WH_STREAM_BYTES); off += ZC_W7_WH_STREAM_BYTES;
    if (has_b) {
        memcpy(out->w1_stream_b, buf + off, ZC_W7_W1_STREAM_BYTES); off += ZC_W7_W1_STREAM_BYTES;
        memcpy(out->wh_stream_b, buf + off, ZC_W7_WH_STREAM_BYTES); off += ZC_W7_WH_STREAM_BYTES;
    }
    return ZC_W7_OK;
}

/* ============================================================================
 * 7. 100% Zero-FP Pure-Integer Live Autoregressive Causal Transformer Step
 *    (Bit-Exact Across GCC NEON, GCC Scalar, GCC UBSan & Clang!)
 * ============================================================================ */

static inline int8_t zc_w7_unpack_i4(const uint8_t *packed, size_t idx) {
    uint8_t byte = packed[idx >> 1];
    uint8_t nib = (uint8_t)((idx & 1u) ? ((byte >> 4) & 0xFu) : (byte & 0xFu));
    return (nib >= 8u) ? (int8_t)((int)nib - 16) : (int8_t)nib;
}

static inline void zc_w7_tf_step_logits_i32(
    const ZcW7Tables *t,
    const ZcW7IntTransformerCapsule *cap,
    ZcW7KvCache *kv,
    uint8_t cur_tok, uint8_t prev_tok,
    int use_stream_b,
    int32_t logits_q12_out[ZC_W7_VOCAB]
) {
    /* 1. Unpack causal 2-token signed int4 stem XS[16] */
    int8_t xs_i8[ZC_W7_STEM];
    for (size_t c = 0u; c < ZC_W7_EDIM; ++c) {
        xs_i8[c]              = zc_w7_unpack_i4(cap->emb_i4, (size_t)(cur_tok & 63u) * ZC_W7_EDIM + c);
        xs_i8[ZC_W7_EDIM + c] = zc_w7_unpack_i4(cap->emb_i4, (size_t)(prev_tok & 63u) * ZC_W7_EDIM + c);
    }

    /* 2. Q, K, V projections via 0.50 bpw 2-vqtbl1q (NONUNIF54 4b x 4b, exact integer!) */
    int32_t q_i32[ZC_W7_DMODEL], k_i32[ZC_W7_DMODEL], v_i32[ZC_W7_DMODEL];
    zc_w7_nu54_matvec_4x4_i8(t, cap->wq_bits, xs_i8, q_i32, ZC_W7_DMODEL, ZC_W7_STEM);
    zc_w7_nu54_matvec_4x4_i8(t, cap->wk_bits, xs_i8, k_i32, ZC_W7_DMODEL, ZC_W7_STEM);
    zc_w7_nu54_matvec_4x4_i8(t, cap->wv_bits, xs_i8, v_i32, ZC_W7_DMODEL, ZC_W7_STEM);

    int32_t q_q12[ZC_W7_DMODEL], k_q12[ZC_W7_DMODEL], v_q12[ZC_W7_DMODEL];
    const int64_t qs_q20 = zc_w7_div_pow2_i64((int64_t)cap->emb_scale_q16 * (int64_t)cap->wq_scale_q16, 12u);
    const int64_t ks_q20 = zc_w7_div_pow2_i64((int64_t)cap->emb_scale_q16 * (int64_t)cap->wk_scale_q16, 12u);
    const int64_t vs_q20 = zc_w7_div_pow2_i64((int64_t)cap->emb_scale_q16 * (int64_t)cap->wv_scale_q16, 12u);
    for (size_t i = 0u; i < ZC_W7_DMODEL; ++i) {
        q_q12[i] = zc_w7_clamp_i32(zc_w7_div_pow2_i64((int64_t)q_i32[i] * qs_q20, 8u), -ZC_W7_Q12_CLAMP, ZC_W7_Q12_CLAMP);
        k_q12[i] = zc_w7_clamp_i32(zc_w7_div_pow2_i64((int64_t)k_i32[i] * ks_q20, 8u), -ZC_W7_Q12_CLAMP, ZC_W7_Q12_CLAMP);
        v_q12[i] = zc_w7_clamp_i32(zc_w7_div_pow2_i64((int64_t)v_i32[i] * vs_q20, 8u), -ZC_W7_Q12_CLAMP, ZC_W7_Q12_CLAMP);
    }

    /* 3. Online 0.50 bpw 2-vqtbl KV-Cache ingest (pure integer, 512 B total = 32x vs fp16!) */
    const uint32_t cur_pos = kv->pos;
    const uint32_t slot = cur_pos % ZC_W7_CTX;
    for (size_t h = 0u; h < ZC_W7_NHEADS; ++h) {
        kv->k_codes[slot][h] = zc_w7_kv_quant16_exact256_i32(t, k_q12 + h * ZC_W7_DHEAD, cap->kv_k_scale_q16);
        kv->v_codes[slot][h] = zc_w7_kv_quant16_exact256_i32(t, v_q12 + h * ZC_W7_DHEAD, cap->kv_v_scale_q16);
    }
    kv->pos = cur_pos + 1u;

    /* 4. Multi-Head Causal Self-Attention over live 0.50 bpw KV-Cache + Certified Integer Softmax */
    const uint32_t wlen = (kv->pos < ZC_W7_CTX) ? kv->pos : ZC_W7_CTX;
    const uint32_t start_pos = kv->pos - wlen;
    int32_t ctx_q12[ZC_W7_DMODEL];
    memset(ctx_q12, 0, sizeof(ctx_q12));

    for (size_t h = 0u; h < ZC_W7_NHEADS; ++h) {
        int16_t qh_i16[ZC_W7_DHEAD];
        int32_t qh_sc_q20 = zc_w7_quant_act_i10_i32(q_q12 + h * ZC_W7_DHEAD, ZC_W7_DHEAD, qh_i16);
        int64_t dot_sc_q28 = zc_w7_div_pow2_i64((int64_t)qh_sc_q20 * (int64_t)cap->kv_k_scale_q16, 8u);
        int32_t scores_q8[ZC_W7_CTX];
        int32_t probs_q15[ZC_W7_CTX];
        for (uint32_t j = 0u; j < wlen; ++j) {
            uint32_t p = start_pos + j;
            uint8_t kcode = kv->k_codes[p % ZC_W7_CTX][h];
            int32_t idot = zc_w7_kv_dot16_i16(t, qh_i16, kcode);
            int64_t s_q8 = zc_w7_div_pow2_i64((int64_t)idot * dot_sc_q28, 21u) -
                           (int64_t)ZC_W7_ALIBI_Q8[h] * (int64_t)(cur_pos - p);
            scores_q8[j] = zc_w7_clamp_i32(s_q8, -1000000, 1000000);
        }
        (void)zc_w7_int_softmax_q15(scores_q8, wlen, probs_q15);
        int64_t v_acc[ZC_W7_DHEAD];
        memset(v_acc, 0, sizeof(v_acc));
        for (uint32_t j = 0u; j < wlen; ++j) {
            uint32_t p = start_pos + j;
            int64_t a = (int64_t)probs_q15[j];
            const int8_t *vv = t->kv_vec[kv->v_codes[p % ZC_W7_CTX][h]];
            for (size_t d = 0u; d < ZC_W7_DHEAD; ++d) {
                v_acc[d] += a * (int64_t)vv[d];
            }
        }
        int32_t *co = ctx_q12 + h * ZC_W7_DHEAD;
        for (size_t d = 0u; d < ZC_W7_DHEAD; ++d) {
            co[d] = zc_w7_clamp_i32(
                zc_w7_div_pow2_i64(v_acc[d] * (int64_t)cap->kv_v_scale_q16, 19u),
                -ZC_W7_Q12_CLAMP, ZC_W7_Q12_CLAMP
            );
        }
    }

    /* 5. Output projection WO (0.50 bpw 2-vqtbl1q, 10-bit act) + Residual + Multi-Head Skip + Integer RMSNorm */
    int16_t ctx_i16[ZC_W7_DMODEL];
    int32_t ctx_sc_q20 = zc_w7_quant_act_i10_i32(ctx_q12, ZC_W7_DMODEL, ctx_i16);
    int32_t wo_i32[ZC_W7_DMODEL];
    zc_w7_nu54_matvec_4x4_i16(t, cap->wo_bits, ctx_i16, wo_i32, ZC_W7_DMODEL, ZC_W7_DMODEL);

    int32_t x1_q12[ZC_W7_DFF_IN];
    const int64_t wo_sc_q28 = zc_w7_div_pow2_i64((int64_t)ctx_sc_q20 * (int64_t)cap->wo_scale_q16, 8u);
    for (size_t r = 0u; r < ZC_W7_DMODEL; ++r) {
        int64_t xs_term = (r < ZC_W7_STEM)
            ? zc_w7_div_pow2_i64((int64_t)xs_i8[r] * (int64_t)cap->emb_scale_q16 * 102LL, 12u)
            : 0LL;
        int64_t wo_term = zc_w7_div_pow2_i64((int64_t)wo_i32[r] * wo_sc_q28, 16u);
        x1_q12[r] = zc_w7_clamp_i32(xs_term + wo_term, -ZC_W7_Q12_CLAMP, ZC_W7_Q12_CLAMP);
    }
    memcpy(x1_q12 + 64u, ctx_q12 + 32u, 32u * sizeof(int32_t));

    int16_t xn1_i16[ZC_W7_DFF_IN];
    zc_w7_int_rmsnorm_i16(x1_q12, ZC_W7_DFF_IN, xn1_i16);

    /* 6. FFN W1 (0.25 Preview / 0.50 Full WALSH16-ORTHO-MAT 1/2-vqtbl1q, 10-bit int16 act) + ReLU + LM Head WH */
    int32_t h_i32[ZC_W7_DFF];
    const int do_b = (use_stream_b && cap->has_stream_b) ? 1 : 0;
    zc_w7_walsh16_matvec_i16(t, cap->w1_stream_a, cap->w1_stream_b, do_b, xn1_i16, h_i32, ZC_W7_DFF, ZC_W7_DFF_IN);

    int32_t h1_q12[ZC_W7_DFF];
    for (size_t r = 0u; r < ZC_W7_DFF; ++r) {
        int64_t w_term = ((int64_t)h_i32[r] * (int64_t)cap->w1_scale_max_q16 * (int64_t)cap->w1_grp_sc[r >> 2]) / (255LL * 4096LL);
        int64_t b_term = ((int64_t)cap->b1_i8[r] * (int64_t)cap->b1_scale_q16) / (127LL * 16LL);
        int64_t v = w_term + b_term;
        h1_q12[r] = (v > 0LL) ? zc_w7_clamp_i32(v, 0, ZC_W7_Q12_CLAMP) : 0;
    }

    int16_t h1_i16[ZC_W7_DFF];
    int32_t h1_sc_q20 = zc_w7_quant_act_i10_i32(h1_q12, ZC_W7_DFF, h1_i16);
    int32_t lg_i32[ZC_W7_VOCAB];
    zc_w7_walsh16_matvec_i16(t, cap->wh_stream_a, cap->wh_stream_b, do_b, h1_i16, lg_i32, ZC_W7_VOCAB, ZC_W7_DFF);

    const int64_t wh_sc_q28 = zc_w7_div_pow2_i64((int64_t)h1_sc_q20 * (int64_t)cap->wh_scale_max_q16, 8u);
    for (size_t o = 0u; o < ZC_W7_VOCAB; ++o) {
        int64_t w_term = ((int64_t)lg_i32[o] * wh_sc_q28 * (int64_t)cap->wh_ch_sc[o]) / (255LL * 65536LL);
        int64_t b_term = ((int64_t)cap->bh_i8[o] * (int64_t)cap->bh_scale_q16) / (127LL * 16LL);
        logits_q12_out[o] = zc_w7_clamp_i32(w_term + b_term, -ZC_W7_Q12_CLAMP, ZC_W7_Q12_CLAMP);
    }
}

static inline uint8_t zc_w7_argmax64_i32(const int32_t logits[ZC_W7_VOCAB]) {
    uint8_t best = 0u;
    int32_t mx = logits[0];
    for (uint8_t i = 1u; i < ZC_W7_VOCAB; ++i) {
        if (logits[i] > mx) {
            mx = logits[i];
            best = i;
        }
    }
    return best;
}

static inline void zc_w7_tf_generate(
    const ZcW7Tables *t,
    const ZcW7IntTransformerCapsule *cap,
    int use_stream_b,
    const char *prompt, size_t gen_len, char *out_buf
) {
    ZcW7KvCache kv;
    zc_w7_kv_reset(&kv);
    size_t plen = strlen(prompt);
    int32_t logits[ZC_W7_VOCAB];
    uint8_t prev = 0u, cur = 0u;
    for (size_t i = 0u; i < plen; ++i) {
        cur = (uint8_t)zc_w7_char_to_id(prompt[i]);
        zc_w7_tf_step_logits_i32(t, cap, &kv, cur, prev, use_stream_b, logits);
        prev = cur;
    }
    for (size_t g = 0u; g < gen_len; ++g) {
        uint8_t nxt = zc_w7_argmax64_i32(logits);
        out_buf[g] = ZC_W7_VOCAB64[nxt];
        if (g + 1u < gen_len) {
            zc_w7_tf_step_logits_i32(t, cap, &kv, nxt, cur, use_stream_b, logits);
            cur = nxt;
        }
    }
    out_buf[gen_len] = '\0';
}

#ifdef __cplusplus
}
#endif

#endif /* ZCVID_QR_INT_TRANSFORMER_W7_H */
