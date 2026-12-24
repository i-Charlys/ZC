/*
 * zc_qr_oracle.h — QR-Code-Sized (<= 2,953 B) L1-Resident Compiler/Scheduler Micro-Oracle
 *
 * Pure ISO C11 header-only runtime:
 *   - ZERO dynamic heap allocation (0 malloc/calloc/realloc/free, 0 <stdlib.h>)
 *   - ZERO <math.h> / -lm dependency, ZERO POSIX-only headers
 *   - Strict-aliasing safe (all binary header/float serialization via memcpy)
 *   - Portable across ARM64 (NEON) and x86-64 (AVX2 / scalar)
 *
 * Design:
 *   1. Binary capsule fits inside a single QR Version 40-L payload (<= 2,953 bytes).
 *   2. 2-layer MLP (D_in -> D_hid [ReLU] -> D_out) compressed with BitNet 1.58-bit
 *      mixed-radix ternary packing (5 trits/byte, 3^5 = 243 <= 256, consistent with
 *      `zc_subbit_codec.h`) in chunk-major layout.
 *   3. Hot-path inference uses a branchless, ZERO-multiplication Split (3+2)-Trit
 *      table-driven add/sub inner loop: each 5-element input chunk precomputes
 *      27+9 partial sums using only add/sub, reducing every 5 ternary weights to
 *      2 FP32 additions per output neuron.
 *   4. Trailing GF(256) (poly 0x1D, primitive element alpha = 2, reusing
 *      `zc_gf256_simd.h`) systematic RS(n, n-4) ECC blocks protect the ENTIRE
 *      capsule (header + weights + scales + biases + ECC parity bytes), enabling
 *      in-place single-byte error correction per 255-byte block and double-byte
 *      error detection, backed by an IEEE CRC-32 payload check.
 */

#ifndef ZCVID_QR_ORACLE_H
#define ZCVID_QR_ORACLE_H

#include <stddef.h>
#include <stdint.h>
#include <string.h>

#if defined(__aarch64__) && !defined(ZC_QR_ORACLE_FORCE_SCALAR)
#include <arm_neon.h>
#endif

#include "zc_gf256_simd.h"
#include "zc_subbit_codec.h"

#ifdef __cplusplus
extern "C" {
#endif

/* ============================================================================
 * Constants & Error Codes
 * ============================================================================ */

#define ZC_QR_ORACLE_MAX_BYTES      2953u /* QR Version 40-L binary capacity */
#define ZC_QR_ORACLE_HEADER_BYTES   24u
#define ZC_QR_ORACLE_VERSION        1u

#define ZC_QR_ORACLE_MAX_IN         256u
#define ZC_QR_ORACLE_MAX_HID        128u
#define ZC_QR_ORACLE_MAX_OUT        32u

#define ZC_QR_ORACLE_RS_DATA_MAX    251u
#define ZC_QR_ORACLE_RS_PARITY      4u
#define ZC_QR_ORACLE_RS_BLOCK_MAX   255u

#define ZC_QR_ORACLE_OK             0
#define ZC_QR_ORACLE_ERR_ARG        (-1)
#define ZC_QR_ORACLE_ERR_TOO_LARGE  (-2)
#define ZC_QR_ORACLE_ERR_FORMAT     (-3)
#define ZC_QR_ORACLE_ERR_ECC        (-4)
#define ZC_QR_ORACLE_ERR_CRC        (-5)

/* ============================================================================
 * Little-Endian Strict-Aliasing-Safe Serialization Helpers
 * ============================================================================ */

static inline void zc_qr_put_u16(uint8_t *dst, uint16_t v) {
    dst[0] = (uint8_t)(v & 0xFFu);
    dst[1] = (uint8_t)((v >> 8u) & 0xFFu);
}

static inline uint16_t zc_qr_get_u16(const uint8_t *src) {
    return (uint16_t)((uint16_t)src[0] | ((uint16_t)src[1] << 8u));
}

static inline void zc_qr_put_u32(uint8_t *dst, uint32_t v) {
    dst[0] = (uint8_t)(v & 0xFFu);
    dst[1] = (uint8_t)((v >> 8u) & 0xFFu);
    dst[2] = (uint8_t)((v >> 16u) & 0xFFu);
    dst[3] = (uint8_t)((v >> 24u) & 0xFFu);
}

static inline uint32_t zc_qr_get_u32(const uint8_t *src) {
    return ((uint32_t)src[0]) |
           ((uint32_t)src[1] << 8u) |
           ((uint32_t)src[2] << 16u) |
           ((uint32_t)src[3] << 24u);
}

static inline void zc_qr_put_f32(uint8_t *dst, float f) {
    uint32_t bits = 0u;
    memcpy(&bits, &f, sizeof(bits));
    zc_qr_put_u32(dst, bits);
}

static inline float zc_qr_get_f32(const uint8_t *src) {
    uint32_t bits = zc_qr_get_u32(src);
    float f = 0.0f;
    memcpy(&f, &bits, sizeof(f));
    return f;
}

static inline uint32_t zc_qr_crc32(const uint8_t *data, size_t len) {
    uint32_t crc = 0xFFFFFFFFu;
    for (size_t i = 0u; i < len; ++i) {
        crc ^= (uint32_t)data[i];
        for (uint32_t b = 0u; b < 8u; ++b) {
            uint32_t mask = (uint32_t)(-(int32_t)(crc & 1u));
            crc = (crc >> 1u) ^ (0xEDB88320u & mask);
        }
    }
    return ~crc;
}

/* ============================================================================
 * GF(256) Poly 0x1D Systematic RS(n, n-4) ECC (Single-Byte Correct / Double Detect)
 *   Generator: g(x) = (x - 1)(x - 2)(x - 4)(x - 8) over GF(2^8) / (0x11D).
 * ============================================================================ */

static inline void zc_qr_rs_build_tables(uint8_t exp_tbl[255], uint8_t log_tbl[256]) {
    uint8_t x = 1u;
    log_tbl[0] = 0u;
    for (uint32_t i = 0u; i < 255u; ++i) {
        exp_tbl[i] = x;
        log_tbl[x] = (uint8_t)i;
        x = zc_gf256_xtime(x, ZC_GF256_POLY_0X1D);
    }
}

/* Compute generator polynomial g(x) = x^4 + g[3]*x^3 + g[2]*x^2 + g[1]*x + g[0]. */
static inline void zc_qr_rs_gen_poly(uint8_t g[4]) {
    /* Start with 1, multiply sequentially by (x + r) for r in {1, 2, 4, 8}. */
    static const uint8_t roots[4] = {1u, 2u, 4u, 8u};
    uint8_t poly[5] = {1u, 0u, 0u, 0u, 0u}; /* poly[d] = coeff of x^d */
    for (uint32_t ri = 0u; ri < 4u; ++ri) {
        uint8_t r = roots[ri];
        for (uint32_t d = ri + 1u; d > 0u; --d) {
            poly[d] = (uint8_t)(poly[d - 1u] ^ zc_gf256_mul_poly(poly[d], r, ZC_GF256_POLY_0X1D));
        }
        poly[0] = zc_gf256_mul_poly(poly[0], r, ZC_GF256_POLY_0X1D);
    }
    g[0] = poly[0];
    g[1] = poly[1];
    g[2] = poly[2];
    g[3] = poly[3];
}

static inline void zc_qr_rs_encode_block(
    const uint8_t *msg,
    size_t k,
    const uint8_t g[4],
    uint8_t parity[4]
) {
    uint8_t rem[4] = {0u, 0u, 0u, 0u};
    for (size_t i = 0u; i < k; ++i) {
        uint8_t fb = (uint8_t)(msg[i] ^ rem[0]);
        rem[0] = (uint8_t)(rem[1] ^ zc_gf256_mul_poly(fb, g[3], ZC_GF256_POLY_0X1D));
        rem[1] = (uint8_t)(rem[2] ^ zc_gf256_mul_poly(fb, g[2], ZC_GF256_POLY_0X1D));
        rem[2] = (uint8_t)(rem[3] ^ zc_gf256_mul_poly(fb, g[1], ZC_GF256_POLY_0X1D));
        rem[3] = zc_gf256_mul_poly(fb, g[0], ZC_GF256_POLY_0X1D);
    }
    parity[0] = rem[0];
    parity[1] = rem[1];
    parity[2] = rem[2];
    parity[3] = rem[3];
}

/*
 * Verify and repair one systematic RS(k+4, k) block in place.
 * Returns:
 *   0 if clean (0 errors),
 *   1 if 1 byte error was located and corrected,
 *   ZC_QR_ORACLE_ERR_ECC if uncorrectable (>= 2 byte errors in this block).
 */
static inline int zc_qr_rs_repair_block(
    uint8_t *msg,
    size_t k,
    uint8_t parity[4],
    const uint8_t exp_tbl[255],
    const uint8_t log_tbl[256]
) {
    static const uint8_t roots[4] = {1u, 2u, 4u, 8u};
    uint8_t syn[4] = {0u, 0u, 0u, 0u};

    for (uint32_t r = 0u; r < 4u; ++r) {
        uint8_t root = roots[r];
        uint8_t acc = 0u;
        for (size_t i = 0u; i < k; ++i) {
            acc = (uint8_t)(zc_gf256_mul_poly(acc, root, ZC_GF256_POLY_0X1D) ^ msg[i]);
        }
        for (size_t i = 0u; i < 4u; ++i) {
            acc = (uint8_t)(zc_gf256_mul_poly(acc, root, ZC_GF256_POLY_0X1D) ^ parity[i]);
        }
        syn[r] = acc;
    }

    if ((syn[0] | syn[1] | syn[2] | syn[3]) == 0u) {
        return 0;
    }

    /* Single-byte error check: S0 = e, S1 = e*a^p, S2 = e*a^(2p), S3 = e*a^(3p). */
    if (syn[0] == 0u || syn[1] == 0u) {
        return ZC_QR_ORACLE_ERR_ECC;
    }
    uint8_t e = syn[0];
    uint8_t inv_e = zc_gf256_inv_0x1d(e);
    uint8_t ap = zc_gf256_mul_poly(syn[1], inv_e, ZC_GF256_POLY_0X1D);
    if (ap == 0u) {
        return ZC_QR_ORACLE_ERR_ECC;
    }
    uint32_t p = (uint32_t)log_tbl[ap];
    size_t n = k + 4u;
    if (p >= n) {
        return ZC_QR_ORACLE_ERR_ECC;
    }

    uint8_t exp_s2 = zc_gf256_mul_poly(e, exp_tbl[(2u * p) % 255u], ZC_GF256_POLY_0X1D);
    uint8_t exp_s3 = zc_gf256_mul_poly(e, exp_tbl[(3u * p) % 255u], ZC_GF256_POLY_0X1D);
    if (syn[2] != exp_s2 || syn[3] != exp_s3) {
        return ZC_QR_ORACLE_ERR_ECC;
    }

    size_t idx = n - 1u - p;
    if (idx < k) {
        msg[idx] = (uint8_t)(msg[idx] ^ e);
    } else {
        parity[idx - k] = (uint8_t)(parity[idx - k] ^ e);
    }
    return 1;
}

/* ============================================================================
 * Capsule Size Calculation & Whole-Capsule ECC Verify/Repair
 * ============================================================================ */

static inline size_t zc_qr_oracle_data_bytes(uint32_t d_in, uint32_t d_hid, uint32_t d_out) {
    size_t w1_chunks = (size_t)zc_bitnet158_row_bytes(d_in);
    size_t w2_chunks = (size_t)zc_bitnet158_row_bytes(d_hid);
    size_t payload =
        w1_chunks * (size_t)d_hid + (size_t)d_hid * 8u +
        w2_chunks * (size_t)d_out + (size_t)d_out * 8u;
    return (size_t)ZC_QR_ORACLE_HEADER_BYTES + payload;
}

static inline size_t zc_qr_oracle_total_bytes(uint32_t d_in, uint32_t d_hid, uint32_t d_out) {
    size_t data_bytes = zc_qr_oracle_data_bytes(d_in, d_hid, d_out);
    size_t num_blocks = (data_bytes + (ZC_QR_ORACLE_RS_DATA_MAX - 1u)) / ZC_QR_ORACLE_RS_DATA_MAX;
    return data_bytes + num_blocks * ZC_QR_ORACLE_RS_PARITY;
}

/*
 * Verify and repair an entire QR capsule buffer in place.
 * Because block count is uniquely determined by `buf_len` alone, even a corrupted
 * byte inside the 24-byte header is located and repaired before header parsing.
 * Sets `*out_corrected_bytes` (if non-NULL) to total repaired bytes across blocks.
 */
static inline int zc_qr_oracle_verify_and_repair(
    uint8_t *buf,
    size_t buf_len,
    uint32_t *out_corrected_bytes
) {
    if (!buf || buf_len < (size_t)(ZC_QR_ORACLE_HEADER_BYTES + ZC_QR_ORACLE_RS_PARITY) ||
        buf_len > ZC_QR_ORACLE_MAX_BYTES) {
        return ZC_QR_ORACLE_ERR_ARG;
    }

    size_t num_blocks = (buf_len + (ZC_QR_ORACLE_RS_BLOCK_MAX - 1u)) / ZC_QR_ORACLE_RS_BLOCK_MAX;
    size_t ecc_bytes = num_blocks * ZC_QR_ORACLE_RS_PARITY;
    if (ecc_bytes >= buf_len) {
        return ZC_QR_ORACLE_ERR_FORMAT;
    }
    size_t data_bytes = buf_len - ecc_bytes;
    size_t check_blocks = (data_bytes + (ZC_QR_ORACLE_RS_DATA_MAX - 1u)) / ZC_QR_ORACLE_RS_DATA_MAX;
    if (check_blocks != num_blocks) {
        return ZC_QR_ORACLE_ERR_FORMAT;
    }

    uint8_t exp_tbl[255];
    uint8_t log_tbl[256];
    zc_qr_rs_build_tables(exp_tbl, log_tbl);

    uint32_t repaired = 0u;
    for (size_t b = 0u; b < num_blocks; ++b) {
        size_t off = b * ZC_QR_ORACLE_RS_DATA_MAX;
        size_t k = data_bytes - off;
        if (k > ZC_QR_ORACLE_RS_DATA_MAX) {
            k = ZC_QR_ORACLE_RS_DATA_MAX;
        }
        uint8_t *parity = buf + data_bytes + b * ZC_QR_ORACLE_RS_PARITY;
        int rc = zc_qr_rs_repair_block(buf + off, k, parity, exp_tbl, log_tbl);
        if (rc < 0) {
            return rc;
        }
        repaired += (uint32_t)rc;
    }

    if (out_corrected_bytes) {
        *out_corrected_bytes = repaired;
    }
    return ZC_QR_ORACLE_OK;
}

/* ============================================================================
 * Runtime L1-Resident Oracle Handle & Quantization / Serialization
 * ============================================================================ */

typedef struct ZcQrOracle {
    uint16_t       d_in;
    uint16_t       d_hid;
    uint16_t       d_out;
    uint16_t       w1_chunks;
    uint16_t       w2_chunks;
    uint16_t       total_bytes;
    const uint8_t *w1_packed; /* chunk-major: w1_chunks * d_hid bytes */
    const uint8_t *w2_packed; /* chunk-major: w2_chunks * d_out bytes */
    _Alignas(16) float w1_scale[ZC_QR_ORACLE_MAX_HID];
    _Alignas(16) float b1[ZC_QR_ORACLE_MAX_HID];
    _Alignas(16) float w2_scale[ZC_QR_ORACLE_MAX_OUT];
    _Alignas(16) float b2[ZC_QR_ORACLE_MAX_OUT];
} ZcQrOracle;

/* Quantize row-major FP32 matrix (rows x cols) into chunk-major BitNet 1.58-bit bytes. */
static inline void zc_qr_quantize_chunk_major(
    const float *w_f32,
    uint32_t rows,
    uint32_t cols,
    uint8_t *out_chunk_major,
    float *out_row_scale
) {
    const uint32_t chunks = zc_bitnet158_row_bytes(cols);
    for (uint32_t i = 0u; i < rows; ++i) {
        const float *wrow = w_f32 + (size_t)i * (size_t)cols;
        float abs_sum = 0.0f;
        for (uint32_t j = 0u; j < cols; ++j) {
            abs_sum += zc_subbit_fabsf(wrow[j]);
        }
        float gamma = abs_sum / (float)cols;
        out_row_scale[i] = gamma;
        if (gamma <= 1e-30f) {
            uint8_t zc = zc_bitnet158_pack_ternary5(0, 0, 0, 0, 0);
            for (uint32_t b = 0u; b < chunks; ++b) {
                out_chunk_major[(size_t)b * (size_t)rows + (size_t)i] = zc;
            }
            continue;
        }
        float inv_gamma = 1.0f / gamma;
        for (uint32_t b = 0u; b < chunks; ++b) {
            uint32_t base = b * 5u;
            int8_t w5[5] = {0, 0, 0, 0, 0};
            for (uint32_t k = 0u; k < 5u; ++k) {
                uint32_t j = base + k;
                if (j < cols) {
                    float v = wrow[j] * inv_gamma;
                    if (v >= 0.5f) {
                        w5[k] = 1;
                    } else if (v <= -0.5f) {
                        w5[k] = -1;
                    } else {
                        w5[k] = 0;
                    }
                }
            }
            out_chunk_major[(size_t)b * (size_t)rows + (size_t)i] =
                zc_bitnet158_pack_ternary5(w5[0], w5[1], w5[2], w5[3], w5[4]);
        }
    }
}

/*
 * Pack a 2-layer FP32 MLP (d_in -> d_hid -> d_out) into a <= 2,953-byte QR capsule
 * with BitNet 1.58-bit chunk-major weights, CRC-32, and GF(256) poly 0x1D RS ECC.
 */
static inline int zc_qr_oracle_encode(
    uint32_t d_in,
    uint32_t d_hid,
    uint32_t d_out,
    const float *w1_f32,
    const float *b1_f32,
    const float *w2_f32,
    const float *b2_f32,
    uint8_t *out_buf,
    size_t out_cap,
    size_t *out_len
) {
    if (!w1_f32 || !b1_f32 || !w2_f32 || !b2_f32 || !out_buf || !out_len) {
        return ZC_QR_ORACLE_ERR_ARG;
    }
    if (d_in == 0u || d_hid == 0u || d_out == 0u ||
        d_in > ZC_QR_ORACLE_MAX_IN || d_hid > ZC_QR_ORACLE_MAX_HID ||
        d_out > ZC_QR_ORACLE_MAX_OUT) {
        return ZC_QR_ORACLE_ERR_ARG;
    }

    size_t data_bytes = zc_qr_oracle_data_bytes(d_in, d_hid, d_out);
    size_t total_bytes = zc_qr_oracle_total_bytes(d_in, d_hid, d_out);
    if (total_bytes > ZC_QR_ORACLE_MAX_BYTES || total_bytes > out_cap) {
        return ZC_QR_ORACLE_ERR_TOO_LARGE;
    }

    size_t num_blocks = (data_bytes + (ZC_QR_ORACLE_RS_DATA_MAX - 1u)) / ZC_QR_ORACLE_RS_DATA_MAX;
    size_t ecc_bytes = num_blocks * ZC_QR_ORACLE_RS_PARITY;
    uint32_t w1_chunks = zc_bitnet158_row_bytes(d_in);
    uint32_t w2_chunks = zc_bitnet158_row_bytes(d_hid);

    /* Header (24 bytes) */
    out_buf[0] = (uint8_t)'Z';
    out_buf[1] = (uint8_t)'C';
    out_buf[2] = (uint8_t)'Q';
    out_buf[3] = (uint8_t)'R';
    out_buf[4] = (uint8_t)ZC_QR_ORACLE_VERSION;
    out_buf[5] = 0u; /* flags: 0 = BitNet 1.58-bit chunk-major + FP32 scale/bias */
    zc_qr_put_u16(out_buf + 6u,  (uint16_t)d_in);
    zc_qr_put_u16(out_buf + 8u,  (uint16_t)d_hid);
    zc_qr_put_u16(out_buf + 10u, (uint16_t)d_out);
    zc_qr_put_u16(out_buf + 12u, (uint16_t)w1_chunks);
    zc_qr_put_u16(out_buf + 14u, (uint16_t)w2_chunks);
    zc_qr_put_u16(out_buf + 16u, (uint16_t)data_bytes);
    zc_qr_put_u16(out_buf + 18u, (uint16_t)ecc_bytes);
    zc_qr_put_u32(out_buf + 20u, 0u); /* CRC placeholder */

    /* Payload */
    float s1[ZC_QR_ORACLE_MAX_HID];
    float s2[ZC_QR_ORACLE_MAX_OUT];
    size_t pos = ZC_QR_ORACLE_HEADER_BYTES;

    zc_qr_quantize_chunk_major(w1_f32, d_hid, d_in, out_buf + pos, s1);
    pos += (size_t)w1_chunks * (size_t)d_hid;

    for (uint32_t i = 0u; i < d_hid; ++i) {
        zc_qr_put_f32(out_buf + pos, s1[i]);
        pos += 4u;
    }
    for (uint32_t i = 0u; i < d_hid; ++i) {
        zc_qr_put_f32(out_buf + pos, b1_f32[i]);
        pos += 4u;
    }

    zc_qr_quantize_chunk_major(w2_f32, d_out, d_hid, out_buf + pos, s2);
    pos += (size_t)w2_chunks * (size_t)d_out;

    for (uint32_t i = 0u; i < d_out; ++i) {
        zc_qr_put_f32(out_buf + pos, s2[i]);
        pos += 4u;
    }
    for (uint32_t i = 0u; i < d_out; ++i) {
        zc_qr_put_f32(out_buf + pos, b2_f32[i]);
        pos += 4u;
    }

    /* Compute CRC-32 over header[0..19] + payload[24..data_bytes-1] */
    uint32_t crc = 0xFFFFFFFFu;
    for (size_t i = 0u; i < 20u; ++i) {
        crc ^= (uint32_t)out_buf[i];
        for (uint32_t b = 0u; b < 8u; ++b) {
            uint32_t mask = (uint32_t)(-(int32_t)(crc & 1u));
            crc = (crc >> 1u) ^ (0xEDB88320u & mask);
        }
    }
    for (size_t i = ZC_QR_ORACLE_HEADER_BYTES; i < data_bytes; ++i) {
        crc ^= (uint32_t)out_buf[i];
        for (uint32_t b = 0u; b < 8u; ++b) {
            uint32_t mask = (uint32_t)(-(int32_t)(crc & 1u));
            crc = (crc >> 1u) ^ (0xEDB88320u & mask);
        }
    }
    zc_qr_put_u32(out_buf + 20u, ~crc);

    /* Append systematic RS(n, n-4) ECC parity blocks */
    uint8_t g[4];
    zc_qr_rs_gen_poly(g);
    for (size_t b = 0u; b < num_blocks; ++b) {
        size_t off = b * ZC_QR_ORACLE_RS_DATA_MAX;
        size_t k = data_bytes - off;
        if (k > ZC_QR_ORACLE_RS_DATA_MAX) {
            k = ZC_QR_ORACLE_RS_DATA_MAX;
        }
        zc_qr_rs_encode_block(out_buf + off, k, g,
                              out_buf + data_bytes + b * ZC_QR_ORACLE_RS_PARITY);
    }

    *out_len = total_bytes;
    return ZC_QR_ORACLE_OK;
}

/*
 * Verify (and optionally repair single-byte errors in) a QR capsule, then load
 * an L1-resident `ZcQrOracle` handle pointing zero-copy at the packed weights.
 */
static inline int zc_qr_oracle_load(
    ZcQrOracle *oracle,
    uint8_t *buf,
    size_t buf_len,
    uint32_t *out_corrected_bytes
) {
    if (!oracle || !buf) {
        return ZC_QR_ORACLE_ERR_ARG;
    }
    int rc = zc_qr_oracle_verify_and_repair(buf, buf_len, out_corrected_bytes);
    if (rc != ZC_QR_ORACLE_OK) {
        return rc;
    }

    if (buf[0] != (uint8_t)'Z' || buf[1] != (uint8_t)'C' ||
        buf[2] != (uint8_t)'Q' || buf[3] != (uint8_t)'R' ||
        buf[4] != (uint8_t)ZC_QR_ORACLE_VERSION || buf[5] != 0u) {
        return ZC_QR_ORACLE_ERR_FORMAT;
    }

    uint16_t d_in      = zc_qr_get_u16(buf + 6u);
    uint16_t d_hid     = zc_qr_get_u16(buf + 8u);
    uint16_t d_out     = zc_qr_get_u16(buf + 10u);
    uint16_t w1_chunks = zc_qr_get_u16(buf + 12u);
    uint16_t w2_chunks = zc_qr_get_u16(buf + 14u);
    uint16_t data_bytes = zc_qr_get_u16(buf + 16u);
    uint16_t ecc_bytes  = zc_qr_get_u16(buf + 18u);
    uint32_t stored_crc = zc_qr_get_u32(buf + 20u);

    if (d_in == 0u || d_hid == 0u || d_out == 0u ||
        d_in > ZC_QR_ORACLE_MAX_IN || d_hid > ZC_QR_ORACLE_MAX_HID ||
        d_out > ZC_QR_ORACLE_MAX_OUT) {
        return ZC_QR_ORACLE_ERR_FORMAT;
    }
    if (w1_chunks != (uint16_t)zc_bitnet158_row_bytes(d_in) ||
        w2_chunks != (uint16_t)zc_bitnet158_row_bytes(d_hid)) {
        return ZC_QR_ORACLE_ERR_FORMAT;
    }
    if ((size_t)data_bytes != zc_qr_oracle_data_bytes(d_in, d_hid, d_out) ||
        (size_t)data_bytes + (size_t)ecc_bytes != buf_len) {
        return ZC_QR_ORACLE_ERR_FORMAT;
    }

    /* Verify CRC-32 */
    uint32_t crc = 0xFFFFFFFFu;
    for (size_t i = 0u; i < 20u; ++i) {
        crc ^= (uint32_t)buf[i];
        for (uint32_t b = 0u; b < 8u; ++b) {
            uint32_t mask = (uint32_t)(-(int32_t)(crc & 1u));
            crc = (crc >> 1u) ^ (0xEDB88320u & mask);
        }
    }
    for (size_t i = ZC_QR_ORACLE_HEADER_BYTES; i < (size_t)data_bytes; ++i) {
        crc ^= (uint32_t)buf[i];
        for (uint32_t b = 0u; b < 8u; ++b) {
            uint32_t mask = (uint32_t)(-(int32_t)(crc & 1u));
            crc = (crc >> 1u) ^ (0xEDB88320u & mask);
        }
    }
    if (~crc != stored_crc) {
        return ZC_QR_ORACLE_ERR_CRC;
    }

    oracle->d_in = d_in;
    oracle->d_hid = d_hid;
    oracle->d_out = d_out;
    oracle->w1_chunks = w1_chunks;
    oracle->w2_chunks = w2_chunks;
    oracle->total_bytes = (uint16_t)buf_len;

    size_t pos = ZC_QR_ORACLE_HEADER_BYTES;
    oracle->w1_packed = buf + pos;
    pos += (size_t)w1_chunks * (size_t)d_hid;

    for (uint32_t i = 0u; i < d_hid; ++i) {
        oracle->w1_scale[i] = zc_qr_get_f32(buf + pos);
        pos += 4u;
    }
    for (uint32_t i = 0u; i < d_hid; ++i) {
        oracle->b1[i] = zc_qr_get_f32(buf + pos);
        pos += 4u;
    }

    oracle->w2_packed = buf + pos;
    pos += (size_t)w2_chunks * (size_t)d_out;

    for (uint32_t i = 0u; i < d_out; ++i) {
        oracle->w2_scale[i] = zc_qr_get_f32(buf + pos);
        pos += 4u;
    }
    for (uint32_t i = 0u; i < d_out; ++i) {
        oracle->b2[i] = zc_qr_get_f32(buf + pos);
        pos += 4u;
    }

    return ZC_QR_ORACLE_OK;
}

/* ============================================================================
 * Hot-Path Zero-Mul Split (3+2)-Trit BitNet 1.58-bit GEMV & MLP Inference
 * ============================================================================ */

/* Compile-time 256x2 split LUT: code = lo27 + 27 * hi9 (invalid 243..255 -> zero). */
static inline const uint8_t (*zc_qr_split_lut(void))[2] {
#define ZC_QR_SP1(b) { (uint8_t)((b) % 27u), (uint8_t)((b) / 27u) }
#define ZC_QR_SP9(base) \
    ZC_QR_SP1((base) + 0u), ZC_QR_SP1((base) + 1u), ZC_QR_SP1((base) + 2u), \
    ZC_QR_SP1((base) + 3u), ZC_QR_SP1((base) + 4u), ZC_QR_SP1((base) + 5u), \
    ZC_QR_SP1((base) + 6u), ZC_QR_SP1((base) + 7u), ZC_QR_SP1((base) + 8u)
#define ZC_QR_SP27(base) ZC_QR_SP9((base) + 0u), ZC_QR_SP9((base) + 9u), ZC_QR_SP9((base) + 18u)
#define ZC_QR_SP81(base) ZC_QR_SP27((base) + 0u), ZC_QR_SP27((base) + 27u), ZC_QR_SP27((base) + 54u)
    static const uint8_t tbl[256][2] = {
        ZC_QR_SP81(0u), ZC_QR_SP81(81u), ZC_QR_SP81(162u),
        {13u, 4u}, {13u, 4u}, {13u, 4u}, {13u, 4u}, {13u, 4u},
        {13u, 4u}, {13u, 4u}, {13u, 4u}, {13u, 4u}, {13u, 4u},
        {13u, 4u}, {13u, 4u}, {13u, 4u}
    };
#undef ZC_QR_SP81
#undef ZC_QR_SP27
#undef ZC_QR_SP9
#undef ZC_QR_SP1
    return tbl;
}

/*
 * Chunk-major BitNet 1.58-bit GEMV with ZERO floating-point multiplications
 * and ZERO branches in the inner loop!
 * Computes: acc[i] = sum_{j=0}^{cols-1} w_{i,j} * x[j] for i in 0..rows-1.
 */
static inline void zc_qr_bitnet_chunk_gemv(
    const uint8_t *packed_chunk_major,
    uint32_t rows,
    uint32_t cols,
    uint32_t chunks,
    const float *x,
    float *acc
) {
    const uint8_t (*sp)[2] = zc_qr_split_lut();

    for (uint32_t i = 0u; i < rows; ++i) {
        acc[i] = 0.0f;
    }

    for (uint32_t b = 0u; b < chunks; ++b) {
        uint32_t base = b * 5u;
        float x0 = (base + 0u < cols) ? x[base + 0u] : 0.0f;
        float x1 = (base + 1u < cols) ? x[base + 1u] : 0.0f;
        float x2 = (base + 2u < cols) ? x[base + 2u] : 0.0f;
        float x3 = (base + 3u < cols) ? x[base + 3u] : 0.0f;
        float x4 = (base + 4u < cols) ? x[base + 4u] : 0.0f;

        /* Build 27-entry LUT for (w0, w1, w2) in {-1, 0, +1}^3 using add/sub only. */
        float p0 = -x0 - x1;
        float p1 = -x1;
        float p2 =  x0 - x1;
        float p3 = -x0;
        float p5 =  x0;
        float p6 = -x0 + x1;
        float p7 =  x1;
        float p8 =  x0 + x1;

        float t3[27];
        t3[0]  = p0 - x2; t3[1]  = p1 - x2; t3[2]  = p2 - x2;
        t3[3]  = p3 - x2; t3[4]  =    - x2; t3[5]  = p5 - x2;
        t3[6]  = p6 - x2; t3[7]  = p7 - x2; t3[8]  = p8 - x2;

        t3[9]  = p0;      t3[10] = p1;      t3[11] = p2;
        t3[12] = p3;      t3[13] = 0.0f;    t3[14] = p5;
        t3[15] = p6;      t3[16] = p7;      t3[17] = p8;

        t3[18] = p0 + x2; t3[19] = p1 + x2; t3[20] = p2 + x2;
        t3[21] = p3 + x2; t3[22] =      x2; t3[23] = p5 + x2;
        t3[24] = p6 + x2; t3[25] = p7 + x2; t3[26] = p8 + x2;

        /* Build 9-entry LUT for (w3, w4) in {-1, 0, +1}^2 using add/sub only. */
        float t2[9];
        t2[0] = -x3 - x4; t2[1] = -x4;  t2[2] = x3 - x4;
        t2[3] = -x3;      t2[4] = 0.0f; t2[5] = x3;
        t2[6] = -x3 + x4; t2[7] =  x4;  t2[8] = x3 + x4;

        const uint8_t *pc = packed_chunk_major + (size_t)b * (size_t)rows;
        uint32_t i = 0u;
        for (; i + 4u <= rows; i += 4u) {
            const uint8_t *s0 = sp[pc[i + 0u]];
            const uint8_t *s1 = sp[pc[i + 1u]];
            const uint8_t *s2 = sp[pc[i + 2u]];
            const uint8_t *s3 = sp[pc[i + 3u]];
            acc[i + 0u] += t3[s0[0]] + t2[s0[1]];
            acc[i + 1u] += t3[s1[0]] + t2[s1[1]];
            acc[i + 2u] += t3[s2[0]] + t2[s2[1]];
            acc[i + 3u] += t3[s3[0]] + t2[s3[1]];
        }
        for (; i < rows; ++i) {
            const uint8_t *s = sp[pc[i]];
            acc[i] += t3[s[0]] + t2[s[1]];
        }
    }
}

/* Forward pass: x[d_in] -> hidden[d_hid] (ReLU) -> out_logits[d_out]. */
static inline int zc_qr_oracle_infer(
    const ZcQrOracle *oracle,
    const float *x,
    float *out_logits
) {
    if (!oracle || !x || !out_logits) {
        return ZC_QR_ORACLE_ERR_ARG;
    }

    _Alignas(16) float hid[ZC_QR_ORACLE_MAX_HID];
    const uint32_t d_hid = oracle->d_hid;
    const uint32_t d_out = oracle->d_out;

    zc_qr_bitnet_chunk_gemv(oracle->w1_packed, d_hid, oracle->d_in, oracle->w1_chunks, x, hid);
    for (uint32_t i = 0u; i < d_hid; ++i) {
        float v = oracle->w1_scale[i] * hid[i] + oracle->b1[i];
        hid[i] = (v > 0.0f) ? v : 0.0f;
    }

    zc_qr_bitnet_chunk_gemv(oracle->w2_packed, d_out, d_hid, oracle->w2_chunks, hid, out_logits);
    for (uint32_t i = 0u; i < d_out; ++i) {
        out_logits[i] = oracle->w2_scale[i] * out_logits[i] + oracle->b2[i];
    }
    return ZC_QR_ORACLE_OK;
}

/* Convenience argmax decision helper. */
static inline uint32_t zc_qr_oracle_predict(const ZcQrOracle *oracle, const float *x) {
    _Alignas(16) float logits[ZC_QR_ORACLE_MAX_OUT];
    if (zc_qr_oracle_infer(oracle, x, logits) != ZC_QR_ORACLE_OK) {
        return 0u;
    }
    uint32_t best = 0u;
    float best_val = logits[0];
    for (uint32_t i = 1u; i < oracle->d_out; ++i) {
        if (logits[i] > best_val) {
            best_val = logits[i];
            best = i;
        }
    }
    return best;
}

/* ============================================================================
 * 16-Wide NEON T-MAC Fast-Path (`vqtbl2q_s8` + `vqtbl1q_s8` + Exact Magic /27)
 * Evaluates 16 output neurons x 5 ternary weights (80 weights) per iteration
 * with ZERO scalar gathers and ZERO floating-point multiplications in the LUT.
 * ============================================================================ */

static inline int8_t zc_qr_round_s8(float v) {
    int32_t q = (v >= 0.0f) ? (int32_t)(v + 0.5f) : (int32_t)(v - 0.5f);
    if (q > 127) q = 127;
    if (q < -127) q = -127;
    return (int8_t)q;
}

static inline void zc_qr_bitnet_chunk_gemv_fast(
    const uint8_t *packed_chunk_major,
    uint32_t rows,
    uint32_t cols,
    uint32_t chunks,
    const float *x,
    float *acc
) {
#if defined(__aarch64__) && !defined(ZC_QR_ORACLE_FORCE_SCALAR)
    if (rows >= 64u) {
        const uint8_t (*sp)[2] = zc_qr_split_lut();
        const uint8x8_t v19 = vdup_n_u8(19u);
        const uint8x16_t v27 = vdupq_n_u8(27u);

        for (uint32_t i = 0u; i < rows; ++i) {
            acc[i] = 0.0f;
        }

        for (uint32_t b = 0u; b < chunks; ++b) {
            uint32_t base = b * 5u;
            float x0 = (base + 0u < cols) ? x[base + 0u] : 0.0f;
            float x1 = (base + 1u < cols) ? x[base + 1u] : 0.0f;
            float x2 = (base + 2u < cols) ? x[base + 2u] : 0.0f;
            float x3 = (base + 3u < cols) ? x[base + 3u] : 0.0f;
            float x4 = (base + 4u < cols) ? x[base + 4u] : 0.0f;

            float ax0 = (x0 < 0.0f) ? -x0 : x0;
            float ax1 = (x1 < 0.0f) ? -x1 : x1;
            float ax2 = (x2 < 0.0f) ? -x2 : x2;
            float ax3 = (x3 < 0.0f) ? -x3 : x3;
            float ax4 = (x4 < 0.0f) ? -x4 : x4;
            float m3 = ax0 + ax1 + ax2;
            float m2 = ax3 + ax4;
            float m = (m3 > m2) ? m3 : m2;
            if (m <= 1e-12f) {
                continue;
            }
            float inv_s = 125.0f / m;
            float s = m * (1.0f / 125.0f);

            int8_t q0 = zc_qr_round_s8(x0 * inv_s);
            int8_t q1 = zc_qr_round_s8(x1 * inv_s);
            int8_t q2 = zc_qr_round_s8(x2 * inv_s);
            int8_t q3 = zc_qr_round_s8(x3 * inv_s);
            int8_t q4 = zc_qr_round_s8(x4 * inv_s);

            int8_t p0 = (int8_t)(-q0 - q1), p1 = (int8_t)(-q1), p2 = (int8_t)(q0 - q1);
            int8_t p3 = (int8_t)(-q0),                          p5 = q0;
            int8_t p6 = (int8_t)(-q0 + q1), p7 =  q1,           p8 = (int8_t)(q0 + q1);

            _Alignas(16) int8_t pv[16] = {
                p0, p1, p2, p3, 0, p5, p6, p7, p8, 0, 0, 0, 0, 0, 0, 0
            };
            int8x16_t vp = vld1q_s8(pv);
            int8x16_t vq2 = vdupq_n_s8(q2);
            int8x16_t vm = vsubq_s8(vp, vq2);
            int8x16_t va = vaddq_s8(vp, vq2);

            _Alignas(16) int8_t t3_q[48];
            vst1q_s8(t3_q,      vm);
            vst1q_s8(t3_q + 9,  vp);
            vst1q_s8(t3_q + 18, va);
            t3_q[27] = 0; t3_q[28] = 0; t3_q[29] = 0; t3_q[30] = 0; t3_q[31] = 0;

            _Alignas(16) int8_t t2_q[16] = {
                (int8_t)(-q3 - q4), (int8_t)(-q4), (int8_t)(q3 - q4),
                (int8_t)(-q3),       0,             q3,
                (int8_t)(-q3 + q4),  q4,           (int8_t)(q3 + q4),
                0, 0, 0, 0, 0, 0, 0
            };

            int8x16x2_t tbl3;
            tbl3.val[0] = vld1q_s8(t3_q);
            tbl3.val[1] = vld1q_s8(t3_q + 16);
            int8x16_t tbl2 = vld1q_s8(t2_q);

            const uint8_t *pc = packed_chunk_major + (size_t)b * (size_t)rows;
            uint32_t i = 0u;
            for (; i + 16u <= rows; i += 16u) {
                uint8x16_t codes = vld1q_u8(pc + i);
                uint16x8_t lo16 = vmull_u8(vget_low_u8(codes), v19);
                uint16x8_t hi16 = vmull_u8(vget_high_u8(codes), v19);
                uint8x16_t hi9 = vshrq_n_u8(vcombine_u8(vshrn_n_u16(lo16, 8), vshrn_n_u16(hi16, 8)), 1);
                uint8x16_t lo27 = vsubq_u8(codes, vmulq_u8(hi9, v27));

                int8x16_t v3 = vqtbl2q_s8(tbl3, lo27);
                int8x16_t v2 = vqtbl1q_s8(tbl2, hi9);

                int16x8_t s01 = vaddl_s8(vget_low_s8(v3), vget_low_s8(v2));
                int16x8_t s23 = vaddl_s8(vget_high_s8(v3), vget_high_s8(v2));

                float32x4_t f0 = vcvtq_f32_s32(vmovl_s16(vget_low_s16(s01)));
                float32x4_t f1 = vcvtq_f32_s32(vmovl_s16(vget_high_s16(s01)));
                float32x4_t f2 = vcvtq_f32_s32(vmovl_s16(vget_low_s16(s23)));
                float32x4_t f3 = vcvtq_f32_s32(vmovl_s16(vget_high_s16(s23)));

                vst1q_f32(acc + i +  0u, vfmaq_n_f32(vld1q_f32(acc + i +  0u), f0, s));
                vst1q_f32(acc + i +  4u, vfmaq_n_f32(vld1q_f32(acc + i +  4u), f1, s));
                vst1q_f32(acc + i +  8u, vfmaq_n_f32(vld1q_f32(acc + i +  8u), f2, s));
                vst1q_f32(acc + i + 12u, vfmaq_n_f32(vld1q_f32(acc + i + 12u), f3, s));
            }
            for (; i < rows; ++i) {
                const uint8_t *sv = sp[pc[i]];
                acc[i] += (float)((int32_t)t3_q[sv[0]] + (int32_t)t2_q[sv[1]]) * s;
            }
        }
        return;
    }
#endif
    zc_qr_bitnet_chunk_gemv(packed_chunk_major, rows, cols, chunks, x, acc);
}

static inline int zc_qr_oracle_infer_fast(
    const ZcQrOracle *oracle,
    const float *x,
    float *out_logits
) {
    if (!oracle || !x || !out_logits) {
        return ZC_QR_ORACLE_ERR_ARG;
    }
    _Alignas(16) float hid[ZC_QR_ORACLE_MAX_HID];
    const uint32_t d_hid = oracle->d_hid;
    const uint32_t d_out = oracle->d_out;

    zc_qr_bitnet_chunk_gemv_fast(oracle->w1_packed, d_hid, oracle->d_in, oracle->w1_chunks, x, hid);
    for (uint32_t i = 0u; i < d_hid; ++i) {
        float v = oracle->w1_scale[i] * hid[i] + oracle->b1[i];
        hid[i] = (v > 0.0f) ? v : 0.0f;
    }

    zc_qr_bitnet_chunk_gemv_fast(oracle->w2_packed, d_out, d_hid, oracle->w2_chunks, hid, out_logits);
    for (uint32_t i = 0u; i < d_out; ++i) {
        out_logits[i] = oracle->w2_scale[i] * out_logits[i] + oracle->b2[i];
    }
    return ZC_QR_ORACLE_OK;
}

static inline uint32_t zc_qr_oracle_predict_fast(const ZcQrOracle *oracle, const float *x) {
    _Alignas(16) float logits[ZC_QR_ORACLE_MAX_OUT];
    if (zc_qr_oracle_infer_fast(oracle, x, logits) != ZC_QR_ORACLE_OK) {
        return 0u;
    }
    uint32_t best = 0u;
    float best_val = logits[0];
    for (uint32_t i = 1u; i < oracle->d_out; ++i) {
        if (logits[i] > best_val) {
            best_val = logits[i];
            best = i;
        }
    }
    return best;
}

#ifdef __cplusplus
}
#endif

#endif /* ZCVID_QR_ORACLE_H */
