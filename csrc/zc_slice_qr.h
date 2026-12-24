/*
 * zc_slice_qr.h — 2D-Sliced Triplane + Sub-Bit Ternary Packing (5 trits/byte)
 *                 + GF(256) RS-32 Parity in <= 2,953 Bytes (QR Version 40-L)
 *
 * Pure ISO C11, zero malloc, zero float on hot path, strict-aliasing safe.
 * Fits inside 1 QR Version 40-L binary payload (<= 2,953 B) AND L1d cache.
 */

#ifndef ZC_SLICE_QR_H
#define ZC_SLICE_QR_H

#include <stddef.h>
#include <stdint.h>
#include <string.h>

#ifdef __cplusplus
extern "C" {
#endif

#define ZC_SQR_QR_V40L_MAX_BYTES 2953u
#define ZC_SQR_HEADER_BYTES      16u
#define ZC_SQR_ECC_BYTES         32u
#define ZC_SQR_MAX_N             68u
#define ZC_SQR_TRIT_BASE_LIMIT   243u /* 3^5 */

#define ZC_SQR_MAGIC0 0x5Au /* 'Z' */
#define ZC_SQR_MAGIC1 0x53u /* 'S' */
#define ZC_SQR_MAGIC2 0x51u /* 'Q' */
#define ZC_SQR_MAGIC3 0x31u /* '1' */
#define ZC_SQR_VERSION 1u

#define ZC_SQR_SLICE_XY 0u
#define ZC_SQR_SLICE_XZ 1u
#define ZC_SQR_SLICE_YZ 2u

#define ZC_SQR_OK              0
#define ZC_SQR_ERR_ARGS       -1
#define ZC_SQR_ERR_CAPACITY   -2
#define ZC_SQR_ERR_MAGIC      -3
#define ZC_SQR_ERR_TRIT_RANGE -4
#define ZC_SQR_ERR_PARITY     -5

/*
 * Packet binary layout (all multi-byte header fields little-endian):
 *   [0..3]   Magic "ZSQ1"
 *   [4]      version (1)
 *   [5]      grid_n  (1..68)
 *   [6]      ecc_bytes (32)
 *   [7]      flags   (0)
 *   [8..9]   slice_bytes   = (n*n + 4) / 5
 *   [10..11] payload_bytes = 3 * slice_bytes
 *   [12..15] total_bytes   = 16 + payload_bytes + ecc_bytes <= 2953
 *   [16 .. 16 + slice_bytes - 1]                 Slice 0 (XY)
 *   [16 + slice_bytes .. 16 + 2*slice_bytes - 1] Slice 1 (XZ)
 *   [16 + 2*slice_bytes .. 16 + 3*slice_bytes-1] Slice 2 (YZ)
 *   [16 + payload_bytes .. total_bytes - 1]      GF(256) RS-32 parity bytes
 */

typedef struct {
#if defined(__STDC_VERSION__) && __STDC_VERSION__ >= 201112L
    _Alignas(64) uint8_t bytes[ZC_SQR_QR_V40L_MAX_BYTES];
#else
    uint8_t bytes[ZC_SQR_QR_V40L_MAX_BYTES];
#endif
    uint16_t n;
    uint16_t slice_bytes;
    uint16_t payload_bytes;
    uint16_t total_bytes;
} zc_sqr_packet_t;

/* Compile-time / inline sizing helpers */
static inline uint16_t zc_sqr_slice_bytes_for_n(uint16_t n) {
    uint32_t trits = (uint32_t)n * (uint32_t)n;
    return (uint16_t)((trits + 4u) / 5u);
}

static inline uint32_t zc_sqr_total_bytes_for_n(uint16_t n) {
    uint32_t sb = (uint32_t)zc_sqr_slice_bytes_for_n(n);
    return (uint32_t)ZC_SQR_HEADER_BYTES + 3u * sb + (uint32_t)ZC_SQR_ECC_BYTES;
}

/* Exact division by 5 for all idx in [0, 65535]: floor(idx * 52429 / 2^18) == idx / 5 */
static inline uint32_t zc_sqr_div5_u32(uint32_t idx) {
    return (idx * 52429u) >> 18;
}

/* Pure integer 5-trit encoding/decoding: trits in {-1, 0, +1} <-> digits in {0, 1, 2} */
static inline uint8_t zc_sqr_encode5_digits(uint8_t d0, uint8_t d1, uint8_t d2,
                                            uint8_t d3, uint8_t d4) {
    return (uint8_t)(d0 + 3u * d1 + 9u * d2 + 27u * d3 + 81u * d4);
}

static inline uint8_t zc_sqr_encode5_trits(int8_t t0, int8_t t1, int8_t t2,
                                           int8_t t3, int8_t t4) {
    return zc_sqr_encode5_digits((uint8_t)(t0 + 1), (uint8_t)(t1 + 1),
                                 (uint8_t)(t2 + 1), (uint8_t)(t3 + 1),
                                 (uint8_t)(t4 + 1));
}

static inline void zc_sqr_decode5_trits(uint8_t packed, int8_t out[5]) {
    uint32_t v = (uint32_t)packed;
    out[0] = (int8_t)((int32_t)(v % 3u) - 1); v /= 3u;
    out[1] = (int8_t)((int32_t)(v % 3u) - 1); v /= 3u;
    out[2] = (int8_t)((int32_t)(v % 3u) - 1); v /= 3u;
    out[3] = (int8_t)((int32_t)(v % 3u) - 1); v /= 3u;
    out[4] = (int8_t)((int32_t)(v % 3u) - 1);
}

/*
 * Fast L1d-resident 243x5 trit decode LUT (1,215 bytes).
 * Initialized once into static storage without malloc (deterministic, pure integer).
 */
typedef struct {
    int8_t lut[256][8]; /* Power-of-2 stride (8) for shift-only indexing; 2 KiB L1d */
    uint8_t gf_exp[512];
    uint8_t gf_log[256];
    uint8_t rs_gen[ZC_SQR_ECC_BYTES + 1u];
    uint8_t initialized;
} zc_sqr_tables_t;

static zc_sqr_tables_t g_zc_sqr_tables;

static inline uint8_t zc_sqr_gf_mul_raw(uint8_t a, uint8_t b) {
    /* QR Code GF(2^8) primitive polynomial: x^8 + x^4 + x^3 + x^2 + 1 (0x11D) */
    uint8_t p = 0u;
    for (unsigned i = 0u; i < 8u; ++i) {
        if ((b & 1u) != 0u) {
            p ^= a;
        }
        uint8_t hi = (uint8_t)(a & 0x80u);
        a = (uint8_t)(a << 1u);
        if (hi != 0u) {
            a ^= 0x1Du;
        }
        b = (uint8_t)(b >> 1u);
    }
    return p;
}

static inline void zc_sqr_init_tables(void) {
    if (g_zc_sqr_tables.initialized != 0u) {
        return;
    }

    /* 1. Build 5-trit decode LUT */
    for (uint32_t b = 0u; b < 256u; ++b) {
        if (b < ZC_SQR_TRIT_BASE_LIMIT) {
            zc_sqr_decode5_trits((uint8_t)b, g_zc_sqr_tables.lut[b]);
        } else {
            for (unsigned k = 0u; k < 5u; ++k) {
                g_zc_sqr_tables.lut[b][k] = 0;
            }
        }
    }

    /* 2. Build GF(256) exp/log tables with primitive polynomial 0x11D, alpha = 2 */
    uint8_t x = 1u;
    g_zc_sqr_tables.gf_log[0] = 0u;
    for (uint32_t i = 0u; i < 255u; ++i) {
        g_zc_sqr_tables.gf_exp[i] = x;
        g_zc_sqr_tables.gf_log[x] = (uint8_t)i;
        uint8_t hi = (uint8_t)(x & 0x80u);
        x = (uint8_t)(x << 1u);
        if (hi != 0u) {
            x ^= 0x1Du;
        }
    }
    for (uint32_t i = 255u; i < 512u; ++i) {
        g_zc_sqr_tables.gf_exp[i] = g_zc_sqr_tables.gf_exp[i - 255u];
    }

    /* 3. Build RS-32 generator polynomial G(x) = prod_{i=0}^{31} (x - alpha^i)
     * Stored highest-degree first: rs_gen[0] = 1 (x^32), rs_gen[32] = constant term. */
    uint8_t gen[ZC_SQR_ECC_BYTES + 1u];
    memset(gen, 0, sizeof(gen));
    gen[0] = 1u;
    for (uint32_t i = 0u; i < ZC_SQR_ECC_BYTES; ++i) {
        uint8_t root = g_zc_sqr_tables.gf_exp[i];
        /* Multiply current polynomial of degree i by (x + root) */
        for (uint32_t j = i + 1u; j > 0u; --j) {
            gen[j] = (uint8_t)(gen[j] ^ zc_sqr_gf_mul_raw(gen[j - 1u], root));
        }
    }
    memcpy(g_zc_sqr_tables.rs_gen, gen, sizeof(gen));
    g_zc_sqr_tables.initialized = 1u;
}

static inline uint8_t zc_sqr_gf_mul(uint8_t a, uint8_t b) {
    if (a == 0u || b == 0u) {
        return 0u;
    }
    uint32_t s = (uint32_t)g_zc_sqr_tables.gf_log[a] + (uint32_t)g_zc_sqr_tables.gf_log[b];
    return g_zc_sqr_tables.gf_exp[s];
}

/* Write little-endian integers strictly via byte indexing */
static inline void zc_sqr_put_u16_le(uint8_t *dst, uint16_t v) {
    dst[0] = (uint8_t)(v & 0xFFu);
    dst[1] = (uint8_t)((v >> 8u) & 0xFFu);
}

static inline void zc_sqr_put_u32_le(uint8_t *dst, uint32_t v) {
    dst[0] = (uint8_t)(v & 0xFFu);
    dst[1] = (uint8_t)((v >> 8u) & 0xFFu);
    dst[2] = (uint8_t)((v >> 16u) & 0xFFu);
    dst[3] = (uint8_t)((v >> 24u) & 0xFFu);
}

static inline uint16_t zc_sqr_get_u16_le(const uint8_t *src) {
    return (uint16_t)((uint16_t)src[0] | ((uint16_t)src[1] << 8u));
}

static inline uint32_t zc_sqr_get_u32_le(const uint8_t *src) {
    return (uint32_t)src[0] |
           ((uint32_t)src[1] << 8u) |
           ((uint32_t)src[2] << 16u) |
           ((uint32_t)src[3] << 24u);
}

/* Compute 32-byte systematic GF(256) RS remainder over data[0..len-1] */
static inline void zc_sqr_compute_rs32(const uint8_t *data, size_t len,
                                       uint8_t parity_out[ZC_SQR_ECC_BYTES]) {
    zc_sqr_init_tables();
    memset(parity_out, 0, ZC_SQR_ECC_BYTES);
    const uint8_t *gen = g_zc_sqr_tables.rs_gen;
    for (size_t i = 0u; i < len; ++i) {
        uint8_t factor = (uint8_t)(data[i] ^ parity_out[0]);
        memmove(&parity_out[0], &parity_out[1], ZC_SQR_ECC_BYTES - 1u);
        parity_out[ZC_SQR_ECC_BYTES - 1u] = 0u;
        if (factor != 0u) {
            for (uint32_t j = 0u; j < ZC_SQR_ECC_BYTES; ++j) {
                parity_out[j] ^= zc_sqr_gf_mul(gen[j + 1u], factor);
            }
        }
    }
}

/* Initialize an empty (all-zero trit) ZcSliceQr packet for grid size n (1..68) */
static inline int zc_sqr_init(zc_sqr_packet_t *pkt, uint16_t n) {
    if (pkt == NULL || n == 0u || n > ZC_SQR_MAX_N) {
        return ZC_SQR_ERR_ARGS;
    }
    uint32_t total = zc_sqr_total_bytes_for_n(n);
    if (total > ZC_SQR_QR_V40L_MAX_BYTES) {
        return ZC_SQR_ERR_CAPACITY;
    }

    zc_sqr_init_tables();

    uint16_t sb = zc_sqr_slice_bytes_for_n(n);
    uint16_t pb = (uint16_t)(3u * sb);

    memset(pkt->bytes, 0, sizeof(pkt->bytes));
    pkt->n = n;
    pkt->slice_bytes = sb;
    pkt->payload_bytes = pb;
    pkt->total_bytes = (uint16_t)total;

    /* Header */
    pkt->bytes[0] = ZC_SQR_MAGIC0;
    pkt->bytes[1] = ZC_SQR_MAGIC1;
    pkt->bytes[2] = ZC_SQR_MAGIC2;
    pkt->bytes[3] = ZC_SQR_MAGIC3;
    pkt->bytes[4] = ZC_SQR_VERSION;
    pkt->bytes[5] = (uint8_t)n;
    pkt->bytes[6] = (uint8_t)ZC_SQR_ECC_BYTES;
    pkt->bytes[7] = 0u;
    zc_sqr_put_u16_le(&pkt->bytes[8], sb);
    zc_sqr_put_u16_le(&pkt->bytes[10], pb);
    zc_sqr_put_u32_le(&pkt->bytes[12], total);

    /* Fill payload with all-zero trits: (0,0,0,0,0) -> digits (1,1,1,1,1) = 121 */
    uint8_t zero5 = zc_sqr_encode5_trits(0, 0, 0, 0, 0);
    memset(&pkt->bytes[ZC_SQR_HEADER_BYTES], zero5, pb);

    /* Finalize initial parity */
    zc_sqr_compute_rs32(pkt->bytes, (size_t)ZC_SQR_HEADER_BYTES + (size_t)pb,
                        &pkt->bytes[ZC_SQR_HEADER_BYTES + pb]);
    return ZC_SQR_OK;
}

/* Finalize / refresh GF(256) RS-32 parity bytes after slice updates */
static inline void zc_sqr_finalize_parity(zc_sqr_packet_t *pkt) {
    size_t msg_len = (size_t)ZC_SQR_HEADER_BYTES + (size_t)pkt->payload_bytes;
    zc_sqr_compute_rs32(pkt->bytes, msg_len, &pkt->bytes[msg_len]);
}

/* Verify header invariants, trit-byte range (< 243), and GF(256) RS-32 parity */
static inline int zc_sqr_verify(const zc_sqr_packet_t *pkt) {
    if (pkt == NULL) {
        return ZC_SQR_ERR_ARGS;
    }
    const uint8_t *b = pkt->bytes;
    if (b[0] != ZC_SQR_MAGIC0 || b[1] != ZC_SQR_MAGIC1 ||
        b[2] != ZC_SQR_MAGIC2 || b[3] != ZC_SQR_MAGIC3 ||
        b[4] != ZC_SQR_VERSION || b[6] != ZC_SQR_ECC_BYTES) {
        return ZC_SQR_ERR_MAGIC;
    }
    uint16_t n = (uint16_t)b[5];
    if (n == 0u || n > ZC_SQR_MAX_N) {
        return ZC_SQR_ERR_CAPACITY;
    }
    uint16_t expected_sb = zc_sqr_slice_bytes_for_n(n);
    uint16_t expected_pb = (uint16_t)(3u * expected_sb);
    uint32_t expected_total = (uint32_t)ZC_SQR_HEADER_BYTES +
                              (uint32_t)expected_pb +
                              (uint32_t)ZC_SQR_ECC_BYTES;
    if (expected_total > ZC_SQR_QR_V40L_MAX_BYTES) {
        return ZC_SQR_ERR_CAPACITY;
    }
    if (zc_sqr_get_u16_le(&b[8]) != expected_sb ||
        zc_sqr_get_u16_le(&b[10]) != expected_pb ||
        zc_sqr_get_u32_le(&b[12]) != expected_total) {
        return ZC_SQR_ERR_MAGIC;
    }

    /* Check every packed byte in payload is strictly < 243 */
    const uint8_t *payload = &b[ZC_SQR_HEADER_BYTES];
    for (uint16_t i = 0u; i < expected_pb; ++i) {
        if (payload[i] >= ZC_SQR_TRIT_BASE_LIMIT) {
            return ZC_SQR_ERR_TRIT_RANGE;
        }
    }

    /* Recompute RS-32 parity and constant-time compare */
    uint8_t calc[ZC_SQR_ECC_BYTES];
    size_t msg_len = (size_t)ZC_SQR_HEADER_BYTES + (size_t)expected_pb;
    zc_sqr_compute_rs32(b, msg_len, calc);
    uint8_t diff = 0u;
    for (uint32_t i = 0u; i < ZC_SQR_ECC_BYTES; ++i) {
        diff |= (uint8_t)(calc[i] ^ b[msg_len + i]);
    }
    if (diff != 0u) {
        return ZC_SQR_ERR_PARITY;
    }
    return ZC_SQR_OK;
}

/* Set a single trit in slice s in {0,1,2} at 2D coordinate (u, v).
 * Strictly touches ONLY bytes belonging to slice s (disjoint-slice update). */
static inline int zc_sqr_set_trit(zc_sqr_packet_t *pkt, uint32_t slice_id,
                                  uint32_t u, uint32_t v, int8_t trit) {
    if (pkt == NULL || slice_id >= 3u || u >= pkt->n || v >= pkt->n ||
        trit < -1 || trit > 1) {
        return ZC_SQR_ERR_ARGS;
    }
    uint32_t idx = v * (uint32_t)pkt->n + u;
    uint32_t byte_idx = zc_sqr_div5_u32(idx);
    uint32_t lane = idx - byte_idx * 5u;

    size_t offset = (size_t)ZC_SQR_HEADER_BYTES +
                    (size_t)slice_id * (size_t)pkt->slice_bytes +
                    (size_t)byte_idx;

    int8_t trits[5];
    zc_sqr_decode5_trits(pkt->bytes[offset], trits);
    trits[lane] = trit;
    pkt->bytes[offset] = zc_sqr_encode5_trits(trits[0], trits[1], trits[2],
                                              trits[3], trits[4]);
    return ZC_SQR_OK;
}

/* Get a single trit from slice s in {0,1,2} at 2D coordinate (u, v). */
static inline int8_t zc_sqr_get_trit(const zc_sqr_packet_t *pkt, uint32_t slice_id,
                                     uint32_t u, uint32_t v) {
    uint32_t idx = v * (uint32_t)pkt->n + u;
    uint32_t byte_idx = zc_sqr_div5_u32(idx);
    uint32_t lane = idx - byte_idx * 5u;
    size_t offset = (size_t)ZC_SQR_HEADER_BYTES +
                    (size_t)slice_id * (size_t)pkt->slice_bytes +
                    (size_t)byte_idx;
    return g_zc_sqr_tables.lut[pkt->bytes[offset]][lane];
}

/*
 * Hot-path 3D field query at (x, y, z) in [0, N)^3.
 * Zero malloc, zero float, zero branches, zero hardware division.
 * Returns additive triplane fusion: XY(x,y) + XZ(x,z) + YZ(y,z) in [-3, +3].
 */
static inline int32_t zc_sqr_query(const zc_sqr_packet_t *pkt,
                                   uint32_t x, uint32_t y, uint32_t z) {
    const uint32_t n = (uint32_t)pkt->n;
    const uint32_t sb = (uint32_t)pkt->slice_bytes;
    const uint8_t *base = &pkt->bytes[ZC_SQR_HEADER_BYTES];
    const uint8_t *s_xy = base;
    const uint8_t *s_xz = base + sb;
    const uint8_t *s_yz = base + (sb << 1u);

    const uint32_t idx_xy = y * n + x;
    const uint32_t idx_xz = z * n + x;
    const uint32_t idx_yz = z * n + y;

    const uint32_t b_xy = zc_sqr_div5_u32(idx_xy);
    const uint32_t b_xz = zc_sqr_div5_u32(idx_xz);
    const uint32_t b_yz = zc_sqr_div5_u32(idx_yz);

    const uint32_t l_xy = idx_xy - b_xy * 5u;
    const uint32_t l_xz = idx_xz - b_xz * 5u;
    const uint32_t l_yz = idx_yz - b_yz * 5u;

    const int32_t t_xy = (int32_t)g_zc_sqr_tables.lut[s_xy[b_xy]][l_xy];
    const int32_t t_xz = (int32_t)g_zc_sqr_tables.lut[s_xz[b_xz]][l_xz];
    const int32_t t_yz = (int32_t)g_zc_sqr_tables.lut[s_yz[b_yz]][l_yz];

    return t_xy + t_xz + t_yz;
}

#ifdef __cplusplus
}
#endif

#endif /* ZC_SLICE_QR_H */
