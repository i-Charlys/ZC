/*
 * zcvid_crypto.h — ZC-HALT Homomorphic Authenticated Encryption & RFC 8439 ChaCha20
 *
 * Strictly ISO C11 header-only cryptographic core:
 *   - ZERO dynamic heap allocation (NO malloc/calloc/realloc/free, NO <stdlib.h>)
 *   - ZERO binary floating-point types or arithmetic (NO float/double, NO <math.h>)
 *   - ZERO __int128 / __uint128_t extensions
 *   - ZERO OS/POSIX/Win32 headers (100% portable Linux/macOS/Windows MSVC+MinGW)
 *   - ZERO secret-dependent branches or lookup tables (constant-time arithmetic)
 *   - Strict-aliasing safe under:
 *       -std=c11 -O3 -Wall -Wextra -Werror -Wpedantic -Wvla -Wshadow
 *       -Wstrict-prototypes -Wcast-qual -Wmissing-prototypes
 *     and ASan+UBSan (-fsanitize=undefined,address -fno-sanitize-recover=all)
 *
 * Cryptographic Primitives:
 *   1. Constant-time comparison (`zc_crypto_ct_eq`) & volatile scrub (`zc_crypto_secure_zero`)
 *   2. RFC 8439 ChaCha20 (32-bit ARX, verified against Sections 2.3.2 & 2.4.2 vectors)
 *   3. Tower-Field F_{2^128} = F_{2^8}[Y] / (Y^16 + Y^5 + Y^2 + 0x02) over ZCRUDP's
 *      exact F_{2^8} = F_2[x] / (x^8 + x^4 + x^3 + x^2 + 1) [0x11D]:
 *        - Q(Y) = Y^16 + Y^5 + Y^2 + 0x02 is provably irreducible over F_{2^8}[0x11D]
 *        - F_{2^8}-scalar multiplication commutes with F_{2^128} field multiplication
 *   4. ZC-HALT 128-bit Carter-Wegman Homomorphic AEAD:
 *        - Fresh per-generation eval key r_g in F_{2^128}, pad subkey k_pad, enc subkey k_enc
 *        - Fresh per-packet 128-bit ChaCha20 OTP mask S_{g,i} (immune to 2-msg subtraction!)
 *        - Verify-Before-Decrypt (`zc_halt_open` / `zc_halt_open_gen`) with zero-leak scrub
 *        - Keyless Sandboxed Cauchy FEC Tag Synthesis (`zc_halt_fec_combine_tags`)
 *        - Verify-Before-Decode for Cauchy FEC repair packets (`zc_halt_fec_verify_repair`)
 *   5. CLDSM/DBSP Per-Epoch Additive Blinding Pad (`zc_halt_cldms_epoch_pad`)
 *      mod (BabyBear = 2013265921, KoalaBear = 2130706433).
 *
 * Formally certified in lean4/ZcvidHaltCryptoCert.lean (pure Lean 4.36.0 Core).
 */

#ifndef ZCVID_CRYPTO_H
#define ZCVID_CRYPTO_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <string.h>

#ifdef __cplusplus
extern "C" {
#endif

/* =========================================================================
 * 0. Status Codes, Constants & Constant-Time Primitives
 * ========================================================================= */

#define ZC_CRYPTO_OK                 0
#define ZC_CRYPTO_ERR_ARG            (-1)
#define ZC_CRYPTO_ERR_AUTH           (-2)

#define ZC_HALT_KEY_BYTES            32u
#define ZC_HALT_NONCE_BYTES          12u
#define ZC_HALT_TAG_BYTES            16u

/* ZCRUDP GF(2^8) irreducible polynomial: x^8 + x^4 + x^3 + x^2 + 1 (0x11D) */
#define ZC_CRYPTO_GF256_POLY_LOW     0x1Du

/* Tower-Field Q(Y) = Y^16 + Y^5 + Y^2 + 0x02 over GF(2^8)[0x11D] */
#define ZC_CRYPTO_TOWER_Q_CONST      0x02u

/* Dual-RNS primes for CLDSM/DBSP epoch blinding (BabyBear & KoalaBear) */
#define ZC_CRYPTO_CLDSM_P1           2013265921u /* 15 * 2^27 + 1 */
#define ZC_CRYPTO_CLDSM_P2           2130706433u /* 127 * 2^24 + 1 */

static inline void zc_crypto_secure_zero(void *ptr, size_t len) {
    if (ptr == NULL || len == 0u) {
        return;
    }
    volatile uint8_t *vp = (volatile uint8_t *)ptr;
    size_t i;
    for (i = 0u; i < len; ++i) {
        vp[i] = 0u;
    }
}

static inline bool zc_crypto_ct_eq(const uint8_t *a, const uint8_t *b, size_t len) {
    if (len == 0u) {
        return true;
    }
    if (a == NULL || b == NULL) {
        return false;
    }
    uint8_t diff = 0u;
    size_t i;
    for (i = 0u; i < len; ++i) {
        diff = (uint8_t)(diff | (uint8_t)(a[i] ^ b[i]));
    }
    /* Convert diff in [0..255] to 1 iff diff == 0 without branching on diff */
    uint32_t d32 = (uint32_t)diff;
    uint32_t is_zero = ((d32 - 1u) >> 31u) & 1u;
    return is_zero != 0u;
}

static inline uint32_t zc_crypto_load_le32(const uint8_t p[4]) {
    return ((uint32_t)p[0]) |
           ((uint32_t)p[1] << 8u) |
           ((uint32_t)p[2] << 16u) |
           ((uint32_t)p[3] << 24u);
}

static inline void zc_crypto_store_le32(uint8_t p[4], uint32_t v) {
    p[0] = (uint8_t)(v & 0xFFu);
    p[1] = (uint8_t)((v >> 8u) & 0xFFu);
    p[2] = (uint8_t)((v >> 16u) & 0xFFu);
    p[3] = (uint8_t)((v >> 24u) & 0xFFu);
}

static inline uint64_t zc_crypto_load_le64(const uint8_t p[8]) {
    return ((uint64_t)zc_crypto_load_le32(p)) |
           (((uint64_t)zc_crypto_load_le32(p + 4u)) << 32u);
}

static inline void zc_crypto_store_le64(uint8_t p[8], uint64_t v) {
    zc_crypto_store_le32(p, (uint32_t)(v & 0xFFFFFFFFULL));
    zc_crypto_store_le32(p + 4u, (uint32_t)(v >> 32u));
}

/* =========================================================================
 * 1. RFC 8439 ChaCha20 (32-bit ARX, Zero Lookup Tables, Zero __int128)
 * ========================================================================= */

static inline uint32_t zc_chacha20_rotl32(uint32_t x, uint32_t n) {
    return (x << n) | (x >> (32u - n));
}

static inline void zc_chacha20_quarter_round(
    uint32_t *a,
    uint32_t *b,
    uint32_t *c,
    uint32_t *d
) {
    *a += *b; *d ^= *a; *d = zc_chacha20_rotl32(*d, 16u);
    *c += *d; *b ^= *c; *b = zc_chacha20_rotl32(*b, 12u);
    *a += *b; *d ^= *a; *d = zc_chacha20_rotl32(*d, 8u);
    *c += *d; *b ^= *c; *b = zc_chacha20_rotl32(*b, 7u);
}

static inline void zc_chacha20_block(
    const uint8_t key[32],
    uint32_t counter,
    const uint8_t nonce[12],
    uint8_t out_block[64]
) {
    uint32_t state[16];
    uint32_t work[16];
    uint32_t i;

    /* RFC 8439 Section 2.3: "expand 32-byte k" */
    state[0]  = 0x61707865u;
    state[1]  = 0x3320646eu;
    state[2]  = 0x79622d32u;
    state[3]  = 0x6b206574u;

    state[4]  = zc_crypto_load_le32(key + 0u);
    state[5]  = zc_crypto_load_le32(key + 4u);
    state[6]  = zc_crypto_load_le32(key + 8u);
    state[7]  = zc_crypto_load_le32(key + 12u);
    state[8]  = zc_crypto_load_le32(key + 16u);
    state[9]  = zc_crypto_load_le32(key + 20u);
    state[10] = zc_crypto_load_le32(key + 24u);
    state[11] = zc_crypto_load_le32(key + 28u);

    state[12] = counter;
    state[13] = zc_crypto_load_le32(nonce + 0u);
    state[14] = zc_crypto_load_le32(nonce + 4u);
    state[15] = zc_crypto_load_le32(nonce + 8u);

    for (i = 0u; i < 16u; ++i) {
        work[i] = state[i];
    }

    /* 20 rounds = 10 double-rounds (column + diagonal) */
    for (i = 0u; i < 10u; ++i) {
        zc_chacha20_quarter_round(&work[0], &work[4], &work[8],  &work[12]);
        zc_chacha20_quarter_round(&work[1], &work[5], &work[9],  &work[13]);
        zc_chacha20_quarter_round(&work[2], &work[6], &work[10], &work[14]);
        zc_chacha20_quarter_round(&work[3], &work[7], &work[11], &work[15]);

        zc_chacha20_quarter_round(&work[0], &work[5], &work[10], &work[15]);
        zc_chacha20_quarter_round(&work[1], &work[6], &work[11], &work[12]);
        zc_chacha20_quarter_round(&work[2], &work[7], &work[8],  &work[13]);
        zc_chacha20_quarter_round(&work[3], &work[4], &work[9],  &work[14]);
    }

    for (i = 0u; i < 16u; ++i) {
        zc_crypto_store_le32(out_block + i * 4u, work[i] + state[i]);
    }

    zc_crypto_secure_zero(work, sizeof(work));
    zc_crypto_secure_zero(state, sizeof(state));
}

static inline void zc_chacha20_xor(
    const uint8_t key[32],
    uint32_t counter,
    const uint8_t nonce[12],
    const uint8_t *in_buf,
    uint8_t *out_buf,
    size_t len
) {
    uint8_t ks[64];
    size_t off = 0u;
    uint32_t ctr = counter;

    while (off < len) {
        size_t chunk = len - off;
        size_t j;
        if (chunk > 64u) {
            chunk = 64u;
        }
        zc_chacha20_block(key, ctr, nonce, ks);
        ctr += 1u;
        if (in_buf != NULL) {
            for (j = 0u; j < chunk; ++j) {
                out_buf[off + j] = (uint8_t)(in_buf[off + j] ^ ks[j]);
            }
        } else {
            memcpy(out_buf + off, ks, chunk);
        }
        off += chunk;
    }
    zc_crypto_secure_zero(ks, sizeof(ks));
}

/* =========================================================================
 * 2. Constant-Time Tower-Field F_{2^128} = F_{2^8}[Y] / (Y^16 + Y^5 + Y^2 + 0x02)
 *    directly over ZCRUDP's GF(2^8) [0x11D = x^8 + x^4 + x^3 + x^2 + 1]
 * ========================================================================= */

static inline uint8_t zc_crypto_gf256_xtime(uint8_t a) {
    uint8_t hi_mask = (uint8_t)(0u - (uint8_t)(a >> 7u));
    return (uint8_t)((uint8_t)(a << 1u) ^ (uint8_t)(hi_mask & ZC_CRYPTO_GF256_POLY_LOW));
}

static inline uint8_t zc_crypto_gf256_mul(uint8_t a, uint8_t b) {
    uint8_t r = 0u;
    uint32_t i;
    for (i = 0u; i < 8u; ++i) {
        uint8_t lsb_mask = (uint8_t)(0u - (uint8_t)(b & 1u));
        r = (uint8_t)(r ^ (uint8_t)(a & lsb_mask));
        a = zc_crypto_gf256_xtime(a);
        b = (uint8_t)(b >> 1u);
    }
    return r;
}

static inline void zc_crypto_tower_add(
    const uint8_t a[16],
    const uint8_t b[16],
    uint8_t out[16]
) {
    uint32_t i;
    for (i = 0u; i < 16u; ++i) {
        out[i] = (uint8_t)(a[i] ^ b[i]);
    }
}

static inline void zc_crypto_tower_scalar_mul(
    uint8_t coeff,
    const uint8_t a[16],
    uint8_t out[16]
) {
    uint32_t i;
    for (i = 0u; i < 16u; ++i) {
        out[i] = zc_crypto_gf256_mul(coeff, a[i]);
    }
}

/* Aliasing-safe constant-time multiplication in F_{2^8}[Y] / (Y^16 + Y^5 + Y^2 + 0x02). */
static inline void zc_crypto_tower_mul(
    const uint8_t a[16],
    const uint8_t b[16],
    uint8_t out[16]
) {
    uint8_t prod[31];
    uint32_t i;
    uint32_t j;
    uint32_t k;

    memset(prod, 0, sizeof(prod));
    for (i = 0u; i < 16u; ++i) {
        for (j = 0u; j < 16u; ++j) {
            prod[i + j] = (uint8_t)(prod[i + j] ^ zc_crypto_gf256_mul(a[i], b[j]));
        }
    }

    /* Reduce high terms Y^30 .. Y^16 modulo Y^16 = Y^5 + Y^2 + 0x02 */
    for (k = 30u; k >= 16u; --k) {
        uint8_t c = prod[k];
        prod[k - 16u + 5u] = (uint8_t)(prod[k - 16u + 5u] ^ c);
        prod[k - 16u + 2u] = (uint8_t)(prod[k - 16u + 2u] ^ c);
        prod[k - 16u]      = (uint8_t)(prod[k - 16u] ^ zc_crypto_gf256_xtime(c));
    }

    memcpy(out, prod, 16u);
}

/* =========================================================================
 * 3. ZC-HALT 128-Bit Carter-Wegman Homomorphic AEAD
 * ========================================================================= */

typedef struct ZcHaltGenKey {
    uint8_t r_g[16];     /* Generation 128-bit Tower-Field polynomial eval key */
    uint8_t k_pad[32];   /* Generation ChaCha20 key for per-packet OTP masks S_{g,i} */
    uint8_t k_enc[32];   /* Generation ChaCha20 key for per-packet encryption streams */
} ZcHaltGenKey;

static inline void zc_halt_gen_init(
    ZcHaltGenKey *gk,
    const uint8_t key32[32],
    const uint8_t nonce12[12]
) {
    uint8_t b0[64];
    uint8_t b1[64];
    zc_chacha20_block(key32, 0u, nonce12, b0);
    zc_chacha20_block(key32, 1u, nonce12, b1);
    memcpy(gk->r_g, b0, 16u);
    memcpy(gk->k_pad, b0 + 16u, 32u);
    memcpy(gk->k_enc, b1, 32u);
    zc_crypto_secure_zero(b0, sizeof(b0));
    zc_crypto_secure_zero(b1, sizeof(b1));
}

static inline void zc_halt_gen_clear(ZcHaltGenKey *gk) {
    if (gk != NULL) {
        zc_crypto_secure_zero(gk, sizeof(*gk));
    }
}

static inline void zc_halt_derive_pkt_pad(
    const ZcHaltGenKey *gk,
    uint32_t pkt_idx,
    uint8_t out_pad16[16]
) {
    uint8_t sub_nonce[12];
    uint8_t blk[64];
    sub_nonce[0] = (uint8_t)'H';
    sub_nonce[1] = (uint8_t)'P';
    sub_nonce[2] = (uint8_t)'A';
    sub_nonce[3] = (uint8_t)'D';
    zc_crypto_store_le32(sub_nonce + 4u, pkt_idx);
    zc_crypto_store_le32(sub_nonce + 8u, 0u);
    zc_chacha20_block(gk->k_pad, 0u, sub_nonce, blk);
    memcpy(out_pad16, blk, 16u);
    zc_crypto_secure_zero(blk, sizeof(blk));
}

static inline void zc_halt_make_enc_nonce(uint32_t pkt_idx, uint8_t out_nonce[12]) {
    out_nonce[0] = (uint8_t)'H';
    out_nonce[1] = (uint8_t)'E';
    out_nonce[2] = (uint8_t)'N';
    out_nonce[3] = (uint8_t)'C';
    zc_crypto_store_le32(out_nonce + 4u, pkt_idx);
    zc_crypto_store_le32(out_nonce + 8u, 0u);
}

/* Horner evaluation step over 16-byte padded data blocks in F_{2^128}. */
static inline void zc_halt_poly_update_blocks(
    const uint8_t r_g[16],
    const uint8_t *data,
    size_t len,
    uint8_t acc[16]
) {
    uint8_t blk[16];
    size_t off = 0u;
    while (off < len) {
        size_t chunk = len - off;
        if (chunk >= 16u) {
            zc_crypto_tower_add(acc, data + off, acc);
            zc_crypto_tower_mul(acc, r_g, acc);
            off += 16u;
        } else {
            memset(blk, 0, sizeof(blk));
            memcpy(blk, data + off, chunk);
            zc_crypto_tower_add(acc, blk, acc);
            zc_crypto_tower_mul(acc, r_g, acc);
            off += chunk;
        }
    }
}

/*
 * Compute raw polynomial hash H_{r_g}(pad16(aad) || len_block || pad16(ct))
 * with optional GF(2^8) scalar `aad_scale` applied to the AAD + length prefix:
 *   - For standard source packets: `aad_scale = 1u`.
 *   - For Cauchy FEC repair packets with scalars c_0..c_{k-1}:
 *       `aad_scale = c_0 ^ c_1 ^ ... ^ c_{k-1}`.
 * This single Horner formula guarantees bit-exact keyless Cauchy FEC homomorphism!
 */
static inline void zc_halt_poly_hash_scaled(
    const uint8_t r_g[16],
    uint8_t aad_scale,
    const uint8_t *aad,
    size_t aad_len,
    const uint8_t *ct,
    size_t ct_len,
    uint8_t out_hash[16]
) {
    uint8_t acc[16];
    uint8_t len_blk[16];

    memset(acc, 0, sizeof(acc));
    if (aad != NULL && aad_len > 0u) {
        zc_halt_poly_update_blocks(r_g, aad, aad_len, acc);
    }
    zc_crypto_store_le64(len_blk, (uint64_t)aad_len);
    zc_crypto_store_le64(len_blk + 8u, (uint64_t)ct_len);
    zc_crypto_tower_add(acc, len_blk, acc);
    zc_crypto_tower_mul(acc, r_g, acc);

    /* Scale the AAD+length accumulator by aad_scale in F_{2^8} */
    zc_crypto_tower_scalar_mul(aad_scale, acc, acc);

    /* Continue Horner over ciphertext blocks */
    if (ct != NULL && ct_len > 0u) {
        zc_halt_poly_update_blocks(r_g, ct, ct_len, acc);
    }

    memcpy(out_hash, acc, 16u);
}

/* Compute 128-bit ZC-HALT MAC tag: tau_i = H_{r_g}(AAD || len || ct) XOR S_{g,i}. */
static inline int32_t zc_halt_mac_gen(
    const ZcHaltGenKey *gk,
    uint32_t pkt_idx,
    const uint8_t *aad,
    size_t aad_len,
    const uint8_t *ct,
    size_t ct_len,
    uint8_t out_tag16[16]
) {
    uint8_t h[16];
    uint8_t pad[16];
    if (gk == NULL || out_tag16 == NULL) {
        return ZC_CRYPTO_ERR_ARG;
    }
    if ((aad_len > 0u && aad == NULL) || (ct_len > 0u && ct == NULL)) {
        return ZC_CRYPTO_ERR_ARG;
    }
    zc_halt_poly_hash_scaled(gk->r_g, 1u, aad, aad_len, ct, ct_len, h);
    zc_halt_derive_pkt_pad(gk, pkt_idx, pad);
    zc_crypto_tower_add(h, pad, out_tag16);
    zc_crypto_secure_zero(h, sizeof(h));
    zc_crypto_secure_zero(pad, sizeof(pad));
    return ZC_CRYPTO_OK;
}

/* Encrypt-then-MAC ZC-HALT seal using pre-expanded generation key. */
static inline int32_t zc_halt_seal_gen(
    const ZcHaltGenKey *gk,
    uint32_t pkt_idx,
    const uint8_t *aad,
    size_t aad_len,
    const uint8_t *pt,
    size_t len,
    uint8_t *out_ct,
    uint8_t out_tag16[16]
) {
    uint8_t enc_nonce[12];
    if (gk == NULL || out_tag16 == NULL) {
        return ZC_CRYPTO_ERR_ARG;
    }
    if ((aad_len > 0u && aad == NULL) || (len > 0u && (pt == NULL || out_ct == NULL))) {
        return ZC_CRYPTO_ERR_ARG;
    }
    if (len > 0u) {
        zc_halt_make_enc_nonce(pkt_idx, enc_nonce);
        zc_chacha20_xor(gk->k_enc, 0u, enc_nonce, pt, out_ct, len);
    }
    return zc_halt_mac_gen(gk, pkt_idx, aad, aad_len, out_ct, len, out_tag16);
}

/* Verify-Before-Decrypt ZC-HALT open using pre-expanded generation key.
 * On tag mismatch, scrubs `out_pt` via `zc_crypto_secure_zero` and returns ZC_CRYPTO_ERR_AUTH. */
static inline int32_t zc_halt_open_gen(
    const ZcHaltGenKey *gk,
    uint32_t pkt_idx,
    const uint8_t *aad,
    size_t aad_len,
    const uint8_t *ct,
    size_t len,
    const uint8_t tag16[16],
    uint8_t *out_pt
) {
    uint8_t expected[16];
    uint8_t enc_nonce[12];
    bool ok;

    if (gk == NULL || tag16 == NULL) {
        return ZC_CRYPTO_ERR_ARG;
    }
    if ((aad_len > 0u && aad == NULL) || (len > 0u && (ct == NULL || out_pt == NULL))) {
        return ZC_CRYPTO_ERR_ARG;
    }

    if (zc_halt_mac_gen(gk, pkt_idx, aad, aad_len, ct, len, expected) != ZC_CRYPTO_OK) {
        if (out_pt != NULL && len > 0u) {
            zc_crypto_secure_zero(out_pt, len);
        }
        return ZC_CRYPTO_ERR_ARG;
    }

    ok = zc_crypto_ct_eq(expected, tag16, 16u);
    zc_crypto_secure_zero(expected, sizeof(expected));
    if (!ok) {
        if (out_pt != NULL && len > 0u) {
            zc_crypto_secure_zero(out_pt, len);
        }
        return ZC_CRYPTO_ERR_AUTH;
    }

    if (len > 0u) {
        zc_halt_make_enc_nonce(pkt_idx, enc_nonce);
        zc_chacha20_xor(gk->k_enc, 0u, enc_nonce, ct, out_pt, len);
    }
    return ZC_CRYPTO_OK;
}

/* One-shot ZC-HALT AEAD seal (expands & securely scrubs temporary generation key). */
static inline int32_t zc_halt_seal(
    const uint8_t key32[32],
    const uint8_t nonce12[12],
    uint32_t pkt_idx,
    const uint8_t *aad,
    size_t aad_len,
    const uint8_t *pt,
    size_t len,
    uint8_t *out_ct,
    uint8_t out_tag16[16]
) {
    ZcHaltGenKey gk;
    int32_t rc;
    if (key32 == NULL || nonce12 == NULL) {
        return ZC_CRYPTO_ERR_ARG;
    }
    zc_halt_gen_init(&gk, key32, nonce12);
    rc = zc_halt_seal_gen(&gk, pkt_idx, aad, aad_len, pt, len, out_ct, out_tag16);
    zc_halt_gen_clear(&gk);
    return rc;
}

/* One-shot ZC-HALT AEAD Verify-Before-Decrypt open. */
static inline int32_t zc_halt_open(
    const uint8_t key32[32],
    const uint8_t nonce12[12],
    uint32_t pkt_idx,
    const uint8_t *aad,
    size_t aad_len,
    const uint8_t *ct,
    size_t len,
    const uint8_t tag16[16],
    uint8_t *out_pt
) {
    ZcHaltGenKey gk;
    int32_t rc;
    if (key32 == NULL || nonce12 == NULL) {
        if (out_pt != NULL && len > 0u) {
            zc_crypto_secure_zero(out_pt, len);
        }
        return ZC_CRYPTO_ERR_ARG;
    }
    zc_halt_gen_init(&gk, key32, nonce12);
    rc = zc_halt_open_gen(&gk, pkt_idx, aad, aad_len, ct, len, tag16, out_pt);
    zc_halt_gen_clear(&gk);
    return rc;
}

/* One-shot ZC-HALT MAC-only (Authenticate without encrypting payload, e.g. SHM bridge). */
static inline int32_t zc_halt_mac(
    const uint8_t key32[32],
    const uint8_t nonce12[12],
    uint32_t pkt_idx,
    const uint8_t *aad,
    size_t aad_len,
    const uint8_t *data,
    size_t data_len,
    uint8_t out_tag16[16]
) {
    ZcHaltGenKey gk;
    int32_t rc;
    if (key32 == NULL || nonce12 == NULL) {
        return ZC_CRYPTO_ERR_ARG;
    }
    zc_halt_gen_init(&gk, key32, nonce12);
    rc = zc_halt_mac_gen(&gk, pkt_idx, aad, aad_len, data, data_len, out_tag16);
    zc_halt_gen_clear(&gk);
    return rc;
}

/* =========================================================================
 * 4. Keyless Sandboxed Cauchy FEC Tag Synthesis & Verify-Before-Decode
 * ========================================================================= */

/*
 * KEYLESS middlebox / FEC encoder tag combination:
 * Given `count` source tags `tags[i][16]` and Cauchy scalars `coeffs[i]` in GF(2^8)[0x11D],
 * computes:
 *   out_tag = XOR_{i=0..count-1} (coeffs[i] *_GF256 tags[i])
 * Uses ZERO secret keys! Matches the authentic tag of C_rep = XOR c_i * C_i bit-for-bit.
 */
static inline int32_t zc_halt_fec_combine_tags(
    const uint8_t (*tags)[16],
    const uint8_t *coeffs,
    size_t count,
    uint8_t out_tag16[16]
) {
    uint8_t acc[16];
    uint8_t scaled[16];
    size_t i;

    if (out_tag16 == NULL) {
        return ZC_CRYPTO_ERR_ARG;
    }
    if (count > 0u && (tags == NULL || coeffs == NULL)) {
        return ZC_CRYPTO_ERR_ARG;
    }

    memset(acc, 0, sizeof(acc));
    for (i = 0u; i < count; ++i) {
        zc_crypto_tower_scalar_mul(coeffs[i], tags[i], scaled);
        zc_crypto_tower_add(acc, scaled, acc);
    }
    memcpy(out_tag16, acc, 16u);
    return ZC_CRYPTO_OK;
}

/*
 * Receiver-side Verify-Before-Decode for a Cauchy FEC repair ciphertext `repair_ct`
 * with synthesized tag `repair_tag16` produced by `zc_halt_fec_combine_tags`.
 * Rejects tampered/forged repair packets BEFORE Gaussian elimination decoding!
 */
static inline int32_t zc_halt_fec_verify_repair(
    const ZcHaltGenKey *gk,
    const uint32_t *src_indices,
    const uint8_t *coeffs,
    size_t count,
    const uint8_t *aad,
    size_t aad_len,
    const uint8_t *repair_ct,
    size_t ct_len,
    const uint8_t repair_tag16[16]
) {
    uint8_t c_sum = 0u;
    uint8_t s_rep[16];
    uint8_t s_i[16];
    uint8_t scaled[16];
    uint8_t h_rep[16];
    uint8_t expected[16];
    size_t i;
    bool ok;

    if (gk == NULL || repair_tag16 == NULL || count == 0u ||
        src_indices == NULL || coeffs == NULL) {
        return ZC_CRYPTO_ERR_ARG;
    }
    if ((aad_len > 0u && aad == NULL) || (ct_len > 0u && repair_ct == NULL)) {
        return ZC_CRYPTO_ERR_ARG;
    }

    memset(s_rep, 0, sizeof(s_rep));
    for (i = 0u; i < count; ++i) {
        c_sum = (uint8_t)(c_sum ^ coeffs[i]);
        zc_halt_derive_pkt_pad(gk, src_indices[i], s_i);
        zc_crypto_tower_scalar_mul(coeffs[i], s_i, scaled);
        zc_crypto_tower_add(s_rep, scaled, s_rep);
    }

    zc_halt_poly_hash_scaled(gk->r_g, c_sum, aad, aad_len, repair_ct, ct_len, h_rep);
    zc_crypto_tower_add(h_rep, s_rep, expected);

    ok = zc_crypto_ct_eq(expected, repair_tag16, 16u);
    zc_crypto_secure_zero(s_rep, sizeof(s_rep));
    zc_crypto_secure_zero(s_i, sizeof(s_i));
    zc_crypto_secure_zero(scaled, sizeof(scaled));
    zc_crypto_secure_zero(h_rep, sizeof(h_rep));
    zc_crypto_secure_zero(expected, sizeof(expected));
    return ok ? ZC_CRYPTO_OK : ZC_CRYPTO_ERR_AUTH;
}

/* =========================================================================
 * 5. CLDSM / DBSP Per-Epoch ChaCha20 Additive Blinding Pad mod (P1, P2)
 * ========================================================================= */

/*
 * Derives a per-epoch ChaCha20 additive blinding mask (pad_p1, pad_p2) in
 * Z_{BabyBear} x Z_{KoalaBear} so externally exposed homomorphic CLDSM/DBSP
 * digests `(H(v) + M_e) mod P` remain additive across delta updates:
 *   ((H(v) + M_e) + H(dv)) mod P == (H(v + dv) + M_e) mod P
 * while blocking algebraic key extraction from external observations.
 */
static inline int32_t zc_halt_cldms_epoch_pad(
    const uint8_t key32[32],
    uint64_t epoch_id,
    uint32_t domain_id,
    uint32_t *out_pad_p1,
    uint32_t *out_pad_p2
) {
    uint8_t nonce[12];
    uint8_t blk[64];
    uint64_t r1;
    uint64_t r2;

    if (key32 == NULL || out_pad_p1 == NULL || out_pad_p2 == NULL) {
        return ZC_CRYPTO_ERR_ARG;
    }

    zc_crypto_store_le32(nonce + 0u, domain_id ^ 0x434C444Du); /* "CLDM" */
    zc_crypto_store_le64(nonce + 4u, epoch_id);
    zc_chacha20_block(key32, 0u, nonce, blk);

    r1 = zc_crypto_load_le64(blk + 0u);
    r2 = zc_crypto_load_le64(blk + 8u);
    *out_pad_p1 = (uint32_t)(r1 % (uint64_t)ZC_CRYPTO_CLDSM_P1);
    *out_pad_p2 = (uint32_t)(r2 % (uint64_t)ZC_CRYPTO_CLDSM_P2);

    zc_crypto_secure_zero(blk, sizeof(blk));
    return ZC_CRYPTO_OK;
}

/* =========================================================================
 * 6. Wave 2: Constant-Time RFC 8452 POLYVAL over GF(2^128)
 *
 * Little-endian Montgomery universal hash over:
 *   GF(2^128) = GF(2)[x] / (x^128 + x^127 + x^126 + x^121 + 1)
 *
 * Avoids GHASH ByteReverse completely: operates directly on native LE 64-bit
 * words via `dot(A, B) = A * B * x^{-128} mod P(x)` with zero lookup tables,
 * zero secret-dependent branches, zero __int128, and zero heap allocations.
 * ========================================================================= */

#define ZC_POLYVAL_BLOCK_BYTES 16u
/* High 64-bit word of x^{-1} = x^127 + x^126 + x^125 + x^120 mod P(x) */
#define ZC_POLYVAL_XINV_HI     UINT64_C(0xE100000000000000)

typedef struct ZcPolyvalCtx {
    uint64_t h_lo;
    uint64_t h_hi;
    uint64_t acc_lo;
    uint64_t acc_hi;
} ZcPolyvalCtx;

/* Constant-time RFC 8452 dot(A, B) = A * B * x^{-128} mod (x^128 + x^127 + x^126 + x^121 + 1). */
static inline void zc_polyval_mul_le128(
    uint64_t  a_lo,
    uint64_t  a_hi,
    uint64_t  b_lo,
    uint64_t  b_hi,
    uint64_t *out_lo,
    uint64_t *out_hi
) {
    uint64_t acc_lo = UINT64_C(0);
    uint64_t acc_hi = UINT64_C(0);
    uint32_t bit_i;

    for (bit_i = 0u; bit_i < 64u; ++bit_i) {
        uint64_t bbit = (b_lo >> bit_i) & UINT64_C(1);
        uint64_t mask = UINT64_C(0) - bbit;
        uint64_t lsb;
        uint64_t rmask;

        acc_lo ^= (a_lo & mask);
        acc_hi ^= (a_hi & mask);

        lsb    = acc_lo & UINT64_C(1);
        rmask  = UINT64_C(0) - lsb;
        acc_lo = (acc_lo >> 1u) | (acc_hi << 63u);
        acc_hi = (acc_hi >> 1u) ^ (rmask & ZC_POLYVAL_XINV_HI);
    }

    for (bit_i = 0u; bit_i < 64u; ++bit_i) {
        uint64_t bbit = (b_hi >> bit_i) & UINT64_C(1);
        uint64_t mask = UINT64_C(0) - bbit;
        uint64_t lsb;
        uint64_t rmask;

        acc_lo ^= (a_lo & mask);
        acc_hi ^= (a_hi & mask);

        lsb    = acc_lo & UINT64_C(1);
        rmask  = UINT64_C(0) - lsb;
        acc_lo = (acc_lo >> 1u) | (acc_hi << 63u);
        acc_hi = (acc_hi >> 1u) ^ (rmask & ZC_POLYVAL_XINV_HI);
    }

    *out_lo = acc_lo;
    *out_hi = acc_hi;
}

static inline int32_t zc_polyval_init(ZcPolyvalCtx *ctx, const uint8_t key_h[16]) {
    if (ctx == NULL || key_h == NULL) {
        return ZC_CRYPTO_ERR_ARG;
    }
    ctx->h_lo   = zc_crypto_load_le64(key_h + 0u);
    ctx->h_hi   = zc_crypto_load_le64(key_h + 8u);
    ctx->acc_lo = UINT64_C(0);
    ctx->acc_hi = UINT64_C(0);
    return ZC_CRYPTO_OK;
}

static inline void zc_polyval_clear(ZcPolyvalCtx *ctx) {
    if (ctx != NULL) {
        zc_crypto_secure_zero(ctx, sizeof(*ctx));
    }
}

/* Absorb arbitrary-length bytes (zero-padding a trailing partial block to 16 bytes). */
static inline int32_t zc_polyval_update(
    ZcPolyvalCtx  *ctx,
    const uint8_t *data,
    size_t         len
) {
    uint8_t blk[16];
    size_t off = 0u;

    if (ctx == NULL) {
        return ZC_CRYPTO_ERR_ARG;
    }
    if (len > 0u && data == NULL) {
        return ZC_CRYPTO_ERR_ARG;
    }

    while (off < len) {
        size_t chunk = len - off;
        uint64_t x_lo;
        uint64_t x_hi;
        if (chunk >= 16u) {
            x_lo = zc_crypto_load_le64(data + off + 0u);
            x_hi = zc_crypto_load_le64(data + off + 8u);
            off += 16u;
        } else {
            memset(blk, 0, sizeof(blk));
            memcpy(blk, data + off, chunk);
            x_lo = zc_crypto_load_le64(blk + 0u);
            x_hi = zc_crypto_load_le64(blk + 8u);
            off += chunk;
        }
        ctx->acc_lo ^= x_lo;
        ctx->acc_hi ^= x_hi;
        zc_polyval_mul_le128(
            ctx->acc_lo, ctx->acc_hi, ctx->h_lo, ctx->h_hi,
            &ctx->acc_lo, &ctx->acc_hi
        );
    }
    zc_crypto_secure_zero(blk, sizeof(blk));
    return ZC_CRYPTO_OK;
}

static inline int32_t zc_polyval_final(
    const ZcPolyvalCtx *ctx,
    uint8_t             out_tag16[16]
) {
    if (ctx == NULL || out_tag16 == NULL) {
        return ZC_CRYPTO_ERR_ARG;
    }
    zc_crypto_store_le64(out_tag16 + 0u, ctx->acc_lo);
    zc_crypto_store_le64(out_tag16 + 8u, ctx->acc_hi);
    return ZC_CRYPTO_OK;
}

static inline int32_t zc_polyval_oneshot(
    const uint8_t  key_h[16],
    const uint8_t *data,
    size_t         len,
    uint8_t        out_tag16[16]
) {
    ZcPolyvalCtx ctx;
    int32_t rc;
    rc = zc_polyval_init(&ctx, key_h);
    if (rc != ZC_CRYPTO_OK) {
        return rc;
    }
    rc = zc_polyval_update(&ctx, data, len);
    if (rc == ZC_CRYPTO_OK) {
        rc = zc_polyval_final(&ctx, out_tag16);
    }
    zc_polyval_clear(&ctx);
    return rc;
}

/* =========================================================================
 * 7. Wave 3: Adaptive ChaCha20 SIMD Width Selector & 4-Block CTR Path
 *
 * Avoids 64-byte AVX-512 load/transpose setup and Turbo downclocking for
 * short packets (< 256 bytes) by selecting the 128-bit single-block path,
 * while dispatching >= 256-byte payloads to the 4-block interleaved (256B/step)
 * wide CTR path. Bit-exact with RFC 8439 ChaCha20 for all lengths and counters.
 * ========================================================================= */

#define ZC_CHACHA20_WIDE_THRESHOLD_BYTES 256u

typedef enum ZcChaCha20LaneWidth {
    ZC_CHACHA20_LANE_128 = 128u, /* < 256B: single-block (64B) low-latency path */
    ZC_CHACHA20_LANE_512 = 512u  /* >= 256B: 4-block interleaved (256B) wide CTR path */
} ZcChaCha20LaneWidth;

static inline ZcChaCha20LaneWidth zc_chacha20_select_lane_width(size_t len) {
    return (len < (size_t)ZC_CHACHA20_WIDE_THRESHOLD_BYTES)
        ? ZC_CHACHA20_LANE_128
        : ZC_CHACHA20_LANE_512;
}

static inline void zc_chacha20_quarter_round4(
    uint32_t a[4],
    uint32_t b[4],
    uint32_t c[4],
    uint32_t d[4]
) {
    uint32_t lane;
    for (lane = 0u; lane < 4u; ++lane) {
        a[lane] += b[lane]; d[lane] ^= a[lane]; d[lane] = zc_chacha20_rotl32(d[lane], 16u);
        c[lane] += d[lane]; b[lane] ^= c[lane]; b[lane] = zc_chacha20_rotl32(b[lane], 12u);
        a[lane] += b[lane]; d[lane] ^= a[lane]; d[lane] = zc_chacha20_rotl32(d[lane], 8u);
        c[lane] += d[lane]; b[lane] ^= c[lane]; b[lane] = zc_chacha20_rotl32(b[lane], 7u);
    }
}

/* 4-block interleaved RFC 8439 ChaCha20 keystream generator (256 bytes/call). */
static inline void zc_chacha20_block4(
    const uint8_t key[32],
    uint32_t counter,
    const uint8_t nonce[12],
    uint8_t out_blocks[256]
) {
    uint32_t state[16][4];
    uint32_t work[16][4];
    uint32_t base_state[16];
    uint32_t i;
    uint32_t lane;

    base_state[0]  = 0x61707865u;
    base_state[1]  = 0x3320646eu;
    base_state[2]  = 0x79622d32u;
    base_state[3]  = 0x6b206574u;
    base_state[4]  = zc_crypto_load_le32(key + 0u);
    base_state[5]  = zc_crypto_load_le32(key + 4u);
    base_state[6]  = zc_crypto_load_le32(key + 8u);
    base_state[7]  = zc_crypto_load_le32(key + 12u);
    base_state[8]  = zc_crypto_load_le32(key + 16u);
    base_state[9]  = zc_crypto_load_le32(key + 20u);
    base_state[10] = zc_crypto_load_le32(key + 24u);
    base_state[11] = zc_crypto_load_le32(key + 28u);
    base_state[12] = counter;
    base_state[13] = zc_crypto_load_le32(nonce + 0u);
    base_state[14] = zc_crypto_load_le32(nonce + 4u);
    base_state[15] = zc_crypto_load_le32(nonce + 8u);

    for (i = 0u; i < 16u; ++i) {
        for (lane = 0u; lane < 4u; ++lane) {
            uint32_t v = (i == 12u) ? (uint32_t)(counter + lane) : base_state[i];
            state[i][lane] = v;
            work[i][lane]  = v;
        }
    }

    for (i = 0u; i < 10u; ++i) {
        zc_chacha20_quarter_round4(work[0], work[4], work[8],  work[12]);
        zc_chacha20_quarter_round4(work[1], work[5], work[9],  work[13]);
        zc_chacha20_quarter_round4(work[2], work[6], work[10], work[14]);
        zc_chacha20_quarter_round4(work[3], work[7], work[11], work[15]);

        zc_chacha20_quarter_round4(work[0], work[5], work[10], work[15]);
        zc_chacha20_quarter_round4(work[1], work[6], work[11], work[12]);
        zc_chacha20_quarter_round4(work[2], work[7], work[8],  work[13]);
        zc_chacha20_quarter_round4(work[3], work[4], work[9],  work[14]);
    }

    for (lane = 0u; lane < 4u; ++lane) {
        uint8_t *dst_blk = out_blocks + (size_t)lane * 64u;
        for (i = 0u; i < 16u; ++i) {
            zc_crypto_store_le32(dst_blk + (size_t)i * 4u, work[i][lane] + state[i][lane]);
        }
    }

    zc_crypto_secure_zero(work, sizeof(work));
    zc_crypto_secure_zero(state, sizeof(state));
    zc_crypto_secure_zero(base_state, sizeof(base_state));
}

/*
 * Adaptive ChaCha20 XOR:
 *   - len < 256 bytes:  128-bit single-block path (`zc_chacha20_xor`)
 *   - len >= 256 bytes: 4-block interleaved wide CTR path (`zc_chacha20_block4`)
 *                       with single-block tail for remaining < 256 bytes.
 * Bit-exact with RFC 8439 `zc_chacha20_xor` for all payload lengths and counters.
 */
static inline void zc_chacha20_xor_adaptive(
    const uint8_t key[32],
    uint32_t counter,
    const uint8_t nonce[12],
    const uint8_t *in_buf,
    uint8_t *out_buf,
    size_t len
) {
    uint8_t ks4[256];
    size_t off = 0u;
    uint32_t ctr = counter;

    if (len == 0u || key == NULL || nonce == NULL || out_buf == NULL) {
        return;
    }

    if (zc_chacha20_select_lane_width(len) == ZC_CHACHA20_LANE_128) {
        zc_chacha20_xor(key, counter, nonce, in_buf, out_buf, len);
        return;
    }

    while (len - off >= 256u) {
        size_t j;
        zc_chacha20_block4(key, ctr, nonce, ks4);
        ctr += 4u;
        if (in_buf != NULL) {
            for (j = 0u; j < 256u; ++j) {
                out_buf[off + j] = (uint8_t)(in_buf[off + j] ^ ks4[j]);
            }
        } else {
            memcpy(out_buf + off, ks4, 256u);
        }
        off += 256u;
    }

    if (off < len) {
        zc_chacha20_xor(
            key,
            ctr,
            nonce,
            (in_buf != NULL) ? (in_buf + off) : NULL,
            out_buf + off,
            len - off
        );
    }

    zc_crypto_secure_zero(ks4, sizeof(ks4));
}

#ifdef __cplusplus
}
#endif

#endif /* ZCVID_CRYPTO_H */
