/*
 * 02_chacha20_wire.c
 *
 * Real-world C11 library benchmark:
 *   - RFC 8439 ChaCha20 stream cipher (chacha20_block + chacha20_xor)
 *   - Strict-aliasing-safe little-endian wire loads/stores (load_u32_le/store_u32_le)
 *   - Wrapping uint32_t ARX quarter-rounds with exact 32-bit rotations (16, 12, 8, 7)
 *
 * Verifies:
 *   - RFC 8439 Section 2.3.2 block vector (10f1e7e4...)
 *   - RFC 8439 Appendix A.1 #1 zero-key/zero-nonce block vector (76b8e0ad...)
 *   - RFC 8439 Section 2.4.2 encryption vector (6e2e359a...) + decryption round-trip
 *   - 64 KiB encryption/decryption round-trip + multi-pass stress test
 */

#include <stdint.h>
#include <stddef.h>
#include <stdio.h>

#define CHACHA_BLOCK_BYTES 64u
#define CHACHA_STRESS_LEN  65536u
#define CHACHA_STRESS_PASS 16u

static uint8_t g_plain[CHACHA_STRESS_LEN];
static uint8_t g_cipher[CHACHA_STRESS_LEN];
static uint8_t g_dec[CHACHA_STRESS_LEN];

static uint32_t load_u32_le(const uint8_t *p) {
    return ((uint32_t)p[0]) |
           ((uint32_t)p[1] << 8) |
           ((uint32_t)p[2] << 16) |
           ((uint32_t)p[3] << 24);
}

static void store_u32_le(uint8_t *p, uint32_t v) {
    p[0] = (uint8_t)(v & 0xFFu);
    p[1] = (uint8_t)((v >> 8) & 0xFFu);
    p[2] = (uint8_t)((v >> 16) & 0xFFu);
    p[3] = (uint8_t)((v >> 24) & 0xFFu);
}

static uint32_t rotl32(uint32_t x, uint32_t n) {
    return (x << n) | (x >> (32u - n));
}

static void chacha20_quarter_round(uint32_t *st, size_t a, size_t b, size_t c, size_t d) {
    st[a] += st[b]; st[d] ^= st[a]; st[d] = rotl32(st[d], 16u);
    st[c] += st[d]; st[b] ^= st[c]; st[b] = rotl32(st[b], 12u);
    st[a] += st[b]; st[d] ^= st[a]; st[d] = rotl32(st[d], 8u);
    st[c] += st[d]; st[b] ^= st[c]; st[b] = rotl32(st[b], 7u);
}

static void chacha20_block(
    const uint8_t *key,
    uint32_t counter,
    const uint8_t *nonce,
    uint8_t *out
) {
    uint32_t state[16];
    uint32_t work[16];

    /* "expand 32-byte k" in little-endian u32 words */
    state[0] = 0x61707865u;
    state[1] = 0x3320646Eu;
    state[2] = 0x79622D32u;
    state[3] = 0x6B206574u;

    for (size_t i = 0u; i < 8u; i++) {
        state[4u + i] = load_u32_le(key + (i * 4u));
    }
    state[12] = counter;
    state[13] = load_u32_le(nonce);
    state[14] = load_u32_le(nonce + 4u);
    state[15] = load_u32_le(nonce + 8u);

    for (size_t i = 0u; i < 16u; i++) {
        work[i] = state[i];
    }

    for (size_t r = 0u; r < 10u; r++) {
        /* Column rounds */
        chacha20_quarter_round(work, 0u, 4u, 8u, 12u);
        chacha20_quarter_round(work, 1u, 5u, 9u, 13u);
        chacha20_quarter_round(work, 2u, 6u, 10u, 14u);
        chacha20_quarter_round(work, 3u, 7u, 11u, 15u);
        /* Diagonal rounds */
        chacha20_quarter_round(work, 0u, 5u, 10u, 15u);
        chacha20_quarter_round(work, 1u, 6u, 11u, 12u);
        chacha20_quarter_round(work, 2u, 7u, 8u, 13u);
        chacha20_quarter_round(work, 3u, 4u, 9u, 14u);
    }

    for (size_t i = 0u; i < 16u; i++) {
        store_u32_le(out + (i * 4u), work[i] + state[i]);
    }
}

static void chacha20_xor(
    const uint8_t *key,
    uint32_t counter,
    const uint8_t *nonce,
    const uint8_t *in,
    uint8_t *out,
    size_t len
) {
    uint8_t keystream[CHACHA_BLOCK_BYTES];
    size_t offset = 0u;
    uint32_t ctr = counter;

    while (offset < len) {
        chacha20_block(key, ctr, nonce, keystream);
        ctr += 1u;
        size_t chunk = len - offset;
        if (chunk > (size_t)CHACHA_BLOCK_BYTES) {
            chunk = (size_t)CHACHA_BLOCK_BYTES;
        }
        for (size_t i = 0u; i < chunk; i++) {
            out[offset + i] = (uint8_t)(in[offset + i] ^ keystream[i]);
        }
        offset += chunk;
    }
}

static uint64_t fnv1a_64(const uint8_t *buf, size_t len) {
    uint64_t h = 0xCBF29CE484222325ULL;
    for (size_t i = 0u; i < len; i++) {
        h ^= (uint64_t)buf[i];
        h *= 0x00000100000001B3ULL;
    }
    return h;
}

static int bytes_equal(const uint8_t *a, const uint8_t *b, size_t len) {
    for (size_t i = 0u; i < len; i++) {
        if (a[i] != b[i]) {
            return 0;
        }
    }
    return 1;
}

static uint32_t load_u32_be(const uint8_t *p) {
    return ((uint32_t)p[0] << 24) |
           ((uint32_t)p[1] << 16) |
           ((uint32_t)p[2] << 8) |
           ((uint32_t)p[3]);
}

int main(void) {
    /* 1. RFC 8439 Section 2.3.2 test vector */
    uint8_t key232[32];
    for (size_t i = 0u; i < 32u; i++) {
        key232[i] = (uint8_t)i;
    }
    static const uint8_t nonce232[12] = {
        0x00u, 0x00u, 0x00u, 0x09u,
        0x00u, 0x00u, 0x00u, 0x4Au,
        0x00u, 0x00u, 0x00u, 0x00u
    };
    static const uint8_t exp232[64] = {
        0x10u, 0xF1u, 0xE7u, 0xE4u, 0xD1u, 0x3Bu, 0x59u, 0x15u,
        0x50u, 0x0Fu, 0xDDu, 0x1Fu, 0xA3u, 0x20u, 0x71u, 0xC4u,
        0xC7u, 0xD1u, 0xF4u, 0xC7u, 0x33u, 0xC0u, 0x68u, 0x03u,
        0x04u, 0x22u, 0xAAu, 0x9Au, 0xC3u, 0xD4u, 0x6Cu, 0x4Eu,
        0xD2u, 0x82u, 0x64u, 0x46u, 0x07u, 0x9Fu, 0xAAu, 0x09u,
        0x14u, 0xC2u, 0xD7u, 0x05u, 0xD9u, 0x8Bu, 0x02u, 0xA2u,
        0xB5u, 0x12u, 0x9Cu, 0xD1u, 0xDEu, 0x16u, 0x4Eu, 0xB9u,
        0xCBu, 0xD0u, 0x83u, 0xE8u, 0xA2u, 0x50u, 0x3Cu, 0x4Eu
    };
    uint8_t blk232[64];
    chacha20_block(key232, 1u, nonce232, blk232);
    if (!bytes_equal(blk232, exp232, 64u)) {
        printf("FAIL RFC 8439 2.3.2\n");
        return 1;
    }

    /* 2. RFC 8439 Appendix A.1 #1 (zero key, zero nonce, ctr=0 -> 0x76b8e0ad...) */
    uint8_t zero_key[32];
    uint8_t zero_nonce[12];
    for (size_t i = 0u; i < 32u; i++) {
        zero_key[i] = 0u;
    }
    for (size_t i = 0u; i < 12u; i++) {
        zero_nonce[i] = 0u;
    }
    static const uint8_t exp_a1_head[16] = {
        0x76u, 0xB8u, 0xE0u, 0xADu, 0xA0u, 0xF1u, 0x3Du, 0x90u,
        0x40u, 0x5Du, 0x6Au, 0xE5u, 0x53u, 0x86u, 0xBDu, 0x28u
    };
    uint8_t blk_a1[64];
    chacha20_block(zero_key, 0u, zero_nonce, blk_a1);
    if (!bytes_equal(blk_a1, exp_a1_head, 16u)) {
        printf("FAIL RFC 8439 A.1 #1\n");
        return 2;
    }

    /* 3. RFC 8439 Section 2.4.2 encryption vector (114 bytes -> partial 2nd block) */
    static const uint8_t nonce242[12] = {
        0x00u, 0x00u, 0x00u, 0x00u,
        0x00u, 0x00u, 0x00u, 0x4Au,
        0x00u, 0x00u, 0x00u, 0x00u
    };
    static const uint8_t pt242[114] = {
        'L','a','d','i','e','s',' ','a','n','d',' ','G','e','n','t','l',
        'e','m','e','n',' ','o','f',' ','t','h','e',' ','c','l','a','s',
        's',' ','o','f',' ','\'','9','9',':',' ','I','f',' ','I',' ','c',
        'o','u','l','d',' ','o','f','f','e','r',' ','y','o','u',' ','o',
        'n','l','y',' ','o','n','e',' ','t','i','p',' ','f','o','r',' ',
        't','h','e',' ','f','u','t','u','r','e',',',' ','s','u','n','s',
        'c','r','e','e','n',' ','w','o','u','l','d',' ','b','e',' ','i',
        't','.'
    };
    static const uint8_t exp242_head[16] = {
        0x6Eu, 0x2Eu, 0x35u, 0x9Au, 0x25u, 0x68u, 0xF9u, 0x80u,
        0x41u, 0xBAu, 0x07u, 0x28u, 0xDDu, 0x0Du, 0x69u, 0x81u
    };
    uint8_t ct242[114];
    uint8_t rt242[114];
    chacha20_xor(key232, 1u, nonce242, pt242, ct242, 114u);
    if (!bytes_equal(ct242, exp242_head, 16u)) {
        printf("FAIL RFC 8439 2.4.2 encrypt\n");
        return 3;
    }
    chacha20_xor(key232, 1u, nonce242, ct242, rt242, 114u);
    if (!bytes_equal(rt242, pt242, 114u)) {
        printf("FAIL RFC 8439 2.4.2 decrypt\n");
        return 4;
    }

    /* 4. 64 KiB deterministic encryption/decryption stress test */
    uint32_t rng = 0xCAFEBABEu;
    for (size_t i = 0u; i < CHACHA_STRESS_LEN; i++) {
        rng = rng * 1664525u + 1013904223u;
        g_plain[i] = (uint8_t)(rng >> 24);
    }

    chacha20_xor(key232, 7u, nonce232, g_plain, g_cipher, CHACHA_STRESS_LEN);
    chacha20_xor(key232, 7u, nonce232, g_cipher, g_dec, CHACHA_STRESS_LEN);
    if (!bytes_equal(g_dec, g_plain, CHACHA_STRESS_LEN)) {
        printf("FAIL 64KiB round-trip\n");
        return 5;
    }
    uint64_t ct64k_hash = fnv1a_64(g_cipher, CHACHA_STRESS_LEN);

    /* Multi-pass stress encryption for stable -O3 benchmarking */
    uint64_t stress_acc = 0u;
    for (uint32_t pass = 0u; pass < CHACHA_STRESS_PASS; pass++) {
        chacha20_xor(key232, 100u + pass * 1024u, nonce232, g_plain, g_cipher, CHACHA_STRESS_LEN);
        stress_acc ^= fnv1a_64(g_cipher, CHACHA_STRESS_LEN);
    }

    printf("rfc8439_232_w0_le=0x%08x\n", load_u32_le(blk232));
    printf("rfc8439_232_head_be=0x%08x\n", load_u32_be(blk232));
    printf("rfc8439_a1_head_be=0x%08x\n", load_u32_be(blk_a1));
    printf("rfc8439_242_head_be=0x%08x\n", load_u32_be(ct242));
    printf("rfc8439_242_hash=0x%016llx\n", (unsigned long long)fnv1a_64(ct242, 114u));
    printf("stress_64kib_hash=0x%016llx\n", (unsigned long long)ct64k_hash);
    printf("stress_16x64kib_xor=0x%016llx\n", (unsigned long long)stress_acc);
    return 0;
}
