/* zc_chacha_c: ChaCha20 quarter-round block cipher & FNV-1a integrity hash. */
#include <stdint.h>

static uint32_t zc_rotl32(uint32_t x, uint32_t n) {
    return (x << n) | (x >> (32U - n));
}

uint64_t fnv1a_hash_u64(uint64_t prev, uint64_t data) {
    uint64_t h = (prev == 0ULL) ? 14695981039346656037ULL : prev;
    h = h ^ data;
    h = h * 1099511628211ULL;
    return h;
}

uint32_t chacha_block_checksum(uint32_t key0, uint32_t counter) {
    uint32_t s[16];
    int i;
    uint32_t sum = 0U;
    s[0] = 0x61707865U;
    s[1] = 0x3320646eU;
    s[2] = 0x79622d32U;
    s[3] = 0x6b206574U;
    for (i = 4; i < 12; ++i) {
        s[i] = key0 ^ (uint32_t)(i * 0x9e3779b1U);
    }
    s[12] = counter;
    s[13] = 0x00000001U;
    s[14] = 0x09000000U;
    s[15] = 0x00000000U;

    for (i = 0; i < 10; ++i) {
        uint32_t a;
        uint32_t b;
        uint32_t c;
        uint32_t d;
        /* Column quarter-round (0, 4, 8, 12) */
        a = s[0]; b = s[4]; c = s[8]; d = s[12];
        a = a + b; d = zc_rotl32(d ^ a, 16U);
        c = c + d; b = zc_rotl32(b ^ c, 12U);
        a = a + b; d = zc_rotl32(d ^ a, 8U);
        c = c + d; b = zc_rotl32(b ^ c, 7U);
        s[0] = a; s[4] = b; s[8] = c; s[12] = d;
        /* Diagonal quarter-round (0, 5, 10, 15) */
        a = s[0]; b = s[5]; c = s[10]; d = s[15];
        a = a + b; d = zc_rotl32(d ^ a, 16U);
        c = c + d; b = zc_rotl32(b ^ c, 12U);
        a = a + b; d = zc_rotl32(d ^ a, 8U);
        c = c + d; b = zc_rotl32(b ^ c, 7U);
        s[0] = a; s[5] = b; s[10] = c; s[15] = d;
    }

    for (i = 0; i < 16; ++i) {
        sum = sum ^ s[i];
    }
    return sum;
}

int crypto_selftest(void) {
    uint32_t c1 = chacha_block_checksum(0x12345678U, 1U);
    uint32_t c2 = chacha_block_checksum(0x12345678U, 2U);
    uint32_t c1b = chacha_block_checksum(0x12345678U, 1U);
    if (c1 == 0U || c1 == c2 || c1 != c1b) {
        return 0;
    }
    return 1;
}
