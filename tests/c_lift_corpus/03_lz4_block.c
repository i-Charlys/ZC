/*
 * 03_lz4_block.c
 *
 * Real-world C11 library benchmark:
 *   - Standard LZ4 block format encoder & decoder
 *   - Idiomatic C pointer cursors (const uint8_t *src, *src_end, uint8_t *dst, *dst_end,
 *     *dst++ = *src++ literal/match copy loops)
 *   - Structured `goto err;` cleanup on truncated/corrupt/overflow inputs
 *
 * Verifies:
 *   - Empty (0 B), tiny (3 B), overlapping RLE (offset=1, offset=4), repetitive,
 *     mixed 32 KiB structured text/binary, and incompressible 4 KiB round-trips
 *   - 7 distinct corrupt/truncated/overflow decoder inputs safely rejected via `goto err;`
 *   - Multi-pass 32 KiB compress+decompress stress loop with deterministic checksums
 */

#include <stdint.h>
#include <stddef.h>
#include <stdio.h>

#define LZ4_MINMATCH     4u
#define LZ4_LASTLITERALS 5u
#define LZ4_MFLIMIT      12u
#define LZ4_MAX_OFFSET   65535u
#define LZ4_HASH_LOG     12u
#define LZ4_HASH_SIZE    (1u << LZ4_HASH_LOG)
#define LZ4_MIXED_LEN    32768u
#define LZ4_COMP_CAP     40960u
#define LZ4_STRESS_ITERS 16u

static uint8_t g_src_rep[8192];
static uint8_t g_src_rle[4096];
static uint8_t g_src_mixed[LZ4_MIXED_LEN];
static uint8_t g_src_incomp[4096];
static uint8_t g_comp_buf[LZ4_COMP_CAP];
static uint8_t g_decomp_buf[LZ4_MIXED_LEN];

static uint32_t lz4_read32_le(const uint8_t *p) {
    return ((uint32_t)p[0]) |
           ((uint32_t)p[1] << 8) |
           ((uint32_t)p[2] << 16) |
           ((uint32_t)p[3] << 24);
}

static uint32_t lz4_hash4(uint32_t v) {
    return (v * 2654435761u) >> (32u - LZ4_HASH_LOG);
}

static int32_t lz4_compress_block(
    const uint8_t *src,
    size_t src_len,
    uint8_t *dst,
    size_t dst_cap
) {
    if (src_len == 0u) {
        return 0;
    }

    uint32_t hash_table[LZ4_HASH_SIZE];
    for (size_t i = 0u; i < (size_t)LZ4_HASH_SIZE; i++) {
        hash_table[i] = 0u;
    }

    const uint8_t *ip = src;
    const uint8_t *anchor = src;
    const uint8_t *const src_end = src + src_len;
    uint8_t *op = dst;
    uint8_t *const dst_end = dst + dst_cap;
    int32_t err_rc = -1;

    if (src_len >= (size_t)LZ4_MFLIMIT) {
        const uint8_t *const mflimit = src_end - (size_t)LZ4_MFLIMIT;
        const uint8_t *const matchlimit = src_end - (size_t)LZ4_LASTLITERALS;

        while (ip <= mflimit) {
            uint32_t seq = lz4_read32_le(ip);
            uint32_t h = lz4_hash4(seq);
            uint32_t ref_plus1 = hash_table[h];
            size_t cur_pos = (size_t)(ip - src);
            hash_table[h] = (uint32_t)(cur_pos + 1u);

            if (ref_plus1 == 0u) {
                ip++;
                continue;
            }

            size_t ref_pos = (size_t)(ref_plus1 - 1u);
            size_t delta = cur_pos - ref_pos;
            if (delta == 0u || delta > (size_t)LZ4_MAX_OFFSET) {
                ip++;
                continue;
            }

            const uint8_t *ref = src + ref_pos;
            if (lz4_read32_le(ref) != seq) {
                ip++;
                continue;
            }

            /* Extend match */
            const uint8_t *match_start = ip;
            ip += LZ4_MINMATCH;
            ref += LZ4_MINMATCH;
            while (ip < matchlimit && *ref == *ip) {
                ip++;
                ref++;
            }

            size_t lit_len = (size_t)(match_start - anchor);
            size_t match_extra = (size_t)(ip - match_start) - (size_t)LZ4_MINMATCH;

            /* Reserve token byte */
            if (op >= dst_end) {
                goto err;
            }
            uint8_t *token_ptr = op++;
            uint8_t lit_code = lit_len >= 15u ? 15u : (uint8_t)lit_len;
            uint8_t match_code = match_extra >= 15u ? 15u : (uint8_t)match_extra;
            *token_ptr = (uint8_t)((lit_code << 4) | match_code);

            /* Emit extended literal length */
            if (lit_len >= 15u) {
                size_t rem_lit = lit_len - 15u;
                while (rem_lit >= 255u) {
                    if (op >= dst_end) {
                        goto err;
                    }
                    *op++ = 255u;
                    rem_lit -= 255u;
                }
                if (op >= dst_end) {
                    goto err;
                }
                *op++ = (uint8_t)rem_lit;
            }

            /* Copy literals via pointer cursor */
            if ((size_t)(dst_end - op) < lit_len) {
                goto err;
            }
            const uint8_t *lit_src = anchor;
            size_t lit_rem = lit_len;
            while (lit_rem > 0u) {
                *op++ = *lit_src++;
                lit_rem--;
            }

            /* Emit 2-byte little-endian match offset */
            if ((size_t)(dst_end - op) < 2u) {
                goto err;
            }
            *op++ = (uint8_t)(delta & 0xFFu);
            *op++ = (uint8_t)((delta >> 8) & 0xFFu);

            /* Emit extended match length */
            if (match_extra >= 15u) {
                size_t rem_m = match_extra - 15u;
                while (rem_m >= 255u) {
                    if (op >= dst_end) {
                        goto err;
                    }
                    *op++ = 255u;
                    rem_m -= 255u;
                }
                if (op >= dst_end) {
                    goto err;
                }
                *op++ = (uint8_t)rem_m;
            }

            anchor = ip;
        }
    }

    /* Emit final trailing literals */
    {
        size_t last_lits = (size_t)(src_end - anchor);
        if (op >= dst_end) {
            goto err;
        }
        uint8_t lit_code = last_lits >= 15u ? 15u : (uint8_t)last_lits;
        *op++ = (uint8_t)(lit_code << 4);

        if (last_lits >= 15u) {
            size_t rem_lit = last_lits - 15u;
            while (rem_lit >= 255u) {
                if (op >= dst_end) {
                    goto err;
                }
                *op++ = 255u;
                rem_lit -= 255u;
            }
            if (op >= dst_end) {
                goto err;
            }
            *op++ = (uint8_t)rem_lit;
        }

        if ((size_t)(dst_end - op) < last_lits) {
            goto err;
        }
        const uint8_t *lit_src = anchor;
        while (last_lits > 0u) {
            *op++ = *lit_src++;
            last_lits--;
        }
    }

    return (int32_t)(op - dst);

err:
    if (dst_cap > 0u) {
        dst[0] = 0u;
    }
    return err_rc;
}

static int32_t lz4_decompress_block(
    const uint8_t *src,
    size_t src_len,
    uint8_t *dst,
    size_t dst_cap
) {
    if (src_len == 0u) {
        return 0;
    }

    const uint8_t *ip = src;
    const uint8_t *const src_end = src + src_len;
    uint8_t *op = dst;
    uint8_t *const dst_end = dst + dst_cap;
    int32_t err_code = -1;

    while (ip < src_end) {
        uint8_t token = *ip++;
        size_t lit_len = (size_t)(token >> 4);

        if (lit_len == 15u) {
            uint8_t extra = 255u;
            while (extra == 255u) {
                if (ip >= src_end) {
                    err_code = -2;
                    goto err;
                }
                extra = *ip++;
                if (lit_len > (size_t)(dst_end - op)) {
                    err_code = -3;
                    goto err;
                }
                lit_len += (size_t)extra;
            }
        }

        if (lit_len > (size_t)(src_end - ip)) {
            err_code = -4;
            goto err;
        }
        if (lit_len > (size_t)(dst_end - op)) {
            err_code = -5;
            goto err;
        }

        while (lit_len > 0u) {
            *op++ = *ip++;
            lit_len--;
        }

        if (ip == src_end) {
            break;
        }

        if ((size_t)(src_end - ip) < 2u) {
            err_code = -6;
            goto err;
        }
        size_t offset = (size_t)ip[0] | ((size_t)ip[1] << 8);
        ip += 2;

        if (offset == 0u || offset > (size_t)(op - dst)) {
            err_code = -7;
            goto err;
        }

        size_t match_len = (size_t)(token & 0x0Fu) + (size_t)LZ4_MINMATCH;
        if ((token & 0x0Fu) == 15u) {
            uint8_t extra = 255u;
            while (extra == 255u) {
                if (ip >= src_end) {
                    err_code = -8;
                    goto err;
                }
                extra = *ip++;
                if (match_len > (size_t)(dst_end - op)) {
                    err_code = -9;
                    goto err;
                }
                match_len += (size_t)extra;
            }
        }

        if (match_len > (size_t)(dst_end - op)) {
            err_code = -10;
            goto err;
        }

        const uint8_t *match = op - offset;
        while (match_len > 0u) {
            *op++ = *match++;
            match_len--;
        }
    }

    return (int32_t)(op - dst);

err:
    if (dst_cap > 0u) {
        dst[0] = 0u;
    }
    return err_code;
}

static uint64_t fnv1a_64(const uint8_t *buf, size_t len) {
    uint64_t h = 0xCBF29CE484222325ULL;
    for (size_t i = 0u; i < len; i++) {
        h ^= (uint64_t)buf[i];
        h *= 0x00000100000001B3ULL;
    }
    return h;
}

static int buffers_equal(const uint8_t *a, const uint8_t *b, size_t len) {
    for (size_t i = 0u; i < len; i++) {
        if (a[i] != b[i]) {
            return 0;
        }
    }
    return 1;
}

static void build_test_buffers(void) {
    /* Repetitive 4-byte pattern (offset=4 overlap matches) */
    for (size_t i = 0u; i < 8192u; i++) {
        static const uint8_t pat[4] = { 'A', 'B', 'C', 'D' };
        g_src_rep[i] = pat[i & 3u];
    }

    /* Single-byte RLE runs (offset=1 overlap matches) */
    for (size_t i = 0u; i < 4096u; i++) {
        g_src_rle[i] = (uint8_t)('Z' - (i / 512u));
    }

    /* Mixed 32 KiB: structured repeated records + incompressible bursts */
    static const uint8_t tmpl[64] = {
        '{','"','i','d','"',':','0','0','0','0',',',
        '"','k','i','n','d','"',':','"','l','z','4','_','b','l','o','c','k','"',',',
        '"','v','a','l','"',':','[','1',',','2',',','3',',','4',',','5',',','6',']',',',
        '"','o','k','"',':','t','r','u','e','}','\n',' ',' ',' '
    };
    uint32_t rng = 0x9E3779B9u;
    for (size_t i = 0u; i < (size_t)LZ4_MIXED_LEN; i++) {
        size_t block_id = i >> 9; /* 512-byte blocks */
        if ((block_id & 3u) == 3u) {
            /* Incompressible burst */
            rng = rng * 1664525u + 1013904223u;
            g_src_mixed[i] = (uint8_t)(rng >> 24);
        } else {
            uint8_t c = tmpl[i & 63u];
            if ((i & 63u) == 9u) {
                c = (uint8_t)('0' + (block_id % 10u));
            }
            g_src_mixed[i] = c;
        }
    }

    /* Incompressible 4 KiB */
    uint32_t rng2 = 0xDEADBEEFu;
    for (size_t i = 0u; i < 4096u; i++) {
        rng2 = rng2 * 1664525u + 1013904223u;
        g_src_incomp[i] = (uint8_t)((rng2 >> 16) & 0xFFu);
    }
}

int main(void) {
    build_test_buffers();

    /* 1. Empty round-trip */
    uint8_t dummy[16];
    dummy[0] = 0u;
    int32_t c_empty = lz4_compress_block(dummy, 0u, g_comp_buf, LZ4_COMP_CAP);
    int32_t d_empty = lz4_decompress_block(g_comp_buf, 0u, g_decomp_buf, LZ4_MIXED_LEN);
    if (c_empty != 0 || d_empty != 0) {
        printf("FAIL empty\n");
        return 1;
    }

    /* 2. Tiny (< MFLIMIT) round-trip */
    static const uint8_t tiny[3] = { 'x', 'y', 'z' };
    int32_t c_tiny = lz4_compress_block(tiny, 3u, g_comp_buf, LZ4_COMP_CAP);
    int32_t d_tiny = c_tiny > 0 ? lz4_decompress_block(g_comp_buf, (size_t)c_tiny, g_decomp_buf, 16u) : -1;
    if (c_tiny != 4 || d_tiny != 3 || !buffers_equal(tiny, g_decomp_buf, 3u)) {
        printf("FAIL tiny\n");
        return 2;
    }

    /* 3. Repetitive 8 KiB round-trip */
    int32_t c_rep = lz4_compress_block(g_src_rep, 8192u, g_comp_buf, LZ4_COMP_CAP);
    int32_t d_rep = c_rep > 0 ? lz4_decompress_block(g_comp_buf, (size_t)c_rep, g_decomp_buf, 8192u) : -1;
    if (c_rep <= 0 || c_rep >= 200 || d_rep != 8192 || !buffers_equal(g_src_rep, g_decomp_buf, 8192u)) {
        printf("FAIL repetitive\n");
        return 3;
    }

    /* 4. Overlapping RLE 4 KiB round-trip */
    int32_t c_rle = lz4_compress_block(g_src_rle, 4096u, g_comp_buf, LZ4_COMP_CAP);
    int32_t d_rle = c_rle > 0 ? lz4_decompress_block(g_comp_buf, (size_t)c_rle, g_decomp_buf, 4096u) : -1;
    if (c_rle <= 0 || c_rle >= 200 || d_rle != 4096 || !buffers_equal(g_src_rle, g_decomp_buf, 4096u)) {
        printf("FAIL rle\n");
        return 4;
    }

    /* 5. Mixed 32 KiB round-trip */
    int32_t c_mixed = lz4_compress_block(g_src_mixed, LZ4_MIXED_LEN, g_comp_buf, LZ4_COMP_CAP);
    int32_t d_mixed = c_mixed > 0 ? lz4_decompress_block(g_comp_buf, (size_t)c_mixed, g_decomp_buf, LZ4_MIXED_LEN) : -1;
    if (c_mixed <= 0 || c_mixed >= 16000 || d_mixed != (int32_t)LZ4_MIXED_LEN ||
        !buffers_equal(g_src_mixed, g_decomp_buf, LZ4_MIXED_LEN)) {
        printf("FAIL mixed\n");
        return 5;
    }
    uint64_t comp_mixed_hash = fnv1a_64(g_comp_buf, (size_t)c_mixed);

    /* 6. Incompressible 4 KiB round-trip */
    int32_t c_incomp = lz4_compress_block(g_src_incomp, 4096u, g_comp_buf, LZ4_COMP_CAP);
    int32_t d_incomp = c_incomp > 0 ? lz4_decompress_block(g_comp_buf, (size_t)c_incomp, g_decomp_buf, 4096u) : -1;
    if (c_incomp <= 0 || d_incomp != 4096 || !buffers_equal(g_src_incomp, g_decomp_buf, 4096u)) {
        printf("FAIL incomp\n");
        return 6;
    }

    /* 7. Corrupt / truncated / overflow decoder inputs (all must trigger goto err) */
    static const uint8_t bad1[2] = { 0xF0u, 0xFFu };                         /* trunc ext lit len */
    static const uint8_t bad2[3] = { 0x50u, 'a', 'b' };                      /* trunc literals */
    static const uint8_t bad3[3] = { 0x10u, 'a', 0x01u };                    /* trunc 2-byte offset */
    static const uint8_t bad4[4] = { 0x10u, 'a', 0x00u, 0x00u };             /* zero offset */
    static const uint8_t bad5[4] = { 0x10u, 'a', 0x05u, 0x00u };             /* offset > written */
    static const uint8_t bad6[5] = { 0x1Fu, 'a', 0x01u, 0x00u, 0xFFu };      /* trunc ext match len */
    static const uint8_t ok_small[4] = { 0x10u, 'a', 0x01u, 0x00u };         /* expands to 5 bytes */

    int32_t e1 = lz4_decompress_block(bad1, sizeof(bad1), g_decomp_buf, 64u);
    int32_t e2 = lz4_decompress_block(bad2, sizeof(bad2), g_decomp_buf, 64u);
    int32_t e3 = lz4_decompress_block(bad3, sizeof(bad3), g_decomp_buf, 64u);
    int32_t e4 = lz4_decompress_block(bad4, sizeof(bad4), g_decomp_buf, 64u);
    int32_t e5 = lz4_decompress_block(bad5, sizeof(bad5), g_decomp_buf, 64u);
    int32_t e6 = lz4_decompress_block(bad6, sizeof(bad6), g_decomp_buf, 64u);
    int32_t e7 = lz4_decompress_block(ok_small, sizeof(ok_small), g_decomp_buf, 4u); /* dst overflow */
    int32_t e8 = lz4_compress_block(g_src_incomp, 4096u, g_comp_buf, 16u);          /* enc dst overflow */

    if (e1 >= 0 || e2 >= 0 || e3 >= 0 || e4 >= 0 || e5 >= 0 || e6 >= 0 || e7 >= 0 || e8 >= 0) {
        printf("FAIL corrupt detection\n");
        return 7;
    }

    /* 8. Stress loop: compress + decompress 32 KiB mixed buffer 16 times */
    uint64_t stress_hash = 0u;
    for (uint32_t iter = 0u; iter < LZ4_STRESS_ITERS; iter++) {
        int32_t clen = lz4_compress_block(g_src_mixed, LZ4_MIXED_LEN, g_comp_buf, LZ4_COMP_CAP);
        if (clen != c_mixed) {
            printf("FAIL stress compress\n");
            return 8;
        }
        int32_t dlen = lz4_decompress_block(g_comp_buf, (size_t)clen, g_decomp_buf, LZ4_MIXED_LEN);
        if (dlen != (int32_t)LZ4_MIXED_LEN) {
            printf("FAIL stress decompress\n");
            return 9;
        }
        stress_hash = (stress_hash * 1315423911ULL + (uint64_t)(iter + 1u)) ^
                      fnv1a_64(g_decomp_buf, (size_t)dlen);
    }

    printf("lz4_empty=%d:%d\n", c_empty, d_empty);
    printf("lz4_tiny=%d:%d\n", c_tiny, d_tiny);
    printf("lz4_rep_8k=%d:%d\n", c_rep, d_rep);
    printf("lz4_rle_4k=%d:%d\n", c_rle, d_rle);
    printf("lz4_mixed_32k=%d:%d\n", c_mixed, d_mixed);
    printf("lz4_mixed_comp_hash=0x%016llx\n", (unsigned long long)comp_mixed_hash);
    printf("lz4_incomp_4k=%d:%d\n", c_incomp, d_incomp);
    printf("lz4_corrupt_rcs=%d,%d,%d,%d,%d,%d,%d,%d\n", e1, e2, e3, e4, e5, e6, e7, e8);
    printf("lz4_stress_16x32k_hash=0x%016llx\n", (unsigned long long)stress_hash);
    return 0;
}
