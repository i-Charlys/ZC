/* zc_lz4_c: Zero-malloc block RLE/LZ4-style u32 compressor & decompressor. */
#include <stdint.h>

int zclz4_compress_u32(const uint32_t *in, int n, uint32_t *out, int cap) {
    int i = 0;
    int o = 0;
    while (i < n) {
        uint32_t val = in[i];
        int run = 1;
        while (i + run < n && in[i + run] == val && run < 1024) {
            run = run + 1;
        }
        if (o + 2 > cap) {
            return -1;
        }
        out[o] = (uint32_t)run;
        out[o + 1] = val;
        o = o + 2;
        i = i + run;
    }
    return o;
}

int zclz4_decompress_u32(const uint32_t *in, int n, uint32_t *out, int cap) {
    int i = 0;
    int o = 0;
    while (i + 1 < n) {
        int run = (int)in[i];
        uint32_t val = in[i + 1];
        int j;
        if (run <= 0 || o + run > cap) {
            return -1;
        }
        for (j = 0; j < run; ++j) {
            out[o + j] = val;
        }
        o = o + run;
        i = i + 2;
    }
    return o;
}

int zclz4_selftest(void) {
    uint32_t src[64];
    uint32_t comp[128];
    uint32_t dec[64];
    int i;
    int clen;
    int dlen;
    for (i = 0; i < 64; ++i) {
        src[i] = (uint32_t)(i / 16);
    }
    clen = zclz4_compress_u32(src, 64, comp, 128);
    if (clen != 8) {
        return 0;
    }
    dlen = zclz4_decompress_u32(comp, clen, dec, 64);
    if (dlen != 64) {
        return 0;
    }
    for (i = 0; i < 64; ++i) {
        if (dec[i] != src[i]) {
            return 0;
        }
    }
    return (clen * 100) / 64;
}
