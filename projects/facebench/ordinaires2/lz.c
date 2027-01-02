#include "common.h"
#define HASH_BITS 15
static long compress(const uint8_t *in, long n, uint8_t *out, int32_t *head) {
    long o = 0, i = 0, lit = 0;
    for (long k = 0; k < 1 << HASH_BITS; k++) head[k] = -1;
    while (i + 4 <= n) {
        uint32_t v = in[i] | (uint32_t)in[i + 1] << 8 | (uint32_t)in[i + 2] << 16 | (uint32_t)in[i + 3] << 24;
        uint32_t h = (v * 2654435761u) >> (32 - HASH_BITS);
        long at = head[h];
        head[h] = i;
        long len = 0;
        if (at >= 0 && i - at <= 65535)
            while (len < 255 && i + len < n && in[at + len] == in[i + len]) len++;
        if (len >= 4) {
            long off = i - at;
            if (lit) { out[o - lit - 1] = lit; lit = 0; }
            out[o++] = 0; out[o++] = len; out[o++] = off & 255; out[o++] = off >> 8;
            i += len;
        } else {
            /* a run of literals: one count byte then up to 255 bytes */
            if (!lit) o++;
            out[o++] = in[i++];
            if (++lit == 255) { out[o - lit - 1] = lit; lit = 0; }
        }
    }
    while (i < n) {
        if (!lit) o++;
        out[o++] = in[i++];
        if (++lit == 255) { out[o - lit - 1] = lit; lit = 0; }
    }
    if (lit) out[o - lit - 1] = lit;
    return o;
}
static long expand(const uint8_t *in, long n, uint8_t *out) {
    long i = 0, o = 0;
    while (i < n) {
        int count = in[i++];
        if (count) {
            memcpy(out + o, in + i, count);
            i += count; o += count;
        } else {
            long len = in[i], off = in[i + 1] | (long)in[i + 2] << 8;
            i += 3;
            for (long k = 0; k < len; k++) out[o + k] = out[o + k - off];
            o += len;
        }
    }
    return o;
}
static void run(const char *name, long n, int repeat) {
    uint8_t voc[512][12];
    int vlen[512];
    for (int w = 0; w < 512; w++) {
        vlen[w] = 3 + next() % 8;
        for (int j = 0; j < vlen[w]; j++) voc[w][j] = 'a' + next() % 26;
    }
    uint8_t *in = malloc(n), *packed = malloc(n + n / 128 + 16), *back = malloc(n);
    for (long i = 0; i < n;) {
        int w = next() % 512;
        for (int j = 0; j < vlen[w] && i < n; j++) in[i++] = voc[w][j];
        if (i < n) in[i++] = ' ';
    }
    int32_t *head = malloc(4 << HASH_BITS);
    int64_t answer = 0;
    double t = now();
    for (int r = 0; r < repeat; r++) {
        long size = compress(in, n, packed, head);
        long got = expand(packed, size, back);
        uint64_t h = size;
        for (long i = 0; i < got; i += 97) h = h * 31 + back[i];
        answer = (got == n && !memcmp(in, back, n)) ? (int64_t)h : -1;
    }
    report(name, now() - t, answer);
    free(in); free(packed); free(back); free(head);
}
int main(void) {
    run("lz_petit", 1 << 16, 300);
    run("lz_grand", 1 << 26, 1);
}
