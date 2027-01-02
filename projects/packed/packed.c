/* Counting in compressed data: where the time goes, and what pieces buy.
 *   packed              the measurements (about 1.5 GiB of memory, a minute or two)
 *   packed --check      random cuts and needles against a plain count
 * Everything is in memory: no disk in these times.
 * cc -O3 -march=native packed.c -o packed -lz -lzstd -llz4 -lpthread */
#define _GNU_SOURCE
#include <lz4.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <unistd.h>
#include <zlib.h>
#include <zstd.h>
#ifdef __AVX2__
#include <immintrin.h>
#endif

#define NEEDLE_MAX 64

static void must(int ok, const char *what) {
    if (!ok) {
        fprintf(stderr, "failed: %s\n", what);
        exit(1);
    }
}

static double now(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return t.tv_sec * 1e3 + t.tv_nsec / 1e6;
}

/* Occurrences of needle, overlapping ones included. */
static uint64_t count(const uint8_t *s, size_t n, const uint8_t *needle, size_t m) {
    uint64_t found = 0;
    size_t i = 0;
    if (n < m)
        return 0;
#ifdef __AVX2__
    __m256i first = _mm256_set1_epi8((char)needle[0]), last = _mm256_set1_epi8((char)needle[m - 1]);
    for (; i + m - 1 + 32 <= n; i += 32) {
        __m256i a = _mm256_cmpeq_epi8(_mm256_loadu_si256((const __m256i *)(s + i)), first);
        __m256i b = _mm256_cmpeq_epi8(_mm256_loadu_si256((const __m256i *)(s + i + m - 1)), last);
        for (uint32_t hit = (uint32_t)_mm256_movemask_epi8(_mm256_and_si256(a, b)); hit; hit &= hit - 1)
            found += !memcmp(s + i + __builtin_ctz(hit), needle, m);
    }
#endif
    for (; i + m <= n; i++)
        found += s[i] == needle[0] && !memcmp(s + i, needle, m);
    return found;
}

/* ---- independent pieces ------------------------------------------------ */

typedef struct {
    const uint8_t *packed;
    uint32_t packed_len, len, same; /* same: first piece with these compressed bytes */
    uint64_t inside;
    uint8_t head[NEEDLE_MAX], tail[NEEDLE_MAX];
} Piece;

typedef struct {
    Piece *p;
    size_t n, next, piece;
    const uint8_t *needle;
    size_t m;
} Job;

static void *work(void *arg) {
    Job *j = arg;
    uint8_t *buf = malloc(j->piece);
    must(buf != NULL, "memory");
    for (size_t i; (i = __atomic_fetch_add(&j->next, 1, __ATOMIC_RELAXED)) < j->n;) {
        Piece *p = &j->p[i];
        if (p->same != i)
            continue; /* done once, by the first */
        must(ZSTD_decompress(buf, j->piece, p->packed, p->packed_len) == p->len, "piece");
        size_t edge = p->len < j->m - 1 ? p->len : j->m - 1;
        p->inside = count(buf, p->len, j->needle, j->m);
        memcpy(p->head, buf, edge);
        memcpy(p->tail, buf + p->len - edge, edge);
    }
    free(buf);
    return NULL;
}

/* The count over the whole, from what each piece knows: its own occurrences, and
 * those that straddle a cut, looked for in (what came before) + (the piece's start). */
static uint64_t join(const Piece *p, size_t n, const uint8_t *needle, size_t m) {
    uint8_t carry[2 * NEEDLE_MAX];
    size_t have = 0, keep = m - 1;
    uint64_t found = 0;
    for (size_t i = 0; i < n; i++) {
        const Piece *q = &p[p[i].same], *r = &p[i];
        size_t edge = r->len < keep ? r->len : keep;
        memcpy(carry + have, q->head, edge);
        found += q->inside + count(carry, have + edge, needle, m);
        if (r->len >= keep) {
            memcpy(carry, q->tail, keep);
            have = keep;
        } else { /* a piece shorter than the edge: its start is the whole of it */
            size_t total = have + edge, kept = total < keep ? total : keep;
            memmove(carry, carry + total - kept, kept);
            have = kept;
        }
    }
    return found;
}

static uint64_t by_pieces(Piece *p, size_t n, size_t piece, const uint8_t *needle, size_t m, int threads) {
    Job j = {p, n, 0, piece, needle, m};
    pthread_t t[64];
    for (int i = 1; i < threads; i++)
        must(!pthread_create(&t[i], NULL, work, &j), "thread");
    work(&j);
    for (int i = 1; i < threads; i++)
        pthread_join(t[i], NULL);
    return join(p, n, needle, m);
}

/* Marks the pieces whose compressed bytes were already seen. */
static size_t find_same(Piece *p, size_t n) {
    size_t slots = 1, distinct = 0;
    while (slots < 2 * n)
        slots *= 2;
    uint32_t *table = calloc(slots, sizeof *table);
    must(table != NULL, "memory");
    for (size_t i = 0; i < n; i++) {
        uint64_t h = p[i].packed_len, w = 0;
        for (uint32_t k = 0; k < p[i].packed_len; k += 8) {
            memcpy(&w, p[i].packed + k, p[i].packed_len - k < 8 ? p[i].packed_len - k : 8);
            h = (h ^ w) * 0x9E3779B97F4A7C15u;
            h ^= h >> 29;
        }
        size_t at = h & (slots - 1);
        for (; table[at]; at = (at + 1) & (slots - 1)) {
            const Piece *q = &p[table[at] - 1];
            if (q->packed_len == p[i].packed_len && !memcmp(q->packed, p[i].packed, q->packed_len))
                break;
        }
        if (!table[at]) {
            table[at] = (uint32_t)i + 1;
            distinct++;
        }
        p[i].same = table[at] - 1;
    }
    free(table);
    return distinct;
}

static Piece *cut(const uint8_t *s, size_t n, size_t piece, size_t *npieces, size_t *packed_total) {
    size_t count_ = (n + piece - 1) / piece, used = 0, bound = ZSTD_compressBound(piece);
    Piece *p = calloc(count_ ? count_ : 1, sizeof *p);
    uint8_t *all = malloc(count_ * bound + 1);
    must(p && all, "memory");
    for (size_t i = 0; i < count_; i++) {
        size_t len = n - i * piece < piece ? n - i * piece : piece;
        size_t c = ZSTD_compress(all + used, bound, s + i * piece, len, 3);
        must(!ZSTD_isError(c), "compress");
        p[i] = (Piece){.packed = all + used, .packed_len = (uint32_t)c, .len = (uint32_t)len, .same = (uint32_t)i};
        used += c;
    }
    *npieces = count_;
    *packed_total = used;
    return p; /* p[0].packed is the block to free */
}

/* ---- measurements ------------------------------------------------------ */

static uint32_t rnd(uint64_t *s) {
    *s = *s * 6364136223846793005u + 1442695040888963407u;
    return (uint32_t)(*s >> 32);
}

/* Log-like JSON lines. */
static void corpus(uint8_t *s, size_t n) {
    static const char *msg[] = {"request served", "cache miss", "session opened", "payment accepted",
                                "retrying upstream", "user logged out", "file uploaded", "quota checked"};
    uint64_t seed = 7;
    size_t at = 0;
    for (uint64_t i = 0; at < n; i++) {
        char line[200];
        uint32_t r = rnd(&seed);
        int len = snprintf(line, sizeof line,
                           "{\"ts\":%llu,\"id\":\"%08x\",\"level\":\"%s\",\"user\":\"u%u\",\"ms\":%u,\"msg\":\"%s\"}\n",
                           (unsigned long long)(1700000000u + i / 50), rnd(&seed),
                           r % 100 == 0 ? "error" : r % 10 == 0 ? "warn" : "info", rnd(&seed) % 50000,
                           rnd(&seed) % 1000, msg[rnd(&seed) % 8]);
        size_t take = at + (size_t)len <= n ? (size_t)len : n - at;
        memcpy(s + at, line, take);
        at += take;
    }
}

static int by_value(const void *a, const void *b) {
    double d = *(const double *)a - *(const double *)b;
    return (d > 0) - (d < 0);
}

#define ROUNDS 5
#define TIMED(result, ...)                  \
    do {                                    \
        double t_[ROUNDS];                  \
        for (int r_ = 0; r_ < ROUNDS; r_++) { \
            double a_ = now();              \
            __VA_ARGS__;                    \
            t_[r_] = now() - a_;            \
        }                                   \
        qsort(t_, ROUNDS, sizeof *t_, by_value); \
        result = t_[ROUNDS / 2];            \
    } while (0)

static void one_stream(const char *name, const uint8_t *data, size_t n, const uint8_t *packed, size_t c,
                       int kind, const uint8_t *needle, size_t m, uint64_t want) {
    uint8_t *out = malloc(n);
    must(out != NULL, "memory");
    memset(out, 0, n);
    double unpack, search;
    uint64_t found = 0;
    TIMED(unpack, {
        if (kind == 0) {
            z_stream z = {0};
            must(inflateInit2(&z, 31) == Z_OK, "inflate");
            z.next_in = (uint8_t *)packed, z.avail_in = (uInt)c, z.next_out = out, z.avail_out = (uInt)n;
            must(inflate(&z, Z_FINISH) == Z_STREAM_END && z.total_out == n, "inflate");
            inflateEnd(&z);
        } else if (kind == 1) {
            must(ZSTD_decompress(out, n, packed, c) == n, "zstd");
        } else {
            must(LZ4_decompress_safe((const char *)packed, (char *)out, (int)c, (int)n) == (int)n, "lz4");
        }
    });
    TIMED(search, found = count(out, n, needle, m));
    must(found == want && !memcmp(out, data, n), "same answer");
    printf("%-14s ratio %5.1f  decompress %6.0f ms  search %4.0f ms  search is %4.1f%% of the two\n", name,
           (double)n / c, unpack, search, 100 * search / (unpack + search));
    free(out);
}

static void measure(void) {
    size_t n = 256u << 20, piece = 128u << 10;
    const uint8_t *needle = (const uint8_t *)"level\":\"error";
    size_t m = strlen((const char *)needle);
    uint8_t *data = malloc(n), *packed = malloc(compressBound(n) + 64);
    must(data && packed, "memory");
    corpus(data, n);
    uint64_t want = count(data, n, needle, m), found = 0;
    printf("256 MiB of log lines, %llu contain the needle\n\none stream, one thread\n", (unsigned long long)want);

    z_stream z = {0};
    must(deflateInit2(&z, 6, Z_DEFLATED, 31, 8, Z_DEFAULT_STRATEGY) == Z_OK, "deflate");
    z.next_in = data, z.avail_in = (uInt)n, z.next_out = packed, z.avail_out = (uInt)compressBound(n) + 64;
    must(deflate(&z, Z_FINISH) == Z_STREAM_END, "deflate");
    one_stream("gzip -6", data, n, packed, z.total_out, 0, needle, m, want);
    deflateEnd(&z);
    size_t c = ZSTD_compress(packed, compressBound(n), data, n, 3);
    must(!ZSTD_isError(c), "zstd");
    one_stream("zstd -3", data, n, packed, c, 1, needle, m, want);
    int l = LZ4_compress_default((const char *)data, (char *)packed, (int)n, (int)compressBound(n));
    must(l > 0, "lz4");
    one_stream("lz4", data, n, packed, (size_t)l, 2, needle, m, want);

    int cores = (int)sysconf(_SC_NPROCESSORS_ONLN);
    cores = cores > 64 ? 64 : cores;
    for (int repeated = 0; repeated < 2; repeated++) {
        if (repeated) /* the same 64 MiB four times: copies of one thing, as in a backup */
            for (size_t i = 64u << 20; i < n; i++)
                data[i] = data[i - (64u << 20)];
        size_t np, total, distinct = 0;
        Piece *p = cut(data, n, piece, &np, &total);
        want = count(data, n, needle, m);
        double a, b, d;
        TIMED(a, found = by_pieces(p, np, piece, needle, m, 1));
        must(found == want, "pieces");
        TIMED(b, found = by_pieces(p, np, piece, needle, m, cores));
        must(found == want, "threads");
        TIMED(d, {
            distinct = find_same(p, np);
            found = by_pieces(p, np, piece, needle, m, cores);
        });
        must(found == want, "once");
        printf("\n%s, cut in independent 128 KiB zstd pieces (ratio %.1f)\n"
               "  1 thread %.0f ms, %d threads %.0f ms, %d threads and each piece once %.0f ms (%zu of %zu pieces differ)\n",
               repeated ? "the same 64 MiB four times" : "the same 256 MiB", (double)n / total, a, cores, b, cores, d,
               distinct, np);
        free((void *)p[0].packed);
        free(p);
    }
    free(data);
    free(packed);
}

static void check(void) {
    uint64_t seed = 11;
    for (int round = 0; round < 3000; round++) {
        uint8_t data[4096], needle[NEEDLE_MAX];
        size_t n = 1 + rnd(&seed) % sizeof data, piece = 1 + rnd(&seed) % (round % 2 ? 7 : 300);
        size_t m = 1 + rnd(&seed) % (round % 3 ? 6 : 40);
        for (size_t i = 0; i < n; i++)
            data[i] = "aab\n"[i >= 600 && round % 4 == 0 ? data[i % 600] % 2 : rnd(&seed) % 4];
        if (m > n)
            m = n;
        memcpy(needle, data + rnd(&seed) % (n - m + 1), m);
        uint64_t want = 0;
        for (size_t i = 0; i + m <= n; i++)
            want += !memcmp(data + i, needle, m);
        size_t np, total;
        Piece *p = cut(data, n, piece, &np, &total);
        must(by_pieces(p, np, piece, needle, m, 1) == want, "pieces");
        find_same(p, np);
        must(by_pieces(p, np, piece, needle, m, 3) == want, "each piece once");
        free((void *)p[0].packed);
        free(p);
    }
    puts("check: 3000 random cuts, same count as a plain search");
}

int main(int argc, char **argv) {
    if (argc > 1 && !strcmp(argv[1], "--check"))
        check();
    else
        measure();
    return 0;
}
