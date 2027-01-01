/* C: gcc -O3 -march=native -fopenmp. Usage: bench scan A B | tree A B POS THREADS | cold-count A | cold-tree A */
#define _GNU_SOURCE
#include <fcntl.h>
#include <immintrin.h>
#include <omp.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/stat.h>
#include <time.h>
#include <unistd.h>

#define CHUNK 65536
#define NC 600
#define NT 10

static double now(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return t.tv_sec * 1e3 + t.tv_nsec / 1e6; }
static int cmpd(const void *a, const void *b) { double x = *(const double *)a, y = *(const double *)b; return (x > y) - (x < y); }
static double med(double *v, int n) { qsort(v, n, sizeof *v, cmpd); return v[n / 2]; }

static uint8_t *map(const char *path, size_t *n) {
    int fd = open(path, O_RDONLY);
    struct stat st;
    if (fd < 0 || fstat(fd, &st)) { perror(path); exit(1); }
    *n = st.st_size;
    uint8_t *p = mmap(NULL, *n, PROT_READ, MAP_SHARED, fd, 0);
    if (p == MAP_FAILED) exit(1);
    close(fd);
    return p;
}

/* chunk i holds the lines that start in [i*CHUNK, (i+1)*CHUNK) */
static size_t start(const uint8_t *d, size_t n, size_t i) {
    if (i == 0) return 0;
    size_t at = i * CHUNK - 1;
    if (at >= n) return n;
    const uint8_t *q = memchr(d + at, '\n', n - at);
    return q ? (size_t)(q - d) + 1 : n;
}

typedef struct { uint32_t lat[NT]; uint64_t off[NT]; } Top;

static inline void top_add(Top *t, uint32_t lat, uint64_t off) {
    if (lat < t->lat[NT - 1] || (lat == t->lat[NT - 1] && off >= t->off[NT - 1])) return;
    int i = NT - 1;
    while (i > 0 && (lat > t->lat[i - 1] || (lat == t->lat[i - 1] && off < t->off[i - 1]))) {
        t->lat[i] = t->lat[i - 1]; t->off[i] = t->off[i - 1]; i--;
    }
    t->lat[i] = lat; t->off[i] = off;
}
static void top_clear(Top *t) { for (int i = 0; i < NT; i++) { t->lat[i] = 0; t->off[i] = UINT64_MAX; } }
static void top_merge(Top *out, const Top *a, const Top *b) {
    int i = 0, j = 0;
    for (int k = 0; k < NT; k++) {
        if (a->lat[i] > b->lat[j] || (a->lat[i] == b->lat[j] && a->off[i] <= b->off[j])) { out->lat[k] = a->lat[i]; out->off[k] = a->off[i]; i++; }
        else { out->lat[k] = b->lat[j]; out->off[k] = b->off[j]; j++; }
    }
}

/* "ts LEVEL status latency ..." */
static inline void parse(const uint8_t *p, const uint8_t *end, uint32_t *status, uint32_t *lat) {
    for (int sp = 0; sp < 2 && p < end; p++) if (*p == ' ') sp++;
    uint32_t s = 0, l = 0;
    while (p < end && *p != ' ') s = s * 10 + (*p++ - '0');
    p++;
    while (p < end && *p != ' ') l = l * 10 + (*p++ - '0');
    *status = s % NC; *lat = l;
}

/* first and last letter 32 bytes at a time (AVX2), then the middle */
static uint64_t count_word(const uint8_t *p, size_t n) {
    uint64_t c = 0;
    size_t i = 0;
    const __m256i e = _mm256_set1_epi8('E'), r = _mm256_set1_epi8('R');
    for (; i + 36 <= n; i += 32) {
        __m256i x = _mm256_cmpeq_epi8(_mm256_loadu_si256((const __m256i *)(p + i)), e);
        __m256i y = _mm256_cmpeq_epi8(_mm256_loadu_si256((const __m256i *)(p + i + 4)), r);
        for (uint32_t m = _mm256_movemask_epi8(_mm256_and_si256(x, y)); m; m &= m - 1)
            c += !memcmp(p + i + __builtin_ctz(m) + 1, "RRO", 3);
    }
    for (; i + 5 <= n; i++) c += !memcmp(p + i, "ERROR", 5);
    return c;
}
static void count_codes(const uint8_t *d, size_t lo, size_t hi, uint64_t *codes) {
    for (size_t at = lo; at < hi;) {
        const uint8_t *nl = memchr(d + at, '\n', hi - at);
        size_t e = nl ? (size_t)(nl - d) : hi;
        uint32_t s, l; parse(d + at, d + e, &s, &l); codes[s]++;
        at = e + 1;
    }
}
static void slowest(const uint8_t *d, size_t lo, size_t hi, Top *t) {
    for (size_t at = lo; at < hi;) {
        const uint8_t *nl = memchr(d + at, '\n', hi - at);
        size_t e = nl ? (size_t)(nl - d) : hi;
        uint32_t s, l; parse(d + at, d + e, &s, &l); top_add(t, l, at);
        at = e + 1;
    }
}

/* ---- ordinary use: one full parallel pass per question ---- */
static uint64_t q_count(const uint8_t *d, size_t n, size_t nch) {
    uint64_t c = 0;
#pragma omp parallel for schedule(dynamic, 16) reduction(+ : c)
    for (size_t i = 0; i < nch; i++) { size_t lo = start(d, n, i), hi = start(d, n, i + 1); c += count_word(d + lo, hi - lo); }
    return c;
}
static void q_codes(const uint8_t *d, size_t n, size_t nch, uint64_t *codes) {
    memset(codes, 0, NC * 8);
#pragma omp parallel for schedule(dynamic, 16) reduction(+ : codes[:NC])
    for (size_t i = 0; i < nch; i++) count_codes(d, start(d, n, i), start(d, n, i + 1), codes);
}
static void q_top(const uint8_t *d, size_t n, size_t nch, Top *out) {
    top_clear(out);
#pragma omp parallel
    {
        Top t; top_clear(&t);
#pragma omp for schedule(dynamic, 16) nowait
        for (size_t i = 0; i < nch; i++) slowest(d, start(d, n, i), start(d, n, i + 1), &t);
#pragma omp critical
        { Top m; top_merge(&m, out, &t); *out = m; }
    }
}
static size_t q_diff(const uint8_t *a, const uint8_t *b, size_t n) {
    size_t best = n;
#pragma omp parallel for schedule(dynamic, 1)
    for (size_t at = 0; at < n; at += 1 << 20) {
        size_t cur;
#pragma omp atomic read
        cur = best;
        if (at >= cur) continue;
        size_t len = n - at < (1 << 20) ? n - at : 1 << 20;
        if (!memcmp(a + at, b + at, len)) continue;
        size_t i = at;
        while (a[i] == b[i]) i++;
#pragma omp critical
        if (i < best) best = i;
    }
    return best;
}

/* ---- the same thing as a tree of partial answers ---- */
#define P ((1ull << 61) - 1)
#define R 0x123456789abcdefull
static inline uint64_t mulm(uint64_t a, uint64_t b) { unsigned __int128 x = (unsigned __int128)a * b; uint64_t r = (uint64_t)(x & P) + (uint64_t)(x >> 61); return r >= P ? r - P : r; }
static inline uint64_t addm(uint64_t a, uint64_t b) { uint64_t r = a + b; return r >= P ? r - P : r; }
static uint64_t powm(uint64_t a, uint64_t e) { uint64_t r = 1; while (e) { if (e & 1) r = mulm(r, a); a = mulm(a, a); e >>= 1; } return r; }

typedef struct { uint64_t b, r, errors; uint32_t codes[NC]; Top top; } Node;

static void leaf(Node *m, const uint8_t *d, size_t lo, size_t hi) {
    const uint8_t *p = d + lo;
    size_t n = hi - lo, i = 0;
    uint64_t h0 = 0, h1 = 0, h2 = 0, h3 = 0, r4 = powm(R, 4);
    for (; i + 16 <= n; i += 16) {
        uint32_t w[4]; memcpy(w, p + i, 16);
        h0 = addm(mulm(h0, r4), w[0] + 1ull);
        h1 = addm(mulm(h1, r4), w[1] + 1ull);
        h2 = addm(mulm(h2, r4), w[2] + 1ull);
        h3 = addm(mulm(h3, r4), w[3] + 1ull);
    }
    uint64_t b = addm(mulm(addm(mulm(addm(mulm(h0, R), h1), R), h2), R), h3);
    for (; i < n; i++) b = addm(mulm(b, R), p[i] + 1ull);
    m->b = b; m->r = powm(R, n);
    m->errors = count_word(p, n);
    memset(m->codes, 0, sizeof m->codes);
    top_clear(&m->top);
    for (size_t at = lo; at < hi;) {
        const uint8_t *nl = memchr(d + at, '\n', hi - at);
        size_t e = nl ? (size_t)(nl - d) : hi;
        uint32_t s, l; parse(d + at, d + e, &s, &l); m->codes[s]++; top_add(&m->top, l, at);
        at = e + 1;
    }
}
static void join(Node *o, const Node *a, const Node *b) {
    o->b = addm(mulm(a->b, b->r), b->b); o->r = mulm(a->r, b->r);
    o->errors = a->errors + b->errors;
    for (int i = 0; i < NC; i++) o->codes[i] = a->codes[i] + b->codes[i];
    top_merge(&o->top, &a->top, &b->top);
}
static void build(Node *t, size_t L, const uint8_t *d, size_t n, size_t nch, int threads) {
#pragma omp parallel for schedule(dynamic, 16) num_threads(threads)
    for (size_t i = 0; i < L; i++) leaf(&t[L + i], d, i < nch ? start(d, n, i) : n, i < nch ? start(d, n, i + 1) : n);
    for (size_t i = L - 1; i; i--) join(&t[i], &t[2 * i], &t[2 * i + 1]);
}
static void update(Node *t, size_t L, const uint8_t *d, size_t n, size_t pos) {
    size_t i = pos / CHUNK;
    if (pos < start(d, n, i)) i--;
    leaf(&t[L + i], d, start(d, n, i), start(d, n, i + 1));
    for (size_t j = (L + i) / 2; j; j /= 2) join(&t[j], &t[2 * j], &t[2 * j + 1]);
}
static size_t diff(const Node *x, const Node *y, size_t L, const uint8_t *a, const uint8_t *b, size_t n) {
    if (x[1].b == y[1].b && x[1].r == y[1].r) return n;
    size_t j = 1;
    while (j < L) { j *= 2; if (x[j].b == y[j].b && x[j].r == y[j].r) j++; }
    size_t i = start(a, n, j - L);
    while (a[i] == b[i]) i++;
    return i;
}

static void show(const char *tag, uint64_t errors, const uint64_t *codes, const Top *t) {
    printf("res %s errors %llu\nres %s codes", tag, (unsigned long long)errors, tag);
    for (int i = 0; i < NC; i++) if (codes[i]) printf(" %d:%llu", i, (unsigned long long)codes[i]);
    printf("\nres %s top", tag);
    for (int i = 0; i < NT; i++) printf(" %u@%llu", t->lat[i], (unsigned long long)t->off[i]);
    printf("\n");
}
static void show_node(const char *tag, const Node *m) {
    uint64_t codes[NC];
    for (int i = 0; i < NC; i++) codes[i] = m->codes[i];
    show(tag, m->errors, codes, &m->top);
    printf("res %s root %016llx\n", tag, (unsigned long long)m->b);
}

int main(int argc, char **argv) {
    if (argc < 3) return 2;
    const char *mode = argv[1];
    size_t n, n2;
    uint8_t *a = map(argv[2], &n);
    size_t nch = (n + CHUNK - 1) / CHUNK, L = 1;
    while (L < nch) L *= 2;
    omp_set_num_threads(4);
    if (!strcmp(mode, "cold-count")) { printf("%llu\n", (unsigned long long)q_count(a, n, nch)); return 0; }
    if (!strcmp(mode, "cold-tree")) { Node *t = malloc(2 * L * sizeof *t); build(t, L, a, n, nch, 4); printf("%llu\n", (unsigned long long)t[1].errors); return 0; }
    uint8_t *b = map(argv[3], &n2);
    if (n2 != n) return 2;
    uint64_t warm = 0;
    for (size_t i = 0; i < n; i += 4096) warm += a[i] + b[i];
    if (warm == 1) puts("");
    if (!strcmp(mode, "scan")) {
        double v[4][7];
        uint64_t c = 0, codes[NC];
        Top top;
        size_t at = 0;
        for (int k = 0; k < 7; k++) {
            double t0 = now(); c = q_count(a, n, nch);
            double t1 = now(); q_codes(a, n, nch, codes);
            double t2 = now(); q_top(a, n, nch, &top);
            double t3 = now(); at = q_diff(a, b, n);
            double t4 = now();
            v[0][k] = t1 - t0; v[1][k] = t2 - t1; v[2][k] = t3 - t2; v[3][k] = t4 - t3;
        }
        show("old", c, codes, &top);
        printf("res diff %zu\n", at);
        q_codes(b, n, nch, codes); q_top(b, n, nch, &top);
        show("new", q_count(b, n, nch), codes, &top);
        printf("time count %.3f\ntime codes %.3f\ntime top %.3f\ntime diff %.3f\n", med(v[0], 7), med(v[1], 7), med(v[2], 7), med(v[3], 7));
    } else if (!strcmp(mode, "tree")) {
        size_t pos = strtoull(argv[4], NULL, 10);
        int threads = atoi(argv[5]);
        Node *x = malloc(2 * L * sizeof *x), *y = malloc(2 * L * sizeof *y);
        double bv[5], uv[101], dv[101];
        for (int k = 0; k < 5; k++) { double t0 = now(); build(x, L, a, n, nch, threads); bv[k] = now() - t0; }
        memcpy(y, x, 2 * L * sizeof *x);
        for (int k = 0; k < 101; k++) {
            update(y, L, a, n, pos);
            double t0 = now(); update(y, L, b, n, pos); uv[k] = now() - t0;
        }
        size_t at = 0;
        for (int k = 0; k < 101; k++) { double t0 = now(); at = diff(x, y, L, a, b, n); dv[k] = now() - t0; }
        show_node("old", &x[1]);
        show_node("new", &y[1]);
        printf("res diff %zu\n", at);
        printf("time build %.3f\ntime update %.4f\ntime diff %.4f\nmem tree_MB %.1f\n", med(bv, 5), med(uv, 101), med(dv, 101), 2.0 * L * sizeof(Node) / 1e6);
    }
    return 0;
}
