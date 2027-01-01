#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

static double now(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return t.tv_sec * 1e3 + t.tv_nsec / 1e6; }
static uint64_t lcg(uint64_t r) { return r * 6364136223846793005u + 1442695040888963407u; }
static void report(const char *name, double t, long v) { printf("%s_ms: %.0f\n%s: %ld\n", name, now() - t, name, v); }

#define N_SORT 4000000
static int cmp(const void *a, const void *b) { int64_t x = *(const int64_t *)a, y = *(const int64_t *)b; return (x > y) - (x < y); }

#define SLOTS (1 << 21)
#define KEYS (1 << 20)

static int64_t fib(int64_t n) { return n < 2 ? n : fib(n - 1) + fib(n - 2); }
static int64_t gcd(int64_t a, int64_t b) { while (b != 0) { int64_t t = a % b; a = b; b = t; } return a; }

typedef struct Node { struct Node *l, *r; } Node;
static Node *make(int d) { Node *n = malloc(sizeof *n); n->l = d ? make(d - 1) : NULL; n->r = d ? make(d - 1) : NULL; return n; }
static long count(Node *n) { return n ? 1 + count(n->l) + count(n->r) : 0; }
static void drop(Node *n) { if (n) { drop(n->l); drop(n->r); free(n); } }

int main(void) {
    uint64_t r = now() > 0;
    int64_t *src = malloc(N_SORT * 8), *work = malloc(N_SORT * 8);
    for (long i = 0; i < N_SORT; i++) { r = lcg(r); src[i] = (int64_t)(r >> 20); }
    double t = now(); long acc = 0;
    for (int k = 0; k < 3; k++) { memcpy(work, src, N_SORT * 8); qsort(work, N_SORT, 8, cmp); acc += work[1000 + k]; }
    report("sort", t, acc);

    uint64_t *keys = malloc(KEYS * 8), *tk = calloc(SLOTS, 8), *tc = calloc(SLOTS, 8);
    for (long i = 0; i < KEYS; i++) { r = lcg(r); keys[i] = (r >> 8) | 1; }
    t = now();
    for (long i = 0; i < 20000000; i++) {
        r = lcg(r);
        uint64_t key = keys[(r >> 33) & (KEYS - 1)];
        uint64_t s = (key * 11400714819323198485u) >> 43;
        while (tk[s] != 0 && tk[s] != key) s = (s + 1) & (SLOTS - 1);
        tk[s] = key; tc[s]++;
    }
    acc = 0; for (long i = 0; i < SLOTS; i++) acc += tc[i] * tc[i];
    report("hash", t, acc);

    long n_text = 1 << 26;
    uint8_t *text = malloc(n_text);
    for (long i = 0; i < n_text; i++) { r = lcg(r); text[i] = (r >> 33) % 6 == 0 ? ' ' : 'a' + (r >> 40) % 26; }
    t = now();
    long words = 0, len = 0; uint64_t h = 14695981039346656037u, mix = 0;
    for (long i = 0; i < n_text; i++) {
        uint8_t c = text[i];
        if (c == ' ') {
            if (len > 0) { words++; mix += h; }
            len = 0; h = 14695981039346656037u;
        } else { len++; h = (h ^ c) * 1099511628211u; }
    }
    report("split", t, words + (long)(mix >> 32));

    char *js = malloc(16 << 20); long used = 0;
    for (long i = 0; i < 200000; i++) { r = lcg(r); used += sprintf(js + used, "{\"id\":%ld,\"v\":%ld,\"name\":\"abc\"}\n", i, (long)(r >> 50)); }
    t = now(); acc = 0;
    for (char *p = js; p < js + used;) {
        /* no JSON parser in the C library: the field is searched by hand */
        char *end = memchr(p, '\n', js + used - p);
        char *q = p; while (q < end && memcmp(q, "\"v\":", 4) != 0) q++;
        long v = 0; for (q += 4; *q >= '0' && *q <= '9'; q++) v = v * 10 + *q - '0';
        acc += v; p = end + 1;
    }
    report("json", t, acc);

    t = now(); acc = 0;
    for (int k = 0; k < 40; k++) { Node *root = make(16); acc += count(root); drop(root); }
    report("tree", t, acc);

    t = now();
    report("fib", t, fib(34 + (now() > 0)));

    t = now(); acc = 0;
    for (long i = 1; i < 3000000; i++) acc += gcd(i * 7919 + (long)(r >> 60), 1000003 + i);
    report("gcd", t, acc);
    return 0;
}
