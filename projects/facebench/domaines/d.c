#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

static double now(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return t.tv_sec * 1e3 + t.tv_nsec / 1e6; }
static uint64_t lcg(uint64_t r) { return r * 6364136223846793005u + 1442695040888963407u; }
static void report(const char *name, double t, long v) { printf("%s_ms: %.0f\n%s: %ld\n", name, now() - t, name, v); }

#define N_SORT 4000000
/* The same pdqsort as ZC's std/sort, without bounds or overflow checks. */
#define SMALL 32
#define NINTHER 128
#define MED27 1024
#define SAMPLE 2048
#define PARTIAL 8
#define SWAP(x, y) do { int64_t t_ = (x); (x) = (y); (y) = t_; } while (0)

static void sort_le8(int64_t *s, long n) {
    if (n <= 1) return;
    /* ZC uses a sorting network here */
#define CS(i, j) do { int64_t x_ = s[i], y_ = s[j]; s[i] = x_ < y_ ? x_ : y_; s[j] = x_ < y_ ? y_ : x_; } while (0)
    switch (n) {
    case 2: CS(0,1); break;
    case 3: CS(0,1); CS(1,2); CS(0,1); break;
    case 4: CS(0,2); CS(1,3); CS(0,1); CS(2,3); CS(1,2); break;
    case 5: CS(0,3); CS(1,4); CS(0,2); CS(1,3); CS(0,1); CS(2,4); CS(1,2); CS(3,4); CS(2,3); break;
    case 6: CS(0,5); CS(1,3); CS(2,4); CS(1,2); CS(3,4); CS(0,3); CS(2,5); CS(0,1); CS(2,3); CS(4,5); CS(1,2); CS(3,4); break;
    case 7: CS(0,6); CS(2,3); CS(4,5); CS(0,2); CS(1,4); CS(3,6); CS(0,1); CS(2,5); CS(3,4); CS(1,2); CS(4,6); CS(2,3); CS(4,5); CS(1,2); CS(3,4); CS(5,6); break;
    default: CS(0,2); CS(1,3); CS(4,6); CS(5,7); CS(0,4); CS(1,5); CS(2,6); CS(3,7); CS(0,1); CS(2,3); CS(4,5); CS(6,7); CS(2,4); CS(3,5); CS(1,4); CS(3,6); CS(1,2); CS(3,4); CS(5,6); break;
    }
}

static void bidir_merge(int64_t *a, long lo, long mid, long hi) {
    long n = hi - lo, l1 = 0, r2 = n - 1, half = n >> 1;
    int64_t buf[32];
    for (long i = 0; i < n; i++) buf[i] = a[lo + i];
    for (long k = 0; k < half; k++) {
        long r1 = mid + k - l1;
        int64_t x = buf[l1 & 31], y = buf[r1 & 31];
        int tl = x <= y;
        a[lo + k] = tl ? x : y;
        l1 += tl;
        long l2 = mid + n - 2 - k - r2;
        int64_t u = buf[l2 & 31], v = buf[r2 & 31];
        int tr = v >= u;
        a[hi - 1 - k] = tr ? v : u;
        r2 -= tr;
    }
    if (n & 1) {
        long l2_end = mid + n - 2 - half - r2, r1_end = mid + half - l1;
        a[lo + half] = l1 == l2_end ? buf[l1 & 31] : buf[r1_end & 31];
    }
}

static void sort_small(int64_t *a, long lo, long hi) {
    long n = hi - lo, mid = n >> 1;
    if (n <= 1) return;
    if (n <= 8) { sort_le8(a + lo, n); return; }
    if (n <= 16) {
        sort_le8(a + lo, mid);
        sort_le8(a + lo + mid, n - mid);
        bidir_merge(a, lo, mid, hi);
        return;
    }
    long m1 = mid >> 1, m2 = mid + ((n - mid) >> 1);
    sort_le8(a + lo, m1);
    sort_le8(a + lo + m1, mid - m1);
    bidir_merge(a, lo, m1, lo + mid);
    sort_le8(a + lo + mid, m2 - mid);
    sort_le8(a + lo + m2, n - m2);
    bidir_merge(a, lo + mid, m2 - mid, hi);
    bidir_merge(a, lo, mid, hi);
}

static int partial_insertion(int64_t *a, long lo, long hi) {
    int64_t *s = a + lo;
    long m = hi - lo, moves = 0;
    for (long i = 1; i < m; i++) {
        int64_t v = s[i];
        if (v < s[i - 1]) {
            s[i] = s[i - 1];
            long pos = i - 1;
            if (++moves > PARTIAL) { s[pos] = v; return 0; }
            for (long k = 0; k < 9; k++) {
                long idx = i - 2 - k;
                if (idx < 0) break;
                int64_t cur = s[idx];
                if (cur <= v) break;
                s[idx + 1] = cur;
                pos = idx;
                if (++moves > PARTIAL) { s[pos] = v; return 0; }
            }
            s[pos] = v;
            if (pos > 0 && s[pos - 1] > v) return 0;
        }
    }
    return 1;
}

static void sift_down(int64_t *s, long start, long count) {
    long root = start;
    for (;;) {
        long child = root * 2 + 1;
        if (child >= count) break;
        if (child + 1 < count && s[child] < s[child + 1]) child++;
        if (s[root] >= s[child]) break;
        SWAP(s[root], s[child]);
        root = child;
    }
}

static void heap_sort(int64_t *a, long lo, long hi) {
    long count = hi - lo;
    if (count <= 1) return;
    for (long k = 0; k < count >> 1; k++) sift_down(a + lo, (count >> 1) - 1 - k, count);
    for (long k = 0; k < count - 1; k++) {
        long end = count - 1 - k;
        SWAP(a[lo], a[lo + end]);
        sift_down(a + lo, 0, end);
    }
}

static long med3(const int64_t *a, long i, long j, long k) {
    int ab = a[i] < a[j], ac = a[i] < a[k], bc = a[j] < a[k];
    long r = ab == bc ? j : k;
    return ab != ac ? i : r;
}

static long med9(const int64_t *a, long lo, long span) {
    long s = span >> 3;
    return med3(a, med3(a, lo, lo + s, lo + s * 2), med3(a, lo + s * 3, lo + s * 4, lo + s * 5),
                med3(a, lo + s * 6, lo + s * 7, lo + span - 1));
}

static long choose_pivot(const int64_t *a, long lo, long hi) {
    long n = hi - lo;
    if (n > MED27) {
        long third = n / 3;
        return med3(a, med9(a, lo, third), med9(a, lo + third, third), med9(a, lo + third * 2, hi - (lo + third * 2)));
    }
    if (n > NINTHER) return med9(a, lo, n);
    return med3(a, lo, lo + (n >> 1), hi - 1);
}

static int sampled(const int64_t *a, long lo, long hi, int reverse) {
    long n = hi - lo, s = n >> 3;
    if (n < 9) return 0;
    for (long k = 0; k < 8; k++) {
        int64_t x = a[lo + s * k], y = k == 7 ? a[hi - 1] : a[lo + s * (k + 1)];
        if (reverse ? x < y : x > y) return 0;
    }
    return 1;
}

static long partition_equal(int64_t *a, long lo, long hi) {
    int64_t *s = a + lo;
    long m = hi - lo, l = 0, r = m;
    int64_t piv = s[0];
    for (;;) {
        while (l < r && s[l] == piv) l++;
        while (r > l && s[r - 1] != piv) r--;
        if (l >= r) break;
        r--;
        SWAP(s[l], s[r]);
        l++;
    }
    return lo + l;
}

static long partition_lomuto(int64_t *a, long lo, long hi) {
    int64_t piv = a[lo], gap = a[lo + 1];
    long left = lo + 1, chunks = (hi - lo - 2) >> 1;
    for (long c = 0; c < chunks; c++) {
        long r = lo + 2 + c * 2;
        int64_t v0 = a[r];
        a[r - 1] = a[left];
        a[left] = v0;
        left += v0 < piv;
        int64_t v1 = a[r + 1];
        a[r] = a[left];
        a[left] = v1;
        left += v1 < piv;
    }
    long k = lo + 2 + chunks * 2;
    if (k < hi) {
        int64_t v = a[k];
        a[k - 1] = a[left];
        a[left] = v;
        left += v < piv;
    }
    a[hi - 1] = a[left];
    a[left] = gap;
    left += gap < piv;
    long p = left - 1;
    a[lo] = a[p];
    a[p] = piv;
    return p;
}

static void sort_i64(int64_t *a, long total) {
    if (total <= SMALL) { sort_small(a, 0, total); return; }
    long st_lo[64], st_hi[64], st_bad[64], sp = 0, lo = 0, hi = total, bad = 2;
    int st_left[64], leftmost = 1;
    for (long x = total; x > 1; x >>= 1) bad += 2;
#define POP() do { if (sp <= 0) return; sp--; lo = st_lo[sp]; hi = st_hi[sp]; bad = st_bad[sp]; leftmost = st_left[sp]; } while (0)
    for (;;) {
        long n = hi - lo;
        if (n <= SMALL) { sort_small(a, lo, hi); POP(); continue; }
        int check = n > SAMPLE || (lo == 0 && hi == total);
        if (check && sampled(a, lo, hi, 0)) {
            if (partial_insertion(a, lo, hi)) { POP(); continue; }
        } else if (check && sampled(a, lo, hi, 1)) {
            for (long i = lo, j = hi - 1; i < j; i++, j--) SWAP(a[i], a[j]);
            if (partial_insertion(a, lo, hi)) { POP(); continue; }
        }
        long pi = choose_pivot(a, lo, hi);
        SWAP(a[lo], a[pi]);
        if (!leftmost && lo > 0 && a[lo - 1] == a[lo]) { lo = partition_equal(a, lo, hi); continue; }
        long p = partition_lomuto(a, lo, hi);
        long ls = p - lo, rs = hi - (p + 1);
        if (ls < (n >> 3) || rs < (n >> 3)) {
            if (--bad <= 0) { heap_sort(a, lo, hi); POP(); continue; }
            if (ls >= SMALL) {
                long q = ls >> 2;
                SWAP(a[lo], a[lo + q]); SWAP(a[p - 1], a[p - q]);
                if (ls > NINTHER) {
                    SWAP(a[lo + 1], a[lo + q + 1]); SWAP(a[lo + 2], a[lo + q + 2]);
                    SWAP(a[p - 2], a[p - q - 1]); SWAP(a[p - 3], a[p - q - 2]);
                }
            }
            if (rs >= SMALL) {
                long q = rs >> 2, r0 = p + 1;
                SWAP(a[r0], a[r0 + q]); SWAP(a[hi - 1], a[hi - q]);
                if (rs > NINTHER) {
                    SWAP(a[r0 + 1], a[r0 + q + 1]); SWAP(a[r0 + 2], a[r0 + q + 2]);
                    SWAP(a[hi - 2], a[hi - q - 1]); SWAP(a[hi - 3], a[hi - q - 2]);
                }
            }
        }
        if (ls > rs) {
            if (ls > 1 && sp < 64) { st_lo[sp] = lo; st_hi[sp] = p; st_bad[sp] = bad; st_left[sp] = leftmost; sp++; }
            lo = p + 1;
            leftmost = 0;
        } else {
            if (rs > 1 && sp < 64) { st_lo[sp] = p + 1; st_hi[sp] = hi; st_bad[sp] = bad; st_left[sp] = 0; sp++; }
            hi = p;
        }
    }
}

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
    for (int k = 0; k < 3; k++) { memcpy(work, src, N_SORT * 8); sort_i64(work, N_SORT); acc += work[1000 + k]; }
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
