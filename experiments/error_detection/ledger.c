/* Double-entry bookkeeping for a table.
 *
 * The table holds signed 64-bit values that never wrap (ZC traps signed overflow).
 * Beside it, three sums over the *intended* deltas, modulo p = 2^61 - 1:
 *     s0 = sum d,   s1 = sum (row+1) * d,   h = sum d * r^row     (r random)
 * At a sync point the same sums are recomputed from the table. Any difference is
 * an error; s1/s0 names the row when a single row is wrong, and h confirms it.
 *
 *   gcc -O3 -march=native -pthread ledger.c -o ledger && ./ledger
 */
#include <inttypes.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/random.h>
#include <time.h>

#define P ((1ull << 61) - 1)
#define LOW 11 /* r^row = high[row >> LOW] * low[row & mask]: two small tables */

static uint64_t addm(uint64_t a, uint64_t b) { uint64_t s = a + b; return s >= P ? s - P : s; }
static uint64_t subm(uint64_t a, uint64_t b) { return a >= b ? a - b : a + P - b; }
static uint64_t mulm(uint64_t a, uint64_t b) {
    unsigned __int128 x = (unsigned __int128)a * b;
    return addm((uint64_t)(x & P), (uint64_t)(x >> 61));
}
static uint64_t field(int64_t v) { return v >= 0 ? (uint64_t)v % P : subm(0, (uint64_t)(-(v + 1)) % P + 1); }
static uint64_t inv(uint64_t a) {
    uint64_t r = 1, e = P - 2;
    for (; e; e >>= 1, a = mulm(a, a))
        if (e & 1) r = mulm(r, a);
    return r;
}

typedef struct { uint64_t s0, s1, h; } Sums;
static uint64_t low_pow[1 << LOW], high_pow[1 << 12];

static uint64_t power(size_t i) { return mulm(high_pow[i >> LOW], low_pow[i & ((1 << LOW) - 1)]); }
static void set_point(uint64_t r) {
    low_pow[0] = high_pow[0] = 1;
    for (int i = 1; i < 1 << LOW; i++) low_pow[i] = mulm(low_pow[i - 1], r);
    uint64_t step = mulm(low_pow[(1 << LOW) - 1], r);
    for (int i = 1; i < 1 << 12; i++) high_pow[i] = mulm(high_pow[i - 1], step);
}
static inline void record(Sums *s, size_t row, int64_t d) {
    uint64_t e = field(d);
    s->s0 = addm(s->s0, e);
    s->s1 = addm(s->s1, mulm(row + 1, e));
    s->h = addm(s->h, mulm(power(row), e));
}
static Sums scan(const int64_t *t, size_t n) {
    Sums s = {0, 0, 0};
    for (size_t i = 0; i < n; i++)
        if (t[i]) record(&s, i, t[i]);
    return s;
}
/* -2: clean, -1: wrong in more than one row, otherwise the wrong row */
static long check(const Sums *want, const int64_t *t, size_t n) {
    Sums got = scan(t, n);
    uint64_t e0 = subm(got.s0, want->s0), e1 = subm(got.s1, want->s1), eh = subm(got.h, want->h);
    if (!e0 && !e1 && !eh) return -2;
    if (e0) {
        uint64_t row = mulm(e1, inv(e0));
        if (row >= 1 && row <= n && mulm(e0, power(row - 1)) == eh) return (long)row - 1;
    }
    return -1;
}

static uint64_t st = 2027;
static uint64_t rnd(void) {
    uint64_t z = (st += 0x9E3779B97F4A7C15ull);
    z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ull;
    z = (z ^ (z >> 27)) * 0x94D049BB133111EBull;
    return z ^ (z >> 31);
}
static uint64_t fresh_point(void) {
    uint64_t r = 0;
    while (r < 2 || r >= P) {
        if (getrandom(&r, sizeof r, 0) != sizeof r) exit(1);
        r &= P;
    }
    return r;
}

/* ---- injected errors ------------------------------------------------------ */

enum { BITFLIP, LOST, DOUBLED, WRONG_ROW, WRONG_AMOUNT, COMPENSATED, PATTERN_121,
       BOTH_SIDES_UNBALANCED, BOTH_SIDES_BALANCED, KINDS };
static const char *NAMES[KINDS] = {
    "bit flipped in memory", "delta lost", "delta applied twice", "delta on the wrong row",
    "wrong amount written (one side)", "+d and -d on two rows", "+d -2d +d on three rows",
    "wrong amount on both sides, unbalanced", "wrong amount on both sides, balanced"};

static void campaign(void) {
    enum { N = 4096, TRIALS = 2000, MOVES = 64 };
    static int64_t t[N];
    printf("%-42s %9s %9s %9s %9s %9s\n", "injected error", "law", "s0+s1", "h", "located", "n");
    for (int kind = 0; kind < KINDS; kind++) {
        int law = 0, plain = 0, hashed = 0, located = 0;
        for (int trial = 0; trial < TRIALS; trial++) {
            set_point(fresh_point());
            Sums want = {0, 0, 0};
            for (size_t i = 0; i < N; i++) { t[i] = 1000000; record(&want, i, 1000000); }
            int bad = (int)(rnd() % MOVES);
            size_t victim = 0;
            for (int m = 0; m < MOVES; m++) {
                size_t from = rnd() % N, to = rnd() % N;
                if (to == from) to = (to + 1) % N;
                int64_t a = 1 + (int64_t)(rnd() % 1000), debit = a, credit = a;
                if (m == bad && kind == BOTH_SIDES_UNBALANCED) credit = a + 7;
                if (m == bad && kind == BOTH_SIDES_BALANCED) debit = credit = a + 7;
                record(&want, from, -debit);
                record(&want, to, credit);
                if (m == bad && kind == LOST) { t[from] -= debit; victim = to; continue; }
                if (m == bad && kind == DOUBLED) { t[to] += credit; victim = to; }
                if (m == bad && kind == WRONG_ROW) { t[from] -= debit; t[(to + 1) % N] += credit; continue; }
                if (m == bad && kind == WRONG_AMOUNT) { t[from] -= debit; t[to] += credit + 7; victim = to; continue; }
                t[from] -= debit;
                t[to] += credit;
            }
            size_t j = 1 + rnd() % (N - 2);
            int64_t d = 1 + (int64_t)(rnd() % 1000);
            if (kind == BITFLIP) { victim = j; t[j] = (int64_t)((uint64_t)t[j] ^ (1ull << (rnd() % 64))); }
            if (kind == COMPENSATED) { t[j] += d; t[(j + 1 + rnd() % (N - 1)) % N] -= d; }
            if (kind == PATTERN_121) { t[j - 1] += d; t[j] -= 2 * d; t[j + 1] += d; }
            __int128 total = 0;
            for (size_t i = 0; i < N; i++) total += t[i];
            law += total != (__int128)N * 1000000;
            Sums got = scan(t, N);
            plain += got.s0 != want.s0 || got.s1 != want.s1;
            hashed += got.h != want.h;
            long where = check(&want, t, N);
            if (kind == BITFLIP || kind == LOST || kind == DOUBLED || kind == WRONG_AMOUNT)
                located += where == (long)victim;
        }
        printf("%-42s %9d %9d %9d %9d %9d\n", NAMES[kind], law, plain, hashed, located, TRIALS);
    }
}

/* ---- a real race ------------------------------------------------------------ */

enum { THREADS = 4, ROWS = 64, OPS = 20000 };
static volatile int64_t shared[ROWS];
typedef struct { Sums sums; uint64_t seed; pthread_barrier_t *go; } Worker;

static void *worker(void *arg) {
    Worker *w = arg;
    uint64_t x = w->seed;
    pthread_barrier_wait(w->go);
    for (int i = 0; i < OPS; i++) {
        x ^= x << 13; x ^= x >> 7; x ^= x << 17;
        size_t row = x % ROWS;
        record(&w->sums, row, 1);
        shared[row] = shared[row] + 1; /* not atomic: the bug under test */
    }
    return NULL;
}

static void race(void) {
    int damaged = 0, flagged = 0, runs = 200;
    set_point(fresh_point());
    for (int run = 0; run < runs; run++) {
        pthread_t th[THREADS];
        pthread_barrier_t go;
        pthread_barrier_init(&go, NULL, THREADS);
        Worker w[THREADS];
        memset((void *)shared, 0, sizeof shared);
        for (int k = 0; k < THREADS; k++) {
            w[k] = (Worker){{0, 0, 0}, rnd() | 1, &go};
            pthread_create(&th[k], NULL, worker, &w[k]);
        }
        Sums all = {0, 0, 0};
        for (int k = 0; k < THREADS; k++) {
            pthread_join(th[k], NULL);
            all.s0 = addm(all.s0, w[k].sums.s0);
            all.s1 = addm(all.s1, w[k].sums.s1);
            all.h = addm(all.h, w[k].sums.h);
        }
        int64_t copy[ROWS], total = 0;
        for (int i = 0; i < ROWS; i++) total += copy[i] = shared[i];
        damaged += total != (int64_t)THREADS * OPS;
        flagged += check(&all, copy, ROWS) != -2;
        pthread_barrier_destroy(&go);
    }
    printf("\nunsynchronised threads: %d runs, %d lost updates, %d flagged\n", runs, damaged, flagged);
}

/* ---- cost -------------------------------------------------------------------- */

static double now(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return (double)t.tv_sec + 1e-9 * (double)t.tv_nsec;
}

static void cost(size_t n) {
    enum { OPS_ = 1 << 24 };
    int64_t *t = calloc(n, sizeof *t), *shadow = calloc(n, sizeof *t);
    set_point(fresh_point());
    double best[3] = {1e9, 1e9, 1e9}, scan_s = 1e9;
    Sums s = {0, 0, 0};
    for (int rep = 0; rep < 5; rep++)
        for (int mode = 0; mode < 3; mode++) {
            uint64_t x = 88172645463325252ull;
            double a = now();
            for (int i = 0; i < OPS_; i++) {
                x ^= x << 13; x ^= x >> 7; x ^= x << 17;
                size_t row = x & (n - 1);
                int64_t d = (int64_t)(x >> 54) - 512;
                if (__builtin_add_overflow(t[row], d, &t[row])) abort();
                if (mode == 1) record(&s, row, d);
                if (mode == 2) shadow[row] += d;
                /* keep every store and every sum alive */
                __asm__ volatile("" ::"r"(t), "r"(shadow), "r"(s.s0), "r"(s.s1), "r"(s.h) : "memory");
            }
            double el = now() - a;
            if (el < best[mode]) best[mode] = el;
        }
    for (int rep = 0; rep < 5; rep++) {
        double a = now();
        Sums g = scan(t, n);
        double el = now() - a;
        __asm__ volatile("" ::"r"(g.h));
        if (el < scan_s) scan_s = el;
    }
    printf("%8zu rows: delta %.2f ns | with ledger %.2f ns (+%.2f) | with a second copy %.2f ns | scan %.2f ns/row\n",
           n, best[0] / OPS_ * 1e9, best[1] / OPS_ * 1e9, (best[1] - best[0]) / OPS_ * 1e9,
           best[2] / OPS_ * 1e9, scan_s / (double)n * 1e9);
    free(t);
    free(shadow);
}

int main(void) {
    campaign();
    race();
    printf("\n");
    cost(1u << 10);
    cost(1u << 16);
    cost(1u << 22);
    printf("\nmiss bound when several rows are wrong, r unknown to the error: (rows-1)/p = %.1e for 2^22 rows\n",
           (double)((1u << 22) - 1) / (double)P);
    return 0;
}
