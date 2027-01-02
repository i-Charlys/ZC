#include "common.h"
typedef struct { const char *p; uint32_t len; } Str;
static int cmp(const void *x, const void *y) {
    const Str *a = x, *b = y;
    int r = memcmp(a->p, b->p, a->len < b->len ? a->len : b->len);
    return r ? r : (int)a->len - (int)b->len;
}
static void run(const char *name, long n, int repeat) {
    char *text = malloc(n * 20);
    Str *src = malloc(n * sizeof *src), *work = malloc(n * sizeof *work);
    long size = 0;
    for (long i = 0; i < n; i++) {
        uint32_t len = 5 + next() % 16;
        src[i].p = text + size;
        src[i].len = len;
        for (uint32_t j = 0; j < len; j++) text[size++] = 'a' + next() % 26;
    }
    uint64_t h = 0;
    double t = now();
    for (int k = 0; k < repeat; k++) {
        memcpy(work, src, n * sizeof *src);
        qsort(work, n, sizeof *work, cmp);
        h = 0;
        for (long i = 0; i < n; i++)
            h = h * 1099511628211u + work[i].len * 1000 + (uint8_t)work[i].p[0] * 7 + (uint8_t)work[i].p[work[i].len - 1];
    }
    report(name, now() - t, (int64_t)h);
    free(text); free(src); free(work);
}
int main(void) {
    run("chaines_petit", 100000, 10);
    run("chaines_grand", 3000000, 1);
}
