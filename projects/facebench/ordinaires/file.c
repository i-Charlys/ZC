#include "common.h"
static void push(int64_t *h, long *n, int64_t x) {
    long i = (*n)++;
    while (i > 0) {
        long p = (i - 1) / 2;
        if (h[p] <= x) break;
        h[i] = h[p];
        i = p;
    }
    h[i] = x;
}
static int64_t pop(int64_t *h, long *n) {
    int64_t top = h[0], x = h[--*n];
    long i = 0;
    for (;;) {
        long c = 2 * i + 1;
        if (c >= *n) break;
        if (c + 1 < *n && h[c + 1] < h[c]) c++;
        if (x <= h[c]) break;
        h[i] = h[c];
        i = c;
    }
    h[i] = x;
    return top;
}
static void run(const char *name, long size, long ops) {
    int64_t *heap = malloc((size + 1) * 8), answer = 0;
    long n = 0;
    for (long i = 0; i < size; i++) push(heap, &n, next() % 1000000);
    double t = now();
    for (long i = 0; i < ops; i++) {
        int64_t x = pop(heap, &n);
        answer += x;
        push(heap, &n, x + 1 + next() % 100000);
    }
    report(name, now() - t, answer);
    free(heap);
}
int main(void) {
    run("file_petit", 1000, 10000000);
    run("file_grand", 1000000, 10000000);
}
