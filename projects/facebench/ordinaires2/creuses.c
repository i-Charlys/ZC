#include "common.h"
typedef struct { long n; long *first; int32_t *col; double *val; } Csr;
static Csr make(long n, int per_row) {
    Csr m = { n, malloc((n + 1) * sizeof(long)), malloc(n * per_row * 4), malloc(n * per_row * 8) };
    for (long i = 0; i <= n; i++) m.first[i] = i * per_row;
    for (long k = 0; k < n * per_row; k++) { m.col[k] = next() % n; m.val[k] = 1 + next() % 9; }
    return m;
}
static void run(const char *name, long n, int per_row, int repeat) {
    Csr a = make(n, per_row), b = make(n, per_row);
    double *acc = calloc(n, 8);
    long *seen = malloc(n * sizeof *seen), cap = n * per_row * per_row;
    int32_t *touched = malloc(n * 4), *out_col = malloc(cap * 4);
    double *out_val = malloc(cap * 8);
    long *out_first = malloc((n + 1) * sizeof *out_first);
    uint64_t answer = 0;
    double t = now();
    for (int r = 0; r < repeat; r++) {
        long nnz = 0;
        for (long j = 0; j < n; j++) seen[j] = -1;
        for (long i = 0; i < n; i++) {
            long count = 0;
            out_first[i] = nnz;
            for (long p = a.first[i]; p < a.first[i + 1]; p++) {
                long j = a.col[p];
                double av = a.val[p];
                for (long q = b.first[j]; q < b.first[j + 1]; q++) {
                    long c = b.col[q];
                    if (seen[c] != i) { seen[c] = i; acc[c] = 0.0; touched[count++] = c; }
                    acc[c] += av * b.val[q];
                }
            }
            for (long k = 0; k < count; k++) { out_col[nnz] = touched[k]; out_val[nnz] = acc[touched[k]]; nnz++; }
        }
        out_first[n] = nnz;
        answer = nnz;
        for (long k = 0; k < nnz; k++) answer = answer * 31 + out_col[k] + (uint64_t)out_val[k] * 7;
    }
    report(name, now() - t, (int64_t)answer);
}
int main(void) {
    run("creuses_petit", 2000, 10, 500);
    run("creuses_grand", 100000, 20, 1);
}
