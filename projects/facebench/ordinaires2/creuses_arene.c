#include "common.h"
typedef struct { long n; long *first; int32_t *col; double *val; } Csr;
// creuses.c with every array carved from one block, as creuses.zc lays them out.
// The C compiler can then no longer tell that the arrays are distinct.
static char *ar; static char *carve(long bytes) { char *p = ar; ar += (bytes + 63) & ~63L; return p; }
static Csr make(long n, int per_row) {
    Csr m = { n, (long*)carve((n + 1) * sizeof(long)), (int32_t*)carve(n * per_row * 4), (double*)carve(n * per_row * 8) };
    for (long i = 0; i <= n; i++) m.first[i] = i * per_row;
    for (long k = 0; k < n * per_row; k++) { m.col[k] = next() % n; m.val[k] = 1 + next() % 9; }
    return m;
}
static void run(const char *name, long n, int per_row, int repeat) {
    Csr a = make(n, per_row), b = make(n, per_row);
    double *acc = (double*)carve(n*8); for (long i=0;i<n;i++) acc[i]=0;
    long *seen = (long*)carve(n * 8), cap = n * per_row * per_row;
    int32_t *touched = (int32_t*)carve(n * 4), *out_col = (int32_t*)carve(cap * 4);
    double *out_val = (double*)carve(cap * 8);
    long *out_first = (long*)carve((n + 1) * 8);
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
    ar = aligned_alloc(64, 1L << 30);
    run("creuses_petit", 2000, 10, 500);
    run("creuses_grand", 100000, 20, 1);
}
