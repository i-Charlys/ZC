/* The C host of the ZC kernels: map the files, give memory, read the clock, print.
 * ZC cannot map a file and read it from several threads by itself (see ../README.md).
 * Same modes and output as ../c/bench.c. */
#define _GNU_SOURCE
#include "kernels.c" /* generated: zc kernels.zc --emit-lib --emit-c kernels.c */
#include <fcntl.h>
#include <sys/mman.h>
#include <sys/stat.h>

static double ms(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return t.tv_sec * 1e3 + t.tv_nsec / 1e6; }
static int cmpd(const void *a, const void *b) { double x = *(const double *)a, y = *(const double *)b; return (x > y) - (x < y); }
static double med(double *v, int n) { qsort(v, n, sizeof *v, cmpd); return v[n / 2]; }
static Zc_SLRO_R_P_u8 map(const char *path) {
    int fd = open(path, O_RDONLY);
    struct stat st;
    if (fd < 0 || fstat(fd, &st)) { perror(path); exit(1); }
    void *p = mmap(NULL, st.st_size, PROT_READ, MAP_SHARED, fd, 0);
    if (p == MAP_FAILED) exit(1);
    close(fd);
    return (Zc_SLRO_R_P_u8){p, (uint32_t)st.st_size};
}
static void show(const char *tag, uint64_t errors, const uint64_t *codes, const ZcStruct_Top *t) {
    printf("res %s errors %llu\nres %s codes", tag, (unsigned long long)errors, tag);
    for (int i = 0; i < 600; i++) if (codes[i]) printf(" %d:%llu", i, (unsigned long long)codes[i]);
    printf("\nres %s top", tag);
    for (int i = 0; i < 10; i++) printf(" %u@%llu", t->lat.data[i], (unsigned long long)t->off.data[i]);
    printf("\n");
}
static void show_node(const char *tag, const ZcStruct_Node *m) {
    uint64_t codes[600];
    for (int i = 0; i < 600; i++) codes[i] = m->codes.data[i];
    show(tag, m->errors, codes, &m->top);
    printf("res %s root %016llx\n", tag, (unsigned long long)m->b);
}

int main(int argc, char **argv) {
    if (argc < 3) return 2;
    const char *mode = argv[1];
    Zc_SLRO_R_P_u8 a = map(argv[2]);
    int64_t n = a.len, chunks = (n + 65535) / 65536;
    uint32_t L = 1;
    while (L < chunks) L *= 2;
    uint64_t *cm = malloc(chunks * 8);
    Zc_SLRW_R_P_u64 counts = {.data = (uint8_t *)cm, .typed = cm, .len = (uint32_t)chunks};
    Zc_SLRW_R_S_Codes pc = {malloc(chunks * sizeof(ZcStruct_Codes)), (uint32_t)chunks};
    Zc_SLRW_R_S_Top pt = {malloc(chunks * sizeof(ZcStruct_Top)), (uint32_t)chunks};
    int64_t dm[2048];
    Zc_SLRW_R_P_i64 pd = {.data = (uint8_t *)dm, .typed = dm, .len = 2048};
    ZcStruct_Codes codes;
#define TREE(x) \
    ZcStruct_Node *x##p = malloc(2 * L * sizeof *x##p); \
    Zc_SLRW_R_S_Node x = {(uint8_t *)x##p, 2 * L}, x##l = {(uint8_t *)(x##p + L), L}
    if (!strcmp(mode, "cold-count")) { printf("%llu\n", (unsigned long long)zc_fn_q_count(a, counts)); return 0; }
    if (!strcmp(mode, "cold-tree")) { TREE(t); zc_fn_build(t, tl, a, chunks); printf("%llu\n", (unsigned long long)tp[1].errors); return 0; }
    Zc_SLRO_R_P_u8 b = map(argv[3]);
    uint64_t warm = 0;
    for (int64_t i = 0; i < n; i += 4096) warm += a.data[i] + b.data[i];
    if (warm == 1) puts("");
    if (!strcmp(mode, "scan")) {
        double v[4][7];
        uint64_t c = 0;
        int64_t at = 0;
        ZcStruct_Top top;
        for (int k = 0; k < 7; k++) {
            double t0 = ms(); c = zc_fn_q_count(a, counts);
            double t1 = ms(); memset(&codes, 0, sizeof codes); zc_fn_q_codes(a, pc, &codes);
            double t2 = ms(); top = zc_fn_q_top(a, pt);
            double t3 = ms(); at = zc_fn_q_diff(a, b, pd);
            double t4 = ms();
            v[0][k] = t1 - t0; v[1][k] = t2 - t1; v[2][k] = t3 - t2; v[3][k] = t4 - t3;
        }
        show("old", c, codes.c.data, &top);
        printf("res diff %lld\n", (long long)at);
        memset(&codes, 0, sizeof codes); zc_fn_q_codes(b, pc, &codes);
        top = zc_fn_q_top(b, pt);
        show("new", zc_fn_q_count(b, counts), codes.c.data, &top);
        printf("time count %.3f\ntime codes %.3f\ntime top %.3f\ntime diff %.3f\n", med(v[0], 7), med(v[1], 7), med(v[2], 7), med(v[3], 7));
    } else if (!strcmp(mode, "tree")) {
        int64_t pos = strtoll(argv[4], NULL, 10);
        int threads = atoi(argv[5]);
        TREE(x); TREE(y);
        double bv[5], uv[101], dv[101];
        for (int k = 0; k < 5; k++) {
            double t0 = ms();
            if (threads == 1) zc_fn_build_one_core(x, a, chunks); else zc_fn_build(x, xl, a, chunks);
            bv[k] = ms() - t0;
        }
        memcpy(yp, xp, 2 * L * sizeof *xp);
        for (int k = 0; k < 101; k++) {
            zc_fn_update(y, a, chunks, pos);
            double t0 = ms(); zc_fn_update(y, b, chunks, pos); uv[k] = ms() - t0;
        }
        int64_t at = 0;
        for (int k = 0; k < 101; k++) { double t0 = ms(); at = zc_fn_diff(x, y, a, b); dv[k] = ms() - t0; }
        show_node("old", &xp[1]);
        show_node("new", &yp[1]);
        printf("res diff %lld\n", (long long)at);
        printf("time build %.3f\ntime update %.4f\ntime diff %.4f\nmem tree_MB %.1f\n", med(bv, 5), med(uv, 101), med(dv, 101), 2.0 * L * sizeof *xp / 1e6);
    }
    return 0;
}
