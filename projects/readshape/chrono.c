/* Where the time goes on small files that are not in memory: std/flow and the ring
 * of ring.c, the same kernel, both timed from before the folder is listed. std/flow
 * with a group's files taken one by one, against a group a reader and one file a unit;
 * the ring by inode, as the folder gives, by name. See petits.sh. Linux. */
#include "chrono.h"
#include <stdarg.h>
#include <stdbool.h>
#include <stdatomic.h>
#define main bench_main
#include "bench.c"
#undef main
#include <sys/resource.h>
#include <sys/wait.h>
#undef openat
#undef open
#undef pread
#undef fstat
#undef close
#undef pthread_cond_wait

/* zc_flow.c built three times (petits.sh): as it is; a group of files to one reader, as
 * before; and one file a unit, a reader taking nothing else. */
typedef struct Flow Flow;
typedef void Rule(const uint8_t *, uint32_t, uint64_t *);
#define BUILD(p)                                                   \
    Flow *p##open(const char *path, bool any_order, int32_t *err); \
    int64_t p##sum(Flow *w, Rule *rule, uint64_t *sums, uint64_t room); \
    uint32_t p##requests(const Flow *w);                           \
    void p##close(Flow *w);
BUILD(zc_flow_)
BUILD(groups_)
BUILD(files_)
static const struct {
    Flow *(*open)(const char *, bool, int32_t *);
    int64_t (*sum)(Flow *, Rule *, uint64_t *, uint64_t);
    uint32_t (*requests)(const Flow *);
    void (*close)(Flow *);
} build[] = {{zc_flow_open, zc_flow_sum, zc_flow_requests, zc_flow_close},
             {groups_open, groups_sum, groups_requests, groups_close},
             {files_open, files_sum, files_requests, files_close}};

enum { OPEN, READ, STAT, CLOSE, OPS };
static atomic_ullong spent[OPS], calls[OPS];
static double waited;
static pthread_t program;

static uint64_t ns(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return t.tv_sec * 1000000000ull + t.tv_nsec;
}
static void add(int op, uint64_t from) {
    atomic_fetch_add(&spent[op], ns() - from);
    atomic_fetch_add(&calls[op], 1);
}
int timed_openat(int dir, const char *name, int flags) {
    uint64_t from = ns();
    int r = openat(dir, name, flags);
    add(OPEN, from);
    return r;
}
int timed_open(const char *name, int flags, ...) {
    va_list more;
    va_start(more, flags);
    int mode = flags & O_CREAT ? va_arg(more, int) : 0;
    va_end(more);
    uint64_t from = ns();
    int r = open(name, flags, mode);
    add(OPEN, from);
    return r;
}
ssize_t timed_pread(int fd, void *buf, size_t n, off_t off) {
    uint64_t from = ns();
    ssize_t r = pread(fd, buf, n, off);
    add(READ, from);
    return r;
}
int timed_fstat(int fd, struct stat *s) {
    uint64_t from = ns();
    int r = fstat(fd, s);
    add(STAT, from);
    return r;
}
int timed_close(int fd) {
    uint64_t from = ns();
    int r = close(fd);
    add(CLOSE, from);
    return r;
}
int timed_wait(pthread_cond_t *c, pthread_mutex_t *m) {
    int mine = pthread_equal(pthread_self(), program);
    uint64_t from = ns();
    int r = pthread_cond_wait(c, m);
    if (mine) waited += (ns() - from) / 1e6;
    return r;
}

static void rule(const uint8_t *lines, uint32_t n, uint64_t *acc) { c_kernel(lines, n, acc); }

enum { BY_FOLDER, BY_NAME, BY_INODE };
typedef struct { char *name; uint64_t ino; } Found;
static int found_by_name(const void *a, const void *b) { return strcmp(((const Found *)a)->name, ((const Found *)b)->name); }
static int found_by_inode(const void *a, const void *b) {
    uint64_t x = ((const Found *)a)->ino, y = ((const Found *)b)->ino;
    return (x > y) - (x < y);
}

typedef struct {
    double list, read, waited, ms[OPS], calls[OPS], kib, readers;
    uint64_t out[2];
} Run;

/* In a process of its own, from before the folder is listed to the answer. */
static void once(int flow, int order, int threads, Run *r) { /* flow: 1 + the build */
    program = pthread_self();
    memset(r, 0, sizeof *r);
    uint64_t t0 = ns(), t1;
    if (flow) {
        int32_t err;
        Flow *w = build[flow - 1].open("data", order == BY_INODE, &err);
        if (!w) { errno = -err; die("std/flow"); }
        t1 = ns();
        uint64_t sums[8] = {0};
        if (build[flow - 1].sum(w, rule, sums, 8 << 20)) die("std/flow");
        r->read = (ns() - t1) / 1e6;
        r->readers = build[flow - 1].requests(w);
        r->out[0] = sums[0], r->out[1] = sums[1];
        build[flow - 1].close(w);
    } else {
        static Found found[1 << 16];
        static char *names[1 << 16];
        long n = 0;
        int64_t bytes = 0;
        if (chdir("data")) die("data");
        DIR *d = opendir(".");
        if (!d) die("data");
        struct dirent *e;
        struct stat s;
        while ((e = readdir(d)))
            if (e->d_name[0] != '.' && n < 1 << 16) {
                if (stat(e->d_name, &s)) die(e->d_name);
                found[n++] = (Found){strdup(e->d_name), s.st_ino};
                bytes += s.st_size;
            }
        closedir(d);
        if (order != BY_FOLDER) qsort(found, n, sizeof *found, order == BY_NAME ? found_by_name : found_by_inode);
        for (long i = 0; i < n; i++) names[i] = found[i].name;
        Job job = {.kernel = c_kernel, .names = names, .direct = 1, .size = bytes, .block = 64 << 10,
                   .room = 64 << 10, .count = n};
        job.order = malloc(n * sizeof *job.order);
        for (long i = 0; i < n; i++) job.order[i] = i;
        t1 = ns();
        run(&job, threads, r->out);
        r->read = (ns() - t1) / 1e6;
        r->readers = threads;
    }
    r->list = (t1 - t0) / 1e6;
    r->waited = waited;
    for (int i = 0; i < OPS; i++) r->ms[i] = spent[i] / 1e6, r->calls[i] = calls[i];
    struct rusage u;
    getrusage(RUSAGE_SELF, &u);
    r->kib = u.ru_maxrss;
}

#define TURNS 9
static double middle(const Run *r, size_t field) {
    double v[TURNS];
    for (int i = 0; i < TURNS; i++) v[i] = *(const double *)((const char *)&r[i] + field);
    qsort(v, TURNS, sizeof *v, by_value);
    return v[TURNS / 2];
}
#define MID(f) middle(runs[k], offsetof(Run, f))

/* In the directory that holds data/. */
int main(void) {
    static const struct { const char *name; int flow, order, threads; } kind[] = {
        /* a loop that adds up reads in inode order from the disk, however it was opened */
        {"std/flow", 1, BY_NAME, 0},
        {"std/flow, a group a reader", 2, BY_INODE, 0},
        {"std/flow, one file a unit", 3, BY_INODE, 0},
        {"ring 64, by inode", 0, BY_INODE, 64},
        {"ring 64, as the folder gives", 0, BY_FOLDER, 64},
        {"ring 64, by name", 0, BY_NAME, 64},
    };
    enum { KINDS = sizeof kind / sizeof *kind };
    static Run runs[KINDS][TURNS];
    static char *names[1 << 16];
    long n = 0;
    double bytes = 0;
    DIR *d = opendir("data");
    if (!d) die("data");
    struct dirent *e;
    while ((e = readdir(d)))
        if (e->d_name[0] != '.' && n < 1 << 16) {
            char path[512];
            struct stat s;
            snprintf(path, sizeof path, "data/%s", e->d_name);
            if (stat(path, &s)) die(path);
            names[n++] = strdup(path);
            bytes += s.st_size;
        }
    closedir(d);
    sync();
    for (int turn = 0; turn < TURNS; turn++)
        for (int k = 0; k < KINDS; k++) {
            for (long i = 0; i < n; i++) drop(names[i]);
            int pipes[2];
            if (pipe(pipes)) die("pipe");
            pid_t pid = fork();
            if (!pid) {
                Run r;
                once(kind[k].flow, kind[k].order, kind[k].threads, &r);
                if (write(pipes[1], &r, sizeof r) != sizeof r) die("pipe");
                _exit(0);
            }
            close(pipes[1]);
            int status;
            if (read(pipes[0], &runs[k][turn], sizeof(Run)) != sizeof(Run)) exit(1);
            close(pipes[0]);
            waitpid(pid, &status, 0);
            if (memcmp(runs[k][turn].out, runs[0][0].out, sizeof runs[0][0].out)) {
                fprintf(stderr, "%s: wrong answer\n", kind[k].name);
                return 1;
            }
        }
    cpu_set_t set;
    sched_getaffinity(0, sizeof set, &set);
    printf("%ld files, %.0f MiB, %d cpus, medians of %d, from the disk\n", n, bytes / 1048576, CPU_COUNT(&set), TURNS);
    printf("%-30s %7s %7s %7s %6s %7s %7s %8s %8s %8s %7s %6s %6s\n", "", "list", "read", "total", "GB/s", "waited",
           "reads", "latency", "open", "close", "stat", "ends", "peak");
    printf("%-30s %7s %7s %7s %6s %7s %7s %8s %8s %8s %7s %6s %6s\n", "", "ms", "ms", "ms", "total", "ms",
           "at once", "us", "us each", "us each", "us each", "with", "MiB");
    for (int k = 0; k < KINDS; k++) {
        double list = MID(list), read_ms = MID(read), in_read = MID(ms[READ]), reads = MID(calls[READ]);
        printf("%-30s %7.0f %7.0f %7.0f %6.2f ", kind[k].name, list, read_ms, list + read_ms, bytes / (list + read_ms) / 1e6);
        if (kind[k].flow) printf("%7.0f ", MID(waited));
        else printf("%7s ", "-");
        printf("%7.1f %8.0f %8.1f %8.1f %7.1f %6.0f %6.1f\n", in_read / read_ms, in_read * 1e3 / reads,
               MID(ms[OPEN]) * 1e3 / MID(calls[OPEN]), MID(ms[CLOSE]) * 1e3 / MID(calls[CLOSE]),
               MID(calls[STAT]) > 0 ? MID(ms[STAT]) * 1e3 / MID(calls[STAT]) : 0.0, MID(readers), MID(kib) / 1024);
    }
}
