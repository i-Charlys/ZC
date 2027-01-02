/* Does the order in which files are read change the time, at an equal number of
 * requests in flight? Sum the "v" field of one-object-per-line JSON. Q threads
 * take the blocks (or the files) in the order of a shape and handle each one as
 * soon as it comes back. A block keeps its complete lines and the two pieces cut
 * at its edges; the pieces are joined at the end, so every line counts once.
 * Every run must give the sum and the number of lines written. See run.sh. */
#define _GNU_SOURCE
#define _DARWIN_C_SOURCE
#include <dirent.h>
#include <errno.h>
#include <fcntl.h>
#include <limits.h>
#include <pthread.h>
#include <signal.h>
#include <stdatomic.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/stat.h>
#include <sys/statvfs.h>
#include <time.h>
#include <unistd.h>
#ifdef __APPLE__
#include <sys/mount.h>
#include <sys/param.h>
#else
#include <linux/fiemap.h>
#include <linux/fs.h>
#include <sys/ioctl.h>
#include <sys/sysmacros.h>
#endif
#ifdef __AVX2__
#include <immintrin.h>
#elif defined(__aarch64__)
#include <arm_neon.h>
#endif

typedef void Kernel(const uint8_t *, size_t, uint64_t *);

static void die(const char *what) { perror(what); exit(1); }
static double now(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return t.tv_sec * 1e3 + t.tv_nsec / 1e6; }

/* ------------------------------------------------- the computation, in C */

static inline uint64_t number(const uint8_t *s, size_t from, size_t n) {
    uint64_t x = 0;
    for (size_t k = from; k < n && (unsigned)(s[k] - '0') < 10; k++) x = x * 10 + s[k] - '0';
    return x;
}

static void c_kernel(const uint8_t *s, size_t n, uint64_t *out) {
    uint64_t sum = 0, lines = 0;
    size_t i = 0;
#ifdef __AVX2__
    const __m256i q = _mm256_set1_epi8('"'), v = _mm256_set1_epi8('v'), nl = _mm256_set1_epi8('\n');
    for (; i + 34 <= n; i += 32) {
        __m256i a = _mm256_loadu_si256((const void *)(s + i));
        __m256i b = _mm256_loadu_si256((const void *)(s + i + 1));
        __m256i c = _mm256_loadu_si256((const void *)(s + i + 2));
        uint32_t hit = _mm256_movemask_epi8(_mm256_and_si256(_mm256_and_si256(
            _mm256_cmpeq_epi8(a, q), _mm256_cmpeq_epi8(b, v)), _mm256_cmpeq_epi8(c, q)));
        for (; hit; hit &= hit - 1) {
            size_t at = i + __builtin_ctz(hit);
            if (at + 3 < n && s[at + 3] == ':') sum += number(s, at + 4, n);
        }
        lines += __builtin_popcount((uint32_t)_mm256_movemask_epi8(_mm256_cmpeq_epi8(a, nl)));
    }
#elif defined(__aarch64__)
    const uint8x16_t q = vdupq_n_u8('"'), v = vdupq_n_u8('v'), nl = vdupq_n_u8('\n');
    for (; i + 18 <= n; i += 16) {
        uint8x16_t a = vld1q_u8(s + i);
        uint8x16_t m = vandq_u8(vandq_u8(vceqq_u8(a, q), vceqq_u8(vld1q_u8(s + i + 1), v)), vceqq_u8(vld1q_u8(s + i + 2), q));
        uint64_t hit = vget_lane_u64(vreinterpret_u64_u8(vshrn_n_u16(vreinterpretq_u16_u8(m), 4)), 0) & 0x1111111111111111u;
        for (; hit; hit &= hit - 1) {
            size_t at = i + (__builtin_ctzll(hit) >> 2);
            if (at + 3 < n && s[at + 3] == ':') sum += number(s, at + 4, n);
        }
        lines += vaddvq_u8(vandq_u8(vceqq_u8(a, nl), vdupq_n_u8(1)));
    }
#endif
    for (; i < n; i++) {
        if (s[i] == '\n') lines++;
        if (i + 3 < n && s[i] == '"' && s[i + 1] == 'v' && s[i + 2] == '"' && s[i + 3] == ':') sum += number(s, i + 4, n);
    }
    out[0] += sum;
    out[1] += lines;
}

#ifdef WITH_ZC
#include "kernel.c"
static void zc_call(const uint8_t *s, size_t n, uint64_t *out) {
    Zc_SLRO_R_P_u8 in = { .data = s, .len = (uint32_t)n };
    Zc_SLRW_R_P_u64 to = { .data = (uint8_t *)out, .typed = out, .len = 2 };
    zc_fn_zc_kernel(in, to);
}
#endif

/* --------------------------------------------------------------- shapes */

static uint64_t draw = 7; /* the seed of "random" */

/* The order n items are asked in: "up", "random", or a number of points spread
 * evenly, each growing in both directions until it meets its neighbour. */
static void plan(const char *shape, long n, long *order) {
    long made = 0, points = atol(shape);
    if (!strcmp(shape, "up")) {
        for (long i = 0; i < n; i++) order[i] = i;
        return;
    }
    if (!strcmp(shape, "random")) {
        for (long i = 0; i < n; i++) order[i] = i;
        uint64_t r = draw;
        for (long i = n - 1; i > 0; i--) {
            r = r * 6364136223846793005u + 1442695040888963407u;
            long j = (long)((r >> 16) % (uint64_t)(i + 1)), t = order[i];
            order[i] = order[j];
            order[j] = t;
        }
        return;
    }
    if (points < 1) die("shape");
    if (points > n) points = n;
    char *taken = calloc(n, 1);
    long *lo = malloc(points * sizeof *lo), *hi = malloc(points * sizeof *hi);
    for (long p = 0; p < points; p++) {
        long at = (2 * p + 1) * n / (2 * points);
        lo[p] = at - 1;
        hi[p] = at + 1;
        taken[at] = 1;
        order[made++] = at;
    }
    while (made < n) {
        for (long p = 0; p < points; p++) {
            if (hi[p] < n && !taken[hi[p]]) { taken[hi[p]] = 1; order[made++] = hi[p]++; }
            if (lo[p] >= 0 && !taken[lo[p]]) { taken[lo[p]] = 1; order[made++] = lo[p]--; }
        }
    }
    free(taken); free(lo); free(hi);
}

/* Where each file's first block is on the disk: "disk" reads them in that order. Any
 * owner may ask (FIEMAP); 0 when the system cannot say. */
static uint64_t *places;
static int by_place(const void *a, const void *b) {
    uint64_t x = places[*(const long *)a], y = places[*(const long *)b];
    return (x > y) - (x < y);
}
static int find_places(char **names, long n) {
#ifdef __APPLE__
    (void)names; (void)n;
    return 0;
#else
    places = calloc(n, sizeof *places);
    for (long i = 0; i < n; i++) {
        union { struct fiemap map; char room[sizeof(struct fiemap) + sizeof(struct fiemap_extent)]; } u;
        int fd = open(names[i], O_RDONLY);
        if (fd < 0) die(names[i]);
        memset(&u, 0, sizeof u);
        u.map.fm_length = ~0ull;
        u.map.fm_extent_count = 1;
        int ok = !ioctl(fd, FS_IOC_FIEMAP, &u.map) && u.map.fm_mapped_extents;
        close(fd);
        if (!ok) return 0;
        places[i] = u.map.fm_extents[0].fe_physical;
    }
    return 1;
#endif
}

/* ---------------------------------------------------------------- a run */

#define LINE 512 /* the longest line */

typedef struct { uint64_t got[2]; int cut; short head, tail; uint8_t h[LINE], t[LINE]; } Piece;

typedef struct {
    Kernel *kernel;
    char **names;   /* many files, or 0: one file cut in blocks */
    int fd, direct;
    int64_t size, block, room;
    long count, *order;
    Piece *pieces;
    atomic_long next;
} Job;

static void take(Job *job, Piece *p, const uint8_t *data, int64_t len) {
    const uint8_t *nl = len ? memchr(data, '\n', len) : 0;
    p->got[0] = p->got[1] = 0;
    if (!nl) {
        if (len > LINE) die("a line longer than 512 bytes");
        p->cut = 0; p->head = len; memcpy(p->h, data, len); return;
    }
    p->cut = 1;
    p->head = nl + 1 - data;
    memcpy(p->h, data, p->head);
    int64_t end = len;
    while (end > p->head && data[end - 1] != '\n') end--;
    job->kernel(nl + 1, end - p->head, p->got);
    p->tail = len - end;
    memcpy(p->t, data + end, p->tail);
}

/* O_DIRECT on Linux, F_NOCACHE on macOS: the read does not go through memory
 * already holding the file, nor leave it there. */
static int open_uncached(const char *name, int direct) {
#ifdef __APPLE__
    int fd = open(name, O_RDONLY);
    if (fd >= 0 && direct) fcntl(fd, F_NOCACHE, 1);
#else
    int fd = open(name, O_RDONLY | (direct ? O_DIRECT : 0));
#endif
    if (fd < 0) die(name);
    return fd;
}

static int64_t read_at(int fd, uint8_t *data, int64_t room, int64_t off, int64_t want) {
    int64_t got = 0;
    while (got < want) { /* O_DIRECT asks for whole pages, the end of a file comes short */
        ssize_t n = pread(fd, data + got, room - got, off + got);
        if (n < 0) die("read");
        if (n == 0) break;
        got += n;
    }
    return got;
}

static void *reader(void *arg) {
    Job *job = arg;
    uint8_t *data;
    if (posix_memalign((void **)&data, 65536, job->room)) die("memory");
    for (;;) {
        long k = atomic_fetch_add(&job->next, 1);
        if (k >= job->count) break;
        long i = job->order[k];
        if (job->names) {
            int fd = open_uncached(job->names[i], job->direct);
            int64_t got = 0, n;
            while (got < job->room && (n = pread(fd, data + got, job->room - got, got)) > 0) {
                got += n;
                if (n % 4096) break;
            }
            close(fd);
            take(job, &job->pieces[i], data, got);
        } else {
            int64_t off = i * job->block, want = job->size - off < job->block ? job->size - off : job->block;
            if (read_at(job->fd, data, job->block, off, want) < want) die("short read");
            take(job, &job->pieces[i], data, want);
        }
    }
    free(data);
    return 0;
}

static void join(Job *job, uint64_t *out) {
    uint8_t line[2 * LINE];
    long len = 0;
    out[0] = out[1] = 0;
    for (long i = 0; i < job->count; i++) {
        Piece *p = &job->pieces[i];
        if (len + p->head > LINE) die("a line longer than 512 bytes");
        memcpy(line + len, p->h, p->head);
        len += p->head;
        if (!p->cut) continue;
        job->kernel(line, len, out);
        out[0] += p->got[0];
        out[1] += p->got[1];
        len = p->tail;
        memcpy(line, p->t, len);
    }
    if (len) { job->kernel(line, len, out); out[1]++; }
}

static double run(Job *job, int threads, uint64_t *out) {
    pthread_t t[1024];
    job->pieces = malloc(job->count * sizeof *job->pieces);
    if (!job->pieces) die("memory");
    atomic_store(&job->next, 0);
    double start = now();
    for (int i = 0; i < threads; i++) if (pthread_create(&t[i], 0, reader, job)) die("thread");
    for (int i = 0; i < threads; i++) pthread_join(t[i], 0);
    join(job, out);
    double ms = now() - start;
    free(job->pieces);
    return ms;
}

/* The ordinary way: one thread, read() from the start, whatever the system does. */
static double run_plain(Job *job, uint64_t *out) {
    static uint8_t data[(1 << 20) + LINE];
    double start = now();
    out[0] = out[1] = 0;
    long files = job->names ? job->count : 1;
    for (long f = 0; f < files; f++) {
        int fd = job->names ? open_uncached(job->names[f], 0) : open_uncached("big.json", 0);
        size_t have = 0;
        ssize_t n;
        while ((n = read(fd, data + have, 1 << 20)) > 0) {
            size_t end = have + n;
            while (end && data[end - 1] != '\n') end--;
            job->kernel(data, end, out);
            have = have + n - end;
            memmove(data, data + end, have);
        }
        if (have) { job->kernel(data, have, out); out[1]++; }
        close(fd);
    }
    return now() - start;
}

/* ------------------------------------------------------- files and cache */

static char folder[PATH_MAX];

static void cleanup(void) {
    if (!folder[0] || chdir(folder)) return;
    DIR *d = opendir(".");
    if (d) {
        struct dirent *e;
        while ((e = readdir(d))) if (e->d_name[0] != '.') unlink(e->d_name);
        closedir(d);
    }
    if (!chdir("..")) rmdir(folder);
    folder[0] = 0;
}
static void stop(int sig) { cleanup(); _exit(128 + sig); }

static int value_shift = 50; /* the values are a 64-bit draw shifted by this */

/* Lines until `bytes`, and what they add up to. */
static int64_t write_lines(const char *name, int64_t bytes, uint64_t *seed, long *id, uint64_t *truth) {
    static char out[1 << 20];
    int fd = open(name, O_WRONLY | O_CREAT | O_TRUNC, 0600);
    if (fd < 0) die(name);
    int64_t total = 0;
    while (total < bytes) {
        size_t used = 0, want = bytes - total < (int64_t)sizeof out - 128 ? (size_t)(bytes - total) : sizeof out - 128;
        while (used < want) {
            *seed = *seed * 6364136223846793005u + 1442695040888963407u;
            uint64_t v = *seed >> value_shift;
            used += sprintf(out + used, "{\"id\":%ld,\"v\":%llu,\"name\":\"abc\"}\n", (*id)++, (unsigned long long)v);
            truth[0] += v;
            truth[1]++;
        }
        if (write(fd, out, used) != (ssize_t)used) die("write");
        total += used;
    }
    close(fd);
    return total;
}

/* Put a file out of memory, and say what part of it is still there. */
static double drop(const char *name) {
    int fd = open(name, O_RDONLY);
    struct stat s;
    if (fd < 0 || fstat(fd, &s)) die(name);
    if (!s.st_size) { close(fd); return 0; }
    void *map = mmap(0, s.st_size, PROT_READ, MAP_SHARED, fd, 0);
    if (map == MAP_FAILED) die("mmap");
    long page = sysconf(_SC_PAGESIZE), pages = (s.st_size + page - 1) / page, in = 0;
#ifdef __APPLE__
    fsync(fd);
    msync(map, s.st_size, MS_INVALIDATE);
    char *there = malloc(pages);
#else
    munmap(map, s.st_size);
    fdatasync(fd);
    posix_fadvise(fd, 0, 0, POSIX_FADV_DONTNEED);
    map = mmap(0, s.st_size, PROT_READ, MAP_SHARED, fd, 0);
    if (map == MAP_FAILED) die("mmap");
    unsigned char *there = malloc(pages);
#endif
    if (mincore(map, s.st_size, there)) die("mincore");
    for (long i = 0; i < pages; i++) in += there[i] & 1;
    free(there);
    munmap(map, s.st_size);
    close(fd);
    return (double)in / pages;
}

static void describe_disk(void) {
    printf("disk: ");
    fflush(stdout);
#ifdef __APPLE__
    struct statfs f;
    char command[PATH_MAX + 128];
    if (statfs(".", &f)) die("statfs");
    printf("%s on %s (%s)\n", f.f_mntfromname, f.f_mntonname, f.f_fstypename);
    fflush(stdout);
    snprintf(command, sizeof command, "diskutil info '%s' | grep -E 'Solid State|Protocol|Device / Media Name'", f.f_mntfromname);
    if (system(command)) printf("  (diskutil said nothing)\n");
#else
    struct stat s;
    if (stat(".", &s)) die("stat");
    char command[1024];
    snprintf(command, sizeof command,
             "d=$(readlink -f /sys/dev/block/%u:%u 2>/dev/null); [ -e \"$d/partition\" ] && d=$(dirname \"$d\"); "
             "if [ -e \"$d/queue/rotational\" ]; then echo \"$(basename $d) rotational=$(cat $d/queue/rotational) "
             "model=$(cat $d/device/model 2>/dev/null || echo unknown)\"; else echo 'not a plain block device'; fi; "
             "df -T . | tail -n 1", major(s.st_dev), minor(s.st_dev));
    fflush(stdout);
    if (system(command)) printf("unknown\n");
#endif
}

static int by_value(const void *a, const void *b) { double x = *(const double *)a, y = *(const double *)b; return (x > y) - (x < y); }

static void same(const uint64_t *got, const uint64_t *truth, const char *what) {
    if (got[0] == truth[0] && got[1] == truth[1]) return;
    fprintf(stderr, "WRONG ANSWER %s: sum %llu lines %llu, written %llu and %llu\n", what, (unsigned long long)got[0],
            (unsigned long long)got[1], (unsigned long long)truth[0], (unsigned long long)truth[1]);
    exit(1);
}

/* Random files, block sizes and shapes: every line counted once, both kernels. */
static int check(void) {
    char dir[] = "/tmp/readshape-check-XXXXXX";
    if (!mkdtemp(dir) || !realpath(dir, folder) || chdir(folder)) die("folder");
    uint64_t seed = 1;
    srand(1);
    Kernel *kernels[] = {c_kernel,
#ifdef WITH_ZC
        zc_call
#endif
    };
    const char *shapes[] = {"up", "random", "1", "2", "7", "64"};
    for (int turn = 0; turn < 600; turn++) {
        uint64_t truth[2] = {0, 0}, got[2];
        long id = 0;
        value_shift = 24 + rand() % 40; /* 1 to 13 digits */
        Job job = {.kernel = kernels[turn % (sizeof kernels / sizeof *kernels)]};
        job.size = write_lines("big.json", 1 + rand() % 60000, &seed, &id, truth);
        job.block = job.room = 1 + rand() % (turn % 4 ? 5000 : 40);
        job.count = (job.size + job.block - 1) / job.block;
        job.order = malloc(job.count * sizeof *job.order);
        plan(shapes[rand() % 6], job.count, job.order);
        char *seen = calloc(job.count, 1);
        for (long i = 0; i < job.count; i++)
            if (job.order[i] < 0 || job.order[i] >= job.count || seen[job.order[i]]++) die("a shape misses blocks");
        job.fd = open("big.json", O_RDONLY);
        run(&job, 1 + rand() % 8, got);
        same(got, truth, "in blocks");
        run_plain(&job, got);
        same(got, truth, "in one pass");
        close(job.fd);
        free(seen); free(job.order);
    }
    cleanup();
    puts("check: 600 random files, block sizes and shapes, every line counted once");
    return 0;
}

typedef struct { const char *shape; int threads; int64_t block; double ms[9]; } Config;

static void table(const char *title, Job *job, const uint64_t *truth, int64_t bytes, int rounds,
                  Config *configs, int n, const char *const *drop_names, long drops) {
    double worst = 0;
    for (int round = 0; round < rounds; round++) {
        for (int c = 0; c < n; c++) {
            Config *k = &configs[c];
            uint64_t got[2];
            for (long i = 0; i < drops; i++) {
                double in = drop(drop_names[i]);
                if (i % (drops / 64 + 1) == 0 && in > worst) worst = in;
            }
            if (!k->shape) {
                k->ms[round] = run_plain(job, got);
            } else {
                if (!job->names) {
                    job->block = job->room = k->block;
                    job->count = (job->size + k->block - 1) / k->block;
                }
                job->order = malloc(job->count * sizeof *job->order);
                if (!strcmp(k->shape, "disk")) {
                    plan("up", job->count, job->order);
                    qsort(job->order, job->count, sizeof *job->order, by_place);
                } else plan(k->shape, job->count, job->order);
                if (!job->names) job->fd = open_uncached("big.json", job->direct);
                k->ms[round] = run(job, k->threads, got);
                if (!job->names) close(job->fd);
                free(job->order);
            }
            same(got, truth, k->shape ? k->shape : "plain");
            if (isatty(2)) fprintf(stderr, "\r%s: round %d, %d of %d   ", title, round + 1, c + 1, n);
        }
    }
    if (isatty(2)) fprintf(stderr, "\r%100s\r", "");
    printf("\n%s (median of %d, fastest - slowest)\n", title, rounds);
    printf("  %-26s %8s %7s %9s\n", "order, requests, block", "ms", "GB/s", "range");
    for (int c = 0; c < n; c++) {
        Config *k = &configs[c];
        char name[64];
        qsort(k->ms, rounds, sizeof *k->ms, by_value);
        if (!k->shape) snprintf(name, sizeof name, "ordinary read(), 1");
        else if (k->block) snprintf(name, sizeof name, "%s, %d, %lld KiB", k->shape, k->threads, (long long)(k->block >> 10));
        else snprintf(name, sizeof name, "%s, %d", k->shape, k->threads);
        double ms = k->ms[rounds / 2];
        printf("  %-26s %8.0f %7.2f %4.0f-%.0f\n", name, ms, bytes / ms / 1e6, k->ms[0], k->ms[rounds - 1]);
    }
    printf("  still in memory before a run, at worst: %.1f%%\n", worst * 100);
}

int main(int argc, char **argv) {
    if (argc == 2 && !strcmp(argv[1], "--check")) return check();
    const char *where = ".", *written = "name";
    long big_mb = 2048, small_mb = 1024, rounds = 3;
    for (int i = 1; i < argc; i += 2) {
        if (i + 1 >= argc) goto usage;
        if (!strcmp(argv[i], "--dir")) where = argv[i + 1];
        else if (!strcmp(argv[i], "--mb")) big_mb = atol(argv[i + 1]);
        else if (!strcmp(argv[i], "--small-mb")) small_mb = atol(argv[i + 1]);
        else if (!strcmp(argv[i], "--rounds")) rounds = atol(argv[i + 1]);
        else if (!strcmp(argv[i], "--written")) written = argv[i + 1];
        else goto usage;
    }
    if (strcmp(written, "name") && strcmp(written, "shuffled")) goto usage;
    if (big_mb < 1 || big_mb > 16384 || small_mb < 1 || small_mb > 4096 || rounds < 1 || rounds > 9) goto usage;

    if (chdir(where)) die(where);
    struct statvfs space;
    if (statvfs(".", &space)) die("statvfs");
    double free_mb = (double)space.f_bavail * space.f_frsize / (1 << 20);
    if (free_mb < big_mb + small_mb + 1024) {
        fprintf(stderr, "not enough free space: %.0f MiB, %ld needed\n", free_mb, big_mb + small_mb + 1024);
        return 1;
    }
    char template[] = "readshape-XXXXXX";
    if (!mkdtemp(template) || !realpath(template, folder)) die("folder");
    atexit(cleanup);
    signal(SIGINT, stop); signal(SIGTERM, stop); signal(SIGHUP, stop);
    if (chdir(folder)) die(folder);
    describe_disk();
    printf("cores: %ld, memory: %.0f GiB, writing %ld MiB once in %s\n", sysconf(_SC_NPROCESSORS_ONLN),
           (double)sysconf(_SC_PHYS_PAGES) * sysconf(_SC_PAGESIZE) / (1 << 30), big_mb + small_mb, folder);

    uint64_t seed = 1, truth[2] = {0, 0}, small_truth[2] = {0, 0};
    long id = 0;
    Job big = {.kernel = c_kernel};
    big.size = write_lines("big.json", (int64_t)big_mb << 20, &seed, &id, truth);
    Job small = {.kernel = c_kernel, .room = 65536};
    int64_t small_bytes = 0;
    long cap = small_mb * 64 + 1;
    small.names = malloc(cap * sizeof *small.names);
    int64_t *sizes = malloc(cap * sizeof *sizes), planned = 0;
    while (planned < (int64_t)small_mb << 20 && small.count < cap) { /* 4 to 60 KiB each */
        char name[32];
        snprintf(name, sizeof name, "f%07ld.json", small.count);
        seed = seed * 6364136223846793005u + 1442695040888963407u;
        sizes[small.count] = 4096 + (seed >> 40) % (56 * 1024);
        planned += sizes[small.count];
        small.names[small.count++] = strdup(name);
    }
    /* The order the files are made in often decides where they land on the disk. */
    long *made = malloc(small.count * sizeof *made);
    draw = 99; /* not the order "random" reads in */
    plan(strcmp(written, "name") ? "random" : "up", small.count, made);
    draw = 7;
    for (long i = 0; i < small.count; i++)
        small_bytes += write_lines(small.names[made[i]], sizes[made[i]], &seed, &id, small_truth);
    free(made); free(sizes);
    sync();
    int direct = 1;
#ifndef __APPLE__
    int probe = open("big.json", O_RDONLY | O_DIRECT);
    if (probe < 0) { direct = 0; printf("O_DIRECT refused here: reads go through memory, emptied before each run\n"); }
    else close(probe);
#endif
    big.direct = small.direct = direct;

    /* The computation alone, on text already in memory. */
    size_t sample = big.size < (256 << 20) ? big.size : (256 << 20);
    uint8_t *text = malloc(sample);
    int fd = open("big.json", O_RDONLY);
    if (!text || read_at(fd, text, sample, 0, sample) < (int64_t)sample) die("sample");
    close(fd);
    while (sample && text[sample - 1] != '\n') sample--;
    printf("\ncomputation alone, %zu MiB in memory, one thread, best of 5\n", sample >> 20);
    uint64_t reference[2] = {0, 0};
    c_kernel(text, sample, reference);
    for (int which = 0; which < 2; which++) {
        Kernel *kernel = c_kernel;
        if (which) {
#ifdef WITH_ZC
            kernel = zc_call;
#else
            break;
#endif
        }
        double best = 1e18;
        for (int r = 0; r < 5; r++) {
            uint64_t got[2] = {0, 0};
            double start = now();
            kernel(text, sample, got);
            double ms = now() - start;
            if (ms < best) best = ms;
            same(got, reference, which ? "ZC kernel" : "C kernel");
        }
        printf("  %-4s %6.1f ms  %5.2f GB/s\n", which ? "ZC" : "C", best, sample / best / 1e6);
    }
    free(text);

    static Config of_big[64], of_small[32];
    int placed = find_places(small.names, small.count);
    const char *shapes[] = {"up", "1", "64", "256", "random"};
    int threads[] = {1, 8, 32, 128};
    int n = 1;
    for (int64_t block = 128 << 10; block <= 1 << 20; block <<= 3)
        for (int q = 0; q < 4; q++)
            for (int s = 0; s < 5; s++) of_big[n++] = (Config){.shape = shapes[s], .threads = threads[q], .block = block};
    const char *big_name[] = {"big.json"};
    char title[128];
    snprintf(title, sizeof title, "one file of %ld MiB%s; \"1\" is the middle, both ways", big_mb, direct ? ", read around memory" : "");
    table(title, &big, truth, big.size, rounds, of_big, n, big_name, 1);
    int m = 1;
    for (int q = 1; q < 4; q++) {
        for (int s = 0; s < 5; s++) of_small[m++] = (Config){.shape = shapes[s], .threads = threads[q]};
        if (placed) of_small[m++] = (Config){.shape = "disk", .threads = threads[q]};
    }
    snprintf(title, sizeof title, "%ld files, %lld MiB in all, written in %s order; \"up\" is by name, \"disk\" by place on the disk",
             small.count, (long long)(small_bytes >> 20), strcmp(written, "name") ? "shuffled" : "name");
    table(title, &small, small_truth, small_bytes, rounds, of_small, m, (const char *const *)small.names, small.count);

#ifdef WITH_ZC
    static Config kernels[1];
    printf("\nsame reading, ZC computation instead of C:");
    big.kernel = zc_call;
    kernels[0] = (Config){.shape = "up", .threads = 32, .block = 1 << 20};
    table("one file, ZC", &big, truth, big.size, rounds, kernels, 1, big_name, 1);
#endif
    printf("\nevery run gave the sum and the lines that were written\n");
    return 0;
usage:
    fprintf(stderr, "bench [--dir DIR] [--mb 1..16384] [--small-mb 1..4096] [--rounds 1..9] [--written name|shuffled]\n");
    return 2;
}
