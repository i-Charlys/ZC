/* A question answered on the fly, nothing kept: a small ring of buffers, several
 * reads in flight, each piece computed as soon as it arrives, in any order.
 * Compared with mmap and with std/flow on the same files, from the disk and from
 * memory. Linux. See ring.sh. Reuses the benchmark's kernel, pieces and checks. */
#define main bench_main
#include "bench.c"
#undef main
#include <sys/resource.h>
#include <sys/wait.h>

static atomic_int found;
static const char *needle; /* "exists" stops at the first piece that holds it */
static void nothing(const uint8_t *s, size_t n, uint64_t *out) { (void)s; (void)n; (void)out; }

/* The pages in place, one thread a core: no copy, no buffer. A piece has the
 * lines that start inside it. */
typedef struct { const uint8_t *map; int64_t size, block; atomic_long next; atomic_ulong sum, lines; Kernel *kernel; } Place;

static int64_t line_after(const uint8_t *map, int64_t size, int64_t at) {
    if (!at) return 0;
    const uint8_t *nl = memchr(map + at - 1, '\n', size - at + 1);
    return nl ? nl - map + 1 : size;
}

static void *in_place(void *arg) {
    Place *w = arg;
    uint64_t got[2] = {0, 0};
    for (;;) {
        int64_t off = atomic_fetch_add(&w->next, 1) * w->block;
        if (off >= w->size) break;
        int64_t from = line_after(w->map, w->size, off);
        int64_t to = off + w->block < w->size ? line_after(w->map, w->size, off + w->block) : w->size;
        if (to > from) w->kernel(w->map + from, to - from, got);
    }
    atomic_fetch_add(&w->sum, got[0]);
    atomic_fetch_add(&w->lines, got[1]);
    return 0;
}

static void mapped(const char *name, int threads, int64_t block, Kernel *kernel, uint64_t *out) {
    int fd = open_uncached(name, 0);
    struct stat s;
    if (fstat(fd, &s)) die(name);
    Place w = {.size = s.st_size, .block = block, .kernel = kernel};
    w.map = mmap(0, s.st_size, PROT_READ, MAP_SHARED, fd, 0);
    if (w.map == MAP_FAILED) die("mmap");
    pthread_t t[64];
    for (int i = 0; i < threads; i++) if (pthread_create(&t[i], 0, in_place, &w)) die("thread");
    for (int i = 0; i < threads; i++) pthread_join(t[i], 0);
    out[0] = w.sum; out[1] = w.lines;
    munmap((void *)w.map, s.st_size);
    close(fd);
}

/* Is most of the file in memory? A spread of its pages is looked at. */
static int in_memory(const char *name) {
    int fd = open_uncached(name, 0);
    struct stat s;
    if (fstat(fd, &s) || !s.st_size) die(name);
    uint8_t *map = mmap(0, s.st_size, PROT_READ, MAP_SHARED, fd, 0);
    if (map == MAP_FAILED) die("mmap");
    long page = sysconf(_SC_PAGESIZE), pages = (s.st_size + page - 1) / page, seen = 0, there = 0;
    unsigned char in[256];
    for (long at = 0; at < pages; at += pages / 16 + 256) {
        long n = pages - at < 256 ? pages - at : 256;
        if (mincore(map + at * page, n * page, (void *)in)) die("mincore");
        for (long i = 0; i < n; i++) there += in[i] & 1;
        seen += n;
    }
    munmap(map, s.st_size);
    close(fd);
    return there * 2 >= seen;
}

/* Is the needle anywhere? Threads stop as soon as one has seen it.
 * shortcut: a needle across two pieces is missed; the pieces would overlap by its length. */
static void *look(void *arg) {
    Job *job = arg;
    uint8_t *data;
    if (posix_memalign((void **)&data, 65536, job->block)) die("memory");
    while (!atomic_load(&found)) {
        long k = atomic_fetch_add(&job->next, 1);
        if (k >= job->count) break;
        int64_t off = k * job->block, want = job->size - off < job->block ? job->size - off : job->block;
        if (read_at(job->fd, data, job->block, off, want) < want) die("short read");
        if (memmem(data, want, needle, strlen(needle))) atomic_store(&found, 1);
    }
    free(data);
    return 0;
}

static uint64_t sectors_read(void) { /* of all real disks */
    FILE *f = fopen("/proc/diskstats", "r");
    if (!f) return 0;
    char name[64];
    unsigned a, b;
    unsigned long long reads, merged, sectors, total = 0;
    while (fscanf(f, "%u %u %63s %llu %llu %llu%*[^\n]", &a, &b, name, &reads, &merged, &sectors) == 6) {
        char path[128];
        snprintf(path, sizeof path, "/sys/block/%s/device", name);
        if (!access(path, F_OK)) total += sectors;
    }
    fclose(f);
    return total;
}

enum { RING, RING_CACHED, MAP, CHOOSE, NONE_KERNEL, EXISTS };

/* One run in a process of its own, for its peak memory. */
static void one(int how, const char *file, char **names, long count, int threads, int64_t block, int64_t bytes, int cold,
                double *ms, long *kib, double *disk_mb, uint64_t *out) {
    if (cold) {
        if (names) { for (long i = 0; i < count; i++) drop(names[i]); }
        else drop(file);
    } else if (!names) {
        int fd = open_uncached(file, 0);
        static char sink[1 << 20];
        while (read(fd, sink, sizeof sink) > 0) {}
        close(fd);
    }
    int pipes[2];
    if (pipe(pipes)) die("pipe");
    uint64_t before = sectors_read();
    pid_t pid = fork();
    if (!pid) {
        struct { double ms; long kib; uint64_t out[2]; } r = {0};
        double start = now();
        int way = how == CHOOSE ? (in_memory(file) ? RING_CACHED : RING) : how;
        if (way == MAP) {
            mapped(file, 4, 1 << 20, c_kernel, r.out);
        } else {
            Job job = {.kernel = way == NONE_KERNEL ? nothing : c_kernel, .names = names, .direct = way != RING_CACHED,
                       .size = bytes, .block = block, .room = block, .count = names ? count : (bytes + block - 1) / block};
            if (!names) job.fd = open_uncached(file, job.direct);
            if (way == EXISTS) {
                pthread_t t[64];
                for (int i = 0; i < threads; i++) if (pthread_create(&t[i], 0, look, &job)) die("thread");
                for (int i = 0; i < threads; i++) pthread_join(t[i], 0);
                r.out[0] = atomic_load(&found);
            } else {
                job.order = malloc(job.count * sizeof *job.order);
                for (long i = 0; i < job.count; i++) job.order[i] = i;
                run(&job, threads, r.out);
            }
        }
        r.ms = now() - start;
        struct rusage u;
        getrusage(RUSAGE_SELF, &u);
        r.kib = u.ru_maxrss;
        if (write(pipes[1], &r, sizeof r) != sizeof r) die("pipe");
        _exit(0);
    }
    struct { double ms; long kib; uint64_t out[2]; } r;
    close(pipes[1]);
    int status;
    if (read(pipes[0], &r, sizeof r) != sizeof r) { waitpid(pid, &status, 0); exit(1); }
    close(pipes[0]);
    waitpid(pid, &status, 0);
    *ms = r.ms; *kib = r.kib; *disk_mb = (sectors_read() - before) * 512 / 1e6;
    out[0] = r.out[0]; out[1] = r.out[1];
}

static void measure(const char *label, int how, const char *file, char **names, long count, int threads, int64_t block,
                    int64_t bytes, int cold, const uint64_t *truth) {
    double ms[5], mb = 0;
    long kib = 0;
    uint64_t out[2];
    for (int r = 0; r < 5; r++) {
        one(how, file, names, count, threads, block, bytes, cold, &ms[r], &kib, &mb, out);
        if (truth && (out[0] != truth[0] || out[1] != truth[1])) { fprintf(stderr, "%s: wrong answer\n", label); exit(1); }
    }
    qsort(ms, 5, sizeof *ms, by_value);
    printf("%-34s %7.0f ms (%5.0f-%5.0f) %6.2f GB/s  peak %7.1f MiB  disk %6.0f MB\n",
           label, ms[2], ms[0], ms[4], bytes / ms[2] / 1e6, kib / 1024.0, mb);
    fflush(stdout);
}

/* std/flow, as a program of its own (ring.zc): its time counts its start. */
static void measure_flow(const char *label, const char *flow, const char *folder_arg, const char *file, char **names,
                         long count, int64_t bytes, int cold, const uint64_t *truth) {
    double ms[5], mb = 0;
    long kib = 0;
    for (int r = 0; r < 5; r++) {
        if (cold) {
            if (names) { for (long i = 0; i < count; i++) drop(names[i]); }
            else drop(file);
        }
        int pipes[2];
        if (pipe(pipes)) die("pipe");
        uint64_t before = sectors_read();
        double start = now();
        pid_t pid = fork();
        if (!pid) {
            dup2(pipes[1], 1);
            if (names && chdir("..")) die("..");
            execl(flow, flow, folder_arg, (char *)0);
            die(flow);
        }
        close(pipes[1]);
        char said[256] = {0};
        for (size_t n = 0; n < sizeof said - 1;) {
            ssize_t got = read(pipes[0], said + n, sizeof said - 1 - n);
            if (got <= 0) break;
            n += got;
        }
        close(pipes[0]);
        int status;
        struct rusage u;
        if (wait4(pid, &status, 0, &u) != pid || status) { fprintf(stderr, "%s failed\n", label); exit(1); }
        ms[r] = now() - start;
        mb = (sectors_read() - before) * 512 / 1e6;
        kib = u.ru_maxrss;
        unsigned long long sum = 0, lines = 0;
        if (sscanf(said, " : %llu : %llu", &sum, &lines) != 2 || (truth && (sum != truth[0] || lines != truth[1]))) {
            fprintf(stderr, "%s: wrong answer %s\n", label, said);
            exit(1);
        }
    }
    qsort(ms, 5, sizeof *ms, by_value);
    printf("%-34s %7.0f ms (%5.0f-%5.0f) %6.2f GB/s  peak %7.1f MiB  disk %6.0f MB\n",
           label, ms[2], ms[0], ms[4], bytes / ms[2] / 1e6, kib / 1024.0, mb);
    fflush(stdout);
}

/* ring FILE [FOLDER [FLOW]]: FILE of lines named big.json, FOLDER of small files
 * of lines named data, FLOW the program made of ring.zc. */
int main(int argc, char **argv) {
    if (argc < 2) { fprintf(stderr, "use: ring FILE [FOLDER]\n"); return 2; }
    const char *file = argv[1];
    struct stat s;
    if (stat(file, &s)) die(file);
    int64_t size = s.st_size;
    uint64_t truth[2];
    mapped(file, 4, 1 << 20, c_kernel, truth);
    printf("one file, %.0f MiB, %llu lines\n", size / 1048576.0, (unsigned long long)truth[1]);
    puts("-- from the disk");
    measure("disk alone, 16 x 1 MiB", NONE_KERNEL, file, 0, 0, 16, 1 << 20, size, 1, 0);
    measure("disk alone, 32 x 1 MiB", NONE_KERNEL, file, 0, 0, 32, 1 << 20, size, 1, 0);
    int64_t blocks[] = {64 << 10, 256 << 10, 1 << 20};
    for (int b = 0; b < 3; b++)
        for (int t = 8; t <= 32; t *= 2) {
            char label[64];
            snprintf(label, sizeof label, "ring %d x %lld KiB, around memory", t, (long long)blocks[b] >> 10);
            measure(label, RING, file, 0, 0, t, blocks[b], size, 1, truth);
        }
    measure("ring 16 x 256 KiB, through memory", RING_CACHED, file, 0, 0, 16, 256 << 10, size, 1, truth);
    measure("mmap, 4 threads", MAP, file, 0, 0, 4, 1 << 20, size, 1, truth);
    measure("chosen by what is in memory", CHOOSE, file, 0, 0, 16, 256 << 10, size, 1, truth);
    if (argc > 3) measure_flow("std/flow", argv[3], 0, file, 0, 0, size, 1, truth);
    puts("-- from memory");
    measure("ring 4 x 256 KiB, through memory", RING_CACHED, file, 0, 0, 4, 256 << 10, size, 0, truth);
    measure("ring 16 x 256 KiB, around memory", RING, file, 0, 0, 16, 256 << 10, size, 0, truth);
    measure("mmap, 4 threads", MAP, file, 0, 0, 4, 1 << 20, size, 0, truth);
    measure("chosen by what is in memory", CHOOSE, file, 0, 0, 16, 256 << 10, size, 0, truth);
    if (argc > 3) measure_flow("std/flow", argv[3], 0, file, 0, 0, size, 0, truth);
    puts("-- is it there? stops when seen (from the disk)");
    needle = "\"id\":0,";
    measure("yes, at the start", EXISTS, file, 0, 0, 16, 256 << 10, size, 1, 0);
    needle = "\"v\":99999999}";
    measure("no: all of it is read", EXISTS, file, 0, 0, 16, 256 << 10, size, 1, 0);
    if (argc > 2) {
        if (chdir(argv[2])) die(argv[2]);
        DIR *d = opendir(".");
        if (!d) die(argv[2]);
        static char *names[1 << 16];
        long n = 0;
        int64_t bytes = 0;
        struct dirent *e;
        while ((e = readdir(d)))
            if (e->d_name[0] != '.' && n < 1 << 16) {
                names[n++] = strdup(e->d_name);
                if (stat(e->d_name, &s)) die(e->d_name);
                bytes += s.st_size;
            }
        closedir(d);
        printf("%ld small files, %.0f MiB\n", n, bytes / 1048576.0);
        for (int t = 16; t <= 64; t *= 2) {
            char label[64];
            snprintf(label, sizeof label, "ring %d x 64 KiB, around memory", t);
            measure(label, RING, 0, names, n, t, 64 << 10, bytes, 1, 0);
        }
        if (argc > 3) measure_flow("std/flow", argv[3], "folder", 0, names, n, bytes, 1, 0);
    }
    return 0;
}
