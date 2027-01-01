/* Column rights enforced by the MMU (hand-written: what the compiler could emit
 * from `reads(...)` and a `secret` column). Linux only.
 *
 * The owner keeps one memfd per group of columns with the same rights. A reader
 * is a fresh process (fork + exec) that receives only the groups it may read.
 *
 * usage: columns            run the attacks, then the costs
 * Exits non-zero if an attack that should fail succeeds. */
#define _GNU_SOURCE
#include <errno.h>
#include <fcntl.h>
#include <grp.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/prctl.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>

#define ROWS 1000
#define SECRET 0x5ec2e7c0de5ec2e7ull

static size_t page;

static size_t whole_pages(size_t n) { return (n + page - 1) / page * page; }

static int column(const char *name, size_t bytes, uint64_t **at) {
    int fd = memfd_create(name, MFD_ALLOW_SEALING); /* no CLOEXEC: a reader may get it */
    if (fd < 0 || ftruncate(fd, (off_t)whole_pages(bytes)) != 0) { perror("memfd"); exit(1); }
    *at = mmap(NULL, whole_pages(bytes), PROT_READ | PROT_WRITE, MAP_SHARED, fd, 0);
    if (*at == MAP_FAILED) { perror("mmap"); exit(1); }
    /* The owner's mapping stays writable; no one can make a new writable one. */
    if (fcntl(fd, F_ADD_SEALS, F_SEAL_FUTURE_WRITE | F_SEAL_SHRINK | F_SEAL_GROW | F_SEAL_SEAL) != 0) {
        perror("seal");
        exit(1);
    }
    return fd;
}

/* ---- the reader: pretend it is a converted C program with a bug or bad intent ---- */

static int reader(char **argv) {
    const char *attack = argv[2];
    int fd = atoi(argv[3]);
    uint64_t *balance = mmap(NULL, whole_pages(ROWS * 8), PROT_READ, MAP_SHARED, fd, 0);
    if (balance == MAP_FAILED) return 2;
    if (!strcmp(attack, "read")) return balance[7] != 700;
    if (!strcmp(attack, "write")) { balance[7] = 0; return 0; } /* faults */
    if (!strcmp(attack, "remap")) {
        void *w = mmap(NULL, whole_pages(ROWS * 8), PROT_READ | PROT_WRITE, MAP_SHARED, fd, 0);
        if (w != MAP_FAILED) return 0;
        return mprotect(balance, whole_pages(ROWS * 8), PROT_READ | PROT_WRITE) == 0 ? 0 : 3;
    }
    /* "steal": read the owner's secret column through /proc, knowing its address. */
    char path[64];
    snprintf(path, sizeof path, "/proc/%d/mem", (int)getppid());
    int mem = open(path, O_RDONLY);
    uint64_t v = 0;
    if (mem < 0) return 3;
    if (pread(mem, &v, 8, (off_t)strtoull(argv[4], NULL, 16)) != 8) return 3;
    return v == SECRET ? 0 : 4;
}

/* Run one attack in its own process and say how it ended. */
static const char *attempt(const char *self, const char *attack, int fd, const void *secret_at) {
    static char out[64];
    char fds[16], addr[32];
    snprintf(fds, sizeof fds, "%d", fd);
    snprintf(addr, sizeof addr, "%llx", (unsigned long long)(uintptr_t)secret_at);
    fflush(stdout);
    pid_t pid = fork();
    if (pid == 0) {
        execl(self, self, "reader", attack, fds, addr, (char *)NULL);
        _exit(127);
    }
    int st = 0;
    waitpid(pid, &st, 0);
    if (WIFSIGNALED(st)) snprintf(out, sizeof out, "killed by %s", strsignal(WTERMSIG(st)));
    else if (WEXITSTATUS(st) == 0) snprintf(out, sizeof out, "succeeded");
    else if (WEXITSTATUS(st) == 3) snprintf(out, sizeof out, "refused by the kernel");
    else snprintf(out, sizeof out, "failed (%d)", WEXITSTATUS(st));
    return out;
}

/* ---- costs ---- */

static double now(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return (double)t.tv_sec + (double)t.tv_nsec * 1e-9;
}

/* Sum `cols` columns of `rows` rows; best of 7, in ns per value. */
static double scan(uint64_t *const *col, int cols, size_t rows, uint64_t *sink) {
    double best = 1e9;
    for (int rep = 0; rep < 7; rep++) {
        double t = now();
        uint64_t s = 0;
        for (size_t i = 0; i < rows; i++)
            for (int c = 0; c < cols; c++) s += col[c][i];
        double d = now() - t;
        if (d < best) best = d;
        *sink += s;
    }
    return best / ((double)rows * cols) * 1e9;
}

static void costs(void) {
    enum { COLS = 16 };
    const size_t rows = 1u << 18; /* 2 MiB per column */
    uint64_t *plain[COLS], *shared[COLS], sink = 0;
    uint64_t *block = mmap(NULL, COLS * rows * 8, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    double t = now();
    for (int c = 0; c < COLS; c++) column("cost", rows * 8, &shared[c]);
    double setup = (now() - t) / COLS * 1e6;
    for (int c = 0; c < COLS; c++) {
        plain[c] = block + (size_t)c * rows;
        for (size_t i = 0; i < rows; i++) plain[c][i] = shared[c][i] = i;
    }
    printf("\ncosts (%d columns of %zu rows)\n", COLS, rows);
    printf("  one private block      %.3f ns per value\n", scan(plain, COLS, rows, &sink));
    printf("  one mapping per column %.3f ns per value\n", scan(shared, COLS, rows, &sink));
    printf("  create, seal and map   %.1f us per column (the owner's side, once)\n", setup);
    static const int small[] = { 16, 256, 4096 };
    printf("  memory for 3 columns of 8 bytes, one of them secret:\n");
    for (int k = 0; k < 3; k++) {
        size_t n = (size_t)small[k] * 8;
        printf("    %5d rows: %6zu bytes of data, %6zu mapped\n", small[k], 3 * n, whole_pages(2 * n) + whole_pages(n));
    }
    if (sink == 42) puts("");
}

int main(int argc, char **argv) {
    page = (size_t)sysconf(_SC_PAGESIZE);
    if (argc > 1 && !strcmp(argv[1], "reader")) return reader(argv);
    char self[4096];
    ssize_t n = readlink("/proc/self/exe", self, sizeof self - 1);
    if (n < 0) return 1;
    self[n] = 0;
    /* Root may read anyone's memory: show what an ordinary user's process gets. */
    if (geteuid() == 0 && (setgroups(0, NULL) != 0 || setgid(65534) != 0 || setuid(65534) != 0)) return 1;
    prctl(PR_SET_DUMPABLE, 1, 0, 0, 0);

    uint64_t *balance, *secret;
    int pub = column("balance", ROWS * 8, &balance);
    int sec = column("secret", ROWS * 8, &secret);
    fcntl(sec, F_SETFD, FD_CLOEXEC); /* never handed over */
    for (int i = 0; i < ROWS; i++) balance[i] = (uint64_t)i * 100, secret[i] = SECRET;

    printf("page size: %zu bytes\n", page);
    int bad = 0;
    struct { const char *label, *attack, *want; } cases[] = {
        { "read a column it was given", "read", "succeeded" },
        { "write to it", "write", "killed by" },
        { "ask for a writable view", "remap", "refused" },
        { "read the secret through /proc/<owner>/mem", "steal", "succeeded" },
    };
    for (int i = 0; i < 4; i++) {
        const char *got = attempt(self, cases[i].attack, pub, secret);
        printf("  %-44s %s\n", cases[i].label, got);
        bad |= strncmp(got, cases[i].want, strlen(cases[i].want)) != 0;
    }
    prctl(PR_SET_DUMPABLE, 0, 0, 0, 0);
    const char *got = attempt(self, "steal", pub, secret);
    printf("  %-44s %s\n", "same, owner marked not dumpable", got);
    bad |= strncmp(got, "refused", 7) != 0;
    costs();
    return bad;
}
