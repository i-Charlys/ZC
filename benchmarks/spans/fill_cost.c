/* What does it cost to compute a block only when it is read?
 * The block is the input with every byte mapped (a file being converted).
 * Linux. gcc -O3 -march=native -pthread fill_cost.c && ./a.out */
#define _GNU_SOURCE
#include <fcntl.h>
#include <linux/userfaultfd.h>
#include <pthread.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/ioctl.h>
#include <sys/mman.h>
#include <sys/syscall.h>
#include <time.h>
#include <unistd.h>

#define TOTAL ((size_t)256 << 20)

static uint8_t *src, *out, *scratch;
static size_t block;
static int uffd;

static double now(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return t.tv_sec + t.tv_nsec * 1e-9;
}
static void die(const char *what) {
    perror(what);
    exit(1);
}
static uint8_t *range(int prot) {
    void *p = mmap(0, TOTAL, prot, MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE, -1, 0);
    if (p == MAP_FAILED) die("mmap");
    (void)madvise(p, TOTAL, MADV_NOHUGEPAGE);
    return p;
}
__attribute__((noinline)) static void fill(uint8_t *dst, size_t off, size_t n) {
    for (size_t i = 0; i < n; i++) dst[i] = (uint8_t)(src[off + i] ^ 0x20);
}
__attribute__((noinline)) static uint64_t sum(const uint8_t *p, size_t n) {
    uint64_t s = 0;
    for (size_t i = 0; i < n; i++) s += p[i];
    return s;
}

/* userfaultfd answered by a second thread */
static void *server(void *arg) {
    (void)arg;
    struct uffd_msg msg;
    while (read(uffd, &msg, sizeof msg) == (ssize_t)sizeof msg) {
        size_t off = (size_t)(msg.arg.pagefault.address - (uintptr_t)out) & ~(block - 1);
        fill(scratch, off, block);
        struct uffdio_copy c = {(uintptr_t)out + off, (uintptr_t)scratch, block, 0, 0};
        if (ioctl(uffd, UFFDIO_COPY, &c)) die("UFFDIO_COPY");
    }
    return 0;
}
/* userfaultfd answered in the faulting thread, through SIGBUS */
static void on_sigbus(int sig, siginfo_t *si, void *ctx) {
    (void)sig, (void)ctx;
    size_t off = (size_t)((uint8_t *)si->si_addr - out) & ~(block - 1);
    fill(scratch, off, block);
    struct uffdio_copy c = {(uintptr_t)out + off, (uintptr_t)scratch, block, 0, 0};
    if (ioctl(uffd, UFFDIO_COPY, &c)) _exit(3);
}
/* no privilege, any POSIX: protected range, filled from the signal handler */
static void on_sigsegv(int sig, siginfo_t *si, void *ctx) {
    (void)sig, (void)ctx;
    size_t off = (size_t)((uint8_t *)si->si_addr - out) & ~(block - 1);
    if (mprotect(out + off, block, PROT_READ | PROT_WRITE)) _exit(4);
    fill(out + off, off, block);
}

static void handler(int sig, void (*fn)(int, siginfo_t *, void *)) {
    struct sigaction sa;
    memset(&sa, 0, sizeof sa);
    sa.sa_sigaction = fn;
    sa.sa_flags = SA_SIGINFO;
    sigaction(sig, &sa, 0);
}
static void uffd_open(int features) {
    uffd = (int)syscall(SYS_userfaultfd, O_CLOEXEC);
    if (uffd < 0) die("userfaultfd");
    struct uffdio_api api = {UFFD_API, (uint64_t)features, 0};
    if (ioctl(uffd, UFFDIO_API, &api)) die("UFFDIO_API");
    struct uffdio_register reg = {{(uintptr_t)out, TOTAL}, UFFDIO_REGISTER_MODE_MISSING, 0};
    if (ioctl(uffd, UFFDIO_REGISTER, &reg)) die("UFFDIO_REGISTER");
}

/* Read one block out of `step`, each entirely. Returns seconds. */
static double run(int mode, size_t step, uint64_t *result) {
    size_t blocks = TOTAL / block;
    out = range(mode == 'm' ? PROT_NONE : PROT_READ | PROT_WRITE);
    uint8_t *filled = calloc(blocks, 1);
    pthread_t t;
    if (mode == 't') {
        uffd_open(0);
        pthread_create(&t, 0, server, 0);
    }
    if (mode == 'b') uffd_open(UFFD_FEATURE_SIGBUS), handler(SIGBUS, on_sigbus);
    if (mode == 'm') handler(SIGSEGV, on_sigsegv);
    uint64_t s = 0;
    double t0 = now();
    if (mode == 'e') fill(out, 0, TOTAL);
    for (size_t b = 0; b < blocks; b += step) {
        if (mode == 'x' && !filled[b]) {
            fill(out + b * block, b * block, block);
            filled[b] = 1;
        }
        s += sum(out + b * block, block);
    }
    double dt = now() - t0;
    if (mode == 't') pthread_cancel(t), pthread_join(t, 0);
    if (mode == 't' || mode == 'b') close(uffd);
    signal(SIGSEGV, SIG_DFL), signal(SIGBUS, SIG_DFL);
    munmap(out, TOTAL);
    free(filled);
    *result = s;
    return dt;
}

int main(void) {
    src = range(PROT_READ | PROT_WRITE);
    for (size_t i = 0; i < TOTAL; i++) src[i] = (uint8_t)(i * 31);
    scratch = aligned_alloc(4096, (size_t)2 << 20);
    memset(scratch, 0, (size_t)2 << 20);
    const char *name = "exbtm";
    const char *label[] = {"all computed first", "explicit call per block", "userfaultfd + SIGBUS",
                           "userfaultfd + thread", "mprotect + SIGSEGV"};
    size_t sizes[] = {4096, 65536, 2u << 20};
    for (int part = 0; part < 2; part++) {
        size_t step = part == 0 ? 1 : 100;
        printf("\n%s of 256 MiB\n%-26s %10s %10s %10s\n", step == 1 ? "reading all" : "reading 1%",
               "ms", "4 KiB", "64 KiB", "2 MiB");
        for (int m = 0; m < 5; m++) {
            printf("%-26s", label[m]);
            for (int z = 0; z < 3; z++) {
                block = sizes[z];
                double best = 1e9;
                uint64_t r = 0, want = 0;
                for (int k = 0; k < 5; k++) {
                    double d = run(name[m], step, &r);
                    if (d < best) best = d;
                }
                (void)run('x', step, &want);
                if (r != want) return printf("WRONG\n"), 1;
                printf(" %10.1f", best * 1e3);
                fflush(stdout);
            }
            printf("\n");
        }
    }
    return 0;
}
