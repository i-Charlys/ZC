/* What does it cost to learn something through a page fault? Linux only.
 *
 *   signal : a protected page is touched; the SIGSEGV handler opens it
 *   uffd   : a missing page is touched; another thread fills it (userfaultfd)
 * One fault per page, best of 7. Compare with about 250 ns per wake-up for the
 * batched view (benchmarks/waiting, 10 000 sleepers). */
#define _GNU_SOURCE
#include <errno.h>
#include <fcntl.h>
#include <linux/userfaultfd.h>
#include <pthread.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <sys/ioctl.h>
#include <sys/mman.h>
#include <sys/syscall.h>
#include <time.h>
#include <unistd.h>

#define PAGES 20000

static size_t page;

static double now(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return (double)t.tv_sec + (double)t.tv_nsec * 1e-9;
}

static void open_page(int sig, siginfo_t *si, void *ctx) {
    (void)sig;
    (void)ctx;
    mprotect((void *)((uintptr_t)si->si_addr & ~(page - 1)), page, PROT_READ | PROT_WRITE);
}

static double signal_ns(unsigned char *mem) {
    struct sigaction sa = { .sa_sigaction = open_page, .sa_flags = SA_SIGINFO };
    sigaction(SIGSEGV, &sa, NULL);
    double best = 1e9;
    for (int rep = 0; rep < 7; rep++) {
        for (size_t i = 0; i < PAGES; i++) mem[i * page] = 1; /* present */
        /* Protect every page on its own, as separate waits would be. */
        for (size_t i = 0; i < PAGES; i++) mprotect(mem + i * page, page, PROT_NONE);
        double t = now();
        for (size_t i = 0; i < PAGES; i++) ((volatile unsigned char *)mem)[i * page]++;
        double d = now() - t;
        if (d < best) best = d;
    }
    signal(SIGSEGV, SIG_DFL);
    return best / PAGES * 1e9;
}

static int uffd;

static void *filler(void *arg) {
    unsigned char *src = arg;
    for (;;) {
        struct uffd_msg msg;
        if (read(uffd, &msg, sizeof msg) != sizeof msg) return NULL;
        if (msg.event != UFFD_EVENT_PAGEFAULT) continue;
        struct uffdio_copy copy = { .dst = msg.arg.pagefault.address & ~(uint64_t)(page - 1),
                                    .src = (uintptr_t)src, .len = page };
        if (ioctl(uffd, UFFDIO_COPY, &copy) != 0) return NULL;
    }
}

static double uffd_ns(unsigned char *mem) {
    uffd = (int)syscall(SYS_userfaultfd, O_CLOEXEC);
    if (uffd < 0) return -1;
    struct uffdio_api api = { .api = UFFD_API };
    struct uffdio_register reg = { .range = { (uintptr_t)mem, PAGES * page }, .mode = UFFDIO_REGISTER_MODE_MISSING };
    if (ioctl(uffd, UFFDIO_API, &api) != 0 || ioctl(uffd, UFFDIO_REGISTER, &reg) != 0) return -1;
    unsigned char *src = mmap(NULL, page, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    src[0] = 1;
    pthread_t th;
    pthread_create(&th, NULL, filler, src);
    double best = 1e9;
    for (int rep = 0; rep < 7; rep++) {
        madvise(mem, PAGES * page, MADV_DONTNEED); /* missing again */
        double t = now();
        for (size_t i = 0; i < PAGES; i++) (void)((volatile unsigned char *)mem)[i * page];
        double d = now() - t;
        if (d < best) best = d;
    }
    return best / PAGES * 1e9;
}

int main(void) {
    page = (size_t)sysconf(_SC_PAGESIZE);
    unsigned char *a = mmap(NULL, PAGES * page, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    unsigned char *b = mmap(NULL, PAGES * page, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    printf("page %zu bytes\n", page);
    printf("signal handler  %8.0f ns per fault\n", signal_ns(a));
    double u = uffd_ns(b);
    if (u < 0) perror("userfaultfd");
    else printf("userfaultfd     %8.0f ns per fault\n", u);
    return 0;
}
