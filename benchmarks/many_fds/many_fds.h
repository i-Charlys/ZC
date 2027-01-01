/* A writer process sends timestamps into one pipe at a time; the rows read them. */
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <sys/resource.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>

#define M_MAX_EVENTS 200000
static int m_read_end[16384], m_write_end[16384];
static int64_t m_n, m_events, m_every_ns, m_seen;
static int64_t m_late[M_MAX_EVENTS];
static pid_t m_writer;

static inline int64_t m_ns(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return (int64_t)t.tv_sec * 1000000000 + t.tv_nsec;
}
static inline int64_t m_env(const char *name, int64_t otherwise) {
    const char *v = getenv(name);
    return v ? atoll(v) : otherwise;
}
static inline void m_send(int64_t i, int64_t value) {
    if (write(m_write_end[i], &value, sizeof value) != sizeof value) _exit(9);
}
static inline int64_t m_open(void) {
    struct rlimit r;
    getrlimit(RLIMIT_NOFILE, &r);
    r.rlim_cur = r.rlim_max;
    setrlimit(RLIMIT_NOFILE, &r);
    m_n = m_env("ROWS", 64);
    m_events = m_env("EVENTS", 20000);
    m_every_ns = m_env("EVERY_NS", 20000);
    for (int64_t i = 0; i < m_n; i++) {
        int p[2];
        if (pipe(p) != 0) exit(3);
        m_read_end[i] = p[0];
        m_write_end[i] = p[1];
    }
    return m_n;
}
static inline int64_t m_fd(int64_t i) { return m_read_end[i]; }
static inline void m_start(void) {
    m_writer = fork();
    if (m_writer != 0) return;
    int64_t next = m_ns() + 20000000; /* let every row park first */
    uint64_t pick = 12345;
    for (int64_t k = 0; k < m_events; k++) {
        while (m_ns() < next) { }
        next += m_every_ns;
        pick = pick * 6364136223846793005ULL + 1442695040888963407ULL;
        m_send((int64_t)((pick >> 33) % (uint64_t)m_n), m_ns());
    }
    for (int64_t i = 0; i < m_n; i++) m_send(i, -1);
    _exit(0);
}
/* Reads one message; false when it is the last one. */
static inline int64_t m_take(int64_t fd) {
    int64_t sent;
    if (read((int)fd, &sent, sizeof sent) != sizeof sent) exit(4);
    if (sent < 0) return 0;
    m_late[m_seen++] = m_ns() - sent;
    return 1;
}
static int m_cmp(const void *a, const void *b) {
    int64_t x = *(const int64_t *)a, y = *(const int64_t *)b;
    return x < y ? -1 : x > y;
}
static inline void m_report(void) {
    struct rusage u;
    getrusage(RUSAGE_SELF, &u);
    double cpu = (u.ru_utime.tv_sec + u.ru_stime.tv_sec) * 1e9 + (u.ru_utime.tv_usec + u.ru_stime.tv_usec) * 1e3;
    waitpid(m_writer, NULL, 0);
    qsort(m_late, (size_t)m_seen, sizeof *m_late, m_cmp);
    printf("%lld %.0f %.1f %.1f\n", (long long)m_seen, cpu / (double)m_seen,
           (double)m_late[m_seen / 2] / 1e3, (double)m_late[m_seen * 99 / 100] / 1e3);
}
