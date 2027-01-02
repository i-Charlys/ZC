/* Put in front of zc_flow.c and of ring's code, unchanged, to time their calls: how
 * long in open, read, stat and close, summed over the threads, and how long the
 * program's thread waits for readers. */
#define _GNU_SOURCE
#include <fcntl.h>
#include <pthread.h>
#include <sys/stat.h>
#include <sys/types.h>
#include <unistd.h>

int timed_openat(int dir, const char *name, int flags);
int timed_open(const char *name, int flags, ...);
ssize_t timed_pread(int fd, void *buf, size_t n, off_t off);
int timed_fstat(int fd, struct stat *s);
int timed_close(int fd);
int timed_wait(pthread_cond_t *c, pthread_mutex_t *m);

#define openat(d, p, f) timed_openat(d, p, f)
#define open(...) timed_open(__VA_ARGS__)
#define pread(f, b, n, o) timed_pread(f, b, n, o)
#define fstat(f, s) timed_fstat(f, s)
#define close(f) timed_close(f)
#define pthread_cond_wait(c, m) timed_wait(c, m)
