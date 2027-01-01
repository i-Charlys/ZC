#include <stdint.h>
#include <stdio.h>
#include <time.h>
static inline int64_t clock_ns(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return (int64_t)t.tv_sec * 1000000000 + t.tv_nsec;
}
static inline void clock_report(int64_t rows, int64_t ns) {
    printf("%lld rows, %.1f ms from zc_reload to the new code\n", (long long)rows, (double)ns / 1e6);
}
