/* The effects of task.zc: same task count and checksum line as bench_io.c. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

static int64_t sum, wakes;

int64_t zw_tasks(void) { const char *n = getenv("ZW_N"); return n ? atoll(n) : 10000; }
void zw_wake(int64_t id, int64_t now) { sum += (id + 1) * now; wakes++; }
void zw_end(void) { printf("sum=%lld wakes=%lld\n", (long long)sum, (long long)wakes); }
