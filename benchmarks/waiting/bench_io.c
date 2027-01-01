#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

int64_t zw_tasks(void) {
    const char *n = getenv("ZW_N");
    return n ? atoll(n) : 1000;
}

void zw_print(int64_t sum, int64_t wakes) {
    printf("sum=%lld wakes=%lld\n", (long long)sum, (long long)wakes);
}
