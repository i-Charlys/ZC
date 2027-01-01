#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
static int64_t nap(int64_t id, int64_t left) { return (id * 7919 + left * 104729) % 1000 + 1; }
int main(void) {
    const char *e = getenv("ZW_N"); int n = e ? atoi(e) : 1000;
    int64_t *due = malloc(n * 8), *left = malloc(n * 8), *id = malloc(n * 8);
    for (int i = 0; i < n; i++) { id[i] = i; left[i] = 10; due[i] = nap(i, 10); }
    int live = n; int64_t sum = 0, wakes = 0, visits = 0, ticks = 0;
    while (live) {
        int64_t now = INT64_MAX;
        for (int i = 0; i < live; i++) if (due[i] < now) now = due[i];
        ticks++;
        for (int i = 0; i < live; i++) {
            visits++;
            if (due[i] > now) continue;
            sum += (id[i] + 1) * now; wakes++;
            if (left[i] > 1) { left[i]--; due[i] = now + nap(id[i], left[i]); }
            else { live--; id[i] = id[live]; due[i] = due[live]; left[i] = left[live]; i--; }
        }
    }
    printf("sum=%lld wakes=%lld ticks=%lld visits=%lld\n", (long long)sum, (long long)wakes, (long long)ticks, (long long)visits);
    return 0;
}
