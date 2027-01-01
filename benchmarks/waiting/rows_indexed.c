/* Same rows (one column per field), plus the missing index: a list of rows per due millisecond. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
static int64_t nap(int64_t id, int64_t left) { return (id * 7919 + left * 104729) % 1000 + 1; }
#define SLOTS 1024 /* more than the longest nap */
static int head[SLOTS];
int main(void) {
    const char *e = getenv("ZW_N"); int n = e ? atoi(e) : 1000;
    int64_t *due = malloc(n * 8), *left = malloc(n * 8);
    int *next = malloc(n * 4);
    for (int s = 0; s < SLOTS; s++) head[s] = -1;
    for (int i = 0; i < n; i++) { left[i] = 10; due[i] = nap(i, 10); int s = due[i] % SLOTS; next[i] = head[s]; head[s] = i; }
    int live = n; int64_t sum = 0, wakes = 0;
    for (int64_t now = 1; live; now++) {
        int i = head[now % SLOTS]; head[now % SLOTS] = -1;
        while (i >= 0) {
            int after = next[i];
            sum += (int64_t)(i + 1) * now; wakes++;
            if (left[i] > 1) { left[i]--; due[i] = now + nap(i, left[i]); int s = due[i] % SLOTS; next[i] = head[s]; head[s] = i; }
            else live--;
            i = after;
        }
    }
    printf("sum=%lld wakes=%lld\n", (long long)sum, (long long)wakes);
    return 0;
}
