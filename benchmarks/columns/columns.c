/* The same work in plain C: gcc -O3 columns.c -o columns_c && ./columns_c */
#include <stdint.h>
#include <stdio.h>
static uint32_t age[1000000];
static int32_t hp[1000000];
__attribute__((noinline)) static void tick(uint32_t n) {
    for (uint32_t i = 0; i < n; i++) {
        age[i] += 1u;
        int32_t h = (int32_t)((uint32_t)hp[i] + 2u);
        hp[i] = h > 100000000 ? 100000000 : h;
    }
}
int main(void) {
    for (uint32_t i = 0; i < 1000000u; i++) { age[i] = i; hp[i] = (int32_t)i; }
    for (int t = 0; t < 2000; t++) { tick(1000000u); __asm__ volatile("" ::: "memory"); }
    long long s = 0;
    for (uint32_t i = 0; i < 1000000u; i++) s += (long long)age[i] + hp[i];
    printf("s: %lld\n", s);
    return 0;
}
