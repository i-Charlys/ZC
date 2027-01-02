#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
static double now(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return t.tv_sec * 1e3 + t.tv_nsec / 1e6; }
static void report(const char *name, double ms, int64_t v) { printf("%s_ms: %.0f\n%s: %lld\n", name, ms, name, (long long)v); }
static uint64_t rng = 1;
static uint64_t next(void) { rng = rng * 6364136223846793005u + 1442695040888963407u; return rng >> 31; }
