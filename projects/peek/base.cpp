/* The full reads the see-through reader is held against, on "data.json":
 *   base c         the fastest pass written here: find '"age":' 32 bytes at a time
 *   base simdjson  every line parsed by simdjson (built with -DSIMDJSON and its two files)
 */
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <ctime>
#include <fcntl.h>
#include <sys/mman.h>
#include <sys/stat.h>
#include <unistd.h>
#ifdef __AVX2__
#include <immintrin.h>
#endif
#ifdef SIMDJSON
#include "simdjson.h"
#endif

static double now() { timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return t.tv_sec * 1e6 + t.tv_nsec / 1e3; }

static unsigned age_above(const uint8_t *s, size_t at, size_t n) {
    unsigned x = 0;
    while (at < n && s[at] == ' ') at++;
    for (; at < n && (unsigned)(s[at] - '0') < 10; at++) x = x * 10 + s[at] - '0';
    return x > 30;
}

static void c_full(const uint8_t *s, size_t n, uint64_t &count, uint64_t &lines) {
    size_t i = 0;
#ifdef __AVX2__
    const __m256i q = _mm256_set1_epi8('"'), a = _mm256_set1_epi8('a'), nl = _mm256_set1_epi8('\n');
    for (; i + 34 <= n; i += 32) {
        __m256i x = _mm256_loadu_si256((const __m256i *)(s + i));
        uint32_t hit = _mm256_movemask_epi8(_mm256_and_si256(_mm256_cmpeq_epi8(x, q),
            _mm256_cmpeq_epi8(_mm256_loadu_si256((const __m256i *)(s + i + 1)), a)));
        for (; hit; hit &= hit - 1) {
            size_t p = i + __builtin_ctz(hit);
            if (p + 6 <= n && !memcmp(s + p, "\"age\":", 6)) count += age_above(s, p + 6, n);
        }
        lines += __builtin_popcount((uint32_t)_mm256_movemask_epi8(_mm256_cmpeq_epi8(x, nl)));
    }
#endif
    for (; i < n; i++) {
        if (s[i] == '\n') lines++;
        if (i + 6 <= n && !memcmp(s + i, "\"age\":", 6)) count += age_above(s, i + 6, n);
    }
}

int main(int argc, char **argv) {
    uint64_t count = 0, lines = 0;
    double start = now();
    if (argc > 1 && !strcmp(argv[1], "simdjson")) {
#ifdef SIMDJSON
        simdjson::padded_string text; /* its way in is to load the whole file */
        if (simdjson::padded_string::load("data.json").get(text)) return 1;
        simdjson::ondemand::parser parser;
        simdjson::ondemand::document_stream docs;
        if (parser.iterate_many(text, 1 << 22).get(docs)) return 1;
        for (auto doc : docs) {
            int64_t age;
            if (!doc["age"].get(age) && age > 30) count++;
            lines++;
        }
#else
        return 2;
#endif
    } else {
        int fd = open("data.json", O_RDONLY);
        struct stat st;
        if (fd < 0 || fstat(fd, &st)) return 1;
        uint8_t *s = (uint8_t *)mmap(0, st.st_size, PROT_READ, MAP_PRIVATE, fd, 0);
        start = now();
        c_full(s, st.st_size, count, lines);
    }
    printf("exact: %llu\nlines: %llu\nus: %.0f\n", (unsigned long long)count, (unsigned long long)lines, now() - start);
    return 0;
}
