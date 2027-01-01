/* A fingerprint that composes: for the bytes p[0..n), with a secret r,
 * b = sum of (p[i] + 1) * r^(n-1-i) modulo the prime 2^61 - 1. For two pieces,
 * print(xy) = (bx * ry + by, rx * ry), so a file's fingerprint is made from its
 * blocks' without reading them, however it was cut. It tells two contents
 * apart by accident with overwhelming odds; it is not a cryptographic hash and
 * proves nothing to someone who has seen fingerprints. */
#include <stddef.h>
#include <stdint.h>

#define PRINT_P ((1ULL << 61) - 1)

typedef struct {
    uint64_t b, r;
} Print;

static uint64_t print_reduce(unsigned __int128 x) {
    uint64_t y = (uint64_t)(x & PRINT_P) + (uint64_t)(x >> 61);
    y = (y & PRINT_P) + (y >> 61);
    return y >= PRINT_P ? y - PRINT_P : y;
}

static uint64_t print_mul(uint64_t a, uint64_t b) { return print_reduce((unsigned __int128)a * b); }

/* powers[k] = r^k for k = 0..32 */
static void print_powers(uint64_t powers[33], uint64_t r) {
    powers[0] = 1;
    for (int k = 1; k <= 32; k++) powers[k] = print_mul(powers[k - 1], r);
}

static Print print_of(const uint8_t *p, size_t n, const uint64_t powers[33]) {
    Print out = {0, 1};
    for (size_t k = n, square = powers[1]; k; k >>= 1, square = print_mul(square, square))
        if (k & 1) out.r = print_mul(out.r, square);
    for (; n >= 32; p += 32, n -= 32) { /* 32 bytes for one reduction */
        unsigned __int128 sum = (unsigned __int128)out.b * powers[32];
        for (int i = 0; i < 32; i++) sum += (unsigned __int128)(p[i] + 1u) * powers[31 - i];
        out.b = print_reduce(sum);
    }
    for (; n; p++, n--) out.b = print_reduce((unsigned __int128)out.b * powers[1] + *p + 1u);
    return out;
}

static Print print_join(Print x, Print y) {
    return (Print){print_reduce((unsigned __int128)x.b * y.r + y.b), print_mul(x.r, y.r)};
}
