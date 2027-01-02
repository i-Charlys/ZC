"""A checked sum of `a[i] * b[i]` written with vectors, at the speed of the unchecked one.

The compiler's own loop pays four extra operations per vector to learn how large
the factors are. Here the factors of a chunk are only tested against a range
`[-2**ka, 2**ka)`, which costs three, and the ranges follow the data: when a chunk
falls outside, it is summed again while measuring it, and two misses in a row
widen the ranges. While both ranges fit 32 bits the multiply is `pmuldq`, one
operation instead of three. The chunks add up a bound on the sum of `|a*b|`;
when the total so far plus that bound stays in i64 no partial sum of the source
loop can overflow. Otherwise the caller sums the block the general way, which
traps where the source loop would.
"""

from __future__ import annotations

import re
from typing import List, Optional

_MACROS = r"""
/* MinGW GCC does not align the stack for 32 and 64 byte vectors (GCC bug 54412). */
#if defined(__x86_64__) && defined(__GNUC__) && !defined(__TINYC__) && \
    defined(__OPTIMIZE__) && !defined(ZC_NO_SIMD_CLONES) && \
    !(defined(_WIN32) && !defined(__clang__))
#define ZC_DOT_CPU __builtin_cpu_supports("avx2")
typedef unsigned long long zc_dot_y __attribute__((vector_size(32)));
typedef unsigned long long zc_dot_z __attribute__((vector_size(64)));
typedef long long zc_dot_sz __attribute__((vector_size(64)));
typedef int zc_dot_iy __attribute__((vector_size(32)));
typedef int zc_dot_iz __attribute__((vector_size(64)));
#define ZC_DOT_MUL_Y(x, y) ((zc_dot_y)__builtin_ia32_pmuldq256((zc_dot_iy)(x), (zc_dot_iy)(y)))
#ifdef __clang__
#define ZC_DOT_MUL_Z(x, y) ((zc_dot_z)__builtin_ia32_pmuldq512((zc_dot_iz)(x), (zc_dot_iz)(y)))
#else
#define ZC_DOT_MUL_Z(x, y) ((zc_dot_z)__builtin_ia32_pmuldq512_mask( \
    (zc_dot_iz)(x), (zc_dot_iz)(y), (zc_dot_sz){0}, (unsigned char)-1))
#endif
#define ZC_DOT_MUL_FULL(x, y) ((x) * (y))
#define ZC_DOT_LANES(T) (sizeof(T) / 8u)
#define ZC_DOT_GET(T, v, p) T v; __builtin_memcpy(&v, (p), sizeof(T))
#define ZC_DOT_STEP(T, MUL, k) {                                       \
        ZC_DOT_GET(T, x, a + i + (k) * ZC_DOT_LANES(T));               \
        ZC_DOT_GET(T, y, b + i + (k) * ZC_DOT_LANES(T));               \
        mx##k |= x + ha; my##k |= y + hb; s##k += MUL(x, y); }
/* 16 vectors, with the largest offset factors met */
#define ZC_DOT_FAST(T, MUL) do {                                       \
        T s0 = {0}, s1 = {0}, s2 = {0}, s3 = {0};                      \
        T mx0 = {0}, mx1 = {0}, mx2 = {0}, mx3 = {0};                  \
        T my0 = {0}, my1 = {0}, my2 = {0}, my3 = {0};                  \
        for (uint64_t j = 0; j < 4u; ++j, i += 4u * ZC_DOT_LANES(T)) { \
            ZC_DOT_STEP(T, MUL, 0) ZC_DOT_STEP(T, MUL, 1)              \
            ZC_DOT_STEP(T, MUL, 2) ZC_DOT_STEP(T, MUL, 3) }            \
        i -= 16u * ZC_DOT_LANES(T);                                    \
        T sv = (s0 + s1) + (s2 + s3), xv = (mx0 | mx1) | (mx2 | mx3);  \
        T yv = (my0 | my1) | (my2 | my3);                              \
        sum = 0; ox = 0; oy = 0;                                       \
        for (unsigned l = 0; l < ZC_DOT_LANES(T); l++) { sum += sv[l]; ox |= xv[l]; oy |= yv[l]; } \
    } while (0)
/* the same 16 vectors with any values, measuring them */
#define ZC_DOT_EXACT(T) do {                                           \
        T s = {0}, xv = {0}, yv = {0};                                 \
        for (uint64_t j = 0; j < 16u * ZC_DOT_LANES(T); j += ZC_DOT_LANES(T)) { \
            ZC_DOT_GET(T, x, a + i + j); ZC_DOT_GET(T, y, b + i + j);  \
            xv |= x ^ (x + x); yv |= y ^ (y + y); s += x * y; }        \
        sum = 0; ox = 0; oy = 0;                                       \
        for (unsigned l = 0; l < ZC_DOT_LANES(T); l++) { sum += s[l]; ox |= xv[l]; oy |= yv[l]; } \
    } while (0)
static inline unsigned zc_dot_bits(uint64_t m) { return 63u - (unsigned)__builtin_clzll(m | 1u); }
/* 1, with the sum in `*total`, when `acc` plus or minus any part of it stays in i64 */
#define ZC_DOT_KERNEL(NAME, ISA, T, MUL)                                          \
__attribute__((target(ISA), noinline)) static int NAME(                           \
    const int64_t *a, const int64_t *b, uint64_t n, int64_t acc, uint64_t *total, \
    unsigned *range) {                                                            \
    const uint64_t len = 16u * ZC_DOT_LANES(T);                                   \
    uint64_t t = 0, i = 0, sum, ox, oy;                                           \
    uint64_t bound = (uint64_t)(acc ^ (acc >> 63)) + 1u;                          \
    unsigned ka = range[0], kb = range[1], missed = 0u;                           \
    if (bound >> 63) return 0;                                                    \
    for (; i + len <= n; i += len) {                                              \
        T ha = {0}, hb = {0};                                                     \
        ha += UINT64_C(1) << ka; hb += UINT64_C(1) << kb;                         \
        if (__builtin_expect(ka < 32u && kb < 32u, 1)) ZC_DOT_FAST(T, MUL);       \
        else ZC_DOT_FAST(T, ZC_DOT_MUL_FULL);                                     \
        unsigned bits;                                                            \
        if (__builtin_expect((ox >> ka) < 2u && (oy >> kb) < 2u, 1)) {            \
            bits = ka + kb; missed = 0u;                                          \
        } else {                                                                  \
            ZC_DOT_EXACT(T);                                                      \
            unsigned ex = zc_dot_bits(ox), ey = zc_dot_bits(oy);                  \
            bits = ex + ey;                                                       \
            if (missed++ && ex < 62u && ey < 62u) { ka = ex; kb = ey; }           \
        }                                                                         \
        bits += zc_dot_bits(len);                                                 \
        if (__builtin_expect(bits > 62u, 0)) return 0;                            \
        bound += UINT64_C(1) << bits;                                             \
        if (__builtin_expect(bound >> 63, 0)) return 0;                           \
        t += sum;                                                                 \
    }                                                                             \
    for (; i < n; ++i) {                                                          \
        uint64_t x = (uint64_t)a[i], y = (uint64_t)b[i];                          \
        unsigned bits = zc_dot_bits(x ^ (x + x)) + zc_dot_bits(y ^ (y + y));      \
        if (bits > 62u) return 0;                                                 \
        bound += UINT64_C(1) << bits;                                             \
        if (bound >> 63) return 0;                                                \
        t += x * y;                                                               \
    }                                                                             \
    *total = t; range[0] = ka; range[1] = kb;                                     \
    return 1;                                                                     \
}
ZC_DOT_KERNEL(zc_dot_256, "avx2", zc_dot_y, ZC_DOT_MUL_Y)
ZC_DOT_KERNEL(zc_dot_512, "avx512f,avx512dq,avx512vl", zc_dot_z, ZC_DOT_MUL_Z)
static ZC_MAYBE_UNUSED int zc_dot(const int64_t *a, const int64_t *b, uint64_t n,
                                  int64_t acc, uint64_t *total, unsigned *range) {
    if (__builtin_cpu_supports("avx512dq") && __builtin_cpu_supports("avx512vl"))
        return zc_dot_512(a, b, n, acc, total, range);
    return zc_dot_256(a, b, n, acc, total, range);
}
#else
#define ZC_DOT_CPU 0
#define zc_dot(a, b, n, acc, total, range) ((void)(range), 0)
#endif
"""

PREAMBLE = _MACROS.strip("\n").split("\n") + [""]


def element_address(expr: str, index: str) -> Optional[str]:
    """`&array[index]` when `expr` is exactly a typed load `array[(size_t)(index)]`."""
    found = re.fullmatch(rf"[A-Za-z_][\w.]*\[\(size_t\)\({re.escape(index)}\)\]", expr)
    return f"&{expr}" if found else None


def range_declaration(name: str, indent: str) -> str:
    """The tested ranges, kept from one block of the loop to the next."""
    return f"{indent}unsigned {name}[2] = {{26u, 26u}};"


def block_lines(
    addresses: List[str], ranges: str, acc: str, comb: str, total: str, index: str, stop: str, indent: str
) -> List[str]:
    """The vector attempt at the block `[index, stop)`, placed before the general one."""
    a, b = addresses
    return [
        indent + line
        for line in (
            f"if (ZC_DOT_CPU && (uint64_t)({stop} - {index}) >= 32u &&",
            f"    zc_dot({a}, {b}, (uint64_t)({stop} - {index}), {acc}, &{total}, {ranges})) {{",
            f"    {acc} = (int64_t)((uint64_t){acc} {comb} {total});",
            f"    {index} = {stop};",
            "    continue;",
            "}",
        )
    ]
