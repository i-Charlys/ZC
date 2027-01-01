"""A checked sum of `a[i] * b[i]` that runs faster than the unchecked one.

A 64-bit vector multiply costs three operations on AVX-512 and does not exist
on AVX2. When both factors of a whole block lie in [-2**26, 2**26), the 32x32
multiply (`pmuldq`, one operation) gives the exact product, and no partial sum
of 1024 such terms can leave i64. The range test that the overflow check needs
is therefore also what allows the cheap multiply. A block outside the range
writes nothing, and the caller sums it the general way.
"""

from __future__ import annotations

import re
from typing import List, Optional

# Bound on |factor|: 2**26 squared times the 1024 terms of a block is 2**62
PREAMBLE = [
    "#if defined(__x86_64__) && defined(__GNUC__) && !defined(__TINYC__) && \\",
    "    defined(__OPTIMIZE__) && !defined(ZC_NO_SIMD_CLONES)",
    '#define ZC_DOT_NARROW_CPU __builtin_cpu_supports("avx2")',
    "typedef long long zc_dot_v4 __attribute__((vector_size(32)));",
    "typedef unsigned long long zc_dot_u4 __attribute__((vector_size(32)));",
    "typedef int zc_dot_v8 __attribute__((vector_size(32)));",
    "#define ZC_DOT_STEP(k)                                                              \\",
    "    {                                                                               \\",
    "        zc_dot_v4 x, y;                                                             \\",
    "        __builtin_memcpy(&x, a + i + 4 * (k), 32);                                  \\",
    "        __builtin_memcpy(&y, b + i + 4 * (k), 32);                                  \\",
    "        m##k |= ((zc_dot_u4)x + half) | ((zc_dot_u4)y + half);                      \\",
    "        s##k += (zc_dot_u4)__builtin_ia32_pmuldq256((zc_dot_v8)x, (zc_dot_v8)y);    \\",
    "    }",
    '__attribute__((target("avx2"))) static ZC_MAYBE_UNUSED int zc_dot_narrow(',
    "    const int64_t *a, const int64_t *b, uint64_t n, uint64_t *total) {",
    "    const uint64_t h = UINT64_C(1) << 26;",
    "    const zc_dot_u4 half = {h, h, h, h};",
    "    zc_dot_u4 s0 = {0}, s1 = {0}, s2 = {0}, s3 = {0}, m0 = {0}, m1 = {0}, m2 = {0}, m3 = {0};",
    "    uint64_t i = 0;",
    "    for (; i + 16 <= n; i += 16) { ZC_DOT_STEP(0) ZC_DOT_STEP(1) ZC_DOT_STEP(2) ZC_DOT_STEP(3) }",
    "    for (; i + 4 <= n; i += 4) { ZC_DOT_STEP(0) }",
    "    zc_dot_u4 sv = s0 + s1 + s2 + s3, mv = m0 | m1 | m2 | m3;",
    "    uint64_t s = sv[0] + sv[1] + sv[2] + sv[3], m = mv[0] | mv[1] | mv[2] | mv[3];",
    "    for (; i < n; ++i) {",
    "        m |= ((uint64_t)a[i] + h) | ((uint64_t)b[i] + h);",
    "        s += (uint64_t)((int64_t)(int32_t)a[i] * (int64_t)(int32_t)b[i]);",
    "    }",
    "    if (m >= h + h) return 0;",
    "    *total = s;",
    "    return 1;",
    "}",
    "#else",
    "#define ZC_DOT_NARROW_CPU 0",
    "#define zc_dot_narrow(a, b, n, total) 0",
    "#endif",
    "",
]


def element_address(expr: str, index: str) -> Optional[str]:
    """`&array[index]` when `expr` is exactly a typed load `array[(size_t)(index)]`."""
    found = re.fullmatch(rf"[A-Za-z_][\w.]*\[\(size_t\)\({re.escape(index)}\)\]", expr)
    return f"&{expr}" if found else None


def block_lines(
    addresses: List[str], flag: str, acc: str, comb: str, total: str, index: str, stop: str, indent: str
) -> List[str]:
    """The narrow attempt at the block `[index, stop)`, placed before the general one."""
    a, b = addresses
    return [
        indent + line
        for line in (
            # the total so far is tested first: the kernel must write `total` only when it is used
            f"if ({flag} && (uint64_t)({stop} - {index}) >= 32u && ZC_DOT_NARROW_CPU &&",
            f"    (uint64_t){acc} + (UINT64_C(1) << 62) < (UINT64_C(1) << 63)) {{",
            f"    if (zc_dot_narrow({a}, {b}, (uint64_t)({stop} - {index}), &{total})) {{",
            f"        {acc} = (int64_t)((uint64_t){acc} {comb} {total});",
            f"        {index} = {stop};",
            "        continue;",
            "    }",
            f"    {flag} = 0;",
            "}",
        )
    ]
