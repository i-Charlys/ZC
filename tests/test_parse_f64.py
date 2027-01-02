#!/usr/bin/env python3
"""`zc_parse_f64` gives the bits of the closest double, ties to even: against C's strtod
on millions of random texts, and against exact decimals on and around the midpoints."""

from __future__ import annotations

import random
import shutil
import struct
import subprocess
import sys
import tempfile
from decimal import Decimal, getcontext
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
ZC = ROOT / "bin" / "zc"
EXE = "p.exe" if sys.platform == "win32" else "p"  # binary name

HARNESS = r"""
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "zc_parse_f64.h"

static long checked, bad;

static void check(const char *text, size_t len, const uint64_t *want) {
    char *end;
    const double d = strtod(text, &end);
    uint64_t theirs, ours = 0u;
    memcpy(&theirs, &d, sizeof theirs);
    const int64_t used = zc_parse_f64((const uint8_t *)text, (int64_t)len, &ours);
    ++checked;
    if (used != end - text || (used != 0 && ours != theirs) || (want != NULL && ours != *want)) {
        if (++bad <= 20) {
            printf("BAD %s: read %lld of %lld, %016" PRIx64 " for %016" PRIx64 "\n", text,
                   (long long)used, (long long)(end - text), ours, theirs);
        }
    }
}

static uint64_t state = 1;
static uint64_t rnd(void) { /* splitmix64 */
    uint64_t z = (state += UINT64_C(0x9E3779B97F4A7C15));
    z = (z ^ (z >> 30)) * UINT64_C(0xBF58476D1CE4E5B9);
    z = (z ^ (z >> 27)) * UINT64_C(0x94D049BB133111EB);
    return z ^ (z >> 31);
}

/* Random finite doubles, printed at every precision that rounds differently. */
static void printed(long count) {
    char text[128];
    for (long i = 0; i < count; ++i) {
        uint64_t bits = rnd();
        if (i % 16 == 0) { bits &= UINT64_C(0x800FFFFFFFFFFFFF); } /* subnormals */
        if ((bits & ZC_PF_INF) == ZC_PF_INF) { continue; }
        double d;
        memcpy(&d, &bits, sizeof d);
        switch (i % 4) {
        case 0: snprintf(text, sizeof text, "%.17g", d); break;
        case 1: snprintf(text, sizeof text, "%.*e", (int)(rnd() % 40u), d); break;
        case 2: snprintf(text, sizeof text, "%.*g", 1 + (int)(rnd() % 25u), d); break;
        default: snprintf(text, sizeof text, "%.18e", d); break;
        }
        check(text, strlen(text), i % 4 == 0 ? &bits : NULL);
    }
}

/* Random digit strings: short, around the 19 digits the fast path keeps, and long. */
static void spelled(long count) {
    static char text[1400];
    for (long i = 0; i < count; ++i) {
        int n = 0;
        const int kind = (int)(rnd() % 1000u);
        const int digits = kind < 600 ? 1 + (int)(rnd() % 12u)
                         : kind < 999 ? 15 + (int)(rnd() % 30u)
                                      : 700 + (int)(rnd() % 500u);
        const int point = (int)(rnd() % (unsigned)(digits + 1));
        if (rnd() % 2u) { text[n++] = rnd() % 2u ? '-' : '+'; }
        for (int k = 0; k < digits; ++k) {
            if (k == point) { text[n++] = '.'; }
            const unsigned pick = (unsigned)(rnd() % 16u); /* more zeros and nines */
            text[n++] = (char)('0' + (pick < 10u ? pick : pick < 13u ? 0u : 9u));
        }
        if (rnd() % 2u) {
            const int range = rnd() % 4u ? 30 : 360;
            n += snprintf(text + n, 16, "e%d", (int)(rnd() % (unsigned)(2 * range + 1)) - range);
        }
        text[n] = '\0';
        check(text, (size_t)n, NULL);
        /* a shorter slice reads no further than it says */
        const int cut = (int)(rnd() % (unsigned)(n + 1));
        const char kept = text[cut];
        text[cut] = '\0';
        check(text, (size_t)cut, NULL);
        text[cut] = kept;
    }
}

int main(int argc, char **argv) {
    static const char *const words[] = {
        "", "+", "-", ".", "+.", "e5", ".e1", "+-1", "--1", "in", "na", "inx", "x1", ",",
        "0", "-0", "+0.0", "00.00e00", "1.", ".5", "-.5e-1", "1e", "1e+", "1e-x", "1.2.3", "5e5.5",
        "1..2", "12a", "inf", "-INF", "Infinity", "-iNfInItY", "infinit", "infinityy", "nan",
        "-NaN", "NAN.", "0e99999999999999999999", "1e99999999999999999999",
        "-1e-99999999999999999999", "1e309", "-1.7976931348623159e308", "1.7976931348623158e308",
        "4.9406564584124654e-324", "2.4703282292062327e-324", "2.4703282292062328e-324",
        "2.2250738585072011e-308", "2.2250738585072014e-308", "9007199254740992",
        "9007199254740993", "9007199254740995", "7.2057594037927933e16",
        "18446744073709551615", "18446744073709551616", "1090544144181609348835077142190",
    };
    for (size_t i = 0; i < sizeof words / sizeof words[0]; ++i) {
        check(words[i], strlen(words[i]), NULL);
    }
    /* lines of "<expected bits in hexadecimal> <text>" */
    FILE *f = argc > 1 ? fopen(argv[1], "r") : NULL;
    static char line[4096];
    while (f != NULL && fgets(line, sizeof line, f) != NULL) {
        char *text;
        const uint64_t want = strtoull(line, &text, 16);
        ++text;
        text[strcspn(text, "\n")] = '\0';
        check(text, strlen(text), &want);
    }
    if (f == NULL) { return 2; }
    fclose(f);
    printed(2000000);
    spelled(600000);
    printf("checked %ld, bad %ld\n", checked, bad);
    return bad != 0;
}
"""


def bits_of(x: float) -> int:
    return struct.unpack("<Q", struct.pack("<d", x))[0]


def double_of(bits: int) -> float:
    return struct.unpack("<d", struct.pack("<Q", bits))[0]


def midpoint_cases(count: int) -> list[str]:
    """Texts on the midpoint of two neighbouring doubles, and just above and below it."""
    getcontext().prec = 2000  # every value here is exact
    rng = random.Random(1)
    edges = [0, 1, 2, (1 << 52) - 2, (1 << 52) - 1, 1 << 52, bits_of(1.0) - 1, bits_of(1.0),
             bits_of(2.0) - 1, bits_of(2.0**53), bits_of(sys.float_info.max) - 1,
             bits_of(sys.float_info.max)]
    lines = []
    for i in range(count):
        low = edges[i] if i < len(edges) else rng.randrange(0x7FEFFFFFFFFFFFFF >> (i % 3 == 0) * 11)
        high = Decimal(2) ** 1024 if low + 1 == 0x7FF0000000000000 else Decimal(double_of(low + 1))
        mid = (Decimal(double_of(low)) + high) / 2
        sign, digits, exp = mid.as_tuple()
        text = "".join(map(str, digits))
        even = low if low % 2 == 0 else low + 1
        far = "0" * rng.choice((0, 3, 30, 900))
        lines.append(f"{even:x} {text}e{exp}")
        lines.append(f"{even:x} {text}{far}e{exp - len(far)}")
        lines.append(f"{low + 1:x} {text}{far}1e{exp - len(far) - 1}")
        below = str(int(text) - 1) + "9" * (len(far) + 1)
        lines.append(f"{low:x} {below}e{exp - len(far) - 1}")
        for line in lines[-4:]:  # Python's own reader agrees with the expected bits
            want, spelled = line.split()
            assert bits_of(float(spelled)) == int(want, 16), line
    return lines


def test_against_strtod() -> None:
    cc = shutil.which("cc") or shutil.which("gcc") or shutil.which("clang")
    if cc is None or sys.platform == "win32":  # msvcrt's strtod is not exact
        print("test_parse_f64: no exact strtod here, C comparison skipped")
        return
    with tempfile.TemporaryDirectory(prefix="zc_f64_") as td:
        d = Path(td)
        (d / "h.c").write_text(HARNESS, encoding="utf-8")
        (d / "cases").write_text("\n".join(midpoint_cases(6000)) + "\n", encoding="ascii")
        subprocess.run([cc, "-std=c11", "-D_GNU_SOURCE", "-O2", "-Wall", "-Wextra", "-Werror",
                        "-I", str(ROOT / "csrc"), str(d / "h.c"), "-o", str(d / EXE)],
                       check=True, timeout=300)
        got = subprocess.run([str(d / EXE), str(d / "cases")], capture_output=True, text=True,
                             timeout=600)
        print(got.stdout.strip())
        assert got.returncode == 0, got.stdout + got.stderr


PROGRAM = """import "std/io"
import "std/bytes"

fn show(const s: u8[]) {
    switch bytes_parse_f64(s) { Ok(v) => print_i64(c"ok", i64(v * 100.0)), Err(e) => print_i64(c"err", i64(e)), }
}

fn main() -> i64 {
    t := [u8('1'), u8('2'), u8('.'), u8('5'), u8(','), u8('-'), u8('4')]
    show(t[0..4])
    show(t[5..7])
    show(t[0..5])
    show(t[0..0])
    r := bytes_scan_f64(t, 0)
    print_i64(c"read", r.len)
    print_i64(c"past", bytes_scan_f64(t, 7).len)
    print_i64(c"before", bytes_scan_f64(t, -1).len)
    0
}
"""


def test_from_zc() -> None:
    with tempfile.TemporaryDirectory(prefix="zc_f64_") as td:
        d = Path(td)
        (d / "p.zc").write_text(PROGRAM, encoding="utf-8")
        built = subprocess.run([sys.executable, "-B", str(ZC), str(d / "p.zc"), "-o", str(d / EXE)],
                               capture_output=True, text=True, timeout=300)
        assert built.returncode == 0, built.stderr
        got = subprocess.run([str(d / EXE)], capture_output=True, text=True, timeout=60)
        assert got.returncode == 0, got.stderr
        assert got.stdout.split() == ["ok:", "1250", "ok:", "-400", "err:", "-2", "err:", "-1",
                                      "read:", "4", "past:", "0", "before:", "0"], got.stdout


if __name__ == "__main__":
    test_against_strtod()
    test_from_zc()
    print("test_parse_f64: OK")
