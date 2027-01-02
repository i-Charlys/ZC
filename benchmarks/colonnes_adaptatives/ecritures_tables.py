#!/usr/bin/env python3
"""Table writes in ZC against the same loops in C, in ms per pass over 2^20 rows.

Usage: `python3 ecritures_tables.py [loops, comma separated, or all] [zc flags...]`,
e.g. `all --no-block-columns`. The C columns are gcc and clang at -O3, without and
with overflow checks.
"""
import subprocess
import sys
import tempfile
from pathlib import Path

ZC = str(Path(__file__).resolve().parents[2] / "bin" / "zc")
only = sys.argv[1].split(",") if len(sys.argv) > 1 else None
flags = sys.argv[2:]
WORK = Path(tempfile.mkdtemp(prefix="zc_writes_"))
N, T = 1 << 20, 300
C_TY = {"i64": "int64_t", "i32": "int32_t"}
# name -> (zc body, C body unchecked, C body checked)
LOOPS = {
    "x += k": ("e.x += k", "x[i] += k;", "if (__builtin_add_overflow(x[i], k, &x[i])) __builtin_trap();"),
    "x *= k": ("e.x *= k", "x[i] *= k;", "if (__builtin_mul_overflow(x[i], k, &x[i])) __builtin_trap();"),
    "x = a*b+c": ("e.x = e.a * e.b + e.c", "x[i] = a[i] * b[i] + c[i];",
                  "{{ {t} m; if (__builtin_mul_overflow(a[i], b[i], &m) | __builtin_add_overflow(m, c[i], &x[i])) __builtin_trap(); }}"),
    "x += b*c": ("e.x += e.b * e.c", "x[i] += b[i] * c[i];",
                 "{{ {t} m; if (__builtin_mul_overflow(b[i], c[i], &m) | __builtin_add_overflow(x[i], m, &x[i])) __builtin_trap(); }}"),
    "si: x += a": ("if e.v > 127{suf} {{ e.x += e.a }}", "if (v[i] > 127) x[i] += a[i];",
                   "if (v[i] > 127) {{ if (__builtin_add_overflow(x[i], a[i], &x[i])) __builtin_trap(); }}"),
    "x -= 1 si > 0": ("if e.a > 7{suf} {{ e.x -= 1{suf} }}", "if (a[i] > 7) x[i] -= 1;",
                      "if (a[i] > 7) {{ if (__builtin_sub_overflow(x[i], 1, &x[i])) __builtin_trap(); }}"),
}


def zc_src(ty, body):
    suf = "" if ty == "i64" else ty
    cast = "" if ty == "i64" else f" as {ty}"

    def val(mul, mask):
        return f"(((i as i64 *% {mul}) >> 20) & {mask}){cast}"

    k = f"(((now_ns() % 2) as i64) * 2 - 1){cast}"
    return f'''import "std/io"
import "std/time"

table U [cap {N}] {{ state A {{ x: {ty}, a: {ty}, b: {ty}, c: {ty}, v: {ty} }} }}

fn main() -> i64 {{
    for i in 0..{N} {{ _h := U.spawn_A({val(2654435761, 127)}, {val(40503, 15)}, {val(69069, 15)}, {val(1103515245, 15)}, (((i as i64 *% 6364136223846793005) >> 33) & 255){cast}) }}
    k := {k}
    best := 9223372036854775807
    for _k in 0..5 {{
        t := now_ns()
        for _r in 0..{T} {{
            for e in U.A {{ {body.format(suf=suf)} }} }}
        d := (now_ns() - t) as i64
        if d < best {{ best = d }}
    }}
    print_i64("ns", best / {T})
    s := 0
    for e in U.A {{ s += e.x{"" if ty == "i64" else " as i64"} }}
    print_i64("s", if k > 0{suf} {{ s }} else {{ s }})
    0
}}
'''


def c_src(ty, body):
    t = C_TY[ty]
    return f'''#include <stdint.h>
#include <stdio.h>
#include <time.h>
#define N {N}u
static {t} x[N], a[N], b[N], c[N], v[N];
static int64_t now(void) {{ struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return t.tv_sec * 1000000000ll + t.tv_nsec; }}
static int64_t val(uint64_t i, uint64_t mul, int64_t mask) {{ return ((int64_t)(i * mul) >> 20) & mask; }}
int main(void) {{
    for (uint64_t i = 0; i < N; ++i) {{
        x[i] = ({t})val(i, 2654435761ull, 127); a[i] = ({t})val(i, 40503, 15); b[i] = ({t})val(i, 69069, 15);
        c[i] = ({t})val(i, 1103515245, 15); v[i] = ({t})(((int64_t)(i * 6364136223846793005ull) >> 33) & 255);
    }}
    volatile {t} kv = ({t})((now() % 2) * 2 - 1);
    const {t} k = kv;
    int64_t best = INT64_MAX;
    for (int r5 = 0; r5 < 5; ++r5) {{
        int64_t t0 = now();
        for (int r = 0; r < {T}; ++r) {{ for (unsigned i = 0; i < N; ++i) {{ {body.replace("{t}", t)} }} __asm__ volatile("" : : "r"(x), "r"(a), "r"(b), "r"(c), "r"(v) : "memory"); }}
        int64_t d = now() - t0; if (d < best) best = d;
    }}
    int64_t s = 0;
    for (unsigned i = 0; i < N; ++i) s += x[i];
    printf("ns: %lld\\ns: %lld\\n", (long long)(best / {T}), (long long)s);
}}
'''


def run(exe):
    done = subprocess.run([exe], capture_output=True, text=True)
    out = done.stdout.split()
    if done.returncode:
        return float("nan"), done.stderr.strip()
    return int(out[1]) / 1e6, out[3]


print(f"{'':22s} {'ZC':>6s} {'gcc':>6s} {'gcc vérif':>9s} {'clang':>6s} {'clang vérif':>11s}")
for ty in C_TY:
    for name, (zb, cb, cc_body) in LOOPS.items():
        if only and name not in only and "all" not in only:
            continue
        (WORK / "p.zc").write_text(zc_src(ty, zb))
        r = subprocess.run(["python3", "-B", ZC, str(WORK / "p.zc"), "-o", str(WORK / "pz"), *flags], capture_output=True, text=True)
        if r.returncode:
            print(r.stdout, r.stderr)
            sys.exit(1)
        z, sz = run(str(WORK / "pz"))
        row = [z]
        for cc in ("gcc", "clang"):
            for body in (cb, cc_body):
                (WORK / "c.c").write_text(c_src(ty, body))
                subprocess.run([cc, "-O3", str(WORK / "c.c"), "-o", str(WORK / "pc")], check=True)
                t, _sc = run(str(WORK / "pc"))
                row.append(t)
        print(f"{ty + ' ' + name:22s} {row[0]:6.3f} {row[1]:6.3f} {row[2]:9.3f} {row[3]:6.3f} {row[4]:11.3f}  {sz[:40]}", flush=True)
