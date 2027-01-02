#!/usr/bin/env python3
"""Table sums in ZC against the same loops in C, in ms per pass over 2^20 rows.

Usage: `python3 sommes_tables.py [zc flags...]`, e.g. `--no-block-columns` for plain
columns. The C columns are gcc and clang at -O3, without and with overflow checks.
"""
import subprocess
import sys
import tempfile
from pathlib import Path

ZC = str(Path(__file__).resolve().parents[2] / "bin" / "zc")
flags = sys.argv[1:]
WORK = Path(tempfile.mkdtemp(prefix="zc_sums_"))
N, T = 1 << 20, 300
TY = {"i64": ("int64_t", "274877906944"), "i32": ("int32_t", "2000000000"), "u32": ("uint32_t", "2000000000")}
LIM = {"i64": "100", "i32": "100i32", "u32": "100u32"}
LOOPS = {  # name -> (zc body, C body)
    "somme": ("s += e.x{as_}", "s += x[i]"),
    "comptage": ("if e.x > {lim} {{ s += 1 }}", "s += x[i] > 100"),
    "filtree 50%": ("if e.v > 127{suf} {{ s += e.x{as_} }}", "if (v[i] > 127) s += x[i]"),
}

def zc_src(ty, big, body):
    x = f"(i as i64 *% 2654435761) % {TY[ty][1]}" if big else "((i as i64 *% 2654435761) >> 20) & 127"
    v = "((i as i64 *% 6364136223846793005) >> 33) & 255"
    cast = "" if ty == "i64" else f" as {ty}"
    wrap = (lambda s: s) if ty == "i64" else (lambda s: f"({s}){cast}")
    return f'''import "std/io"
import "std/time"

table U [cap {N}] {{ state A {{ x: {ty}, v: {ty} }} }}

fn main() -> i64 {{
    for i in 0..{N} {{ _h := U.spawn_A({wrap(x)}, {wrap(v)}) }}
    s := 0
    best := 9223372036854775807
    for _k in 0..5 {{
        t := now_ns()
        for _r in 0..{T} {{ s = 0
            for e in U.A {{ {body} }} }}
        d := (now_ns() - t) as i64
        if d < best {{ best = d }}
    }}
    print_i64("ns", best / {T})
    print_i64("s", s)
    0
}}
'''

def c_src(ty, big, body, checked):
    c_ty = TY[ty][0]
    x = f"(int64_t)(i * 2654435761ull % {TY[ty][1]}ull)" if big else "(int64_t)((i * 2654435761ull >> 20) & 127)"
    if checked:
        term = "x[i] > 100" if "> 100" in body else "x[i]"
        body = body.replace(f"s += {term}", f"if (__builtin_add_overflow(s, (int64_t)({term}), &s)) __builtin_trap()")
    return f'''#include <stdint.h>
#include <stdio.h>
#include <time.h>
#define N {N}u
static {c_ty} x[N], v[N];
static int64_t now(void) {{ struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return t.tv_sec * 1000000000ll + t.tv_nsec; }}
int main(void) {{
    for (uint64_t i = 0; i < N; ++i) {{ x[i] = ({c_ty}){x}; v[i] = ({c_ty})((i * 6364136223846793005ull >> 33) & 255); }}
    int64_t s = 0, best = INT64_MAX;
    for (int k = 0; k < 5; ++k) {{
        int64_t t = now();
        for (int r = 0; r < {T}; ++r) {{ s = 0; for (unsigned i = 0; i < N; ++i) {body}; __asm__ volatile("" : : "r"(&s), "r"(x), "r"(v) : "memory"); }}
        int64_t d = now() - t; if (d < best) best = d;
    }}
    printf("ns: %lld\\ns: %lld\\n", (long long)(best / {T}), (long long)s);
}}
'''

def run(exe):
    out = subprocess.run([exe], capture_output=True, text=True).stdout.split()
    return int(out[1]) / 1e6, out[3]

print(f"{'':24s} {'ZC':>6s} {'gcc':>6s} {'gcc vérif':>9s} {'clang':>6s} {'clang vérif':>11s}")
for big in (False, True):
    for ty in TY:
        for name, (zb, cb) in LOOPS.items():
            body = zb.format(as_="" if ty == "i64" else " as i64", lim=LIM[ty], suf="" if ty == "i64" else ty)
            open(str(WORK / 'p.zc'), 'w').write(zc_src(ty, big, body))
            r = subprocess.run(['python3', '-B', ZC, str(WORK / 'p.zc'), '-o', str(WORK / 'pz'), *flags], capture_output=True, text=True)
            if r.returncode: print(r.stdout, r.stderr); sys.exit(1)
            z, sz = run(str(WORK / 'pz'))
            row = [z]
            for cc in ("gcc", "clang"):
                for checked in (False, True):
                    open(str(WORK / 'c.c'), 'w').write(c_src(ty, big, cb, checked))
                    subprocess.run([cc, '-O3', str(WORK / 'c.c'), '-o', str(WORK / 'pc')], check=True)
                    t, sc = run(str(WORK / 'pc'))
                    assert sc == sz, (ty, name, big, sc, sz)
                    row.append(t)
            print(f"{('grand ' if big else 'petit ') + ty + ' ' + name:24s} {row[0]:6.3f} {row[1]:6.3f} {row[2]:9.3f} {row[3]:6.3f} {row[4]:11.3f}", flush=True)
