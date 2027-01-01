#!/usr/bin/env python3
"""Time loops with indirect reads, with and without prefetch (`zclang/prefetch.py`).

Each ZC kernel is compiled twice (`--no-prefetch` or not) and called from C on
tables of 2^8 KiB to 2 GiB. The two builds alternate and the median of 7 runs is
kept, because a shared machine drifts more than some of the gaps being measured.

    python3 benchmarks/prefetch_bench.py [--cc gcc] [--sizes 14,18,20,24,28]
"""

from __future__ import annotations

import argparse
from pathlib import Path
import statistics
import subprocess
import sys
import tempfile

REPO_ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(REPO_ROOT))

from zclang.driver import compile_source  # noqa: E402

KERNELS = """
fn mix(x: u64) -> u64 {
    h := x
    for _ in 0..60 {
        h = (h ^ (h >> 31u64)) * 0x9E3779B97F4A7C15u64
    }
    h
}

// dictionary decode: one indirect read, almost no work
pub fn decode(const idx: u32[], const tab: u64[], out: u64[]) -> u64 {
    acc: u64 := 0
    for i in 0..idx.len {
        acc = acc +% tab[usize(idx[i])]
    }
    acc
}

// hash join probe: hashed key, then one slot
pub fn probe(const idx: u32[], const tab: u64[], out: u64[]) -> u64 {
    hits: u64 := 0
    for i in 0..idx.len {
        h := (u64(idx[i]) * 0x9E3779B97F4A7C15u64) >> 20u64
        v := tab[usize(h % u64(tab.len))]
        if (v & 7u64) == 1u64 { hits = hits +% v }
    }
    hits
}

// group by: add into the row's group
pub fn group_by(const idx: u32[], const tab: u64[], out: u64[]) -> u64 {
    for i in 0..idx.len {
        out[usize(idx[i])] = out[usize(idx[i])] +% u64(i)
    }
    out[usize(idx[0])]
}

// two dependent reads
pub fn two_hops(const idx: u32[], const tab: u64[], out: u64[]) -> u64 {
    acc: u64 := 0
    for i in 0..idx.len {
        j := usize(tab[usize(idx[i])] % u64(tab.len))
        acc = acc +% tab[j] * 3u64
    }
    acc
}

// one read, then a long computation, each row on its own
pub fn heavy_free(const idx: u32[], const tab: u64[], out: u64[]) -> u64 {
    acc: u64 := 0
    for i in 0..idx.len {
        acc = acc +% mix(tab[usize(idx[i])])
    }
    acc
}

// one read, then a long computation that depends on the row before
pub fn heavy(const idx: u32[], const tab: u64[], out: u64[]) -> u64 {
    acc: u64 := 0
    for i in 0..idx.len {
        acc = acc ^ mix(tab[usize(idx[i])] ^ acc)
    }
    acc
}
"""

NAMES = ("decode", "probe", "group_by", "two_hops", "heavy_free", "heavy")

HARNESS = r"""
#include <stdio.h>
#include <stdlib.h>
#include <time.h>
#include KERNELS
static double now(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return t.tv_sec * 1e9 + t.tv_nsec; }
static uint64_t seed = 88172645463325252ull;
static uint64_t rnd(void) { seed ^= seed << 13; seed ^= seed >> 7; seed ^= seed << 17; return seed; }
int main(int argc, char **argv) {
    size_t n = (size_t)1 << atoi(argv[1]), m = (size_t)1 << 21;
    int ordered = atoi(argv[3]);
    uint64_t *tab = malloc(n * 8), *out = calloc(n, 8);
    uint32_t *idx = malloc(m * 4);
    if (!tab || !out || !idx) return 1;
    for (size_t i = 0; i < n; i++) tab[i] = rnd();
    for (size_t i = 0; i < m; i++) idx[i] = (uint32_t)((ordered ? i : rnd()) & (n - 1));
    Zc_SLRO_R_P_u32 si = { (const uint8_t *)idx, idx, (uint32_t)m };
    Zc_SLRO_R_P_u64 st = { (const uint8_t *)tab, tab, (uint32_t)n };
    Zc_SLRW_R_P_u64 so = { (uint8_t *)out, out, (uint32_t)n };
/* A volatile pointer: the C compiler must make both calls, and cannot fold one into the other. */
#define RUN(name) if (!strcmp(argv[2], #name)) { \
        __typeof__(&zc_fn_##name) volatile f = zc_fn_##name; \
        uint64_t r = f(si, st, so); /* warm up */ \
        double a = now(); uint64_t r2 = f(si, st, so); \
        double ns = (now() - a) / m; \
        printf("%f %llu\n", ns, (unsigned long long)(r * 31u + r2)); }
    RUN(decode) RUN(probe) RUN(group_by) RUN(two_hops) RUN(heavy_free) RUN(heavy)
    return 0;
}
"""


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--cc", default="gcc")
    ap.add_argument("--sizes", default="14,18,20,24,28", help="log2 of the table's element count")
    args = ap.parse_args()
    with tempfile.TemporaryDirectory(prefix="zc_pfbench_") as td:
        work = Path(td)
        (work / "h.c").write_text(HARNESS, encoding="utf-8")
        for name, off in (("off", True), ("on", False)):
            rc, _, _, _ = compile_source(KERNELS, filename="k.zc", emit_lib=True, no_prefetch=off,
                                         emit_c_path=str(work / f"{name}.c"), out_bin=str(work / f"{name}.so"))
            assert rc == 0, "kernel compile failed"
            subprocess.run([args.cc, "-O3", "-march=native", "-w", f"-I{REPO_ROOT / 'csrc'}",
                            f'-DKERNELS="{name}.c"', str(work / "h.c"), "-o", str(work / name),
                            "-lpthread", "-lm"], check=True, cwd=work)
        print(f"{'kernel':10} {'table':>9} {'indices':8} {'off ns':>8} {'on ns':>8} {'off/on':>7}")
        cases = [(int(s), "0") for s in args.sizes.split(",")] + [(24, "1")]
        for name in NAMES:
            for lg, ordered in cases:
                times: dict[str, list[float]] = {"off": [], "on": []}
                results = set()
                for _ in range(7):
                    for build in ("off", "on"):
                        p = subprocess.run([str(work / build), str(lg), name, ordered],
                                           capture_output=True, text=True, check=True)
                        t, r = p.stdout.split()
                        times[build].append(float(t))
                        results.add(r)
                assert len(results) == 1, f"{name}: results differ {results}"
                off, on = statistics.median(times["off"]), statistics.median(times["on"])
                size = (1 << lg) * 8
                label = f"{size >> 20} MiB" if size >= 1 << 20 else f"{size >> 10} KiB"
                print(f"{name:10} {label:>9} {'in order' if ordered == '1' else 'random':8} "
                      f"{off:8.2f} {on:8.2f} {off / on:7.2f}", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
