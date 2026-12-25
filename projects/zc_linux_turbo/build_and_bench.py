#!/usr/bin/env python3
"""Build, verify, emit kernel C11, and run honest host benchmarks for ZC Sovereign Turbo.

Usage:
  python3 projects/zc_linux_turbo/build_and_bench.py
  python3 projects/zc_linux_turbo/build_and_bench.py --emit-kernel /tmp/zc_turbo_kernel_gen.c
"""

from __future__ import annotations

import argparse
import json
import os
import platform
import shutil
import subprocess
import sys
from pathlib import Path

PROJ = Path(__file__).resolve().parent
ZC_ROOT = PROJ.parent.parent
ZC_BIN = ZC_ROOT / "bin" / "zc"
CSRC = ZC_ROOT / "csrc"
BUILD = PROJ / "build"

LIB_MODULES = [
    "zc_sched_o1.zc",
    "zc_slab_lockfree.zc",
    "zc_crc32_turbo.zc",
    "zc_capsule_filter.zc",
    "zc_ipc_swarm.zc",
]
KERNEL_ENTRY = "zc_turbo_kernel.zc"

FREESTANDING_RT_SHIM = """/* Minimal -nostdinc-safe zclang_rt.h shim for freestanding check */
#ifndef ZCLANG_RT_FREESTANDING_CHECK_H
#define ZCLANG_RT_FREESTANDING_CHECK_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
extern void *memcpy(void *dst, const void *src, size_t n);
extern void *memset(void *dst, int c, size_t n);
typedef struct ZcRegionStack { uint8_t *base; size_t cap; size_t used; } ZcRegionStack;
typedef struct ZcRtIdxRange { int64_t lo; int64_t hi; bool ok; } ZcRtIdxRange;
#ifndef ZC_RT_LIKELY
#  define ZC_RT_LIKELY(x) __builtin_expect(!!(x), 1)
#endif
#ifndef ZC_RT_UNLIKELY
#  define ZC_RT_UNLIKELY(x) __builtin_expect(!!(x), 0)
#endif
static inline void zc_rt_trap(const char *msg, uint32_t line, uint32_t col) {
    (void)msg; (void)line; (void)col;
    __builtin_trap();
}
static inline uint64_t zc_rt_check_idx(uint64_t idx, uint64_t len, const char *msg) {
    if (ZC_RT_UNLIKELY(idx >= len)) zc_rt_trap(msg, 0u, 0u);
    return idx;
}
static inline void zc_rt_check_subslice(uint64_t start, uint64_t end, uint64_t len, const char *msg) {
    if (ZC_RT_UNLIKELY(start > end || end > len)) zc_rt_trap(msg, 0u, 0u);
}
static inline uint64_t zc_rt_read_u64_le_u(const uint8_t *p) {
    uint64_t v = 0u;
    memcpy(&v, p, sizeof(v));
    return v;
}
static inline ZcRtIdxRange zc_rt_irange_const(int64_t v) {
    ZcRtIdxRange r = { v, v, true };
    return r;
}
static inline ZcRtIdxRange zc_rt_irange_span(int64_t lo, int64_t hi) {
    ZcRtIdxRange r = { lo, hi, lo <= hi };
    return r;
}
static inline ZcRtIdxRange zc_rt_irange_add(ZcRtIdxRange a, ZcRtIdxRange b) {
    ZcRtIdxRange r = { 0, 0, false };
    if (!a.ok || !b.ok) return r;
    if (__builtin_add_overflow(a.lo, b.lo, &r.lo) || __builtin_add_overflow(a.hi, b.hi, &r.hi)) return r;
    r.ok = true;
    return r;
}
static inline ZcRtIdxRange zc_rt_irange_mul_pos(ZcRtIdxRange a, int64_t k) {
    ZcRtIdxRange r = { 0, 0, false };
    if (!a.ok || k <= 0) return r;
    if (__builtin_mul_overflow(a.lo, k, &r.lo) || __builtin_mul_overflow(a.hi, k, &r.hi)) return r;
    r.ok = true;
    return r;
}
static inline ZcRtIdxRange zc_rt_irange_u64_span(uint64_t lo, uint64_t hi_excl) {
    ZcRtIdxRange r = { 0, 0, false };
    if (lo >= hi_excl) return r;
    uint64_t hi_incl = hi_excl - 1u;
    if (hi_incl > (uint64_t)INT64_MAX) return r;
    r.lo = (int64_t)lo;
    r.hi = (int64_t)hi_incl;
    r.ok = true;
    return r;
}
static inline bool zc_rt_irange_in_bounds(ZcRtIdxRange r, uint64_t len) {
    return r.ok && r.lo >= 0 && (uint64_t)r.hi < len;
}
#endif
"""


def run(cmd: list[str], capture: bool = False) -> subprocess.CompletedProcess[str]:
    res = subprocess.run(cmd, text=True, capture_output=capture)
    if res.returncode != 0:
        if capture:
            sys.stderr.write(res.stdout)
            sys.stderr.write(res.stderr)
        raise SystemExit(f"Command failed ({res.returncode}): {' '.join(cmd)}")
    return res


def check_and_emit_kernel(out_c: Path, build_dir: Path = BUILD) -> None:
    for name in [*LIB_MODULES, KERNEL_ENTRY]:
        p = PROJ / name
        run([sys.executable, str(ZC_BIN), "fmt", "--check", str(p)])
    for name in LIB_MODULES:
        p = PROJ / name
        tmp_c = build_dir / f"{p.stem}_lib.c"
        build_dir.mkdir(parents=True, exist_ok=True)
        run([sys.executable, str(ZC_BIN), "--strict-syntax", "--emit-lib", "--emit-c", str(tmp_c), str(p)])
    out_c.parent.mkdir(parents=True, exist_ok=True)
    run([sys.executable, str(ZC_BIN), "--strict-syntax", "--emit-c", str(out_c), str(PROJ / KERNEL_ENTRY)])
    print(f"[PASS] fmt --check + --strict-syntax on {len(LIB_MODULES) + 1}/{len(LIB_MODULES) + 1} .zc modules -> {out_c} ({len(out_c.read_text().splitlines())} lines)")


def verify_freestanding_and_ubsan(kernel_c: Path, cc: str, build_dir: Path = BUILD) -> dict[str, str]:
    shim_dir = build_dir / "freestanding_shim"
    shim_dir.mkdir(parents=True, exist_ok=True)
    (shim_dir / "zclang_rt.h").write_text(FREESTANDING_RT_SHIM, encoding="utf-8")

    # 1. Freestanding compile test (no stdio/stdlib/math, -ffreestanding)
    wrap = build_dir / "freestanding_wrap.c"
    wrap.write_text(
        '#define main zc_turbo_unused_main\n'
        'int zc_turbo_unused_main(void);\n'
        f'#include "{kernel_c.name}"\n'
        '#undef main\n'
        'int zc_fs_probe(void) { return zc_fn_zc_turbo_selftest(); }\n',
        encoding="utf-8",
    )
    fs_obj = build_dir / "freestanding_wrap.o"
    run([
        cc, "-std=c11", "-O3", "-ffreestanding", "-fno-stack-protector",
        "-Wall", "-Wextra", "-Werror",
        f"-I{shim_dir}", f"-I{kernel_c.parent}",
        "-c", str(wrap), "-o", str(fs_obj),
    ])
    print("[PASS] Freestanding -ffreestanding -O3 -Wall -Wextra -Werror compile")

    # 2. ZC selftest under UBSan + -Wpedantic
    ub_bin = build_dir / "zc_selftest_ubsan"
    run([
        cc, "-std=c11", "-O1", "-g",
        "-fsanitize=undefined", "-fno-sanitize-recover=all",
        "-Wall", "-Wextra", "-Werror", "-Wpedantic",
        f"-I{CSRC}", str(kernel_c), "-o", str(ub_bin),
    ])
    run([str(ub_bin)])
    print("[PASS] zc_turbo_kernel.zc selftest under UBSan -Wpedantic -Werror")

    # 3. Also run benchmark binary (mode 2) under UBSan (with reduced safety check via self-test already covered + full bench run)
    ub_bench = build_dir / "bench_zc_ubsan"
    run([
        cc, "-std=c11", "-O1", "-g",
        "-fsanitize=undefined", "-fno-sanitize-recover=all",
        "-Wall", "-Wextra", "-Werror", "-Wpedantic",
        "-DBENCH_MODE=2", '-DBENCH_LABEL="zc_ubsan"',
        f"-I{CSRC}", f"-I{kernel_c.parent}",
        str(PROJ / "bench_vs_cachyos.c"), "-o", str(ub_bench),
    ])
    ub_out = run([str(ub_bench)], capture=True).stdout.strip()
    ub_row = json.loads(ub_out)
    assert ub_row["crc_123456789"] == "0xcbf43926"
    assert ub_row["crc_zcos2"] == "0xd1d9302b"
    print("[PASS] bench_vs_cachyos (ZC mode) under UBSan -Wpedantic -Werror")
    return {"freestanding": "PASS", "selftest_ubsan_pedantic": "PASS", "bench_ubsan_pedantic": "PASS"}


def _detect_pcore_pin() -> tuple[int | None, list[str]]:
    taskset = shutil.which("taskset")
    if not taskset:
        return None, []
    best_cpu: int | None = None
    best_freq = -1
    cpu_dir = Path("/sys/devices/system/cpu")
    if cpu_dir.is_dir():
        for entry in sorted(cpu_dir.glob("cpu[0-9]*")):
            freq_file = entry / "cpufreq" / "cpuinfo_max_freq"
            if not freq_file.is_file():
                continue
            try:
                freq = int(freq_file.read_text(encoding="utf-8").strip())
                cpu_id = int(entry.name[3:])
            except ValueError:
                continue
            if freq > best_freq or (freq == best_freq and (best_cpu is None or cpu_id < best_cpu)):
                best_freq = freq
                best_cpu = cpu_id
    if best_cpu is None:
        return None, []
    return best_cpu, [taskset, "-c", str(best_cpu)]


def build_and_run_benchmarks(kernel_c: Path, cc: str, build_dir: Path = BUILD) -> dict[str, object]:
    configs = [
        ("stock_o2", 0, ["-std=c11", "-O2", "-Wall", "-Wextra", "-Werror"]),
        ("cachyos_o3_native_lto", 1, ["-std=c11", "-O3", "-march=native", "-flto", "-funroll-loops", "-Wall", "-Wextra", "-Werror"]),
        ("zc_turbo_o3", 2, ["-std=c11", "-O3", "-Wall", "-Wextra", "-Werror"]),
        ("zc_turbo_o3_native_lto", 2, ["-std=c11", "-O3", "-march=native", "-flto", "-Wall", "-Wextra", "-Werror"]),
    ]
    pinned_cpu, pin_prefix = _detect_pcore_pin()
    rows: list[dict[str, object]] = []
    for label, mode, flags in configs:
        out_bin = build_dir / f"bench_{label}"
        cmd = [
            cc, *flags,
            f"-DBENCH_MODE={mode}", f'-DBENCH_LABEL="{label}"',
            f"-I{CSRC}", f"-I{kernel_c.parent}",
            str(PROJ / "bench_vs_cachyos.c"), "-o", str(out_bin),
        ]
        run(cmd)
        proc = run([*pin_prefix, str(out_bin)], capture=True)
        for line in proc.stdout.strip().splitlines():
            rows.append(json.loads(line))

    # Strict bit-exact parity across ALL 5 emitted result rows
    chk_keys = ["crc_123456789", "crc_zcos2", "sched_chk", "slab_chk", "crc64k_chk", "tel4k_chk", "ipc_chk", "swarm_chk"]
    ref = rows[0]
    for row in rows[1:]:
        for k in chk_keys:
            if row[k] != ref[k]:
                raise SystemExit(f"PARITY MISMATCH on {k}: {ref['label']}={ref[k]} vs {row['label']}={row[k]}")
    print(f"[PASS] Bit-exact parity across {len(rows)}/5 benchmark rows ({', '.join(chk_keys)})")

    by_label = {r["label"]: r for r in rows}
    stock = by_label["stock_o2"]
    cachy_base = by_label["cachyos_o3_native_lto"]
    cachy_par = by_label["cachyos_o3_algo_parity"]
    zc_o3 = by_label["zc_turbo_o3"]
    zc_lto = by_label["zc_turbo_o3_native_lto"]

    speedups = {}
    for metric in ["sched_ns_op", "slab_ns_op", "crc64k_ns_op", "tel4k_ns_op", "ipc_ns_op", "swarm_ns_op"]:
        speedups[metric] = {
            "zc_o3_vs_stock_o2": round(stock[metric] / zc_o3[metric], 2),
            "zc_lto_vs_stock_o2": round(stock[metric] / zc_lto[metric], 2),
            "zc_lto_vs_cachyos_baseline": round(cachy_base[metric] / zc_lto[metric], 2),
            "zc_lto_vs_cachyos_algo_parity": round(cachy_par[metric] / zc_lto[metric], 2),
        }

    cc_ver = run([cc, "--version"], capture=True).stdout.splitlines()[0]
    report = {
        "host": {
            "platform": platform.platform(),
            "machine": platform.machine(),
            "page_size_bytes": os.sysconf("SC_PAGESIZE") if hasattr(os, "sysconf") else None,
            "compiler": cc_ver,
            "cpu_count": os.cpu_count(),
            "pinned_cpu": pinned_cpu,
        },
        "workloads": {
            "sched": "200,000 enqueue/pick/account ops (64-prio bitmap + nice -20..+19 vruntime)",
            "slab": "200,000 alloc/write/read/free cycles + periodic stale UAF rejection checks",
            "crc64k": "64 KiB buffer (1 byte perturbed/iter anti-LICM) x 2,000 iters IEEE 0xEDB88320 CRC32",
            "tel4k": "4,096..4,127 affine steps mod 1,000,000,007 (varying alpha & steps anti-LICM) x 50,000 iters",
            "ipc": "20,000 16-step IPC transfers (locked ping-pong copy vs 1-way FNV-sealed capsule + crash escrow rollback)",
            "swarm": "4,000 x 32 disjoint active-pairs x 4 fused steps (locked queue vs contiguous pair array + myelination)",
        },
        "parity_checks": {k: ref[k] for k in chk_keys},
        "results": rows,
        "speedups": speedups,
        "honest_notes": [
            "Speedups vs stock_o2 and cachyos_o3_native_lto come primarily from ALGORITHMIC improvements: O(1) ctz64 bitmap + magic-div vs linear scan + div64, lock-free per-CPU generational slab vs atomic spinlock slab, Slice-by-8 vs byte-by-byte CRC32, O(log N) monoid exponentiation vs O(N) sequential loop, 1-way sealed capsule vs 16-hop locked ping-pong IPC, and lock-free active-pair myelination vs locked indirect pair queue.",
            "cachyos_o3_algo_parity implements the EXACT same turbo algorithms in hand-written C under -O3 -march=native -flto -funroll-loops (using __builtin_ctzll for sched) so ZC codegen overhead is measured honestly without strawmanning CachyOS flags.",
        ],
    }

    print("\n=== Honest Host Benchmark Table (median of 7 runs, ns/op, lower is better) ===")
    hdr = f"{'Implementation':<26} {'Sched':>8} {'Slab':>8} {'CRC32-64K':>11} {'Tel-4096':>10} {'IPC-16':>9} {'Swarm-32':>10}"
    print(hdr)
    print("-" * len(hdr))
    for r in rows:
        print(
            f"{r['label']:<26} "
            f"{r['sched_ns_op']:>8.2f} "
            f"{r['slab_ns_op']:>8.2f} "
            f"{r['crc64k_ns_op']:>11.2f} "
            f"{r['tel4k_ns_op']:>10.2f} "
            f"{r['ipc_ns_op']:>9.2f} "
            f"{r['swarm_ns_op']:>10.2f}"
        )
    print("-" * len(hdr))
    return report


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--emit-kernel", type=Path, help="Only check .zc modules and emit zc_turbo_kernel_gen.c to this path")
    ap.add_argument("--cc", default=shutil.which("gcc") or shutil.which("cc") or "gcc")
    ap.add_argument("--build-dir", type=Path, default=BUILD)
    ap.add_argument("--out-json", type=Path, default=PROJ / "bench_host_results.json")
    args = ap.parse_args()

    build_dir = args.build_dir.resolve()
    if args.emit_kernel:
        check_and_emit_kernel(args.emit_kernel.resolve(), build_dir=build_dir)
        return 0

    build_dir.mkdir(parents=True, exist_ok=True)
    kernel_c = build_dir / "zc_turbo_kernel_gen.c"
    check_and_emit_kernel(kernel_c, build_dir=build_dir)
    checks = verify_freestanding_and_ubsan(kernel_c, args.cc, build_dir=build_dir)
    report = build_and_run_benchmarks(kernel_c, args.cc, build_dir=build_dir)
    report["verification"] = checks

    out_json = args.out_json.resolve()
    out_json.parent.mkdir(parents=True, exist_ok=True)
    out_json.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(f"[PASS] Wrote {out_json}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
