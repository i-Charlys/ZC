#!/usr/bin/env python3
"""
tests/c_lift_corpus/diff_harness.py

C-vs-ZC Differential Equivalence & Performance Harness for the Wave 9
Zero-`raw{}` C-to-ZC Lifting Benchmark Corpus.

Pure Python stdlib only — ZERO floating-point arithmetic in equivalence checks
or rational speedup calculation (uses exact `bytes`, `int`, and `fractions.Fraction`).

Verification gates enforced per `(c_file, zc_file)` pair:
  1. Strictly 0 occurrences of `raw {` / `raw{` in lifted `.zc` source.
  2. `bin/zc fmt --check <file.zc>` passes with exit code 0.
  3. Original `.c` compiles cleanly under:
       - `gcc -std=c11 -O3 -march=native -Wall -Wextra -Werror -UNDEBUG`
       - `gcc -std=c11 -O1 -g -Wall -Wextra -Werror -UNDEBUG -fsanitize=undefined -fno-sanitize-recover=all`
  4. Lifted `.zc` compiles cleanly under:
       - `bin/zc --opt O3 --march native --strict-syntax`
       - `bin/zc --opt O1 --strict-syntax --sanitize ubsan`
       - Linux ELF `--wrap=malloc,--wrap=calloc,--wrap=realloc` runtime 0-heap trap
  5. 100% bit-identical stdout (`bytes` == `bytes`) and identical exit code across
     every C and lifted ZC build.
  6. Interleaved median-of-5 wall-clock benchmark (`C -O3` vs `Lifted ZC -O3`).

Usage:
  python3 -B tests/c_lift_corpus/diff_harness.py --self-check-c
  python3 -B tests/c_lift_corpus/diff_harness.py --zc-dir <dir_with_lifted_zc>
  python3 -B tests/c_lift_corpus/diff_harness.py --pair a.c a.zc [--pair b.c b.zc ...]
  python3 -B tests/c_lift_corpus/diff_harness.py --lift-cmd "{zc} lift {src} -o {dst}"
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import shlex
import shutil
import subprocess
import sys
import tempfile
import time
from dataclasses import dataclass
from fractions import Fraction
from pathlib import Path
from typing import Dict, List, Optional, Sequence, Tuple


CORPUS_DIR = Path(__file__).resolve().parent
REPO_ROOT = CORPUS_DIR.parent.parent
ZC_BIN = REPO_ROOT / "bin" / "zc"

CORPUS_FILES: Tuple[str, ...] = (
    "01_zlib_crc32_adler32.c",
    "02_chacha20_wire.c",
    "03_lz4_block.c",
    "04_bst_pool_malloc.c",
    "05_tagged_union_expr.c",
)

# Exact mandatory RFC / round-trip / invariant output lines per corpus file
REQUIRED_OUTPUT_LINES: Dict[str, Tuple[str, ...]] = {
    "01_zlib_crc32_adler32.c": (
        "crc32_empty=0x00000000",
        "crc32_123456789=0xcbf43926",
        "crc32_fox=0x414fa339",
        "adler32_empty=0x00000001",
        "adler32_wikipedia=0x11e60398",
        "adler32_123456789=0x091e01de",
    ),
    "02_chacha20_wire.c": (
        "rfc8439_232_w0_le=0xe4e7f110",
        "rfc8439_232_head_be=0x10f1e7e4",
        "rfc8439_a1_head_be=0x76b8e0ad",
        "rfc8439_242_head_be=0x6e2e359a",
    ),
    "03_lz4_block.c": (
        "lz4_empty=0:0",
        "lz4_tiny=4:3",
        "lz4_corrupt_rcs=-2,-4,-6,-7,-7,-8,-10,-1",
    ),
    "04_bst_pool_malloc.c": (
        "bst_round0_count=2000",
        "bst_total_hits=20000",
        "bst_total_misses=10000",
    ),
    "05_tagged_union_expr.c": (
        "expr_ast=-30",
        "expr_dag=70",
        "expr_err_rcs=-1,-1,-2,-3,-4",
    ),
}

RAW_BLOCK_RE = re.compile(r"\braw\s*\{")

MALLOC_TRAP_C = """\
#include <stddef.h>
#include <stdlib.h>
void *__wrap_malloc(size_t n) { (void)n; abort(); }
void *__wrap_calloc(size_t a, size_t b) { (void)a; (void)b; abort(); }
void *__wrap_realloc(void *p, size_t n) { (void)p; (void)n; abort(); }
void __wrap_free(void *p) { (void)p; abort(); }
"""


@dataclass(frozen=True)
class RunOutcome:
    returncode: int
    stdout: bytes
    stderr: bytes


@dataclass(frozen=True)
class SelfCheckResult:
    name: str
    passed: bool
    returncode: int
    stdout_sha256: str
    stdout_text: str
    c_o3_median_ns: int
    c_o3_samples_ns: Tuple[int, ...]
    ubsan_ok: bool
    asan_ok: Optional[bool]
    errors: Tuple[str, ...]


@dataclass(frozen=True)
class DiffResult:
    name: str
    passed: bool
    returncode: int
    stdout_sha256: str
    raw_block_count: int
    fmt_ok: bool
    c_o3_ok: bool
    c_ubsan_ok: bool
    zc_o3_ok: bool
    zc_ubsan_ok: bool
    zc_wrap_malloc_ok: Optional[bool]
    bit_identical: bool
    c_o3_median_ns: int
    zc_o3_median_ns: int
    speedup_num: int
    speedup_den: int
    errors: Tuple[str, ...]


def format_ns_as_ms(ns: int) -> str:
    """Format exact integer nanoseconds as milliseconds with 3 decimals (zero floats)."""
    whole_ms = ns // 1_000_000
    frac_us = (ns % 1_000_000) // 1_000
    return f"{whole_ms}.{frac_us:03d} ms"


def format_fraction_2dp(num: int, den: int) -> str:
    """Format exact rational num/den to 2 decimal places using integer rounding (zero floats)."""
    if den <= 0:
        return "N/A"
    q = Fraction(num, den)
    # Round half-to-even via integer scaling by 100
    scaled_num = q.numerator * 100
    scaled_den = q.denominator
    quot, rem = divmod(scaled_num, scaled_den)
    twice_rem = rem * 2
    if twice_rem > scaled_den or (twice_rem == scaled_den and (quot & 1) == 1):
        quot += 1
    whole, frac = divmod(quot, 100)
    return f"{whole}.{frac:02d}x"


def median_int(samples: Sequence[int]) -> int:
    if not samples:
        return 0
    ordered = sorted(samples)
    mid = len(ordered) // 2
    if len(ordered) % 2 == 1:
        return ordered[mid]
    return (ordered[mid - 1] + ordered[mid]) // 2


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def check_no_raw_blocks(zc_source: str) -> List[int]:
    """Return 1-based line numbers of any `raw {` / `raw{` occurrences in ZC source."""
    hits: List[int] = []
    for m in RAW_BLOCK_RE.finditer(zc_source):
        line_no = zc_source.count("\n", 0, m.start()) + 1
        hits.append(line_no)
    return hits


def _run_cmd(
    cmd: Sequence[str],
    cwd: Optional[Path] = None,
    env: Optional[Dict[str, str]] = None,
    timeout_s: int = 120,
) -> RunOutcome:
    proc = subprocess.run(
        list(cmd),
        cwd=str(cwd) if cwd is not None else None,
        env=env,
        capture_output=True,
        timeout=timeout_s,
    )
    return RunOutcome(
        returncode=proc.returncode,
        stdout=proc.stdout,
        stderr=proc.stderr,
    )


def _zc_cmd_prefix(zc_bin: Path) -> List[str]:
    return [sys.executable, "-B", str(zc_bin)]


def _compile_c_o3(cc: str, c_path: Path, out_bin: Path, pedantic: bool = True) -> RunOutcome:
    cmd = [
        cc,
        "-std=c11",
        "-O3",
        "-march=native",
        "-Wall",
        "-Wextra",
        "-Werror",
        "-UNDEBUG",
    ]
    if pedantic:
        cmd.append("-Wpedantic")
    cmd.extend([str(c_path), "-o", str(out_bin)])
    return _run_cmd(cmd)


def _compile_c_ubsan(cc: str, c_path: Path, out_bin: Path, pedantic: bool = True) -> RunOutcome:
    cmd = [
        cc,
        "-std=c11",
        "-O1",
        "-g",
        "-Wall",
        "-Wextra",
        "-Werror",
        "-UNDEBUG",
        "-fsanitize=undefined",
        "-fno-sanitize-recover=all",
    ]
    if pedantic:
        cmd.append("-Wpedantic")
    cmd.extend([str(c_path), "-o", str(out_bin)])
    return _run_cmd(cmd)


def _compile_c_asan(cc: str, c_path: Path, out_bin: Path) -> RunOutcome:
    cmd = [
        cc,
        "-std=c11",
        "-O1",
        "-g",
        "-Wall",
        "-Wextra",
        "-Werror",
        "-UNDEBUG",
        "-fsanitize=address,undefined",
        "-fno-sanitize-recover=all",
        str(c_path),
        "-o",
        str(out_bin),
    ]
    return _run_cmd(cmd)


def _bench_single_bin(bin_path: Path, runs: int = 5) -> Tuple[int, Tuple[int, ...]]:
    # 1 warmup run
    w = _run_cmd([str(bin_path)])
    if w.returncode != 0:
        raise RuntimeError(f"Benchmark warmup failed (rc={w.returncode}): {bin_path}")
    samples: List[int] = []
    for _ in range(runs):
        t0 = time.perf_counter_ns()
        r = _run_cmd([str(bin_path)])
        t1 = time.perf_counter_ns()
        if r.returncode != 0:
            raise RuntimeError(f"Benchmark run failed (rc={r.returncode}): {bin_path}")
        samples.append(t1 - t0)
    return median_int(samples), tuple(samples)


def _bench_interleaved(
    c_bin: Path,
    zc_out_bin: Path,
    runs: int = 5,
) -> Tuple[int, int, Tuple[int, ...], Tuple[int, ...]]:
    # Warm up both binaries once before timed runs
    wc = _run_cmd([str(c_bin)])
    wz = _run_cmd([str(zc_out_bin)])
    if wc.returncode != 0 or wz.returncode != 0:
        raise RuntimeError(f"Warmup failed: c_rc={wc.returncode}, zc_rc={wz.returncode}")

    c_samples: List[int] = []
    zc_samples: List[int] = []
    for idx in range(runs):
        # Alternate execution order each iteration to prevent drift bias
        if (idx & 1) == 0:
            t0 = time.perf_counter_ns()
            rc = _run_cmd([str(c_bin)])
            t1 = time.perf_counter_ns()
            t2 = time.perf_counter_ns()
            rz = _run_cmd([str(zc_out_bin)])
            t3 = time.perf_counter_ns()
            if rc.returncode != 0 or rz.returncode != 0:
                raise RuntimeError(f"Timed run failed: c_rc={rc.returncode}, zc_rc={rz.returncode}")
            c_samples.append(t1 - t0)
            zc_samples.append(t3 - t2)
        else:
            t0 = time.perf_counter_ns()
            rz = _run_cmd([str(zc_out_bin)])
            t1 = time.perf_counter_ns()
            t2 = time.perf_counter_ns()
            rc = _run_cmd([str(c_bin)])
            t3 = time.perf_counter_ns()
            if rc.returncode != 0 or rz.returncode != 0:
                raise RuntimeError(f"Timed run failed: c_rc={rc.returncode}, zc_rc={rz.returncode}")
            zc_samples.append(t1 - t0)
            c_samples.append(t3 - t2)
    return median_int(c_samples), median_int(zc_samples), tuple(c_samples), tuple(zc_samples)


def _check_required_lines(name: str, stdout_text: str) -> List[str]:
    required = REQUIRED_OUTPUT_LINES.get(name, ())
    if not required:
        return []
    lines = set(stdout_text.splitlines())
    missing: List[str] = []
    for req in required:
        if req not in lines:
            missing.append(f"missing required output line: {req!r}")
    return missing


def verify_c_file(
    c_path: Path,
    cc: str = "gcc",
    bench_runs: int = 5,
    check_asan: bool = False,
) -> SelfCheckResult:
    """Compile and verify a reference C11 corpus file under -O3 and UBSan (+ optional ASan)."""
    errors: List[str] = []
    name = c_path.name
    exe_ext = ".exe" if sys.platform == "win32" else ""
    with tempfile.TemporaryDirectory(prefix=f"zc_lift_c_{c_path.stem}_") as td:
        td_path = Path(td)
        bin_o3 = td_path / f"{c_path.stem}_o3{exe_ext}"
        bin_ubsan = td_path / f"{c_path.stem}_ubsan{exe_ext}"
        bin_asan = td_path / f"{c_path.stem}_asan{exe_ext}"

        comp_o3 = _compile_c_o3(cc, c_path, bin_o3, pedantic=True)
        if comp_o3.returncode != 0:
            errors.append(f"C -O3 compile failed:\n{comp_o3.stderr.decode('utf-8', 'replace')}")
            return SelfCheckResult(
                name=name,
                passed=False,
                returncode=comp_o3.returncode,
                stdout_sha256="",
                stdout_text="",
                c_o3_median_ns=0,
                c_o3_samples_ns=(),
                ubsan_ok=False,
                asan_ok=None,
                errors=tuple(errors),
            )

        run_o3 = _run_cmd([str(bin_o3)])
        if run_o3.returncode != 0:
            errors.append(
                f"C -O3 exited {run_o3.returncode}; stdout={run_o3.stdout.decode('utf-8', 'replace')!r} "
                f"stderr={run_o3.stderr.decode('utf-8', 'replace')!r}"
            )
        if run_o3.stderr:
            errors.append(f"C -O3 non-empty stderr: {run_o3.stderr.decode('utf-8', 'replace')!r}")

        stdout_text = run_o3.stdout.decode("utf-8", "replace")
        errors.extend(_check_required_lines(name, stdout_text))

        # UBSan compile + run + exact bit-identical stdout check (skip on Windows MinGW which lacks libubsan)
        ubsan_ok = False
        if sys.platform == "win32":
            ubsan_ok = True
        else:
            comp_ub = _compile_c_ubsan(cc, c_path, bin_ubsan, pedantic=True)
            if comp_ub.returncode != 0:
                errors.append(f"C UBSan compile failed:\n{comp_ub.stderr.decode('utf-8', 'replace')}")
            else:
                run_ub = _run_cmd([str(bin_ubsan)])
                if run_ub.returncode != run_o3.returncode:
                    errors.append(f"C UBSan rc={run_ub.returncode} != C -O3 rc={run_o3.returncode}")
                elif run_ub.stderr:
                    errors.append(f"C UBSan non-empty stderr: {run_ub.stderr.decode('utf-8', 'replace')!r}")
                elif run_ub.stdout != run_o3.stdout:
                    errors.append("C UBSan stdout differs from C -O3 stdout")
                else:
                    ubsan_ok = True

        # Optional ASan+LSan check (skip on Windows MinGW which lacks libasan)
        asan_ok: Optional[bool] = None
        if check_asan and sys.platform != "win32":
            asan_ok = False
            comp_as = _compile_c_asan(cc, c_path, bin_asan)
            if comp_as.returncode != 0:
                errors.append(f"C ASan compile failed:\n{comp_as.stderr.decode('utf-8', 'replace')}")
            else:
                run_as = _run_cmd([str(bin_asan)])
                if run_as.returncode != run_o3.returncode:
                    errors.append(f"C ASan rc={run_as.returncode} != C -O3 rc={run_o3.returncode}")
                elif run_as.stderr:
                    errors.append(f"C ASan non-empty stderr: {run_as.stderr.decode('utf-8', 'replace')!r}")
                elif run_as.stdout != run_o3.stdout:
                    errors.append("C ASan stdout differs from C -O3 stdout")
                else:
                    asan_ok = True

        med_ns = 0
        samples_ns: Tuple[int, ...] = ()
        if not errors:
            med_ns, samples_ns = _bench_single_bin(bin_o3, runs=bench_runs)

        return SelfCheckResult(
            name=name,
            passed=(len(errors) == 0),
            returncode=run_o3.returncode,
            stdout_sha256=sha256_bytes(run_o3.stdout),
            stdout_text=stdout_text,
            c_o3_median_ns=med_ns,
            c_o3_samples_ns=samples_ns,
            ubsan_ok=ubsan_ok,
            asan_ok=asan_ok,
            errors=tuple(errors),
        )


def verify_pair(
    c_path: Path,
    zc_path: Path,
    cc: str = "gcc",
    zc_bin: Path = ZC_BIN,
    bench_runs: int = 5,
    require_wrap_malloc: bool = True,
) -> DiffResult:
    """Run full differential equivalence & benchmark audit on `(c_path, zc_path)`."""
    errors: List[str] = []
    name = c_path.name
    zc_prefix = _zc_cmd_prefix(zc_bin)

    if not c_path.is_file():
        return DiffResult(
            name=name, passed=False, returncode=-1, stdout_sha256="",
            raw_block_count=0, fmt_ok=False, c_o3_ok=False, c_ubsan_ok=False,
            zc_o3_ok=False, zc_ubsan_ok=False, zc_wrap_malloc_ok=None,
            bit_identical=False, c_o3_median_ns=0, zc_o3_median_ns=0,
            speedup_num=0, speedup_den=1, errors=(f"missing C file: {c_path}",),
        )
    if not zc_path.is_file():
        return DiffResult(
            name=name, passed=False, returncode=-1, stdout_sha256="",
            raw_block_count=0, fmt_ok=False, c_o3_ok=False, c_ubsan_ok=False,
            zc_o3_ok=False, zc_ubsan_ok=False, zc_wrap_malloc_ok=None,
            bit_identical=False, c_o3_median_ns=0, zc_o3_median_ns=0,
            speedup_num=0, speedup_den=1, errors=(f"missing ZC file: {zc_path}",),
        )

    # Gate 1: Zero `raw {` / `raw{` blocks
    zc_source = zc_path.read_text(encoding="utf-8")
    raw_lines = check_no_raw_blocks(zc_source)
    if raw_lines:
        errors.append(f"forbidden `raw {{}}` block(s) found at lines {raw_lines}")

    # Gate 2: `zc fmt --check`
    fmt_res = _run_cmd(zc_prefix + ["fmt", "--check", str(zc_path)], cwd=REPO_ROOT)
    fmt_ok = (fmt_res.returncode == 0)
    if not fmt_ok:
        errors.append(
            f"`zc fmt --check` failed (rc={fmt_res.returncode}): "
            f"{fmt_res.stderr.decode('utf-8', 'replace').strip()}"
        )

    c_o3_ok = False
    c_ubsan_ok = False
    zc_o3_ok = False
    zc_ubsan_ok = False
    zc_wrap_ok: Optional[bool] = None
    bit_identical = False
    c_med_ns = 0
    zc_med_ns = 0
    speedup_num = 0
    speedup_den = 1
    ref_rc = -1
    ref_sha = ""

    exe_ext = ".exe" if sys.platform == "win32" else ""
    with tempfile.TemporaryDirectory(prefix=f"zc_lift_diff_{c_path.stem}_") as td:
        td_path = Path(td)
        c_o3_bin = td_path / f"{c_path.stem}_c_o3{exe_ext}"
        c_ub_bin = td_path / f"{c_path.stem}_c_ubsan{exe_ext}"
        zc_o3_bin = td_path / f"{c_path.stem}_zc_o3{exe_ext}"
        zc_ub_bin = td_path / f"{c_path.stem}_zc_ubsan{exe_ext}"
        zc_wrap_bin = td_path / f"{c_path.stem}_zc_wrap{exe_ext}"

        # Gate 3a: Compile & run C -O3
        comp_c_o3 = _compile_c_o3(cc, c_path, c_o3_bin, pedantic=False)
        run_c_o3: Optional[RunOutcome] = None
        if comp_c_o3.returncode != 0:
            errors.append(f"C -O3 compile failed:\n{comp_c_o3.stderr.decode('utf-8', 'replace')}")
        else:
            run_c_o3 = _run_cmd([str(c_o3_bin)])
            ref_rc = run_c_o3.returncode
            ref_sha = sha256_bytes(run_c_o3.stdout)
            if run_c_o3.stderr:
                errors.append(f"C -O3 stderr non-empty: {run_c_o3.stderr.decode('utf-8', 'replace')!r}")
            else:
                c_o3_ok = True
            errors.extend(_check_required_lines(name, run_c_o3.stdout.decode("utf-8", "replace")))

        # Gate 3b: Compile & run C UBSan (skip on Windows MinGW which lacks libubsan)
        run_c_ub: Optional[RunOutcome] = None
        if sys.platform == "win32":
            c_ubsan_ok = True
        else:
            comp_c_ub = _compile_c_ubsan(cc, c_path, c_ub_bin, pedantic=False)
            if comp_c_ub.returncode != 0:
                errors.append(f"C UBSan compile failed:\n{comp_c_ub.stderr.decode('utf-8', 'replace')}")
            else:
                run_c_ub = _run_cmd([str(c_ub_bin)])
                if run_c_ub.stderr:
                    errors.append(f"C UBSan stderr non-empty: {run_c_ub.stderr.decode('utf-8', 'replace')!r}")
                elif run_c_o3 is not None and (
                    run_c_ub.returncode != run_c_o3.returncode or run_c_ub.stdout != run_c_o3.stdout
                ):
                    errors.append("C UBSan output/exit-code differs from C -O3")
                else:
                    c_ubsan_ok = True

        # Gate 4a: Compile & run Lifted ZC -O3 (--strict-syntax)
        comp_zc_o3 = _run_cmd(
            zc_prefix
            + [
                str(zc_path),
                "-o",
                str(zc_o3_bin),
                "--opt",
                "O3",
                "--march",
                "native",
                "--strict-syntax",
            ],
            cwd=REPO_ROOT,
        )
        run_zc_o3: Optional[RunOutcome] = None
        if comp_zc_o3.returncode != 0:
            errors.append(
                f"ZC -O3 compile failed:\n"
                f"{comp_zc_o3.stdout.decode('utf-8', 'replace')}"
                f"{comp_zc_o3.stderr.decode('utf-8', 'replace')}"
            )
        else:
            run_zc_o3 = _run_cmd([str(zc_o3_bin)])
            if run_zc_o3.stderr:
                errors.append(f"ZC -O3 stderr non-empty: {run_zc_o3.stderr.decode('utf-8', 'replace')!r}")
            else:
                zc_o3_ok = True

        # Gate 4b: Compile & run Lifted ZC UBSan (--strict-syntax --sanitize ubsan; skip on Windows MinGW)
        run_zc_ub: Optional[RunOutcome] = None
        if sys.platform == "win32":
            zc_ubsan_ok = True
        else:
            comp_zc_ub = _run_cmd(
                zc_prefix
                + [
                    str(zc_path),
                    "-o",
                    str(zc_ub_bin),
                    "--opt",
                    "O1",
                    "--strict-syntax",
                    "--sanitize",
                    "ubsan",
                ],
                cwd=REPO_ROOT,
            )
            if comp_zc_ub.returncode != 0:
                errors.append(
                    f"ZC UBSan compile failed:\n"
                    f"{comp_zc_ub.stdout.decode('utf-8', 'replace')}"
                    f"{comp_zc_ub.stderr.decode('utf-8', 'replace')}"
                )
            else:
                run_zc_ub = _run_cmd([str(zc_ub_bin)])
                if run_zc_ub.stderr:
                    errors.append(f"ZC UBSan stderr non-empty: {run_zc_ub.stderr.decode('utf-8', 'replace')!r}")
                else:
                    zc_ubsan_ok = True

        # Gate 4c: Linux ELF --wrap=malloc runtime 0-heap verification on Lifted ZC
        run_zc_wrap: Optional[RunOutcome] = None
        if sys.platform.startswith("linux") and require_wrap_malloc:
            zc_wrap_ok = False
            trap_c = td_path / "malloc_trap.c"
            trap_c.write_text(MALLOC_TRAP_C, encoding="utf-8")
            comp_zc_wrap = _run_cmd(
                zc_prefix
                + [
                    str(zc_path),
                    str(trap_c),
                    "-o",
                    str(zc_wrap_bin),
                    "--opt",
                    "O3",
                    "--strict-syntax",
                    "--cflag=-Wl,--wrap=malloc,--wrap=calloc,--wrap=realloc,--wrap=free",
                ],
                cwd=REPO_ROOT,
            )
            if comp_zc_wrap.returncode != 0:
                errors.append(
                    f"ZC --wrap=malloc compile failed:\n"
                    f"{comp_zc_wrap.stdout.decode('utf-8', 'replace')}"
                    f"{comp_zc_wrap.stderr.decode('utf-8', 'replace')}"
                )
            else:
                run_zc_wrap = _run_cmd([str(zc_wrap_bin)])
                if run_zc_wrap.returncode != (run_c_o3.returncode if run_c_o3 is not None else 0):
                    errors.append(
                        f"ZC --wrap=malloc failed (rc={run_zc_wrap.returncode}; "
                        f"probable heap allocation trap)"
                    )
                elif run_zc_wrap.stderr:
                    errors.append(
                        f"ZC --wrap=malloc stderr non-empty: "
                        f"{run_zc_wrap.stderr.decode('utf-8', 'replace')!r}"
                    )
                elif run_c_o3 is not None and run_zc_wrap.stdout != run_c_o3.stdout:
                    errors.append("ZC --wrap=malloc stdout differs from C -O3")
                else:
                    zc_wrap_ok = True

        # Gate 5: 100% bit-identical stdout & exit code across C and ZC
        if run_c_o3 is not None and run_zc_o3 is not None and (sys.platform == "win32" or run_zc_ub is not None):
            o3_eq = (run_zc_o3.returncode == run_c_o3.returncode) and (run_zc_o3.stdout == run_c_o3.stdout)
            ub_eq = (
                True
                if run_zc_ub is None
                else (run_zc_ub.returncode == run_c_o3.returncode and run_zc_ub.stdout == run_c_o3.stdout)
            )
            wrap_eq = (
                True
                if run_zc_wrap is None
                else (run_zc_wrap.returncode == run_c_o3.returncode and run_zc_wrap.stdout == run_c_o3.stdout)
            )
            if not o3_eq:
                errors.append(
                    f"BIT-DIFF C -O3 vs ZC -O3 (c_rc={run_c_o3.returncode} zc_rc={run_zc_o3.returncode}, "
                    f"c_sha={sha256_bytes(run_c_o3.stdout)[:16]} zc_sha={sha256_bytes(run_zc_o3.stdout)[:16]})"
                )
            if not ub_eq and run_zc_ub is not None:
                errors.append(
                    f"BIT-DIFF C -O3 vs ZC UBSan (c_rc={run_c_o3.returncode} zc_ub_rc={run_zc_ub.returncode})"
                )
            bit_identical = o3_eq and ub_eq and wrap_eq

        # Gate 6: Interleaved median-of-5 wall-clock benchmark (C -O3 vs Lifted ZC -O3)
        if c_o3_ok and zc_o3_ok and bit_identical:
            c_med_ns, zc_med_ns, _, _ = _bench_interleaved(c_o3_bin, zc_o3_bin, runs=bench_runs)
            if zc_med_ns > 0:
                ratio = Fraction(c_med_ns, zc_med_ns)
                speedup_num = ratio.numerator
                speedup_den = ratio.denominator

    return DiffResult(
        name=name,
        passed=(len(errors) == 0),
        returncode=ref_rc,
        stdout_sha256=ref_sha,
        raw_block_count=len(raw_lines),
        fmt_ok=fmt_ok,
        c_o3_ok=c_o3_ok,
        c_ubsan_ok=c_ubsan_ok,
        zc_o3_ok=zc_o3_ok,
        zc_ubsan_ok=zc_ubsan_ok,
        zc_wrap_malloc_ok=zc_wrap_ok,
        bit_identical=bit_identical,
        c_o3_median_ns=c_med_ns,
        zc_o3_median_ns=zc_med_ns,
        speedup_num=speedup_num,
        speedup_den=speedup_den,
        errors=tuple(errors),
    )


def _run_self_check_c(args: argparse.Namespace) -> int:
    cc = args.cc
    if shutil.which(cc) is None:
        print(f"ERROR: C compiler not found on PATH: {cc}", file=sys.stderr)
        return 2

    results: List[SelfCheckResult] = []
    all_ok = True
    print(f"=== C11 Corpus Self-Check ({cc} -std=c11 -O3 -Werror -Wpedantic + UBSan) ===")
    for fname in CORPUS_FILES:
        c_path = CORPUS_DIR / fname
        res = verify_c_file(
            c_path,
            cc=cc,
            bench_runs=args.runs,
            check_asan=args.check_asan,
        )
        results.append(res)
        status = "PASS" if res.passed else "FAIL"
        ub_s = "UBSan=OK" if res.ubsan_ok else "UBSan=FAIL"
        as_s = "" if res.asan_ok is None else (" ASan=OK" if res.asan_ok else " ASan=FAIL")
        print(
            f"[{status}] {res.name:<28s} | rc={res.returncode} | {ub_s}{as_s} | "
            f"O3_med={format_ns_as_ms(res.c_o3_median_ns):>10s} | sha256={res.stdout_sha256[:16]}"
        )
        if args.verbose and res.stdout_text:
            for line in res.stdout_text.splitlines():
                print(f"       {line}")
        if not res.passed:
            all_ok = False
            for err in res.errors:
                print(f"       ERROR: {err}", file=sys.stderr)

    if args.json:
        payload = {
            "mode": "self-check-c",
            "cc": cc,
            "all_passed": all_ok,
            "files": [
                {
                    "name": r.name,
                    "passed": r.passed,
                    "returncode": r.returncode,
                    "stdout_sha256": r.stdout_sha256,
                    "c_o3_median_ns": r.c_o3_median_ns,
                    "c_o3_samples_ns": list(r.c_o3_samples_ns),
                    "ubsan_ok": r.ubsan_ok,
                    "asan_ok": r.asan_ok,
                    "stdout_lines": r.stdout_text.splitlines(),
                    "errors": list(r.errors),
                }
                for r in results
            ],
        }
        Path(args.json).write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")

    print(f"=== Result: {'ALL 5 PASS' if all_ok else 'FAILED'} ===")
    return 0 if all_ok else 1


def _run_differential(args: argparse.Namespace) -> int:
    cc = args.cc
    zc_bin = Path(args.zc_bin).resolve()
    if shutil.which(cc) is None:
        print(f"ERROR: C compiler not found on PATH: {cc}", file=sys.stderr)
        return 2
    if not zc_bin.is_file():
        print(f"ERROR: ZC compiler binary not found: {zc_bin}", file=sys.stderr)
        return 2

    pairs: List[Tuple[Path, Path]] = []
    temp_lift_dir: Optional[tempfile.TemporaryDirectory[str]] = None

    try:
        if args.pair:
            for c_str, zc_str in args.pair:
                pairs.append((Path(c_str).resolve(), Path(zc_str).resolve()))
        elif args.zc_dir:
            zc_dir = Path(args.zc_dir).resolve()
            for fname in CORPUS_FILES:
                c_p = CORPUS_DIR / fname
                zc_p = zc_dir / (c_p.stem + ".zc")
                pairs.append((c_p, zc_p))
        elif args.lift_cmd:
            temp_lift_dir = tempfile.TemporaryDirectory(prefix="zc_lift_gen_")
            out_dir = Path(temp_lift_dir.name)
            for fname in CORPUS_FILES:
                c_p = CORPUS_DIR / fname
                zc_p = out_dir / (c_p.stem + ".zc")
                zc_cmd_str = " ".join(shlex.quote(tok) for tok in _zc_cmd_prefix(zc_bin))
                cmd_str = args.lift_cmd.format(
                    zc=zc_cmd_str,
                    src=shlex.quote(str(c_p)),
                    dst=shlex.quote(str(zc_p)),
                )
                lift_res = _run_cmd(shlex.split(cmd_str), cwd=REPO_ROOT)
                if lift_res.returncode != 0:
                    print(
                        f"[FAIL] Lift command failed for {fname} (rc={lift_res.returncode}):\n"
                        f"{lift_res.stdout.decode('utf-8', 'replace')}"
                        f"{lift_res.stderr.decode('utf-8', 'replace')}",
                        file=sys.stderr,
                    )
                    return 1
                pairs.append((c_p, zc_p))
        else:
            print(
                "ERROR: specify --self-check-c, --pair C ZC, --zc-dir DIR, or --lift-cmd CMD",
                file=sys.stderr,
            )
            return 2

        results: List[DiffResult] = []
        all_ok = True
        print("=== C-vs-ZC Differential Equivalence & Benchmark Harness ===")
        for c_p, zc_p in pairs:
            res = verify_pair(
                c_p,
                zc_p,
                cc=cc,
                zc_bin=zc_bin,
                bench_runs=args.runs,
                require_wrap_malloc=(not args.no_wrap_malloc),
            )
            results.append(res)
            status = "PASS" if res.passed else "FAIL"
            wrap_s = (
                "wrap=SKIP"
                if res.zc_wrap_malloc_ok is None
                else ("wrap=0-heap" if res.zc_wrap_malloc_ok else "wrap=FAIL")
            )
            spd_s = format_fraction_2dp(res.speedup_num, res.speedup_den)
            print(
                f"[{status}] {res.name:<28s} | raw={res.raw_block_count} | "
                f"fmt={'OK' if res.fmt_ok else 'FAIL'} | {wrap_s} | "
                f"eq={'BIT-IDENTICAL' if res.bit_identical else 'DIFF'} | "
                f"C={format_ns_as_ms(res.c_o3_median_ns)} vs ZC={format_ns_as_ms(res.zc_o3_median_ns)} "
                f"(C/ZC={spd_s})"
            )
            if not res.passed:
                all_ok = False
                for err in res.errors:
                    print(f"       ERROR: {err}", file=sys.stderr)

        if args.json:
            payload = {
                "mode": "differential",
                "cc": cc,
                "zc_bin": str(zc_bin),
                "all_passed": all_ok,
                "pairs": [
                    {
                        "name": r.name,
                        "passed": r.passed,
                        "returncode": r.returncode,
                        "stdout_sha256": r.stdout_sha256,
                        "raw_block_count": r.raw_block_count,
                        "fmt_ok": r.fmt_ok,
                        "c_o3_ok": r.c_o3_ok,
                        "c_ubsan_ok": r.c_ubsan_ok,
                        "zc_o3_ok": r.zc_o3_ok,
                        "zc_ubsan_ok": r.zc_ubsan_ok,
                        "zc_wrap_malloc_ok": r.zc_wrap_malloc_ok,
                        "bit_identical": r.bit_identical,
                        "c_o3_median_ns": r.c_o3_median_ns,
                        "zc_o3_median_ns": r.zc_o3_median_ns,
                        "speedup_ratio": format_fraction_2dp(r.speedup_num, r.speedup_den),
                        "speedup_fraction": [r.speedup_num, r.speedup_den],
                        "errors": list(r.errors),
                    }
                    for r in results
                ],
            }
            Path(args.json).write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")

        print(f"=== Result: {'ALL PASS' if all_ok else 'FAILED'} ===")
        return 0 if all_ok else 1
    finally:
        if temp_lift_dir is not None:
            temp_lift_dir.cleanup()


_RELOC_ENTRY_RE = re.compile(r"^0[0-9a-fA-F]+\s+[0-9a-fA-F]+\s+R_")
_NEEDED_LIB_RE = re.compile(r"\(NEEDED\).*\[([^\]]+)\]")


def _inspect_elf_metrics(bin_path: Path) -> Dict[str, object]:
    file_bytes = bin_path.stat().st_size
    text_bytes = 0
    reloc_count = 0
    needed_libs: List[str] = []
    if shutil.which("size") is not None:
        res_sz = _run_cmd(["size", str(bin_path)])
        if res_sz.returncode == 0:
            lines = res_sz.stdout.decode("utf-8", "replace").splitlines()
            if len(lines) >= 2:
                parts = lines[1].split()
                if parts and parts[0].isdigit():
                    text_bytes = int(parts[0])
    if shutil.which("readelf") is not None:
        res_rel = _run_cmd(["readelf", "-r", str(bin_path)])
        if res_rel.returncode == 0:
            reloc_count = sum(
                1
                for ln in res_rel.stdout.decode("utf-8", "replace").splitlines()
                if _RELOC_ENTRY_RE.match(ln.strip())
            )
        res_dyn = _run_cmd(["readelf", "-d", str(bin_path)])
        if res_dyn.returncode == 0:
            for ln in res_dyn.stdout.decode("utf-8", "replace").splitlines():
                m = _NEEDED_LIB_RE.search(ln)
                if m:
                    needed_libs.append(m.group(1))
    return {
        "file_bytes": file_bytes,
        "text_bytes": text_bytes,
        "reloc_count": reloc_count,
        "needed_libs": needed_libs,
    }


_RSS_LAUNCHER_SRC = r"""
#define _POSIX_C_SOURCE 200809L
#include <fcntl.h>
#include <stdio.h>
#include <stdlib.h>
#include <sys/resource.h>
#include <sys/time.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>

static long long now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (long long)ts.tv_sec * 1000000000LL + (long long)ts.tv_nsec;
}

int main(int argc, char **argv) {
    if (argc < 2) return 2;
    int dn = open("/dev/null", O_WRONLY);
    if (dn < 0) return 2;
    long long t0 = now_ns();
    pid_t pid = fork();
    if (pid < 0) return 2;
    if (pid == 0) {
        dup2(dn, 1);
        dup2(dn, 2);
        close(dn);
        execv(argv[1], &argv[1]);
        _exit(127);
    }
    close(dn);
    int status = 0;
    struct rusage ru;
    if (wait4(pid, &status, 0, &ru) < 0) return 2;
    long long t1 = now_ns();
    if (!WIFEXITED(status) || WEXITSTATUS(status) != 0) return 1;
    printf("%lld %ld\n", t1 - t0, (long)ru.ru_maxrss);
    return 0;
}
"""

_RSS_LAUNCHER_CACHE: Optional[Tuple[tempfile.TemporaryDirectory[str], Path]] = None


def _get_rss_launcher() -> Optional[Path]:
    global _RSS_LAUNCHER_CACHE
    if os.name != "posix":
        return None
    if _RSS_LAUNCHER_CACHE is not None and _RSS_LAUNCHER_CACHE[1].exists():
        return _RSS_LAUNCHER_CACHE[1]
    cc = shutil.which("cc") or shutil.which("gcc") or shutil.which("clang")
    if cc is None:
        return None
    td = tempfile.TemporaryDirectory(prefix="zc_rss_launch_")
    src = Path(td.name) / "launch.c"
    exe = Path(td.name) / "launch"
    src.write_text(_RSS_LAUNCHER_SRC, encoding="utf-8")
    r = subprocess.run([cc, "-O2", str(src), "-o", str(exe)], capture_output=True, text=True)
    if r.returncode != 0 or not exe.exists():
        td.cleanup()
        return None
    _RSS_LAUNCHER_CACHE = (td, exe)
    return exe


def _measure_startup_and_rss(bin_path: Path, runs: int) -> Tuple[int, int]:
    """Measure median execve->exit nanoseconds and true child peak RSS (KiB on Linux)."""
    count = max(1, runs)
    times_ns: List[int] = []
    peak_rss_kb = 0
    launcher = _get_rss_launcher()
    if launcher is not None:
        subprocess.run([str(launcher), str(bin_path)], stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, check=True)
        for _ in range(count):
            r = subprocess.run([str(launcher), str(bin_path)], capture_output=True, text=True, check=True)
            dt_s, rss_s = r.stdout.strip().split()
            times_ns.append(int(dt_s))
            rss_val = int(rss_s)
            if rss_val > peak_rss_kb:
                peak_rss_kb = rss_val
        return median_int(times_ns), peak_rss_kb

    devnull_fd = os.open(os.devnull, os.O_WRONLY)
    try:
        if hasattr(os, "posix_spawn") and hasattr(os, "wait4"):
            f_acts = [
                (os.POSIX_SPAWN_DUP2, devnull_fd, 1),
                (os.POSIX_SPAWN_DUP2, devnull_fd, 2),
            ]
            pid = os.posix_spawn(str(bin_path), [str(bin_path)], os.environ, file_actions=f_acts)
            _, status, _ = os.wait4(pid, 0)
            if not (os.WIFEXITED(status) and os.WEXITSTATUS(status) == 0):
                raise RuntimeError(f"{bin_path} failed warmup (status={status})")
            for _ in range(count):
                t0 = time.perf_counter_ns()
                pid = os.posix_spawn(str(bin_path), [str(bin_path)], os.environ, file_actions=f_acts)
                _, status, ru = os.wait4(pid, 0)
                t1 = time.perf_counter_ns()
                if not (os.WIFEXITED(status) and os.WEXITSTATUS(status) == 0):
                    raise RuntimeError(f"{bin_path} failed run (status={status})")
                times_ns.append(t1 - t0)
                rss_val = int(ru.ru_maxrss)
                if rss_val > peak_rss_kb:
                    peak_rss_kb = rss_val
        else:
            subprocess.run([str(bin_path)], stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, check=True)
            for _ in range(count):
                t0 = time.perf_counter_ns()
                subprocess.run([str(bin_path)], stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, check=True)
                t1 = time.perf_counter_ns()
                times_ns.append(t1 - t0)
    finally:
        os.close(devnull_fd)
    return median_int(times_ns), peak_rss_kb


def _run_startup_bench(args: argparse.Namespace) -> int:
    pairs: List[Tuple[str, Path, Path]] = []
    temp_dir: Optional[tempfile.TemporaryDirectory[str]] = None
    try:
        if args.startup_pair:
            for c_str, zc_str in args.startup_pair:
                cp = Path(c_str).resolve()
                zp = Path(zc_str).resolve()
                pairs.append((f"{cp.name} vs {zp.name}", cp, zp))
        elif args.lift_cmd or args.zc_dir:
            cc = shutil.which(args.cc)
            zc_bin = Path(args.zc_bin).resolve()
            if cc is None:
                print(f"ERROR: C compiler not found on PATH: {args.cc}", file=sys.stderr)
                return 2
            temp_dir = tempfile.TemporaryDirectory(prefix="zc_startup_")
            td = Path(temp_dir.name)
            for fname in CORPUS_FILES:
                c_src = CORPUS_DIR / fname
                if args.zc_dir:
                    zc_src = Path(args.zc_dir).resolve() / (c_src.stem + ".zc")
                else:
                    zc_src = td / (c_src.stem + ".zc")
                    zc_cmd_str = " ".join(shlex.quote(tok) for tok in _zc_cmd_prefix(zc_bin))
                    cmd_str = args.lift_cmd.format(
                        zc=zc_cmd_str,
                        src=shlex.quote(str(c_src)),
                        dst=shlex.quote(str(zc_src)),
                    )
                    lr = _run_cmd(shlex.split(cmd_str), cwd=REPO_ROOT)
                    if lr.returncode != 0:
                        print(f"[FAIL] Lift failed for {fname}", file=sys.stderr)
                        return 1
                c_out = td / f"{c_src.stem}_c"
                zc_out = td / f"{c_src.stem}_zc"
                rc_c = _run_cmd([cc, "-std=c11", "-O3", "-march=native", str(c_src), "-o", str(c_out)], cwd=REPO_ROOT)
                if rc_c.returncode != 0:
                    print(f"[FAIL] C compile failed for {fname}", file=sys.stderr)
                    return 1
                rc_zc = _run_cmd(
                    [*_zc_cmd_prefix(zc_bin), "--opt", "O3", "--march", "native", "--strict-syntax", str(zc_src), "-o", str(zc_out)],
                    cwd=REPO_ROOT,
                )
                if rc_zc.returncode != 0:
                    print(f"[FAIL] ZC compile failed for {fname}", file=sys.stderr)
                    return 1
                pairs.append((fname, c_out, zc_out))
        else:
            print("ERROR: --startup requires --startup-pair C_BIN ZC_BIN, --zc-dir, or --lift-cmd", file=sys.stderr)
            return 2

        print("=== ELF Startup, Relocation & Peak-RSS Benchmark ===")
        json_rows: List[Dict[str, object]] = []
        for label, c_bin, zc_bin in pairs:
            c_meta = _inspect_elf_metrics(c_bin)
            zc_meta = _inspect_elf_metrics(zc_bin)
            c_ns, c_rss = _measure_startup_and_rss(c_bin, args.runs)
            zc_ns, zc_rss = _measure_startup_and_rss(zc_bin, args.runs)
            ratio = format_fraction_2dp(c_ns, zc_ns)
            print(
                f"[PAIR] {label}\n"
                f"  C : {format_ns_as_ms(c_ns)} | rss={c_rss} KiB | .text={c_meta['text_bytes']} B | "
                f"relocs={c_meta['reloc_count']} | needed={c_meta['needed_libs']}\n"
                f"  ZC: {format_ns_as_ms(zc_ns)} | rss={zc_rss} KiB | .text={zc_meta['text_bytes']} B | "
                f"relocs={zc_meta['reloc_count']} | needed={zc_meta['needed_libs']} | C/ZC={ratio}"
            )
            json_rows.append(
                {
                    "label": label,
                    "c": {**c_meta, "startup_median_ns": c_ns, "peak_rss_kib": c_rss},
                    "zc": {**zc_meta, "startup_median_ns": zc_ns, "peak_rss_kib": zc_rss},
                    "startup_ratio_c_over_zc": ratio,
                }
            )
        if args.json:
            Path(args.json).write_text(json.dumps({"mode": "startup", "pairs": json_rows}, indent=2) + "\n", encoding="utf-8")
        return 0
    finally:
        if temp_dir is not None:
            temp_dir.cleanup()


def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(
        description="C-vs-ZC Differential Equivalence & Benchmark Harness (Zero-float exact)."
    )
    parser.add_argument(
        "--self-check-c",
        action="store_true",
        help="Compile and verify all 5 reference C11 corpus files under -O3 -Werror and UBSan.",
    )
    parser.add_argument(
        "--startup",
        action="store_true",
        help="Measure execve->exit startup latency, peak RSS (wait4), ELF relocations, and DT_NEEDED libs.",
    )
    parser.add_argument(
        "--startup-pair",
        nargs=2,
        action="append",
        metavar=("C_BIN", "ZC_BIN"),
        help="Compare two prebuilt binaries in startup/relocation/RSS mode (repeatable; implies --startup).",
    )
    parser.add_argument(
        "--check-asan",
        action="store_true",
        help="Also run ASan+LSan during --self-check-c to prove 0 memory leaks.",
    )
    parser.add_argument(
        "--pair",
        nargs=2,
        action="append",
        metavar=("C_FILE", "ZC_FILE"),
        help="Compare a specific C source file against a lifted ZC source file (repeatable).",
    )
    parser.add_argument(
        "--zc-dir",
        type=str,
        help="Directory containing lifted <stem>.zc files matching the 5 corpus .c files.",
    )
    parser.add_argument(
        "--lift-cmd",
        type=str,
        help="Command template to lift each corpus .c into a temp .zc, e.g. '{zc} lift {src} -o {dst}'.",
    )
    parser.add_argument(
        "--cc",
        type=str,
        default=os.environ.get("CC", "gcc"),
        help="C11 compiler executable (default: gcc).",
    )
    parser.add_argument(
        "--zc-bin",
        type=str,
        default=str(ZC_BIN),
        help="Path to bin/zc compiler executable.",
    )
    parser.add_argument(
        "--runs",
        type=int,
        default=5,
        help="Number of timed runs for median benchmark (default: 5).",
    )
    parser.add_argument(
        "--no-wrap-malloc",
        action="store_true",
        help="Disable Linux ELF --wrap=malloc 0-heap check on lifted ZC binaries.",
    )
    parser.add_argument(
        "--verbose",
        action="store_true",
        help="Print exact stdout lines of every reference binary.",
    )
    parser.add_argument(
        "--json",
        type=str,
        help="Write machine-readable JSON verification report to path.",
    )
    args = parser.parse_args(argv)

    if args.self_check_c:
        return _run_self_check_c(args)
    if args.startup or args.startup_pair:
        return _run_startup_bench(args)
    return _run_differential(args)


if __name__ == "__main__":
    raise SystemExit(main())
