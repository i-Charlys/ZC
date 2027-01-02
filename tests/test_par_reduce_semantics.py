#!/usr/bin/env python3
"""Verify par reduce semantics matrix across 1/2/4/8 threads and boundary sizes."""
from __future__ import annotations

import pathlib
import subprocess
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parent.parent
ZC_BIN = ROOT / "bin" / "zc"


def _run_par_reduce_program(code: str) -> str:
    with tempfile.TemporaryDirectory(prefix="zc_parred_") as td:
        src = pathlib.Path(td) / "pr.zc"
        src.write_text(code, encoding="utf-8")
        r = subprocess.run(
            [sys.executable, str(ZC_BIN), str(src), "--run", "--opt", "O2"],
            cwd=str(ROOT),
            capture_output=True,
            text=True,
            timeout=60,
        )
        assert r.returncode == 0, f"par reduce failed (rc={r.returncode}):\n{r.stderr}\n{r.stdout}"
        return r.stdout.strip()


def test_par_reduce_int_and_float_across_threads_and_boundaries() -> None:
    sizes = [0, 1, 127, 128, 129, 1023, 1024, 1025]
    threads_list = [1, 2, 4, 8]
    for n in sizes:
        expected_int = sum((i * 3 + 1) for i in range(n))
        outputs_i: list[str] = []
        outputs_f: list[str] = []
        for t in threads_list:
            code = f"""
import "std/io"

fn main() -> i64 {{
    si := par(cpu, threads = {t}) reduce(+) i in 0..{n} {{ i * 3 + 1 }}
    if si != {expected_int} {{ return 1 }}
    sf := par(cpu, threads = {t}) reduce(+) i in 0..{n} {{ f64(i + 1) * 0.1 }}
    print_i64("si", si)
    print_i64("sf_scaled", (sf * 1000000.0) as i64)
    0
}}
"""
            out = _run_par_reduce_program(code)
            lines = dict(ln.split(": ", 1) for ln in out.splitlines() if ": " in ln)
            outputs_i.append(lines["si"])
            outputs_f.append(lines["sf_scaled"])
        assert len(set(outputs_i)) == 1, f"n={n}: int par reduce mismatch across threads: {outputs_i}"
        assert len(set(outputs_f)) == 1, f"n={n}: float par reduce mismatch across threads: {outputs_f}"
        print(f"  [OK] n={n:4d}: int={outputs_i[0]} float_scaled={outputs_f[0]} (1T==2T==4T==8T)")


def test_unsigned_index_with_no_subscript() -> None:
    """gcc rejected the chunk bounds nothing read."""
    out = _run_par_reduce_program("""
import "std/io"

fn main() -> i64 {
    t := par reduce(+) i in 0..1000u64 { i }
    print_i64("t", i64(t))
    0
}
""")
    assert out.split()[-1] == "499500", out


if __name__ == "__main__":
    test_par_reduce_int_and_float_across_threads_and_boundaries()
    print("PASS test_par_reduce_int_and_float_across_threads_and_boundaries")
    test_unsigned_index_with_no_subscript()
    print("PASS test_unsigned_index_with_no_subscript")
    print("ALL 2/2 PASSED")
