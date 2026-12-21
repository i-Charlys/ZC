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
            [sys.executable, "-B", str(ZC_BIN), str(src), "--run", "--opt", "O2"],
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
    blocks: list[str] = []
    for n in sizes:
        expected_int = sum((i * 3 + 1) for i in range(n))
        for t in threads_list:
            blocks.append(f"""
    si_{n}_{t} := par(cpu, threads = {t}) reduce(+) i in 0..{n} {{ i * 3 + 1 }}
    if si_{n}_{t} != {expected_int} {{ return 1 }}
    sf_{n}_{t} := par(cpu, threads = {t}) reduce(+) i in 0..{n} {{ f64(i + 1) * 0.1 }}
    print_i64("si_{n}_{t}", si_{n}_{t})
    print_i64("sf_{n}_{t}", (sf_{n}_{t} * 1000000.0) as i64)
""")
    code = 'import "std/io"\n\nfn main() -> i64 {\n' + "".join(blocks) + "\n    0\n}\n"
    out = _run_par_reduce_program(code)
    lines = dict(ln.split(": ", 1) for ln in out.splitlines() if ": " in ln)
    for n in sizes:
        outputs_i = [lines[f"si_{n}_{t}"] for t in threads_list]
        outputs_f = [lines[f"sf_{n}_{t}"] for t in threads_list]
        assert len(set(outputs_i)) == 1, f"n={n}: int par reduce mismatch across threads: {outputs_i}"
        assert len(set(outputs_f)) == 1, f"n={n}: float par reduce mismatch across threads: {outputs_f}"
        print(f"  [OK] n={n:4d}: int={outputs_i[0]} float_scaled={outputs_f[0]} (1T==2T==4T==8T)")


if __name__ == "__main__":
    test_par_reduce_int_and_float_across_threads_and_boundaries()
    print("PASS test_par_reduce_int_and_float_across_threads_and_boundaries")
    print("ALL 1/1 PASSED")
