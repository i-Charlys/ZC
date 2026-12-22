#!/usr/bin/env python3
"""End-to-end tests + honest benchmarks for ZC's Fibered Sheaf + MMU + Ringed-Space `dyn`."""

from __future__ import annotations

import subprocess
import sys
import tempfile
import time
from pathlib import Path

ZC_ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ZC_ROOT))

from zclang.errors import ZcError
from zclang.py_dyn_lift import (
    PYTHON_SEMANTICS,
    STRICT_ZC_DYN_SEMANTICS,
    TAG_INT,
    lift_python_fn,
)

ZC_BIN = ZC_ROOT / "bin" / "zc"


def run_zc(src: str, *, expect_ok: bool = True, check_fmt: bool = False) -> subprocess.CompletedProcess[str]:
    with tempfile.TemporaryDirectory() as td:
        p = Path(td) / "prog.zc"
        p.write_text(src, encoding="utf-8")
        if check_fmt:
            fmt = subprocess.run(
                [sys.executable, str(ZC_BIN), "fmt", "--check", str(p)],
                capture_output=True,
                text=True,
            )
            assert fmt.returncode == 0, f"fmt --check failed:\n{fmt.stdout}\n{fmt.stderr}"
        res = subprocess.run(
            [sys.executable, str(ZC_BIN), "--strict-syntax", "--run", str(p)],
            capture_output=True,
            text=True,
        )
        if expect_ok:
            assert res.returncode == 0, f"zc failed ({res.returncode}):\n{res.stdout}\n{res.stderr}"
        return res


def test_native_dyn_and_fast_int_emit() -> None:
    src = """
fn poly_add(a: dyn, b: dyn) -> dyn {
    return dyn_add(a, b)
}

fn narrowed_i64(x: dyn) -> i64 {
    if dyn_is_int(x) {
        return dyn_as_i64(x)
    }
    return 0i64
}

fn main() -> i32 {
    a: dyn := dyn_int(19i64)
    b: dyn := dyn_int(23i64)
    c: dyn := dyn_add(a, b)
    if not dyn_is_int(c) { return 1 }
    if dyn_as_i64(c) != 42i64 { return 2 }

    p: dyn := dyn_pow(dyn_int(2i64), 20u64)
    if dyn_as_i64(p) != 1048576i64 { return 3 }

    q: dyn := poly_add(dyn_f64(1.5), dyn_f64(2.5))
    if not dyn_is_f64(q) { return 4 }
    if dyn_as_f64(q) != 4.0 { return 5 }

    if narrowed_i64(dyn_int(77i64)) != 77i64 { return 6 }
    if narrowed_i64(dyn_f64(3.14)) != 0i64 { return 7 }
    if (dyn_laws(dyn_int(1i64)) & 1u32) == 0u32 { return 8 }
    if (dyn_laws(dyn_f64(1.0)) & 1u32) != 0u32 { return 9 }
    return 0
}
"""
    with tempfile.TemporaryDirectory() as td:
        p = Path(td) / "dyn_demo.zc"
        c_out = Path(td) / "dyn_demo.c"
        p.write_text(src, encoding="utf-8")
        res_c = subprocess.run(
            [sys.executable, str(ZC_BIN), "--strict-syntax", "--emit-c", str(c_out), str(p)],
            capture_output=True,
            text=True,
        )
        assert res_c.returncode == 0, res_c.stderr
        emitted = c_out.read_text(encoding="utf-8")
        assert '#include "zc_fiber_dyn.h"' in emitted
        assert "zc_dyn_add_int_fast(" in emitted, "expected Tag-Set Lattice singleton-INT fast path!"
    run_zc(src, expect_ok=True)
    print("[PASS] 1. Native `dyn` compiles, uses zc_dyn_add_int_fast, passes flow-sensitive narrowing & laws")


def test_static_e6101_rejections() -> None:
    bad1 = """
fn main() -> i32 {
    x: dyn := dyn_add(dyn_bool(true), dyn_int(1i64))
    return if dyn_is_err(x) { 0 } else { 1 }
}
"""
    res1 = run_zc(bad1, expect_ok=False)
    assert res1.returncode != 0 and "E6101" in (res1.stdout + res1.stderr), res1.stdout + res1.stderr

    bad2 = """
fn main() -> i32 {
    v: i64 := dyn_as_i64(dyn_f64(3.14))
    return if v == 0i64 { 0 } else { 1 }
}
"""
    res2 = run_zc(bad2, expect_ok=False)
    assert res2.returncode != 0 and "E6101" in (res2.stdout + res2.stderr), res2.stdout + res2.stderr

    bad3 = """
fn bad_narrow(x: dyn) -> i64 {
    if not dyn_is_int(x) {
        return dyn_as_i64(x)
    }
    return 0i64
}
fn main() -> i32 {
    return bad_narrow(dyn_f64(2.0)) as i32
}
"""
    res3 = run_zc(bad3, expect_ok=False)
    assert res3.returncode != 0 and "E6101" in (res3.stdout + res3.stderr), res3.stdout + res3.stderr
    print("[PASS] 2. Static E6101 rejects invalid dyn_add, dyn_as_i64(f64), and negated-guard unbox")


def test_py_dyn_lift_and_benchmarks() -> None:
    # A) Static E6101 rejection on untyped Python bugs
    for label, code, sem in [
        ("str+int", 'def f():\n    return "abc" + 1\n', PYTHON_SEMANTICS),
        ("strict bool+int", "def f():\n    x = True\n    return x + 1\n", STRICT_ZC_DYN_SEMANTICS),
    ]:
        raised = False
        try:
            lift_python_fn(code, semantics=sem)
        except ZcError as err:
            raised = any(d.code == "E6101" for d in err.diagnostics)
        assert raised, f"expected E6101 for {label}"

    # B) Untyped Python integer loop auto-unboxed -> native i64
    py_sum_src = """
def sum_squares(n):
    acc = 0
    for i in range(n):
        acc = acc + i * i
    return acc
"""
    rep_sum = lift_python_fn(py_sum_src, param_hints={"n": TAG_INT})
    assert rep_sum.mode == "UNBOXED_I64", rep_sum.mode
    ns: dict[str, object] = {}
    exec(py_sum_src, ns)
    py_sum_squares = ns["sum_squares"]

    N_SUM = 500_000
    t0 = time.perf_counter()
    py_res = py_sum_squares(N_SUM)  # type: ignore[operator]
    py_sum_ms = (time.perf_counter() - t0) * 1000.0

    # Measure native ZC binary wall time (excluding compile time)
    prog_sum = (
        rep_sum.zc_source
        + f"""
fn main() -> i32 {{
    r: i64 := sum_squares({N_SUM}i64)
    if r != {py_res}i64 {{ return 1 }}
    return 0
}}
"""
    )
    with tempfile.TemporaryDirectory() as td:
        zp = Path(td) / "sum_sq.zc"
        bp = Path(td) / "sum_sq"
        zp.write_text(prog_sum, encoding="utf-8")
        c_res = subprocess.run(
            [sys.executable, str(ZC_BIN), "--strict-syntax", "--opt", "O3", "-o", str(bp), str(zp)],
            capture_output=True,
            text=True,
        )
        assert c_res.returncode == 0, c_res.stderr
        # Run 20x inside benchmark harness for fair timing above process spawn jitter
        bench_prog = (
            rep_sum.zc_source
            + f"""
fn main() -> i32 {{
    sink: i64 := 0i64
    for _k in 0i64..20i64 {{
        sink = sink +% sum_squares({N_SUM}i64)
    }}
    if sink != {py_res * 20}i64 {{ return 1 }}
    return 0
}}
"""
        )
        zp.write_text(bench_prog, encoding="utf-8")
        c_res2 = subprocess.run(
            [sys.executable, str(ZC_BIN), "--strict-syntax", "--opt", "O3", "-o", str(bp), str(zp)],
            capture_output=True,
            text=True,
        )
        assert c_res2.returncode == 0, c_res2.stderr
        t1 = time.perf_counter()
        r_bin = subprocess.run([str(bp)])
        zc_sum_20_ms = (time.perf_counter() - t1) * 1000.0
        assert r_bin.returncode == 0
        zc_sum_ms = zc_sum_20_ms / 20.0

    # C) Untyped Python dynamic power loop collapsed O(N) -> O(log N) via ZC_LAW_ASSOC
    py_pow_src = """
def dyn_power(x, n):
    acc = 1
    for _ in range(n):
        acc = acc * x
    return acc
"""
    rep_pow = lift_python_fn(py_pow_src)
    assert rep_pow.mode == "DYN_RINGED_POW" and rep_pow.ringed_pow_collapses == 1, rep_pow
    ns2: dict[str, object] = {}
    exec(py_pow_src, ns2)
    py_dyn_power = ns2["dyn_power"]

    N_POW = 1_000_000
    t0 = time.perf_counter()
    py_pow_res = py_dyn_power(1, N_POW)  # type: ignore[operator]
    py_pow_ms = (time.perf_counter() - t0) * 1000.0
    assert py_pow_res == 1

    prog_pow = (
        rep_pow.zc_source
        + f"""
fn main() -> i32 {{
    r1: dyn := dyn_power(dyn_int(1i64), {N_POW}u64)
    if dyn_as_i64(r1) != 1i64 {{ return 1 }}
    r2: dyn := dyn_power(dyn_int(2i64), 30u64)
    if dyn_as_i64(r2) != 1073741824i64 {{ return 2 }}
    r3: dyn := dyn_power(dyn_f64(1.5), 4u64)
    if dyn_as_f64(r3) != 5.0625 {{ return 3 }}
    return 0
}}
"""
    )
    with tempfile.TemporaryDirectory() as td:
        zp = Path(td) / "dyn_pow.zc"
        bp = Path(td) / "dyn_pow"
        zp.write_text(prog_pow, encoding="utf-8")
        c_res = subprocess.run(
            [sys.executable, str(ZC_BIN), "--strict-syntax", "--opt", "O3", "-o", str(bp), str(zp)],
            capture_output=True,
            text=True,
        )
        assert c_res.returncode == 0, c_res.stderr
        t1 = time.perf_counter()
        r_bin = subprocess.run([str(bp)])
        zc_pow_ms = (time.perf_counter() - t1) * 1000.0
        assert r_bin.returncode == 0

    print("[PASS] 3. py_dyn_lift E6101 + Auto-Unbox + Ringed-Space O(log N) parity verified")
    print(f"  [BENCH] sum_squares({N_SUM:,})     : CPython {py_sum_ms:7.2f} ms vs ZC unboxed i64 {zc_sum_ms:6.3f} ms ({py_sum_ms/max(zc_sum_ms,1e-6):6.1f}x, incl. proc spawn)")
    print(f"  [BENCH] dyn_power(1, {N_POW:,})   : CPython {py_pow_ms:7.2f} ms vs ZC dyn_pow O(log n) {zc_pow_ms:6.3f} ms ({py_pow_ms/max(zc_pow_ms,1e-6):6.1f}x, incl. proc spawn)")


def main() -> int:
    test_native_dyn_and_fast_int_emit()
    test_static_e6101_rejections()
    test_py_dyn_lift_and_benchmarks()
    print("=== ALL FIBER-DYN E2E TESTS PASSED ===")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
