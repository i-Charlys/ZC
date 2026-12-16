#!/usr/bin/env python3
"""Whole-function counter ranges (zclang/counter_ranges.py): `count += k` inside
constant-trip `for` loops loses its overflow check only when exactly provable;
results and trap behaviour never change."""
import pathlib
import subprocess
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parents[1]
ZC = str(ROOT / "bin" / "zc")

CASES = {
    # name: (main body, expected rc or "trap", expect overflow check elided)
    "count_if": ("""    c: i64 := 0
    for i in 0..1000 {
        if i % 3 == 0 {
            c += 1
        }
    }
    return c
""", 334, True),
    "nested_step2": ("""    c: i64 := 0
    for i in 0..100 {
        for j in 0..100 {
            c = c + 2
        }
    }
    return c % 251
""", 20000 % 251, True),
    "while_not_elided": ("""    c: i64 := 0
    k: i64 := 0
    while k < 10 {
        c += 1
        k += 1
    }
    return c
""", 10, False),
    "reassigned_not_elided": ("""    c: i64 := 0
    for i in 0..10 {
        c += 1
    }
    c = 5
    for i in 0..10 {
        c += 1
    }
    return c
""", 15, False),
    "i8_trap_preserved": ("""    c: i8 := 0
    for i in 0..200 {
        c += 1
    }
    return c as i64
""", "trap", False),
    "dynamic_bound_not_elided": ("""    c: i64 := 0
    n: i64 := 7
    for i in 0..n {
        c += 1
    }
    return c
""", 7, False),
}


DYN_SLICE = """fn count_pos(a: const i64[], n: i64, c0: i64) -> i64 {
    c: i64 := c0
    for i in 0..n {
        if a[i] > 0 {
            c += 1
        }
    }
    return c
}
"""


def elided(c_src: str) -> bool:
    for ln in c_src.splitlines():
        if "zv_c = " in ln and "zc_rt_add" in ln:
            return False
    return True


def main() -> int:
    with tempfile.TemporaryDirectory() as t:
        td = pathlib.Path(t)
        for name, (body, want, exp_elided) in CASES.items():
            p = td / f"{name}.zc"
            p.write_text("fn main() -> i64 {\n" + body + "}\n", encoding="utf-8")
            c = subprocess.run([sys.executable, ZC, "--opt", "O3", str(p), "--emit-c", str(td / f"{name}.c")], capture_output=True, text=True)
            assert c.returncode == 0, f"{name}: emit failed\n{c.stderr}"
            got = elided((td / f"{name}.c").read_text())
            assert got == exp_elided, f"{name}: elided={got}, expected {exp_elided}"
            exe = td / name
            c = subprocess.run([sys.executable, ZC, "--opt", "O3", str(p), "-o", str(exe)], capture_output=True, text=True)
            assert c.returncode == 0, f"{name}: compile failed\n{c.stderr}"
            r = subprocess.run([str(exe)], capture_output=True, text=True)
            if want == "trap":
                assert r.returncode != 0 and "trap" in r.stderr, f"{name}: expected trap, rc={r.returncode}"
            else:
                exp = want if sys.platform == "win32" else (want % 256)
                assert r.returncode == exp, f"{name}: rc={r.returncode} want {exp}\n{r.stderr}"
            print(f"PASS {name}")

        # Dynamic-bound slice loop: fast branch elides overflow, fallback traps cleanly.
        p_dyn = td / "dyn_slice.zc"
        p_dyn.write_text(
            DYN_SLICE + "\nfn main() -> i64 {\n    a: i64[16] := [1; 16]\n    return count_pos(a, 16, 0)\n}\n",
            encoding="utf-8",
        )
        c_d = subprocess.run([sys.executable, ZC, "--opt", "O3", str(p_dyn), "--emit-c", str(td / "dyn_slice.c")], capture_output=True, text=True)
        assert c_d.returncode == 0, c_d.stderr
        d_src = (td / "dyn_slice.c").read_text()
        assert "zv_c = (zv_c + (INT64_C(1)))" in d_src, "expected elided counter in dynamic-bound slice loop"
        exe_d = td / ("dyn_slice.exe" if sys.platform == "win32" else "dyn_slice")
        c_d2 = subprocess.run([sys.executable, ZC, "--opt", "O3", str(p_dyn), "-o", str(exe_d)], capture_output=True, text=True)
        assert c_d2.returncode == 0, c_d2.stderr
        r_d = subprocess.run([str(exe_d)], capture_output=True, text=True)
        assert r_d.returncode == 16, r_d.returncode
        print("PASS dynamic_slice_count")

        p_trap = td / "dyn_trap.zc"
        p_trap.write_text(
            DYN_SLICE + "\nfn main() -> i64 {\n    a: i64[16] := [1; 16]\n    return count_pos(a, 16, 9223372036854775800)\n}\n",
            encoding="utf-8",
        )
        exe_t = td / ("dyn_trap.exe" if sys.platform == "win32" else "dyn_trap")
        c_t = subprocess.run([sys.executable, ZC, "--opt", "O3", str(p_trap), "-o", str(exe_t)], capture_output=True, text=True)
        assert c_t.returncode == 0, c_t.stderr
        r_t = subprocess.run([str(exe_t)], capture_output=True, text=True)
        assert r_t.returncode != 0 and "overflow" in r_t.stderr, f"expected overflow trap, rc={r_t.returncode}"
        print("PASS dynamic_slice_trap")
    print("ALL COUNTER RANGE TESTS PASSED")
    return 0


if __name__ == "__main__":
    sys.exit(main())
