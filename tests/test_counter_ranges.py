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
    print("ALL COUNTER RANGE TESTS PASSED")
    return 0


if __name__ == "__main__":
    sys.exit(main())
