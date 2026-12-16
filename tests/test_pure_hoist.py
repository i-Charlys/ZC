#!/usr/bin/env python3
"""Loop-invariant pure-call hoisting (zclang/licm_pure.py): fires on the canonical
pattern, never changes results or trap behaviour."""
import pathlib
import subprocess
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parents[1]
ZC = str(ROOT / "bin" / "zc")

PURE = """fn sum(a: const i64[], n: i64) -> i64 {
    s: i64 := 0
    for i in 0..n {
        s = s + a[i]
    }
    return s
}
"""

CASES = {
    # name: (main body, expected rc or "trap", expect hoisted)
    "hoisted": ("""    buf: i64[8] := [1, 2, 3, 4, 5, 6, 7, 8]
    t: i64 := 0
    for r in 0..1000 {
        t = t + sum(buf, 8) + r
    }
    return t % 251
""", (36 * 1000 + 999 * 1000 // 2) % 251, True),
    "arg_mutated_not_hoisted": ("""    buf: i64[8] := [1, 2, 3, 4, 5, 6, 7, 8]
    t: i64 := 0
    for r in 0..10 {
        t = t + sum(buf, 8)
        buf[0] = buf[0] + 1
    }
    return t % 251
""", sum(36 + k for k in range(10)) % 251, False),
    "zero_iterations_no_trap": ("""    buf: i64[8] := [1, 2, 3, 4, 5, 6, 7, 8]
    t: i64 := 0
    n: i64 := 0
    for r in 0..n {
        t = t + sum(buf, 99)
    }
    return t + 7
""", 7, True),
    "trap_preserved": ("""    buf: i64[8] := [1, 2, 3, 4, 5, 6, 7, 8]
    t: i64 := 0
    for r in 0..3 {
        t = t + sum(buf, 99)
    }
    return t
""", "trap", True),
    "loop_var_arg_not_hoisted": ("""    buf: i64[8] := [1, 2, 3, 4, 5, 6, 7, 8]
    t: i64 := 0
    for r in 0..8 {
        t = t + sum(buf, r)
    }
    return t
""", sum(sum(range(1, r + 1)) for r in range(8)), False),
}


def main() -> int:
    with tempfile.TemporaryDirectory() as t:
        td = pathlib.Path(t)
        for name, (body, want, hoisted) in CASES.items():
            p = td / f"{name}.zc"
            p.write_text(PURE + "\nfn main() -> i64 {\n" + body + "}\n", encoding="utf-8")
            c = subprocess.run([sys.executable, ZC, "--opt", "O3", str(p), "--emit-c", str(td / f"{name}.c")], capture_output=True, text=True)
            assert c.returncode == 0, f"{name}: emit failed\n{c.stderr}"
            got_h = "__zc_pc" in (td / f"{name}.c").read_text()
            assert got_h == hoisted, f"{name}: hoisted={got_h}, expected {hoisted}"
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
    print("ALL PURE HOIST TESTS PASSED")
    return 0


if __name__ == "__main__":
    sys.exit(main())
