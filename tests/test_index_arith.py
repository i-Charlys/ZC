#!/usr/bin/env python3
"""Index arithmetic covered by an exact irange loop guard (`a[y * w + x]`) loses its
per-element overflow checks only inside the guarded fast path; results, OOB traps and
overflow traps are unchanged."""
import pathlib
import subprocess
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parents[1]
ZC = str(ROOT / "bin" / "zc")

LIB = """fn sum2d(a: const i64[], w: i64, h: i64) -> i64 {
    s: i64 := 0
    for y in 0..h {
        for x in 0..w {
            s = s +% a[y * w + x]
        }
    }
    return s
}
"""

CASES = {
    # name: (main body, expected rc or "trap")
    "in_bounds": ("""    buf: i64[64] := [3; 64]
    return sum2d(buf, 8, 8) % 251
""", 192),
    "oob_trap": ("""    buf: i64[64] := [3; 64]
    return sum2d(buf, 8, 9)
""", "trap"),
    "mul_overflow_trap": ("""    buf: i64[64] := [3; 64]
    return sum2d(buf, 4611686018427387904, 3)
""", "trap"),
    "empty": ("""    buf: i64[64] := [3; 64]
    return sum2d(buf, 0, 1000) + 5
""", 5),
}


def main() -> int:
    with tempfile.TemporaryDirectory() as t:
        td = pathlib.Path(t)
        p = td / "probe.zc"
        p.write_text(LIB + "\nfn main() -> i64 {\n" + CASES["in_bounds"][0] + "}\n", encoding="utf-8")
        c = subprocess.run([sys.executable, ZC, "--opt", "O3", str(p), "--emit-c", str(td / "probe.c")], capture_output=True, text=True)
        assert c.returncode == 0, c.stderr
        src = (td / "probe.c").read_text()
        assert "zv_y * zv_w" in src, "fast path should use plain index arithmetic"
        assert "zc_rt_mul_i64(" in src, "fallback path must keep checked arithmetic"
        print("PASS emission")
        for name, (body, want) in CASES.items():
            p = td / f"{name}.zc"
            p.write_text(LIB + "\nfn main() -> i64 {\n" + body + "}\n", encoding="utf-8")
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
    print("ALL INDEX ARITH TESTS PASSED")
    return 0


if __name__ == "__main__":
    sys.exit(main())
