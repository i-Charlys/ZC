#!/usr/bin/env python3
"""Block-checked reductions (zclang/reduce_blocking.py) must be bit-exact with the
sequential checked semantics: same result, and a trap whenever (and only when) the
original loop overflows -- including overflow that happens mid-block and "comes back"."""
import pathlib
import subprocess
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parents[1]
ZC = str(ROOT / "bin" / "zc")

TEMPLATE = """import "std/io"

fn red(a: const i64[], n: i64, s0: i64) -> i64 {
    s: i64 := s0
    for i in 0..n {
        s = s {op} a[i]{mul}
    }
    return s
}

fn main() -> i32 {
    buf: i64[3000] := [0; 3000]
    for i in 0..3000 {
        buf[i] = (i % 17) - 8
    }
{setup}
    print_i64("r", red(buf, {n}, {s0}))
    0
}
"""

BIG = 4611686018427387904  # 2^62

CASES = [
    # (name, op, mul, setup, n, s0, expect_trap)
    ("plain_sum", "+", "", "", 3000, 0, False),
    ("times_const", "+", " * 3", "", 3000, 0, False),
    ("minus", "-", " * 7", "", 2999, 5, False),
    ("n_zero", "+", "", "", 0, 11, False),
    ("n_negative", "+", "", "", -5, 11, False),
    ("tail_block", "+", " * 2", "", 1025, 0, False),
    ("big_elem_no_overflow", "+", "", f"    buf[1500] = {BIG}", 3000, 0, False),
    ("big_elem_overflow", "+", "", f"    buf[1500] = {BIG}\n    buf[1501] = {BIG}", 3000, 0, True),
    # s near the limit: the running sum overflows mid-block then comes back -> must trap
    ("s_near_max_mid_block", "+", "", "    buf[0] = 100\n    buf[1] = -100", 3000, 9223372036854775800, True),
    ("s_near_max_ok", "+", "", "    buf[0] = 1\n    buf[1] = -1", 2, 9223372036854775806, False),
    ("mul_overflow", "+", " * 4", f"    buf[7] = {BIG}", 3000, 0, True),
]


def render(**kw) -> str:
    out = TEMPLATE
    for k, v in kw.items():
        out = out.replace("{" + k + "}", str(v))
    return out


def build_run(td: pathlib.Path, name: str, src: str) -> subprocess.CompletedProcess:
    p = td / f"{name}.zc"
    p.write_text(src, encoding="utf-8")
    exe = td / name
    c = subprocess.run([sys.executable, ZC, "--opt", "O3", str(p), "-o", str(exe)], capture_output=True, text=True)
    assert c.returncode == 0, f"{name}: compile failed\n{c.stderr}"
    return subprocess.run([str(exe)], capture_output=True, text=True)


def reference(op: str, mul: str, setup: str, n: int, s0: int):
    buf = [(i % 17) - 8 for i in range(3000)]
    for line in setup.splitlines():
        lhs, rhs = line.strip().split(" = ")
        buf[int(lhs[4:-1])] = int(rhs)
    k = int(mul.split("*")[1]) if mul else 1
    s = s0
    for i in range(max(n, 0)):
        t = buf[i] * k
        if not -(2**63) <= t < 2**63:
            return None
        s = s + t if op == "+" else s - t
        if not -(2**63) <= s < 2**63:
            return None
    return s


def main() -> int:
    with tempfile.TemporaryDirectory() as t:
        td = pathlib.Path(t)
        for name, op, mul, setup, n, s0, trap in CASES:
            want = reference(op, mul, setup, n, s0)
            assert (want is None) == trap, f"{name}: bad test expectation"
            src = render(op=op, mul=mul, setup=setup, n=n, s0=s0)
            r = build_run(td, name, src)
            if trap:
                assert r.returncode != 0 and "overflow" in r.stderr, f"{name}: expected trap, got rc={r.returncode} {r.stdout}"
            else:
                assert r.returncode == 0, f"{name}: rc={r.returncode}\n{r.stderr}"
                assert r.stdout.strip() == f"r: {want}", f"{name}: {r.stdout!r} != {want}"
            print(f"PASS {name}")
        # The pass must actually fire on the canonical pattern.
        p = td / "emit.zc"
        p.write_text(render(op="+", mul=" * 3", setup="", n=3000, s0=0), encoding="utf-8")
        c = subprocess.run([sys.executable, ZC, "--opt", "O3", str(p), "--emit-c", str(td / "emit.c")], capture_output=True, text=True)
        assert c.returncode == 0, c.stderr
        assert "__zc_rbs" in (td / "emit.c").read_text(), "block-checked reduction not applied"
        print("PASS pass_applied")
    print("ALL CHECKED REDUCTION TESTS PASSED")
    return 0


if __name__ == "__main__":
    sys.exit(main())
