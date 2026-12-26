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
    exe = td / (f"{name}.exe" if sys.platform == "win32" else name)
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


EXTRA_DOT = """import "std/io"

fn dot64(a: const i64[], b: const i64[], n: i64) -> i64 {
    s: i64 := 0
    for i in 0..n {
        s = s + a[i] * b[i]
    }
    return s
}

fn sum_i32(a: const i32[], n: i64) -> i64 {
    s: i64 := 0
    for i in 0..n {
        s = s + (a[i] as i64)
    }
    return s
}

fn dot_u8(a: const u8[], b: const u8[], n: i64) -> i64 {
    s: i64 := 0
    for i in 0..n {
        s = s + (a[i] as i64) * (b[i] as i64)
    }
    return s
}

fn vadd(out: i64[], a: const i64[], b: const i64[], n: i64) {
    for i in 0..n {
        out[i] = a[i] + b[i]
    }
}

fn vinc(a: i64[], b: const i64[], n: i64) {
    for i in 0..n {
        a[i] += b[i]
    }
}

fn main() -> i32 {
    x: i64[2500] := [0; 2500]
    y: i64[2500] := [0; 2500]
    z: i64[2500] := [0; 2500]
    x32: i32[2500] := [0i32; 2500]
    u1: u8[2500] := [0u8; 2500]
    u2: u8[2500] := [0u8; 2500]
    for i in 0..2500 {
        x[i] = (i % 13) - 6
        y[i] = (i % 11) - 5
        x32[i] = ((i % 19) - 9) as i32
        u1[i] = (i % 251) as u8
        u2[i] = ((i * 3) % 251) as u8
    }
    print_i64("d64", dot64(x, y, 2500))
    print_i64("s32", sum_i32(x32, 2500))
    print_i64("du8", dot_u8(u1, u2, 2500))
    vadd(z, x, y, 2500)
    vinc(z, x, 2500)
    print_i64("vmap", z[0] + z[1500] + z[2499])
    0
}
"""


MAP_TRAP = """fn vadd(out: i64[], a: const i64[], b: const i64[], n: i64) {
    for i in 0..n {
        out[i] = a[i] + b[i]
    }
}

fn main() -> i32 {
    a: i64[2500] := [0; 2500]
    b: i64[2500] := [0; 2500]
    o: i64[2500] := [0; 2500]
    a[1500] = 4611686018427387904
    b[1500] = 4611686018427387904
    vadd(o, a, b, 2500)
    0
}
"""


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

        # 2-array dot product, widened i32/u8 reductions, and vector map/zip
        p_dot = td / "dot_extra.zc"
        p_dot.write_text(EXTRA_DOT, encoding="utf-8")
        c_dot = subprocess.run([sys.executable, ZC, "--opt", "O3", str(p_dot), "--emit-c", str(td / "dot_extra.c")], capture_output=True, text=True)
        assert c_dot.returncode == 0, c_dot.stderr
        assert (td / "dot_extra.c").read_text().count("__zc_rbad") >= 5, "expected blocking on dot64, sum_i32, dot_u8, vadd, vinc"
        r_dot = build_run(td, "dot_extra", EXTRA_DOT)
        assert r_dot.returncode == 0, r_dot.stderr
        w_d64 = sum(((i % 13) - 6) * ((i % 11) - 5) for i in range(2500))
        w_s32 = sum((i % 19) - 9 for i in range(2500))
        w_du8 = sum((i % 251) * ((i * 3) % 251) for i in range(2500))
        w_vmap = sum(2 * ((i % 13) - 6) + ((i % 11) - 5) for i in (0, 1500, 2499))
        assert r_dot.stdout.strip().splitlines() == [
            f"d64: {w_d64}",
            f"s32: {w_s32}",
            f"du8: {w_du8}",
            f"vmap: {w_vmap}",
        ], r_dot.stdout
        print("PASS dot_and_widened_and_vmap")

        r_mtrap = build_run(td, "map_trap", MAP_TRAP)
        assert r_mtrap.returncode != 0 and "overflow" in r_mtrap.stderr, f"expected overflow trap, rc={r_mtrap.returncode}"
        print("PASS map_overflow_trap")
    print("ALL CHECKED REDUCTION TESTS PASSED")
    return 0


if __name__ == "__main__":
    sys.exit(main())
