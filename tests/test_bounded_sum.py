#!/usr/bin/env python3
"""The vectorized checked `s = s + a[i] * b[i]` traps exactly when the loop, read
term by term, would: results and traps are compared with a Python model."""
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
ZC = [sys.executable, "-B", "-m", "zclang"]
N = 5000
LO, HI = -(2**63), 2**63 - 1

# name: (a(i), b(i) or None, start value of s, operator)
BIG = 2**31
CASES = {
    "small": (lambda i: i - 2500, lambda i: 3 * i + 1, 0, "+"),
    "minus": (lambda i: i - 2500, lambda i: -i, 17, "-"),
    "single": (lambda i: -i * 1000003, None, -5, "+"),
    "large_cancels": (lambda i: 2**61 if i % 2 == 0 else -(2**61), None, 0, "+"),
    "large_products": (lambda i: BIG if i % 2 == 0 else -BIG, lambda i: BIG, 0, "+"),
    "just_fits": (lambda i: 0 if i != 4999 else 1, None, HI - 1, "+"),
    "add_overflows": (lambda i: 0 if i != 4999 else 1, None, HI, "+"),
    "mid_prefix_overflows": (lambda i: {2000: HI, 2001: 1, 2002: -2}.get(i, 0), None, 0, "+"),
    "mul_overflows": (lambda i: 2**32 if i == 3001 else 1, lambda i: 2**32 if i == 3001 else 1, 0, "+"),
    "min_value": (lambda i: LO if i == 10 else 0, None, -1, "+"),
    "min_minus": (lambda i: LO if i == 4000 else 0, None, -1, "-"),
}


def model(a, b, s, op):
    for i in range(N):
        t = a(i)
        if b is not None:
            t *= b(i)
            if not LO <= t <= HI:
                return None
        s = s + t if op == "+" else s - t
        if not LO <= s <= HI:
            return None
    return s


def lit(v):
    return "(-9223372036854775807 - 1)" if v == LO else str(v) if v >= 0 else "(0 - %d)" % -v


def program(a, b, s, op):
    def fill(name, f):
        vals = [f(i) for i in range(N)]
        # the patterns are linear, periodic in 2, or a constant with a few exceptions
        common = max(set(vals), key=vals.count)
        step = vals[1] - vals[0]
        if all(vals[i] == vals[0] + step * i for i in range(N)):
            return f"    for i in 0..{N} {{ {name}[i] = {lit(vals[0])} +% {lit(step)} *% i }}\n"
        if all(vals[i] == vals[i % 2] for i in range(N)):
            return (f"    for i in 0..{N} {{ {name}[i] = if i % 2 == 0 {{ {lit(vals[0])} }} "
                    f"else {{ {lit(vals[1])} }} }}\n")
        out = f"    for i in 0..{N} {{ {name}[i] = {lit(common)} }}\n"
        for i, v in enumerate(vals):
            if v != common:
                out += f"    {name}[{i}] = {lit(v)}\n"
        return out

    rhs = "a[i]" if b is None else "a[i] * b[i]"
    src = 'import "std/io"\n\n'
    src += "fn reduce(a: const i64[], b: const i64[], s0: i64) -> i64 {\n"
    src += f"    s := s0\n    for i in 0..a.len {{\n        s = s {op} {rhs}\n    }}\n    s\n}}\n\n"
    src += f"fn main() -> i64 {{\n    a: i64[{N}] := [0; {N}]\n    b: i64[{N}] := [0; {N}]\n"
    src += fill("a", a) + (fill("b", b) if b else "")
    src += f'    print_i64(c"s", reduce(a[0..{N}], b[0..{N}], {lit(s)}))\n    0\n}}\n'
    return src


def main() -> int:
    failed = []
    with tempfile.TemporaryDirectory() as d:
        for name, case in CASES.items():
            src, out, cfile = Path(d, name + ".zc"), Path(d, name), Path(d, name + ".c")
            src.write_text(program(*case))
            subprocess.run(ZC + [str(src), "--emit-c", str(cfile)], cwd=ROOT, check=True, capture_output=True)
            assert "zc_rt_i64_sum_fits(zv_" in cfile.read_text(), "vectorized path not taken"
            subprocess.run(ZC + [str(src), "-o", str(out)], cwd=ROOT, check=True, capture_output=True)
            res = subprocess.run([str(out)], capture_output=True, text=True)
            want = model(*case)
            got = int(res.stdout.split()[-1]) if res.returncode == 0 else None
            if got != want:
                failed.append((name, want, got, res.stderr[-200:]))
    for f in failed:
        print("FAIL", f)
    print("OK" if not failed else f"{len(failed)} FAILED")
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
