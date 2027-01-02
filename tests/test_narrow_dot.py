#!/usr/bin/env python3
"""A checked sum of products goes through a vector kernel that tests ranges and
picks its multiply. Totals and traps must stay those of the term-by-term loop: values on both
sides of the limit, both signs, huge values, overflowing sums, lengths around the
block and vector sizes, with every C compiler present."""
import random
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
ZC = [sys.executable, "-B", "-m", "zclang"]
N = 3000
LO, HI = -(2**63), 2**63 - 1
EDGE = 2**26
LENGTHS = (0, 1, 31, 32, 33, 47, 1023, 1024, 1025, 2047, 2999, 3000)

PROGRAM = """import "std/io"
import "std/time"

fn add(a: const i64[], b: const i64[], from: i64) -> i64 {
    s := from
    for i in 0..a.len {
        s = s + a[i] * b[i]
    }
    s
}

fn sub(a: const i64[], b: const i64[], from: i64) -> i64 {
    s := from
    for i in 0..a.len {
        s = s - a[i] * b[i]
    }
    s
}

fn main() -> i64 {
    zero := if now_ns() > 0 { 0 } else { 1 }
    a: i64[3000] := [0; 3000]
    b: i64[3000] := [0; 3000]
    for i in 0..3000 {
        a[i] = (i * 7919) % __RANGE__ - __SHIFT__ + zero
        b[i] = (i * 104729) % __RANGE__ - __SHIFT__ + zero
    }
__BODY__
    0
}
"""


def total(a, b, start, sign):
    """The source loop: each product and each partial sum must fit."""
    s = start
    for x, y in zip(a, b):
        p = x * y
        if not LO <= p <= HI:
            return None
        s += sign * p
        if not LO <= s <= HI:
            return None
    return s


def lit(v):
    return f"(0 - {-v})" if v < 0 else str(v)


def case(rng):
    rng_span = rng.choice([50, 2 * EDGE, 2 * EDGE, 2 * EDGE + 2, 2**28, 2**40])
    shift = rng.choice([0, rng_span // 2, rng_span])
    a = [(i * 7919) % rng_span - shift for i in range(N)]
    b = [(i * 104729) % rng_span - shift for i in range(N)]
    body, edits = [], []
    # a few outliers, which send their block to the other paths
    for _ in range(rng.choice([0, 0, 0, 1, 2])):
        arr, at = rng.choice("ab"), rng.randrange(N)
        v = rng.choice([EDGE - 1, EDGE, -EDGE, -EDGE - 1, 2**31 - 1, 2**31, -(2**31), 2**32 + 5, 2**62, -(2**62), HI])
        edits.append(f"    {arr}[{at}] = {lit(v)}")
        (a if arr == "a" else b)[at] = v
    body += edits
    want, trap = [], False
    for k in range(6):
        name, sign = rng.choice([("add", 1), ("sub", -1)])
        n, off = rng.choice(LENGTHS), rng.choice([0, 0, 0, 1, 2])
        hi = min(N, off + n)
        start = rng.choice([0] * 18 + [5, -5, 2**62 - 1000, -(2**62) + 1000, HI - 10**6, LO + 10**6])
        r = total(a[off:hi], b[off:hi], start, sign)
        body.append(f'    print_i64(c"r{k}", {name}(a[{off}..{hi}], b[{off}..{hi}], {lit(start) if start != LO else "0"}))')
        if r is None:
            trap = True
            break
        want.append(r)
    text = PROGRAM.replace("__RANGE__", str(rng_span)).replace("__SHIFT__", str(shift))
    return text.replace("__BODY__", "\n".join(body)), None if trap else want


def main() -> int:
    rng = random.Random(int(sys.argv[1]) if len(sys.argv) > 1 else 11)
    compilers = [c for c in ("gcc", "clang") if shutil.which(c)]
    failed, traps, narrow, count = [], 0, 0, 0
    with tempfile.TemporaryDirectory() as d:
        for c in range(40):
            src_text, want = case(rng)
            traps += want is None
            src, cfile = Path(d, f"c{c}.zc"), Path(d, f"c{c}.c")
            src.write_text(src_text)
            subprocess.run(ZC + [str(src), "--emit-c", str(cfile)], cwd=ROOT, capture_output=True)
            narrow += cfile.exists() and "zc_dot(&" in cfile.read_text()
            for cc in compilers:
                for arch in ([], ["--march", "native"]):
                    count += 1
                    out = Path(d, f"c{c}_{cc}_{len(arch)}")
                    built = subprocess.run(
                        ZC + [str(src), "--cc", cc, "-o", str(out)] + arch, cwd=ROOT, capture_output=True, text=True
                    )
                    if built.returncode != 0:
                        failed.append(f"case {c} {cc} {arch}: build failed\n{built.stderr[-900:]}")
                        continue
                    run = subprocess.run([str(out)], capture_output=True, text=True)
                    got = [int(line.split(":")[1]) for line in run.stdout.split("\n") if ":" in line]
                    if want is None:
                        if run.returncode == 0:
                            failed.append(f"case {c} {cc} {arch}: expected a trap, got {got}\n{src_text}")
                    elif run.returncode != 0 or got != want:
                        failed.append(f"case {c} {cc} {arch}: want {want}, got {got} (exit {run.returncode})\n{src_text}")
    for f in failed[:3]:
        print("FAIL", f)
    print(f"{count - len(failed)}/{count} runs match the model; {narrow} programs use the vector kernel, {traps} traps")
    if narrow < 40 or not 4 <= traps <= 30:
        print("FAIL this test no longer covers what it means to cover")
        return 1
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
