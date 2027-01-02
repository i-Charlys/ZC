#!/usr/bin/env python3
"""A loop over arrays drops the overflow tests of its index arithmetic and counters
when what it reads is below 2**31 at entry. Results and traps must stay those of the
checked loop: random loops are compared with a Python model, with values on both
sides of the limit and up to the largest integers."""
import random
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
ZC = [sys.executable, "-B", "-m", "zclang"]
LO, HI = -(2**63), 2**63 - 1
CASES = 40
N = 64


class Trap(Exception):
    pass


def chk(v):
    if not LO <= v <= HI:
        raise Trap
    return v


def idx(v):
    if not 0 <= v < N:
        raise Trap
    return v


def trem(v, c):
    return -((-v) % c) if v < 0 else v % c


# ZC text and the same statement on the state; `{a}` and `{b}` are small constants
STEPS = [
    ("s = s + data[(i * n + {a}) & 63]",
     lambda s, a, b: s.update(s=chk(s["s"] + s["data"][chk(chk(s["i"] * s["n"]) + a) & 63]))),
    ("count += if data[(i + off) & 63] < {b} {{ 1 }} else {{ 0 }}",
     lambda s, a, b: s.update(count=chk(s["count"] + (1 if s["data"][chk(s["i"] + s["off"]) & 63] < b else 0)))),
    ("data[(count + {a}) & 63] = i * {b} + off",
     lambda s, a, b: s["data"].__setitem__(chk(s["count"] + a) & 63, chk(chk(s["i"] * b) + s["off"]))),
    ("count = count + (data[i & 63] & 3)",
     lambda s, a, b: s.update(count=chk(s["count"] + (s["data"][s["i"] & 63] & 3)))),
    ("if i * {a} + n > off {{ s = s - {b} }}",
     lambda s, a, b: s.update(s=chk(s["s"] - b)) if chk(chk(s["i"] * a) + s["n"]) > s["off"] else None),
    ("data[i - lo] = data[i - lo] + n * off",
     lambda s, a, b: s["data"].__setitem__(
         idx(chk(s["i"] - s["lo"])), chk(s["data"][idx(chk(s["i"] - s["lo"]))] + chk(s["n"] * s["off"])))),
    ("off = off + {a}", lambda s, a, b: s.update(off=chk(s["off"] + a))),
    ("s = s + data[i & 63] * n", lambda s, a, b: s.update(s=chk(s["s"] + chk(s["data"][s["i"] & 63] * s["n"])))),
]


def model(body, lo, hi, n, off, count, total):
    s = {"n": n, "off": off, "count": count, "s": total, "lo": lo, "data": [(k * 37) % 101 - 50 for k in range(N)]}
    try:
        for i in range(lo, hi):
            s["i"] = i
            for step, a, b in body:
                step(s, a, b)
    except Trap:
        return None
    return s["s"], s["count"], s["off"], sum((k + 1) * v for k, v in enumerate(s["data"])) % 1000003


def lit(v):
    return "(-9223372036854775807 - 1)" if v == LO else str(v) if v >= 0 else "(0 - %d)" % -v


def value(rng):
    base = rng.choice([0, 1, 5, 63, 1000, 2**31, 2**31, 2**32, 2**40, 2**62, HI - 50, HI])
    v = max(LO, min(HI, base + rng.randint(-2, 2)))
    return v if rng.random() < 0.75 else max(LO, -v)


def case(rng):
    body, text = [], []
    for _ in range(rng.randint(1, 4)):
        zc, step = rng.choice(STEPS)
        a, b = rng.randint(1, 9), rng.randint(1, 100)
        text.append("        " + zc.format(a=a, b=b))
        body.append((step, a, b))
    lo = rng.choice([0, 0, 0, 5, -3, 2**31 - 20, 2**31, 2**40])
    hi = lo + rng.choice([0, 1, 7, 64, 200])
    n, off, count, total = value(rng), value(rng), value(rng), value(rng)
    if rng.random() < 0.5:
        n, off, count = rng.randint(0, 9), rng.randint(0, 9), rng.randint(0, 9)
    src = 'import "std/io"\n\nfn run(lo: i64, hi: i64, n: i64, off0: i64, count0: i64, s0: i64) {\n'
    src += f"    data: i64[{N}] := [0; {N}]\n    for k in 0..{N} {{ data[k] = (k * 37) % 101 - 50 }}\n"
    src += "    off := off0\n    count := count0\n    s := s0\n"
    src += "    for i in lo..hi {\n" + "\n".join(text) + "\n    }\n"
    src += f"    h := 0\n    for k in 0..{N} {{ h = (h + (k + 1) * (data[k] % 1000003)) % 1000003 }}\n"
    src += '    print_i64(c"s", s)\n    print_i64(c"count", count)\n    print_i64(c"off", off)\n'
    src += '    print_i64(c"h", (h + 1000003) % 1000003)\n}\n'
    src += "fn main() -> i64 {\n"
    src += f"    run({lit(lo)}, {lit(hi)}, {lit(n)}, {lit(off)}, {lit(count)}, {lit(total)})\n    0\n}}\n"
    return src, model(body, lo, hi, n, off, count, total)


def main() -> int:
    rng = random.Random(int(sys.argv[1]) if len(sys.argv) > 1 else 5)
    failed, proved, traps = [], 0, 0
    with tempfile.TemporaryDirectory() as d:
        for c in range(CASES):
            src_text, want = case(rng)
            src, out, cfile = Path(d, f"c{c}.zc"), Path(d, f"c{c}"), Path(d, f"c{c}.c")
            src.write_text(src_text)
            traps += want is None
            subprocess.run(ZC + [str(src), "--emit-c", str(cfile)], cwd=ROOT, capture_output=True)
            proved += cfile.exists() and "UINT64_C(4294967296)" in cfile.read_text()
            built = subprocess.run(ZC + [str(src), "-o", str(out)], cwd=ROOT, capture_output=True, text=True)
            if built.returncode != 0:
                failed.append(f"case {c}: build failed\n{built.stderr[-900:]}\n{src_text}")
                continue
            run = subprocess.run([str(out)], capture_output=True, text=True)
            if want is None:
                if run.returncode == 0:
                    failed.append(f"case {c}: expected a trap, got {run.stdout!r}\n{src_text}")
            else:
                got = tuple(int(line.split(":")[1]) for line in run.stdout.split("\n") if ":" in line)
                if run.returncode != 0 or got != want:
                    failed.append(f"case {c}: want {want}, got {got} (exit {run.returncode})\n{src_text}")
    for f in failed[:4]:
        print("FAIL", f)
    print(f"{CASES - len(failed)}/{CASES} cases match the model; {proved} loops versioned, {traps} traps")
    if proved < CASES // 3:
        print("FAIL too few loops were versioned for this test to mean anything")
        return 1
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
