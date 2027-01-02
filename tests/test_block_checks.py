#!/usr/bin/env python3
"""A scalar loop tests for overflow once every K rounds while its variables are small,
and at every operation otherwise. Results and traps must stay those of the loop read
one operation at a time: random bodies and starting values are compared with a Python
model, around the limits of both copies."""
import random
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
ZC = [sys.executable, "-B", "-m", "zclang"]
LO, HI = -(2**63), 2**63 - 1
CASES = 80


class Trap(Exception):
    pass


class Leave(Exception):
    def __init__(self, brk):
        self.brk = brk


def chk(v):
    if not LO <= v <= HI:
        raise Trap
    return v


def div2(v):
    return -(-v // 2) if v < 0 else v // 2


def rem(v, c):
    return -((-v) % c) if v < 0 else v % c


def leave(brk):
    raise Leave(brk)


def collatz(s, a, b):
    s["x"] = div2(s["x"]) if rem(s["x"], 2) == 0 else chk(chk(3 * s["x"]) + 1)


# ZC text and the same statement as a Python step; `{a}` and `{b}` are constants
STATEMENTS = [
    ("x = if x % 2 == 0 {{ x / 2 }} else {{ 3 * x + 1 }}", collatz),
    ("x = x * {a} + {b}", lambda s, a, b: s.update(x=chk(chk(s["x"] * a) + b))),
    ("x = x - {b}", lambda s, a, b: s.update(x=chk(s["x"] - b))),
    ("t = t + 1", lambda s, a, b: s.update(t=chk(s["t"] + 1))),
    ("t += x", lambda s, a, b: s.update(t=chk(s["t"] + s["x"]))),
    ("t = t + k * {a}", lambda s, a, b: s.update(t=chk(s["t"] + chk(s["k"] * a)))),
    ("y = y - t % 1000", lambda s, a, b: s.update(y=chk(s["y"] - rem(s["t"], 1000)))),
    ("y = y + x / {a} * {b}", lambda s, a, b: s.update(y=chk(s["y"] + chk(int(abs(s["x"]) // a) * (1 if s["x"] >= 0 else -1) * b)))),
    ("if x == 1 {{ break }}", lambda s, a, b: leave(True) if s["x"] == 1 else None),
    ("if t % 7 == 3 {{ t = t + 2\n            continue }}",
     lambda s, a, b: (s.update(t=chk(s["t"] + 2)), leave(False)) if rem(s["t"], 7) == 3 else None),
    ("if x > {b} {{ x = x - {b} }} else {{ y = y + {a} }}",
     lambda s, a, b: s.update(x=chk(s["x"] - b)) if s["x"] > b else s.update(y=chk(s["y"] + a))),
]


def model(body, start, rounds):
    s = dict(start)
    try:
        for k in range(rounds):
            s["k"] = k
            try:
                for step, a, b in body:
                    step(s, a, b)
            except Leave as e:
                if e.brk:
                    break
    except Trap:
        return None
    return s["x"], s["t"], s["y"]


def lit(v):
    return "(-9223372036854775807 - 1)" if v == LO else str(v) if v >= 0 else "(0 - %d)" % -v


def start_value(rng):
    base = rng.choice([0, 1, 27, 1000, 2**31, 2**32, 2**37, 214264218564, 2**53, HI // 27, HI // 3, HI - 40, HI])
    v = base + rng.randint(-2, 2)
    return max(LO, min(HI, v if rng.random() < 0.7 else -v))


def case(rng):
    body, text = [], []
    for _ in range(rng.randint(1, 4)):
        zc, step = rng.choice(STATEMENTS)
        a, b = rng.randint(1, 9), rng.randint(1, 1000)
        text.append("        " + zc.format(a=a, b=b))
        body.append((step, a, b))
    start = {n: start_value(rng) for n in "xty"}
    rounds = rng.choice([1, 15, 16, 17, 63, 64, 65, 1000])
    src = 'import "std/io"\n\nfn run(x0: i64, t0: i64, y0: i64) {\n'
    src += "    x := x0\n    t := t0\n    y := y0\n"
    src += f"    for k in 0..{rounds} {{\n" + "\n".join(text) + "\n    }\n"
    src += '    print_i64(c"x", x)\n    print_i64(c"t", t)\n    print_i64(c"y", y)\n}\n'
    src += "fn main() -> i64 {\n"
    src += f"    run({lit(start['x'])}, {lit(start['t'])}, {lit(start['y'])})\n    0\n}}\n"
    return src, model(body, start, rounds)


def main() -> int:
    rng = random.Random(1)
    failed, versioned, traps = [], 0, 0
    with tempfile.TemporaryDirectory() as d:
        for n in range(CASES):
            src_text, want = case(rng)
            src, out, cfile = Path(d, f"c{n}.zc"), Path(d, f"c{n}"), Path(d, f"c{n}.c")
            src.write_text(src_text)
            built = subprocess.run(ZC + [str(src), "-o", str(out), "--emit-c", str(cfile)],
                                   cwd=ROOT, capture_output=True, text=True)
            if built.returncode == 0 and not out.exists():
                built = subprocess.run(ZC + [str(src), "-o", str(out)], cwd=ROOT, capture_output=True, text=True)
            if built.returncode != 0:
                failed.append(f"case {n}: build failed\n{built.stderr[-800:]}\n{src_text}")
                continue
            versioned += "zc_round" in cfile.read_text()
            run = subprocess.run([str(out)], capture_output=True, text=True)
            if want is None:
                traps += 1
                if run.returncode == 0:
                    failed.append(f"case {n}: expected a trap, got {run.stdout!r}\n{src_text}")
            else:
                got = tuple(int(line.split(":")[1]) for line in run.stdout.split("\n") if ":" in line)
                if run.returncode != 0 or got != want:
                    failed.append(f"case {n}: want {want}, got {got} (exit {run.returncode})\n{src_text}")
    for f in failed[:5]:
        print("FAIL", f)
    print(f"{CASES - len(failed)}/{CASES} cases match the model; {versioned} loops tested by block, {traps} traps")
    if versioned < CASES // 3:
        print("FAIL too few loops were versioned for this test to mean anything")
        return 1
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
