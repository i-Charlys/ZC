#!/usr/bin/env python3
"""`for i in lo..hi` over items that each iterate their own number of times runs
several items side by side in vector lanes. Results, and traps, must stay those of
the loop run one item at a time: random loops are compared with a Python model, on
every vector width this machine has."""
import random
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
ZC = [sys.executable, "-B", "-m", "zclang"]
LO, HI = -(2**63), 2**63 - 1
CASES = 24
BUILDS = (["--march", "native"], [], ["--march", "native", "--cc", "clang"])


class Trap(Exception):
    pass


def chk(v):
    if not LO <= v <= HI:
        raise Trap
    return v


def wrap(v):
    return (v - LO) % 2**64 + LO


def tdiv(a, b):
    q = abs(a) // b
    return q if a >= 0 else -q


def trem(a, b):
    return a - tdiv(a, b) * b


# ZC text and the same statement on the state of one item; returns True to break
def s_collatz(s, a, b):
    s["x"] = tdiv(s["x"], 2) if trem(s["x"], 2) == 0 else chk(chk(3 * s["x"]) + 1)


def s_affine(s, a, b):
    s["x"] = chk(chk(s["x"] * a) + b)


def s_y(s, a, b):
    s["y"] = chk(s["y"] + trem(s["x"], 8))


def s_shift(s, a, b):
    s["y"] = (s["y"] >> 1) & 1023


def s_down(s, a, b):
    s["x"] = tdiv(s["x"], 4) if trem(s["x"], 4) == 0 else chk(s["x"] - 1)


def s_mix(s, a, b):
    s["x"] = chk(s["x"] - s["lim"]) if s["x"] > s["lim"] and s["y"] >= 0 else chk(s["x"] + a)


def s_count(s, a, b):
    s["total"] = chk(s["total"] + a)


def s_hash(s, a, b):
    s["h"] = wrap(s["h"] + s["x"] * b)


BREAKS = [
    ("if x == 1 {{ break }}", lambda s, a, b: s["x"] == 1),
    ("if x <= 1 {{ break }}", lambda s, a, b: s["x"] <= 1),
    ("if x > {b} * 1000 || y > {a} * 200 {{ break }}",
     lambda s, a, b: chk(b * 1000) < s["x"] or s["y"] > chk(a * 200)),
    ("if x % 16 == {a} {{ break }}", lambda s, a, b: trem(s["x"], 16) == a),
]
STEPS = [
    ("x = if x % 2 == 0 {{ x / 2 }} else {{ 3 * x + 1 }}", s_collatz),
    ("x = x * {a} + {b}", s_affine),
    ("y += x % 8", s_y),
    ("y = (y >> 1) & 1023", s_shift),
    ("x = if x % 4 == 0 {{ x / 4 }} else {{ x - 1 }}", s_down),
    ("x = if x > lim && y >= 0 {{ x - lim }} else {{ x + {a} }}", s_mix),
    ("total = total + {a}", s_count),
    ("h = h +% x *% {b}", s_hash),
]
POSTS = [
    ("total += {a}", lambda s, a, b: s.update(total=chk(s["total"] + a))),
    ("h = h +% (x +% y *% {b})", lambda s, a, b: s.update(h=wrap(s["h"] + s["x"] + s["y"] * b))),
]


def model(lo, hi, rounds, lim, start, inner, post, init):
    s = {"total": start, "h": 0, "lim": lim}
    try:
        for i in range(lo, hi):
            s["x"], s["y"] = init(i), 0
            for _ in range(rounds):
                stop = False
                for step, a, b, is_break in inner:
                    r = step(s, a, b)
                    if is_break and r:
                        stop = True
                        break
                if stop:
                    break
            for step, a, b in post:
                step(s, a, b)
    except Trap:
        return None
    return s["total"], s["h"]


def lit(v):
    return str(v) if v >= 0 else "(0 - %d)" % -v


def case(rng):
    inner, text = [], []
    brk, fn = rng.choice(BREAKS)
    a, b = rng.randint(1, 9), rng.randint(1, 1000)
    inner.append((fn, a, b, True))
    text.append("            " + brk.format(a=a, b=b))
    steps = [rng.choice(STEPS) for _ in range(rng.randint(1, 3))]
    if not any(t.startswith("x =") for t, _ in steps):
        steps.insert(0, STEPS[0])
    for zc, step in steps:
        a, b = rng.randint(1, 5), rng.randint(0, 9)
        inner.append((step, a, b, False))
        text.append("            " + zc.format(a=a, b=b))
    post, post_text = [], []
    for zc, step in rng.sample(POSTS, rng.randint(0, 2)):
        a, b = rng.randint(1, 5), rng.randint(1, 9)
        post.append((step, a, b))
        post_text.append("        " + zc.format(a=a, b=b))
    lo = rng.choice([1, 1, 0, -50, 1000, 2**20, 2**31 - 400])
    hi = lo + rng.choice([0, 5, 31, 32, 33, 100, 1000])
    rounds = rng.choice([64, 65, 200, 1000])
    lim = rng.choice([1, 7, 1000])
    start = rng.choice([0, 0, 17, -5, HI - 3000, HI - 100000])
    kind = rng.choice(["i", "3 * i + 1", "i * i"])
    init = {"i": lambda i: i, "3 * i + 1": lambda i: 3 * i + 1, "i * i": lambda i: i * i}[kind]
    src = 'import "std/io"\n\nfn run(lo: i64, hi: i64, lim: i64, total0: i64) {\n'
    src += "    total := total0\n    h := 0\n    for i in lo..hi {\n"
    src += f"        x := {kind}\n        y := 0\n"
    src += f"        for _k in 0..{rounds} {{\n" + "\n".join(text) + "\n        }\n"
    src += "".join(line + "\n" for line in post_text)
    src += "    }\n"
    src += '    print_i64(c"total", total)\n    print_i64(c"h", h)\n}\n'
    src += f"fn main() -> i64 {{\n    run({lit(lo)}, {lit(hi)}, {lit(lim)}, {lit(start)})\n    0\n}}\n"
    return src, model(lo, hi, rounds, lim, start, inner, post, init)


def main() -> int:
    rng = random.Random(int(sys.argv[1]) if len(sys.argv) > 1 else 3)
    failed, grouped, traps, runs = [], 0, 0, 0
    with tempfile.TemporaryDirectory() as d:
        for n in range(CASES):
            src_text, want = case(rng)
            src = Path(d, f"c{n}.zc")
            src.write_text(src_text)
            traps += want is None
            for b, flags in enumerate(BUILDS):
                if "clang" in flags and not Path("/usr/bin/clang").exists():
                    continue
                out, cfile = Path(d, f"c{n}_{b}"), Path(d, f"c{n}.c")
                if b == 0:
                    subprocess.run(ZC + [str(src), "--emit-c", str(cfile)], cwd=ROOT, capture_output=True)
                    grouped += cfile.exists() and "zc_refill_1(" in cfile.read_text()
                built = subprocess.run(ZC + [str(src), "-o", str(out)] + flags, cwd=ROOT,
                                       capture_output=True, text=True)
                if built.returncode != 0:
                    failed.append(f"case {n} {flags}: build failed\n{built.stderr[-900:]}\n{src_text}")
                    break
                run = subprocess.run([str(out)], capture_output=True, text=True, timeout=120)
                runs += 1
                if want is None:
                    if run.returncode == 0:
                        failed.append(f"case {n} {flags}: expected a trap, got {run.stdout!r}\n{src_text}")
                else:
                    got = tuple(int(line.split(":")[1]) for line in run.stdout.split("\n") if ":" in line)
                    if run.returncode != 0 or got != want:
                        failed.append(f"case {n} {flags}: want {want}, got {got} (exit {run.returncode})\n{src_text}")
    for f in failed[:4]:
        print("FAIL", f)
    print(f"{runs} runs, {len(failed)} wrong; {grouped}/{CASES} loops grouped in lanes, {traps} trapping programs")
    if grouped < CASES // 2:
        print("FAIL too few loops were grouped for this test to mean anything")
        return 1
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
