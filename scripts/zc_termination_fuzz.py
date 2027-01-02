#!/usr/bin/env python3
"""Check that a `while` loop accepted without `decreases` really stops.

Random loops with no annotation are interpreted with ZC's wrapping unsigned
arithmetic, then compiled with `zc`. A loop that provably runs forever on some
input (its state repeats) must be rejected at compile time. An accepted program
must also stop and return the interpreter's value.

With `--guard` each loop carries `decreases(_)`: it must then trap exactly when
the run never ends.

Usage: python3 scripts/zc_termination_fuzz.py [--count N] [--seed S] [--jobs J] [--guard]
Exit code 1 if any finding.
"""

from __future__ import annotations

import argparse
import concurrent.futures
import random
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
ZC = ROOT / "bin" / "zc"
STEPS = 5000
NAMES = ("a", "b")


def generate(rng: random.Random) -> dict:
    width = rng.choice((32, 32, 64, 8))
    const = lambda: rng.choice((0, 1, 2, 3, 5, 8))
    var = lambda: rng.choice(NAMES)

    def cond() -> tuple:
        lhs = var()
        rhs = rng.choice((var(), const(), 0))
        return (rng.choice(("<", "<=", ">", ">=", "!=")), lhs, rhs)

    def update() -> tuple:
        v = var()
        kind = rng.choice(("+=", "-=", "+=", "-=", "/=", "%=", ">>=", "clear", "set"))
        if kind == "clear":
            return ("clear", v)
        if kind == "set":
            return ("set", v, rng.choice((var(), const())))
        if kind in ("/=", "%="):
            return (kind, v, rng.choice((var(), 2, 3)))
        if kind == ">>=":
            return (kind, v, rng.choice((1, 2)))
        return (kind, v, rng.choice((1, 1, 1, 2, 3, var())))

    def body() -> list:
        out = []
        for _ in range(rng.randint(1, 2)):
            if rng.random() < 0.3:
                out.append(("if", cond(), [update()], [update()] if rng.random() < 0.7 else []))
            else:
                out.append(update())
        if rng.random() < 0.15:
            out.insert(rng.randrange(len(out) + 1), ("if", cond(), [(rng.choice(("break", "continue")),)], []))
        return out

    conds = [cond()]
    if rng.random() < 0.15:
        conds.append(cond())
    init = {"a": rng.choice(("x", "x", "y", const())), "b": rng.choice(("y", "y", "x", const()))}
    return {"width": width, "init": init, "conds": conds, "body": body()}


# ---------------------------------------------------------------- printer


def show(s: tuple, ind: str) -> list[str]:
    k = s[0]
    if k in ("break", "continue"):
        return [f"{ind}{k}"]
    if k == "clear":
        return [f"{ind}{s[1]} &= {s[1]} - 1"]
    if k == "set":
        return [f"{ind}{s[1]} = {s[2]}"]
    if k == "if":
        out = [f"{ind}if {s[1][1]} {s[1][0]} {s[1][2]} {{"]
        out += [ln for t in s[2] for ln in show(t, ind + "    ")]
        if s[3]:
            out.append(f"{ind}}} else {{")
            out += [ln for t in s[3] for ln in show(t, ind + "    ")]
        return out + [f"{ind}}}"]
    return [f"{ind}{s[1]} {k} {s[2]}"]


def render(p: dict, guard: bool = False) -> str:
    ty = f"u{p['width']}"
    cond = " and ".join(f"{c[1]} {c[0]} {c[2]}" for c in p["conds"])
    lines = [
        'extern "C" {',
        "    fn zc_input(i: u32) -> u64",
        "    fn zc_output(r: u64)",
        "}",
        f"fn f(x: {ty}, y: {ty}) -> u64 {{",
        f"    let mut a: {ty} = {p['init']['a']}",
        f"    let mut b: {ty} = {p['init']['b']}",
        f"    while {cond}{' decreases(_)' if guard else ''} {{",
    ]
    for s in p["body"]:
        lines += show(s, "        ")
    lines += [
        "    }",
        "    return (a as u64) *% 1000003 +% (b as u64)",
        "}",
        "fn main() -> i32 {",
        f"    zc_output(f(zc_input(0) as {ty}, zc_input(1) as {ty}))",
        "    return 0",
        "}",
    ]
    return "\n".join(lines) + "\n"


# ---------------------------------------------------------------- reference semantics


class Trap(Exception):
    pass


class Jump(Exception):
    pass


OPS = {
    "<": lambda a, b: a < b,
    "<=": lambda a, b: a <= b,
    ">": lambda a, b: a > b,
    ">=": lambda a, b: a >= b,
    "!=": lambda a, b: a != b,
}


def val(v: object, env: dict) -> int:
    return env[v] if isinstance(v, str) else int(v)  # type: ignore[arg-type]


def holds(c: tuple, env: dict) -> bool:
    return OPS[c[0]](val(c[1], env), val(c[2], env))


def step(s: tuple, env: dict, mask: int) -> None:
    k = s[0]
    if k in ("break", "continue"):
        raise Jump(k)
    if k == "if":
        for t in s[2] if holds(s[1], env) else s[3]:
            step(t, env, mask)
        return
    v = s[1]
    if k == "clear":
        env[v] = env[v] & ((env[v] - 1) & mask)
        return
    n = val(s[2], env)
    if k == "set":
        env[v] = n
    elif k in ("+=", "-="):
        raw = env[v] + n if k == "+=" else env[v] - n
        env["wrapped"] |= raw != raw & mask
        env[v] = raw & mask
    elif k == ">>=":
        env[v] >>= n
    elif n == 0:
        raise Trap
    elif k == "/=":
        env[v] //= n
    else:
        env[v] %= n


def truth(p: dict, x: int, y: int) -> tuple[str, int, bool]:
    """Outcome, value, and whether an addition or subtraction wrapped."""
    mask = (1 << p["width"]) - 1
    start = {"x": x & mask, "y": y & mask}
    env = {n: val(p["init"][n], start) for n in NAMES}
    env["wrapped"] = False
    result = lambda: (env["a"] * 1000003 + env["b"]) % (1 << 64)
    seen: set = set()
    try:
        for _ in range(STEPS):
            if not all(holds(c, env) for c in p["conds"]):
                return "ok", result(), env["wrapped"]
            state = (env["a"], env["b"])
            if state in seen:
                return "forever", 0, env["wrapped"]
            seen.add(state)
            try:
                for s in p["body"]:
                    step(s, env, mask)
            except Jump as j:
                if j.args[0] == "break":
                    return "ok", result(), env["wrapped"]
    except Trap:
        return "trap", 0, env["wrapped"]
    return "unknown", 0, env["wrapped"]


# ---------------------------------------------------------------- driver

HOST_C = """#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
uint64_t zc_input(uint32_t i) { const char *s = getenv(i ? "ZC_Y" : "ZC_X"); return s ? strtoull(s, 0, 10) : 0u; }
void zc_output(uint64_t r) { printf("%llu\\n", (unsigned long long)r); fflush(stdout); }
"""

TOP = (1 << 64) - 1
INPUTS = ((0, 0), (1, 0), (0, 1), (1, 1), (3, 9), (9, 3), (5, 5), (TOP, TOP), (TOP - 1, TOP), (TOP, 1), (2, TOP), (100, 7))


def one(seed: int, guard: bool = False) -> tuple[int, str, str]:
    p = generate(random.Random(seed))
    src = render(p, guard)
    with tempfile.TemporaryDirectory(prefix="zc_tz_") as td:
        d = Path(td)
        (d / "p.zc").write_text(src)
        (d / "h.c").write_text(HOST_C)
        cc = subprocess.run(
            [str(ZC), str(d / "p.zc"), str(d / "h.c"), "-o", str(d / "p")],
            capture_output=True, text=True, timeout=300,
        )
        truths = [(x, y, *truth(p, x, y)) for x, y in INPUTS]
        forever = [(x, y) for x, y, w, _, _ in truths if w == "forever"]
        if cc.returncode != 0:
            if "Traceback" in cc.stderr or "E6003" in cc.stderr:
                return seed, "CRASH", cc.stderr[-600:] + src
            return seed, "rejected_endless" if forever else "rejected_but_stops", ""
        guarded = 0
        for x, y, want, value, wrapped in truths:
            if want == "unknown":
                continue
            try:
                got = subprocess.run(
                    [str(d / "p")], env={"ZC_X": str(x), "ZC_Y": str(y)}, capture_output=True, text=True, timeout=10
                )
            except subprocess.TimeoutExpired:
                return seed, "NONTERMINATION", f"(x,y)=({x},{y}) still running after 10 s\n{src}"
            # With `decreases(_)`, an endless run must trap and no other run may.
            if "loop repeats a state failed" in got.stderr:
                if want != "forever":
                    return seed, "FALSE_TRAP", f"(x,y)=({x},{y}): {want} {value}\n{src}"
                guarded += 1
                continue
            # A counter the compiler relied on may not turn back: the program
            # traps, also in the odd case where it would have stopped later.
            if "loop counter progress failed" in got.stderr and wrapped:
                guarded += 1
                continue
            if want == "ok" and (got.returncode != 0 or got.stdout.strip() != str(value)):
                return seed, "WRONG", f"(x,y)=({x},{y}): expected {value}, got {got.returncode} {got.stdout}{got.stderr[-200:]}\n{src}"
        return seed, "accepted_with_trap" if guarded else "accepted", ""


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--count", type=int, default=300)
    ap.add_argument("--seed", type=int, default=1)
    ap.add_argument("--jobs", type=int, default=8)
    ap.add_argument("--guard", action="store_true", help="write `decreases(_)` on every loop")
    ap.add_argument("--show", type=int, default=1, help="examples to print per finding kind")
    args = ap.parse_args()
    tally: dict[str, int] = {}
    examples: dict[str, list[tuple[int, str]]] = {}
    with concurrent.futures.ThreadPoolExecutor(args.jobs) as ex:
        for seed, kind, detail in ex.map(lambda n: one(n, args.guard), range(args.seed, args.seed + args.count)):
            tally[kind] = tally.get(kind, 0) + 1
            if detail:
                examples.setdefault(kind, []).append((seed, detail))
    print(f"{args.count} programs: " + ", ".join(f"{k}={v}" for k, v in sorted(tally.items())))
    for kind, found in sorted(examples.items()):
        for seed, detail in sorted(found, key=lambda q: len(q[1]))[: args.show]:
            print(f"--- {kind} (seed {seed})\n{detail}")
    return 1 if examples else 0


if __name__ == "__main__":
    sys.exit(main())
