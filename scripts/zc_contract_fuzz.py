#!/usr/bin/env python3
"""Check the contract verifier's verdicts by running the programs.

Random functions with `ensures` / `invariant` / `decreases` are executed by a
small reference interpreter, then compiled with `zc` and run. The verifier and
the code generator are both treated as untrusted:

  * a contract that is false on the tested input must be rejected at compile
    time or trap at run time      -> otherwise UNSOUND
  * when every contract is true, the binary must not trap and must return the
    interpreter's value           -> otherwise FALSE_TRAP / WRONG_VALUE

Usage: python3 scripts/zc_contract_fuzz.py [--count N] [--seed S] [--jobs J]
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
INPUTS = (0, 1, 2, 3, 5, 9)


# ---------------------------------------------------------------- generator


class Gen:
    """Statements are tuples; the same tree is printed as ZC and interpreted."""

    def __init__(self, rng: random.Random) -> None:
        self.rng = rng
        self.loop_id = 0

    def const(self) -> int:
        return self.rng.choice((0, 1, 2, 3, 5, 7, 8, 100))

    def var(self) -> str:
        return self.rng.choice(("j", "k"))

    def cond(self, names: tuple[str, ...]) -> tuple:
        v = self.rng.choice(names)
        return (self.rng.choice(("<", "<=", "==", "!=", ">", ">=")), v, self.const())

    def stmts(self, depth: int, loops: list[str], names: tuple[str, ...]) -> list:
        return [self.stmt(depth, loops, names) for _ in range(self.rng.randint(1, 3))]

    def stmt(self, depth: int, loops: list[str], names: tuple[str, ...]) -> tuple:
        r = self.rng
        kinds = ["set", "set", "inc"]
        if depth < 2:
            kinds += ["if", "if", "if"]
        if depth < 2 and len(loops) < 2:
            kinds += ["while", "for"]
        if loops:
            kinds += ["break", "continue", "break"]
        if depth < 2:
            kinds += ["defer"]
        if depth > 0:
            # Directly in the enclosing block, which may be a loop body.
            kinds += ["bare_defer", "shadow"]
        kind = r.choice(kinds)
        if kind == "set":
            return ("set", self.var(), self.const())
        if kind == "inc":
            return ("inc", self.var())
        if kind == "if":
            other = self.stmts(depth + 1, loops, names) if r.random() < 0.4 else []
            return ("if", self.cond(names), self.stmts(depth + 1, loops, names), other)
        if kind in ("break", "continue"):
            label = None
            if len(loops) > 1 and r.random() < 0.4:
                label = loops[0]
            return (kind, label)
        if kind == "bare_defer":
            return ("defer", ("set", self.var(), self.const()))
        if kind == "shadow":
            return ("shadow", self.var(), self.const())
        if kind == "defer":
            return ("block", [("defer", ("set", self.var(), self.const()))] + self.stmts(depth + 1, loops, names))
        self.loop_id += 1
        label = f"l{self.loop_id}"
        iv = f"i{self.loop_id}"
        n = r.randint(1, 4)
        inner = names + (iv,)
        body = self.stmts(depth + 1, loops + [label], inner)
        invs = []
        if r.random() < 0.6:
            invs.append(self.invariant(iv, n))
        if kind == "for":
            return ("for", label, iv, n, invs, body)
        dec = None
        if r.random() < 0.35:
            dec = r.choice((("sub", n, iv), ("sub", n + 3, iv), ("var", "j"), ("var", iv)))
        # Sometimes the exit condition is not just the counter: after the loop
        # the verifier may only assume its negation if nothing else left it.
        return ("while", label, iv, n, invs, dec, body)

    def invariant(self, iv: str, n: int) -> tuple:
        r = self.rng
        pick = r.randrange(3)
        if pick == 0:
            return ("<=", iv, n)
        if pick == 1:
            return ("<=", self.var(), r.choice((0, 1, 3, 8, 100, 200)))
        return ("==", self.var(), r.choice((0, 1, 2)))

    def function(self) -> dict:
        body = [("let", "j", 0), ("let", "k", 0)]
        names = ("x", "j", "k")
        body += self.stmts(0, [], names)
        if self.rng.random() < 0.8:
            self.loop_id += 1
            label, iv = f"l{self.loop_id}", f"i{self.loop_id}"
            n = self.rng.randint(1, 4)
            inv = [self.invariant(iv, n)] if self.rng.random() < 0.7 else []
            body.append(("while", label, iv, n, inv, None, self.stmts(1, [label], names + (iv,))))
        ret = self.var()
        post = (self.rng.choice(("<=", "<=", "<", ">=", "==")), "result", self.rng.choice((0, 1, 2, 3, 8, 100, 200)))
        return {"body": body, "ret": ret, "post": post}


# ---------------------------------------------------------------- printer


def show_cond(c: tuple) -> str:
    return f"{c[1]} {c[0]} {c[2]}"


def show(s: tuple, ind: str) -> list[str]:
    inner = ind + "    "
    k = s[0]
    if k in ("let", "shadow"):
        return [f"{ind}let mut {s[1]}: u32 = {s[2]}"]
    if k == "set":
        return [f"{ind}{s[1]} = {s[2]}"]
    if k == "inc":
        return [f"{ind}{s[1]} += 1"]
    if k in ("break", "continue"):
        return [f"{ind}{k}" + (f" {s[1]}" if s[1] else "")]
    if k == "if":
        out = [f"{ind}if {show_cond(s[1])} {{"]
        out += [ln for t in s[2] for ln in show(t, inner)]
        if s[3]:
            out.append(f"{ind}}} else {{")
            out += [ln for t in s[3] for ln in show(t, inner)]
        return out + [f"{ind}}}"]
    if k == "block":
        return [f"{ind}{{"] + [ln for t in s[1] for ln in show(t, inner)] + [f"{ind}}}"]
    if k == "defer":
        return [f"{ind}defer {{"] + show(s[1], inner) + [f"{ind}}}"]
    if k == "for":
        _, label, iv, n, invs, body = s
        head = f"{ind}{label}: for {iv} in 0..{n}"
        head += "".join(f" invariant({show_cond(c)})" for c in invs)
        return [head + " {"] + [ln for t in body for ln in show(t, inner)] + [f"{ind}}}"]
    if k == "while":
        _, label, iv, n, invs, dec, body = s
        head = f"{ind}{label}: while {iv} < {n}"
        head += "".join(f" invariant({show_cond(c)})" for c in invs)
        if dec:
            head += f" decreases({dec[1]} - {dec[2]})" if dec[0] == "sub" else f" decreases({dec[1]})"
        out = [f"{ind}let mut {iv}: u32 = 0", head + " {", f"{inner}{iv} += 1"]
        return out + [ln for t in body for ln in show(t, inner)] + [f"{ind}}}"]
    raise AssertionError(k)


def render(fn: dict, x: int) -> str:
    op, _, c = fn["post"]
    lines = [
        'extern "C" {',
        "    fn zc_input() -> u32",
        "    fn zc_output(r: u32)",
        "}",
        "fn f(x: u32) -> u32",
        f"    ensures(result {op} {c})",
        "{",
    ]
    for s in fn["body"]:
        lines += show(s, "    ")
    lines += [f"    return {fn['ret']}", "}", "fn main() -> i32 {", "    zc_output(f(zc_input()))", "    return 0", "}"]
    return "\n".join(lines) + "\n"


# ---------------------------------------------------------------- reference semantics


class Violation(Exception):
    pass


class Jump(Exception):
    def __init__(self, kind: str, label: str | None) -> None:
        self.kind, self.label = kind, label


class Overflow(Exception):
    pass


OPS = {
    "<": lambda a, b: a < b,
    "<=": lambda a, b: a <= b,
    "==": lambda a, b: a == b,
    "!=": lambda a, b: a != b,
    ">": lambda a, b: a > b,
    ">=": lambda a, b: a >= b,
}


def holds(c: tuple, env: dict) -> bool:
    return OPS[c[0]](env[c[1]], c[2])


def run_block(stmts: list, env: dict) -> None:
    deferred: list = []
    outer: dict = {}
    try:
        for s in stmts:
            if s[0] == "defer":
                deferred.append((s[1], s[1][1] in outer))
            elif s[0] == "shadow":
                outer.setdefault(s[1], env[s[1]])
                env[s[1]] = s[2]
            else:
                run(s, env)
    finally:
        # A `defer` writes the variable that was in scope where it was written.
        for d, on_inner in reversed(deferred):
            if d[1] in outer and not on_inner:
                outer[d[1]] = d[2]
            else:
                run(d, env)
        env.update(outer)


def run_body(body: list, env: dict, label: str) -> bool:
    """One iteration. False if the loop must stop."""
    try:
        run_block(body, env)
    except Jump as j:
        if j.label not in (None, label):
            raise
        return j.kind == "continue"
    return True


def measure(dec: tuple, env: dict) -> int:
    return env_value(dec[1], env) - env_value(dec[2], env) if dec[0] == "sub" else env[dec[1]]


def env_value(v: object, env: dict) -> int:
    return env[v] if isinstance(v, str) else int(v)  # type: ignore[arg-type]


def run(s: tuple, env: dict) -> None:
    k = s[0]
    if k in ("let", "set"):
        env[s[1]] = s[2]
    elif k == "inc":
        env[s[1]] += 1
        if env[s[1]] > 0xFFFFFFFF:
            raise Overflow
    elif k in ("break", "continue"):
        raise Jump(k, s[1])
    elif k == "if":
        run_block(s[2] if holds(s[1], env) else s[3], env)
    elif k == "block":
        run_block(s[1], env)
    elif k == "for":
        _, label, iv, n, invs, body = s
        i = 0
        while True:
            env[iv] = i
            if not all(holds(c, env) for c in invs):
                raise Violation("invariant")
            if i >= n or not run_body(body, env, label):
                break
            i += 1
    elif k == "while":
        _, label, iv, n, invs, dec, body = s
        env[iv] = 0
        before = None
        while True:
            if not all(holds(c, env) for c in invs):
                raise Violation("invariant")
            if not env[iv] < n:
                break
            if dec:
                # Compared at the start of each iteration: that is what ends a loop.
                now = measure(dec, env)
                if now < 0 or (before is not None and not now < before):
                    raise Violation("decreases")
                before = now
            env[iv] += 1
            if not run_body(body, env, label):
                break


def truth(fn: dict, x: int) -> tuple[str, int]:
    env = {"x": x}
    try:
        run_block(fn["body"], env)
        result = env[fn["ret"]]
        if not OPS[fn["post"][0]](result, fn["post"][2]):
            return "ensures", result
    except Violation as v:
        return str(v), 0
    except Overflow:
        return "overflow", 0
    return "ok", result


# ---------------------------------------------------------------- driver

HOST_C = """#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
uint32_t zc_input(void) { const char *s = getenv("ZC_X"); return s ? (uint32_t)strtoul(s, 0, 10) : 0u; }
void zc_output(uint32_t r) { printf("%u\\n", r); fflush(stdout); }
"""


def one(seed: int) -> tuple[int, str, str]:
    rng = random.Random(seed)
    fn = Gen(rng).function()
    src = render(fn, 0)
    with tempfile.TemporaryDirectory(prefix="zc_fz_") as td:
        d = Path(td)
        (d / "p.zc").write_text(src)
        (d / "h.c").write_text(HOST_C)
        cc = subprocess.run(
            [str(ZC), str(d / "p.zc"), str(d / "h.c"), "-o", str(d / "p")],
            capture_output=True, text=True, timeout=120,
        )
        if cc.returncode != 0:
            if "Traceback" in cc.stderr or "E6003" in cc.stderr:
                return seed, "CRASH", cc.stderr[-600:] + src
            return seed, "rejected", ""
        status = "ran"
        for x in INPUTS:
            want, value = truth(fn, x)
            if want == "overflow":
                continue
            got = subprocess.run([str(d / "p")], env={"ZC_X": str(x)}, capture_output=True, text=True, timeout=10)
            if want != "ok":
                if got.returncode == 0:
                    return seed, "UNSOUND", f"x={x}: `{want}` is false but the binary printed {got.stdout.strip()}\n{src}"
            elif got.returncode != 0:
                return seed, "FALSE_TRAP", f"x={x}: expected {value}, got {got.stderr.strip()[-200:]}\n{src}"
            elif got.stdout.strip() != str(value):
                return seed, "WRONG_VALUE", f"x={x}: expected {value}, got {got.stdout.strip()}\n{src}"
        return seed, status, ""


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--count", type=int, default=300)
    ap.add_argument("--seed", type=int, default=1)
    ap.add_argument("--jobs", type=int, default=8)
    ap.add_argument("--show", type=int, default=1, help="examples to print per finding kind")
    args = ap.parse_args()
    tally: dict[str, int] = {}
    examples: dict[str, list[tuple[int, str]]] = {}
    with concurrent.futures.ThreadPoolExecutor(args.jobs) as ex:
        for seed, kind, detail in ex.map(one, range(args.seed, args.seed + args.count)):
            tally[kind] = tally.get(kind, 0) + 1
            if detail:
                examples.setdefault(kind, []).append((seed, detail))
    print(f"{args.count} programs: " + ", ".join(f"{k}={v}" for k, v in sorted(tally.items())))
    for kind, found in sorted(examples.items()):
        for seed, detail in sorted(found, key=lambda p: len(p[1]))[: args.show]:
            print(f"--- {kind} (seed {seed})\n{detail}")
    return 1 if examples else 0


if __name__ == "__main__":
    sys.exit(main())
