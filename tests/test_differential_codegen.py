#!/usr/bin/env python3
"""Differential check of the compiled program against a reference interpreter.

Random integer programs (checked signed arithmetic, wrapping unsigned arithmetic,
saturating ops, fixed arrays, `for`/`while` loops with `stop`/`next`, range guards,
0/1 induction counters) are generated from a seed. A small Python interpreter gives
the expected output, including where the program must trap (signed overflow, division
by zero, out-of-bounds index). The compiled program must match, and on Linux a second
ASan+UBSan build of the same C must not report anything, so a wrongly removed overflow
or bounds check is visible even when the output looks right.

CI runs a fixed set of seeds. To hunt for more:

    python3 -B tests/test_differential_codegen.py --start 10000 --count 500 --cc clang
"""
from __future__ import annotations

import argparse
import os
import pathlib
import random
import shutil
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor

ROOT = pathlib.Path(__file__).resolve().parent.parent
ZC_BIN = ROOT / "bin" / "zc"
FFI = ROOT / "csrc" / "zclang_ffi_helpers.c"

TYPES = {"i64": (True, 64), "i32": (True, 32), "u32": (False, 32), "u64": (False, 64), "u8": (False, 8), "i16": (True, 16)}


def bounds(t: str) -> tuple[int, int]:
    signed, w = TYPES[t]
    return (-(1 << (w - 1)), (1 << (w - 1)) - 1) if signed else (0, (1 << w) - 1)


def wrap(v: int, t: str) -> int:
    signed, w = TYPES[t]
    v &= (1 << w) - 1
    if signed and v >= 1 << (w - 1):
        v -= 1 << w
    return v


class Trap(Exception):
    pass


class Jump(Exception):
    pass


class Gen:
    def __init__(self, seed: int) -> None:
        self.r = random.Random(seed)
        self.n_loops = 0

    # Expressions are tuples; every expression has exactly one type.
    def const(self, t: str):
        lo, hi = bounds(t)
        r = self.r
        k = r.random()
        if k < 0.68:
            v = r.randint(0, 9)
        elif k < 0.85:
            v = r.randint(0, 300)
        elif k < 0.94:
            v = -r.randint(1, 20)
        elif k < 0.965:
            v = hi - r.randint(0, 40)
        elif k < 0.985:
            v = hi // r.randint(2, 9)
        else:
            v = lo + r.randint(1, 40)
        v = max(lo + (1 if lo < 0 else 0), min(hi, v))
        return ("lit", t, v)

    def leaf(self, t: str, env):
        names = [n for n, ty in env["vars"].items() if ty == t]
        if names and self.r.random() < 0.7:
            return ("var", t, self.r.choice(names))
        arrs = [(n, ty, ln) for n, (ty, ln) in env["arrs"].items() if ty == t]
        if arrs and self.r.random() < 0.4:
            n, ty, ln = self.r.choice(arrs)
            return ("idx", t, n, self.index(ln, env))
        return self.const(t)

    def index(self, ln: int, env):
        r = self.r
        ivs = env["ivs"]
        k = r.random()
        if ivs and k < 0.55:
            iv = ("var", "i64", r.choice(ivs))
            k2 = r.random()
            if k2 < 0.5:
                return iv
            off = ("lit", "i64", r.randint(1, 3))
            return ("bin", "i64", "+" if k2 < 0.75 else "-", iv, off)
        names = [n for n, ty in env["vars"].items() if ty == "i64"]
        if names and k < 0.70:
            return ("bin", "i64", "&", ("var", "i64", r.choice(names)), ("lit", "i64", (1 << r.randint(1, 3)) - 1))
        if names and k < 0.78:
            return ("var", "i64", r.choice(names))
        return ("lit", "i64", r.randint(0, ln - 1))

    def expr(self, t: str, env, depth: int = 0):
        r = self.r
        if depth >= 2 or r.random() < 0.4:
            return self.leaf(t, env)
        k = r.random()
        if k < 0.07:
            return ("call", t, r.choice(["min", "max"]), [self.expr(t, env, depth + 1), self.expr(t, env, depth + 1)])
        if k < 0.10:
            lo_e = ("lit", t, r.randint(0, 5))
            return ("call", t, "clamp", [self.expr(t, env, depth + 1), lo_e, ("lit", t, r.randint(5, 100))])
        if k < 0.15:
            return ("bin", t, r.choice(["+|", "-|"]), self.expr(t, env, depth + 1), self.expr(t, env, depth + 1))
        if k < 0.62:
            op = r.choice(["+", "-", "*", "+", "-", "+%", "*%", "-%", "&", "|", "^"])
            return ("bin", t, op, self.expr(t, env, depth + 1), self.expr(t, env, depth + 1))
        if k < 0.72:
            op = r.choice(["/", "%"])
            d = self.const(t) if r.random() < 0.85 else self.leaf(t, env)
            if d[0] == "lit" and d[2] == 0:
                d = ("lit", t, 3)
            return ("bin", t, op, self.expr(t, env, depth + 1), d)
        if k < 0.80:
            return ("bin", t, r.choice(["<<", ">>"]), self.expr(t, env, depth + 1), ("lit", t, r.randint(0, 5)))
        if k < 0.92:
            src = r.choice(list(TYPES))
            return ("cast", t, self.expr(src, env, depth + 1))
        return ("tern", t, self.cond(env, depth + 1), self.leaf(t, env), self.leaf(t, env))

    def cond(self, env, depth: int = 0):
        r = self.r
        t = r.choice(["i64", "i64", "i32", "u32", "u8"])
        return ("cmp", r.choice(["<", "<=", ">", ">=", "==", "!="]), self.expr(t, env, depth + 1), self.leaf(t, env))

    def assign(self, env):
        r = self.r
        targets = [(n, ty) for n, ty in env["vars"].items() if n not in env["ivs"]]
        if env["arrs"] and r.random() < 0.25:
            n, (ty, ln) = r.choice(list(env["arrs"].items()))
            return ("store", n, self.index(ln, env), r.choice(["=", "+=", "-="]), self.expr(ty, env))
        n, ty = r.choice(targets)
        k = r.random()
        if k < 0.45:
            return ("set", n, "=", self.expr(ty, env))
        op = r.choice(["+=", "-=", "*=", "+="])
        return ("set", n, op, self.expr(ty, env))

    def stmt(self, env, depth: int):
        r = self.r
        k = r.random()
        if depth < 2 and k < 0.18 and self.n_loops < 5:
            self.n_loops += 1
            iv = f"i{self.n_loops}"
            lo = r.choice([0, 0, 1, 2])
            hi = lo + r.choice([1, 3, 4, 7, 8, 9, 16, 33])
            inner = self.scope(env, iv)
            body = [self.stmt(inner, depth + 1) for _ in range(r.choice([1, 1, 2, 3]))]
            return ("for", iv, lo, hi, body)
        if depth < 2 and k < 0.26 and self.n_loops < 5:
            self.n_loops += 1
            iv = f"w{self.n_loops}"
            hi = r.choice([3, 4, 8, 9, 16, 31])
            step = r.choice([1, 1, 1, 2, 3])
            inner = self.scope(env, iv)
            inner["nonext"] = True  # `next` would skip the step of a `while`
            body = [self.stmt(inner, depth + 1) for _ in range(r.choice([1, 2, 3]))]
            return ("while", iv, hi, step, body)
        if depth < 2 and k < 0.34:
            # Range guard followed by arithmetic / indexing: what bounds and overflow elision key on.
            names = [n for n, t in env["vars"].items() if t in ("i64", "i32", "u32", "u8") and n not in env["ivs"]]
            n = r.choice(names)
            t = env["vars"][n]
            hi = r.choice([4, 8, 9, 16, 100, 46341, 100000])
            hi = min(hi, bounds(t)[1])
            g = ("and", ("cmp", ">=", ("var", t, n), ("lit", t, 0)), ("cmp", r.choice(["<", "<="]), ("var", t, n), ("lit", t, hi)))
            body = []
            for _ in range(r.choice([1, 2, 3])):
                if env["arrs"] and r.random() < 0.6:
                    an, (at, ln) = r.choice(list(env["arrs"].items()))
                    ix = ("cast", "i64", ("var", t, n)) if t != "i64" else ("var", t, n)
                    if r.random() < 0.4:
                        ix = ("bin", "i64", r.choice(["+", "-"]), ix, ("lit", "i64", r.randint(1, 3)))
                    body.append(("store", an, ix, r.choice(["=", "+="]), self.expr(at, env, 1)))
                else:
                    body.append(("set", n, r.choice(["=", "+=", "*="]), ("bin", t, r.choice(["*", "+", "-"]), ("var", t, n), self.leaf(t, env))))
            if r.random() < 0.3:
                body.append(self.stmt(env, depth + 1))
            return ("if", g, body, [])
        if env["ivs"] and k < 0.37:
            return ("jump", "stop" if env.get("nonext") else r.choice(["stop", "next"]), self.cond(env))
        if depth < 2 and k < 0.43 and self.n_loops < 5 and env["arrs"]:
            # Sub-induction variable: `j` moves 0 or 1 per iteration and indexes an array.
            self.n_loops += 1
            iv, j = f"i{self.n_loops}", f"j{self.n_loops}"
            an, (at, ln) = r.choice(list(env["arrs"].items()))
            hi = r.choice([ln, ln, ln - 1, ln + 1, 2 * ln])
            start = r.choice([0, 0, 0, 1])
            c = ("cmp", r.choice(["<", ">", "!="]), ("var", "i64", iv), ("lit", "i64", r.randint(0, hi)))
            inc = ("set", j, "+=", ("lit", "i64", 1))
            store = ("store", an, ("var", "i64", j), r.choice(["=", "+="]), self.expr(at, env, 1))
            body = [("if", c, [inc], []), store] if r.random() < 0.5 else [store, ("if", c, [inc], [])]
            return ("subind", iv, j, start, hi, body)
        if depth < 2 and k < 0.46:
            then = [self.stmt(env, depth + 1) for _ in range(r.choice([1, 2]))]
            other = [self.stmt(env, depth + 1)] if r.random() < 0.4 else []
            return ("if", self.cond(env), then, other)
        if k < 0.50:
            return ("print", r.choice(list(env["vars"])))
        return self.assign(env)

    def scope(self, env, iv: str):
        return {"nonext": False, "vars": {**env["vars"], iv: "i64"}, "arrs": env["arrs"], "ivs": env["ivs"] + [iv]}

    def program(self):
        r = self.r
        names = {"a": "i64", "b": "i64", "c": "i32", "d": "u32", "e": "u8", "f": "i16", "g": "u64"}
        arrs = {"xs": (r.choice(["i64", "i32", "u8", "u32"]), r.choice([4, 8, 9, 16, 32]))}
        env = {"vars": dict(names), "arrs": arrs, "ivs": []}
        init = {n: self.const(t)[2] for n, t in names.items()}
        fill = {n: self.const(t)[2] for n, (t, _) in arrs.items()}
        body = [self.stmt(env, 0) for _ in range(r.randint(3, 10))]
        return {"vars": names, "arrs": arrs, "init": init, "fill": fill, "body": body, "params": r.random() < 0.5}


# ---------------------------------------------------------------- emission
def lit(t: str, v: int) -> str:
    return f"(-{-v}{t})" if v < 0 else f"{v}{t}"


def emit_e(e) -> str:
    k = e[0]
    if k == "lit":
        return lit(e[1], e[2])
    if k == "var":
        return e[2]
    if k == "idx":
        return f"{e[2]}[{emit_e(e[3])}]"
    if k == "bin":
        return f"({emit_e(e[3])} {e[2]} {emit_e(e[4])})"
    if k == "cast":
        return f"{e[1]}({emit_e(e[2])})"
    if k == "call":
        return f"{e[2]}({', '.join(emit_e(x) for x in e[3])})"
    if k == "and":
        return f"({emit_e(e[1])} and {emit_e(e[2])})"
    if k == "tern":
        return f"({emit_e(e[2])} ? {emit_e(e[3])} : {emit_e(e[4])})"
    if k == "cmp":
        return f"({emit_e(e[2])} {e[1]} {emit_e(e[3])})"
    raise AssertionError(k)


def emit_s(s, out: list[str], ind: str) -> None:
    k = s[0]
    if k == "jump":
        out.append(f"{ind}if {emit_e(s[2])} => {s[1]}")
    elif k == "subind":
        out.append(f"{ind}{s[2]} := {s[3]}i64")
        out.append(f"{ind}for {s[1]} in 0i64..{s[4]}i64 {{")
        for x in s[5]:
            emit_s(x, out, ind + "    ")
        out.append(f"{ind}}}")
        out.append(f"{ind}zc_ffi_print_i64(c\"{s[2]}\", {s[2]})")
    elif k == "set":
        out.append(f"{ind}{s[1]} {s[2]} {emit_e(s[3])}")
    elif k == "store":
        out.append(f"{ind}{s[1]}[{emit_e(s[2])}] {s[3]} {emit_e(s[4])}")
    elif k == "print":
        out.append(f"{ind}zc_ffi_print_i64(c\"{s[1]}\", i64({s[1]}))")
    elif k == "if":
        out.append(f"{ind}if {emit_e(s[1])} {{")
        for x in s[2]:
            emit_s(x, out, ind + "    ")
        if s[3]:
            out.append(f"{ind}}} else {{")
            for x in s[3]:
                emit_s(x, out, ind + "    ")
        out.append(f"{ind}}}")
    elif k == "for":
        out.append(f"{ind}for {s[1]} in {s[2]}i64..{s[3]}i64 {{")
        for x in s[4]:
            emit_s(x, out, ind + "    ")
        out.append(f"{ind}}}")
    elif k == "while":
        out.append(f"{ind}{s[1]} := 0i64")
        out.append(f"{ind}while {s[1]} < {s[2]}i64 {{")
        for x in s[4]:
            emit_s(x, out, ind + "    ")
        out.append(f"{ind}    {s[1]} += {s[3]}i64")
        out.append(f"{ind}}}")


def emit_program(p) -> str:
    out = ["extern \"C\" {", "    fn zc_ffi_print_i64(label: cstr, val: i64)", "}", ""]
    params = p["params"]
    if params:
        sig = ", ".join(f"p_{n}: {t}" for n, t in p["vars"].items())
        out.append(f"fn run({sig}) {{")
        for n, t in p["vars"].items():
            out.append(f"    {n} := p_{n}")
    else:
        out.append("fn run() {")
        for n, t in p["vars"].items():
            out.append(f"    {n}: {t} := {lit(t, p['init'][n])}")
    for n, (t, ln) in p["arrs"].items():
        out.append(f"    {n} := [{lit(t, p['fill'][n])}; {ln}]")
    for s in p["body"]:
        emit_s(s, out, "    ")
    for n in p["vars"]:
        out.append(f"    zc_ffi_print_i64(c\"{n}\", i64({n}))")
    for n, (t, ln) in p["arrs"].items():
        for i in range(ln):
            out.append(f"    zc_ffi_print_i64(c\"{n}\", i64({n}[{i}]))")
    out.append("}")
    out.append("")
    out.append("fn main() -> i32 {")
    args = ", ".join(lit(t, p["init"][n]) for n, t in p["vars"].items()) if params else ""
    out.append(f"    run({args})")
    out.append("    0i32")
    out.append("}")
    return "\n".join(out) + "\n"


# ---------------------------------------------------------------- reference
class Interp:
    def __init__(self, p) -> None:
        self.p = p
        self.v = dict(p["init"])
        self.a = {n: [p["fill"][n]] * ln for n, (t, ln) in p["arrs"].items()}
        self.out: list[str] = []
        self.steps = 0

    def checked(self, v: int, t: str) -> int:
        lo, hi = bounds(t)
        if not lo <= v <= hi:
            if TYPES[t][0]:
                raise Trap("overflow")
            return wrap(v, t)
        return v

    def binop(self, op: str, x: int, y: int, t: str) -> int:
        signed, w = TYPES[t]
        if op in ("+", "-", "*"):
            v = x + y if op == "+" else x - y if op == "-" else x * y
            return self.checked(v, t)
        if op in ("+%", "-%", "*%"):
            return wrap(x + y if op == "+%" else x - y if op == "-%" else x * y, t)
        if op in ("&", "|", "^"):
            return wrap(x & y if op == "&" else x | y if op == "|" else x ^ y, t)
        if op in ("/", "%"):
            if y == 0:
                raise Trap("division by zero")
            if signed and x == bounds(t)[0] and y == -1:
                raise Trap("overflow")
            q = abs(x) // abs(y)
            if (x < 0) != (y < 0):
                q = -q
            return q if op == "/" else x - q * y
        if op == "<<":
            return wrap(x << y, t)
        if op == ">>":
            return x >> y
        if op in ("+|", "-|"):
            lo, hi = bounds(t)
            return max(lo, min(hi, x + y if op == "+|" else x - y))
        raise AssertionError(op)

    def ev(self, e):
        k = e[0]
        if k == "lit":
            return e[2]
        if k == "var":
            return self.v[e[2]]
        if k == "idx":
            i = self.ev(e[3])
            arr = self.a[e[2]]
            if not 0 <= i < len(arr):
                raise Trap("bounds")
            return arr[i]
        if k == "bin":
            x = self.ev(e[3])
            y = self.ev(e[4])
            return self.binop(e[2], x, y, e[1])
        if k == "cast":
            return wrap(self.ev(e[2]), e[1])
        if k == "call":
            a = [self.ev(x) for x in e[3]]
            if e[2] == "clamp":
                return max(a[1], min(a[2], a[0]))
            return min(a) if e[2] == "min" else max(a)
        if k == "and":
            return bool(self.ev(e[1])) and bool(self.ev(e[2]))
        if k == "tern":
            return self.ev(e[3]) if self.ev(e[2]) else self.ev(e[4])
        if k == "cmp":
            x = self.ev(e[2])
            y = self.ev(e[3])
            return {"<": x < y, "<=": x <= y, ">": x > y, ">=": x >= y, "==": x == y, "!=": x != y}[e[1]]
        raise AssertionError(k)

    def ex(self, s) -> None:
        self.steps += 1
        if self.steps > 200000:
            raise Trap("budget")
        k = s[0]
        if k == "set":
            t = self.p["vars"].get(s[1], "i64")
            rhs = self.ev(s[3])
            self.v[s[1]] = rhs if s[2] == "=" else self.binop(s[2][0], self.v[s[1]], rhs, t)
        elif k == "store":
            t = self.p["arrs"][s[1]][0]
            arr = self.a[s[1]]
            i = self.ev(s[2])
            if not 0 <= i < len(arr):
                raise Trap("bounds")
            rhs = self.ev(s[4])
            arr[i] = rhs if s[3] == "=" else self.binop(s[3][0], arr[i], rhs, t)
        elif k == "print":
            self.out.append(f"{s[1]}: {wrap(self.v[s[1]], 'i64')}")
        elif k == "if":
            for x in s[2] if self.ev(s[1]) else s[3]:
                self.ex(x)
        elif k == "jump":
            if self.ev(s[2]):
                raise Jump(s[1])
        elif k == "for":
            for i in range(s[2], s[3]):
                self.v[s[1]] = i
                if self.body(s[4]) == "stop":
                    break
        elif k == "subind":
            self.v[s[2]] = s[3]
            for i in range(0, s[4]):
                self.v[s[1]] = i
                if self.body(s[5]) == "stop":
                    break
            self.out.append(f"{s[2]}: {self.v[s[2]]}")
        elif k == "while":
            self.v[s[1]] = 0
            while self.v[s[1]] < s[2]:
                if self.body(s[4]) == "stop":
                    break
                self.v[s[1]] += s[3]

    def body(self, stmts) -> str | None:
        try:
            for x in stmts:
                self.ex(x)
        except Jump as j:
            return j.args[0]
        return None

    def run(self) -> tuple[list[str], str | None]:
        try:
            for s in self.p["body"]:
                self.ex(s)
            for n in self.p["vars"]:
                self.out.append(f"{n}: {wrap(self.v[n], 'i64')}")
            for n, arr in self.a.items():
                for x in arr:
                    self.out.append(f"{n}: {wrap(x, 'i64')}")
        except Trap as exc:
            return self.out, str(exc)
        return self.out, None


# ---------------------------------------------------------------- driver
# Regressions kept as exact programs: (name, source, must_trap). The ones that finish print `x: 4`.
PINNED = [
    (
        "u32_div_by_zero_traps",  # was raw C `/`: undefined behaviour, the program exited 0
        "fn run(d: u32) { x := 100u32\n x /= d\n zc_ffi_print_i64(c\"x\", i64(x)) }\n"
        "fn main() -> i32 { run(0u32)\n 0i32 }\n",
        True,
    ),
    (
        "u64_rem_by_zero_traps",
        "fn run(d: u64) -> u64 { 7u64 % d }\n"
        "fn main() -> i32 { zc_ffi_print_i64(c\"x\", i64(run(0u64)))\n 0i32 }\n",
        True,
    ),
    (
        "redundant_source_still_builds",  # `-Werror` on the emitted C rejected these
        "fn run(b: u8, v: i64) { x := v\n x = x\n"
        " if x == x and b >= 0u8 and b <= 255u8 { zc_ffi_print_i64(c\"x\", x) } }\n"
        "fn main() -> i32 { run(3u8, 4i64)\n 0i32 }\n",
        False,
    ),
    (
        "soa_scalar_tail_is_not_lost",  # GCC 12.4 / 13.3 / 14.1 read z[8].x back as +0.0
        "soa struct S2 { x: f32, y: f32 }\n"
        "fn neg_all(mut s: S2[9]) { for i in 0..9 { s[i].x = -s[i].x } }\n"
        "fn main() -> i32 {\n z := [S2 { x: 0.0f32, y: 0.0f32 }; 9]\n neg_all(z)\n"
        " a0 := 1.0f32 / z[0].x\n a8 := 1.0f32 / z[8].x\n"
        " zc_ffi_print_i64(c\"x\", a0 < 0.0f32 and a8 < 0.0f32 ? 4 : 11)\n 0i32 }\n",
        False,
    ),
]
EXTERN = 'extern "C" {\n    fn zc_ffi_print_i64(label: cstr, val: i64)\n}\n'


def build_and_run(name: str, source: str, tmp: pathlib.Path, cc: str, sanitize: bool, opt: str = "O3"):
    """Yield (label, completed run) for each build of `source`; raise BuildError if zc fails."""
    src = tmp / f"{name}.zc"
    src.write_text(source, encoding="utf-8")
    exe = tmp / f"{name}.exe"
    c_out = tmp / f"{name}.c"
    build = subprocess.run(
        [sys.executable, str(ZC_BIN), str(src), str(FFI), "--cc", cc, "--opt", opt, "--emit-c", str(c_out), "-o", str(exe)],
        capture_output=True, text=True, timeout=120,
    )
    if build.returncode != 0:
        raise BuildError(build.stderr)
    yield "release", subprocess.run([str(exe)], capture_output=True, text=True, timeout=60)
    if sanitize:
        san = tmp / f"{name}.san"
        r = subprocess.run(
            [shutil.which(cc) or shutil.which("gcc") or "cc", "-std=c11", "-O1", "-g", "-w",
             "-fsanitize=address,undefined", "-fno-sanitize-recover=all",
             f"-I{ROOT / 'csrc'}", str(c_out), str(FFI), "-o", str(san), "-lpthread", "-lm"],
            capture_output=True, text=True, timeout=120,
        )
        if r.returncode != 0:
            raise BuildError("sanitizer build failed:\n" + r.stderr)
        yield "sanitizer", subprocess.run([str(san)], capture_output=True, text=True, timeout=60)


class BuildError(Exception):
    pass


def check(name: str, source: str, want_out, want_trap, tmp: pathlib.Path, cc: str, sanitize: bool,
          opt: str = "O3") -> str | None:
    """Return None when every build matches the reference, else a description."""
    try:
        for label, run in build_and_run(name, source, tmp, cc, sanitize, opt):
            got = run.stdout.split("\n")[:-1]
            if "runtime error:" in run.stderr or "AddressSanitizer" in run.stderr:
                return f"[{label}] sanitizer report (reference trap: {want_trap}):\n{run.stderr[:1500]}"
            trapped = run.returncode != 0
            if trapped != (want_trap is not None):
                return (f"[{label}] reference trap={want_trap}, program rc={run.returncode} "
                        f"stderr={run.stderr[:400]}\n" + diff(want_out or [], got))
            # A trap may lose buffered stdout, so only compare the output of runs that finish.
            if not trapped and want_out is not None and got != want_out:
                return f"[{label}] wrong output\n" + diff(want_out, got)
    except BuildError as exc:
        return f"build failed:\n{str(exc)[:1500]}"
    return None


def diff(want: list[str], got: list[str]) -> str:
    for i, (a, b) in enumerate(zip(want, got)):
        if a != b:
            return f"first difference at line {i}: expected `{a}`, got `{b}`"
    return f"expected {len(want)} lines, got {len(got)}"


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--start", type=int, default=0)
    ap.add_argument("--count", type=int, default=48)
    ap.add_argument("--jobs", type=int, default=min(4, os.cpu_count() or 1))
    ap.add_argument("--cc", default="auto", help="passed to `zc --cc`")
    ap.add_argument("--keep", default=None, help="keep generated programs in this directory")
    ns = ap.parse_args()
    sanitize = sys.platform.startswith("linux")
    failures: list[str] = []
    counts = {"finished": 0, "trapped": 0, "skipped": 0}

    with tempfile.TemporaryDirectory(prefix="zc_diff_") as td:
        tmp = pathlib.Path(ns.keep or td)
        tmp.mkdir(parents=True, exist_ok=True)

        def one_pinned(case):
            name, body, must_trap = case
            want_out = None if must_trap else ["x: 4"]
            for opt in ("O2", "O3"):
                err = check(f"{name}_{opt}", EXTERN + body, want_out, "trap" if must_trap else None,
                            tmp, ns.cc, sanitize, opt)
                if err:
                    return name, f"--opt {opt}: {err}"
            return name, None

        def one_seed(seed: int):
            p = Gen(seed).program()
            want_out, want_trap = Interp(p).run()
            if want_trap == "budget":
                return f"seed {seed}", None, "skipped"
            err = check(f"s{seed}", emit_program(p), want_out, want_trap, tmp, ns.cc, sanitize)
            return f"seed {seed}", err, "trapped" if want_trap else "finished"

        # `fn main` with parameters used to reach the C compiler and fail there.
        try:
            list(build_and_run("main_params", "fn main(n: i32) -> i32 { n }\n", tmp, ns.cc, False))
            failures.append("main_with_parameters: accepted")
        except BuildError as exc:
            if "E2052" not in str(exc):
                failures.append(f"main_with_parameters: {str(exc)[:600]}")

        with ThreadPoolExecutor(ns.jobs) as pool:
            for name, err in pool.map(one_pinned, PINNED):
                print(f"[{'FAIL' if err else 'PASS'}] {name}", flush=True)
                if err:
                    failures.append(f"{name}: {err}")
            for name, err, kind in pool.map(one_seed, range(ns.start, ns.start + ns.count)):
                counts[kind] += 1
                if err:
                    failures.append(f"{name}: {err}")

    for f in failures[:10]:
        print(f"--- {f}")
    print(f"seeds {ns.start}..{ns.start + ns.count - 1}: {counts}, sanitizers={'on' if sanitize else 'off'}, "
          f"{len(failures)} failure(s)")
    return 1 if failures else 0


if __name__ == "__main__":
    raise SystemExit(main())
