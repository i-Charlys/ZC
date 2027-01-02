#!/usr/bin/env python3
"""Table loops that settle a whole chunk at once (`zclang/block_loops.py`).

Block columns settle it from the block's window; plain columns add its rows up
behind one overflow test.

Random programs, with values near the limits of `i64`, `i32` and `u32`, must print what a Python model
of the loop-as-written prints, and stop where it stops. The same program built with
`--no-block-columns` must give the same output and the same trap message.

Usage: `python3 tests/test_block_loops.py [first seed] [number of programs]`.
"""

from __future__ import annotations

import random
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
ZC = [sys.executable, "-B", str(ROOT / "bin" / "zc")]
LINE_BUFFERED = ["stdbuf", "-oL"] if shutil.which("stdbuf") else []

LO, HI = -(1 << 63), (1 << 63) - 1
BLOCK = 4096
TYPES = {"x": "i64", "y": "i64", "z": "i64", "a": "i32", "b": "u32"}
LIMITS = {"i64": (LO, HI), "i32": (-(1 << 31), (1 << 31) - 1), "u32": (0, (1 << 32) - 1)}


class Trap(Exception):
    pass


def checked(v: int, ty: str = "i64") -> int:
    low, high = LIMITS[ty]
    if not low <= v <= high:
        raise Trap
    return v


def wrapped(v: int, ty: str = "i64") -> int:
    low, high = LIMITS[ty]
    return (v - low) % (high - low + 1) + low


OPS = {
    "<": int.__lt__, "<=": int.__le__, ">": int.__gt__, ">=": int.__ge__,
    "==": int.__eq__, "!=": int.__ne__,
}


class State:
    def __init__(self) -> None:
        self.cols = {name: [] for name in TYPES}
        self.vars: dict[str, int] = {}

    def copy(self) -> "State":
        other = State()
        other.cols = {k: list(v) for k, v in self.cols.items()}
        other.vars = dict(self.vars)
        return other


# ---- Loops: each is (ZC body, model of one row) ----------------------------

def atom(rng: random.Random, st: State):
    """A factor or a compared value: a column, a literal or a local."""
    pick = rng.randrange(6)
    if pick < 3:
        col = rng.choice("xyzab")
        text = f"e.{col}" if TYPES[col] == "i64" else f"(e.{col} as i64)"
        return text, lambda s, i: s.cols[col][i]
    if pick < 5:
        k = constant(rng, st)
        return str(k), lambda s, i: k
    name = rng.choice(["k0", "k1"])
    return name, lambda s, i: s.vars[name]


def constant(rng: random.Random, st: State) -> int:
    """Small, huge, or taken from the rows so comparisons cut inside windows."""
    pick = rng.randrange(8)
    if pick == 0:
        return rng.choice([LO, HI, LO + 1, HI - 1])
    if pick == 1:
        return rng.choice([-1, 1]) * (1 << rng.randrange(8, 62))
    if pick < 5:
        v = rng.choice(st.cols[rng.choice("xyzab")])
        return max(LO, min(HI, v + rng.randrange(-2, 3)))
    return rng.randrange(-5, 201)


def accumulate(rng: random.Random, st: State, acc: str):
    """A sum whose terms read at most one column."""
    left, left_of = atom(rng, st)
    wrap = rng.random() < 0.3
    minus = rng.random() < 0.3
    op = ("-" if minus else "+") + ("%" if wrap else "")
    if rng.random() < 0.35:
        right, right_of = atom(rng, st)
        while "e." in left and "e." in right:
            right, right_of = atom(rng, st)
        mul_wrap = rng.random() < 0.3
        term = f"{left} {'*%' if mul_wrap else '*'} {right}"

        def term_of(s, i):
            v = left_of(s, i) * right_of(s, i)
            return wrapped(v) if mul_wrap else checked(v)
    else:
        term, term_of = left, left_of
    if wrap or rng.random() < 0.3:
        text = f"{acc} = {acc} {op} {term}"
    else:
        text = f"{acc} {op}= {term}"

    def row(s, i):
        t = term_of(s, i)
        v = s.vars[acc] - t if minus else s.vars[acc] + t
        s.vars[acc] = wrapped(v) if wrap else checked(v)

    return text, row


def typed(rng: random.Random, st: State, ty: str) -> int:
    """A value of a 32-bit type: small, huge, on a limit, or taken from the rows."""
    low, high = LIMITS[ty]
    pick = rng.randrange(8)
    if pick == 0:
        return rng.choice([low, high, low + 1, high - 1])
    if pick == 1:
        return max(low, min(high, rng.choice([-1, 1]) * (1 << rng.randrange(8, 32))))
    if pick < 5:
        v = rng.choice(st.cols["a" if ty == "i32" else "b"])
        return max(low, min(high, v + rng.randrange(-2, 3)))
    return max(low, rng.randrange(-5, 201))


def literal(v: int, ty: str) -> str:
    return str(v) if ty == "i64" else f"{v}{ty}"


LOCALS = {"i64": ["k0", "k1"], "i32": ["ka"], "u32": ["kb"]}


def shift(rng: random.Random, st: State, col: str):
    ty = TYPES[col]
    minus, wrap = rng.random() < 0.4, rng.random() < 0.2
    wraps = wrap or ty == "u32"  # unsigned `+` and `-` wrap
    if rng.random() < 0.7:
        k = rng.choice([0, 1, 3, 300, 70000, rng.randrange(-5, 6), constant(rng, st)])
        if ty != "i64":
            k = rng.choice([0, 1, 3, 300, 70000, typed(rng, st, ty)])
        text, value = literal(k, ty), lambda s: k
    else:
        name = rng.choice(LOCALS[ty])
        text, value = name, lambda s: s.vars[name]
    op = ("-" if minus else "+") + ("%" if wrap else "")
    line = f"e.{col} = e.{col} {op} {text}" if wrap or rng.random() < 0.3 else f"e.{col} {op}= {text}"

    def row(s, i):
        v = s.cols[col][i] - value(s) if minus else s.cols[col][i] + value(s)
        s.cols[col][i] = wrapped(v, ty) if wraps else checked(v, ty)

    return line, row


def condition(rng: random.Random, st: State):
    col = rng.choice("xyzab")
    op = rng.choice(list(OPS))
    ty = TYPES[col]
    if ty == "i64":
        right, right_of = atom(rng, st)
        while "e." in right:
            right, right_of = atom(rng, st)
    elif rng.random() < 0.7:
        k = typed(rng, st, ty)
        right, right_of = literal(k, ty), lambda s, i: k
    else:
        name = LOCALS[ty][0]
        right, right_of = name, lambda s, i: s.vars[name]
    text = f"e.{col} {op} {right}" if rng.random() < 0.8 else f"{right} {op} e.{col}"
    if text.startswith("e."):
        return text, lambda s, i: OPS[op](s.cols[col][i], right_of(s, i))
    return text, lambda s, i: OPS[op](right_of(s, i), s.cols[col][i])


def loop_body(rng: random.Random, st: State):
    """One loop: sums, perhaps under a condition, or shifts."""
    kind = rng.choices(["sum", "filter", "shift"], [4, 5, 4])[0]
    parts = []
    if kind == "shift":
        for col in rng.sample("xyzab", rng.choice([1, 1, 2, 3, 5])):
            parts.append(shift(rng, st, col))
    else:
        for acc in rng.sample(["s0", "s1", "s2"], rng.choice([1, 1, 1, 2, 3])):
            parts.append(accumulate(rng, st, acc))
    text = "; ".join(t for t, _ in parts)
    rows = [r for _, r in parts]

    def every(s, i):
        for r in rows:
            r(s, i)

    if kind == "filter":
        test, holds = condition(rng, st)

        def guarded(s, i):
            if holds(s, i):
                every(s, i)

        return f"if {test} {{ {text} }}", guarded
    return text, every


# The columns are read back through sums, plain and filtered: any other loop over
# the table would keep them out of blocks.
CHECKS = [("hx", "hx = hx +% e.x", lambda h, x, y, z: h + x),
          ("hy", "hy = hy +% e.y *% 5", lambda h, x, y, z: h + y * 5),
          ("hz", "hz = hz +% e.z *% 7", lambda h, x, y, z: h + z * 7),
          ("ha", "ha = ha +% (e.a as i64) *% 13", lambda h, x, y, z: h),
          ("hb", "hb = hb +% (e.b as i64) *% 17", lambda h, x, y, z: h),
          ("hf", "if e.x > e0 { hf = hf +% e.y *% 3 }", None),
          ("hg", "if e.z <= e0 { hg = hg +% e.x *% 11 }", None)]


def column_sums(st: State) -> dict:
    out = {}
    rows = list(zip(st.cols["x"], st.cols["y"], st.cols["z"]))
    out["ha"] = wrapped(sum(a * 13 for a in st.cols["a"]))
    out["hb"] = wrapped(sum(b * 17 for b in st.cols["b"]))
    out["hx"] = wrapped(sum(x for x, _, _ in rows))
    out["hy"] = wrapped(sum(y * 5 for _, y, _ in rows))
    out["hz"] = wrapped(sum(z * 7 for _, _, z in rows))
    out["hf"] = wrapped(sum(y * 3 for x, y, _ in rows if x > st.vars["e0"]))
    out["hg"] = wrapped(sum(x * 11 for x, _, z in rows if z <= st.vars["e0"]))
    return out


# ---- A program ---------------------------------------------------------------

def to_the_edge(rng: random.Random, st: State, row, n: int, past: int):
    """`(name, value)`: an accumulator the loop takes exactly to a limit, or one past it."""
    probe = st.copy()
    for name in ("s0", "s1", "s2"):
        probe.vars[name] = 0
    highest = dict(probe.vars)
    lowest = dict(probe.vars)
    try:
        for i in range(n):
            row(probe, i)
            for name in ("s0", "s1", "s2"):
                highest[name] = max(highest[name], probe.vars[name])
                lowest[name] = min(lowest[name], probe.vars[name])
    except Trap:
        return None
    moved = [k for k in ("s0", "s1", "s2") if highest[k] or lowest[k]]
    if not moved:
        return None
    name = rng.choice(moved)
    value = HI - highest[name] + past if highest[name] else LO - lowest[name] - past
    return (name, value) if LO <= value <= HI else None

def segment(rng: random.Random):
    """A run of rows: `x` and `y` are each base + (i * mul) % spread."""
    out = []
    for _ in range(3):
        spread = rng.choice([1, 2, 200, 300, 70000, 1 << 20, 1 << 34, 1 << 62])
        base = rng.choice([0, 100, -100, 1 << 31, -(1 << 31), 1 << 53, HI // 600, LO // 600, HI - 400, LO + 400,
                           rng.randrange(-1000, 1000)])
        base = max(LO, min(HI - spread + 1, base))
        out.append((base, rng.choice([1, 7, 6151]), spread))
    rows = rng.choice([1, 100, 512, 513, 1000, BLOCK, BLOCK, BLOCK + 1, 2 * BLOCK, 3000])
    for ty in ("i32", "u32"):
        low, high = LIMITS[ty]
        spread = rng.choice([1, 2, 200, 300, 70000, 1 << 20, 1 << 31])
        base = rng.choice([0, 100, -100, high - 400, low + 400, rng.randrange(-1000, 1000)])
        out.append((max(low, min(high - spread + 1, base)), rng.choice([1, 7, 6151]), spread))
    return rows, out


def lit(v: int) -> str:
    return str(v)


def program(seed: int):
    rng = random.Random(seed)
    st = State()
    columns = ", ".join(f"{name}: {ty}" for name, ty in TYPES.items())
    lines = ['import "std/io"', "", f"table U [cap 70000] {{ state A {{ {columns} }} }}", "", "fn main() -> i64 {"]
    for _ in range(rng.randrange(1, 6)):
        rows, parts = segment(rng)
        values = []
        for (name, ty), (base, mul, spread) in zip(TYPES.items(), parts):
            value = f"{lit(base)} + (i as i64 * {mul}) % {spread}"
            values.append(value if ty == "i64" else f"({value}) as {ty}")
            st.cols[name] += [base + (i * mul) % spread for i in range(rows)]
        lines.append(f"    for i in 0..{rows} {{ _ := U.spawn_A({', '.join(values)}) }}")
    for name in ["s0", "s1", "s2", "k0", "k1", "e0"]:
        v = 0
        if name in ("k0", "k1", "e0"):
            v = constant(rng, st)
        elif rng.random() < 0.2:
            v = rng.choice([HI - 5000, LO + 5000, HI // 2])
        st.vars[name] = v
        lines.append(f"    {name} := {lit(v)}")
    for name, ty in (("ka", "i32"), ("kb", "u32")):
        st.vars[name] = typed(rng, st, ty)
        lines.append(f"    {name} := {literal(st.vars[name], ty)}")

    expected: list[str] = []
    trapped = False
    n = len(st.cols["x"])
    loops = rng.randrange(4, 14)
    for loop in range(loops):
        for _attempt in range(40):
            body, row = loop_body(rng, st)
            edge = to_the_edge(rng, st, row, n, 0) if rng.random() < 0.3 else None
            before = st.copy()
            if edge:
                before.vars[edge[0]] = edge[1]
            after = before.copy()
            try:
                for i in range(n):
                    row(after, i)
            except Trap:
                # a trap ends the program: keep only some, so that programs go on
                if rng.random() < 0.08:
                    if edge:
                        lines.append(f"    {edge[0]} = {lit(edge[1])}")
                    lines.append(f"    for e in U.A {{ {body} }}")
                    lines.append('    print_i64("unreached", 0)')
                    trapped = True
                    break
                continue
            st = after
            if edge:
                lines.append(f"    {edge[0]} = {lit(edge[1])}")
            lines.append(f"    for e in U.A {{ {body} }}")
            for name, text, _ in CHECKS:
                lines.append(f"    {name}_{loop} := 0")
                lines.append(f"    for e in U.A {{ {text.replace(name, f'{name}_{loop}')} }}")
            sums = column_sums(st)
            for name in ["s0", "s1", "s2"]:
                lines.append(f'    print_i64("{name}", {name})')
                expected.append(f"{name}: {st.vars[name]}")
            for name, _, _ in CHECKS:
                lines.append(f'    print_i64("{name}", {name}_{loop})')
                expected.append(f"{name}: {sums[name]}")
            break
        if trapped:
            break
    # Most programs that got this far end one past a limit: the loop must stop there.
    for _attempt in range(200 if not trapped and rng.random() < 0.8 else 0):
        body, row = loop_body(rng, st)
        edge = to_the_edge(rng, st, row, n, 1)
        if not edge:
            continue
        after = st.copy()
        after.vars[edge[0]] = edge[1]
        try:
            for i in range(n):
                row(after, i)
        except Trap:
            lines.append(f"    {edge[0]} = {lit(edge[1])}")
            lines.append(f"    for e in U.A {{ {body} }}")
            lines.append('    print_i64("unreached", 0)')
            trapped = True
            break
    lines += ["    0", "}", ""]
    return "\n".join(lines), expected, trapped


def build(source: Path, out: Path, *flags: str) -> None:
    done = subprocess.run(ZC + [str(source), "-o", str(out), *flags], capture_output=True, text=True, timeout=600)
    assert done.returncode == 0, f"{source} {flags}:\n{done.stdout}\n{done.stderr}"


# ---- One row on the edge -----------------------------------------------------

ORDINARY = [(0, 200), (-100, 200), (0, 70000), (5, 1 << 40), (1000, 1)]


def edge_cases():
    """`(name, (x, y) of the one extreme row, loop, setup, must it trap)`.

    The other rows are ordinary; only that row decides, so a range that forgets
    a corner, a column or a sign gives a wrong answer instead of a stop.
    """
    half = 1 << 31
    for past in (0, 1):
        yield "add", (HI - 5000, 0), f"e.x += {5000 + past}", "", past
        yield "add-low", (LO + 5000, 0), f"e.x += {-5000 - past}", "", past
        yield "sub", (HI - 5000, 0), f"e.x -= {-5000 - past}", "", past
        yield "sub-low", (LO + 5000, 0), f"e.x -= {5000 + past}", "", past
        yield "by-local", (HI - 5000, 0), "e.x += k", f"k := {5000 + past}", past
        # the second column stops the loop: the first must be as it was
        yield "second", (HI - 1, HI - 5000), f"e.x += 1; e.y += {5000 + past}", "", past
        yield "times", (half // 2, 0), f"s += e.x * {1 << 32}", "room", past
        yield "one-column", (HI // 2, 3), "s += e.x", "room", past
        yield "picked-sum", (7, HI - 5000), "if e.x == 7 { s += e.y }", "room", past
    yield "wraps", (HI - 5000, 5001), "e.x = e.x +% 100000; e.y = e.y -% 7", "", 0
    yield "spared", (HI - 5000, 5001), "if e.y < 4000 { s += e.x * 3 }", "room", 0


def near(v: int, spread: int):
    """A layout of rows just inside `v`: the column's window is then narrow."""
    return (v - spread + 1, spread) if v > 0 else (v, spread)


def edge_program(extreme, loop: str, setup: str, past: int, ordinary, rows: int):
    (bx, sx), (by, sy) = ordinary
    x = [bx + i % sx for i in range(rows)] + [extreme[0]]
    y = [by + (i * 7) % sy for i in range(rows)] + [extreme[1]]
    if setup == "room":
        # the sum of the whole column ends on the limit, or one past it
        total = 0
        low = high = 0
        for a, b in zip(x, y):
            if "e.x == 7" in loop:
                total += b if a == 7 else 0
            elif "e.y < 4000" in loop:
                total += a * 3 if b < 4000 else 0
            elif "e.x * " in loop:
                total += a * (1 << 32)
            else:
                total += a
            low, high = min(low, total), max(high, total)
        if not LO <= total <= HI or high - low > HI:
            return None
        setup = f"s := {HI - high + past}"
        if HI - high + past > HI:
            return None
    return f"""import "std/io"

table U [cap 70000] {{ state A {{ x: i64, y: i64 }} }}

fn main() -> i64 {{
    for i in 0..{rows} {{ _ := U.spawn_A({bx} + (i as i64) % {sx}, {by} + (i as i64 * 7) % {sy}) }}
    _ := U.spawn_A({extreme[0]}, {extreme[1]})
    {setup}
    for e in U.A {{ {loop} }}
    h := 0
    g := 0
    for e in U.A {{ h = h +% e.x *% 3 }}
    for e in U.A {{ g = g +% e.y *% 5 }}
    print_i64("h", h)
    print_i64("g", g)
    {'print_i64("s", s)' if setup.startswith("s :=") else ""}
    0
}}
"""


def check_edges(tmp_path: Path) -> int:
    rng = random.Random(7)
    done = 0
    for name, extreme, loop, setup, past in edge_cases():
        # rows of any size around the extreme one, then rows right next to it
        layouts = ["mixed"] if setup == "room" else ["mixed", "near", "same"]
        for layout in layouts:
            for _attempt in range(20):
                # a sum needs ordinary rows small enough for a total of i64
                ordinary = rng.sample(ORDINARY[:2] if setup == "room" else ORDINARY, 2)
                if layout != "mixed":  # "same": constant columns, so exact ranges
                    ordinary = [near(v, 200 if layout == "near" else 1) for v in extreme]
                text = edge_program(extreme, loop, setup, past, ordinary, rng.choice([700, 3000, 5000]))
                if text is not None:
                    break
            assert text is not None, f"{name}: no room for the sum"
            source = tmp_path / f"edge_{done}.zc"
            source.write_text(text)
            build(source, tmp_path / "blocks")
            build(source, tmp_path / "plain", "--no-block-columns")
            results = []
            for exe in ("blocks", "plain"):
                run = subprocess.run([str(tmp_path / exe)], capture_output=True, text=True, timeout=600)
                results.append((run.returncode != 0, run.stdout, run.stderr))
            what = f"{name} past={past} {layout}"
            # next to the extreme row, others may reach the limit too
            if layout == "mixed":
                assert results[1][0] == bool(past), f"{what}: plain columns\n{results[1]}\n{text}"
            assert results[0] == results[1], f"{what}: blocks {results[0]}\nplain {results[1]}\n{text}"
            done += 1
    return done


def narrow_cases():
    """`(name, (x, a, b) of the extreme row, ordinary (x, a, b), loop, must it trap)`."""
    top, floor, most = (1 << 31) - 1, -(1 << 31), (1 << 32) - 1
    small = (0, 100, 10000)
    for past in (0, 1):
        yield "i32-add", (0, top - 5000, 0), small, f"e.a += {5000 + past}i32", past
        yield "i32-add-low", (0, floor + 5000, 0), small, f"e.a += {-5000 - past}i32", past
        yield "i32-sub", (0, top - 5000, 0), small, f"e.a -= {-5000 - past}i32", past
        yield "i32-sub-min", (0, -1 + past, 0), (0, -100000, 0), f"e.a -= {floor}i32", past
        # unsigned wraps: one past the limit goes on
        yield f"u32-add-{past}", (0, 0, most - 5000), small, f"e.b += {5000 + past}u32", 0
        yield f"u32-sub-{past}", (0, 0, 5000), small, f"e.b -= {5000 + past}u32", 0
        # a later column stops the loop: the earlier ones must be as they were
        # an i64 block already added to on 8 bytes is taken back when a later column fails
        yield "wide-first", (HI - 1, top - 5000, 7), (1 << 40, 100, 10000), f"e.x += 1; e.a += {5000 + past}i32", past
        yield "i32-last", (0, top - 5000, 7), small, f"e.b += 5u32; e.x += 1; e.a += {5000 + past}i32", past
        yield "wide-second", (HI - 5000, top - 1, 7), (1 << 40, 100, 10000), f"e.a += 1i32; e.x += {5000 + past}", past
    yield "wraps", (HI - 5, top - 5, most - 5), small, "e.a = e.a +% 100i32; e.b = e.b +% 100u32; e.x = e.x +% 100", 0
    yield "wraps-down", (LO + 5, floor + 5, 5), small, "e.a = e.a -% 100i32; e.b = e.b -% 100u32; e.x -= 0", 0
    yield "wraps-min", (3, floor, most), small, f"e.a = e.a -% {floor}i32; e.x -= 1", 0


def narrow_program(extreme, ordinary, spread: int, loop: str, rows: int) -> str:
    (bx, ba, bb) = ordinary
    # the loop twice over when it wraps: the second pass finds the block re-coded
    again = f"for e in U.A {{ {loop} }}" if "%" in loop else ""
    return f"""import "std/io"

table U [cap 70000] {{ state A {{ x: i64, a: i32, b: u32 }} }}

fn main() -> i64 {{
    for i in 0..{rows} {{ _ := U.spawn_A({bx} + (i as i64) % {spread}, ({ba} + (i as i64 * 7) % {spread}) as i32, ({bb} + (i as i64 * 3) % {spread}) as u32) }}
    _ := U.spawn_A({extreme[0]}, {extreme[1]}i32, {extreme[2]}u32)
    for e in U.A {{ {loop} }}
    {again}
    h := 0
    g := 0
    f := 0
    for e in U.A {{ h = h +% e.x *% 3 }}
    for e in U.A {{ g = g +% (e.a as i64) *% 5 }}
    for e in U.A {{ f = f +% (e.b as i64) *% 7 }}
    print_i64("h", h)
    print_i64("g", g)
    print_i64("f", f)
    0
}}
"""


def same_both_ways(tmp_path: Path, text: str, index: int):
    """`(trapped, stdout, stderr)` of the program, once with and once without blocks."""
    source = tmp_path / f"edge_{index}.zc"
    source.write_text(text)
    build(source, tmp_path / "blocks", "--emit-c", str(tmp_path / "edge.c"))
    assert "zc_col_open" in (tmp_path / "edge.c").read_text(), f"not in blocks:\n{text}"
    build(source, tmp_path / "blocks")
    build(source, tmp_path / "plain", "--no-block-columns")
    results = []
    for exe in ("blocks", "plain"):
        run = subprocess.run([str(tmp_path / exe)], capture_output=True, text=True, timeout=600)
        results.append((run.returncode != 0, run.stdout, run.stderr))
    return results


def check_narrow_edges(tmp_path: Path) -> int:
    done = 0
    for name, extreme, ordinary, loop, past in narrow_cases():
        for spread, rows in ((1, 700), (200, 5000), (70000, 3000)):
            text = narrow_program(extreme, ordinary, spread, loop, rows)
            blocks, plain = same_both_ways(tmp_path, text, done)
            what = f"{name} past={past} spread={spread}"
            assert plain[0] == bool(past), f"{what}: plain columns\n{plain}\n{text}"
            assert blocks == plain, f"{what}: blocks {blocks}\nplain {plain}\n{text}"
            done += 1
    return done


# Plain columns add a chunk of rows behind one test; under 2**52 they do not
# even measure the values. Rows around that bound, totals around the limits.
HALF = 1 << 52
PERIOD = 997
NEAR_HALF = [HALF - 1, HALF, HALF + 1, -HALF + 1, -HALF, -HALF - 1, 2 * HALF, -2 * HALF, 3, 0]
POOLS = [NEAR_HALF, [HALF - 1], [-HALF], [HALF, 5], [7, -9], [1 << 62, -(1 << 62), 1]]
ROW_SUMS = [
    ("{s} += e.x", lambda s, x, v: s + x),
    ("{s} -= e.x", lambda s, x, v: s - x),
    ("if e.v > 0 {{ {s} += e.x }}", lambda s, x, v: s + x if v > 0 else s),
    ("if e.x >= 0 {{ {s} -= e.x }}", lambda s, x, v: s - x if x >= 0 else s),
    ("{s} += e.x * 3", lambda s, x, v: s + checked(x * 3)),
    ("if e.v != 2 {{ {s} += 5 }}", lambda s, x, v: s + 5 if v != 2 else s),
]


def total(step, table, start: int) -> int:
    """The checked sum of the loop as written; raises `Trap` where it stops."""
    for x, v in table:
        start = checked(step(start, x, v))
    return start


def row_sum_program(rng: random.Random, every: int = 0):
    """`(source, what it prints, does it trap)` for one table and a few sums.

    With `every`, 3000 rows of that one value, summed from zero past a limit.
    """
    rows = 3000 if every else rng.choice([1, 1023, 1024, 1025, 3000, 5000])
    pool = [every] if every else rng.choice(POOLS)
    seen = [(rng.choice(pool), rng.randrange(-3, 4)) for _ in range(min(rows, PERIOD))]
    if not every and rng.random() < 0.5:  # mostly small values, a few large ones
        seen = [(x if rng.random() < 0.01 else rng.randrange(-9, 10), v) for x, v in seen]
    table = [seen[i % len(seen)] for i in range(rows)]
    body, expected, trapped = [], [], False
    if every:
        body = ["    s := 0", "    for e in U.A { s += e.x }", '    print_i64("s", s)']
        trapped = True
    for index in range(0 if every else 8):
        text, step = rng.choice(ROW_SUMS)
        start = rng.choice([0, HI - (1 << 62), LO + (1 << 62), HI // 2, HI - 5000, LO + 5000])
        # where the running total goes from zero, to end on a limit or one past it
        s = low = high = 0
        try:
            for x, v in table:
                s = step(s, x, v)
                low, high = min(low, s), max(high, s)
            if rng.random() < 0.6:
                past = int(rng.random() < 0.1)
                edge = HI - high + past if high >= -low else LO - low - past
                start = edge if LO <= edge <= HI else start
            value = total(step, table, start)
        except Trap:
            if rng.random() > 0.15 and index < 7:
                continue
            value = None
        body += [f"    s{index} := {start}", f"    for e in U.A {{ {text.format(s=f's{index}')} }}",
                 f'    print_i64("s{index}", s{index})']
        if value is None:
            trapped = True
            break
        expected.append(f"s{index}: {value}")
    source = f"""import "std/io"

table U [cap 70000] {{ state A {{ x: i64, v: i64 }} }}

fn main() -> i64 {{
    xs := [{", ".join(str(x) for x, _ in seen)}]
    vs := [{", ".join(str(v) for _, v in seen)}]
    for i in 0..{rows} {{ _ := U.spawn_A(xs[i % {len(seen)}], vs[i % {len(seen)}]) }}
""" + "\n".join(body) + "\n    0\n}\n"
    return source, expected, trapped


def check_row_sums(tmp_path: Path, count: int = 24) -> int:
    traps = 0
    rng = random.Random(11)
    fixed = [HALF, -HALF, 2 * HALF, -2 * HALF, 1 << 62]  # each overflows within 3000 rows
    for case in range(count + len(fixed)):
        text, expected, trapped = row_sum_program(rng, fixed[case - count] if case >= count else 0)
        source = tmp_path / f"rows{case}.zc"
        source.write_text(text)
        build(source, tmp_path / "plain", "--no-block-columns", "--emit-c", str(tmp_path / "rows.c"))
        assert "zc_zs_" in (tmp_path / "rows.c").read_text(), f"no chunked sum:\n{text}"
        build(source, tmp_path / "plain", "--no-block-columns")
        run = subprocess.run([*LINE_BUFFERED, str(tmp_path / "plain")], capture_output=True, text=True, timeout=600)
        if LINE_BUFFERED or not trapped:
            assert run.stdout.splitlines() == expected, f"{run.stdout}\nmodel says {expected}\n{text}"
        assert (run.returncode != 0) == trapped, f"exit {run.returncode}, model trap {trapped}\n{text}\n{run.stderr}"
        traps += trapped
    assert len(fixed) <= traps < count + len(fixed), f"{traps} trap"
    return traps


# `+=` and `-=` on plain i32 columns run a chunk at a time, wrapping, and put it
# back when a row overflowed: the program must stop on the row the loop as
# written stops on, with its message.
# (text, [(target, sign, source column or None for the step)], condition)
ROW_WRITES = [
    ("e.x += k", [("x", "+", None)], None),
    ("e.x -= k", [("x", "-", None)], None),
    ("e.x += e.a", [("x", "+", "a")], None),
    ("e.y -= e.a", [("y", "-", "a")], None),
    ("if e.v > 0 {{ e.x += e.a }}", [("x", "+", "a")], lambda r: r["v"] > 0),
    ("if e.a >= 3i32 {{ e.y -= k }}", [("y", "-", None)], lambda r: r["a"] >= 3),
    ("e.x += k; e.y -= e.a", [("x", "+", None), ("y", "-", "a")], None),
    ("if e.v != 1 {{ e.x -= e.a; e.y += k }}", [("x", "-", "a"), ("y", "+", None)], lambda r: r["v"] != 1),
    ("e.x += e.y", [("x", "+", "y")], None),
    ("e.x += e.x", [("x", "+", "x")], None),
    ("if e.x > 0 {{ e.x -= 7i32 }}", [("x", "-", 7)], lambda r: r["x"] > 0),
]
I32_LOW, I32_HIGH = LIMITS["i32"]
NEAR_I32 = [I32_HIGH, I32_HIGH - 1, I32_HIGH - 5000, I32_LOW, I32_LOW + 1, I32_LOW + 5000, 0, 1, -1, 1 << 30]


def row_write_program(rng: random.Random):
    """`(source, what it prints, the trap message or None)`."""
    rows = rng.choice([1, 1024, 1025, 3000, 5000])
    period = min(rows, 97)
    seen = [{"x": rng.randrange(-200, 200), "y": rng.randrange(-200, 200), "a": rng.randrange(0, 9),
             "v": rng.randrange(-2, 3)} for _ in range(period)]
    for _ in range(rng.choice([0, 1, 1, 3])):  # a few rows on a limit
        seen[rng.randrange(period)][rng.choice("xya")] = rng.choice(NEAR_I32)
    table = [dict(seen[i % period]) for i in range(rows)]
    body, expected, message = [], [], None
    for index in range(12):
        text, writes, holds = rng.choice(ROW_WRITES)
        k = rng.choice([0, 1, -1, 3, 5000, -5000, I32_HIGH // 3, I32_HIGH, I32_LOW])
        after = [dict(r) for r in table]
        trap = None
        for row in after:
            if holds is not None and not holds(row):
                continue
            for target, sign, source in writes:
                term = k if source is None else source if isinstance(source, int) else row[source]
                value = row[target] + term if sign == "+" else row[target] - term
                if not I32_LOW <= value <= I32_HIGH:
                    trap = (f"zclang runtime trap: signed i32 overflow in {sign} "
                            f"({row[target] % (1 << 64)}, {term % (1 << 64)})")
                    break
                row[target] = value
            if trap:
                break
        if trap and rng.random() > 0.12 and index < 11:
            continue
        body += [f"    k = {k}i32", f"    for e in U.A {{ {text.format()} }}"]
        if trap:
            message = trap
            break
        table = after
        body += [f"    s{index} := 0", f"    t{index} := 0",
                 f"    for e in U.A {{ s{index} += e.x as i64; t{index} += e.y as i64 }}",
                 f'    print_i64("x", s{index})', f'    print_i64("y", t{index})']
        expected += [f"x: {sum(r['x'] for r in table)}", f"y: {sum(r['y'] for r in table)}"]
    columns = [", ".join(f"{r[name]}i32" for r in seen) for name in "xyav"]
    source = f"""import "std/io"

table U [cap 70000] {{ state A {{ x: i32, y: i32, a: i32, v: i32 }} }}

fn main() -> i64 {{
    xs := [{columns[0]}]
    ys := [{columns[1]}]
    as_ := [{columns[2]}]
    vs := [{columns[3]}]
    for i in 0..{rows} {{ _ := U.spawn_A(xs[i % {period}], ys[i % {period}], as_[i % {period}], vs[i % {period}]) }}
    k := 0i32
""" + "\n".join(body) + "\n    0\n}\n"
    return source, expected, message


def check_row_writes(tmp_path: Path, count: int = 30) -> int:
    traps = 0
    rng = random.Random(5)
    seen = 0
    for case in range(count):
        text, expected, message = row_write_program(rng)
        source = tmp_path / f"writes{case}.zc"
        source.write_text(text)
        build(source, tmp_path / "plain", "--no-block-columns", "--emit-c", str(tmp_path / "writes.c"))
        seen += ">> 31) == 0u" in (tmp_path / "writes.c").read_text()
        build(source, tmp_path / "plain", "--no-block-columns")
        run = subprocess.run([*LINE_BUFFERED, str(tmp_path / "plain")], capture_output=True, text=True, timeout=600)
        if LINE_BUFFERED or not message:
            assert run.stdout.splitlines() == expected, f"{run.stdout}\nmodel says {expected}\n{text}"
        assert (run.returncode != 0) == bool(message), f"exit {run.returncode}, model {message}\n{run.stderr}\n{text}"
        if message:
            assert run.stderr.strip() == message, f"{run.stderr}\nmodel says {message}\n{text}"
        traps += bool(message)
    assert 0 < traps < count, f"{traps} of {count} trap"
    assert seen > count // 2, f"only {seen} programs run writes by chunk"
    return traps


def main() -> int:
    if sys.platform == "win32":
        print("[SKIP] block columns are off on Windows")
        return 0
    first = int(sys.argv[1]) if len(sys.argv) > 1 else 1
    count = int(sys.argv[2]) if len(sys.argv) > 2 else 24
    seen = {"zc_rt_i64_sum_fits": 0, "zc_col_try_add": 0, "zc_col_match_range": 0, "zc_col_count_range": 0,
            "zc_col_bits": 0, "zc_col_sum_chunk": 0, "zc_col_narrow": 0, "zc_col_sum_where": 0, "zc_col_add_undo": 0, "zc_col_wrap_add": 0,
            "zc_col_limit": 0}
    traps = 0
    with tempfile.TemporaryDirectory() as tmp:
        tmp_path = Path(tmp)
        edges = check_edges(tmp_path) + check_narrow_edges(tmp_path) if count >= 24 else 0
        if count >= 24:
            check_row_sums(tmp_path)
            check_row_writes(tmp_path)
        for seed in range(first, first + count):
            text, expected, trapped = program(seed)
            traps += trapped
            source = tmp_path / f"p{seed}.zc"
            source.write_text(text)
            emitted = tmp_path / f"p{seed}.c"
            build(source, tmp_path / "blocks", "--emit-c", str(emitted))
            code = emitted.read_text()
            assert "zc_col_open" in code, f"seed {seed}: the columns are not in blocks"
            for key in seen:
                seen[key] += code.count(key)
            build(source, tmp_path / "blocks")
            build(source, tmp_path / "plain", "--no-block-columns")
            results = {}
            for name in ("blocks", "plain"):
                # line buffered, so that what was printed before a trap is not lost with it
                command = [*LINE_BUFFERED, str(tmp_path / name)]
                run = subprocess.run(command, capture_output=True, text=True, timeout=600)
                results[name] = (run.returncode, run.stdout.splitlines(), run.stderr)
            keep = f"seed {seed}:\n{text}"
            code_, out, err = results["blocks"]
            if trapped and not LINE_BUFFERED:
                out = expected
            assert out == expected, f"{keep}\nblocks printed\n{out}\nmodel says\n{expected}"
            assert (code_ != 0) == trapped, f"{keep}\nexit {code_}, model trap {trapped}\n{err}"
            assert results["plain"] == results["blocks"], f"{keep}\nplain {results['plain']}\nblocks {results['blocks']}"
    if count >= 24:
        missing = [k for k, v in seen.items() if not v]
        assert not missing, f"shortcuts never emitted: {missing}"
        assert traps, "no program traps"
    print(f"[PASS] {count} random programs match the model ({traps} stop on an overflow), {edges} edge cases")
    return 0


if __name__ == "__main__":
    sys.exit(main())
