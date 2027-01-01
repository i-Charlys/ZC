#!/usr/bin/env python3
"""Table loops that settle a whole chunk from its block's window (`zclang/block_loops.py`).

Random programs, with values near the `i64` limits, must print what a Python model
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


class Trap(Exception):
    pass


def checked(v: int) -> int:
    if not LO <= v <= HI:
        raise Trap
    return v


def wrapped(v: int) -> int:
    return (v - LO) % (1 << 64) + LO


OPS = {
    "<": int.__lt__, "<=": int.__le__, ">": int.__gt__, ">=": int.__ge__,
    "==": int.__eq__, "!=": int.__ne__,
}


class State:
    def __init__(self) -> None:
        self.cols = {"x": [], "y": [], "z": []}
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
        col = rng.choice("xyz")
        return f"e.{col}", lambda s, i: s.cols[col][i]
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
        v = rng.choice(st.cols[rng.choice("xyz")])
        return max(LO, min(HI, v + rng.randrange(-2, 3)))
    return rng.randrange(-5, 201)


def accumulate(rng: random.Random, st: State, acc: str):
    left, left_of = atom(rng, st)
    wrap = rng.random() < 0.3
    minus = rng.random() < 0.3
    op = ("-" if minus else "+") + ("%" if wrap else "")
    if rng.random() < 0.35:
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


def shift(rng: random.Random, st: State, col: str):
    minus, wrap = rng.random() < 0.4, rng.random() < 0.2
    if rng.random() < 0.7:
        k = rng.choice([0, 1, 3, 300, 70000, rng.randrange(-5, 6), constant(rng, st)])
        text, value = str(k), lambda s: k
    else:
        name = rng.choice(["k0", "k1"])
        text, value = name, lambda s: s.vars[name]
    op = ("-" if minus else "+") + ("%" if wrap else "")
    line = f"e.{col} = e.{col} {op} {text}" if wrap or rng.random() < 0.3 else f"e.{col} {op}= {text}"

    def row(s, i):
        v = s.cols[col][i] - value(s) if minus else s.cols[col][i] + value(s)
        s.cols[col][i] = wrapped(v) if wrap else checked(v)

    return line, row


def tree(rng: random.Random, st: State, depth: int):
    """A value over columns and constants, as a column takes it."""
    if depth == 0 or rng.random() < 0.35:
        return atom(rng, st)
    left, left_of = tree(rng, st, depth - 1)
    right, right_of = tree(rng, st, depth - 1)
    op = rng.choice(["+", "+", "-", "*", "+%", "-%", "*%"])

    def value(s, i):
        a, b = left_of(s, i), right_of(s, i)
        v = a + b if op[0] == "+" else a - b if op[0] == "-" else a * b
        return wrapped(v) if op.endswith("%") else checked(v)

    return f"({left} {op} {right})", value


def update(rng: random.Random, st: State, col: str):
    """`e.col = ...` or `e.col op= ...` from other columns."""
    text, value = tree(rng, st, 2)
    if rng.random() < 0.5:
        def row(s, i):
            s.cols[col][i] = value(s, i)

        return f"e.{col} = {text}", row
    op = rng.choice(["+", "+", "-", "*", "+%", "*%"])

    def compound(s, i):
        b = value(s, i)
        a = s.cols[col][i]
        v = a + b if op[0] == "+" else a - b if op[0] == "-" else a * b
        s.cols[col][i] = wrapped(v) if op.endswith("%") else checked(v)

    if op.endswith("%"):  # there is no `+%=`
        return f"e.{col} = e.{col} {op} {text}", compound
    return f"e.{col} {op}= {text}", compound


def condition(rng: random.Random, st: State):
    col = rng.choice("xyz")
    op = rng.choice(list(OPS))
    right, right_of = atom(rng, st)
    while right.startswith("e."):
        right, right_of = atom(rng, st)
    text = f"e.{col} {op} {right}" if rng.random() < 0.8 else f"{right} {op} e.{col}"
    if text.startswith("e."):
        return text, lambda s, i: OPS[op](s.cols[col][i], right_of(s, i))
    return text, lambda s, i: OPS[op](right_of(s, i), s.cols[col][i])


def loop_body(rng: random.Random, st: State):
    """One loop: a few statements, maybe under a condition."""
    kinds = ["sum", "filter", "shift", "cond_shift", "update", "cond_update", "max", "other", "acc_test"]
    kind = rng.choices(kinds, [5, 5, 3, 3, 4, 3, 1, 3, 1])[0]
    if kind == "max":
        col = rng.choice("xyz")
        op = rng.choice([">", "<"])

        def row(s, i):
            if OPS[op](s.cols[col][i], s.vars["m"]):
                s.vars["m"] = s.cols[col][i]

        return f"if e.{col} {op} m {{ m = e.{col} }}", row
    if kind == "acc_test":
        col = rng.choice("xyz")

        def row(s, i):
            if s.cols[col][i] > s.vars["s0"]:
                s.vars["s0"] = checked(s.vars["s0"] + 1)

        return f"if e.{col} > s0 {{ s0 += 1 }}", row
    parts = []
    if kind in ("sum", "filter"):
        for acc in rng.choices(["s0", "s1", "s2"], k=rng.choice([1, 1, 1, 2, 3])):
            parts.append(accumulate(rng, st, acc))
    elif kind in ("shift", "cond_shift"):
        for col in rng.choices("xyz", k=rng.choice([1, 1, 2])):
            parts.append(shift(rng, st, col))
    elif kind in ("update", "cond_update"):
        for col in rng.choices("xyz", k=rng.choice([1, 1, 2, 3])):
            parts.append(update(rng, st, col) if rng.random() < 0.8 else shift(rng, st, col))
    else:  # a body no shortcut knows: rows are still skipped under a condition
        col, other = rng.sample("xyz", 2)
        k = rng.choice([1, 3, -1, 1000003])
        what = rng.randrange(3)
        if what == 0:
            def row(s, i):
                s.cols[col][i] = s.cols[other][i]
            parts.append((f"e.{col} = e.{other}", row))
        elif what == 1:
            def row(s, i):
                s.cols[col][i] = wrapped(s.cols[col][i] * k)
            parts.append((f"e.{col} = e.{col} *% {k}", row))
        else:
            def row(s, i):
                s.vars["s1"] = wrapped(wrapped(s.vars["s1"] * 31) + s.cols[col][i])
            parts.append((f"s1 = s1 *% 31 +% e.{col}", row))
    text = "; ".join(t for t, _ in parts)
    rows = [r for _, r in parts]

    def every(s, i):
        for r in rows:
            r(s, i)

    if kind in ("filter", "cond_shift", "cond_update") or (kind == "other" and rng.random() < 0.6):
        test, holds = condition(rng, st)

        def guarded(s, i):
            if holds(s, i):
                every(s, i)

        return f"if {test} {{ {text} }}", guarded
    return text, every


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
    return rows, out


def lit(v: int) -> str:
    return str(v)


def program(seed: int):
    rng = random.Random(seed)
    st = State()
    lines = ['import "std/io"', "", "table U [cap 70000] { state A { x: i64, y: i64, z: i64 } }", "", "fn main() -> i64 {"]
    for _ in range(rng.randrange(1, 6)):
        rows, ((bx, mx, sx), (by, my, sy), (bz, mz, sz)) = segment(rng)
        lines.append(
            f"    for i in 0..{rows} {{ _ := U.spawn_A({lit(bx)} + (i as i64 * {mx}) % {sx}, "
            f"{lit(by)} + (i as i64 * {my}) % {sy}, {lit(bz)} + (i as i64 * {mz}) % {sz}) }}"
        )
        st.cols["x"] += [bx + (i * mx) % sx for i in range(rows)]
        st.cols["y"] += [by + (i * my) % sy for i in range(rows)]
        st.cols["z"] += [bz + (i * mz) % sz for i in range(rows)]
    for name in ["s0", "s1", "s2", "m", "k0", "k1", "h"]:
        v = 0
        if name in ("k0", "k1"):
            v = constant(rng, st)
        elif name != "h" and rng.random() < 0.2:
            v = rng.choice([HI - 5000, LO + 5000, HI // 2])
        st.vars[name] = v
        lines.append(f"    {name} := {lit(v)}")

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
            lines.append("    h = 0")
            lines.append("    for e in U.A { h = h *% 1000003 +% e.x *% 3 +% e.y *% 5 +% e.z }")
            h = 0
            for x, y, z in zip(st.cols["x"], st.cols["y"], st.cols["z"]):
                h = wrapped(wrapped(h * 1000003) + wrapped(x * 3) + wrapped(y * 5) + z)
            st.vars["h"] = h
            for name in ["s0", "s1", "s2", "m", "h"]:
                lines.append(f'    print_i64("{name}", {name})')
                expected.append(f"{name}: {st.vars[name]}")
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
    half, root = 1 << 31, 1 << 32
    for past in (0, 1):
        yield "add", (HI - 5000, 5000 + past), "e.z = e.x + e.y", "", past
        yield "add-low", (LO + 5000, -5000 - past), "e.z = e.x + e.y", "", past
        yield "sub", (HI - 5000, -5000 - past), "e.z = e.x - e.y", "", past
        yield "sub-low", (LO + 5000, 5000 + past), "e.z = e.x - e.y", "", past
        yield "mul", (half, root - 1 + past), "e.z = e.x * e.y", "", past
        yield "mul-low", (-half, root + past), "e.z = e.x * e.y", "", past
        yield "compound", (HI - 5000, 5000 + past), "e.x += e.y", "", past
        yield "twice", (HI - 10000, 5000 + past), "e.x += e.y; e.z = e.x + e.y", "", past
        yield "picked", (HI - 5000, 5000 + past), "if e.y > 4000 { e.z = e.x + e.y }", "", past
        yield "after", (HI - 5000, 5000 + past), "if e.y > 4000 { e.x += 0; e.x += e.y }", "", past
        yield "by-local", (HI - 5000, 0), "e.z = e.x + k", f"k := {5000 + past}", past
        # a sum of products where one column is small and the other is not
        yield "dot", (3, HI // 4), "s += e.x * e.y", "room", past
        yield "dot-back", (HI // 4, 3), "s += e.x * e.y", "room", past
        yield "square", (half, 0), "s += e.x * e.x", "room", past
        yield "picked-sum", (7, HI - 5000), "if e.x == 7 { s += e.y }", "room", past
    # the extreme row is left alone: nothing to stop for
    yield "spared", (HI - 5000, 5001), "if e.y < 4000 { e.z = e.x + e.y }", "", 0
    yield "wraps", (HI - 5000, 5001), "e.z = e.x +% e.y; e.x = e.z *% e.y", "", 0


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
            if "if" in loop:
                total += b if a == 7 else 0
            else:
                total += a * (a if "e.x * e.x" in loop else b)
            low, high = min(low, total), max(high, total)
        if not LO <= total <= HI or high - low > HI:
            return None
        setup = f"s := {HI - high + past}"
        if HI - high + past > HI:
            return None
    return f"""import "std/io"

table U [cap 70000] {{ state A {{ x: i64, y: i64, z: i64 }} }}

fn main() -> i64 {{
    for i in 0..{rows} {{ _ := U.spawn_A({bx} + (i as i64) % {sx}, {by} + (i as i64 * 7) % {sy}, 0) }}
    _ := U.spawn_A({extreme[0]}, {extreme[1]}, 0)
    {setup}
    for e in U.A {{ {loop} }}
    h := 0
    for e in U.A {{ h = h *% 1000003 +% e.x *% 3 +% e.y *% 5 +% e.z }}
    print_i64("h", h)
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


def main() -> int:
    if sys.platform == "win32":
        print("[SKIP] block columns are off on Windows")
        return 0
    first = int(sys.argv[1]) if len(sys.argv) > 1 else 1
    count = int(sys.argv[2]) if len(sys.argv) > 2 else 24
    seen = {"zc_rt_i64_sum_fits": 0, "zc_col_shift": 0, "zc_col_match_range": 0, "zc_col_count_range": 0,
            "zc_col_sum_bits": 0, "zc_col_in(": 0, "zc_col_sum_where": 0, "zc_col_dot": 0, "zc_iv_op": 0}
    traps = 0
    with tempfile.TemporaryDirectory() as tmp:
        tmp_path = Path(tmp)
        edges = check_edges(tmp_path) if count >= 24 else 0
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
