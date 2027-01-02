#!/usr/bin/env python3
"""Column sums checked once per packet of rows: same values, same traps."""

from __future__ import annotations

import os
import subprocess
import sys
import tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, ROOT)

from zclang.driver import compile_source  # noqa: E402

N = 10000  # three packets, the last one partly filled

TEMPLATE = '''
import "std/io"

table U [cap %(n)d] { state A { x: %(ty)s, v: %(ty)s, y: %(ty)s, n: u32 } }

fn move_by() {
    step: %(ty)s := 3
    for e in U.A {
        %(body)s
    }
}

fn main() -> i64 {
    for i in 0..%(n)d { _ := U.spawn_A(%(ty)s(i), 2, 100, u32(i)) }
    for e in U.A {
        if e.n == %(bad_row)du32 { e.x = %(bad_x)s }
    }
    move_by()
    s: i64 := 0
    for e in U.A { s = s +%% e.x as i64 +%% e.y as i64 *%% 31 }
    print_i64("s", s)
    0
}
'''

BODIES = {
    "literal": "e.x += 7",
    "negative": "e.x -= 7",
    "column": "e.x += e.v",
    "column_sub": "e.x -= e.v",
    "variable": "e.x += step",
    "two": "e.x += e.v\n        e.y -= e.v",
    "guarded": "if e.n > 5u32 { e.x += 7 }",
    "then_clamp": "e.x += 2\n        if e.x > 500 { e.x = 500 }",
    # The second sum reads a value the loop changed: it stays checked on each row.
    "written_operand": "e.v += 1\n        e.x += e.v",
    "twice": "e.x += 7\n        e.x += 7",
}


def _expected(name: str, ty: str, bad_row: int, bad_x: int):
    """The sum the program prints, or None if a sum overflows on some row."""
    top = 2**31 - 1 if ty == "i32" else 2**63 - 1
    low = -top - 1
    total = 0
    for i in range(N):
        x, v, y = i, 2, 100
        if i == bad_row:
            x = bad_x

        def add(a: int, b: int) -> int:
            if not low <= a + b <= top:
                raise OverflowError
            return a + b

        try:
            if name == "literal":
                x = add(x, 7)
            elif name == "negative":
                x = add(x, -7)
            elif name == "column":
                x = add(x, v)
            elif name == "column_sub":
                x = add(x, -v)
            elif name == "variable":
                x = add(x, 3)
            elif name == "two":
                x = add(x, v)
                y = add(y, -v)
            elif name == "guarded":
                if i > 5:
                    x = add(x, 7)
            elif name == "then_clamp":
                x = add(x, 2)
                x = min(x, 500)
            elif name == "written_operand":
                v = add(v, 1)
                x = add(x, v)
            elif name == "twice":
                x = add(add(x, 7), 7)
        except OverflowError:
            return None
        total += x + y * 31
    return (total + 2**63) % 2**64 - 2**63


def _run(source: str, tmp: str, name: str, cc: str):
    out = os.path.join(tmp, name)
    c_path = out + ".c"
    compile_source(source, filename=out + ".zc", out_bin=out, emit_c_path=c_path, cc=cc)
    with open(c_path, encoding="utf-8") as fh:
        c_code = fh.read()
    return subprocess.run([out], capture_output=True, text=True, timeout=60), c_code


def test_same_values_and_traps() -> None:
    edges = {"i32": (2**31 - 1, -(2**31)), "i64": (2**63 - 1, -(2**63))}
    with tempfile.TemporaryDirectory() as tmp:
        for ty, (top, low) in edges.items():
            for name, body in BODIES.items():
                downward = name in ("negative", "column_sub")
                edge = low if downward else top
                near = edge + (10 if downward else -20)
                # No row near the edge, one that still fits, one that overflows in
                # the first, a middle and the last packet.
                for bad_row, bad_x in ((0, 0), (5000, near), (17, edge), (5000, edge), (N - 1, edge)):
                    bad_text = str(bad_x) if bad_x != low else f"{low + 1} - 1"
                    source = TEMPLATE % {"n": N, "ty": ty, "body": body, "bad_row": bad_row, "bad_x": bad_text}
                    r, c_code = _run(source, tmp, f"{name}_{ty}", "gcc")
                    # An `i64` column keeps the check on each row, which is faster there.
                    assert ("zc_over_" in c_code) == (ty == "i32"), f"{name} {ty}: packet test"
                    want = _expected(name, ty, bad_row, bad_x)
                    if want is None:
                        assert r.returncode != 0 and "overflow" in r.stderr, (name, ty, bad_row, r)
                    else:
                        assert r.returncode == 0 and str(want) in r.stdout, (name, ty, bad_row, want, r)
                print(f"[PASS] {name} {ty}")


def test_left_checked_row_by_row() -> None:
    bodies = {
        "read_after_write": "e.x = 1\n        e.x += 7",
        "break": "if e.n > 5u32 { break }\n        e.x += 7",
        "inner_loop": "for _k in 0..2 { e.x += 7 }",
        "operand_written_later": "e.x += e.v\n        e.v = 0",
    }
    with tempfile.TemporaryDirectory() as tmp:
        for name, body in bodies.items():
            source = TEMPLATE % {"n": N, "ty": "i32", "body": body, "bad_row": 0, "bad_x": "0"}
            r, c_code = _run(source, tmp, name, "gcc")
            assert r.returncode == 0, (name, r)
            packed = "zc_over_" in c_code
            assert not packed, (name, packed)
            print(f"[PASS] {name}")


if __name__ == "__main__":
    test_same_values_and_traps()
    test_left_checked_row_by_row()
