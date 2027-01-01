#!/usr/bin/env python3
"""Programs that type-check must also build: enum definitions and dropped values."""

from __future__ import annotations

import pathlib
import subprocess
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parent.parent
ZC_BIN = [sys.executable, str(ROOT / "bin" / "zc")]

# Every program exits 0 when it computes the right values.
PROGRAMS = {
    # structs holding enums, optionals of enums and payload enums
    "enum_in_struct": """
struct V { x: u32 }
enum Color { Red, Green, Blue }
enum Shape { Dot, Box(V), Tinted(Color) }
struct Node { c: Color, pair: (Color, Shape), fixed: Color[3], maybe: ?Shape, r: ?Color }
fn code(c: Color) -> u32 { switch c { Red => 1u32, Green => 2u32, Blue => 3u32 } }
fn main() -> i32 {
    n := Node { c: Color.Green, pair: (Color.Red, Shape.Tinted(Color.Blue)), fixed: [Color.Blue; 3], maybe: Some(Shape.Box(V { x: 9u32 })), r: None }
    s := switch n.maybe ?? Shape.Dot { Box(v) => v.x, _ => 0u32 }
    i32(code(n.c) + code(n.fixed[1]) + code(n.r ?? Color.Red) + s) - 15
}
""",
    # a call result dropped at the end of a `defer` block
    "defer_drops_value": """
fn side(v: u32) -> u32 { v }
fn f(v: u32) {
    guard v < 64u32 else { return }
    defer { side(v) }
    _b := side(v)
}
fn main() -> i32 {
    f(1u32)
    defer { side(1u32) }
    0
}
""",
}


def main() -> int:
    failures: list[str] = []
    with tempfile.TemporaryDirectory() as d:
        tmp = pathlib.Path(d)
        for name, src in PROGRAMS.items():
            (tmp / f"{name}.zc").write_text(src, encoding="utf-8")
            exe = tmp / f"{name}.bin"
            res = subprocess.run(ZC_BIN + [f"{name}.zc", "-o", str(exe)], capture_output=True, text=True, cwd=d)
            if res.returncode != 0:
                failures.append(f"{name}: did not build\n{res.stdout}{res.stderr}")
                continue
            ran = subprocess.run([str(exe)], capture_output=True, text=True)
            if ran.returncode != 0:
                failures.append(f"{name}: rc={ran.returncode} {ran.stderr!r}")
    for failure in failures:
        print(f"FAIL {failure}")
    if not failures:
        print(f"OK {len(PROGRAMS)} programs build and run")
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
