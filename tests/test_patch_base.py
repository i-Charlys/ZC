#!/usr/bin/env python3
"""A patch applies to the rows it was diffed from, and to no others.

On other rows `apply_patch` used to write what had changed and leave the rest:
rows appeared twice, without any message.
"""

from __future__ import annotations

import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent

HEAD = """
struct P { x: i64, y: i32 }
table T [cap 16] { id: i64, v: i64, p: P, path: [u8; 3] }

fn sum() -> i64 {
    s: i64 := 0
    for r in T {
        s = s *% 31 +% r.id *% 7 +% r.v +% r.p.x +% i64(r.path[1])
    }
    s
}

fn add(id: i64) {
    _h := T.spawn(id, id * 10, P { x: id, y: 0i32 }, [1u8, 2u8, 3u8])
}
"""

# Patches chain: each one applies where the one before leads.
RIGHT = HEAD + """
fn main() -> i32 {
    add(1)
    add(2)
    add(3)
    s0 := T.snapshot()
    for r in T {
        if r.id == 2 {
            r.v = 21
            r.path[1] = 9u8
        }
    }
    add(4)
    first := T.diff(s0)
    at1 := sum()
    s1 := T.snapshot()
    for r in T {
        if r.id == 1 { T.delete(r.handle()) }
        else { r.p.x += 100 }
    }
    second := T.diff(s1)
    at2 := sum()
    T.restore(s0)
    // Reading the rows changes nothing.
    if sum() == at1 { return 3 }
    T.apply_patch(first)
    if sum() != at1 { return 1 }
    T.apply_patch(second)
    if sum() != at2 { return 2 }
    0
}
"""

WRONG = {
    "a row is gone": "    for r in T { if r.id == 1 { T.delete(r.handle()) } }\n",
    "a row is new": "    add(9)\n",
    "one value differs": "    for r in T { if r.id == 3 { r.v = 0 } }\n",
    "inside a column": "    for r in T { if r.id == 3 { r.path[2] = 0u8 } }\n",
    "already applied": "    T.apply_patch(d)\n",
}


def _program(change: str) -> str:
    return HEAD + f"""
fn main() -> i32 {{
    add(1)
    add(2)
    add(3)
    s := T.snapshot()
    for r in T {{ if r.id == 2 {{ r.v = 21 }} }}
    d := T.diff(s)
    T.restore(s)
{change}    T.apply_patch(d)
    0
}}
"""


def _run(source: str) -> subprocess.CompletedProcess:
    with tempfile.TemporaryDirectory(prefix="zc_patch_") as td:
        src = Path(td) / "p.zc"
        out = Path(td) / ("p.exe" if sys.platform == "win32" else "p")
        src.write_text(source, encoding="utf-8")
        flags = [] if sys.platform == "win32" else ["--sanitize", "ubsan"]
        cc = subprocess.run(
            [sys.executable, "-B", str(ROOT / "bin" / "zc"), str(src), "-o", str(out), *flags],
            capture_output=True, text=True, timeout=300,
        )
        assert cc.returncode == 0, cc.stderr
        return subprocess.run([str(out)], capture_output=True, text=True, timeout=120)


def main() -> int:
    got = _run(RIGHT)
    assert got.returncode == 0, (got.returncode, got.stderr)
    print("[PASS] patches apply in a chain on their own rows")
    for what, change in WRONG.items():
        got = _run(_program(change))
        assert got.returncode != 0 and "not the rows the patch was diffed from" in got.stderr, (
            what, got.returncode, got.stderr,
        )
    print("[PASS] on other rows apply_patch stops with a message")
    return 0


def test_patch_base() -> None:
    assert main() == 0


if __name__ == "__main__":
    sys.exit(main())
