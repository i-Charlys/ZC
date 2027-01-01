#!/usr/bin/env python3
"""`r.x op= y` on a table column is checked like `x op= y` on a local.

It used to be written as plain C: `i32::MAX + 1` printed -2147483648 and exited 0.
"""

from __future__ import annotations

import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent

HEAD = """
table T [cap 8] {{
    state A {{ x: {ty} }}
}}

fn main() -> i64 {{
    _h := T.spawn_A({start})
    for r in T.A {{ r.x {op}= {rhs} }}
    for r in T.A {{ if r.x == {want} {{ return 0 }} }}
    3
}}
"""

# (type, start, op, rhs)
TRAPS = [
    ("i32", "2147483647", "+", "1"),
    ("i32", "-2147483648", "-", "1"),
    ("i32", "65536", "*", "65536"),
    ("i32", "-2147483648", "/", "-1"),
    ("i32", "1", "/", "0"),
    ("i32", "1", "%", "0"),
    ("i64", "9223372036854775807", "+", "1"),
    ("i8", "127", "+", "1"),
    ("i16", "-32768", "-", "1"),
    ("u32", "1", "/", "0"),
    ("u32", "1", "%", "0"),
]

# (type, start, op, rhs, result): in range, or unsigned and wrapping as for a local
RUNS = [
    ("i32", "2147483646", "+", "1", "2147483647"),
    ("i32", "-7", "/", "2", "-3"),
    ("i32", "-7", "%", "2", "-1"),
    ("i8", "-128", "+", "127", "-1"),
    ("u8", "255", "+", "1", "0"),
    ("u32", "0", "-", "1", "4294967295"),
    ("i32", "12", "&", "10", "8"),
    ("i32", "12", "|", "3", "15"),
    ("i32", "12", "^", "10", "6"),
]


def build_and_run(program: str, d: Path) -> subprocess.CompletedProcess[str]:
    exe = d / ("p.exe" if sys.platform == "win32" else "p")
    (d / "p.zc").write_text(program, encoding="utf-8")
    cc = subprocess.run(
        [sys.executable, "-B", str(ROOT / "bin" / "zc"), str(d / "p.zc"), "-o", str(exe)],
        capture_output=True, text=True, timeout=180,
    )
    assert cc.returncode == 0, (program, cc.stderr)
    return subprocess.run([str(exe)], capture_output=True, text=True, timeout=30)


def main() -> int:
    failed = []
    with tempfile.TemporaryDirectory(prefix="zc_col_ovf_") as td:
        d = Path(td)
        for ty, start, op, rhs in TRAPS:
            got = build_and_run(HEAD.format(ty=ty, start=start, op=op, rhs=rhs, want="0"), d)
            if got.returncode == 0 or "zclang " not in got.stderr:
                failed.append(f"{ty} {start} {op}= {rhs}: exit {got.returncode}, no trap")
        for ty, start, op, rhs, want in RUNS:
            got = build_and_run(HEAD.format(ty=ty, start=start, op=op, rhs=rhs, want=want), d)
            if got.returncode != 0:
                failed.append(f"{ty} {start} {op}= {rhs}: exit {got.returncode} {got.stderr.strip()[-160:]}")
    for line in failed:
        print("[FAIL]", line)
    if not failed:
        print(f"[PASS] {len(TRAPS)} column operations trap and {len(RUNS)} give the right value")
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
