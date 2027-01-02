#!/usr/bin/env python3
"""A counter that starts from a constant and grows by bounded steps inside `for` loops of
bounded length cannot overflow, so its steps carry no check. Any other counter keeps it."""

from __future__ import annotations

import re
import subprocess
import sys
import tempfile
from pathlib import Path

ZC = Path(__file__).resolve().parent.parent / "bin" / "zc"
EXE = "p.exe" if sys.platform == "win32" else "p"  # binary name

# name: body of `fn p_name(const s: u8[], n: i64) -> i64`, returning the counter `x`
BOUNDED = {
    "step": "x := 0\n    for _i in 0..s.len { x += 1 }\n    x",
    "bytes": "x := 7\n    for i in 0..s.len { x += i64(s[i]) }\n    x",
    "nested": "x := 0\n    for _i in 0..s.len { run := 0\n        for _j in 0..255 { run += 1 }\n        x += run }\n    x",
    "reset": "x := 0\n    for _i in 0..s.len { x += 1\n        if x == 5 { x = 0 } }\n    x",
    "alias": "m := s.len\n    x := 0\n    for _i in 0..m { x += 4 }\n    x",
    "plain_add": "x := 0\n    for _i in 0..10 { x = x + 3 }\n    x",
}
UNBOUNDED = {
    "while_loop": "x := 0\n    i := 0\n    while i < n { x += 1\n        i += 1 }\n    x",
    "unknown_end": "x := 0\n    for _i in 0..n { x += 2 }\n    x",
    "unknown_step": "x := 0\n    for _i in 0..10 { x += n }\n    x",
    "huge_step": "x := 0\n    for _i in 0..4 { x += 4000000000000000000 }\n    x",
    "huge_loops": "x := 0\n    for _i in 0..4000000000 { for _j in 0..4000000000 { x += 1 } }\n    x",
    "huge_start": "x := 9223372036854775807\n    for _i in 0..4 { x += 1 }\n    x",
    "doubles": "x := 1\n    for _i in 0..70 { x += x }\n    x",
    "borrowed": "x := 0\n    bump(&x, n)\n    for _i in 0..10 { x += 1 }\n    x",
    "two_names": "x := n\n    for _i in 0..1 { x += 1 }\n    for i in 0..2 { x := i\n        _y := x }\n    x",
}

PROGRAM = """import "std/io"

fn bump(p: &i64, by: i64) {{ p += by }}

{functions}
fn main() -> i64 {{
    t := [200u8, 1u8, 2u8, 3u8, 4u8, 5u8, 6u8, 7u8, 8u8, 9u8, 10u8, 11u8]
{calls}    0
}}
"""


def program(cases: dict[str, str], calls: str) -> str:
    functions = "".join(
        f"fn p_{name}(const s: u8[], n: i64) -> i64 {{\n    {body}\n}}\n\n" for name, body in cases.items()
    )
    return PROGRAM.format(functions=functions, calls=calls)


def build(d: Path, source: str) -> str:
    (d / "p.zc").write_text(source, encoding="utf-8")
    for out in (["-o", str(d / EXE)], ["--emit-c", str(d / "p.c")]):
        r = subprocess.run([sys.executable, "-B", str(ZC), str(d / "p.zc"), *out],
                           capture_output=True, text=True, timeout=300)
        assert r.returncode == 0, r.stderr
    return (d / "p.c").read_text(encoding="utf-8")


def checked_steps(c: str, name: str) -> int:
    body = re.search(rf"^[^\n;]*zc_fn_p_{name}\([^;\n]*\) \{{\n.*?^\}}", c, re.M | re.S)
    assert body, name
    return len(re.findall(r"zc_rt_i64_add_chk\(", body.group(0)))


def test_bounded_counters_have_no_check() -> None:
    calls = "".join(f'    print_i64(c"{name}", p_{name}(t[0..12], 3))\n' for name in BOUNDED)
    with tempfile.TemporaryDirectory(prefix="zc_steps_") as td:
        d = Path(td)
        c = build(d, program(BOUNDED, calls))
        for name in BOUNDED:
            assert checked_steps(c, name) == 0, name
        got = subprocess.run([str(d / EXE)], capture_output=True, text=True, timeout=60)
        assert got.returncode == 0, got.stderr
        assert got.stdout.split() == ["step:", "12", "bytes:", "273", "nested:", "3060",
                                      "reset:", "2", "alias:", "48", "plain_add:", "30"], got.stdout


def test_other_counters_keep_it() -> None:
    with tempfile.TemporaryDirectory(prefix="zc_steps_") as td:
        d = Path(td)
        c = build(d, program(UNBOUNDED, ""))
        for name in UNBOUNDED:
            assert checked_steps(c, name) > 0, name


def test_overflow_still_stops() -> None:
    for name, n in (("huge_step", 0), ("huge_start", 0), ("unknown_step", 4000000000000000000),
                    ("doubles", 0)):
        with tempfile.TemporaryDirectory(prefix="zc_steps_") as td:
            d = Path(td)
            build(d, program({name: UNBOUNDED[name]}, f'    print_i64(c"got", p_{name}(t[0..12], {n}))\n'))
            got = subprocess.run([str(d / EXE)], capture_output=True, text=True, timeout=60)
            assert got.returncode != 0 and "overflow" in got.stderr, (name, got.stdout, got.stderr)
            assert "got" not in got.stdout, (name, got.stdout)


if __name__ == "__main__":
    test_bounded_counters_have_no_check()
    test_other_counters_keep_it()
    test_overflow_still_stops()
    print("test_bounded_steps: OK")
