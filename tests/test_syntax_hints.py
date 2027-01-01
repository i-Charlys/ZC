#!/usr/bin/env python3
"""A syntax error from another language's habit says how ZC writes it."""
from __future__ import annotations

import pathlib
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT))

from zclang.errors import ZcError  # noqa: E402
from zclang.parser import parse_source  # noqa: E402

MAIN = "fn main() -> i64 {{\n    x := 1\n    {}\n    x\n}}\n"

CASES = {
    "def main():\n    return 0\n": "fn name(",
    "class P {}\n": "`struct`",
    MAIN.format("if x > 0 { x += 1 } elif x < 0 { x -= 1 }"): "`else if`",
    MAIN.format("int y = 5;"): "x := value",
    MAIN.format("x++"): "x += 1",
    MAIN.format("for (i = 0; i < 10; i++) { x += i }"): "for i in 0..n",
    MAIN.format("loop { break }"): "while cond",
    "fn add(a: i64, b: i64) i64 { a + b }\n": "`->`",
    "struct P { x: i64; y: i64 }\n": "with `,`",
}

MISSING_BRACE = """fn main() -> i64 {
    x := 1
    if x > 0 {
        x += 1

    x
}
"""


def _fail(src: str) -> ZcError:
    try:
        parse_source(src)
    except ZcError as err:
        return err
    raise AssertionError(f"parsed, expected a syntax error:\n{src}")


def test_hints() -> None:
    for src, want in CASES.items():
        diag = _fail(src).primary
        assert want in (diag.hint or ""), (src, diag.message, diag.hint)


def test_missing_brace_points_at_its_block() -> None:
    diag = _fail(MISSING_BRACE).primary
    assert [r.span.start_line for r in diag.related] == [3], diag


def test_the_words_stay_usable_as_names() -> None:
    parse_source("fn main() -> i64 { elif := 1\n loop := 2\n class := 3\n elif + loop + class }\n")


if __name__ == "__main__":
    tests = [test_hints, test_missing_brace_points_at_its_block, test_the_words_stay_usable_as_names]
    for fn in tests:
        fn()
        print(f"PASS {fn.__name__}")
    print(f"ALL {len(tests)}/{len(tests)} PASSED")
