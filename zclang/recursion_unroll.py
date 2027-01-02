"""Inline a tree recursion into itself twice.

gcc does this to small recursive functions and clang does not, so the same
walk took twice as long with clang. The generated C spells it out: `f` calls an
inlined copy of itself, which calls another, which calls `f`. Every copy is the
same body, so results, checks and traps are those of the plain recursion.
"""

from __future__ import annotations

from typing import Any, List, Sequence

from zclang.ast import ArrayFillExpr, ArrayLitExpr, ArrayRepeatExpr, MatchExpr, RegionExpr, UninitExpr
from zclang.simd_clones import _nodes

LEVELS = 2
# larger bodies gain nothing from it and grow the stack frame
MAX_LINES = 60

PREAMBLE = [
    "#if defined(__GNUC__) && defined(__OPTIMIZE__)",
    "#define ZC_UNROLLED static inline __attribute__((always_inline))",
    "#else",
    "#define ZC_UNROLLED static inline",
    "#endif",
    "",
]


def worth_unrolling(body: Any, name: str, body_lines: Sequence[str]) -> bool:
    """A small body that calls `name` at least twice and holds no array of its own:
    each level kept in one stack frame would hold another copy of it. A `switch` on
    an enum is left alone, with the cell reuse that comes with it."""
    calls = sum(line.count(f"{name}(") for line in body_lines)
    if calls < 2 or len(body_lines) > MAX_LINES:
        return False
    excluded = (ArrayFillExpr, ArrayLitExpr, ArrayRepeatExpr, MatchExpr, RegionExpr, UninitExpr)
    return not any(isinstance(node, excluded) for node in _nodes(body))


def unrolled_definitions(
    sig: str, ret_c: str, name: str, params: Sequence[str], body_lines: List[str]
) -> str:
    """The C text replacing the single definition of the recursive function `name`."""
    param_list = ", ".join(params)
    body = "\n".join(body_lines)
    out: List[str] = []
    callee = name
    for level in range(LEVELS, 0, -1):
        copy = f"{name}__u{level}"
        out += [f"ZC_UNROLLED {ret_c} {copy}({param_list}) {{", body.replace(f"{name}(", f"{callee}("), "}"]
        callee = copy
    out += [sig + " {", body.replace(f"{name}(", f"{callee}("), "}"]
    return "\n".join(out)
