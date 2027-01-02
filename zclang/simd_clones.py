"""Build a second, AVX2 copy of the functions that walk arrays.

Without `--march` the C compiler may only use SSE2, which has half the width
and lacks several instructions, so a loop over a slice runs at half speed on
any recent x86. A function that qualifies is emitted as one body called from
two places: the plain path, and a function compiled for AVX2 that flattens the
body into itself and is entered only when the processor has it and the loop is
long. Short calls stay inlined and no source line is duplicated, so the checks
and the results are the same.
"""

from __future__ import annotations

from dataclasses import fields, is_dataclass
from typing import Any, Iterator, List, Optional, Sequence

from zclang.ast import (
    AssignStmt,
    BreakStmt,
    CallExpr,
    FieldExpr,
    FnDef,
    ForStmt,
    IdentExpr,
    IndexExpr,
    ParForStmt,
    RawBlockExpr,
    SourceSpan,
    WhileStmt,
)
from zclang.typesys import parse_int_prim_name

# Below this many iterations the call costs about what the wider registers save
MIN_TRIP = 32

PREAMBLE = [
    "/* MinGW GCC does not align the stack for 32 and 64 byte vectors (GCC bug 54412). */",
    "#if defined(__x86_64__) && defined(__GNUC__) && !defined(__TINYC__) && \\",
    "    defined(__OPTIMIZE__) && !defined(__AVX2__) && !defined(ZC_NO_SIMD_CLONES) && \\",
    "    !(defined(_WIN32) && !defined(__clang__))",
    # the copy is analysed with unknown arguments: constants pushed into it
    # only add false -Werror reports from gcc
    "#ifdef __clang__",
    '#define ZC_SIMD_AVX2 __attribute__((target("avx2"), noinline, flatten))',
    "#else",
    '#define ZC_SIMD_AVX2 __attribute__((target("avx2"), noipa, flatten))',
    "#endif",
    f"#define ZC_SIMD_USE(n) ((int64_t)(n) >= {MIN_TRIP} && __builtin_cpu_supports(\"avx2\"))",
    "#else",
    "#define ZC_SIMD_AVX2",
    "#define ZC_SIMD_USE(n) 0",
    "#endif",
    "",
]


def _nodes(node: Any) -> Iterator[Any]:
    if isinstance(node, (tuple, list)):
        for child in node:
            yield from _nodes(child)
    elif is_dataclass(node) and not isinstance(node, SourceSpan):
        yield node
        for f in fields(node):
            yield from _nodes(getattr(node, f.name))


def _is_conversion(call: CallExpr) -> bool:
    callee = call.callee
    return isinstance(callee, IdentExpr) and (
        parse_int_prim_name(callee.name) is not None or callee.name in ("f32", "f64")
    )


def _walks_an_array(loop: ForStmt) -> bool:
    indexes = False
    for node in _nodes(loop.body):
        if isinstance(node, (WhileStmt, BreakStmt, ParForStmt)):
            return False
        if isinstance(node, CallExpr) and not _is_conversion(node):
            return False
        indexes = indexes or isinstance(node, IndexExpr)
    return indexes


def may_evaluate_twice(body: Any) -> bool:
    """Whether running `body` a second time gives the same value and does nothing else."""
    return not any(
        isinstance(node, (AssignStmt, WhileStmt, ForStmt, ParForStmt, RawBlockExpr))
        or (isinstance(node, CallExpr) and not _is_conversion(node))
        for node in _nodes(body)
    )


def loop_length_param(fdef: FnDef) -> Optional[tuple]:
    """`(parameter name, is_len)` giving the length of the first loop over an
    array in `fdef`, or None when no loop is worth a second copy."""
    params = {p.name for p in fdef.params}
    for node in _nodes(fdef.body):
        if not isinstance(node, ForStmt):
            continue
        end = node.end
        if isinstance(end, FieldExpr) and end.field == "len":
            target, is_len = end.target, True
        else:
            target, is_len = end, False
        if isinstance(target, IdentExpr) and target.name in params and _walks_an_array(node):
            return target.name, is_len
    return None


def clone_definitions(
    ret_c: str, name: str, params: Sequence[str], body_lines: List[str], trip: str
) -> str:
    """The C text replacing the single definition of function `name`."""
    param_list = ", ".join(params)
    args = ", ".join(p.split()[-1].lstrip("*") for p in params)
    ret = "" if ret_c == "void" else "return "
    stop = "" if ret else " return;"
    return "\n".join(
        [f"ZC_MAYBE_UNUSED static inline {ret_c} {name}__body({param_list}) {{"]
        + body_lines
        + [
            "}",
            f"ZC_MAYBE_UNUSED ZC_SIMD_AVX2 static {ret_c} {name}__avx2({param_list}) {{",
            f"    {ret}{name}__body({args});",
            "}",
            f"ZC_MAYBE_UNUSED static inline {ret_c} {name}({param_list}) {{",
            f"    if (ZC_SIMD_USE({trip})) {{ {ret}{name}__avx2({args});{stop} }}",
            f"    {ret}{name}__body({args});",
            "}",
        ]
    )
