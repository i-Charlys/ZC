"""Two counted loops over slices that one library call does faster.

A search for a byte string:

    for _k in a..b {
        if s[p] == C0 && s[p + 1] == C1 ... { break }
        p += 1
    }

When the whole search fits inside `s`, which one test before the loop shows,
no index can be out of bounds and `p` cannot overflow, so the code generator
calls `memchr`. Otherwise the loop runs as written and stops where it did.

A comparison of two spans is described at `SpanCompare`."""

from __future__ import annotations

from dataclasses import dataclass
from typing import Optional, Tuple

from zclang.ast import (
    AssignStmt,
    BinExpr,
    BreakStmt,
    Expr,
    ExprStmt,
    FieldExpr,
    ForStmt,
    IdentExpr,
    IfExpr,
    IndexExpr,
    LitExpr,
)


@dataclass(frozen=True)
class ByteSearch:
    slice_name: str
    pos_name: str
    pattern: Tuple[int, ...]  # bytes at s[p], s[p + 1], ...


def _int_lit(e: Expr) -> Optional[int]:
    if isinstance(e, LitExpr) and e.kind in ("int", "byte") and isinstance(e.value, int):
        return e.value
    return None


def match_byte_search(stmt: ForStmt) -> Optional[ByteSearch]:
    if stmt.inclusive or stmt.attrs or stmt.invariants or stmt.decreases is not None:
        return None
    # the bounds are read again by the fallback loop: no calls in them
    if not all(isinstance(e, (LitExpr, IdentExpr)) for e in (stmt.start, stmt.end)):
        return None
    body = stmt.body
    if body.tail_expr is not None or len(body.stmts) != 2:
        return None
    test, step = body.stmts
    if not (
        isinstance(step, AssignStmt)
        and step.op == "+"
        and isinstance(step.target, IdentExpr)
        and _int_lit(step.value) == 1
    ):
        return None
    pos = step.target.name
    if not (isinstance(test, ExprStmt) and isinstance(test.expr, IfExpr)):
        return None
    branch = test.expr
    if branch.else_branch is not None or branch.cond_inits:
        return None
    then = branch.then_block
    if then.tail_expr is not None or len(then.stmts) != 1:
        return None
    stop = then.stmts[0]
    if not isinstance(stop, BreakStmt) or stop.label not in (None, stmt.label):
        return None

    terms = []
    cond = branch.cond
    while isinstance(cond, BinExpr) and cond.op in ("&&", "and"):
        terms.append(cond.right)
        cond = cond.left
    terms.append(cond)
    terms.reverse()

    name: Optional[str] = None
    pattern = []
    for offset, term in enumerate(terms):
        if not (isinstance(term, BinExpr) and term.op == "==" and isinstance(term.left, IndexExpr)):
            return None
        byte = _int_lit(term.right)
        target, index = term.left.target, term.left.index
        if byte is None or not 0 <= byte <= 255 or not isinstance(target, IdentExpr):
            return None
        if name is None:
            name = target.name
        elif target.name != name:
            return None
        if offset == 0:
            if not (isinstance(index, IdentExpr) and index.name == pos):
                return None
        elif not (
            isinstance(index, BinExpr)
            and index.op == "+"
            and isinstance(index.left, IdentExpr)
            and index.left.name == pos
            and _int_lit(index.right) == offset
        ):
            return None
        pattern.append(byte)
    if name is None or len({name, pos, stmt.var}) != 3:
        return None
    return ByteSearch(name, pos, tuple(pattern))


@dataclass(frozen=True)
class SpanCompare:
    """`for i in a..b { if x[i + j] != y[i + k] { .. } }`: nothing happens as long as
    the two spans are equal, which one `memcmp` shows. `offsets` are `j` and `k`."""

    names: Tuple[str, str]
    offsets: Tuple[Optional[Expr], Optional[Expr]]


def _pure_bound(e: Expr) -> bool:
    """Read again by the fallback loop: no calls, nothing to trap."""
    if isinstance(e, FieldExpr):
        return e.field == "len" and isinstance(e.target, IdentExpr)
    return isinstance(e, (LitExpr, IdentExpr))


def match_span_compare(stmt: ForStmt) -> Optional[SpanCompare]:
    if stmt.inclusive or stmt.attrs or stmt.invariants or stmt.decreases is not None:
        return None
    if not (_pure_bound(stmt.start) and _pure_bound(stmt.end)):
        return None
    body = stmt.body
    if body.tail_expr is None and len(body.stmts) == 1 and isinstance(body.stmts[0], ExprStmt):
        branch: Optional[Expr] = body.stmts[0].expr
    else:
        branch = None if body.stmts else body.tail_expr
    if not isinstance(branch, IfExpr) or branch.else_branch is not None or branch.cond_inits:
        return None
    cond = branch.cond
    if not (isinstance(cond, BinExpr) and cond.op == "!="):
        return None
    names = []
    offsets = []
    for side in (cond.left, cond.right):
        if not (isinstance(side, IndexExpr) and isinstance(side.target, IdentExpr)):
            return None
        index = side.index
        offset: Optional[Expr] = None
        if isinstance(index, BinExpr) and index.op == "+":
            left, right = index.left, index.right
            if isinstance(left, IdentExpr) and left.name == stmt.var:
                index, offset = left, right
            else:
                index, offset = right, left
            if not isinstance(offset, (LitExpr, IdentExpr)):
                return None
            if isinstance(offset, IdentExpr) and offset.name == stmt.var:
                return None
        if not (isinstance(index, IdentExpr) and index.name == stmt.var) or side.target.name == stmt.var:
            return None
        names.append(side.target.name)
        offsets.append(offset)
    return SpanCompare((names[0], names[1]), (offsets[0], offsets[1]))
