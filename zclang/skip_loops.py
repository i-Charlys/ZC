"""A counted loop that acts only on one byte value:

    for k in a..b {
        if s[k] == X { ... }
    }

Every iteration where `s[k] != X` does nothing, so the code generator jumps
straight to the next one with `memchr`. The loop and its `if` run as written
from there, with the same bounds checks and the same order of events.

Only loops whose `if` calls, loops or leaves are taken: a plain count is faster
left to the C compiler, which vectorizes it."""

from __future__ import annotations

from dataclasses import dataclass, fields, is_dataclass
from typing import Any, Optional

from zclang.ast import (
    BinExpr,
    BreakStmt,
    CallExpr,
    Expr,
    ExprStmt,
    ForStmt,
    IdentExpr,
    IfExpr,
    IndexExpr,
    LitExpr,
    ReturnStmt,
    WhileStmt,
)


@dataclass(frozen=True)
class Skip:
    branch: IfExpr
    slice_name: str
    value: Expr  # the byte looked for: a literal, a name or `name[literal]`


def _simple(e: Expr, loop_var: str) -> bool:
    if isinstance(e, LitExpr):
        return True
    if isinstance(e, IdentExpr):
        return e.name != loop_var
    return isinstance(e, IndexExpr) and isinstance(e.target, IdentExpr) and isinstance(e.index, LitExpr)


def _worth_it(node: Any) -> bool:
    if isinstance(node, (CallExpr, ForStmt, WhileStmt, BreakStmt, ReturnStmt)):
        return True
    if isinstance(node, (tuple, list)):
        return any(_worth_it(n) for n in node)
    if is_dataclass(node):
        return any(_worth_it(getattr(node, f.name)) for f in fields(node))
    return False


def match_skip(stmt: ForStmt) -> Optional[Skip]:
    if stmt.inclusive or stmt.attrs or stmt.invariants or stmt.decreases is not None:
        return None
    body = stmt.body
    if body.tail_expr is not None and not body.stmts:
        branch = body.tail_expr
    elif body.tail_expr is None and len(body.stmts) == 1 and isinstance(body.stmts[0], ExprStmt):
        branch = body.stmts[0].expr
    else:
        return None
    if not isinstance(branch, IfExpr) or branch.else_branch is not None or branch.cond_inits:
        return None
    cond = branch.cond
    if not (isinstance(cond, BinExpr) and cond.op == "=="):
        return None
    for at, value in ((cond.left, cond.right), (cond.right, cond.left)):
        if (
            isinstance(at, IndexExpr)
            and isinstance(at.target, IdentExpr)
            and isinstance(at.index, IdentExpr)
            and at.index.name == stmt.var
            and _simple(value, stmt.var)
            and _worth_it(branch.then_block)
        ):
            return Skip(branch, at.target.name, value)
    return None
