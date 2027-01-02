"""Bounds tests for `a[idx[i]]` made once per block of rows instead of once per read.

A loop such as `for i in 0..idx.len { s = s +% a[i64(idx[i])] }` tests every index
before its read, and that test keeps the C compiler from reading several elements at
once. The code generator asks this module whether the loop only folds values into
scalars. If so it first takes the largest index of the next `BLOCK_ROWS` rows, which
is itself a plain vector loop, and then runs those rows without the test when that
largest index fits, and with it otherwise. A program that reads out of bounds still
stops at the same read: the untested copy only runs where every index of the block
is in bounds.
"""

from __future__ import annotations

from typing import Callable, List, Optional

from zclang.ast import (
    AssignStmt,
    BinExpr,
    CastExpr,
    Expr,
    ForStmt,
    IdentExpr,
    IndexExpr,
    LitExpr,
    UnaryExpr,
)

BLOCK_ROWS = 1024


def _loaded_index(expr: Expr, loop_var: str) -> bool:
    """`b[i]`, possibly cast."""
    while isinstance(expr, CastExpr):
        expr = expr.expr
    return (
        isinstance(expr, IndexExpr)
        and isinstance(expr.target, IdentExpr)
        and isinstance(expr.index, IdentExpr)
        and expr.index.name == loop_var
    )


def plan_index_blocks(stmt: ForStmt, is_scalar: Callable[[str], bool]) -> Optional[List[IndexExpr]]:
    """The `a[b[i]]` reads of a loop that can be tested by blocks, or None.

    The body may only assign scalars, from expressions without calls: nothing it does
    can change an index, and running a block twice is never needed.
    """
    if stmt.inclusive or stmt.body.tail_expr is not None or not stmt.body.stmts:
        return None
    reads: List[IndexExpr] = []

    def walk(e: Expr) -> bool:
        if isinstance(e, (LitExpr, IdentExpr)):
            return True
        if isinstance(e, CastExpr):
            return walk(e.expr)
        if isinstance(e, UnaryExpr):
            return e.op in ("-", "+", "~", "!") and walk(e.operand)
        if isinstance(e, BinExpr):
            return walk(e.left) and walk(e.right)
        if isinstance(e, IndexExpr):
            if not isinstance(e.target, IdentExpr):
                return False
            if _loaded_index(e.index, stmt.var):
                reads.append(e)
            return walk(e.index)
        return False

    for s in stmt.body.stmts:
        if not (
            isinstance(s, AssignStmt)
            and isinstance(s.target, IdentExpr)
            and s.target.name != stmt.var
            and is_scalar(s.target.name)
            and walk(s.value)
        ):
            return None
    return reads or None
