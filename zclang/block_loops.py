"""The table loops a block column (`csrc/zc_col.h`) runs faster than a plain array.

A block column knows a window its values lie in. Two kinds of loop body let that
window settle a chunk without handing its rows out:

  * sums whose terms read one column, `acc += e.x`, `acc -= e.x * k`, possibly
    under `if e.y > k`: one overflow test for the chunk (`zc_rt_i64_sum_fits`, as
    array sums use), then a kernel over the block's deltas;
  * `e.x += k` alone: a block where nothing can overflow only gets a new base.

Every other body reads and writes rows, and was measured slower on blocks than on
a plain array, so `block_columns.choose` keeps those columns plain. A chunk a
shortcut cannot settle runs the loop as written, so it traps on the same row.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Any, Callable, Container, List, Optional, Tuple

from zclang.ast import (
    AssignStmt,
    BinExpr,
    Block,
    ExprStmt,
    FieldExpr,
    ForEachStmt,
    IdentExpr,
    IfExpr,
    LitExpr,
    UnaryExpr,
)
from zclang.typesys import I64_TY

_MIRROR = {"<": ">", "<=": ">=", ">": "<", ">=": "<=", "==": "==", "!=": "!="}


@dataclass(frozen=True)
class Factor:
    """A block column of the row (`column`), or a value the loop cannot change (`expr`)."""

    column: Optional[str] = None
    expr: Any = None


@dataclass(frozen=True)
class Accumulate:
    acc: str
    minus: bool
    wrap_add: bool
    wrap_mul: bool
    factors: Tuple[Factor, ...]  # one, or two multiplied; at most one is a column


@dataclass(frozen=True)
class Shift:
    column: str
    minus: bool
    value: Any  # loop-invariant expression


@dataclass(frozen=True)
class Condition:
    column: str
    op: str  # the column is on the left
    value: Any  # loop-invariant expression


@dataclass(frozen=True)
class Shortcut:
    condition: Optional[Condition]  # only with sums
    sums: Tuple[Accumulate, ...] = ()
    shifts: Tuple[Shift, ...] = ()  # distinct columns


def shortcut(
    stmt: ForEachStmt,
    columns: Container[str],
    type_of: Callable[[Any], Any],
    is_local: Callable[[str], bool],
) -> Optional[Shortcut]:
    """How each chunk of this loop may be settled, or None.

    `columns` are the block columns of the row; `is_local` says a name is bound
    outside the loop. The caller has checked `block_columns.loop_runs_by_block`.
    """
    body = _statements(stmt.body)
    condition: Optional[Condition] = None
    if len(body) == 1 and isinstance(body[0], ExprStmt) and isinstance(body[0].expr, IfExpr):
        branch = body[0].expr
        if branch.else_branch is not None or branch.cond_inits:
            return None
        condition = _condition(branch.cond, stmt.var, columns, type_of, is_local)
        if condition is None:
            return None
        body = _statements(branch.then_block)

    # Names the body assigns: none of them may be read as a factor or compared.
    assigned = {s.target.name for s in body if isinstance(s, AssignStmt) and isinstance(s.target, IdentExpr)}
    if condition is not None and isinstance(condition.value, IdentExpr) and condition.value.name in assigned:
        return None

    def column_of(e: Any) -> Optional[str]:
        return _column(e, stmt.var, columns)

    def factor(e: Any) -> Optional[Factor]:
        column = column_of(e)
        if column is not None:
            return Factor(column=column)
        return Factor(expr=e) if _invariant(e, stmt.var, assigned, type_of, is_local) else None

    sums: List[Accumulate] = []
    shifts: List[Shift] = []
    for st in body:
        if not isinstance(st, AssignStmt):
            return None
        column = column_of(st.target)
        if column is None and not (
            isinstance(st.target, IdentExpr)
            and st.target.name != stmt.var
            and is_local(st.target.name)
            and type_of(st.target) == I64_TY
        ):
            return None
        op, value = st.op, st.value
        if op is None:
            if not (isinstance(value, BinExpr) and value.op in ("+", "-", "+%", "-%")):
                return None

            def same(e: Any) -> bool:
                return column_of(e) == column if column is not None else _is_name(e, st.target.name)

            op = value.op
            if same(value.left):
                value = value.right
            elif op in ("+", "+%") and same(value.right):
                value = value.left
            else:
                return None
        if op not in ("+", "-", "+%", "-%"):
            return None
        minus, wrap = op.startswith("-"), op.endswith("%")
        if column is not None:
            # A row a condition leaves alone would have to be looked at: not a shift.
            if condition is not None or not _invariant(value, stmt.var, assigned, type_of, is_local):
                return None
            if any(s.column == column for s in shifts):
                return None
            shifts.append(Shift(column, minus, value))
            continue
        wrap_mul = False
        parts = [value]
        if isinstance(value, BinExpr) and value.op in ("*", "*%"):
            wrap_mul = value.op == "*%"
            parts = [value.left, value.right]
        factors = [factor(p) for p in parts]
        if any(f is None for f in factors) or type_of(value) != I64_TY:
            return None
        # Two columns multiplied are read row by row: slower than plain on wide values.
        if sum(1 for f in factors if f.column) > 1 or any(s.acc == st.target.name for s in sums):
            return None
        sums.append(Accumulate(st.target.name, minus, wrap, wrap_mul, tuple(factors)))
    if bool(sums) == bool(shifts):
        return None
    return Shortcut(condition, tuple(sums), tuple(shifts))


def _statements(block: Block) -> List[Any]:
    stmts = list(block.stmts)
    if block.tail_expr is not None:
        stmts.append(ExprStmt(expr=block.tail_expr, span=block.span))
    return stmts


def _is_name(e: Any, name: str) -> bool:
    return isinstance(e, IdentExpr) and e.name == name


def _column(e: Any, var: str, columns: Container[str]) -> Optional[str]:
    if isinstance(e, FieldExpr) and _is_name(e.target, var) and e.field in columns:
        return e.field
    return None


def _invariant(
    e: Any, var: str, assigned: Container[str], type_of: Callable[[Any], Any], is_local: Callable[[str], bool]
) -> bool:
    """An `i64` literal, or a local the body does not assign: reading it cannot trap."""
    if isinstance(e, UnaryExpr):
        return e.op == "-" and isinstance(e.operand, LitExpr) and e.operand.kind == "int" and type_of(e) == I64_TY
    if isinstance(e, LitExpr):
        return e.kind == "int" and type_of(e) == I64_TY
    return (
        isinstance(e, IdentExpr)
        and e.name != var
        and e.name not in assigned
        and is_local(e.name)
        and type_of(e) == I64_TY
    )


def _condition(
    cond: Any, var: str, columns: Container[str], type_of: Callable[[Any], Any], is_local: Callable[[str], bool]
) -> Optional[Condition]:
    if not (isinstance(cond, BinExpr) and cond.op in _MIRROR):
        return None
    for left, right, op in ((cond.left, cond.right, cond.op), (cond.right, cond.left, _MIRROR[cond.op])):
        column = _column(left, var, columns)
        if column is not None and _invariant(right, var, (), type_of, is_local):
            return Condition(column, op, right)
    return None
