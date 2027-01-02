"""Table loops that can answer for a whole chunk of a block column (`csrc/zc_col.h`).

A block column knows a window its values lie in. For a few loop bodies that window
settles a chunk without its rows:

  * `acc += e.x`, `acc -= e.x * e.y`, ...: one overflow test for the chunk, then a
    loop with no test, the same test `zc_rt_i64_sum_fits` array sums use;
  * `if e.x > k { ... }`: a chunk where no row matches is skipped, whatever the body;
    when the body only accumulates, matching rows are counted or summed without tests;
  * `e.x += k`: a block where every row is touched and nothing can overflow only gets
    a new base.

A chunk that a shortcut cannot settle runs the loop as written, so it traps on the
same row. Anything this module does not recognise gets that loop too.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Any, Callable, Container, List, Optional, Set, Tuple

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
    factors: Tuple[Factor, ...]  # one, or two multiplied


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
    condition: Optional[Condition]
    sums: Tuple[Accumulate, ...] = ()
    shifts: Tuple[Shift, ...] = ()


def shortcut(
    stmt: ForEachStmt,
    columns: Container[str],
    type_of: Callable[[Any], Any],
    is_local: Callable[[str], bool],
) -> Optional[Shortcut]:
    """What a chunk of this loop may be settled by, or None.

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

    # Names the body assigns: none of them may be read as a factor.
    assigned: Set[str] = {s.target.name for s in body if isinstance(s, AssignStmt) and isinstance(s.target, IdentExpr)}

    # `if e.x > s { s += 1 }`: the comparison moves inside the chunk, only skipping holds.
    if condition is not None and isinstance(condition.value, IdentExpr) and condition.value.name in assigned:
        return Shortcut(condition)

    def column_of(e: Any) -> Optional[str]:
        return _column(e, stmt.var, columns)

    def invariant(e: Any) -> bool:
        return _invariant(e, stmt.var, assigned, type_of, is_local)

    def factor(e: Any) -> Optional[Factor]:
        column = column_of(e)
        if column is not None:
            return Factor(column=column)
        return Factor(expr=e) if invariant(e) else None

    sums: List[Accumulate] = []
    shifts: List[Shift] = []
    for st in body:
        if not isinstance(st, AssignStmt):
            break
        column = column_of(st.target)
        is_acc = (
            isinstance(st.target, IdentExpr)
            and st.target.name != stmt.var
            and is_local(st.target.name)
            and type_of(st.target) == I64_TY
        )
        if column is None and not is_acc:
            break
        op, value = st.op, st.value
        if op is None:
            if not (isinstance(value, BinExpr) and value.op in ("+", "-", "+%", "-%")):
                break

            def same(e: Any) -> bool:
                return column_of(e) == column if column is not None else _is_name(e, st.target.name)

            op = value.op
            if same(value.left):
                value = value.right
            elif op in ("+", "+%") and same(value.right):
                value = value.left
            else:
                break
        if op not in ("+", "-", "+%", "-%"):
            break
        minus, wrap = op.startswith("-"), op.endswith("%")
        if column is not None:
            if not invariant(value) or any(s.column == column for s in shifts):
                break
            shifts.append(Shift(column, minus, value))
            continue
        wrap_mul = False
        parts = [value]
        if isinstance(value, BinExpr) and value.op in ("*", "*%"):
            wrap_mul = value.op == "*%"
            parts = [value.left, value.right]
        factors = [factor(p) for p in parts]
        if any(f is None for f in factors) or type_of(value) != I64_TY:
            break
        if any(s.acc == st.target.name for s in sums):
            break
        sums.append(Accumulate(st.target.name, minus, wrap, wrap_mul, tuple(factors)))
    else:
        if sums and not shifts:
            return Shortcut(condition, sums=tuple(sums))
        if shifts and not sums:
            return Shortcut(condition, shifts=tuple(shifts))
    # The body does something else: a chunk where nothing matches is still skipped.
    return Shortcut(condition) if condition is not None else None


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
    e: Any, var: str, assigned: Set[str], type_of: Callable[[Any], Any], is_local: Callable[[str], bool]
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
        # A local the body assigns is fine for skipping: no row runs, so it keeps its value.
        if column is not None and _invariant(right, var, set(), type_of, is_local):
            return Condition(column, op, right)
    return None
