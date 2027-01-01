"""Table loops that can answer for a whole chunk of a block column (`csrc/zc_col.h`).

A block column knows a window its values lie in. For a few loop bodies that window
settles a chunk without its rows:

  * `acc += e.x`, `acc -= e.x * e.y`, ...: one overflow test for the chunk, then a
    loop with no test, the same test `zc_rt_i64_sum_fits` array sums use. The loop
    reads the block's deltas, so one or two columns of small values stay narrow;
  * `if e.x > k { ... }`: a chunk where no row matches is skipped, whatever the body;
    when the body only accumulates, matching rows are counted or summed without tests;
  * `e.x += k`: a block where every row is touched and nothing can overflow only gets
    a new base;
  * `e.a = e.b + e.c`, `e.x += e.v * dt`, ...: the ranges of the columns read say
    that no row of the chunk can overflow, and the rows are computed without tests.

A chunk that a shortcut cannot settle runs the loop as written, so it traps on the
same row. Anything this module does not recognise gets that loop too.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Any, Callable, Container, Iterator, List, Optional, Set, Tuple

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

_ARITHMETIC = ("+", "-", "*", "+%", "-%", "*%")
# Beyond this a body is walked row by row: the interval test would cost as much.
MAX_NODES = 16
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
class Node:
    """The value a column takes: a column, a loop-invariant value, or `left op right`."""

    op: str  # "column" | "value" | "+" | "-" | "*"
    column: Optional[str] = None
    expr: Any = None
    left: Optional["Node"] = None
    right: Optional["Node"] = None
    wrap: bool = False

    def columns(self) -> Iterator[str]:
        if self.column is not None:
            yield self.column
        for child in (self.left, self.right):
            if child is not None:
                yield from child.columns()


@dataclass(frozen=True)
class Update:
    column: str
    value: Node

    def shift(self) -> Optional[Tuple[bool, Any]]:
        """`(minus, value)` when every row takes the same constant, else None."""
        v = self.value
        if v.op not in ("+", "-") or v.left is None or v.right is None:
            return None
        own = Node("column", column=self.column)
        if v.left == own and v.right.op == "value":
            return v.op == "-", v.right.expr
        if v.op == "+" and v.right == own and v.left.op == "value":
            return False, v.left.expr
        return None


@dataclass(frozen=True)
class Condition:
    column: str
    op: str  # the column is on the left
    value: Any  # loop-invariant expression


@dataclass(frozen=True)
class Shortcut:
    condition: Optional[Condition]
    sums: Tuple[Accumulate, ...] = ()
    updates: Tuple[Update, ...] = ()  # in the order written

    def shifts(self) -> Tuple[Tuple[str, bool, Any], ...]:
        """`(column, minus, value)` when the body only shifts distinct columns."""
        out = []
        for u in self.updates:
            shift = u.shift()
            if shift is None or any(u.column == c for c, _, _ in out):
                return ()
            out.append((u.column, *shift))
        return tuple(out)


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

    def node(e: Any, room: List[int]) -> Optional[Node]:
        room[0] -= 1
        column = column_of(e)
        if column is not None:
            return Node("column", column=column)
        if invariant(e):
            return Node("value", expr=e)
        if not (isinstance(e, BinExpr) and e.op in _ARITHMETIC and type_of(e) == I64_TY and room[0] > 0):
            return None
        left, right = node(e.left, room), node(e.right, room)
        if left is None or right is None:
            return None
        return Node(e.op[0], left=left, right=right, wrap=e.op.endswith("%"))

    sums: List[Accumulate] = []
    updates: List[Update] = []
    for st in body:
        if not isinstance(st, AssignStmt):
            break
        column = column_of(st.target)
        if column is not None:
            if st.op is not None and st.op not in _ARITHMETIC:
                break
            value = node(st.value, [MAX_NODES])
            if value is None:
                break
            if st.op is not None:
                own = Node("column", column=column)
                value = Node(st.op[0], left=own, right=value, wrap=st.op.endswith("%"))
            updates.append(Update(column, value))
            continue
        if not (
            isinstance(st.target, IdentExpr)
            and st.target.name != stmt.var
            and is_local(st.target.name)
            and type_of(st.target) == I64_TY
        ):
            break
        op, value = st.op, st.value
        if op is None:
            if not (isinstance(value, BinExpr) and value.op in ("+", "-", "+%", "-%")):
                break
            op = value.op
            if _is_name(value.left, st.target.name):
                value = value.right
            elif op in ("+", "+%") and _is_name(value.right, st.target.name):
                value = value.left
            else:
                break
        if op not in ("+", "-", "+%", "-%"):
            break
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
        sums.append(Accumulate(st.target.name, op.startswith("-"), op.endswith("%"), wrap_mul, tuple(factors)))
    else:
        if sums and not updates:
            return Shortcut(condition, sums=tuple(sums))
        if updates and not sums:
            return Shortcut(condition, updates=tuple(updates))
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
