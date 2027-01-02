"""The table loops a block column (`csrc/zc_col.h`) runs faster than a plain array.

A block column knows a window its values lie in. Two kinds of loop body let that
window settle a chunk without handing its rows out:

  * sums whose terms read one column, `acc += e.x`, `acc -= e.x * k` (or
    `e.x as i64` on an `i32`/`u32` column), possibly under `if e.y > k`: one overflow test for the chunk (`zc_rt_i64_sum_fits`, as
    array sums use), then a kernel over the block's deltas;
  * `e.x += k` alone on `i64`, `i32` or `u32` columns, checked or wrapping (as
    unsigned always is): a block gets a new base, or its deltas are added to in
    one pass.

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
    CastExpr,
    ExprStmt,
    FieldExpr,
    ForEachStmt,
    IdentExpr,
    IfExpr,
    LitExpr,
    UnaryExpr,
)
from zclang.typesys import I32_TY, I64_TY, U32_TY

# The column types a block can hold.
BLOCK_TYPES = (I64_TY, I32_TY, U32_TY)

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
    value: Any  # loop-invariant expression, or with `plain` another column (`source`)
    wrap: bool
    source: Optional[str] = None


@dataclass(frozen=True)
class Condition:
    column: str
    op: str  # the column is on the left
    value: Any  # loop-invariant expression


@dataclass(frozen=True)
class Shortcut:
    condition: Optional[Condition]  # with shifts only when `plain`
    sums: Tuple[Accumulate, ...] = ()
    shifts: Tuple[Shift, ...] = ()  # distinct columns


def shortcut(
    stmt: ForEachStmt,
    columns: Container[str],
    type_of: Callable[[Any], Any],
    fixed: Callable[[str], bool],
    plain: bool = False,
) -> Optional[Shortcut]:
    """How each chunk of this loop may be settled, or None.

    `columns` are the columns of the row that may be read. `fixed` says a name
    is a local or a constant, not a static: one the body does not assign then
    keeps its value while the loop runs.

    `plain` is for columns in ordinary arrays, where `e.x += e.y` and an update
    under a condition can also be done a chunk at a time: no column the loop
    writes may be read by a term or by the condition, so that it can be undone.
    """
    body = _statements(stmt.body)
    condition: Optional[Condition] = None
    if len(body) == 1 and isinstance(body[0], ExprStmt) and isinstance(body[0].expr, IfExpr):
        branch = body[0].expr
        if branch.else_branch is not None or branch.cond_inits:
            return None
        condition = _condition(branch.cond, stmt.var, columns, type_of, fixed)
        if condition is None:
            return None
        body = _statements(branch.then_block)

    # Names the body assigns: none of them may be read as a factor or compared.
    assigned = {s.target.name for s in body if isinstance(s, AssignStmt) and isinstance(s.target, IdentExpr)}
    if condition is not None and isinstance(condition.value, IdentExpr) and condition.value.name in assigned:
        return None

    def column_of(e: Any) -> Optional[str]:
        return _column(e, stmt.var, columns)

    def invariant(e: Any, ty: Any) -> bool:
        return _invariant(e, stmt.var, assigned, type_of, fixed, ty)

    def factor(e: Any) -> Optional[Factor]:
        # `e.x`, or `e.x as i64` on a narrower column: the block hands out i64 either way.
        inner = e.expr if isinstance(e, CastExpr) else e
        column = column_of(inner)
        if column is not None:
            return Factor(column=column) if type_of(e) == I64_TY and type_of(inner) in BLOCK_TYPES else None
        return Factor(expr=e) if invariant(e, I64_TY) else None

    sums: List[Accumulate] = []
    shifts: List[Shift] = []
    for st in body:
        if not isinstance(st, AssignStmt):
            return None
        column = column_of(st.target)
        if column is None and not (
            isinstance(st.target, IdentExpr)
            and st.target.name != stmt.var
            and fixed(st.target.name)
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
        # Unsigned `+` and `-` wrap in ZC: only signed ones can trap.
        minus, wrap = op.startswith("-"), op.endswith("%")
        if column is not None:
            # A row a condition leaves alone would have to be looked at: not a shift.
            ty = type_of(st.target)
            if (condition is not None and not plain) or any(s.column == column for s in shifts):
                return None
            source = column_of(value) if plain else None
            if source is None and not invariant(value, ty):
                return None
            shifts.append(Shift(column, minus, value, wrap or ty == U32_TY, source))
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
    written = {s.column for s in shifts}
    read = {s.source for s in shifts} | ({condition.column} if condition is not None else set())
    if written & read:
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
    e: Any,
    var: str,
    assigned: Container[str],
    type_of: Callable[[Any], Any],
    fixed: Callable[[str], bool],
    ty: Any,
) -> bool:
    """A literal of type `ty`, or such a local the body does not assign: reading it cannot trap."""
    if isinstance(e, UnaryExpr):
        return e.op == "-" and isinstance(e.operand, LitExpr) and e.operand.kind == "int" and type_of(e) == ty
    if isinstance(e, LitExpr):
        return e.kind == "int" and type_of(e) == ty
    return (
        isinstance(e, IdentExpr)
        and e.name != var
        and e.name not in assigned
        and fixed(e.name)
        and type_of(e) == ty
    )


def _condition(
    cond: Any, var: str, columns: Container[str], type_of: Callable[[Any], Any], fixed: Callable[[str], bool]
) -> Optional[Condition]:
    if not (isinstance(cond, BinExpr) and cond.op in _MIRROR):
        return None
    for left, right, op in ((cond.left, cond.right, cond.op), (cond.right, cond.left, _MIRROR[cond.op])):
        column = _column(left, var, columns)
        ty = type_of(left) if column is not None else None
        if ty in BLOCK_TYPES and _invariant(right, var, (), type_of, fixed, ty):
            return Condition(column, op, right)
    return None
