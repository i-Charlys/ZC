"""Decide which `for row in Table.State` loops may use table columns directly.

Three things a loop can take from a column, when nothing it calls can move its rows,
hold them by situation or take their dirty marks away. Reads and writes through
the getters and setters, from a callee too, reach the same cells:

  * direct load: read `row.col` straight from the column instead of going
    through the checked per-row getter. Nothing in the body can remove a row, so
    the getter could only have read that same cell.
  * direct store: write `row.col = ...` straight to the column the same way. The
    rows are marked dirty once, after the loop.
  * loop-level bounds check: `arr[row.col]` on a fixed array needs no per-row
    check if every value ever written to `col` is below `arr.len()`. The code
    generator keeps that upper bound (`zc_tbl_T_ub_N`) in the column setter and
    tests it once before the loop. A call that is not pure might write `col`, so
    such a loop keeps the per-row check.

The upper bound is only complete if the generated setter is the one way a value
can enter a column, so any construct that could write table memory behind it
turns the second rewrite off for the whole program.
"""

from __future__ import annotations

from dataclasses import dataclass, fields, is_dataclass
from typing import Any, Callable, Dict, Iterator, Optional, Set, Tuple

from zclang.ast import (
    AssignStmt,
    BreakStmt,
    CallExpr,
    CastExpr,
    CImportDecl,
    ClosureExpr,
    CSourceDecl,
    DeferStmt,
    ExternBlock,
    ForEachStmt,
    FieldExpr,
    ForStmt,
    IdentExpr,
    IndexExpr,
    LinkDecl,
    LitExpr,
    ParallelExpr,
    ParForStmt,
    ParReduceExpr,
    PhaseDef,
    Program,
    RawBlockExpr,
    UnaryExpr,
    WhileStmt,
)
from zclang.typesys import FixedArrayTy, PrimTy, RowViewTy, is_unsigned_int_type

# Code ZC does not see, or two writers at once (a lost bound update).
_UNTRACKED_WRITERS = (
    RawBlockExpr, ExternBlock, CImportDecl, CSourceDecl, LinkDecl,
    PhaseDef, ParForStmt, ParReduceExpr, ParallelExpr,
)
# A body holding one of these may run code this module does not look into.
_OPAQUE_IN_LOOP = (CallExpr, ClosureExpr, DeferStmt, RawBlockExpr, ParForStmt, ParReduceExpr, ParallelExpr)


@dataclass(frozen=True)
class ColumnLoopPlan:
    direct: Tuple[str, ...]  # columns of the loop row read straight from memory
    stores: Tuple[str, ...]  # columns of the loop row written straight to memory
    every_row: Tuple[str, ...]  # stores no condition guards: marked dirty in one go
    limits: Dict[str, int]  # column -> smallest fixed array it indexes
    bounded_index_ids: Set[int]  # ids of the index expressions `limits` covers


def _walk(node: Any) -> Iterator[Any]:
    if isinstance(node, (list, tuple)):
        for child in node:
            yield from _walk(child)
    elif is_dataclass(node) and not isinstance(node, type):
        yield node
        for f in fields(node):
            if f.name != "span":
                yield from _walk(getattr(node, f.name))


def sole_writer_is_setter(prog: Program) -> bool:
    if prog.cimport_headers or prog.csource_files or prog.link_libs:
        return False
    return not any(isinstance(n, _UNTRACKED_WRITERS) for n in _walk(prog.items))


def one_thread_per_column(prog: Program) -> bool:
    """No `par` construct and no C of the program's own: nothing changes a column under a loop.

    An `extern` declaration is allowed, as `std/io` has one: ZC hands it no
    column, and C that raced a table loop would be a data race already.
    """
    if prog.cimport_headers or prog.csource_files or prog.link_libs:
        return False
    others = (RawBlockExpr, ParForStmt, ParReduceExpr, ParallelExpr)
    return not any(isinstance(n, others) for n in _walk(prog.items))


@dataclass(frozen=True)
class SumInLoop:
    """`row.col += operand` (or `-=`), whose overflow can be tested before the loop."""

    stmt: AssignStmt
    col: str
    op: str
    kind: str  # "lit", "col" or "var": what `operand` is
    operand: Any  # the integer, the column name or the variable name
    names_assigned: bool = False  # the body also assigns to some plain name


def sums_to_test(stmt: ForEachStmt, is_pure: Callable[[str], bool]) -> Tuple[SumInLoop, ...]:
    """The sums of a loop body whose operands are already known when the loop starts.

    Each row runs such a statement at most once, no write of its column comes
    before it, and its other operand is not written by the loop. Testing the
    overflow on the values the rows hold at loop entry is then exact.
    """
    assigns = []
    local: Set[str] = set()
    for node in _walk(stmt.body):
        # A `break` would leave only the packet of rows it is in.
        if isinstance(node, (WhileStmt, ForStmt, ForEachStmt, BreakStmt)):
            return ()
        if isinstance(node, CallExpr):
            if not (isinstance(node.callee, IdentExpr) and is_pure(node.callee.name)):
                return ()
        elif isinstance(node, _OPAQUE_IN_LOOP):
            return ()
        if not isinstance(node, IdentExpr):
            local.update(n for n in (getattr(node, "name", None), getattr(node, "var", None)) if isinstance(n, str))
        if isinstance(node, AssignStmt):
            # A write through an index or a reference might reach a column.
            if not isinstance(node.target, (IdentExpr, FieldExpr)):
                return ()
            assigns.append(node)
    written = {node.target.field for node in assigns if isinstance(node.target, FieldExpr)}
    before: Set[str] = set()  # columns an earlier statement of the body writes
    names = any(isinstance(node.target, IdentExpr) for node in assigns)
    sums = []
    for node in assigns:
        target = node.target
        if not isinstance(target, FieldExpr):
            continue
        first = target.field not in before
        before.add(target.field)
        if not first or node.op not in ("+", "-") or not _is_row(target.target, stmt.var):
            continue
        value = node.value
        minus = 1
        if isinstance(value, UnaryExpr) and value.op == "-" and isinstance(value.operand, LitExpr):
            value, minus = value.operand, -1
        if isinstance(value, LitExpr) and value.kind == "int":
            sums.append(SumInLoop(node, target.field, node.op, "lit", minus * int(value.value)))
        elif isinstance(value, FieldExpr) and _is_row(value.target, stmt.var) and value.field not in written:
            sums.append(SumInLoop(node, target.field, node.op, "col", value.field))
        elif isinstance(value, IdentExpr) and value.name != stmt.var and value.name not in local:
            sums.append(SumInLoop(node, target.field, node.op, "var", value.name, names))
    return tuple(sums)


def takes_diffs(prog: Program) -> bool:
    """Something reads the dirty marks, and then how many there are matters."""
    return any(isinstance(n, FieldExpr) and n.field == "diff" for n in _walk(prog.items))


def plan_loop(
    stmt: ForEachStmt,
    tc: Any,
    check_bounds: bool,
    is_pure: Callable[[str], bool],
    leaves_columns: Callable[[CallExpr], bool],
) -> Optional[ColumnLoopPlan]:
    # The table is evaluated once more to take the column pointers.
    if any(isinstance(n, CallExpr) for n in _walk(stmt.iterable)):
        return None
    info = tc.for_each_info[id(stmt)]
    columns = tc.tables[info.table_name].state_map[info.state_name].col_map
    reads: Set[str] = set()
    written: Set[str] = set()
    mine: Set[str] = set()  # written through the loop's own row
    indexed: list = []
    bound = {getattr(n, "name", None) for n in _walk(stmt.body) if not isinstance(n, IdentExpr)}
    for node in _walk(stmt.body):
        if isinstance(node, CallExpr):
            callee = node.callee
            if isinstance(callee, IdentExpr) and callee.name in bound:
                return None
            if not (isinstance(callee, IdentExpr) and is_pure(callee.name)):
                if not leaves_columns(node):
                    return None
                check_bounds = False
        elif isinstance(node, _OPAQUE_IN_LOOP):
            return None
        # Another binding of the row's name would make the matches below wrong.
        # `let`, patterns, loop variables and `if x := ...` all carry it as a
        # `name` or `var` string.
        if not isinstance(node, IdentExpr) and stmt.var in (getattr(node, "name", None), getattr(node, "var", None)):
            return None
        if isinstance(node, AssignStmt):
            target = node.target
            if isinstance(target, IdentExpr) and target.name == stmt.var:
                return None
            if isinstance(target, FieldExpr):
                rty = tc.type_of(target.target)
                if isinstance(rty, RowViewTy) and rty.table_name == info.table_name:
                    written.add(target.field)
                    if _is_row(target.target, stmt.var):
                        mine.add(target.field)
        if isinstance(node, FieldExpr) and _is_row(node.target, stmt.var):
            reads.add(node.field)
        if isinstance(node, IndexExpr):
            indexed.append(node)
    # A loop that holds another table loop keeps the setters, and reads the getters
    # for what it writes: the inner loop may hold those values by situation.
    nested = any(isinstance(n, ForEachStmt) for n in _walk(stmt.body))
    direct = tuple(sorted(c for c in (reads - written if nested else reads) if c in columns))
    stores = () if nested else tuple(sorted(c for c in mine if c in columns))
    if not direct and not stores:
        return None
    top = {
        s.target.field
        for s in stmt.body.stmts
        if isinstance(s, AssignStmt) and isinstance(s.target, FieldExpr) and _is_row(s.target.target, stmt.var)
    }

    limits: Dict[str, int] = {}
    bounded: Set[int] = set()
    # A loop that holds another table loop is not copied: the copies would multiply.
    if check_bounds and not nested:
        for node in indexed:
            index = node.index
            while isinstance(index, CastExpr) and _widens(tc, index):
                index = index.expr
            if not (isinstance(index, FieldExpr) and _is_row(index.target, stmt.var)):
                continue
            # The bound is tested before the loop: the loop must not raise it.
            if index.field in written or index.field not in direct or not is_unsigned_int_type(columns[index.field].ty):
                continue
            arr_ty = tc.type_of(node.target)
            if not isinstance(arr_ty, FixedArrayTy):
                continue
            limits[index.field] = min(arr_ty.size, limits.get(index.field, arr_ty.size))
            bounded.add(id(node.index))
    return ColumnLoopPlan(direct, stores, tuple(c for c in stores if c in top), limits, bounded)


def _is_row(expr: Any, var: str) -> bool:
    return isinstance(expr, IdentExpr) and expr.name == var


def _widens(tc: Any, cast: CastExpr) -> bool:
    src, dst = tc.type_of(cast.expr), tc.type_of(cast)
    if not (isinstance(src, PrimTy) and isinstance(dst, PrimTy)):
        return False
    if not (is_unsigned_int_type(src) and is_unsigned_int_type(dst)):
        return False
    order = {"u8": 8, "u16": 16, "u32": 32, "u64": 64, "usize": 64}
    return src.name in order and dst.name in order and order[src.name] <= order[dst.name]
