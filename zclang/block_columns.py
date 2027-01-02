"""Which `i64` table columns may be stored in blocks (`csrc/zc_col.h`).

A block column keeps `base + delta` per page of rows, at the width the values need.
It has no address a row can be read from, so it is chosen only for a table whose
every use ZC can see and knows how to compile:

  * the table is only spawned into, counted, and walked by `for row in Table[.State]`,
    and the row is only used as `row.column` (no handle is ever consumed: no `get`,
    `delete`, `move`, `diff`, `snapshot`, `fork`, which all copy raw bytes);
  * no view reads it, no invariant is declared on it, nothing reloads or suspends
    the tables, and no `par` construct can reach a table loop;
  * no loop over it would be run once per distinct situation instead;
  * it holds at least `MIN_ROWS` rows (below that a block saves nothing).

Anything this module does not recognise keeps plain `i64`.
"""

from __future__ import annotations

from dataclasses import dataclass, fields, is_dataclass
from typing import Any, Callable, Dict, Iterator, List, Optional, Set, Tuple

from zclang.ast import (
    AssignStmt,
    BreakStmt,
    CallExpr,
    ClosureExpr,
    DeferStmt,
    FieldExpr,
    FnDef,
    ForEachStmt,
    ForStmt,
    IdentExpr,
    IncrementalViewDef,
    ParallelExpr,
    ParForStmt,
    ParReduceExpr,
    PhaseDef,
    Program,
    RawBlockExpr,
    ReturnStmt,
    TableDef,
    TableRef,
    TryExpr,
    UnaryExpr,
    WhileStmt,
)
from zclang.situations import table_loops_may_run_in_parallel

MIN_ROWS = 65536
# A block loop keeps 512 values per column on the stack.
MAX_LOOP_COLS = 6
_LEAVES_THE_BLOCK = (
    CallExpr, ForEachStmt, ForStmt, WhileStmt, BreakStmt, ReturnStmt, TryExpr,
    DeferStmt, ClosureExpr, RawBlockExpr, ParForStmt, ParReduceExpr, ParallelExpr,
)


@dataclass(frozen=True)
class ColumnChoice:
    table: str
    state: str
    column: str
    blocks: bool
    why: str


def _walk(node: Any) -> Iterator[Any]:
    if isinstance(node, (list, tuple)):
        for child in node:
            yield from _walk(child)
    elif is_dataclass(node) and not isinstance(node, type):
        yield node
        for f in fields(node):
            if f.name != "span":
                yield from _walk(getattr(node, f.name))


def _on(expr: Any, names: Any) -> bool:
    return isinstance(expr, IdentExpr) and expr.name in names


def _line(node: Any) -> str:
    span = getattr(node, "span", None)
    return f" (line {span.start_line})" if span is not None else ""


def _loop_table(stmt: ForEachStmt, tables: Any) -> Optional[str]:
    it = stmt.iterable
    if _on(it, tables):
        return it.name
    if isinstance(it, FieldExpr) and _on(it.target, tables):
        return it.target.name
    return None


def _row_misuse(stmt: ForEachStmt) -> Optional[str]:
    """The row may only appear as `row.column`."""
    fields_of_row: Set[int] = set()
    for node in _walk(stmt.body):
        if isinstance(node, CallExpr) and isinstance(node.callee, FieldExpr) and _on(node.callee.target, (stmt.var,)):
            return f"a method is called on the row{_line(node)}"
        if isinstance(node, UnaryExpr) and node.op.startswith("&"):
            if any(isinstance(n, IdentExpr) and n.name == stmt.var for n in _walk(node.operand)):
                return f"a column is borrowed{_line(node)}"
        if isinstance(node, FieldExpr) and _on(node.target, (stmt.var,)):
            fields_of_row.add(id(node.target))
        if isinstance(node, AssignStmt) and _on(node.target, (stmt.var,)):
            return f"the row is assigned{_line(node)}"
    for node in _walk(stmt.body):
        if isinstance(node, IdentExpr) and node.name == stmt.var and id(node) not in fields_of_row:
            return f"the row is used as a value{_line(node)}"
    return None


def loop_runs_by_block(stmt: ForEachStmt) -> bool:
    """Nothing in the body can leave the block early or look at the table."""
    return stmt.label is None and not any(isinstance(n, _LEAVES_THE_BLOCK) for n in _walk(stmt.body))


def choose(
    prog: Program,
    tc: Any,
    situation_of: Optional[Callable[[ForEachStmt], Optional[int]]],
    tables_in_waves: Set[str],
    situation_cost: int,
) -> List[ColumnChoice]:
    """One verdict per `i64` column of the program.

    `situation_of(loop)` is the cost of a row if the loop can run per distinct
    situation, else None; pass None when situations are off.
    """
    tables = {t.name: t for t in prog.items if isinstance(t, TableDef)}
    if not tables:
        return []
    refused: Dict[str, str] = {}

    def refuse(name: str, why: str) -> None:
        refused.setdefault(name, why)

    every: Optional[str] = None
    if "zc_reload.h" in prog.cimport_headers:
        every = "zc_reload hands every table over as raw bytes"
    elif table_loops_may_run_in_parallel(prog.items):
        every = "a `par` block can reach a table loop"
    elif any(isinstance(n, IdentExpr) and n.name == "run_until_idle" for n in _walk(prog.items)):
        every = "run_until_idle watches the tables"
    elif any(isinstance(f, FnDef) and any(a.name == "task" for a in getattr(f, "attrs", ())) for f in prog.items):
        every = "#[task] keeps its rows in tables"

    allowed: Set[int] = set()
    for node in _walk(prog.items):
        if isinstance(node, CallExpr) and isinstance(node.callee, FieldExpr) and _on(node.callee.target, tables):
            if node.callee.field.startswith(("spawn", "count")):
                allowed.add(id(node.callee.target))
        elif isinstance(node, ForEachStmt):
            name = _loop_table(node, tables)
            if name is None:
                continue
            allowed.add(id(node.iterable if isinstance(node.iterable, IdentExpr) else node.iterable.target))
            why = _row_misuse(node)
            if why is not None:
                refuse(name, why)
    for node in _walk(prog.items):
        if isinstance(node, IdentExpr) and node.name in tables and id(node) not in allowed:
            refuse(node.name, f"the table is used for more than spawn, count and `for`{_line(node)}")
        if isinstance(node, IncrementalViewDef):
            for ref in _walk(node):
                if isinstance(ref, TableRef) and ref.table in tables:
                    refuse(ref.table, f"view `{node.name}` reads it")

    if situation_of is not None:
        for item in prog.items:
            for node in _walk(item):
                if isinstance(node, ForEachStmt):
                    name = _loop_table(node, tables)
                    cost = situation_of(node) if name is not None else None
                    if cost is not None and (isinstance(item, PhaseDef) or cost >= situation_cost):
                        refuse(name, f"a loop runs once per distinct situation instead{_line(node)}")

    out: List[ColumnChoice] = []
    for name, tdef in tables.items():
        tinfo = tc.tables[name]
        if every is not None:
            refuse(name, every)
        if name in tables_in_waves:
            refuse(name, "phases that run at the same time use it")
        if tinfo.capacity < MIN_ROWS:
            refuse(name, f"fewer than {MIN_ROWS} rows")
        if tdef.attrs or any(s.attrs or s.invariants for s in tdef.states):
            refuse(name, "it carries attributes or invariants")
        decls = {(s.name, c.name): c for s in tdef.states for c in s.columns}
        decls.update({("", c.name): c for c in tdef.columns})
        for state in tinfo.states:
            for col in state.columns:
                if str(col.ty) != "i64":
                    continue
                decl = decls.get((state.name, col.name)) or decls.get(("", col.name))
                why = refused.get(name, "")
                if not why and (decl is None or decl.attrs or decl.invariants):
                    why = "the column carries attributes or invariants"
                out.append(ColumnChoice(name, state.name, col.name, not why, why))
    return out
