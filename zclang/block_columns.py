"""Which `i64` table columns may be stored in blocks (`csrc/zc_col.h`).

A block column keeps `base + delta` per page of rows, at the width the values need.
It has no address a row can be read from, so it is chosen only for a table whose
every use ZC can see and knows how to compile:

  * the table is only spawned into, counted, and walked by `for row in Table[.State]`,
    and the row is only used as `row.column` (no handle is ever consumed: no `get`,
    `delete`, `move`, `diff`, `snapshot`, `fork`, which all copy raw bytes);
  * no view reads it, no invariant is declared on it, nothing reloads or suspends
    the tables, and no `par` construct can reach a table loop;
  * no other loop over its table would be run once per distinct situation (a loop
    over a block column never is: it runs by blocks);
  * it holds at least `MIN_ROWS` rows (below that a block saves nothing);
  * every loop that reads or writes it is one blocks run faster (`block_loops`):
    sums of one column at a time, and `e.x += k`. A body that walks the rows was
    measured up to 2.8 times slower on blocks, and choosing must never cost.

Anything this module does not recognise keeps plain `i64`.
"""

from __future__ import annotations

from dataclasses import dataclass, fields, is_dataclass, replace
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
from zclang.block_loops import BLOCK_TYPES, shortcut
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
    """One verdict per `i64`, `i32` or `u32` column of the program.

    `situation_of(loop)` is the cost of a row if the loop can run per distinct
    situation, else None; pass None when situations are off. The code generator
    plans no situation for a loop that touches a block column.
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
                if col.ty not in BLOCK_TYPES:
                    continue
                decl = decls.get((state.name, col.name)) or decls.get(("", col.name))
                why = refused.get(name, "")
                if not why and (decl is None or decl.attrs or decl.invariants):
                    why = "the column carries attributes or invariants"
                out.append(ColumnChoice(name, state.name, col.name, not why, why))
    out = _only_where_faster(prog, tc, tables, out)
    if situation_of is None:
        return out
    return _without_situations(prog, tables, out, situation_of, situation_cost)


def _touched(loop: ForEachStmt) -> Set[str]:
    return {n.field for n in _walk(loop.body) if isinstance(n, FieldExpr) and _on(n.target, (loop.var,))}


def _without_situations(
    prog: Program,
    tables: Any,
    choices: List[ColumnChoice],
    situation_of: Callable[[ForEachStmt], Optional[int]],
    situation_cost: int,
) -> List[ColumnChoice]:
    """A loop over a block column runs by blocks, not per distinct situation: it
    is one blocks run faster. Any other loop that would go by situations keeps
    its whole table plain, since block writes bypass what situations watch."""
    blocks: Dict[str, Set[str]] = {}
    for c in choices:
        if c.blocks:
            blocks.setdefault(c.table, set()).add(c.column)
    back: Dict[str, str] = {}
    for item in prog.items:
        for node in _walk(item):
            name = _loop_table(node, tables) if isinstance(node, ForEachStmt) else None
            if name not in blocks or _touched(node) & blocks[name]:
                continue
            cost = situation_of(node)
            if cost is not None and (isinstance(item, PhaseDef) or cost >= situation_cost):
                back.setdefault(name, f"a loop runs once per distinct situation instead{_line(node)}")
    return [replace(c, blocks=False, why=back[c.table]) if c.blocks and c.table in back else c for c in choices]


def _only_where_faster(prog: Program, tc: Any, tables: Any, choices: List[ColumnChoice]) -> List[ColumnChoice]:
    """Take blocks back from every column some loop would walk row by row.

    A loop is settled by its block windows only when all the row's columns it
    touches are in blocks, so taking one back can take others with it.
    """
    blocks = {(c.table, c.state, c.column) for c in choices if c.blocks}
    slower: Dict[Tuple[str, str, str], str] = {}
    loops = [n for n in _walk(prog.items) if isinstance(n, ForEachStmt) and _loop_table(n, tables)]
    changed = True
    while changed:
        changed = False
        for loop in loops:
            fe = tc.for_each_info.get(id(loop))
            if fe is None:
                continue
            touched = _touched(loop)
            inside = {c for c in touched if (fe.table_name, fe.state_name, c) in blocks}
            if not inside:
                continue
            if (
                inside == touched
                and len(inside) <= MAX_LOOP_COLS
                and loop_runs_by_block(loop)
                and shortcut(loop, inside, tc.type_of, lambda name: name not in tc.statics) is not None
            ):
                continue
            for column in inside:
                key = (fe.table_name, fe.state_name, column)
                blocks.discard(key)
                slower[key] = f"a loop goes through its rows, faster on a plain array{_line(loop)}"
            changed = True
    return [
        replace(c, blocks=False, why=slower[key]) if (key := (c.table, c.state, c.column)) in slower else c
        for c in choices
    ]
