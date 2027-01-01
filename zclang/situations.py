"""Compute per distinct *situation* instead of per row (`--dump-situations`, `--no-situations`).

A `for e in Table.State` body is a pure function of the columns it reads when it
touches nothing but that row, its own locals and constants. Two rows that agree
bit for bit on those columns then get the same writes. The compiled loop uses
this twice: it may run over one row per distinct situation and leave the rows
untouched (`ZcTableLazy` in `csrc/zc_table_state.h`), and when a row is
expensive it keeps a cache `columns read -> columns written`.

This module only decides *whether* a loop qualifies; `codegen_c11` emits it.
Anything it does not recognise disqualifies the loop (the loop is then compiled
exactly as before).
"""

from __future__ import annotations

from dataclasses import dataclass, fields, is_dataclass
from typing import Any, Callable, Dict, List, Optional, Set, Tuple

from zclang.ast import (
    AssignStmt,
    BinExpr,
    Block,
    BreakStmt,
    CallExpr,
    CastExpr,
    ChainedCmpExpr,
    ContinueStmt,
    ExprStmt,
    FieldExpr,
    FnDef,
    ForEachStmt,
    ForStmt,
    IdentBind,
    IdentExpr,
    IfExpr,
    LetStmt,
    LitExpr,
    ParForStmt,
    ParReduceExpr,
    ParallelExpr,
    ReturnStmt,
    TernaryExpr,
    UnaryExpr,
    WhileStmt,
)

# Estimated work of one row, in simple operations, below which looking the row up
# would cost about as much as computing it (measured: break-even near 40).
MIN_COST = 64
# Assumed trip count of a loop whose bounds are not literals.
UNKNOWN_TRIPS = 64
_COST_CAP = 1_000_000

SCALARS = frozenset(
    {"bool", "u8", "u16", "u32", "u64", "i8", "i16", "i32", "i64", "f32", "f64"}
)
_CONVERSIONS = SCALARS - {"bool"}
_PURE_UNARY = frozenset({"-", "!", "~"})


class _Reject(Exception):
    pass


@dataclass(frozen=True)
class SituationPlan:
    reads: Tuple[str, ...]
    writes: Tuple[str, ...]
    cost: int


class _Walker:
    """Walks one loop body, or one callee body when `row` is None."""

    def __init__(self, owner: "Analyzer", row: Optional[str], is_outer: Callable[[str], bool]) -> None:
        self.owner = owner
        self.row = row
        self.is_outer = is_outer
        self.locals: Set[str] = set()
        self.reads: Dict[str, None] = {}
        self.writes: Dict[str, None] = {}
        self.loop_depth = 0

    def block(self, blk: Block) -> int:
        # A local is gone after its block: the same name may then mean an outer variable.
        outside = set(self.locals)
        cost = sum(self.stmt(s) for s in blk.stmts)
        if blk.tail_expr is not None:
            cost += self.expr(blk.tail_expr)
        self.locals = outside
        return min(cost, _COST_CAP)

    def stmt(self, s: Any) -> int:
        if isinstance(s, LetStmt):
            if not isinstance(s.bind, IdentBind) or s.init is None or s.is_uninit:
                raise _Reject("a local is destructured or left uninitialised")
            cost = self.expr(s.init)
            self.locals.add(s.bind.name)
            return cost + 1
        if isinstance(s, AssignStmt):
            cost = self.expr(s.value) + 1
            t = s.target
            if isinstance(t, IdentExpr) and t.name in self.locals:
                return cost
            if self._is_row_field(t):
                self.writes[t.field] = None
                if s.op is not None:
                    self.reads[t.field] = None
                return cost
            raise _Reject("it writes something other than this row and its own locals")
        if isinstance(s, ExprStmt):
            return self.expr(s.expr)
        if isinstance(s, ForStmt):
            cost = self.expr(s.start) + self.expr(s.end)
            trips = UNKNOWN_TRIPS
            if isinstance(s.start, LitExpr) and isinstance(s.end, LitExpr):
                trips = max(0, int(s.end.value) - int(s.start.value)) + int(s.inclusive)
            outside = set(self.locals)
            self.locals.add(s.var)
            self.loop_depth += 1
            body = self.block(s.body)
            self.loop_depth -= 1
            self.locals = outside
            return min(cost + trips * (body + 2), _COST_CAP)
        if isinstance(s, WhileStmt):
            if s.cond_inits:
                raise _Reject("a `while` declares variables in its condition")
            cost = self.expr(s.cond)
            self.loop_depth += 1
            body = self.block(s.body)
            self.loop_depth -= 1
            return min(UNKNOWN_TRIPS * (cost + body + 1), _COST_CAP)
        if isinstance(s, (BreakStmt, ContinueStmt)):
            # Only those that stay inside a loop of the body itself.
            if self.loop_depth == 0 or s.label is not None:
                raise _Reject("`break`/`continue` leaves the row early")
            return 1
        if isinstance(s, ReturnStmt) and self.row is None:
            return 1 + (self.expr(s.value) if s.value is not None else 0)
        raise _Reject(f"it contains a {type(s).__name__}")

    def expr(self, e: Any) -> int:
        if isinstance(e, LitExpr):
            if e.kind not in ("int", "float", "bool", "byte"):
                raise _Reject(f"it uses a {e.kind} literal")
            return 0
        if isinstance(e, IdentExpr):
            if e.name in self.locals:
                return 0
            if e.name in self.owner.consts and not self.is_outer(e.name):
                return 0
            if e.name == self.row:
                raise _Reject("the row is used as a whole")
            raise _Reject(f"it reads `{e.name}`, which is neither a column, a local nor a constant")
        if isinstance(e, FieldExpr):
            if self._is_row_field(e):
                self.reads[e.field] = None
                return 1
            raise _Reject("it reads a field of something other than this row")
        if isinstance(e, BinExpr):
            weight = 8 if e.op in ("/", "%") else 1
            return weight + self.expr(e.left) + self.expr(e.right)
        if isinstance(e, UnaryExpr):
            if e.op not in _PURE_UNARY:
                raise _Reject(f"it uses unary `{e.op}`")
            return 1 + self.expr(e.operand)
        if isinstance(e, CastExpr):
            return 1 + self.expr(e.expr)
        if isinstance(e, TernaryExpr):
            return 1 + self.expr(e.cond) + max(self.expr(e.then_expr), self.expr(e.else_expr))
        if isinstance(e, ChainedCmpExpr):
            return len(e.ops) + sum(self.expr(o) for o in e.operands)
        if isinstance(e, Block):
            return self.block(e)
        if isinstance(e, IfExpr):
            if e.cond_inits:
                raise _Reject("an `if` declares variables in its condition")
            cost = 1 + self.expr(e.cond)
            then = self.block(e.then_block)
            other = self.expr(e.else_branch) if e.else_branch is not None else 0
            return cost + max(then, other)
        if isinstance(e, CallExpr):
            if not isinstance(e.callee, IdentExpr):
                raise _Reject("it calls a method")
            name = e.callee.name
            if name in self.locals or self.is_outer(name):
                raise _Reject(f"it calls the value `{name}`")
            args = sum(self.expr(a) for a in e.args)
            if name in _CONVERSIONS and name not in self.owner.fns:
                return 1 + args
            return min(2 + args + self.owner.fn_cost(name), _COST_CAP)
        raise _Reject(f"it contains a {type(e).__name__}")

    def _is_row_field(self, e: Any) -> bool:
        return (
            self.row is not None
            and isinstance(e, FieldExpr)
            and isinstance(e.target, IdentExpr)
            and e.target.name == self.row
            and self.row not in self.locals
        )


class Analyzer:
    def __init__(self, fns: Dict[str, FnDef], consts: Set[str]) -> None:
        self.fns = fns
        self.consts = consts
        self._fn_cost: Dict[str, Optional[int]] = {}
        self._visiting: Set[str] = set()
        self._cycles = 0

    def fn_cost(self, name: str) -> int:
        """Work of one call to a pure function, or `_Reject` if it is not known pure."""
        if name in self._visiting:
            self._cycles += 1
            return _COST_CAP  # recursion: certainly worth looking up
        if name in self._fn_cost:
            cost = self._fn_cost[name]
            if cost is None:
                raise _Reject(f"`{name}` is not a pure function of scalars")
            return cost
        fdef = self.fns.get(name)
        pure = (
            fdef is not None
            and fdef.body is not None
            and not fdef.generic_params
            and all(_scalar_type_expr(p.type_expr) and not p.by_ref for p in fdef.params)
        )
        if not pure:
            self._fn_cost[name] = None
            raise _Reject(f"`{name}` is not a pure function of scalars")
        walker = _Walker(self, None, lambda _n: False)
        walker.locals.update(p.name for p in fdef.params)
        self._visiting.add(name)
        cycles = self._cycles
        try:
            cost = walker.block(fdef.body)
        except _Reject as why:
            # A verdict reached while a caller is still open may lean on the
            # recursion shortcut, so only a rejection is safe to remember.
            self._fn_cost[name] = None
            raise _Reject(f"`{name}` is not pure: {why}") from None
        finally:
            self._visiting.discard(name)
        if not self._visiting or cycles == self._cycles:
            self._fn_cost[name] = cost
        return cost

    def is_pure(self, name: str) -> bool:
        """`name(...)` computes from its arguments only: a conversion or a pure function."""
        if name in _CONVERSIONS and name not in self.fns:
            return True
        try:
            self.fn_cost(name)
        except _Reject:
            return False
        return True

    def plan(self, stmt: ForEachStmt, is_outer: Callable[[str], bool]) -> Tuple[Optional[SituationPlan], str]:
        """`(plan, "")` for a loop that depends only on its row, else `(None, reason)`."""
        if getattr(stmt, "invariants", ()):
            return None, "it carries loop invariants"
        walker = _Walker(self, stmt.var, is_outer)
        try:
            cost = walker.block(stmt.body)
        except _Reject as why:
            return None, str(why)
        if not walker.writes:
            return None, "it writes no column"
        return SituationPlan(tuple(walker.reads), tuple(walker.writes), cost), ""


def table_loops_may_run_in_parallel(items: Tuple[Any, ...]) -> bool:
    """True if a `par` construct can reach a table loop or `run_phases`.

    Leaving rows untouched changes the table as a whole when a loop starts, so
    two threads must never start table loops at the same time.
    """
    fns = {f.name: f for f in items if isinstance(f, FnDef)}
    todo: List[Any] = []
    for node in _nodes(items):
        if isinstance(node, (ParForStmt, ParReduceExpr, ParallelExpr)):
            todo.append(node)
    seen: Set[str] = set()
    while todo:
        for node in _nodes(todo.pop()):
            if isinstance(node, ForEachStmt):
                return True
            if isinstance(node, IdentExpr):
                if node.name == "run_phases":
                    return True
                if node.name in fns and node.name not in seen:
                    seen.add(node.name)
                    todo.append(fns[node.name])
    return False


def _nodes(root: Any) -> Any:
    stack = [root]
    while stack:
        node = stack.pop()
        if isinstance(node, (tuple, list)):
            stack.extend(node)
        elif is_dataclass(node) and not isinstance(node, type):
            yield node
            stack.extend(getattr(node, f.name) for f in fields(node))


def _scalar_type_expr(te: Any) -> bool:
    return getattr(te, "name", None) in SCALARS
