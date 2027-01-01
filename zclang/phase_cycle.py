"""Cycles of table states driven by `run_until_idle(...)`, and phases as functions.

A phase waits for rows in the source state of its first `transitions(...)` entry.
`run_until_idle` runs, in rounds, every listed phase whose state has rows, and
returns when a whole round finds none. The program has no loop of its own: a turn
is a cycle in the graph of states.

Rule: every cycle of states must cross a wall, a phase that reaches the host
(a C call, I/O, a wait) on every run. This is Esterel's ban on instantaneous
loops and Lustre's "no cycle without a delay", read on table states. The
declared transitions are checked here; what the code really does (a row moved or
spawned by a called function) is covered at run time, where the scheduler traps
after more wall-less rounds than any forward drain of the rows could need.

Pure Python stdlib only.
"""

from __future__ import annotations

from dataclasses import fields, is_dataclass, replace
from typing import Any, Dict, List, Optional, Set, Tuple

from zclang.ast import (
    AssignStmt,
    BinExpr,
    Block,
    BreakStmt,
    CallExpr,
    ContinueStmt,
    ExprStmt,
    FieldExpr,
    FnDef,
    ForEachStmt,
    IdentExpr,
    LetStmt,
    PhaseDef,
    Program,
    ReturnStmt,
    SourceSpan,
    TryExpr,
)

PHASE_FN_PREFIX = "zc_phase__"

# Conditional or deferred evaluation: a call inside may not happen.
_MAYBE = ("IfExpr", "ComptimeIfExpr", "MatchExpr", "ClosureExpr", "TernaryExpr")
_HOST_CAPS = frozenset(("fs", "net", "time", "stdin", "stdout", "ffi"))
# C library calls that only compute or read memory: making one is not a wall.
# (libm and `mem*` need no capability at all, so they never were.)
_PURE_LIBC = frozenset(
    (
        "isalnum isalpha isascii isblank iscntrl isdigit isgraph islower isprint ispunct isspace "
        "isupper isxdigit tolower toupper abs labs llabs atoi atol atoll atof strcmp strncmp "
        "strcasecmp strncasecmp strnlen strchr strrchr strstr strspn strcspn strpbrk htonl htons "
        "ntohl ntohs"
    ).split()
)


def phase_fn_name(phase: str) -> str:
    return PHASE_FN_PREFIX + phase


def phase_as_fn(pdef: PhaseDef) -> FnDef:
    """The phase as an ordinary unit function, so that termination, memory,
    `defer` and code generation treat it like any other."""
    return FnDef(
        attrs=pdef.attrs,
        name=phase_fn_name(pdef.name),
        params=pdef.params,
        return_type=None,
        body=pdef.body,
        span=pdef.span,
    )


def with_phase_fns(prog: Program, tc: Any) -> Program:
    """`prog` plus one function per phase (the same objects on every call)."""
    fns = tc.typed_program.phase_fns
    if not fns:
        return prog
    names = {f.name for f in fns}
    if any(isinstance(i, FnDef) and i.name in names for i in prog.items):
        return prog
    return replace(prog, items=tuple(prog.items) + tuple(fns))


def _walk(node: Any):
    """Every AST node under `node`, including itself."""
    stack = [node]
    while stack:
        cur = stack.pop()
        if isinstance(cur, (list, tuple)):
            stack.extend(cur)
        elif is_dataclass(cur) and not isinstance(cur, SourceSpan):
            yield cur
            stack.extend(getattr(cur, f.name) for f in fields(cur) if f.name != "span")


def _may_leave(node: Any) -> bool:
    return any(isinstance(n, (BreakStmt, ContinueStmt, ReturnStmt, TryExpr)) for n in _walk(node))


def _may_empty(
    node: Any,
    state: Tuple[str, str],
    call_targets: Dict[int, Any],
    fns: Dict[str, FnDef],
    moves: Dict[int, Any],
    seen: Set[str],
) -> bool:
    """Can running `node` take a row out of the table state `state`?"""
    table, name = state
    for n in _walk(node):
        if not isinstance(n, CallExpr):
            continue
        ct = call_targets.get(id(n))
        if ct is None:
            continue
        if ct.kind in ("closure", "local"):
            return True  # unknown code
        if ct.kind == "table_method" and ct.enum_name == table:
            if ct.name in ("restore", "apply_patch", "delete:*", "delete:" + name):
                return True
            if ct.name == "move_state" and moves[id(n)][1] == name:
                return True
        if ct.kind == "fn" and ct.name in fns and ct.name not in seen:
            seen.add(ct.name)
            if _may_empty(fns[ct.name].body, state, call_targets, fns, moves, seen):
                return True
    return False


class _WallFinder:
    """Does a body reach the host on every run?"""

    def __init__(
        self, call_targets: Dict[int, Any], fns: Dict[str, FnDef], extern_cap, moves: Dict[int, Any]
    ) -> None:
        self.call_targets = call_targets
        self.fns = fns
        self.extern_cap = extern_cap
        self.moves = moves
        self.seen: Set[str] = set()

    def block(self, block: Block, trigger: Optional[Tuple[str, str]]) -> bool:
        for st in block.stmts:
            if isinstance(st, ForEachStmt):
                # Rows of the trigger state exist when the phase runs.
                it = st.iterable
                if (
                    trigger is not None
                    and isinstance(it, FieldExpr)
                    and isinstance(it.target, IdentExpr)
                    and (it.target.name, it.field) == trigger
                    and self.block(st.body, None)
                ):
                    return True
            elif isinstance(st, LetStmt):
                if st.init is not None and self.expr(st.init):
                    return True
            elif isinstance(st, AssignStmt):
                if self.expr(st.value):
                    return True
            elif isinstance(st, ExprStmt):
                if self.expr(st.expr):
                    return True
            if _may_leave(st):
                return False
            # Past this point the trigger state may have no row left to visit.
            if trigger is not None and _may_empty(
                st, trigger, self.call_targets, self.fns, self.moves, set()
            ):
                trigger = None
        return block.tail_expr is not None and self.expr(block.tail_expr)

    def expr(self, e: Any) -> bool:
        # The test of an `if` and the subject of a `match` are always evaluated.
        if type(e).__name__ == "IfExpr" and not e.cond_inits:
            return self.expr(e.cond)
        if type(e).__name__ == "MatchExpr":
            return self.expr(e.scrutinee)
        if type(e).__name__ in _MAYBE:
            return False
        if isinstance(e, Block):
            return self.block(e, None)
        if isinstance(e, BinExpr) and e.op in ("&&", "||"):
            return self.expr(e.left)
        if isinstance(e, CallExpr):
            if any(self.expr(a) for a in e.args):
                return True
            ct = self.call_targets.get(id(e))
            if ct is None:
                return False
            if ct.kind == "extern":
                return ct.name not in _PURE_LIBC and self.extern_cap(ct.name) in _HOST_CAPS
            if ct.kind == "fn" and ct.name in self.fns and ct.name not in self.seen:
                self.seen.add(ct.name)
                found = self.block(self.fns[ct.name].body, None)
                self.seen.discard(ct.name)
                return found
            return False
        if is_dataclass(e):
            return any(
                self.expr(c)
                for f in fields(e)
                if f.name != "span"
                for c in ([getattr(e, f.name)] if not isinstance(getattr(e, f.name), tuple) else getattr(e, f.name))
                if is_dataclass(c) and not isinstance(c, SourceSpan)
            )
        return False


def is_wall(
    pdef: PhaseDef, call_targets: Dict[int, Any], fns: Dict[str, FnDef], extern_cap, moves: Dict[int, Any]
) -> bool:
    first = pdef.transitions[0]
    finder = _WallFinder(call_targets, fns, extern_cap, moves)
    return finder.block(pdef.body, (first.table, first.from_state))


def find_wallless_cycle(
    phases: List[Tuple[str, Tuple[Tuple[str, str, str], ...]]],
) -> Optional[List[Tuple[str, str, str, str]]]:
    """`phases` are the non-wall ones, as (name, transitions). Returns a cycle of
    (table, from, to, phase) edges if their states form one."""
    graph: Dict[Tuple[str, str], List[Tuple[str, str, str, str]]] = {}
    for name, transitions in phases:
        for table, src, dst in transitions:
            graph.setdefault((table, src), []).append((table, src, dst, name))
    done: Set[Tuple[str, str]] = set()
    path: List[Tuple[str, str, str, str]] = []
    on_path: Dict[Tuple[str, str], int] = {}

    def visit(node: Tuple[str, str]) -> Optional[List[Tuple[str, str, str, str]]]:
        on_path[node] = len(path)
        for edge in graph.get(node, ()):
            nxt = (edge[0], edge[2])
            if nxt in on_path:
                return path[on_path[nxt]:] + [edge]
            if nxt not in done:
                path.append(edge)
                found = visit(nxt)
                if found is not None:
                    return found
                path.pop()
        del on_path[node]
        done.add(node)
        return None

    for node in list(graph):
        if node not in done:
            found = visit(node)
            if found is not None:
                return found
    return None


__all__ = [
    "PHASE_FN_PREFIX",
    "find_wallless_cycle",
    "is_wall",
    "phase_as_fn",
    "phase_fn_name",
    "with_phase_fns",
]
