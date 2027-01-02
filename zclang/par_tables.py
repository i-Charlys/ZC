"""Which tables and views a piece of code uses, and which of them it changes.

A table is shared state that no name passes in, so the checks of `par for`,
`par reduce` and `parallel(...)` cannot see it among the outer variables they
follow. Nothing proves that two threads reach different rows: a write from more
than one of them is refused.

The walk follows every function called or named. It needs the whole program
typechecked, since a function may be written after the loop that calls it.
"""

from __future__ import annotations

from dataclasses import dataclass, fields, is_dataclass
from typing import Any, Dict, List, Optional, Tuple

from zclang.ast import AssignStmt, CallExpr, ClosureExpr, ForEachStmt, IdentExpr, PhaseDef
from zclang.errors import SourceSpan
from zclang.typesys import FnTy, RowViewTy

# Everything else changes the table: rows, columns, or the ring of buffers
# `snapshot`, `diff` and `fork` take their result from.
_READING_METHODS = ("count", "get", "is_valid")


@dataclass(frozen=True)
class Use:
    how: str  # `e.x = ...`, `T.spawn(...)`, `for ... in T`
    span: Optional[SourceSpan]  # in the code asked about, not in a callee
    path: Tuple[str, ...]  # the functions on the way


@dataclass
class Effects:
    uses: Dict[str, Use]  # name of a table or view -> first use
    writes: Dict[str, Use]  # name -> first change

    def add(self, name: str, use: Use, *, write: bool) -> None:
        self.uses.setdefault(name, use)
        if write:
            self.writes.setdefault(name, use)


class TableEffects:
    def __init__(self, tc: Any) -> None:
        self.tc = tc
        self._indirect: Optional[Effects] = None

    def of(self, node: Any) -> Effects:
        out = Effects({}, {})
        self._walk(node, out, set(), indirect=True)
        return out

    def _walk(self, root: Any, out: Effects, seen: set, *, indirect: bool) -> None:
        # (node, where in `root` it was reached from, functions on the way)
        todo: List[Tuple[Any, Optional[SourceSpan], Tuple[str, ...]]] = [(root, None, ())]
        while todo:
            node, site, path = todo.pop()
            if isinstance(node, (list, tuple)):
                todo.extend((n, site, path) for n in reversed(node))
                continue
            if not is_dataclass(node) or isinstance(node, (type, SourceSpan)):
                continue
            span = site or getattr(node, "span", None)
            called: Optional[str] = None
            if isinstance(node, AssignStmt):
                self._assign(node, out, span, path)
            elif isinstance(node, ForEachStmt) and id(node) in self.tc.for_each_info:
                name = self.tc.for_each_info[id(node)].table_name
                out.add(name, Use(f"for ... in {name}", span, path), write=False)
            elif isinstance(node, CallExpr):
                ct = self.tc.call_targets.get(id(node))
                if ct is None:
                    pass
                elif ct.kind == "table_method" and ct.enum_name is not None:
                    op = ct.name.split(":")[0]
                    out.add(ct.enum_name, Use(f"{ct.enum_name}.{op}(...)", span, path),
                            write=op not in _READING_METHODS)
                elif ct.kind == "view_method" and ct.enum_name is not None:
                    out.add(ct.enum_name, Use(f"{ct.enum_name}.{ct.name}(...)", span, path),
                            write=ct.name == "sync")
                elif ct.kind == "fn":
                    called = ct.name
                elif ct.kind in ("run_phases", "run_until_idle"):
                    for item in self.tc.prog.items:
                        if isinstance(item, PhaseDef):
                            todo.append((item.body, span, path + (item.name,)))
                    for name in self.tc.tables:
                        out.add(name, Use(ct.kind, span, path), write=True)
                elif ct.kind in ("closure", "local", "cfnptr") and indirect:
                    # which function runs is not known here: any that is taken as a value
                    taken = self._taken_as_values()
                    for name, use in taken.uses.items():
                        out.add(name, Use(f"a call through `{ct.name}`", span, path), write=name in taken.writes)
            elif isinstance(node, IdentExpr) and isinstance(self.tc.expr_types.get(id(node)), FnTy):
                called = node.name
            children = [getattr(node, f.name) for f in fields(node) if f.name != "span"]
            if isinstance(node, CallExpr) and isinstance(node.callee, IdentExpr):
                children = [node.args]  # the name is the call itself, not a value
            todo.extend((c, site, path) for c in reversed(children))
            if called is not None and called in self.tc.fns and called not in seen:
                seen.add(called)
                todo.append((self.tc.fns[called].ast_node.body, span, path + (called,)))

    def _assign(self, node: AssignStmt, out: Effects, span: Optional[SourceSpan], path: Tuple[str, ...]) -> None:
        # `row.x = v`, `row.v[i] = v`, `T.get(h).x = v`: some step of the target is a row
        target: Any = node.target
        if isinstance(target, IdentExpr):
            return  # `row = T.get(h)` only points a local elsewhere
        field = ""
        while target is not None:
            ty = self.tc.expr_types.get(id(target))
            if isinstance(ty, RowViewTy):
                row = target.name if isinstance(target, IdentExpr) else f"{ty.table_name}.get(...)"
                out.add(ty.table_name, Use(f"{row}{field} = ...", span, path), write=True)
                return
            if hasattr(target, "field"):
                field = f".{target.field}{field}"
            target = getattr(target, "target", None)

    def _taken_as_values(self) -> Effects:
        """What the closures of the program and the functions used as values may do."""
        if self._indirect is None:
            self._indirect = Effects({}, {})
            seen: set = set()
            todo: List[Any] = [self.tc.prog.items]
            while todo:
                node = todo.pop()
                if isinstance(node, (list, tuple)):
                    todo.extend(node)
                    continue
                if not is_dataclass(node) or isinstance(node, (type, SourceSpan)):
                    continue
                if isinstance(node, ClosureExpr):
                    self._walk(node.body, self._indirect, seen, indirect=False)
                elif isinstance(node, CallExpr) and isinstance(node.callee, IdentExpr):
                    todo.append(node.args)
                    continue
                elif isinstance(node, IdentExpr) and isinstance(self.tc.expr_types.get(id(node)), FnTy):
                    if node.name in self.tc.fns and node.name not in seen:
                        seen.add(node.name)
                        self._walk(self.tc.fns[node.name].ast_node.body, self._indirect, seen, indirect=False)
                todo.extend(getattr(node, f.name) for f in fields(node) if f.name != "span")
        return self._indirect
