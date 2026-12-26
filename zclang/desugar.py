"""Front-end desugaring passes (pure AST -> AST, run before comptime/type checking).

Lowered constructs (none of them reach the type checker):

* ``defer Stmt`` / ``defer { ... }``  -> deferred code is inlined (LIFO) before every
  ``return`` in the rest of the scope, before ``stop``/``next`` that leave the scope,
  and at the natural end of the scope.  ``return e`` evaluates ``e`` *before* running
  the deferred code (Go/Zig semantics).
* ``type Name = T``                    -> transparent alias, substituted structurally.
* ``import "m" as q`` + ``q.f(...)``   -> qualified access rewritten to ``f(...)``.
* ``for x in arr`` over arrays/slices/vararrays (any non-table iterable)
  -> ``for __i in 0..arr.len { x := arr[__i]; ... }``.
"""

from __future__ import annotations

import dataclasses
import itertools
from typing import Any, Callable, Dict, Iterable, List, Optional, Sequence, Set, Tuple

from zclang.ast import (
    AstNode,
    BreakStmt,
    Block,
    ClosureExpr,
    ContinueStmt,
    DeferStmt,
    ExprStmt,
    FieldExpr,
    FnDef,
    ForEachStmt,
    ForStmt,
    IdentBind,
    IdentExpr,
    ImportDecl,
    IndexExpr,
    LetStmt,
    LitExpr,
    NamedType,
    ParForStmt,
    Program,
    ReturnStmt,
    TableDef,
    TopItem,
    TryExpr,
    TypeAliasDef,
    TypeExpr,
    WhileStmt,
)
from zclang.errors import SourceSpan, ZcError

_counter = itertools.count()

_LOOPS = (ForStmt, WhileStmt, ForEachStmt, ParForStmt)


def _fresh(prefix: str) -> str:
    return f"__zc_{prefix}{next(_counter)}"


# ---------------------------------------------------------------------------
# Generic structural mapper over frozen dataclass AST nodes
# ---------------------------------------------------------------------------


def _map_value(val: Any, fn: Callable[[Any], Any], skip: Callable[[Any], bool]) -> Any:
    if isinstance(val, tuple):
        new = tuple(_map_value(v, fn, skip) for v in val)
        return val if all(a is b for a, b in zip(new, val)) else new
    if isinstance(val, list):
        return [_map_value(v, fn, skip) for v in val]
    if isinstance(val, AstNode) and dataclasses.is_dataclass(val):
        return map_node(val, fn, skip)
    return val


def map_node(node: Any, fn: Callable[[Any], Any], skip: Callable[[Any], bool] = lambda _n: False) -> Any:
    """Post-order rebuild: children first, then ``fn`` on the rebuilt node."""
    if not (isinstance(node, AstNode) and dataclasses.is_dataclass(node)):
        return node
    if skip(node):
        return fn(node)
    changes: Dict[str, Any] = {}
    for f in dataclasses.fields(node):
        old = getattr(node, f.name)
        new = _map_value(old, fn, skip)
        if new is not old:
            changes[f.name] = new
    if changes:
        node = dataclasses.replace(node, **changes)
    return fn(node)


def _walk(node: Any) -> Iterable[Any]:
    if isinstance(node, (tuple, list)):
        for v in node:
            yield from _walk(v)
    elif isinstance(node, AstNode) and dataclasses.is_dataclass(node):
        yield node
        for f in dataclasses.fields(node):
            yield from _walk(getattr(node, f.name))


# ---------------------------------------------------------------------------
# defer
# ---------------------------------------------------------------------------


def _stmt_block(stmts: Sequence[Any], span: SourceSpan) -> ExprStmt:
    return ExprStmt(expr=Block(stmts=tuple(stmts), tail_expr=None, span=span), span=span)


def _clone_defer(d: DeferStmt) -> List[Any]:
    return list(d.body.stmts) + ([ExprStmt(expr=d.body.tail_expr, span=d.span)] if d.body.tail_expr is not None else [])


def _inject_exits(stmt: Any, d: DeferStmt) -> Any:
    """Insert the deferred code before every scope exit reachable from ``stmt``."""

    def rewrite(node: Any, loop_depth: int) -> Any:
        if isinstance(node, ClosureExpr) or isinstance(node, DeferStmt):
            return node
        if isinstance(node, ReturnStmt):
            if node.value is None or isinstance(node.value, LitExpr):
                return _stmt_block([*_clone_defer(d), node], node.span)
            tmp = _fresh("dret")
            bind = LetStmt(
                attrs=(),
                bind=IdentBind(mult=None, is_mut=False, name=tmp, span=node.span),
                type_expr=None,
                init=node.value,
                span=node.span,
            )
            ret = ReturnStmt(value=IdentExpr(name=tmp, span=node.span), span=node.span)
            return _stmt_block([bind, *_clone_defer(d), ret], node.span)
        if isinstance(node, (BreakStmt, ContinueStmt)) and loop_depth == 0:
            return _stmt_block([*_clone_defer(d), node], node.span)
        if not (isinstance(node, AstNode) and dataclasses.is_dataclass(node)):
            return node
        depth = loop_depth + (1 if isinstance(node, _LOOPS) else 0)
        changes: Dict[str, Any] = {}
        for f in dataclasses.fields(node):
            old = getattr(node, f.name)
            new = _rewrite_val(old, depth)
            if new is not old:
                changes[f.name] = new
        return dataclasses.replace(node, **changes) if changes else node

    def _rewrite_val(val: Any, depth: int) -> Any:
        if isinstance(val, tuple):
            new = tuple(_rewrite_val(v, depth) for v in val)
            return val if all(a is b for a, b in zip(new, val)) else new
        if isinstance(val, ReturnStmt) or isinstance(val, (BreakStmt, ContinueStmt)):
            out = rewrite(val, depth)
            return out
        if isinstance(val, AstNode):
            return rewrite(val, depth)
        return val

    return rewrite(stmt, 0)


def _ends_with_exit(stmts: Sequence[Any]) -> bool:
    return bool(stmts) and isinstance(stmts[-1], (ReturnStmt, BreakStmt, ContinueStmt))


def _lower_block_defers(block: Block, unit_tail: bool) -> Block:
    stmts = list(block.stmts)
    idx = next((i for i, s in enumerate(stmts) if isinstance(s, DeferStmt)), None)
    if idx is None:
        return block
    d: DeferStmt = stmts[idx]
    rest_block = _lower_block_defers(
        Block(stmts=tuple(stmts[idx + 1 :]), tail_expr=block.tail_expr, span=block.span), unit_tail
    )
    for node in _walk(rest_block):
        if isinstance(node, TryExpr):
            raise ZcError.single(
                code="E1005",
                message="postfix `?` is not supported after a `defer` in the same scope",
                span=node.span,
                hint="unwrap with `switch` and an explicit `return`, so the deferred code runs",
            )
    rest = [_inject_exits(s, d) for s in rest_block.stmts]
    tail = rest_block.tail_expr
    if tail is not None:
        tail = _inject_exits(ExprStmt(expr=tail, span=tail.span), d).expr
    new_tail = None
    if tail is not None:
        if unit_tail:
            rest.append(ExprStmt(expr=tail, span=tail.span))
            rest.extend(_clone_defer(d))
        else:
            tmp = _fresh("dval")
            rest.append(
                LetStmt(
                    attrs=(),
                    bind=IdentBind(mult=None, is_mut=False, name=tmp, span=tail.span),
                    type_expr=None,
                    init=tail,
                    span=tail.span,
                )
            )
            rest.extend(_clone_defer(d))
            new_tail = IdentExpr(name=tmp, span=tail.span)
    elif not _ends_with_exit(rest):
        rest.extend(_clone_defer(d))
    return dataclasses.replace(block, stmts=tuple(stmts[:idx]) + tuple(rest), tail_expr=new_tail)


def _lower_defers(item: TopItem) -> TopItem:
    if not any(isinstance(n, DeferStmt) for n in _walk(item)):
        return item

    def fn(node: Any) -> Any:
        if isinstance(node, Block):
            # A tail expression in a statement-position block is unit-typed; we only
            # bind it to a temporary when it is the value of a non-unit function body.
            return _lower_block_defers(node, unit_tail=True)
        return node

    if isinstance(item, FnDef):
        ret_unit = item.return_type is None or getattr(item.return_type, "name", None) in ("unit", "void")
        new_body = _lower_block_defers(_lower_children(item.body, fn), unit_tail=ret_unit)
        return dataclasses.replace(item, body=new_body)
    return map_node(item, fn)


def _lower_children(block: Block, fn: Callable[[Any], Any]) -> Block:
    changes: Dict[str, Any] = {}
    for f in dataclasses.fields(block):
        old = getattr(block, f.name)
        new = _map_value(old, fn, lambda _n: False)
        if new is not old:
            changes[f.name] = new
    return dataclasses.replace(block, **changes) if changes else block


# ---------------------------------------------------------------------------
# type aliases
# ---------------------------------------------------------------------------


def _resolve_aliases(aliases: Dict[str, Tuple[TypeExpr, SourceSpan]]) -> Dict[str, TypeExpr]:
    resolved: Dict[str, TypeExpr] = {}

    def resolve(name: str, chain: Tuple[str, ...]) -> TypeExpr:
        if name in resolved:
            return resolved[name]
        target, span = aliases[name]
        if name in chain:
            raise ZcError.single(
                code="E2001",
                message=f"cyclic type alias: {' -> '.join((*chain, name))}",
                span=span,
            )

        def sub(node: Any) -> Any:
            if isinstance(node, NamedType) and not node.type_args and node.name in aliases:
                return resolve(node.name, (*chain, name))
            return node

        out = map_node(target, sub)
        resolved[name] = out
        return out

    for n in aliases:
        resolve(n, ())
    return resolved


def substitute_aliases(items: Sequence[TopItem], resolved: Dict[str, TypeExpr]) -> Tuple[TopItem, ...]:
    if not resolved:
        return tuple(items)

    def sub(node: Any) -> Any:
        if isinstance(node, NamedType) and not node.type_args and node.name in resolved:
            return resolved[node.name]
        return node

    return tuple(map_node(it, sub) for it in items)


# ---------------------------------------------------------------------------
# per-file entry point (called by the parser)
# ---------------------------------------------------------------------------


def desugar_file(prog: Program) -> Program:
    items = list(prog.items)
    aliases: Dict[str, Tuple[TypeExpr, SourceSpan]] = {}
    pub_names: List[str] = []
    for it in items:
        if isinstance(it, TypeAliasDef):
            if it.name in aliases:
                raise ZcError.single(code="E2004", message=f"duplicate type alias `{it.name}`", span=it.span)
            aliases[it.name] = (it.target, it.span)
            if it.is_pub:
                pub_names.append(it.name)
    items = [it for it in items if not isinstance(it, TypeAliasDef)]
    resolved = _resolve_aliases(aliases)
    items = list(substitute_aliases(items, resolved))

    qual = {it.alias for it in items if isinstance(it, ImportDecl) and it.alias}
    if qual:

        def unqualify(node: Any) -> Any:
            if isinstance(node, FieldExpr) and isinstance(node.target, IdentExpr) and node.target.name in qual:
                return IdentExpr(name=node.field, span=node.span)
            if isinstance(node, NamedType) and "." in node.name:
                head, _, tail = node.name.partition(".")
                if head in qual:
                    return dataclasses.replace(node, name=tail)
            return node

        items = [map_node(it, unqualify) for it in items]

    # `defer` / `errdefer` are lowered natively by typecheck + qtt_regions + codegen_c11
    # so labeled `stop`, value-producing block tails, `?`, and `errdefer` all compose cleanly.
    return dataclasses.replace(
        prog,
        items=tuple(items),
        type_aliases=tuple((n, resolved[n]) for n in pub_names),
    )


# ---------------------------------------------------------------------------
# whole-program entry point (called after imports are merged)
# ---------------------------------------------------------------------------


def _root_ident(e: Any) -> Optional[str]:
    while isinstance(e, FieldExpr):
        e = e.target
    return e.name if isinstance(e, IdentExpr) else None


def desugar_program(items: Sequence[TopItem], imported_aliases: Dict[str, TypeExpr]) -> Tuple[TopItem, ...]:
    out = substitute_aliases(items, imported_aliases)
    tables: Set[str] = {it.name for it in out if isinstance(it, TableDef)}
    table_states: Set[str] = {st.name for it in out if isinstance(it, TableDef) for st in it.states}

    def fn(node: Any) -> Any:
        if not isinstance(node, ForEachStmt):
            return node
        root = _root_ident(node.iterable)
        if root is not None and root in tables:
            return node
        if isinstance(node.iterable, FieldExpr) and node.iterable.field in table_states:
            return node
        span = node.span
        pre: List[Any] = []
        it_expr = node.iterable
        if root is None:
            tmp = _fresh("it")
            pre.append(
                LetStmt(
                    attrs=(),
                    bind=IdentBind(mult=None, is_mut=False, name=tmp, span=span),
                    type_expr=None,
                    init=it_expr,
                    span=span,
                )
            )
            it_expr = IdentExpr(name=tmp, span=span)
        idx = _fresh("i")
        elem = LetStmt(
            attrs=(),
            bind=IdentBind(mult=None, is_mut=False, name=node.var, span=span),
            type_expr=None,
            init=IndexExpr(target=it_expr, index=IdentExpr(name=idx, span=span), span=span),
            span=span,
        )
        body = dataclasses.replace(node.body, stmts=(elem, *node.body.stmts))
        loop = ForStmt(
            var=idx,
            start=LitExpr(kind="int", value=0, suffix=None, span=span),
            end=FieldExpr(target=it_expr, field="len", span=span),
            body=body,
            span=span,
            label=node.label,
            attrs=node.attrs,
            invariants=node.invariants,
        )
        if not pre:
            return loop
        return _stmt_block([*pre, loop], span)

    from zclang.licm_pure import hoist_pure_calls
    from zclang.loop_tile import tile_2d_loops
    from zclang.reduce_blocking import block_checked_reductions

    lowered = tuple(map_node(it, fn) for it in out)
    return tile_2d_loops(block_checked_reductions(hoist_pure_calls(lowered, _fresh), _fresh), _fresh)
