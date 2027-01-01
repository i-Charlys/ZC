"""Refinement types: `type Name = Base where pred(self)`.

A refinement type is lowered to ordinary contracts before type checking, so the
Farkas verifier, runtime guards and bounds-check elimination need no new rules:

- a parameter `p: Name` becomes `p: Base` with `requires(pred(p))`;
- a return type `Name` becomes `Base` with `ensures(pred(result))`;
- `Name(x)` calls a generated identity function with `requires(pred)`;
- a local `x: Name` is initialised and re-assigned through `Name(...)`.

A value of type `Name` can only be produced through one of those contracts. Every
other position (struct field, array element, generic argument, `extern` fn, ...)
is rejected, because nothing there would check the condition.

The idea comes from Blood (github.com/anomalyco/blood, MIT); the implementation
is written from scratch for ZC.
"""

from __future__ import annotations

from dataclasses import fields, is_dataclass, replace
from typing import Any, Dict, List, Optional, Set

from zclang.ast import (
    AssignStmt,
    BinExpr,
    Block,
    CallExpr,
    CastExpr,
    ChainedCmpExpr,
    ClosureExpr,
    ComptimeIfTop,
    ConstDef,
    EnumDef,
    FieldExpr,
    FnDef,
    ForStmt,
    IdentBind,
    IdentExpr,
    ImplBlock,
    LetStmt,
    LitExpr,
    MatchArm,
    NamedType,
    PrimType,
    Program,
    RefinementTypeDef,
    RefType,
    StructDef,
    UnaryExpr,
    VarPat,
)
from zclang.errors import SourceSpan, ZcError

# name -> refinement definition, for the bindings in scope that carry one
_Scope = Dict[str, RefinementTypeDef]

_NUMERIC_BASES = frozenset(
    {f"{s}{w}" for s in "iu" for w in range(1, 65)} | {"usize", "isize", "f32", "f64"}
)
_PRED_NODES = (BinExpr, UnaryExpr, ChainedCmpExpr, CastExpr, LitExpr, IdentExpr)


def _error(message: str, span: SourceSpan, hint: Optional[str] = None) -> ZcError:
    return ZcError.single(code="E2001", message=message, span=span, hint=hint)


def _children(node: Any) -> List[Any]:
    if isinstance(node, (tuple, list)):
        return list(node)
    if is_dataclass(node) and not isinstance(node, SourceSpan):
        return [getattr(node, f.name) for f in fields(node)]
    return []


def _pred_names(pred: Any, type_name: str) -> Set[str]:
    """Names a predicate reads. Only operators, literals, `self` and constants."""
    names: Set[str] = set()
    stack: List[Any] = [pred]
    while stack:
        node = stack.pop()
        if isinstance(node, IdentExpr):
            names.add(node.name)
        if is_dataclass(node) and not isinstance(node, SourceSpan):
            span = getattr(node, "span", None)
            if not isinstance(node, _PRED_NODES) and span is not None and not type(node).__name__.endswith("Type"):
                raise _error(f"the condition of `type {type_name}` can only use operators, literals, `self` and constants", span)
        stack.extend(_children(node))
    return names


def _instantiate(node: Any, subject: str, span: SourceSpan) -> Any:
    """Fresh copy of a predicate with `self` renamed (passes key nodes by identity)."""
    if isinstance(node, tuple):
        return tuple(_instantiate(child, subject, span) for child in node)
    if not is_dataclass(node) or isinstance(node, SourceSpan):
        return node
    changes = {f.name: _instantiate(getattr(node, f.name), subject, span) for f in fields(node) if f.name != "span"}
    if isinstance(node, IdentExpr) and node.name == "self":
        changes["name"] = subject
    return replace(node, span=span, **changes)


class _Desugarer:
    def __init__(self, defs: Dict[str, RefinementTypeDef]) -> None:
        self.defs = defs
        self.pred_names = {name: _pred_names(d.pred, name) for name, d in defs.items()}
        self.constructed: Set[str] = set()
        # fn name -> indices of the parameters taken by reference
        self.by_ref: Dict[str, Set[int]] = {}

    # -- types -------------------------------------------------------------

    def _refinement(self, type_expr: Any) -> Optional[RefinementTypeDef]:
        if isinstance(type_expr, NamedType) and not type_expr.type_args:
            found = self.defs.get(type_expr.name)
            if found is not None:
                if not found.is_pub and found.span.file != type_expr.span.file:
                    raise ZcError.single(
                        code="E2009",
                        message=f"type `{found.name}` is private to `{found.span.file}`",
                        span=type_expr.span,
                    )
                return found
        return None

    def _base(self, ref: RefinementTypeDef, span: SourceSpan) -> PrimType:
        return replace(ref.base, span=span)  # type: ignore[return-value]

    def _condition(self, ref: RefinementTypeDef, subject: str, span: SourceSpan, visible: Set[str]) -> Any:
        clash = sorted((self.pred_names[ref.name] - {"self"}) & visible)
        if clash:
            raise _error(f"`{clash[0]}` hides the constant used by `type {ref.name}`; rename the parameter", span)
        return _instantiate(ref.pred, subject, span)

    # -- functions ---------------------------------------------------------

    def collect_signatures(self, items: Any) -> None:
        for item in items:
            if isinstance(item, ComptimeIfTop):
                self.collect_signatures(item.then_items + item.else_items)
            elif isinstance(item, ImplBlock):
                self.collect_signatures(item.methods)
            elif isinstance(item, FnDef):
                refs = {i for i, p in enumerate(item.params) if p.by_ref or isinstance(p.type_expr, RefType)}
                self.by_ref.setdefault(item.name, set()).update(refs)

    def item(self, item: Any) -> Any:
        if isinstance(item, ComptimeIfTop):
            return replace(
                item,
                then_items=tuple(self.item(i) for i in item.then_items),
                else_items=tuple(self.item(i) for i in item.else_items),
            )
        if isinstance(item, ImplBlock):
            return replace(item, methods=tuple(self.fn(m) for m in item.methods))
        if isinstance(item, FnDef):
            return self.fn(item)
        return item

    def fn(self, fdef: FnDef) -> FnDef:
        scope: _Scope = {}
        param_names = {p.name for p in fdef.params}
        params = []
        requires = []
        for param in fdef.params:
            ref = self._refinement(param.type_expr)
            if ref is None:
                params.append(param)
                continue
            if fdef.extern_abi is not None:
                raise _error(
                    f"`extern` function `{fdef.name}` cannot take `{ref.name}`: C callers are not checked",
                    param.span,
                    hint=f"take the base type and convert with `{ref.name}(x)`",
                )
            span = param.type_expr.span  # type: ignore[union-attr]
            requires.append(self._condition(ref, param.name, span, param_names))
            params.append(replace(param, type_expr=self._base(ref, span)))
            scope[param.name] = ref

        return_type = fdef.return_type
        ensures = []
        ref = self._refinement(return_type)
        if ref is not None:
            if fdef.extern_abi is not None:
                raise _error(f"`extern` function `{fdef.name}` cannot return `{ref.name}`", fdef.span)
            span = return_type.span  # type: ignore[union-attr]
            ensures.append(self._condition(ref, "result", span, param_names))
            return_type = self._base(ref, span)

        return replace(
            fdef,
            params=tuple(params),
            return_type=return_type,
            requires=tuple(requires) + fdef.requires,
            ensures=tuple(ensures) + fdef.ensures,
            body=self.node(fdef.body, scope),
        )

    def constructor(self, ref: RefinementTypeDef) -> FnDef:
        from zclang.parser import parse_source

        stub = parse_source(
            "fn zc_ctor(value: u8) -> u8 ensures(result == value) { value }", filename=ref.span.file
        ).items[0]
        assert isinstance(stub, FnDef)
        stub = _instantiate(stub, "self", ref.span)
        param = replace(stub.params[0], type_expr=self._base(ref, ref.span))
        return replace(
            stub,
            name=ref.name,
            params=(param,),
            return_type=self._base(ref, ref.span),
            requires=(self._condition(ref, "value", ref.span, {"value"}),),
            ensures=stub.ensures + (self._condition(ref, "result", ref.span, {"value"}),),
            is_pub=ref.is_pub,
        )

    # -- bodies ------------------------------------------------------------

    def _construct(self, ref: RefinementTypeDef, value: Any) -> Any:
        self.constructed.add(ref.name)
        if isinstance(value, CallExpr) and isinstance(value.callee, IdentExpr) and value.callee.name == ref.name:
            return value  # already converted by hand
        span = value.span
        return CallExpr(callee=IdentExpr(name=ref.name, span=span), args=(value,), span=span)

    def _refined_ident(self, expr: Any, scope: _Scope) -> Optional[str]:
        if isinstance(expr, IdentExpr) and expr.name in scope:
            return expr.name
        return None

    def _reject_alias(self, name: str, scope: _Scope, span: SourceSpan) -> None:
        raise _error(
            f"`{name}` has type `{scope[name].name}` and cannot be passed by reference",
            span,
            hint="copy it into a variable of the base type first",
        )

    def _check_call(self, call: CallExpr, scope: _Scope) -> None:
        callee = call.callee
        if isinstance(callee, IdentExpr):
            if callee.name in self.defs:
                self.constructed.add(callee.name)
            refs, args = self.by_ref.get(callee.name, set()), list(call.args)
        elif isinstance(callee, FieldExpr):
            refs, args = self.by_ref.get(callee.field, set()), [callee.target, *call.args]
        else:
            return
        for index in refs:
            if index < len(args):
                name = self._refined_ident(args[index], scope)
                if name is not None:
                    self._reject_alias(name, scope, args[index].span)

    def node(self, node: Any, scope: _Scope) -> Any:
        """Rewrite one subtree. `scope` is extended in place by `let`."""
        if isinstance(node, tuple):
            out = tuple(self.node(child, scope) for child in node)
            return node if all(a is b for a, b in zip(out, node)) else out
        if not is_dataclass(node) or isinstance(node, SourceSpan):
            return node

        if isinstance(node, Block):
            scope = dict(scope)
        elif isinstance(node, LetStmt):
            return self.let(node, scope)
        elif isinstance(node, ForStmt):
            scope = {k: v for k, v in scope.items() if k != node.var}
        elif isinstance(node, ClosureExpr):
            bound = {p.name for p in node.params}
            scope = {k: v for k, v in scope.items() if k not in bound}
        elif isinstance(node, MatchArm):
            bound = set()
            stack: List[Any] = [node.pattern]
            while stack:
                pat = stack.pop()
                if isinstance(pat, VarPat):
                    bound.add(pat.name)
                stack.extend(_children(pat))
            scope = {k: v for k, v in scope.items() if k not in bound}
        elif isinstance(node, CallExpr):
            self._check_call(node, scope)
        elif isinstance(node, UnaryExpr) and node.op == "&":
            name = self._refined_ident(node.operand, scope)
            if name is not None:
                self._reject_alias(name, scope, node.span)

        changes = {}
        for f in fields(node):
            old = getattr(node, f.name)
            new = self.node(old, scope)
            if new is not old:
                changes[f.name] = new
        node = replace(node, **changes) if changes else node

        if isinstance(node, AssignStmt):
            name = self._refined_ident(node.target, scope)
            if name is not None:
                value = node.value
                if node.op is not None:
                    value = BinExpr(op=node.op, left=replace(node.target), right=value, span=node.span)
                return replace(node, value=self._construct(scope[name], value), op=None)
        return node

    def let(self, stmt: LetStmt, scope: _Scope) -> LetStmt:
        init = self.node(stmt.init, scope)
        ref = self._refinement(stmt.type_expr)
        bind = stmt.bind
        if ref is None:
            stack: List[Any] = [bind]
            while stack:
                part = stack.pop()
                if isinstance(part, IdentBind):
                    scope.pop(part.name, None)
                stack.extend(_children(part))
            return replace(stmt, init=init) if init is not stmt.init else stmt
        if init is None or stmt.is_uninit or not isinstance(bind, IdentBind):
            raise _error(f"a `{ref.name}` variable needs an initial value", stmt.span)
        scope[bind.name] = ref
        span = stmt.type_expr.span  # type: ignore[union-attr]
        return replace(stmt, type_expr=self._base(ref, span), init=self._construct(ref, init))

    # -- leftovers ---------------------------------------------------------

    def reject_other_uses(self, items: Any) -> None:
        stack: List[Any] = [items]
        while stack:
            node = stack.pop()
            if isinstance(node, NamedType) and node.name in self.defs:
                raise _error(
                    f"refinement type `{node.name}` is only supported for parameters, return types and local variables",
                    node.span,
                    hint=f"use the base type there and convert with `{node.name}(x)`",
                )
            stack.extend(_children(node))


def desugar_refinements(prog: Program) -> Program:
    """Lower every refinement type in `prog`. Programs without one are returned as is."""
    defs: Dict[str, RefinementTypeDef] = {}
    for item in prog.items:
        if isinstance(item, RefinementTypeDef):
            if item.name in defs:
                raise _error(f"type `{item.name}` is defined twice", item.span)
            if not (isinstance(item.base, PrimType) and item.base.name in _NUMERIC_BASES):
                raise _error(f"`type {item.name}` needs an integer or float base type", item.base.span)
            defs[item.name] = item
    if not defs:
        return prog

    taken: Set[str] = set()
    consts: Set[str] = set()
    for item in prog.items:
        if isinstance(item, (FnDef, StructDef, EnumDef, ConstDef)):
            taken.add(item.name)
        if isinstance(item, ConstDef):
            consts.add(item.name)

    pass_ = _Desugarer(defs)
    for name, ref in defs.items():
        if name in taken:
            raise _error(f"`{name}` is already defined", ref.span)
        unknown = sorted(pass_.pred_names[name] - consts - {"self"})
        if unknown:
            raise _error(f"`type {name}` can only read `self` and constants, not `{unknown[0]}`", ref.pred.span)

    rest = tuple(i for i in prog.items if not isinstance(i, RefinementTypeDef))
    pass_.collect_signatures(rest)
    items = [pass_.item(i) for i in rest]
    items += [pass_.constructor(defs[name]) for name in sorted(pass_.constructed)]
    pass_.reject_other_uses(tuple(items))
    return replace(prog, items=tuple(items))
