"""Loop-invariant hoisting of calls to *pure* ZC functions (pure AST -> AST).

A C compiler can only hoist ``f(buf, n)`` out of a loop when it can prove ``f`` has no
side effects and always returns; with ZC's trapping checks (OOB, overflow) GCC cannot
mark such functions ``pure``.  ZC knows more, so it hoists them itself -- exactly:

    for i in lo..hi { x = a + f(b, k) ... }
      ==>
    __lo := lo; __hi := hi
    if __lo < __hi { __p := f(b, k); for i in __lo..__hi { x = a + __p ... } }

Conditions (all syntactic, conservative):

* ``f`` is pure: not extern, assigns only to its own locals (index/field writes only into
  locals declared with a value type), calls only pure functions, references only its
  params, locals, pure functions and ``const`` items, and contains no raw/region/par/
  spawn/closure/channel construct.
* The call sits in the **first** statement of the loop body and is evaluated first:
  everything evaluated before it in that statement is an identifier or a literal, and it
  is not under ``&&``/``||``/``if``/``??``.  Hence even a trap inside ``f`` happens at the
  same point (before any other effect of the first iteration).
* Every argument is a literal or a name that does not occur anywhere else in the loop
  body (so it cannot be reassigned, mutated, or passed to another function).
* The loop runs at least once whenever the call is evaluated (``if __lo < __hi``).

The result: the call is evaluated once instead of once per iteration.
"""

from __future__ import annotations

import dataclasses
from typing import Any, Dict, List, Optional, Set, Tuple

from zclang.ast import (
    AssignStmt,
    BinExpr,
    Block,
    CallExpr,
    ConstDef,
    ExprStmt,
    FieldExpr,
    FixedArrayType,
    FnDef,
    ForEachStmt,
    ForStmt,
    IdentBind,
    IdentExpr,
    IfExpr,
    IndexExpr,
    LetStmt,
    LitExpr,
    Param,
    PrimType,
    TopItem,
    UnaryExpr,
)

_DENY = ("Raw", "Region", "Spawn", "ParFor", "Closure", "Chan", "Asm", "Defer", "Select", "Atomic")
_PRIM_CASTS = {"i8", "i16", "i32", "i64", "u8", "u16", "u32", "u64", "isize", "usize", "f32", "f64", "bool"}
_SAFE_BINOPS = {"+", "-", "*", "/", "%", "&", "|", "^", "<<", ">>", "+%", "-%", "*%", "+|", "-|",
                "==", "!=", "<", "<=", ">", ">="}


def _walk(node: Any):
    from zclang.desugar import _walk as w

    return w(node)


def _root(e: Any) -> Optional[str]:
    while isinstance(e, (IndexExpr, FieldExpr)):
        e = e.target
    return e.name if isinstance(e, IdentExpr) else None


def _binders(fn: FnDef) -> Tuple[Set[str], Set[str]]:
    """(all local binder names, locals declared with a value type)."""
    names: Set[str] = set()
    value_locals: Set[str] = set()
    for n in _walk(fn.body):
        if isinstance(n, LetStmt) and isinstance(n.bind, IdentBind):
            names.add(n.bind.name)
            if isinstance(n.type_expr, (PrimType, FixedArrayType)):
                value_locals.add(n.bind.name)
        elif isinstance(n, (ForStmt, ForEachStmt)):
            names.add(n.var)
        elif dataclasses.is_dataclass(n) and isinstance(getattr(n, "name", None), str) and (
            "Pat" in type(n).__name__ or "Bind" in type(n).__name__
        ):
            names.add(n.name)
    return names, value_locals


def _pure_fns(items: List[TopItem]) -> Tuple[Set[str], Set[str]]:
    fns = {it.name: it for it in items if isinstance(it, FnDef) and it.extern_abi is None and not it.impl_target}
    consts = {it.name for it in items if isinstance(it, ConstDef)}
    names = list(fns)
    dup = {n for n in names if names.count(n) > 1}
    pure = {n for n in fns if n not in dup}
    changed = True
    while changed:
        changed = False
        for name in list(pure):
            fn = fns[name]
            params = {p.name for p in fn.params}
            scalar_params = {p.name for p in fn.params if isinstance(p.type_expr, PrimType) and not p.by_ref}
            locals_, value_locals = _binders(fn)
            ok = not fn.is_comptime and not any(p.by_ref for p in fn.params)
            for n in _walk(fn.body) if ok else ():
                cls = type(n).__name__
                if any(d in cls for d in _DENY):
                    ok = False
                elif isinstance(n, AssignStmt):
                    r = _root(n.target)
                    if isinstance(n.target, IdentExpr):
                        ok = r in locals_ or r in scalar_params
                    else:
                        ok = r in value_locals
                elif isinstance(n, CallExpr):
                    ok = isinstance(n.callee, IdentExpr) and (n.callee.name in pure or n.callee.name in _PRIM_CASTS)
                elif isinstance(n, IdentExpr):
                    ok = (
                        n.name in params
                        or n.name in locals_
                        or n.name in pure
                        or n.name in consts
                        or n.name in _PRIM_CASTS
                    )
                if not ok:
                    break
            if not ok:
                pure.discard(name)
                changed = True
    # Track pure functions that take any non-scalar/reference parameter (slice/ptr/array/struct)
    # and can therefore observe memory mutations in the enclosing loop via aliasing.
    reads_mem: Set[str] = {
        name
        for name in pure
        if any(not isinstance(p.type_expr, PrimType) or p.by_ref for p in fns[name].params)
    }
    changed = True
    while changed:
        changed = False
        for name in pure - reads_mem:
            for n in _walk(fns[name].body):
                if isinstance(n, CallExpr) and isinstance(n.callee, IdentExpr) and n.callee.name in reads_mem:
                    reads_mem.add(name)
                    changed = True
                    break
    return pure, reads_mem


def _loop_mutates_memory(body: Block, skip_call: CallExpr, pure: Set[str], enclosing_by_ref: Set[str]) -> bool:
    for n in _walk(body):
        if n is skip_call:
            continue
        cls = type(n).__name__
        if any(d in cls for d in _DENY):
            return True
        if isinstance(n, AssignStmt):
            if not isinstance(n.target, IdentExpr):
                return True
            if n.target.name in enclosing_by_ref:
                return True
        elif isinstance(n, UnaryExpr) and n.op == "&":
            return True
        elif isinstance(n, CallExpr):
            if not (isinstance(n.callee, IdentExpr) and (n.callee.name in pure or n.callee.name in _PRIM_CASTS)):
                return True
    return False


def _find_first_call(e: Any, pure: Set[str]) -> Optional[CallExpr]:
    if isinstance(e, CallExpr):
        if isinstance(e.callee, IdentExpr) and e.callee.name in pure:
            return e
        return None
    if isinstance(e, BinExpr) and e.op in _SAFE_BINOPS:
        got = _find_first_call(e.left, pure)
        if got is not None:
            return got
        if isinstance(e.left, (IdentExpr, LitExpr)):
            return _find_first_call(e.right, pure)
    return None


def _names_in(node: Any) -> List[str]:
    return [n.name for n in _walk(node) if isinstance(n, IdentExpr)]


def _hoistable(
    stmt: ForStmt,
    pure: Set[str],
    reads_mem: Set[str],
    enclosing_by_ref: Set[str],
) -> Optional[CallExpr]:
    if stmt.label or stmt.attrs or stmt.invariants or not stmt.body.stmts:
        return None
    s0 = stmt.body.stmts[0]
    if isinstance(s0, AssignStmt) and isinstance(s0.target, IdentExpr):
        expr = s0.value
    elif isinstance(s0, LetStmt):
        expr = s0.init
    else:
        return None
    call = _find_first_call(expr, pure) if expr is not None else None
    if call is None:
        return None
    if isinstance(call.callee, IdentExpr) and call.callee.name in reads_mem:
        if _loop_mutates_memory(stmt.body, call, pure, enclosing_by_ref):
            return None
    arg_names: List[str] = []
    for a in call.args:
        if isinstance(a, LitExpr):
            continue
        if not isinstance(a, IdentExpr) or a.name == stmt.var:
            return None
        arg_names.append(a.name)
    body_names = _names_in(stmt.body)
    for nm in arg_names:
        if body_names.count(nm) != arg_names.count(nm):
            return None  # the name occurs elsewhere in the body
    return call


def _replace_node(node: Any, target: Any, repl: Any) -> Any:
    from zclang.desugar import map_node

    return map_node(node, lambda n: repl if n is target else n)


def hoist_pure_calls(items: Tuple[TopItem, ...], fresh) -> Tuple[TopItem, ...]:
    from zclang.desugar import map_node

    pure, reads_mem = _pure_fns(list(items))
    if not pure:
        return items

    out_items: List[TopItem] = []
    for it in items:
        if not isinstance(it, FnDef):
            out_items.append(it)
            continue
        enclosing_by_ref = {p.name for p in it.params if p.by_ref}

        def fn(node: Any, _by_ref: Set[str] = enclosing_by_ref) -> Any:
            if not isinstance(node, ForStmt):
                return node
            call = _hoistable(node, pure, reads_mem, _by_ref)
            if call is None:
                return node
            sp = node.span
            tmp = fresh("pc")
            s0 = node.body.stmts[0]
            new_s0 = _replace_node(s0, call, IdentExpr(name=tmp, span=call.span))
            body = dataclasses.replace(node.body, stmts=(new_s0, *node.body.stmts[1:]))
            pre: List[Any] = []
            lo, hi = node.start, node.end
            if not isinstance(lo, LitExpr):
                lo_n = fresh("plo")
                pre.append(LetStmt(attrs=(), bind=IdentBind(mult=None, is_mut=False, name=lo_n, span=sp), type_expr=None, init=lo, span=sp))
                lo = IdentExpr(name=lo_n, span=sp)
            if not isinstance(hi, (LitExpr, IdentExpr)):
                hi_n = fresh("phi")
                pre.append(LetStmt(attrs=(), bind=IdentBind(mult=None, is_mut=False, name=hi_n, span=sp), type_expr=None, init=hi, span=sp))
                hi = IdentExpr(name=hi_n, span=sp)
            loop = dataclasses.replace(node, start=lo, end=hi, body=body)
            let_p = LetStmt(attrs=(), bind=IdentBind(mult=None, is_mut=False, name=tmp, span=sp), type_expr=None, init=call, span=sp)
            cond = BinExpr(op="<=" if node.inclusive else "<", left=lo, right=hi, span=sp)
            guarded = ExprStmt(
                expr=IfExpr(cond=cond, then_block=Block(stmts=(let_p, loop), tail_expr=None, span=sp, label=None), else_branch=None, span=sp),
                span=sp,
            )
            return ExprStmt(expr=Block(stmts=(*pre, guarded), tail_expr=None, span=sp, label=None), span=sp)

        out_items.append(map_node(it, fn))
    return tuple(out_items)
