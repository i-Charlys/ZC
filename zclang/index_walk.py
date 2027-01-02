"""Recursion that follows indices stored in a slice, as a tree kept in an array.

No argument decreases in `count(pool, pool[i64(n)].left)`, and nothing proves
that `pool` holds no cycle. The run can still be bounded exactly. Suppose that
the function

* writes nothing but its own integer and bool locals,
* calls only itself, functions like it, and builtins that read nothing new,
* passes every parameter but one, `p`, on unchanged, and
* has read `S[p]` before each call to itself, `S` a slice it never writes.

Then what a call does depends on `p` alone, and a call that recurses has `p` in
`0..S.len`. Two such calls with the same `p` inside one another would repeat for
ever. So a run that ends never nests more than `S.len` of them, and a run that
nests more never ends: trapping there refuses no terminating execution.
"""

from __future__ import annotations

from dataclasses import fields, is_dataclass
from typing import Any, Dict, List, Optional, Set, Tuple

from zclang.ast import (
    AssignStmt,
    BinExpr,
    Block,
    BreakStmt,
    CallExpr,
    CastExpr,
    ChainedCmpExpr,
    ContinueStmt,
    Expr,
    ExprStmt,
    FieldExpr,
    FnDef,
    ForStmt,
    IdentBind,
    IdentExpr,
    IfExpr,
    IndexExpr,
    LetStmt,
    LitExpr,
    LitPat,
    MatchArm,
    MatchExpr,
    ReturnStmt,
    SizeofExpr,
    StructLitExpr,
    TernaryExpr,
    TryExpr,
    TupleExpr,
    TupleIndexExpr,
    UnaryExpr,
    WhileStmt,
)
from zclang.typesys import BOOL_TY, FixedArrayTy, SliceTy, is_int_type

# Builtins whose result depends only on their arguments, and those that only write
# output. Anything else could read state that differs from one call to the next.
_ARGUMENTS_ONLY = frozenset({"len", "min", "max", "abs", "clamp", "assert", "print", "println"})
# The runtime's own output call behind `std/io`'s `print_i64`; it returns nothing.
_OUTPUT_EXTERNS = frozenset({"zc_std_print_i64"})

_PLAIN_NODES = (
    BinExpr,
    BreakStmt,
    CastExpr,
    ChainedCmpExpr,
    ContinueStmt,
    ExprStmt,
    FieldExpr,
    ForStmt,
    IdentExpr,
    IfExpr,
    IndexExpr,
    LitExpr,
    MatchArm,
    MatchExpr,
    ReturnStmt,
    SizeofExpr,
    StructLitExpr,
    TernaryExpr,
    TryExpr,
    TupleExpr,
    TupleIndexExpr,
    WhileStmt,
    UnaryExpr,
)


def _children(node: Any) -> List[Any]:
    if isinstance(node, (tuple, list)):
        return list(node)
    if not is_dataclass(node) or type(node).__name__ == "SourceSpan":
        return []
    return [getattr(node, f.name) for f in fields(node)]


def _is_builtin(name: str) -> bool:
    from zclang.typecheck import _EXPLICIT_CAST_BUILTINS

    return name in _ARGUMENTS_ONLY or name in _EXPLICIT_CAST_BUILTINS or name.startswith("print_")


class _Walk:
    def __init__(self, tc: Any, fn_defs: Dict[str, FnDef], pure: Dict[str, bool]) -> None:
        self.tc = tc
        self.fn_defs = fn_defs
        self.pure = pure  # functions already judged, or being judged

    def callee(self, call: CallExpr) -> Tuple[Optional[str], List[Expr]]:
        """The function a call names (None for anything else) and its arguments."""
        ct = self.tc.call_targets.get(id(call))
        args = list(call.args)
        if ct is None or ct.name not in self.tc.fns or ct.name not in self.fn_defs:
            return None, args
        if ct.kind not in ("fn", "method"):
            return None, args
        if len(self.tc.fns[ct.name].params) == len(args) + 1 and isinstance(call.callee, FieldExpr):
            args.insert(0, call.callee.target)  # `k.f()` is `f(k)`
        return ct.name, args

    def keeps_state(self, fdef: FnDef) -> bool:
        """True iff `fdef` writes nothing its caller or a later call can see and
        reads nothing but its arguments and what they point to."""
        name = fdef.name
        if name in self.pure:
            return self.pure[name]
        self.pure[name] = True  # assume it of a recursive call, as induction does
        self.pure[name] = self._judge(fdef)
        return self.pure[name]

    def _judge(self, fdef: FnDef) -> bool:
        finfo = self.tc.fns.get(fdef.name)
        if finfo is None or fdef.body is None or any(p.by_ref or p.is_mut for p in finfo.params):
            return False
        local_scalars: Set[str] = set()
        params = {p.name for p in finfo.params}

        def _ok(node: Any) -> bool:
            if isinstance(node, (tuple, list)):
                return all(_ok(c) for c in node)
            if node is None or isinstance(node, (str, int, float, bool)):
                return True
            if type(node).__name__ == "SourceSpan" or isinstance(node, LitPat):
                return True
            if isinstance(node, Block):
                return _ok(node.stmts) and _ok(node.tail_expr)
            if isinstance(node, CastExpr):  # the target type holds no expression
                return _ok(node.expr)
            if isinstance(node, SizeofExpr):
                return True
            if isinstance(node, StructLitExpr):
                return _ok(node.fields)
            if isinstance(node, LetStmt):
                if node.is_uninit or not isinstance(node.bind, IdentBind) or node.bind.name in params:
                    return False
                ty = self.tc.type_of(node.init) if node.init is not None else None
                if ty is not None and (is_int_type(ty) or ty == BOOL_TY):
                    local_scalars.add(node.bind.name)
                return _ok(node.init)
            if isinstance(node, AssignStmt):
                target = node.target
                return isinstance(target, IdentExpr) and target.name in local_scalars and _ok(node.value)
            if isinstance(node, CallExpr):
                target, args = self.callee(node)
                if target is not None:
                    return (target == fdef.name or self.keeps_state(self.fn_defs[target])) and _ok(args)
                ct = self.tc.call_targets.get(id(node))
                if ct is None:
                    return False
                if ct.kind == "extern":
                    return ct.name in _OUTPUT_EXTERNS and _ok(args)
                if ct.kind in ("ctor", "struct_ctor", "option_some", "result_ok", "result_err"):
                    return _ok(args)
                if not _is_builtin(ct.name):
                    return False
                if isinstance(node.callee, FieldExpr):
                    args.insert(0, node.callee.target)
                return _ok(args)
            if isinstance(node, UnaryExpr) and node.op in ("&", "&mut"):
                return False
            if isinstance(node, (IfExpr, WhileStmt)) and node.cond_inits:
                return False
            if type(node).__name__.endswith("Pat"):
                return True
            if not isinstance(node, _PLAIN_NODES):
                return False
            return all(_ok(c) for c in _children(node))

        return _ok(fdef.body)

    # -- reads of `S[p]` ---------------------------------------------------

    def _index_of(self, e: Expr, p: str, p_bits: int) -> bool:
        """`e` is `p`, or a cast of `p` that keeps all its bits."""
        while True:
            if isinstance(e, CastExpr):
                inner = e.expr
            elif isinstance(e, CallExpr) and isinstance(e.callee, IdentExpr) and len(e.args) == 1:
                ct = self.tc.call_targets.get(id(e))
                if ct is None or ct.kind != "builtin" or e.callee.name not in ("i64", "u64", "i32", "u32"):
                    return False
                inner = e.args[0]
            else:
                break
            ty = self.tc.type_of(e)
            if ty is None or not is_int_type(ty) or _bits(ty) < p_bits:
                return False
            e = inner
        return isinstance(e, IdentExpr) and e.name == p

    def reads(self, e: Any, p: str, p_bits: int, slices: Set[str]) -> Set[str]:
        """The slices `S` whose `S[p]` is read every time `e` is evaluated."""
        if isinstance(e, IndexExpr):
            out = self.reads(e.target, p, p_bits, slices) | self.reads(e.index, p, p_bits, slices)
            if isinstance(e.target, IdentExpr) and e.target.name in slices and self._index_of(e.index, p, p_bits):
                out.add(e.target.name)
            return out
        if isinstance(e, (IfExpr, TernaryExpr)):
            return self.reads(e.cond, p, p_bits, slices)
        if isinstance(e, MatchExpr):
            return self.reads(e.scrutinee, p, p_bits, slices)
        if isinstance(e, BinExpr) and e.op in ("and", "or", "&&", "||"):
            return self.reads(e.left, p, p_bits, slices)
        if isinstance(e, ChainedCmpExpr):
            return self.reads(e.operands[:2], p, p_bits, slices)
        if isinstance(e, Block):
            return set()
        out: Set[str] = set()
        for c in _children(e):
            out |= self.reads(c, p, p_bits, slices)
        return out


def _bits(ty: Any) -> int:
    name = getattr(ty, "name", "")
    digits = name[1:]
    return int(digits) if digits.isdigit() else 64


def find_index_walk(tc: Any, fn_defs: Dict[str, FnDef], fdef: FnDef) -> Tuple[str, ...]:
    """The slices that bound the recursion of `fdef` as described above, or ()."""
    finfo = tc.fns.get(fdef.name)
    if finfo is None or fdef.body is None or any(a.name in ("memo", "memo_ring") for a in fdef.attrs):
        return ()
    walk = _Walk(tc, fn_defs, {})
    if not walk.keeps_state(fdef):
        return ()
    names = [p.name for p in finfo.params]
    slices = {p.name for p in finfo.params if isinstance(p.ty, (SliceTy, FixedArrayTy))}

    # A name bound again would make "passed on unchanged" and `S[p]` mean something else.
    bound: Set[str] = set()
    calls: List[CallExpr] = []

    def _scan(node: Any) -> None:
        if isinstance(node, LetStmt) and isinstance(node.bind, IdentBind):
            bound.add(node.bind.name)
        elif isinstance(node, ForStmt):
            bound.add(node.var)
        elif type(node).__name__ == "IdentPat":
            bound.add(getattr(node, "name", ""))
        elif isinstance(node, CallExpr):
            target, _ = walk.callee(node)
            if target == fdef.name:
                calls.append(node)
            elif target is not None and _reaches(target, fdef.name, set()):
                raise _Mutual()
        for c in _children(node):
            _scan(c)

    def _reaches(start: str, goal: str, seen: Set[str]) -> bool:
        if start == goal:
            return True
        if start in seen:
            return False
        seen.add(start)
        stack: List[Any] = [fn_defs[start].body]
        while stack:
            node = stack.pop()
            if isinstance(node, CallExpr):
                target, _ = walk.callee(node)
                if target is not None and _reaches(target, goal, seen):
                    return True
            stack.extend(_children(node))
        return False

    try:
        _scan(fdef.body)
    except _Mutual:
        return ()
    if not calls or bound & set(names):
        return ()

    varying: Set[int] = set()
    for call in calls:
        _, args = walk.callee(call)
        if len(args) != len(names):
            return ()
        differ = {
            i for i, (a, n) in enumerate(zip(args, names)) if not (isinstance(a, IdentExpr) and a.name == n)
        }
        if not differ:
            return ()  # a call with the very same arguments never ends
        varying |= differ
    if len(varying) != 1:
        return ()
    pos = varying.pop()
    p = names[pos]
    p_ty = finfo.params[pos].ty
    if not is_int_type(p_ty):
        return ()
    p_bits = _bits(p_ty)
    slices.discard(p)

    used: Set[str] = set()
    unread: List[CallExpr] = []

    def _flow(node: Any, have: Set[str]) -> None:
        """Walk `node` with the slices already read on every path to it."""
        if isinstance(node, Block):
            now = set(have)
            names_read = _names_used(node)
            for st in node.stmts:
                _flow(st, now)
                if isinstance(st, LetStmt) and isinstance(st.bind, IdentBind) and st.bind.name in names_read:
                    now |= walk.reads(st.init, p, p_bits, slices)
                elif isinstance(st, ExprStmt) and isinstance(st.expr, IfExpr):
                    now |= walk.reads(st.expr.cond, p, p_bits, slices)
            _flow(node.tail_expr, now)
            return
        if isinstance(node, IfExpr):
            _flow(node.cond, have)
            inner = have | walk.reads(node.cond, p, p_bits, slices)
            _flow(node.then_block, inner)
            _flow(node.else_branch, inner)
            return
        if isinstance(node, MatchExpr):
            _flow(node.scrutinee, have)
            inner = have | walk.reads(node.scrutinee, p, p_bits, slices)
            for arm in node.arms:
                _flow(arm.body, inner)
            return
        if isinstance(node, CallExpr) and walk.callee(node)[0] == fdef.name:
            _, args = walk.callee(node)
            got = set(have)
            for a in args:
                got |= walk.reads(a, p, p_bits, slices)
            if got:
                used.update(got)
            else:
                unread.append(node)
        for c in _children(node):
            _flow(c, have)

    _flow(fdef.body, set())
    if unread:
        return ()
    return tuple(n for n in names if n in used)


class _Mutual(Exception):
    pass


def _names_used(block: Block) -> Set[str]:
    out: Set[str] = set()
    stack: List[Any] = [block]
    while stack:
        node = stack.pop()
        if isinstance(node, IdentExpr):
            out.add(node.name)
        stack.extend(_children(node))
    return out
