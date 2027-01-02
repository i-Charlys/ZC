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

A recursion that also changes the slice, as inserting into a tree does, is
bounded the same way by `find_stored_walk`: see there.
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
            elif target is not None and _reaches(walk, fn_defs, target, fdef.name, set()):
                raise _Mutual()
        for c in _children(node):
            _scan(c)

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


def find_stored_walk(tc: Any, fn_defs: Dict[str, FnDef], fdef: FnDef) -> Tuple[str, ...]:
    """The slices that limit a self-recursion which follows indices stored in
    them, such as inserting into or removing from a tree kept in an array:

    * every call to itself passes at least one value read from a slice `S`
      (`S[t].left`, or a variable bound to it and never assigned),
    * `S` is a parameter, passed on unchanged, and so is every argument that is
      not read from a slice (`key`, `&out`),
    * no condition reads a parameter the function assigns, and
    * a function that writes into a slice stores back what a call to itself
      returned (`S[t].left = insert(S, S[t].left, n)`).

    Nothing shows that the stored indices form a tree, and the function may change
    them, so this is a limit checked at run time and not a proof: the run stops
    with a message when the calls nest more than `S.len` deep, which a well
    formed tree never does. Either way the run ends.
    """
    finfo = tc.fns.get(fdef.name)
    if finfo is None or fdef.body is None or any(a.name in ("memo", "memo_ring") for a in fdef.attrs):
        return ()
    walk = _Walk(tc, fn_defs, {})
    names = [p.name for p in finfo.params]
    slices = {p.name for p in finfo.params if isinstance(p.ty, (SliceTy, FixedArrayTy))}
    lets: Dict[str, Optional[Expr]] = {}  # None once bound twice or assigned
    calls: List[CallExpr] = []
    assigned: Set[str] = set()
    tested: Set[str] = set()
    written: List[Expr] = []  # values stored into a slice
    returned: List[Tuple[str, Expr]] = []  # every `name := value`
    stack: List[Any] = [fdef.body]
    while stack:
        node = stack.pop()
        if isinstance(node, LetStmt) and isinstance(node.bind, IdentBind):
            name = node.bind.name
            lets[name] = None if name in lets or name in names else node.init
            returned.append((name, node.init))
        elif isinstance(node, AssignStmt):
            root = node.target
            while isinstance(root, (IndexExpr, FieldExpr)):
                root = root.target
            if isinstance(node.target, IdentExpr):
                lets[node.target.name] = None
                assigned.add(node.target.name)
            elif isinstance(root, IdentExpr) and root.name in slices:
                written.append(node.value)
        elif isinstance(node, (IfExpr, TernaryExpr, WhileStmt)):
            tested |= _names_used(node.cond)
        elif isinstance(node, MatchExpr):
            tested |= _names_used(node.scrutinee)
        if isinstance(node, ForStmt):
            lets[node.var] = None
        elif isinstance(node, CallExpr):
            target, _ = walk.callee(node)
            if target == fdef.name:
                calls.append(node)
            elif target is not None and _reaches(walk, fn_defs, target, fdef.name, set()):
                return ()
        stack.extend(_children(node))
    if tested & assigned & set(names):
        return ()

    def _from_self(e: Any) -> bool:
        while isinstance(e, (CastExpr, FieldExpr, TupleIndexExpr)):
            e = e.expr if isinstance(e, CastExpr) else e.target
        if isinstance(e, IdentExpr):  # any branch may bind the name
            return any(name == e.name and _is_self(value) for name, value in returned)
        return _is_self(e)

    def _is_self(e: Any) -> bool:
        return isinstance(e, CallExpr) and walk.callee(e)[0] == fdef.name

    if written and not any(_from_self(v) for v in written):
        return ()

    def _stored_in(e: Optional[Expr]) -> Optional[str]:
        """The slice parameter whose element `e` is, or None."""
        while isinstance(e, (CastExpr, FieldExpr, TupleIndexExpr)):
            e = e.expr if isinstance(e, CastExpr) else e.target
        if isinstance(e, IdentExpr):
            bound_to = lets.get(e.name)
            lets[e.name] = None  # a binding that names itself ends here
            found = _stored_in(bound_to)
            lets[e.name] = bound_to
            return found
        if isinstance(e, IndexExpr):
            root = e.target
            while isinstance(root, (IndexExpr, FieldExpr)):
                root = root.target
            if isinstance(root, IdentExpr) and root.name in slices:
                return root.name
        return None

    used: Set[str] = set()
    for call in calls:
        _, args = walk.callee(call)
        if len(args) != len(names):
            return ()
        kept = {n for a, n in zip(args, names) if isinstance(a, IdentExpr) and a.name == n}
        found = [_stored_in(a) for a in args]
        for a, n, src in zip(args, names, found):
            same = a.operand if isinstance(a, UnaryExpr) and a.op in ("&", "&mut") else a
            if src is None and not (isinstance(same, IdentExpr) and same.name == n):
                return ()  # a growing depth or budget could make coming back correct
        read = {src for src, p in zip(found, finfo.params) if is_int_type(p.ty)} & kept
        if not read:
            return ()
        used.add(min(read))
    return tuple(n for n in names if n in used)


def stored_walk_loop(tc: Any, stmt: WhileStmt) -> Optional[str]:
    """The slice whose stored indices `while` follows, or None:

        while t >= 0 { .. t = if key < S[t].key { S[t].left } else { S[t].right } }

    A statement of the body, reached on every turn, sets the one variable of the
    condition that the loop changes to a value read from `S`, and `S` is not
    assigned in the loop. As
    for a recursion, the generated code stops after `S.len` turns.
    """
    inside: List[Any] = [stmt.body]
    assigned: Set[str] = set()
    while inside:
        node = inside.pop()
        if isinstance(node, AssignStmt) and isinstance(node.target, IdentExpr):
            assigned.add(node.target.name)
        elif isinstance(node, LetStmt) and isinstance(node.bind, IdentBind):
            assigned.add(node.bind.name)
        inside.extend(_children(node))
    tested: Set[str] = set()
    inside = [stmt.cond]
    while inside:
        node = inside.pop()
        if isinstance(node, IdentExpr):
            tested.add(node.name)
        inside.extend(_children(node))

    def _leaves(e: Any) -> List[Any]:
        if isinstance(e, Block):
            return _leaves(e.tail_expr) if e.tail_expr is not None else [None]
        if isinstance(e, IfExpr):
            return _leaves(e.then_block) + _leaves(e.else_branch)
        if isinstance(e, TernaryExpr):
            return _leaves(e.then_expr) + _leaves(e.else_expr)
        if isinstance(e, MatchExpr):
            return [leaf for arm in e.arms for leaf in _leaves(arm.body)]
        return [e]

    def _source(e: Any) -> Optional[str]:
        while isinstance(e, (CastExpr, FieldExpr, TupleIndexExpr)):
            e = e.expr if isinstance(e, CastExpr) else e.target
        if not isinstance(e, IndexExpr):
            return None
        root = e.target
        while isinstance(root, (IndexExpr, FieldExpr)):
            root = root.target
        if not isinstance(root, IdentExpr) or root.name in assigned:
            return None
        return root.name if isinstance(tc.type_of(root), (SliceTy, FixedArrayTy)) else None

    for st in stmt.body.stmts:
        if isinstance(st, ContinueStmt) or any(isinstance(n, ContinueStmt) for n in _all(st)):
            return None  # a turn could skip the step
        if isinstance(st, AssignStmt) and st.op is None and isinstance(st.target, IdentExpr):
            # Another tested counter could make coming back to an index correct.
            if tested & assigned == {st.target.name}:
                found = {_source(leaf) for leaf in _leaves(st.value)}
                if len(found) == 1 and None not in found:
                    return found.pop()
    return None


def _all(node: Any) -> List[Any]:
    out, stack = [], [node]
    while stack:
        n = stack.pop()
        out.append(n)
        stack.extend(_children(n))
    return out


def _reaches(walk: "_Walk", fn_defs: Dict[str, FnDef], start: str, goal: str, seen: Set[str]) -> bool:
    """Whether `start` can call `goal`, directly or through others."""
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
            if target is not None and _reaches(walk, fn_defs, target, goal, seen):
                return True
        stack.extend(_children(node))
    return False


class _Mutual(Exception):
    pass


def _names_used(root: Any) -> Set[str]:
    out: Set[str] = set()
    stack: List[Any] = [root]
    while stack:
        node = stack.pop()
        if isinstance(node, IdentExpr):
            out.add(node.name)
        stack.extend(_children(node))
    return out
