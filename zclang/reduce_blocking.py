"""Overflow-checked reductions that vectorize (pure AST -> AST, before type checking).

ZC traps on signed overflow.  A per-element ``__builtin_*_overflow`` check makes a
reduction like ``s += a[i] * 3`` loop-carried and branchy, so GCC/Clang cannot vectorize
it (measured ~3x slower than unchecked C at ``-O3 -march=native``).

This pass rewrites the narrow, syntactically recognised pattern::

    for i in 0..n { s = s + E }        # or s += E, s -= E, s = s - E
    # E := arr[i] (i64 element) times optional int literal factors

into block-wise code that is *exactly* equivalent, including the trap location::

    __hi := n
    for __blk in 0..__hi / 1024 + 1 {            # bounded loop (AARA-friendly)
        __b := __blk * 1024
        __e := __hi
        if __hi - __b > 1024 { __e = __b + 1024 }
        __bad: i64 := (s +% 2^62) >> 63          # |s| < 2^62 ?
        __bs: i64 := 0
        for i in __b..__e {                      # vectorizable: only wrapping ops + OR
            __x := arr[i]
            __bad = __bad | ((__x +% 2^L) & -2^(L+1))   # -2^L <= x < 2^L ? (AND: no 64-bit sra in AVX2)
            __bs = __bs +% __x
        }
        if __bad != 0 { for i in __b..__e { s = s + E } }   # original checked code
        else { s = s +% __bs *% C }   # (or -%)
    }

Soundness: when ``__bad == 0`` every factor satisfies |x| <= 2^L with
|C| * 2^(L*k) <= 2^52, so every term |t| <= 2^52, every partial block sum |p| <= 2^62
(1024 = 2^10 terms) and |s| < 2^62, hence every intermediate value of the original
sequential loop, |s + p| < 2^63, is representable: the original code would not have
trapped and produces the same value.  Otherwise the block is re-executed with the
original checked statement starting from the same ``s``, so a trap happens at exactly the
same element.  The fast loop has no side effects besides locals.

Conservative typing: ``s`` and every array must have exactly one kind of declaration in
the enclosing function (``s: i64`` / ``0i64`` literal; ``const i64[]``/``i64[]``/``i64[N]``).
"""

from __future__ import annotations

import dataclasses
from typing import Any, Dict, List, Optional, Sequence, Set, Tuple

from zclang.ast import (
    AssignStmt,
    BinExpr,
    Block,
    ExprStmt,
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
    SliceType,
    TopItem,
)

BLOCK = 1024  # 2^10 terms per block
_TERM_BITS = 52  # |term| <= 2^52  ->  |block sum| <= 2^62


def _sig_of_type(t: Any) -> str:
    if isinstance(t, PrimType):
        return t.name
    if isinstance(t, (SliceType, FixedArrayType)) and isinstance(t.elem, PrimType):
        return f"arr:{t.elem.name}"
    return "?"


def _collect_decls(fn: FnDef) -> Dict[str, Set[str]]:
    from zclang.desugar import _walk

    sigs: Dict[str, Set[str]] = {}

    def add(name: str, sig: str) -> None:
        sigs.setdefault(name, set()).add(sig)

    for p in fn.params:
        add(p.name, _sig_of_type(p.type_expr))
    for node in _walk(fn.body):
        if isinstance(node, LetStmt) and isinstance(node.bind, IdentBind):
            if node.type_expr is not None:
                add(node.bind.name, _sig_of_type(node.type_expr))
            elif isinstance(node.init, LitExpr) and node.init.kind == "int" and node.init.suffix == "i64":
                add(node.bind.name, "i64")
            else:
                add(node.bind.name, "?")
        elif isinstance(node, LetStmt):
            add("\0destructure", "?")
        elif isinstance(node, Param):
            add(node.name, "?")
        elif isinstance(node, (ForStmt, ForEachStmt)):
            add(node.var, "?")
        elif dataclasses.is_dataclass(node) and "Pat" in type(node).__name__:
            nm = getattr(node, "name", None)
            if isinstance(nm, str):
                add(nm, "?")
    return sigs


def _int_lit(e: Any) -> Optional[int]:
    if isinstance(e, LitExpr) and e.kind == "int" and e.suffix in (None, "i64") and isinstance(e.value, int):
        return e.value
    return None


def _factors(e: Any, out: List[Any]) -> bool:
    if isinstance(e, BinExpr) and e.op == "*":
        return _factors(e.left, out) and _factors(e.right, out)
    out.append(e)
    return True


def _match(stmt: ForStmt, sigs: Dict[str, Set[str]]) -> Optional[Tuple[str, str, int, List[str]]]:
    if stmt.inclusive or stmt.label or stmt.attrs or stmt.invariants or stmt.decreases is not None:
        return None
    if _int_lit(stmt.start) != 0:
        return None
    body = stmt.body
    if body.tail_expr is not None or len(body.stmts) != 1 or not isinstance(body.stmts[0], AssignStmt):
        return None
    a = body.stmts[0]
    if not isinstance(a.target, IdentExpr):
        return None
    s = a.target.name
    if a.op in ("+", "-"):
        op, term = a.op, a.value
    elif a.op is None and isinstance(a.value, BinExpr) and a.value.op in ("+", "-"):
        if not (isinstance(a.value.left, IdentExpr) and a.value.left.name == s):
            return None
        op, term = a.value.op, a.value.right
    else:
        return None
    if sigs.get(s) != {"i64"}:
        return None
    facs: List[Any] = []
    _factors(term, facs)
    const = 1
    arrs: List[str] = []
    for f in facs:
        c = _int_lit(f)
        if c is not None:
            const *= c
            continue
        if (
            isinstance(f, IndexExpr)
            and isinstance(f.target, IdentExpr)
            and isinstance(f.index, IdentExpr)
            and f.index.name == stmt.var
            and f.target.name not in (s, stmt.var)
            and sigs.get(f.target.name) == {"arr:i64"}
        ):
            arrs.append(f.target.name)
            continue
        return None
    # Only `arr[i] * C` terms for now: products of several arrays need per-element 64-bit
    # multiplies, which are slower than the scalar checked loop without AVX-512/SVE.
    if len(arrs) != 1 or const == 0 or s == stmt.var or sigs.get(stmt.var) != {"?"}:
        return None
    k = len(arrs)
    L = (_TERM_BITS - abs(const).bit_length()) // k
    if L < 1:
        return None
    return s, op, const, arrs if L >= 1 else []


def _rewrite(stmt: ForStmt, s: str, op: str, const: int, arrs: List[str], fresh) -> ExprStmt:
    sp = stmt.span
    I = lambda n: IdentExpr(name=n, span=sp)  # noqa: E731
    lit = lambda v: LitExpr(kind="int", value=v, suffix=None, span=sp)  # noqa: E731
    B = lambda o, l, r: BinExpr(op=o, left=l, right=r, span=sp)  # noqa: E731
    i64 = lambda: PrimType(name="i64", span=sp)  # noqa: E731

    def let(name: str, init: Any, mut: bool = True) -> LetStmt:
        return LetStmt(attrs=(), bind=IdentBind(mult=None, is_mut=mut, name=name, span=sp), type_expr=i64(), init=init, span=sp)

    def tail(e: Any) -> Block:
        return Block(stmts=(), tail_expr=e, span=sp, label=None)

    def assign(name: str, val: Any) -> AssignStmt:
        return AssignStmt(target=I(name), value=val, span=sp, op=None)

    def blk(stmts: Sequence[Any]) -> Block:
        return Block(stmts=tuple(stmts), tail_expr=None, span=sp, label=None)

    def if_(cond: Any, then: Sequence[Any], els: Optional[Sequence[Any]] = None) -> ExprStmt:
        return ExprStmt(expr=IfExpr(cond=cond, then_block=blk(then), else_branch=blk(els) if els is not None else None, span=sp), span=sp)

    k = len(arrs)
    L = (_TERM_BITS - abs(const).bit_length()) // k
    b, hi, e, bad, bs = fresh("rb"), fresh("rhi"), fresh("re"), fresh("rbad"), fresh("rbs")
    xs = {name: fresh("rx") for name in dict.fromkeys(arrs)}
    inner: List[Any] = []
    for name, xv in xs.items():
        inner.append(let(xv, IndexExpr(target=I(name), index=I(stmt.var), span=sp)))
        inner.append(assign(bad, B("|", I(bad), B("&", B("+%", I(xv), lit(1 << L)), lit(-(1 << (L + 1)))))))
    # k == 1: accumulate the raw elements; the constant is applied once per block
    # (C * sum(x) == sum(C * x) exactly, |C| * 1024 * 2^L <= 2^62).  This keeps the hot
    # loop free of 64-bit vector multiplies, which SSE2/NEON lack.
    inner.append(assign(bs, B("+%", I(bs), I(xs[arrs[0]]))))
    blk_sum: Any = I(bs) if const == 1 else B("*%", I(bs), lit(const))
    fast_for = ForStmt(var=stmt.var, start=I(b), end=I(e), body=blk(inner), span=sp)
    slow_for = ForStmt(var=stmt.var, start=I(b), end=I(e), body=stmt.body, span=sp)
    blkv = fresh("rblk")
    wloop = ForStmt(
        var=blkv,
        start=lit(0),
        end=B("+", B("/", I(hi), lit(BLOCK)), lit(1)),
        body=blk(
            [
                let(b, B("*", I(blkv), lit(BLOCK)), mut=False),
                let(
                    e,
                    IfExpr(
                        cond=B(">", B("-", I(hi), I(b)), lit(BLOCK)),
                        then_block=tail(B("+", I(b), lit(BLOCK))),
                        else_branch=tail(I(hi)),
                        span=sp,
                    ),
                    mut=False,
                ),
                let(bad, B(">>", B("+%", I(s), lit(1 << 62)), lit(63))),
                let(bs, lit(0)),
                fast_for,
                if_(B("!=", I(bad), lit(0)), [slow_for], [assign(s, B(op + "%", I(s), blk_sum))]),
            ]
        ),
        span=sp,
    )
    return ExprStmt(expr=blk([let(hi, stmt.end, mut=False), wloop]), span=sp)


def block_checked_reductions(items: Sequence[TopItem], fresh) -> Tuple[TopItem, ...]:
    from zclang.desugar import map_node

    out: List[TopItem] = []
    for it in items:
        if not isinstance(it, FnDef) or it.is_comptime or it.generic_params:
            out.append(it)
            continue
        sigs = _collect_decls(it)

        def fn(node: Any) -> Any:
            if isinstance(node, ForStmt):
                m = _match(node, sigs)
                if m is not None:
                    return _rewrite(node, *m, fresh=fresh)
            return node

        out.append(map_node(it, fn))
    return tuple(out)
