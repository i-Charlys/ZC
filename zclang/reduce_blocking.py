"""Overflow-checked reductions that vectorize (pure AST -> AST, before type checking).

ZC traps on signed overflow.  A per-element ``__builtin_*_overflow`` check makes a
reduction like ``s += a[i] * 3`` or ``s += (a[i] as i64) * (b[i] as i64)`` loop-carried
and branchy, so GCC/Clang cannot vectorize it (measured 2x-3x slower than unchecked C at
``-O3 -march=native``).

This pass rewrites the narrow, syntactically recognised pattern::

    for i in 0..n { s = s + E }        # or s += E, s -= E, s = s - E
    # E := 1 or 2 array elements (i64 or widened i8..u32 `as i64`) times optional int literals

into block-wise code that is *exactly* equivalent, including the trap location::

    __hi := n
    for __blk in 0..__hi / 1024 + 1 {            # bounded loop (AARA-friendly)
        __b := __blk * 1024
        __e := __hi
        if __hi - __b > 1024 { __e = __b + 1024 }
        __bad: i64 := (s +% 2^62) >> 63          # |s| < 2^62 ?
        __bs: i64 := 0
        for i in __b..__e {                      # vectorizable: only wrapping ops + OR
            __x := ...
            __bad = __bad | ((__x +% 2^L) & -2^(L+1))   # omitted if element type already fits
            __bs = __bs +% ...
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
the enclosing function (``s: i64`` / ``0i64`` literal; ``const T[]``/``T[]``/``T[N]``).
"""

from __future__ import annotations

import dataclasses
from typing import Any, Dict, List, Optional, Sequence, Set, Tuple

from zclang.ast import (
    AssignStmt,
    BinExpr,
    Block,
    CastExpr,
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

# Max magnitude bits (such that |val| <= 2^bits) for integer element types.
_ELEM_BITS: Dict[str, int] = {
    "i8": 7,
    "u8": 8,
    "i16": 15,
    "u16": 16,
    "i32": 31,
    "u32": 32,
    "i64": 63,
}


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


def _match_arr_elem(
    f: Any, iv_name: str, acc_name: str, sigs: Dict[str, Set[str]]
) -> Optional[Tuple[str, str]]:
    if isinstance(f, CastExpr):
        if not (isinstance(f.target_type, PrimType) and f.target_type.name == "i64"):
            return None
        inner = f.expr
        want_cast = True
    else:
        inner = f
        want_cast = False
    if not (
        isinstance(inner, IndexExpr)
        and isinstance(inner.target, IdentExpr)
        and isinstance(inner.index, IdentExpr)
        and inner.index.name == iv_name
        and inner.target.name not in (acc_name, iv_name)
    ):
        return None
    ds = sigs.get(inner.target.name)
    if not ds or len(ds) != 1:
        return None
    sig = next(iter(ds))
    if not sig.startswith("arr:"):
        return None
    et = sig[4:]
    if et not in _ELEM_BITS:
        return None
    if not want_cast and et != "i64":
        return None
    return inner.target.name, et


def _match(
    stmt: ForStmt, sigs: Dict[str, Set[str]]
) -> Optional[Tuple[str, str, int, List[Tuple[str, str]]]]:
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
    arrs: List[Tuple[str, str]] = []
    for f in facs:
        c = _int_lit(f)
        if c is not None:
            const *= c
            continue
        ae = _match_arr_elem(f, stmt.var, s, sigs)
        if ae is not None:
            arrs.append(ae)
            continue
        return None
    if len(arrs) not in (1, 2) or const == 0 or s == stmt.var or sigs.get(stmt.var) != {"?"}:
        return None
    k = len(arrs)
    L = (_TERM_BITS - abs(const).bit_length()) // k
    if L < 1:
        return None
    return s, op, const, arrs


def _rewrite(
    stmt: ForStmt, s: str, op: str, const: int, arrs: List[Tuple[str, str]], fresh
) -> ExprStmt:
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
    # Deduplicate same-array loads (e.g. a[i] * a[i]).
    unique_arrs: Dict[str, Tuple[str, str]] = {}
    for name, et in arrs:
        if name not in unique_arrs:
            unique_arrs[name] = (fresh("rx"), et)

    has_bad32 = any(et in ("i32", "u32") and _ELEM_BITS[et] >= L for _, (_, et) in unique_arrs.items())
    bad32 = fresh("rbad32") if has_bad32 else ""
    i32 = lambda: PrimType(name="i32", span=sp)  # noqa: E731
    u32 = lambda: PrimType(name="u32", span=sp)  # noqa: E731

    inner: List[Any] = []
    for name, (xv, et) in unique_arrs.items():
        idx_e: Any = IndexExpr(target=I(name), index=I(stmt.var), span=sp)
        if et in ("i32", "u32"):
            ty_w = PrimType(name=et, span=sp)
            inner.append(
                LetStmt(attrs=(), bind=IdentBind(mult=None, is_mut=True, name=xv, span=sp), type_expr=ty_w, init=idx_e, span=sp)
            )
            if _ELEM_BITS[et] >= L:
                if et == "i32":
                    chk32 = B("&", B("+%", I(xv), LitExpr(kind="int", value=1 << L, suffix="i32", span=sp)), LitExpr(kind="int", value=-(1 << (L + 1)), suffix="i32", span=sp))
                    chk32 = CastExpr(expr=chk32, target_type=u32(), span=sp)
                else:
                    chk32 = B("&", I(xv), LitExpr(kind="int", value=((1 << 32) - (1 << L)), suffix="u32", span=sp))
                inner.append(assign(bad32, B("|", I(bad32), chk32)))
        else:
            if et != "i64":
                idx_e = CastExpr(expr=idx_e, target_type=i64(), span=sp)
            inner.append(let(xv, idx_e))
            # Skip per-element range check when the element type's full range already fits in [-2^L, 2^L).
            if _ELEM_BITS[et] >= L:
                inner.append(assign(bad, B("|", I(bad), B("&", B("+%", I(xv), lit(1 << L)), lit(-(1 << (L + 1)))))))

    def as_i64(xv: str, et: str) -> Any:
        return I(xv) if et == "i64" else CastExpr(expr=I(xv), target_type=i64(), span=sp)

    if k == 1:
        term_acc: Any = as_i64(unique_arrs[arrs[0][0]][0], arrs[0][1])
    else:
        n0, et0 = arrs[0]
        n1, et1 = arrs[1]
        x0 = as_i64(unique_arrs[n0][0], et0)
        x1 = as_i64(unique_arrs[n1][0], et1)
        # Signed `*` when both <= 32-bit lets GCC emit vpmuldq (codegen elides overflow check!).
        mul_op = "*" if (_ELEM_BITS[et0] <= 32 and _ELEM_BITS[et1] <= 32 and et0 != "u32" and et1 != "u32") else "*%"
        term_acc = B(mul_op, x0, x1)
    inner.append(assign(bs, B("+%", I(bs), term_acc)))
    blk_sum: Any = I(bs) if const == 1 else B("*%", I(bs), lit(const))
    fast_for = ForStmt(var=stmt.var, start=I(b), end=I(e), body=blk(inner), span=sp)
    slow_for = ForStmt(var=stmt.var, start=I(b), end=I(e), body=stmt.body, span=sp)
    blkv = fresh("rblk")
    blk_stmts: List[Any] = [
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
    ]
    if has_bad32:
        blk_stmts.append(
            LetStmt(
                attrs=(),
                bind=IdentBind(mult=None, is_mut=True, name=bad32, span=sp),
                type_expr=u32(),
                init=LitExpr(kind="int", value=0, suffix="u32", span=sp),
                span=sp,
            )
        )
    blk_stmts.append(let(bs, lit(0)))
    blk_stmts.append(fast_for)
    bad_cond: Any = B("!=", I(bad), lit(0))
    if has_bad32:
        bad_cond = B("||", bad_cond, B("!=", I(bad32), LitExpr(kind="int", value=0, suffix="u32", span=sp)))
    blk_stmts.append(if_(bad_cond, [slow_for], [assign(s, B(op + "%", I(s), blk_sum))]))
    wloop = ForStmt(
        var=blkv,
        start=lit(0),
        end=B("+", B("/", I(hi), lit(BLOCK)), lit(1)),
        body=blk(blk_stmts),
        span=sp,
    )
    return ExprStmt(expr=blk([let(hi, stmt.end, mut=False), wloop]), span=sp)


def _match_map(
    stmt: ForStmt, sigs: Dict[str, Set[str]]
) -> Optional[Tuple[str, str, Tuple[str, Any], Tuple[str, Any], int]]:
    """Match `for i in 0..n { out[i] = a[i] + b[i] }` (or `-`, `* C`, `+=`)."""
    if stmt.inclusive or stmt.label or stmt.attrs or stmt.invariants or stmt.decreases is not None:
        return None
    if _int_lit(stmt.start) != 0:
        return None
    body = stmt.body
    if body.tail_expr is not None or len(body.stmts) != 1 or not isinstance(body.stmts[0], AssignStmt):
        return None
    a = body.stmts[0]
    if not (
        isinstance(a.target, IndexExpr)
        and isinstance(a.target.target, IdentExpr)
        and isinstance(a.target.index, IdentExpr)
        and a.target.index.name == stmt.var
    ):
        return None
    out_name = a.target.target.name
    if out_name == stmt.var or sigs.get(out_name) != {"arr:i64"} or sigs.get(stmt.var) != {"?"}:
        return None
    if a.op in ("+", "-"):
        rhs_expr: Any = BinExpr(op=a.op, left=a.target, right=a.value, span=a.span)
    elif a.op is None:
        rhs_expr = a.value
    else:
        return None
    if not (isinstance(rhs_expr, BinExpr) and rhs_expr.op in ("+", "-", "*")):
        return None

    def _arr_or_lit(e: Any) -> Optional[Tuple[str, Any]]:
        c = _int_lit(e)
        if c is not None:
            return ("lit", c)
        if (
            isinstance(e, IndexExpr)
            and isinstance(e.target, IdentExpr)
            and isinstance(e.index, IdentExpr)
            and e.index.name == stmt.var
            and e.target.name != stmt.var
            and sigs.get(e.target.name) == {"arr:i64"}
        ):
            return ("arr", e.target.name)
        return None

    la = _arr_or_lit(rhs_expr.left)
    ra = _arr_or_lit(rhs_expr.right)
    if la is None or ra is None:
        return None
    if la[0] != "arr" and ra[0] != "arr":
        return None
    if rhs_expr.op in ("+", "-"):
        if la[0] == "lit" and abs(la[1]) >= (1 << 62):
            return None
        if ra[0] == "lit" and abs(ra[1]) >= (1 << 62):
            return None
        L = 62
    else:
        if la[0] == "arr" and ra[0] == "arr":
            return None
        c = la[1] if la[0] == "lit" else ra[1]
        if c == 0:
            return None
        L = 62 - abs(c).bit_length()
        if L < 1:
            return None
    return out_name, rhs_expr.op, la, ra, L


def _rewrite_map(
    stmt: ForStmt,
    out_name: str,
    op: str,
    la: Tuple[str, Any],
    ra: Tuple[str, Any],
    L: int,
    fresh,
) -> ExprStmt:
    sp = stmt.span
    I = lambda n: IdentExpr(name=n, span=sp)  # noqa: E731
    lit = lambda v: LitExpr(kind="int", value=v, suffix=None, span=sp)  # noqa: E731
    B = lambda o, l, r: BinExpr(op=o, left=l, right=r, span=sp)  # noqa: E731
    i64 = lambda: PrimType(name="i64", span=sp)  # noqa: E731

    def let(name: str, init: Any, mut: bool = True) -> LetStmt:
        return LetStmt(attrs=(), bind=IdentBind(mult=None, is_mut=mut, name=name, span=sp), type_expr=i64(), init=init, span=sp)

    def tail(e: Any) -> Block:
        return Block(stmts=(), tail_expr=e, span=sp, label=None)

    def assign(target: Any, val: Any) -> AssignStmt:
        return AssignStmt(target=target, value=val, span=sp, op=None)

    def blk(stmts: Sequence[Any]) -> Block:
        return Block(stmts=tuple(stmts), tail_expr=None, span=sp, label=None)

    def if_(cond: Any, then: Sequence[Any], els: Sequence[Any]) -> ExprStmt:
        return ExprStmt(expr=IfExpr(cond=cond, then_block=blk(then), else_branch=blk(els), span=sp), span=sp)

    b, hi, e, bad = fresh("rb"), fresh("rhi"), fresh("re"), fresh("rbad")
    arr_names = list(dict.fromkeys(x[1] for x in (la, ra) if x[0] == "arr"))
    chk_stmts: List[Any] = []
    for an in arr_names:
        xv = fresh("rx")
        chk_stmts.append(let(xv, IndexExpr(target=I(an), index=I(stmt.var), span=sp), mut=False))
        chk_stmts.append(assign(I(bad), B("|", I(bad), B("&", B("+%", I(xv), lit(1 << L)), lit(-(1 << (L + 1)))))))
    chk_for = ForStmt(var=stmt.var, start=I(b), end=I(e), body=blk(chk_stmts), span=sp)

    def _op_expr(t: Tuple[str, Any]) -> Any:
        return IndexExpr(target=I(t[1]), index=I(stmt.var), span=sp) if t[0] == "arr" else lit(t[1])

    fast_write = ForStmt(
        var=stmt.var,
        start=I(b),
        end=I(e),
        body=blk([assign(IndexExpr(target=I(out_name), index=I(stmt.var), span=sp), B(op + "%", _op_expr(la), _op_expr(ra)))]),
        span=sp,
    )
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
                let(bad, lit(0)),
                chk_for,
                if_(B("!=", I(bad), lit(0)), [slow_for], [fast_write]),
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
                mm = _match_map(node, sigs)
                if mm is not None:
                    return _rewrite_map(node, *mm, fresh=fresh)
            return node

        out.append(map_node(it, fn))
    return tuple(out)
