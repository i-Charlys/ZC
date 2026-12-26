"""Automatic L1-cache 2D loop tiling (pure AST -> AST, before type checking).

Naive C (``gcc -O3 -march=native``) and Rust (``rustc -C opt-level=3``) do not
tile 2D transposed accesses such as::

    for y in 0..h {
        for x in 0..w {
            dst[x * h + y] = src[y * w + x]
        }
    }

At 2048x2048 (32 MiB), every column write ``dst[x * h + y]`` misses L1/TLB.
Tiling into ``32 x 32`` blocks (bounded ``for`` loops, AARA-friendly) keeps the
working set inside L1d cache and cuts L1/TLB misses by ~32x while preserving
exact bounds/overflow trap behavior.
"""

from __future__ import annotations

from typing import Any, List, Optional, Sequence, Set, Tuple

from zclang.ast import (
    AssignStmt,
    BinExpr,
    Block,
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
    PrimType,
    TopItem,
)

TILE = 32


def _int_lit(e: Any) -> Optional[int]:
    if isinstance(e, LitExpr) and e.kind == "int" and e.suffix in (None, "i64") and isinstance(e.value, int):
        return e.value
    return None


def _mentions_var(e: Any, name: str) -> bool:
    from zclang.desugar import _walk

    for n in _walk(e):
        if isinstance(n, IdentExpr) and n.name == name:
            return True
    return False


def _is_pure_index_expr(e: Any) -> bool:
    if isinstance(e, (IdentExpr, LitExpr)):
        return True
    if isinstance(e, FieldExpr):
        return _is_pure_index_expr(e.target)
    if isinstance(e, BinExpr) and e.op in ("+", "-", "*"):
        return _is_pure_index_expr(e.left) and _is_pure_index_expr(e.right)
    return False


def _same_pure_expr(a: Any, b: Any) -> bool:
    if type(a) is not type(b):
        return False
    if isinstance(a, IdentExpr):
        return a.name == b.name
    if isinstance(a, LitExpr):
        return a.kind == b.kind and a.value == b.value and a.suffix == b.suffix
    if isinstance(a, FieldExpr):
        return a.field == b.field and _same_pure_expr(a.target, b.target)
    if isinstance(a, BinExpr):
        return a.op == b.op and _same_pure_expr(a.left, b.left) and _same_pure_expr(a.right, b.right)
    return False


def _expr_ge_bound(stride: Any, bound: Any) -> bool:
    if _same_pure_expr(stride, bound):
        return True
    s_lit = _int_lit(stride)
    b_lit = _int_lit(bound)
    if s_lit is not None and b_lit is not None and b_lit >= 0 and s_lit >= b_lit:
        return True
    return False


def _match_2d_bijection(
    idx_expr: Any, y_var: str, x_var: str, outer_end: Any, inner_end: Any
) -> Optional[str]:
    """Verify `idx_expr` is an injective 2D affine bijection `x * stride + y` (stride >= outer_end)
    or `y * stride + x` (stride >= inner_end), rejecting non-injective indices like `x + y`."""
    if not (isinstance(idx_expr, BinExpr) and idx_expr.op == "+"):
        return None
    for a, b in ((idx_expr.left, idx_expr.right), (idx_expr.right, idx_expr.left)):
        if isinstance(a, IdentExpr) and isinstance(b, BinExpr) and b.op == "*":
            for m1, m2 in ((b.left, b.right), (b.right, b.left)):
                if not isinstance(m1, IdentExpr):
                    continue
                stride = m2
                if not _is_pure_index_expr(stride):
                    continue
                if _mentions_var(stride, y_var) or _mentions_var(stride, x_var):
                    continue
                if a.name == y_var and m1.name == x_var and _expr_ge_bound(stride, outer_end):
                    return "col_major"
                if a.name == x_var and m1.name == y_var and _expr_ge_bound(stride, inner_end):
                    return "row_major"
    return None


def _match_2d_transpose(
    outer: ForStmt, sigs: dict
) -> Optional[Tuple[ForStmt, str, str]]:
    if outer.inclusive or outer.label or outer.attrs or outer.invariants or outer.decreases is not None:
        return None
    if _int_lit(outer.start) != 0:
        return None
    if outer.body.tail_expr is not None or len(outer.body.stmts) != 1:
        return None
    inner = outer.body.stmts[0]
    if not isinstance(inner, ForStmt):
        return None
    if inner.inclusive or inner.label or inner.attrs or inner.invariants or inner.decreases is not None:
        return None
    if _int_lit(inner.start) != 0:
        return None
    if inner.body.tail_expr is not None or len(inner.body.stmts) != 1:
        return None
    st = inner.body.stmts[0]
    if not isinstance(st, AssignStmt) or st.op is not None:
        return None
    if not (isinstance(st.target, IndexExpr) and isinstance(st.target.target, IdentExpr)):
        return None
    if not (isinstance(st.value, IndexExpr) and isinstance(st.value.target, IdentExpr)):
        return None
    dst_name = st.target.target.name
    src_name = st.value.target.name
    if dst_name == src_name:
        return None
    y_var, x_var = outer.var, inner.var
    if y_var == x_var or dst_name in (y_var, x_var) or src_name in (y_var, x_var):
        return None
    if sigs.get(y_var) != {"?"} or sigs.get(x_var) != {"?"}:
        return None
    if _mentions_var(outer.end, y_var) or _mentions_var(outer.end, x_var):
        return None
    if _mentions_var(inner.end, y_var) or _mentions_var(inner.end, x_var):
        return None
    # LHS must be a strict 2D bijection (e.g. `x * h + y` with stride >= h) and RHS index pure.
    if _match_2d_bijection(st.target.index, y_var, x_var, outer.end, inner.end) is None:
        return None
    if not _is_pure_index_expr(st.value.index):
        return None
    # Require the inner loop variable `x` to appear in a multiplication on the LHS
    # (strided column access in the inner loop) or on the RHS (column read in inner loop).
    def _has_mul_of(e: Any, v: str) -> bool:
        from zclang.desugar import _walk

        for n in _walk(e):
            if isinstance(n, BinExpr) and n.op == "*" and (_mentions_var(n.left, v) or _mentions_var(n.right, v)):
                return True
        return False

    if not (_has_mul_of(st.target.index, x_var) or _has_mul_of(st.value.index, x_var)):
        return None
    return inner, dst_name, src_name


def _rewrite_2d_tile(outer: ForStmt, inner: ForStmt, fresh) -> ExprStmt:
    sp = outer.span
    I = lambda n: IdentExpr(name=n, span=sp)  # noqa: E731
    lit = lambda v: LitExpr(kind="int", value=v, suffix=None, span=sp)  # noqa: E731
    B = lambda o, l, r: BinExpr(op=o, left=l, right=r, span=sp)  # noqa: E731
    i64 = lambda: PrimType(name="i64", span=sp)  # noqa: E731

    def let(name: str, init: Any) -> LetStmt:
        return LetStmt(
            attrs=(),
            bind=IdentBind(mult=None, is_mut=False, name=name, span=sp),
            type_expr=i64(),
            init=init,
            span=sp,
        )

    def tail(e: Any) -> Block:
        return Block(stmts=(), tail_expr=e, span=sp, label=None)

    def blk(stmts: Sequence[Any]) -> Block:
        return Block(stmts=tuple(stmts), tail_expr=None, span=sp, label=None)

    h, w = fresh("th"), fresh("tw")
    yb_idx, xb_idx = fresh("tybi"), fresh("txbi")
    yb, ye = fresh("tyb"), fresh("tye")
    xb, xe = fresh("txb"), fresh("txe")

    inner_tiled = ForStmt(var=inner.var, start=I(xb), end=I(xe), body=inner.body, span=sp)
    outer_tiled = ForStmt(var=outer.var, start=I(yb), end=I(ye), body=blk([inner_tiled]), span=sp)

    xb_loop = ForStmt(
        var=xb_idx,
        start=lit(0),
        end=B("+", B("/", I(w), lit(TILE)), lit(1)),
        body=blk(
            [
                let(xb, B("*", I(xb_idx), lit(TILE))),
                let(
                    xe,
                    IfExpr(
                        cond=B(">", B("-", I(w), I(xb)), lit(TILE)),
                        then_block=tail(B("+", I(xb), lit(TILE))),
                        else_branch=tail(I(w)),
                        span=sp,
                    ),
                ),
                outer_tiled,
            ]
        ),
        span=sp,
    )
    yb_loop = ForStmt(
        var=yb_idx,
        start=lit(0),
        end=B("+", B("/", I(h), lit(TILE)), lit(1)),
        body=blk(
            [
                let(yb, B("*", I(yb_idx), lit(TILE))),
                let(
                    ye,
                    IfExpr(
                        cond=B(">", B("-", I(h), I(yb)), lit(TILE)),
                        then_block=tail(B("+", I(yb), lit(TILE))),
                        else_branch=tail(I(h)),
                        span=sp,
                    ),
                ),
                xb_loop,
            ]
        ),
        span=sp,
    )
    inner_guarded = ExprStmt(
        expr=IfExpr(
            cond=B(">", I(w), lit(0)),
            then_block=blk([yb_loop]),
            else_branch=None,
            span=sp,
        ),
        span=sp,
    )
    guarded = ExprStmt(
        expr=IfExpr(
            cond=B(">", I(h), lit(0)),
            then_block=blk([let(w, inner.end), inner_guarded]),
            else_branch=None,
            span=sp,
        ),
        span=sp,
    )
    return ExprStmt(expr=blk([let(h, outer.end), guarded]), span=sp)


def tile_2d_loops(items: Sequence[TopItem], fresh) -> Tuple[TopItem, ...]:
    from zclang.desugar import map_node
    from zclang.reduce_blocking import _collect_decls

    out: List[TopItem] = []
    for it in items:
        if not isinstance(it, FnDef) or it.is_comptime or it.generic_params:
            out.append(it)
            continue
        sigs = _collect_decls(it)

        def fn(node: Any) -> Any:
            if isinstance(node, ForStmt):
                m = _match_2d_transpose(node, sigs)
                if m is not None:
                    inner, _, _ = m
                    return _rewrite_2d_tile(node, inner, fresh=fresh)
            return node

        out.append(map_node(it, fn))
    return tuple(out)
