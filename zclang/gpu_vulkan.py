"""Decide whether a `par(gpu) for` loop may run on Vulkan with the CPU's exact results.

The rule is a short list of what is accepted. Anything else keeps the loop on the
CPU, which is always correct. A loop is accepted when:

- every array is a slice of `u32` or `i32`, and every index is the loop variable
  plus or minus a constant (the runtime checks the bounds before it starts);
- a written array is only written and read at the loop variable itself;
- the body only does things that cannot trap: `u32` arithmetic, `+% -% *%`,
  bit operations, shifts by a constant below 32, comparisons and `if`.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Any, Dict, Optional, Set, Tuple

from zclang.ast import (
    AssignStmt,
    BinExpr,
    Block,
    ExprStmt,
    IdentBind,
    IdentExpr,
    IfExpr,
    IndexExpr,
    LetStmt,
    LitExpr,
    ParForStmt,
    TernaryExpr,
    UnaryExpr,
)
from zclang.typesys import BOOL_TY, I32_TY, U32_TY, SliceTy

_WORD_TYPES = (U32_TY, I32_TY)
_ALWAYS_SAFE_OPS = frozenset(
    {"+%", "-%", "*%", "&", "|", "^", "==", "!=", "<", "<=", ">", ">=", "&&", "||", "and", "or"}
)
_MAX_OFFSET = 1 << 20


@dataclass(frozen=True)
class VulkanPlan:
    """Accepted loop: for each array, the lowest and highest index offset, and whether it is written."""

    arrays: Dict[str, Tuple[int, int, bool]]


class _Reject(Exception):
    pass


def plan_vulkan_loop(
    stmt: ParForStmt, tc: Any, meta: Any, idx_ty: Any, index_types: Tuple[Any, ...] = _WORD_TYPES
) -> Tuple[Optional[VulkanPlan], str]:
    """Return `(plan, "")` for an accepted loop, else `(None, reason)`."""
    if meta is None:
        return None, "no GPU loop description"
    if idx_ty not in index_types:
        return None, "the loop variable must be u32 or i32"
    arrays: Dict[str, Any] = {}
    written: Set[str] = set()
    for aname, _elem, is_w, _is_r, _lo, _hi in meta.arrays:
        arrays[aname] = None
        if is_w:
            written.add(aname)
    for sname, sty in meta.scalars:
        if sty not in _WORD_TYPES:
            return None, f"captured value `{sname}` must be u32 or i32"
    if not written:
        return None, "the loop writes no array"

    loop_var = stmt.var
    locals_seen: Set[str] = set()
    offsets: Dict[str, Tuple[int, int]] = {}

    def type_of(e: Any) -> Any:
        return tc.expr_types.get(id(e))

    def const_int(e: Any) -> Optional[int]:
        if isinstance(e, LitExpr) and e.kind == "int":
            return int(e.value)
        return None

    def offset_of(e: Any) -> int:
        if isinstance(e, IdentExpr) and e.name == loop_var:
            return 0
        if isinstance(e, BinExpr) and e.op in ("+", "-", "+%", "-%"):
            if isinstance(e.left, IdentExpr) and e.left.name == loop_var:
                k = const_int(e.right)
                if k is not None and 0 <= k <= _MAX_OFFSET:
                    return k if e.op in ("+", "+%") else -k
        raise _Reject("an index is not `i`, `i + constant` or `i - constant`")

    def array_access(e: IndexExpr) -> None:
        target = e.target
        if not isinstance(target, IdentExpr) or target.name not in arrays or target.name in locals_seen:
            raise _Reject("only indexing a captured slice is supported")
        ty = tc.expr_types.get(id(target))
        if not isinstance(ty, SliceTy) or ty.elem not in _WORD_TYPES:
            raise _Reject(f"`{target.name}` must be a slice of u32 or i32")
        off = offset_of(e.index)
        if target.name in written and off != 0:
            raise _Reject(f"`{target.name}` is written, so it may only be used at `{loop_var}`")
        lo, hi = offsets.get(target.name, (off, off))
        offsets[target.name] = (min(lo, off), max(hi, off))

    def expr(e: Any) -> None:
        ty = type_of(e)
        if isinstance(e, LitExpr):
            v = const_int(e)
            if v is None:
                raise _Reject("only integer literals are supported")
            if v >= (1 << 31) and ty != U32_TY:
                raise _Reject("integer literal does not fit in 32 bits")
            if v >= (1 << 31) and e.suffix != "u32":
                raise _Reject("write large literals with the `u32` suffix")
            if v >= (1 << 32):
                raise _Reject("integer literal does not fit in 32 bits")
            return
        if isinstance(e, IdentExpr):
            if e.name == loop_var or e.name in locals_seen or ty in _WORD_TYPES:
                return
            raise _Reject(f"`{e.name}` must be u32 or i32")
        if isinstance(e, IndexExpr):
            array_access(e)
            return
        if isinstance(e, BinExpr):
            if e.op in ("<<", ">>"):
                k = const_int(e.right)
                if k is None or not 0 <= k < 32 or type_of(e.left) not in _WORD_TYPES:
                    raise _Reject("a shift needs a constant count below 32")
                expr(e.left)
                return
            if e.op in ("+", "-", "*"):
                if ty != U32_TY:
                    raise _Reject(f"signed `{e.op}` traps on overflow, use `{e.op}%`")
            elif e.op not in _ALWAYS_SAFE_OPS:
                raise _Reject(f"operator `{e.op}` is not supported")
            if ty not in _WORD_TYPES and ty != BOOL_TY:
                raise _Reject(f"operator `{e.op}` needs 32-bit integers")
            for side in (e.left, e.right):
                if type_of(side) not in _WORD_TYPES and type_of(side) != BOOL_TY:
                    raise _Reject(f"operator `{e.op}` needs 32-bit integers")
                expr(side)
            return
        if isinstance(e, UnaryExpr):
            if e.op not in ("~", "!") or ty not in (*_WORD_TYPES, BOOL_TY):
                raise _Reject(f"unary `{e.op}` is not supported")
            expr(e.operand)
            return
        if isinstance(e, TernaryExpr):
            if ty not in _WORD_TYPES:
                raise _Reject("a conditional value must be u32 or i32")
            for part in (e.cond, e.then_expr, e.else_expr):
                expr(part)
            return
        raise _Reject(f"`{type(e).__name__}` is not supported")

    def branch(e: IfExpr) -> None:
        if e.cond_inits:
            raise _Reject("`if` with an initialiser is not supported")
        expr(e.cond)
        block(e.then_block)
        if isinstance(e.else_branch, IfExpr):
            branch(e.else_branch)
        elif e.else_branch is not None:
            block(e.else_branch)

    def block(blk: Block) -> None:
        for st in blk.stmts:
            if isinstance(st, LetStmt):
                if not isinstance(st.bind, IdentBind) or st.init is None:
                    raise _Reject("only `name := value` locals are supported")
                name = st.bind.name
                if name in locals_seen or name in arrays or name == loop_var:
                    raise _Reject(f"local `{name}` reuses a name")
                if type_of(st.init) not in _WORD_TYPES:
                    raise _Reject(f"local `{name}` must be u32 or i32")
                expr(st.init)
                locals_seen.add(name)
            elif isinstance(st, AssignStmt):
                if not isinstance(st.target, IndexExpr):
                    raise _Reject("only array elements may be assigned")
                array_access(st.target)
                elem = tc.expr_types.get(id(st.target.target)).elem
                if st.op is not None and st.op not in ("&", "|", "^") and not (
                    st.op in ("+", "-", "*") and elem == U32_TY
                ):
                    raise _Reject(f"compound assignment `{st.op}=` is not supported here")
                if type_of(st.value) not in _WORD_TYPES:
                    raise _Reject("the assigned value must be u32 or i32")
                expr(st.value)
            elif isinstance(st, ExprStmt) and isinstance(st.expr, IfExpr):
                branch(st.expr)
            else:
                raise _Reject(f"statement `{type(st).__name__}` is not supported")
        if isinstance(blk.tail_expr, IfExpr):
            branch(blk.tail_expr)
        elif blk.tail_expr is not None:
            raise _Reject("the loop body must not produce a value")

    try:
        block(stmt.body)
    except _Reject as why:
        return None, str(why)
    return (
        VulkanPlan({n: (*offsets.get(n, (0, 0)), n in written) for n in arrays}),
        "",
    )
