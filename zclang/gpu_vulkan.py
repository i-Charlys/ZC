"""Decide whether a `par(gpu) for` loop may run on Vulkan with the CPU's exact results.

The rule is a short list of what is accepted. Anything else keeps the loop on the
CPU, which is always correct. A loop is accepted when:

- every array is a slice of `u32` or `i32`, and every index is either the loop
  variable plus or minus a constant, or (for a slice that is only read) a `u32`
  sum and product of literals, captured values and loop variables; the runtime
  checks the bounds of both before it starts;
- a written array is only written and read at the loop variable itself;
- an inner loop is `for j in a..b` where `a` and `b` are literals or captured
  `u32` values, so its trip count is known before the loop starts;
- the body only does things that cannot trap: `u32` arithmetic, `+% -% *%`,
  bit operations, shifts by a constant below 32, comparisons, `if`, and new
  values for its own locals.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Any, Callable, Dict, List, Optional, Set, Tuple

from zclang.ast import (
    AssignStmt,
    BinExpr,
    Block,
    ExprStmt,
    ForStmt,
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


# An index made of loop variables is kept as a small tree:
#   ("lit", n)  ("val", name)  ("row",)  ("inner", k)  ("+", a, b)  ("*", a, b)
# where `k` numbers the inner loops. Every part is non-negative, so the highest
# index is reached when every loop variable is at its highest.
Tree = Tuple[Any, ...]


@dataclass(frozen=True)
class InnerLoop:
    start: Tree  # ("lit", n) or ("val", name)
    end: Tree
    outer: Tuple[int, ...]  # the inner loops around this one, outermost first


@dataclass(frozen=True)
class Reach:
    """A read at an index that is not `i ± constant`."""

    array: str
    index: Tree
    loops: Tuple[int, ...]  # the inner loops around the read


@dataclass(frozen=True)
class VulkanPlan:
    """Accepted loop: for each array, the lowest and highest offset of the reads
    and writes at `i ± constant`, and whether it is written."""

    arrays: Dict[str, Tuple[int, int, bool]]
    rowless: Tuple[str, ...] = ()  # arrays never used at `i ± constant`
    loops: Tuple[InnerLoop, ...] = ()
    reaches: Tuple[Reach, ...] = ()
    # id of a general `IndexExpr` -> its tree, for the code writers
    trees: Optional[Dict[int, Tree]] = None
    # id of an inner `ForStmt` -> its number in `loops`
    loop_ids: Optional[Dict[int, int]] = None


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
    offsets: Dict[str, Tuple[int, int]] = {}
    loops: List[InnerLoop] = []
    reaches: List[Reach] = []
    trees: Dict[int, Tree] = {}
    loop_ids: Dict[int, int] = {}
    # What each name in sight stands for, as an index part (`None`: not usable in one).
    scope: Dict[str, Optional[Tree]] = {}
    mutable: Set[str] = set()
    inside: List[int] = []
    assigned = _assigned_names(stmt.body)

    def type_of(e: Any) -> Any:
        return tc.expr_types.get(id(e))

    def const_int(e: Any) -> Optional[int]:
        if isinstance(e, LitExpr) and e.kind == "int":
            return int(e.value)
        return None

    def offset_of(e: Any) -> Optional[int]:
        if isinstance(e, IdentExpr) and e.name == loop_var:
            return 0
        if isinstance(e, BinExpr) and e.op in ("+", "-", "+%", "-%"):
            if isinstance(e.left, IdentExpr) and e.left.name == loop_var:
                k = const_int(e.right)
                if k is not None and 0 <= k <= _MAX_OFFSET:
                    return k if e.op in ("+", "+%") else -k
        return None

    def tree_of(e: Any) -> Optional[Tree]:
        if type_of(e) != U32_TY:
            return None
        if isinstance(e, LitExpr):
            v = const_int(e)
            return ("lit", v) if v is not None and 0 <= v < (1 << 32) else None
        if isinstance(e, IdentExpr):
            if e.name in scope:
                return scope[e.name]
            if e.name == loop_var:
                return ("row",)
            return ("val", e.name)
        if isinstance(e, BinExpr) and e.op in ("+", "*", "+%", "*%"):
            a, b = tree_of(e.left), tree_of(e.right)
            if a is None or b is None:
                return None
            return (e.op[0], a, b)
        return None

    def array_access(e: IndexExpr, store: bool = False) -> None:
        target = e.target
        if not isinstance(target, IdentExpr) or target.name not in arrays or target.name in scope:
            raise _Reject("only indexing a captured slice is supported")
        ty = tc.expr_types.get(id(target))
        if not isinstance(ty, SliceTy) or ty.elem not in _WORD_TYPES:
            raise _Reject(f"`{target.name}` must be a slice of u32 or i32")
        off = offset_of(e.index)
        if target.name in written and off != 0:
            raise _Reject(f"`{target.name}` is written, so it may only be used at `{loop_var}`")
        if off is None:
            tree = tree_of(e.index)
            if tree is None or idx_ty not in _WORD_TYPES:
                raise _Reject(
                    "an index is not `i ± constant` nor a u32 sum and product of loop variables and captured values"
                )
            trees[id(e)] = tree
            reaches.append(Reach(target.name, tree, tuple(inside)))
            return
        lo, hi = offsets.get(target.name, (off, off))
        offsets[target.name] = (min(lo, off), max(hi, off))

    def declare(name: str, tree: Optional[Tree]) -> None:
        if name in scope or name in arrays or name == loop_var:
            raise _Reject(f"local `{name}` reuses a name")
        scope[name] = tree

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
            if e.name == loop_var or e.name in scope or ty in _WORD_TYPES:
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

    def compound(op: Optional[str], elem: Any) -> None:
        if op is not None and op not in ("&", "|", "^") and not (op in ("+", "-", "*") and elem == U32_TY):
            raise _Reject(f"compound assignment `{op}=` is not supported here")

    def bound(e: Any) -> Tree:
        tree = tree_of(e)
        if tree is None or tree[0] not in ("lit", "val"):
            raise _Reject("an inner loop must go between literals or captured u32 values")
        return tree

    def inner(st: ForStmt) -> None:
        if st.inclusive or st.label is not None or st.attrs or st.invariants or st.decreases is not None:
            raise _Reject("only a plain `for j in a..b` inner loop is supported")
        number = len(loops)
        loops.append(InnerLoop(bound(st.start), bound(st.end), tuple(inside)))
        loop_ids[id(st)] = number
        declare(st.var, ("inner", number))
        inside.append(number)
        block(st.body)
        inside.pop()
        del scope[st.var]

    def block(blk: Block) -> None:
        before = set(scope)
        for st in blk.stmts:
            if isinstance(st, LetStmt):
                if not isinstance(st.bind, IdentBind) or st.init is None:
                    raise _Reject("only `name := value` locals are supported")
                name = st.bind.name
                if type_of(st.init) not in _WORD_TYPES:
                    raise _Reject(f"local `{name}` must be u32 or i32")
                expr(st.init)
                # A local that never changes may stand for its value in an index.
                declare(name, None if name in assigned else tree_of(st.init))
                if name in assigned:
                    mutable.add(name)
            elif isinstance(st, AssignStmt) and isinstance(st.target, IdentExpr):
                name = st.target.name
                if name not in scope or name not in mutable:
                    raise _Reject("only the body's own locals and array elements may be assigned")
                compound(st.op, type_of(st.target))
                if type_of(st.value) not in _WORD_TYPES:
                    raise _Reject("the assigned value must be u32 or i32")
                expr(st.value)
            elif isinstance(st, AssignStmt):
                if not isinstance(st.target, IndexExpr):
                    raise _Reject("only array elements and locals may be assigned")
                array_access(st.target, store=True)
                compound(st.op, tc.expr_types.get(id(st.target.target)).elem)
                if type_of(st.value) not in _WORD_TYPES:
                    raise _Reject("the assigned value must be u32 or i32")
                expr(st.value)
            elif isinstance(st, ForStmt):
                inner(st)
            elif isinstance(st, ExprStmt) and isinstance(st.expr, IfExpr):
                branch(st.expr)
            else:
                raise _Reject(f"statement `{type(st).__name__}` is not supported")
        if isinstance(blk.tail_expr, IfExpr):
            branch(blk.tail_expr)
        elif blk.tail_expr is not None:
            raise _Reject("the loop body must not produce a value")
        for name in [n for n in scope if n not in before]:
            del scope[name]
            mutable.discard(name)

    try:
        block(stmt.body)
    except _Reject as why:
        return None, str(why)
    return (
        VulkanPlan(
            {n: (*offsets.get(n, (0, 0)), n in written) for n in arrays},
            rowless=tuple(n for n in arrays if n not in offsets),
            loops=tuple(loops),
            reaches=tuple(reaches),
            trees=trees,
            loop_ids=loop_ids,
        ),
        "",
    )


def _assigned_names(node: Any) -> Set[str]:
    """Names that are given a new value somewhere below `node`."""
    found: Set[str] = set()

    def walk(n: Any) -> None:
        if isinstance(n, IfExpr):
            walk(n.then_block)
            walk(n.else_branch)
        elif isinstance(n, ForStmt):
            walk(n.body)
        elif isinstance(n, Block):
            for st in n.stmts:
                if isinstance(st, AssignStmt) and isinstance(st.target, IdentExpr):
                    found.add(st.target.name)
                elif isinstance(st, ExprStmt):
                    walk(st.expr)
                else:
                    walk(st)
            walk(n.tail_expr)

    walk(node)
    return found


# Saturating arithmetic for the highest index a general read can reach.
REACH_HELPERS = """#ifndef ZC_REACH_HELPERS
#define ZC_REACH_HELPERS
static inline __attribute__((unused)) uint64_t zc_reach_add(uint64_t a, uint64_t b) {
    return b > UINT64_MAX - a ? UINT64_MAX : a + b;
}
static inline __attribute__((unused)) uint64_t zc_reach_mul(uint64_t a, uint64_t b) {
    return a != 0u && b > UINT64_MAX / a ? UINT64_MAX : a * b;
}
static inline __attribute__((unused)) uint64_t zc_reach_max(uint64_t a, uint64_t b) {
    return a > b ? a : b;
}
#endif"""


def _bound_c(tree: Tree, name_of: Callable[[str], str]) -> str:
    return f"UINT64_C({tree[1]})" if tree[0] == "lit" else f"(uint64_t)(uint32_t){name_of(tree[1])}"


def reach_c(plan: VulkanPlan, array: str, last_row: str, name_of: Callable[[str], str]) -> Optional[str]:
    """C for the number of elements of `array` its general reads need when the
    rows go up to `last_row`; `None` when it has no such read."""

    def value(tree: Tree) -> str:
        if tree[0] in ("lit", "val"):
            return _bound_c(tree, name_of)
        if tree[0] == "row":
            return f"(uint64_t)({last_row})"
        if tree[0] == "inner":
            return f"({_bound_c(plan.loops[tree[1]].end, name_of)} - 1u)"
        fn = "zc_reach_add" if tree[0] == "+" else "zc_reach_mul"
        return f"{fn}({value(tree[1])}, {value(tree[2])})"

    total: Optional[str] = None
    for r in plan.reaches:
        if r.array != array:
            continue
        term = f"zc_reach_add({value(r.index)}, 1u)"
        # A read inside a loop that never turns reaches nothing.
        runs = [
            f"{_bound_c(plan.loops[k].end, name_of)} > {_bound_c(plan.loops[k].start, name_of)}" for k in r.loops
        ]
        if runs:
            term = f"({' && '.join(runs)} ? {term} : UINT64_C(0))"
        total = term if total is None else f"zc_reach_max({total}, {term})"
    return total


def cost_c(plan: VulkanPlan, name_of: Callable[[str], str]) -> str:
    """C for the number of inner-loop turns one row makes (at least 1)."""

    def turns(parent: Tuple[int, ...]) -> Optional[str]:
        total: Optional[str] = None
        for k, loop in enumerate(plan.loops):
            if loop.outer != parent:
                continue
            start, end = _bound_c(loop.start, name_of), _bound_c(loop.end, name_of)
            each = turns((*parent, k))
            each = "1u" if each is None else f"zc_reach_add(1u, {each})"
            term = f"({end} > {start} ? zc_reach_mul({end} - {start}, {each}) : UINT64_C(0))"
            total = term if total is None else f"zc_reach_add({total}, {term})"
        return total

    inner = turns(())
    return "UINT64_C(1)" if inner is None else f"zc_reach_add(1u, {inner})"
