"""Start the slow memory reads first: prefetch ahead for indirect accesses in `for` loops.

A loop such as `acc = mix(acc ^ tab[idx[i]])` waits on RAM once per row, because
`tab[idx[i]]` is only asked for when the previous row's computation is done. The
address is known much earlier: it depends on `i` and on data the loop does not
change. This pass finds those addresses and asks the processor for them `DISTANCE`
rows ahead, so the wait overlaps the computation of the rows before.

Not every such loop gains. When a row's work is short, the processor already has
several rows' reads in flight, and a hint is pure cost (up to 35% on a loop whose
indices happen to be in order). Hints are kept only when something holds it back:
a chain of dependent reads, or long work per row (a nested loop, or a call to a
function that loops). Measured with `benchmarks/prefetch_bench.py`.

A prefetch is only a hint. It cannot change a result or trap, so no proof that
rows are independent is needed: a wrong address costs time, nothing else. What
must hold is that computing the address is safe, so every read made while doing so
is bounds-checked, and the arithmetic is done unsigned.

For a chain `big[mid[idx[i]]]` each level is asked for `DISTANCE` rows before the
level that needs it: `mid[idx[i + 2*D]]`, then `big[mid[idx[i + D]]]`.

Related work: Chen, Ailamaki, Gibbons, Mowry, "Improving hash join performance
through prefetching" (ICDE 2004, group and pipelined prefetching); Kocberber,
Falsafi, Grot, "Asynchronous memory access chaining" (VLDB 2015, `std/cpu`'s
AMAC); Ainsworth, Jones, "Software prefetching for indirect memory accesses"
(CGO 2017), the closest to this pass.
"""

from __future__ import annotations

from dataclasses import dataclass, fields, is_dataclass
from typing import Any, Callable, Dict, List, Optional, Set, Tuple

from .ast import (
    AssignStmt,
    BinExpr,
    Block,
    CallExpr,
    CastExpr,
    Expr,
    FieldExpr,
    FnDef,
    ForEachStmt,
    ForStmt,
    IdentBind,
    IdentExpr,
    IndexExpr,
    LetStmt,
    LitExpr,
    ParForStmt,
    ReturnStmt,
    UnaryExpr,
    WhileStmt,
)
from .typesys import Type, int_type_info

DISTANCE = 16  # rows ahead, per level of the chain
MAX_LEVELS = 4
MIN_BYTES = 1 << 22  # below this a table is taken to sit in cache (`ZC_PF_MIN_BYTES`)
MAX_ACCESSES = 8  # prefetches per row: past this the fill buffers are the limit
_MAX_INLINE_DEPTH = 3
_WRAPPING = {"+": "+", "-": "-", "*": "*", "+%": "+", "-%": "-", "*%": "*", "&": "&", "|": "|", "^": "^"}


@dataclass(frozen=True)
class Node:
    """An address expression that can be evaluated for a later row."""

    kind: str  # "const" | "iv" | "var" | "len" | "op" | "load"
    ty: Type
    op: str = ""
    args: Tuple["Node", ...] = ()
    name: str = ""  # variable or array name
    value: int = 0
    field: str = ""


@dataclass(frozen=True)
class Access:
    array: str
    index: Node
    field: str
    write: bool
    level: int  # 1 = the loop's own access, 2 = a load that access needs, ...


def _is_int(ty: Type) -> bool:
    info = int_type_info(ty)
    return info is not None and info[1] in (8, 16, 32, 64)


def _children(node: Any):
    if isinstance(node, (list, tuple)):
        yield from node
    elif is_dataclass(node):
        for f in fields(node):
            if f.name != "span":
                yield getattr(node, f.name)


def _root_name(expr: Any) -> Optional[str]:
    while isinstance(expr, (IndexExpr, FieldExpr)):
        expr = expr.target
    return expr.name if isinstance(expr, IdentExpr) else None


def contains_loop(node: Any) -> bool:
    if isinstance(node, (ForStmt, ForEachStmt, ParForStmt, WhileStmt)):
        return True
    return any(contains_loop(c) for c in _children(node))


def _bound_names(node: Any, changed: Set[str], declared: Set[str]) -> None:
    """Names the body assigns, hands to a call, or declares."""
    if isinstance(node, AssignStmt):
        root = _root_name(node.target)
        if root is not None:
            changed.add(root)
    elif isinstance(node, CallExpr):
        for a in node.args:
            root = _root_name(a.operand if isinstance(a, UnaryExpr) and a.op == "&" else a)
            # A scalar passed by value cannot change; `&x` and arrays can.
            if root is not None and (isinstance(a, UnaryExpr) or isinstance(a, IdentExpr)):
                changed.add(root)
    elif isinstance(node, IdentBind):
        declared.add(node.name)
    for name in ("var",):
        if isinstance(node, (ForStmt, ForEachStmt, ParForStmt)):
            declared.add(getattr(node, name))
    for child in _children(node):
        _bound_names(child, changed, declared)


class _Planner:
    def __init__(self, loop: ForStmt, type_of: Callable[[Any], Type], indexable: Callable[[str], bool],
                 scalar: Callable[[str], bool], consts: Dict[str, int], fns: Dict[str, FnDef],
                 array_field: Callable[[str, str], Optional[Type]]) -> None:
        self.loop = loop
        self.type_of = type_of
        self.indexable = indexable
        self.scalar = scalar
        self.consts = consts
        self.fns = fns
        self.array_field = array_field
        self.changed: Set[str] = set()
        self.declared: Set[str] = set()
        _bound_names(loop.body, self.changed, self.declared)
        self.lets: Dict[str, Optional[Node]] = {}

    # ---- expression -> Node -------------------------------------------------

    def node(self, e: Expr, params: Optional[Dict[str, Node]] = None, depth: int = 0) -> Optional[Node]:
        ty = self.type_of(e)
        if isinstance(e, LitExpr):
            if e.kind in ("int", "byte") and _is_int(ty):
                return Node("const", ty, value=int(e.value))
            return None
        if isinstance(e, IdentExpr):
            if params is not None:
                if e.name in params:
                    return params[e.name]
            elif e.name == self.loop.var:
                return Node("iv", ty) if _is_int(ty) else None
            elif e.name in self.lets:
                return self.lets[e.name]
            elif e.name in self.declared or e.name in self.changed:
                return None
            if e.name in self.consts and _is_int(ty):
                return Node("const", ty, value=self.consts[e.name])
            if params is None and _is_int(ty) and self.scalar(e.name):
                return Node("var", ty, name=e.name)
            return None
        if isinstance(e, CastExpr):
            sub = self.node(e.expr, params, depth)
            if sub is None or not _is_int(ty):
                return None
            return Node("op", ty, op="cast", args=(sub,))
        if isinstance(e, UnaryExpr):
            sub = self.node(e.operand, params, depth)
            if sub is None or e.op not in ("-", "~") or not _is_int(ty):
                return None
            return Node("op", ty, op="neg" if e.op == "-" else "not", args=(sub,))
        if isinstance(e, BinExpr):
            if not _is_int(ty):
                return None
            left = self.node(e.left, params, depth)
            right = self.node(e.right, params, depth)
            if left is None or right is None:
                return None
            if e.op in _WRAPPING:
                return Node("op", ty, op=_WRAPPING[e.op], args=(left, right))
            if e.op in ("<<", ">>"):
                return Node("op", ty, op=e.op, args=(left, right))
            # Division only by a literal or a length: computing an address must never trap.
            divisor = right
            while divisor.op == "cast":
                divisor = divisor.args[0]
            if e.op in ("/", "%") and (divisor.kind == "len" or (divisor.kind == "const" and divisor.value > 0)):
                return Node("op", ty, op=e.op, args=(left, right))
            return None
        if (isinstance(e, FieldExpr) and e.field == "len" and params is None and _is_int(ty)
                and isinstance(e.target, IdentExpr) and e.target.name not in self.declared
                and self.indexable(e.target.name)):
            return Node("len", ty, name=e.target.name)
        if isinstance(e, (IndexExpr, FieldExpr)):
            if params is not None:
                return None  # an inlined helper stays arithmetic
            target, field = (e, "") if isinstance(e, IndexExpr) else (e.target, e.field)
            if not isinstance(target, IndexExpr) or not isinstance(target.target, IdentExpr):
                return None
            name = target.target.name
            if name in self.declared or name in self.changed or not self.indexable(name) or not _is_int(ty):
                return None
            if field and self.array_field(name, field) is None:
                return None
            index = self.node(target.index, None, depth)
            if index is None:
                return None
            return Node("load", ty, name=name, field=field, args=(index,))
        if isinstance(e, CallExpr) and isinstance(e.callee, IdentExpr) and depth < _MAX_INLINE_DEPTH:
            return self.inline(e, params, depth)
        return None

    def inline(self, call: CallExpr, params: Optional[Dict[str, Node]], depth: int) -> Optional[Node]:
        """A helper that only does integer arithmetic on its arguments, e.g. a hash."""
        fn = self.fns.get(call.callee.name)
        if fn is None or fn.generic_params or len(fn.params) != len(call.args):
            return None
        env: Dict[str, Node] = {}
        for p, a in zip(fn.params, call.args):
            v = self.node(a, params, depth)
            if v is None:
                return None
            env[p.name] = v
        stmts, tail = list(fn.body.stmts), fn.body.tail_expr
        if tail is None and stmts and isinstance(stmts[-1], ReturnStmt):
            tail = stmts.pop().value
        for st in stmts:
            # Only lets before the result, so none of them is reassigned.
            if not (isinstance(st, LetStmt) and isinstance(st.bind, IdentBind) and st.init is not None):
                return None
            v = self.node(st.init, env, depth + 1)
            if v is None:
                return None
            env[st.bind.name] = v
        return None if tail is None else self.node(tail, env, depth + 1)

    # ---- which accesses are worth asking for --------------------------------

    def uses_iv(self, n: Node) -> bool:
        return n.kind == "iv" or any(self.uses_iv(a) for a in n.args)

    def affine(self, n: Node) -> bool:
        """`a*i + b`: the hardware prefetcher already follows these."""
        if not self.uses_iv(n) or n.kind == "iv":
            return True
        if n.kind != "op":
            return False
        if n.op == "cast":
            return self.affine(n.args[0])
        if n.op in ("+", "-"):
            return all(self.affine(a) for a in n.args)
        if n.op in ("*", "<<"):
            varying = [a for a in n.args if self.uses_iv(a)]
            return len(varying) == 1 and self.affine(varying[0])
        return False

    def irregular(self, index: Node) -> bool:
        return self.uses_iv(index) and not self.affine(index)

    def collect(self, node: Any, write: bool, out: List[Tuple[str, Node, str, bool]]) -> None:
        if isinstance(node, (ForStmt, ForEachStmt, ParForStmt, WhileStmt)):
            return  # the inner loop is planned on its own
        if isinstance(node, AssignStmt):
            self.collect(node.target, True, out)
            self.collect(node.value, False, out)
            return
        if isinstance(node, LetStmt):
            self.collect(node.init, False, out)
            return
        target, field = None, ""
        if isinstance(node, IndexExpr):
            target = node
        elif isinstance(node, FieldExpr) and isinstance(node.target, IndexExpr):
            target, field = node.target, node.field
        if target is not None and isinstance(target.target, IdentExpr):
            name = target.target.name
            if name not in self.declared and self.indexable(name) and (
                    not field or self.array_field(name, field) is not None):
                index = self.node(target.index)
                if index is not None and self.irregular(index):
                    out.append((name, index, field, write))
            self.collect(target.index, False, out)
            return
        for child in _children(node):
            self.collect(child, write, out)

    def long_work(self, node: Any, seen: Set[str]) -> bool:
        """Enough work in a row that the processor cannot look past it to the next reads."""
        if isinstance(node, (ForStmt, ForEachStmt, ParForStmt, WhileStmt)):
            return True
        if isinstance(node, CallExpr) and isinstance(node.callee, IdentExpr):
            fn = self.fns.get(node.callee.name)
            if fn is not None:
                if node.callee.name in seen or fn.body is None:  # recursion, foreign code
                    return True
                seen.add(node.callee.name)
                if self.long_work(fn.body, seen):
                    return True
                seen.discard(node.callee.name)
        return any(self.long_work(c, seen) for c in _children(node))

    def plan(self) -> List[Access]:
        found: List[Tuple[str, Node, str, bool]] = []
        # Top-level immutable lets are substituted into the addresses that use them.
        for st in self.loop.body.stmts:
            self.collect(st, False, found)
            if (isinstance(st, LetStmt) and isinstance(st.bind, IdentBind) and st.init is not None
                    and st.bind.name not in self.changed and st.bind.name != self.loop.var):
                self.lets[st.bind.name] = self.node(st.init)
        self.collect(self.loop.body.tail_expr, False, found)

        best: Dict[Tuple[str, Node, str], Tuple[int, bool]] = {}

        def add(array: str, index: Node, field: str, write: bool, level: int) -> None:
            if level > MAX_LEVELS:
                return
            key = (array, index, field)
            old_level, old_write = best.get(key, (0, False))
            best[key] = (max(level, old_level), write or old_write)
            needs(index, level + 1)

        def needs(n: Node, level: int) -> None:
            if n.kind == "load" and self.irregular(n.args[0]):
                add(n.name, n.args[0], n.field, False, level)
                return
            for a in n.args:
                needs(a, level)

        for array, index, field, write in found:
            add(array, index, field, write, 1)
        if not any(level > 1 for level, _ in best.values()) and not self.long_work(self.loop.body, set()):
            return []
        out = [Access(a, i, f, w, lvl) for (a, i, f), (lvl, w) in best.items()]
        out.sort(key=lambda a: -a.level)
        return out[:MAX_ACCESSES]


def plan_loop(loop: ForStmt, *, type_of: Callable[[Any], Type], indexable: Callable[[str], bool],
              scalar: Callable[[str], bool], consts: Dict[str, int], fns: Dict[str, FnDef],
              array_field: Callable[[str, str], Optional[Type]]) -> List[Access]:
    """Prefetches to issue at the top of each iteration of `loop`, deepest level first.

    `indexable(name)` says `name` is a slice or fixed array visible before the loop,
    `scalar(name)` that it is an integer variable visible there.
    """
    if loop.inclusive or not isinstance(loop.body, Block):
        return []
    return _Planner(loop, type_of, indexable, scalar, consts, fns, array_field).plan()


@dataclass(frozen=True)
class CArray:
    base: str  # `const unsigned char *` to the first element
    length: str  # element count, as uint64_t
    elem: str  # C element type


class Renderer:
    """C text for a plan. The caller says how its arrays and variables are spelled."""

    def __init__(self, array: Callable[[str], CArray], scalar: Callable[[str], str],
                 ctype: Callable[[Type], str], field_of: Callable[[str, str], str],
                 fresh: Callable[[str], str]) -> None:
        self.array = array
        self.scalar = scalar
        self.ctype = ctype
        self.field_of = field_of  # C member name of `array[i].field`
        self.fresh = fresh

    def render(self, plan: List[Access], iv: str) -> Tuple[List[str], List[str], str]:
        """`(lines before the loop, lines at the top of the body, "some table is large")`."""
        before: List[str] = []
        body: List[str] = []
        flags: Dict[str, str] = {}
        for acc in plan:
            arr = self.array(acc.array)
            flag = flags.get(acc.array)
            if flag is None:
                flag = flags[acc.array] = self.fresh("pf_on")
                before.append(f"const bool {flag} = {arr.length} * sizeof({arr.elem}) > ZC_PF_MIN_BYTES;")
            row = f"((uint64_t){iv} + UINT64_C({DISTANCE * acc.level}))"
            lines: List[str] = []
            opened = [0]
            value = self.value(acc.index, row, lines, opened, {})
            at = self.fresh("pf_at")
            lines.append(f"uint64_t {at} = (uint64_t)({value});")
            addr = f"{arr.base} + (size_t){at} * sizeof({arr.elem})"
            if acc.field:
                addr += f" + offsetof({arr.elem}, {self.field_of(acc.array, acc.field)})"
            lines.append(f"if ({at} < {arr.length}) {{ ZC_PF({addr}, {int(acc.write)}); }}")
            body.append(f"if ({flag}) {{")
            body.extend("    " + ln for ln in lines)
            body.extend("    }" for _ in range(opened[0]))
            body.append("}")
        return before, body, " || ".join(flags.values())

    def value(self, n: Node, row: str, lines: List[str], opened: List[int], seen: Dict[Node, str]) -> str:
        """`n` for row `row`; loads append statements and open bounds `if`s.

        `seen` names what is already computed, so a value used twice (a hashed key
        in an inlined helper) is read and computed once.
        """
        cty = self.ctype(n.ty)
        if n.kind == "const":
            return f"(({cty})UINT64_C({n.value & 0xFFFFFFFFFFFFFFFF}))"
        if n.kind == "iv":
            return f"(({cty}){row})"
        if n.kind == "var":
            return self.scalar(n.name)
        if n.kind == "len":
            return f"(({cty}){self.array(n.name).length})"
        if n in seen:
            return seen[n]
        if n.kind == "load":
            arr = self.array(n.name)
            index = self.value(n.args[0], row, lines, opened, seen)
            at, out = self.fresh("pf_at"), self.fresh("pf_v")
            lines.append(f"uint64_t {at} = (uint64_t)({index});")
            lines.append(f"if ({at} < {arr.length}) {{")
            opened[0] += 1
            offset = f" + offsetof({arr.elem}, {self.field_of(n.name, n.field)})" if n.field else ""
            lines.append(f"{cty} {out};")
            lines.append(f"memcpy(&{out}, {arr.base} + (size_t){at} * sizeof({arr.elem}){offset}, sizeof({out}));")
            seen[n] = out
            return out
        vals = [self.value(a, row, lines, opened, seen) for a in n.args]
        out = self.fresh("pf_e")
        lines.append(f"{cty} {out} = {self.operation(n, cty, vals)};")
        seen[n] = out
        return out

    def operation(self, n: Node, cty: str, vals: List[str]) -> str:
        """Same bits as the program computes, without the overflow traps."""
        if n.op == "cast":
            return f"({cty})({vals[0]})"
        if n.op == "neg":
            return f"({cty})(UINT64_C(0) - (uint64_t)({vals[0]}))"
        if n.op == "not":
            return f"({cty})(~(uint64_t)({vals[0]}))"
        a, b = vals
        if n.op == "<<":
            return f"({cty})((uint64_t)({a}) << ((uint64_t)({b}) & 63u))"
        if n.op == ">>":
            return f"({cty})(({a}) >> ((uint64_t)({b}) & {int_type_info(n.ty)[1] - 1}u))"
        if n.op in ("/", "%"):
            return f"({cty})(({b}) != 0 ? ({a}) {n.op} ({b}) : 0)"  # an empty array divides by zero
        return f"({cty})((uint64_t)({a}) {n.op} (uint64_t)({b}))"
