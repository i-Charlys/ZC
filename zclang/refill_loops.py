"""Run the items of a loop side by side when each one iterates its own number of times.

    for i in lo..hi {
        x := i
        for _k in 0..1000 {
            if x == 1 { break }
            x = if x % 2 == 0 { x / 2 } else { 3 * x + 1 }
            total = total + 1
        }
    }

Items are independent, so several of them sit in the lanes of a few vectors. A lane
whose item is finished takes the next one, without waiting for the longest. The
accumulators are sums, which do not depend on the order.

The vector version never traps. Every `K` rounds it checks that the values are small
enough for `K` rounds to stay in range (see `block_checks`); if not, it gives up
without having written anything and the ordinary loop runs from the start, with its
checks. The loop has no other effect, so running it again is not observable.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Any, Callable, Dict, List, Optional, Tuple

from zclang.ast import (
    AssignStmt,
    BinExpr,
    Block,
    BreakStmt,
    ExprStmt,
    ForStmt,
    IdentExpr,
    IfExpr,
    LetStmt,
    LitExpr,
    TernaryExpr,
    UnaryExpr,
)
from zclang.block_checks import _Reject, _TooLarge, _Walk, plan_block_checks
from zclang.typesys import BOOL_TY, I64_TY

# Vectors in flight: one is latency bound, four keep the units busy.
_VECTORS = 4
# Below this many rounds an item is too short for the refills to pay.
_MIN_ROUNDS = 64
# Largest magnitude of the range ends and of the values read from outside.
_ENTRY_BOUND = 1 << 31
_MAX = (1 << 63) - 1

PREAMBLE = """/* MinGW GCC does not align the stack for 32 and 64 byte vectors (GCC bug 54412). */
#if (defined(__GNUC__) || defined(__clang__)) && defined(__x86_64__) && defined(__OPTIMIZE__) && \\
    !defined(ZC_NO_LANES) && !defined(ZC_RT_FORCE_SCALAR_SIMD) && \\
    !(defined(_WIN32) && !defined(__clang__))
#if defined(__AVX512F__)
#define ZC_REFILL_W 8
#define ZC_REFILL_TARGET
#define ZC_REFILL_OK 1
typedef long long zc_refill_ll __attribute__((vector_size(64)));
#define ZC_REFILL_MASK(v) ((unsigned)__builtin_ia32_cmpq512_mask((zc_refill_ll)(v), (zc_refill_ll){0}, 4, (unsigned char)-1))
#else
#define ZC_REFILL_W 4
#define ZC_REFILL_TARGET __attribute__((target("avx2")))
#define ZC_REFILL_OK __builtin_cpu_supports("avx2")
typedef double zc_refill_pd __attribute__((vector_size(32)));
#define ZC_REFILL_MASK(v) ((unsigned)__builtin_ia32_movmskpd256((zc_refill_pd)(v)))
#endif
typedef int64_t zc_rv __attribute__((vector_size(8 * ZC_REFILL_W)));
typedef uint64_t zc_ru __attribute__((vector_size(8 * ZC_REFILL_W)));
#define ZC_RV(c) ((zc_rv){0} + (int64_t)(c))
#define ZC_RSEL(m, a, b) (((a) & (m)) | ((b) & ~(m)))
#endif"""


@dataclass
class RefillLoop:
    function: str
    invariants: List[str]  # ZC names passed by value
    accumulators: List[str]  # ZC names passed by address


def _int_lit(e: Any) -> Optional[int]:
    if isinstance(e, LitExpr) and e.kind == "int" and isinstance(e.value, int):
        return e.value
    return None


def _log2(v: Optional[int]) -> Optional[int]:
    if v is None or v <= 0 or v & (v - 1) or v >= 1 << 62:
        return None
    return v.bit_length() - 1


def _break_condition(s: Any, label: Optional[str]) -> Optional[Any]:
    e = s.expr if isinstance(s, ExprStmt) else s
    if not isinstance(e, IfExpr) or e.else_branch is not None or e.cond_inits or e.is_bare_decl_cond:
        return None
    body = e.then_block
    if body.tail_expr is not None or len(body.stmts) != 1:
        return None
    b = body.stmts[0]
    if isinstance(b, BreakStmt) and (b.label is None or b.label == label):
        return e.cond
    return None


class _Loop:
    def __init__(
        self,
        stmt: ForStmt,
        lookup: Callable[[str], Optional[str]],
        type_of: Callable[[Any], Any],
    ) -> None:
        self.stmt = stmt
        self.lookup = lookup  # ZC name of a plain i64 local -> C name
        self.type_of = type_of
        self.lanes: List[Tuple[str, Any]] = []  # (name, initial value)
        self.invariants: List[str] = []
        self.accs: Dict[str, str] = {}  # name -> "+" (checked) or "+%" (wrapping)
        self.inner: Optional[ForStmt] = None
        self.in_inner = False
        self.rounds = 0
        self.ops: List[Tuple[str, Any, Any]] = []
        self.post: List[Tuple[str, Any, Any]] = []
        self.checked_step = 0  # largest increase of a checked accumulator per item

    # -- shape --

    def read_shape(self) -> None:
        body = self.stmt.body
        if self.stmt.inclusive or body.tail_expr is not None:
            raise _Reject
        stmts = list(body.stmts)
        while stmts and isinstance(stmts[0], LetStmt):
            s = stmts.pop(0)
            name = getattr(s.bind, "name", None)
            if not isinstance(name, str) or s.attrs or s.init is None or self.lookup(name) is not None:
                raise _Reject
            if name == self.stmt.var or any(name == n for n, _ in self.lanes):
                raise _Reject
            self.lanes.append((name, s.init))
        if not self.lanes or not stmts or not isinstance(stmts[0], ForStmt):
            raise _Reject
        inner = self.inner = stmts.pop(0)
        start, end = _int_lit(inner.start), _int_lit(inner.end)
        if start is None or end is None or inner.inclusive or end - start < _MIN_ROUNDS or end - start > 1 << 40:
            raise _Reject
        self.rounds = end - start
        body_stmts = list(inner.body.stmts)
        if inner.body.tail_expr is not None:
            body_stmts.append(inner.body.tail_expr)
        lane_names = {n for n, _ in self.lanes}
        for s in body_stmts:
            cond = _break_condition(s, inner.label)
            if cond is not None:
                self.ops.append(("break", None, cond))
            elif isinstance(s, AssignStmt) and isinstance(s.target, IdentExpr) and s.target.name in lane_names:
                value = s.value
                if s.op not in (None, "="):
                    value = BinExpr(op=s.op.rstrip("="), left=s.target, right=s.value, span=s.span)
                self.ops.append(("set", s.target.name, value))
            else:
                name, kind, value = self._accumulation(s)
                self.ops.append(("acc", name, value))
                if kind == "+":
                    self.checked_step += self.rounds * _int_lit(value)
        for s in stmts:
            name, kind, value = self._accumulation(s)
            self.post.append(("acc", name, value))
            if kind == "+":
                self.checked_step += _int_lit(value)
        if not any(op == "break" for op, _, _ in self.ops):
            raise _Reject

    def _accumulation(self, s: Any) -> Tuple[str, str, Any]:
        if not isinstance(s, AssignStmt) or not isinstance(s.target, IdentExpr):
            raise _Reject
        name = s.target.name
        if name == self.stmt.var or any(name == n for n, _ in self.lanes) or self.lookup(name) is None:
            raise _Reject
        if self.inner is not None and name == self.inner.var:
            raise _Reject
        if s.op in (None, "="):
            v = s.value
            if not (isinstance(v, BinExpr) and v.op in ("+", "+%")):
                raise _Reject
            if not (isinstance(v.left, IdentExpr) and v.left.name == name):
                raise _Reject
            kind, value = v.op, v.right
        else:
            kind, value = s.op.rstrip("="), s.value
            if kind not in ("+", "+%"):
                raise _Reject
        if kind == "+":
            c = _int_lit(value)
            if c is None or not 0 <= c <= 1 << 20:
                raise _Reject
        if self.accs.setdefault(name, kind) != kind:
            raise _Reject
        return name, kind, value

    # -- expressions, as vectors --

    def expr(self, e: Any) -> str:
        if not isinstance(e, IfExpr) and self.type_of(e) not in (I64_TY, BOOL_TY, None):
            raise _Reject
        if isinstance(e, LitExpr):
            if e.kind == "bool":
                return "ZC_RV(-1)" if e.value else "ZC_RV(0)"
            v = _int_lit(e)
            if v is None or not -_MAX <= v <= _MAX:
                raise _Reject
            return f"ZC_RV(INT64_C({v}))"
        if isinstance(e, IdentExpr):
            return self._name(e.name)
        if isinstance(e, UnaryExpr):
            a = self.expr(e.operand)
            if e.op == "-":
                return f"((zc_rv)(-(zc_ru)({a})))"
            if e.op in ("!", "~"):
                return f"(~({a}))"
            raise _Reject
        if isinstance(e, TernaryExpr):
            return self._select(e.cond, e.then_expr, e.else_expr)
        if isinstance(e, IfExpr):
            if e.cond_inits or e.is_bare_decl_cond or e.else_branch is None:
                raise _Reject
            return self._select(e.cond, self._only_value(e.then_block), self._only_value(e.else_branch))
        if isinstance(e, BinExpr):
            return self._binary(e)
        raise _Reject

    def _only_value(self, branch: Any) -> Any:
        if not isinstance(branch, Block):
            return branch
        if branch.stmts or branch.tail_expr is None:
            raise _Reject
        return branch.tail_expr

    def _name(self, name: str) -> str:
        # the inner counter has no vector form, and may hide a local of the same name
        if self.inner is not None and name == self.inner.var and self.in_inner:
            raise _Reject
        if name == self.stmt.var:
            return "zc_item"
        if any(name == n for n, _ in self.lanes):
            return f"zl_{name}"
        if name in self.accs or self.lookup(name) is None:
            raise _Reject
        if name not in self.invariants:
            self.invariants.append(name)
        return f"ZC_RV(zi_{name})"

    def _select(self, cond: Any, a: Any, b: Any) -> str:
        c = self.expr(cond)
        # `x / m` where `x % m == 0` is a plain shift
        x = a
        if isinstance(x, Block):
            x = self._only_value(x)
        if (
            isinstance(x, BinExpr) and x.op == "/" and isinstance(x.left, IdentExpr)
            and _log2(_int_lit(x.right)) is not None
            and isinstance(cond, BinExpr) and cond.op == "==" and _int_lit(cond.right) == 0
            and isinstance(cond.left, BinExpr) and cond.left.op == "%"
            and isinstance(cond.left.left, IdentExpr) and cond.left.left.name == x.left.name
            and _int_lit(cond.left.right) == _int_lit(x.right)
        ):
            then = f"(({self.expr(x.left)}) >> {_log2(_int_lit(x.right))})"
        else:
            then = self.expr(a)
        return f"ZC_RSEL({c}, {then}, {self.expr(b)})"

    def _binary(self, e: Any) -> str:
        op = e.op
        if op in ("==", "!=") and _int_lit(e.right) == 0 and isinstance(e.left, BinExpr) and e.left.op == "%":
            s = _log2(_int_lit(e.left.right))
            if s is not None:
                return f"((({self.expr(e.left.left)}) & ZC_RV(INT64_C({(1 << s) - 1}))) {op} ZC_RV(0))"
        a = self.expr(e.left)
        if op in ("/", "%"):
            s = _log2(_int_lit(e.right))
            if s is None:
                raise _Reject
            low = (1 << s) - 1
            biased = f"((zc_rv)((zc_ru)({a}) + (zc_ru)((({a}) >> 63) & ZC_RV(INT64_C({low})))))"
            if op == "/":
                return f"({biased} >> {s})"
            return f"((zc_rv)((zc_ru)({a}) - (zc_ru)({biased} & ZC_RV(INT64_C({~low})))))"
        if op in ("<<", ">>"):
            s = _int_lit(e.right)
            if s is None or not 0 <= s < 64:
                raise _Reject
            return f"((zc_rv)((zc_ru)({a}) << {s}))" if op == "<<" else f"(({a}) >> {s})"
        if op in ("*", "*%"):
            for factor, other in ((e.right, e.left), (e.left, e.right)):
                c = _int_lit(factor)
                # a few shifts and adds beat the 64-bit vector multiply
                if c is not None and 0 < c < 1 << 62 and bin(c).count("1") <= 3:
                    v = self.expr(other)
                    parts = [f"((zc_ru)({v}) << {i})" for i in range(c.bit_length()) if c >> i & 1]
                    return f"((zc_rv)({' + '.join(parts)}))"
        b = self.expr(e.right)
        if op in ("+", "-", "*", "+%", "-%", "*%"):
            return f"((zc_rv)((zc_ru)({a}) {op[0]} (zc_ru)({b})))"
        if op in ("&", "|", "^", "==", "!=", "<", "<=", ">", ">="):
            return f"((zc_rv)(({a}) {op} ({b})))"
        if op in ("&&", "and"):
            return f"(({a}) & ({b}))"
        if op in ("||", "or"):
            return f"(({a}) | ({b}))"
        raise _Reject


def plan_refill_loop(
    stmt: ForStmt,
    name: str,
    lookup: Callable[[str], Optional[str]],
    type_of: Callable[[Any], Any],
) -> Optional[RefillLoop]:
    """The grouped version of `stmt` as a C function called `name`, or None."""
    loop = _Loop(stmt, lookup, type_of)
    try:
        loop.read_shape()
        return _write(loop, name)
    except (_Reject, _TooLarge):
        return None


def _write(loop: _Loop, name: str) -> RefillLoop:
    lane_names = [n for n, _ in loop.lanes]
    inits = [(n, loop.expr(init)) for n, init in loop.lanes]
    body: List[str] = []
    loop.in_inner = True
    for op, target, value in loop.ops:
        if op == "break":
            body.append(f"zlive &= ~({loop.expr(value)});")
        elif op == "set":
            body.append(f"zl_{target} = ZC_RSEL(zlive, {loop.expr(value)}, zl_{target});")
        else:
            body.append(f"za_{target} = (zc_rv)((zc_ru)za_{target} + (zc_ru)(({loop.expr(value)}) & zlive));")
    loop.in_inner = False
    post = [
        f"za_{target} = (zc_rv)((zc_ru)za_{target} + (zc_ru)(({loop.expr(value)}) & zdone));"
        for _, target, value in loop.post
    ]

    # How many rounds may run between two checks of the values.
    inner = loop.inner
    assert inner is not None
    steps = tuple(s for s in inner.body.stmts if not (isinstance(s, AssignStmt) and s.target.name in loop.accs))
    tail = inner.body.tail_expr
    probe = ForStmt(
        var=inner.var, start=inner.start, end=inner.end, span=inner.span, label=inner.label,
        body=Block(stmts=steps, tail_expr=tail, span=inner.body.span),
    )
    known = set(lane_names) | set(loop.invariants) | {loop.stmt.var}
    is_scalar = lambda e: loop.type_of(e) in (I64_TY, BOOL_TY)
    plan = plan_block_checks(probe, lambda n: n in known, is_scalar)
    if plan is None:
        raise _Reject
    bounds = dict(plan.bounds)

    # The initial values must not overflow either.
    walk = _Walk(probe, lambda n: n in known, is_scalar)
    env = {loop.stmt.var: _ENTRY_BOUND, **{n: _ENTRY_BOUND for n in loop.invariants}}
    for n, init in loop.lanes:
        env[n] = walk._expr(init, env)[0]

    checks = [f"zc_lo < zc_hi", f"(uint64_t)zc_hi - (uint64_t)zc_lo >= {_VECTORS}u * ZC_REFILL_W"]
    for v in ("zc_lo", "zc_hi"):
        checks.append(f"{v} >= -INT64_C({_ENTRY_BOUND}) && {v} <= INT64_C({_ENTRY_BOUND})")
    for n in loop.invariants:
        checks.append(f"zi_{n} >= -INT64_C({_ENTRY_BOUND}) && zi_{n} <= INT64_C({_ENTRY_BOUND})")
    accs = sorted(loop.accs)
    if loop.checked_step:
        for n in accs:
            if loop.accs[n] == "+":
                checks.append(
                    f"((uint64_t)INT64_MAX - (uint64_t)*zo_{n}) / UINT64_C({loop.checked_step}) "
                    f">= (uint64_t)zc_hi - (uint64_t)zc_lo"
                )

    params = ["int64_t zc_lo", "int64_t zc_hi"]
    params += [f"int64_t zi_{n}" for n in loop.invariants]
    params += [f"int64_t *zo_{n}" for n in accs]
    each = f"for (int zu = 0; zu < {_VECTORS}; ++zu)"
    out = [f"static ZC_REFILL_TARGET int {name}({', '.join(params)}) {{"]
    out += [f"    if (!({c})) return 0;" for c in checks]
    state = [f"zl_{n}" for n in lane_names] + [f"za_{n}" for n in accs] + ["zn", "zlive", "zocc", "zitem"]
    out += [f"    zc_rv s_{s}[{_VECTORS}] = {{ {{0}} }};" for s in state]
    load = [f"zc_rv {s} = s_{s}[zu];" for s in state]
    store = [f"s_{s}[zu] = {s};" for s in state]
    out.append("    int64_t zc_next = zc_lo;")
    out.append("    for (;;) {")
    # finished lanes add their results and take the next items
    out.append("        unsigned zany = 0u;")
    out.append(f"        {each} {{")
    out += [f"            {line}" for line in load]
    out.append("            zc_rv zdone = zocc & ~zlive;")
    out += [f"            {line}" for line in post]
    out.append("            zocc &= ~zdone;")
    out.append("            unsigned zfree = ZC_REFILL_MASK(~zocc);")
    out.append("            if (zfree != 0u && zc_next < zc_hi) {")
    out.append("                int64_t zitems[ZC_REFILL_W], ztake[ZC_REFILL_W] = { 0 };")
    out.append("                memcpy(zitems, &zitem, sizeof(zitems));")
    out.append("                do {")
    out.append("                    int zl = __builtin_ctz(zfree);")
    out.append("                    zfree &= zfree - 1u;")
    out.append("                    zitems[zl] = zc_next++;")
    out.append("                    ztake[zl] = -1;")
    out.append("                } while (zfree != 0u && zc_next < zc_hi);")
    out.append("                zc_rv zt;")
    out.append("                memcpy(&zitem, zitems, sizeof(zitems));")
    out.append("                memcpy(&zt, ztake, sizeof(ztake));")
    out.append("                zc_rv zc_item = zitem;")
    for n, init in inits:
        out.append(f"                zl_{n} = ZC_RSEL(zt, {init}, zl_{n});")
    out.append("                (void)zc_item;")
    out.append("                zocc |= zt;")
    out.append("                zlive |= zt;")
    out.append("                zn &= ~zt;")
    out.append("            }")
    out.append("            zany |= ZC_REFILL_MASK(zocc);")
    out += [f"            {line}" for line in store]
    out.append("        }")
    out.append("        if (zany == 0u) break;")
    # are the values small enough for another block of rounds?
    big = [
        f"(((zc_ru)s_zl_{n}[zu] + UINT64_C({bounds[n]})) > ((zc_ru){{0}} + UINT64_C({2 * bounds[n]})))"
        for n in lane_names
        if n in bounds
    ]
    if big:
        out.append("        zc_rv zbig = { 0 };")
        out.append(f"        {each} zbig |= (zc_rv)({' | '.join(big)}) & s_zlive[zu];")
        out.append("        if (ZC_REFILL_MASK(zbig) != 0u) return 0;")
    out.append(f"        for (int zr = 0; zr < {plan.rounds}; ++zr) {{")
    out.append(f"            {each} {{")
    out += [f"                {line}" for line in load]
    out.append("                zc_rv zc_item = zitem;")
    out.append("                (void)zc_item;")
    out.append(f"                zlive &= (zc_rv)(zn < ZC_RV(INT64_C({loop.rounds})));")
    out += [f"                {line}" for line in body]
    out.append("                zn -= zlive;")
    out += [f"                {line}" for line in store]
    out.append("            }")
    out.append("        }")
    out.append("    }")
    for n in accs:
        out.append(f"    for (int zu = 0; zu < {_VECTORS}; ++zu)")
        out.append(f"        for (int zl = 0; zl < ZC_REFILL_W; ++zl) *zo_{n} = (int64_t)((uint64_t)*zo_{n} + (uint64_t)s_za_{n}[zu][zl]);")
    out.append("    return 1;")
    out.append("}")
    function = "#ifdef ZC_REFILL_OK\n" + "\n".join(out) + "\n#endif"
    return RefillLoop(function, list(loop.invariants), accs)
