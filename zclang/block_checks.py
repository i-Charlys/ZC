"""One overflow test for several rounds of a loop.

A checked loop such as `x = if x % 2 == 0 { x / 2 } else { 3 * x + 1 }` tests every
operation, although a small `x` cannot reach the limit for many rounds. This module
computes, for a loop body made of scalar `i64` arithmetic, how large each variable may
be at the start of K rounds so that no operation in those rounds can overflow. The code
generator then emits the body twice: without tests when every variable is below its
bound, and unchanged otherwise. A program that overflows still traps at the same
operation, because the unchecked copy only runs where overflow is impossible.

Anything the analysis does not know (calls, arrays, inner loops, other types) rejects
the loop, which then keeps its ordinary checked form.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Callable, Dict, List, Optional, Set, Tuple

from zclang.ast import (
    AssignStmt,
    BinExpr,
    Block,
    BreakStmt,
    CastExpr,
    ContinueStmt,
    Expr,
    ExprStmt,
    FieldExpr,
    ForStmt,
    IdentExpr,
    IfExpr,
    IndexExpr,
    LetStmt,
    LitExpr,
    Stmt,
    TernaryExpr,
    UnaryExpr,
)

_MAX = (1 << 63) - 1
_MAX_BOUND_EXP = 62
# A bound below 2**32 would send ordinary values to the checked copy.
_MIN_USEFUL_EXP = 32
_ROUNDS = (64, 32, 16, 8)
_COMPARE = ("==", "!=", "<", "<=", ">", ">=", "&&", "||")


class _Reject(Exception):
    pass


class _TooLarge(Exception):
    pass


@dataclass(frozen=True)
class BlockPlan:
    rounds: int
    # (variable name, largest magnitude it may have when a block of rounds starts)
    bounds: Tuple[Tuple[str, int], ...]


def plan_block_checks(
    stmt: ForStmt,
    is_plain_i64_local: Callable[[str], bool],
    is_scalar_i64_or_bool: Callable[[Expr], bool],
) -> Optional[BlockPlan]:
    """Return how to version `stmt`, or None when it must stay as it is."""
    if stmt.inclusive or stmt.body.tail_expr is not None and not isinstance(stmt.body.tail_expr, IfExpr):
        return None
    try:
        walk = _Walk(stmt, is_plain_i64_local, is_scalar_i64_or_bool)
        walk.collect()
    except _Reject:
        return None
    if not walk.has_checked_op:
        return None
    for rounds in _ROUNDS:
        bounds: Dict[str, int] = {}
        for group in walk.groups():
            bound = walk.largest_bound(group, rounds)
            if not bound:
                break
            for name in group:
                bounds[name] = bound
        else:
            return BlockPlan(rounds, tuple(sorted(bounds.items())))
    return None


class _Walk:
    def __init__(
        self,
        stmt: ForStmt,
        is_plain_i64_local: Callable[[str], bool],
        is_scalar_i64_or_bool: Callable[[Expr], bool],
    ) -> None:
        self.stmt = stmt
        self.is_outer = is_plain_i64_local
        self.is_scalar = is_scalar_i64_or_bool
        self.outer: Set[str] = set()  # variables declared outside the body that it uses
        self.inner: Set[str] = set()  # variables declared by the body
        self.links: List[Set[str]] = []
        self.has_checked_op = False

    def collect(self) -> None:
        try:
            self._block(self.stmt.body, {})
        except _TooLarge:
            raise _Reject from None

    def groups(self) -> List[List[str]]:
        """Variables that feed one another share a bound; the others get their own."""
        parent = {name: name for name in self.outer}

        def find(n: str) -> str:
            while parent[n] != n:
                parent[n] = parent[parent[n]]
                n = parent[n]
            return n

        # a variable declared in the body carries its sources with it
        merged: List[Set[str]] = []
        for link in self.links:
            link = set(link)
            rest = []
            for other in merged:
                if other & link:
                    link |= other
                else:
                    rest.append(other)
            merged = rest + [link]
        for link in merged:
            names = [n for n in link if n in parent]
            for n in names[1:]:
                parent[find(n)] = find(names[0])
        out: Dict[str, List[str]] = {}
        for n in sorted(self.outer):
            out.setdefault(find(n), []).append(n)
        return list(out.values())

    def largest_bound(self, group: List[str], rounds: int) -> int:
        """Largest useful power of two the group may start from, or 0."""
        # a power of two is precise enough, and this runs for every loop compiled
        lo, hi = _MIN_USEFUL_EXP - 1, _MAX_BOUND_EXP
        while lo < hi:
            mid = (lo + hi + 1) // 2
            if self._fits(group, 1 << mid, rounds):
                lo = mid
            else:
                hi = mid - 1
        return 1 << lo if lo >= _MIN_USEFUL_EXP else 0

    def _fits(self, group: List[str], bound: int, rounds: int) -> bool:
        # variables outside the group are zero here: their own group checks them
        env = {name: (bound if name in group else 0) for name in self.outer}
        if self.stmt.var in env:
            env[self.stmt.var] += rounds if self.stmt.var in group else 0
        try:
            for _ in range(rounds):
                self._block(self.stmt.body, env)
        except _TooLarge:
            return False
        return True

    # -- abstract evaluation: every value is an upper bound of its magnitude --

    def _block(self, block: Block, env: Dict[str, int]) -> int:
        for s in block.stmts:
            self._stmt(s, env)
        if block.tail_expr is None:
            return 0
        return self._expr(block.tail_expr, env)[0]

    def _stmt(self, s: Stmt, env: Dict[str, int]) -> None:
        if isinstance(s, (BreakStmt, ContinueStmt)):
            if s.label is not None and s.label != self.stmt.label:
                raise _Reject
            return
        if isinstance(s, ExprStmt):
            self._expr(s.expr, env)
            return
        if isinstance(s, LetStmt):
            name = getattr(s.bind, "name", None)
            if not isinstance(name, str) or s.attrs or s.init is None:
                raise _Reject
            if name in self.outer or self.is_outer(name):
                raise _Reject  # shadowing would confuse the two
            value, used = self._expr(s.init, env)
            self.inner.add(name)
            self.links.append(used | {name})
            env[name] = max(env.get(name, 0), value)
            return
        if isinstance(s, AssignStmt):
            if not isinstance(s.target, IdentExpr) or s.op not in (None, "=", "+", "-", "*", "+=", "-=", "*="):
                raise _Reject
            name = s.target.name
            if name == self.stmt.var:
                raise _Reject
            self._read(name)
            value, used = self._expr(s.value, env)
            if s.op not in (None, "="):
                value = self._apply(s.op[0], env.get(name, 0), value)
            self.links.append(used | {name})
            # never lower a bound: `break` and `continue` leave from the middle
            env[name] = max(env.get(name, 0), value)
            return
        raise _Reject

    def _read(self, name: str) -> None:
        if name in self.inner:
            return
        if name != self.stmt.var and not self.is_outer(name):
            raise _Reject
        self.outer.add(name)

    def _apply(self, op: str, a: int, b: int) -> int:
        self.has_checked_op = True
        value = a * b if op == "*" else a + b
        if value > _MAX:
            raise _TooLarge
        return value

    def _expr(self, e: Expr, env: Dict[str, int]) -> Tuple[int, Set[str]]:
        if not isinstance(e, IfExpr) and not self.is_scalar(e):
            raise _Reject
        if isinstance(e, LitExpr):
            if e.kind == "bool":
                return 1, set()
            if e.kind != "int" or not isinstance(e.value, int) or abs(e.value) > _MAX:
                raise _Reject
            return abs(e.value), set()
        if isinstance(e, IdentExpr):
            self._read(e.name)
            return env.get(e.name, 0), {e.name}
        if isinstance(e, UnaryExpr):
            if e.op not in ("-", "!"):
                raise _Reject
            return self._expr(e.operand, env)
        if isinstance(e, BinExpr):
            a, ua = self._expr(e.left, env)
            b, ub = self._expr(e.right, env)
            used = ua | ub
            if e.op in ("+", "-", "*"):
                self.links.append(used)
                return self._apply(e.op, a, b), used
            if e.op in _COMPARE:
                return 1, set()
            # the remaining operators need a constant that makes them safe
            c = e.right.value if isinstance(e.right, LitExpr) and e.right.kind == "int" else None
            if not isinstance(c, int):
                raise _Reject
            if e.op == "/" and c > 0:
                return a // c, used
            if e.op == "%" and c > 0:
                return min(a, c - 1), used
            if e.op == "&" and c >= 0:
                return c, used
            if e.op == ">>" and 0 <= c < 64:
                return a, used
            raise _Reject
        if isinstance(e, TernaryExpr):
            self._expr(e.cond, env)
            a, ua = self._expr(e.then_expr, env)
            b, ub = self._expr(e.else_expr, env)
            return max(a, b), ua | ub
        if isinstance(e, IfExpr):
            if e.cond_inits or e.is_bare_decl_cond:
                raise _Reject
            self._expr(e.cond, env)
            results = []
            branches = [e.then_block, e.else_branch]
            states = []
            for branch in branches:
                state = dict(env)
                if isinstance(branch, Block):
                    results.append(self._block(branch, state))
                elif branch is not None:
                    results.append(self._expr(branch, state)[0])
                states.append(state)
            for state in states:
                for name, value in state.items():
                    env[name] = max(env.get(name, 0), value)
            used = set().union(*(_idents(b) for b in branches if b is not None))
            return max(results, default=0), used
        raise _Reject


def _idents(node: object) -> Set[str]:
    if isinstance(node, IdentExpr):
        return {node.name}
    out: Set[str] = set()
    if isinstance(node, tuple):
        for item in node:
            out |= _idents(item)
    elif hasattr(node, "__dataclass_fields__"):
        for field in node.__dataclass_fields__:
            if field != "span":
                out |= _idents(getattr(node, field))
    return out


# -- one test before a whole loop ------------------------------------------------
#
# A loop over an array cannot be split into tested blocks as above, but its index
# arithmetic and counters grow slowly: if the range and the variables it reads are
# below 2**31 when it starts, no such operation can overflow, however long it runs.

ENTRY_BOUND = 1 << 31
_TRIPS = 1 << 32
_UNKNOWN = 1 << 70
_NARROW = {"u8": 1 << 8, "u16": 1 << 16, "u32": 1 << 32, "i8": 1 << 7, "i16": 1 << 15, "i32": 1 << 31}


@dataclass(frozen=True)
class EntryProof:
    names: Tuple[str, ...]  # `i64` locals to compare with ENTRY_BOUND before the loop
    proven: Tuple[int, ...]  # ids of the operations that then cannot overflow


def prove_at_entry(
    stmt: ForStmt,
    plain_int_local: Callable[[str], Optional[str]],
    type_name: Callable[[Expr], Optional[str]],
) -> Optional[EntryProof]:
    """`plain_int_local` gives the type name of an integer or bool local, else None.
    `type_name` gives a primitive type name, "array" for arrays and slices, else None."""
    if stmt.inclusive:
        return None
    walk = _Entry(stmt, plain_int_local, type_name)
    try:
        walk.run()
    except _Reject:
        return None
    if not walk.indexes or not walk.worth_it:
        return None
    return EntryProof(tuple(sorted(walk.names)), tuple(sorted(walk.proven)))


class _Entry:
    def __init__(self, stmt, plain_int_local, type_name) -> None:
        self.stmt = stmt
        self.local = plain_int_local
        self.type_name = type_name
        self.mutated: Dict[str, int] = {}  # outer variable -> bound during the loop
        self.steps: Dict[str, int] = {}
        self.step_names: Dict[str, Set[str]] = {}
        self.indexes = False
        self.worth_it = False
        self.names: Set[str] = set()
        self.proven: Set[int] = set()

    def run(self) -> None:
        # first pass: how much each assigned variable can move per iteration
        assigned = _assigned_names(self.stmt.body)
        if self.stmt.var in assigned:
            raise _Reject
        outer = {n for n in assigned if self.local(n) is not None}
        self.mutated = {n: _UNKNOWN for n in outer}
        self.steps = {n: 0 for n in outer}
        self.step_names = {n: set() for n in outer}
        self.recording = False
        self._block(self.stmt.body, {})
        for n in outer:
            step = self.steps[n]
            if self.local(n) == "i64" and step <= 1 << 29:
                self.mutated[n] = ENTRY_BOUND + _TRIPS * step
        # second pass: which operations stay in range under those bounds
        self.recording = True
        self._block(self.stmt.body, {})

    def _block(self, block: Block, env: Dict[str, Tuple[int, Set[str]]]) -> Tuple[int, Set[str]]:
        for s in block.stmts:
            self._stmt(s, env)
        if block.tail_expr is None:
            return 0, set()
        return self._expr(block.tail_expr, env)

    def _stmt(self, s: Stmt, env) -> None:
        if isinstance(s, (BreakStmt, ContinueStmt)):
            return
        if isinstance(s, ExprStmt):
            self._expr(s.expr, env)
            return
        if isinstance(s, IfExpr):
            self._expr(s, env)
            return
        if isinstance(s, LetStmt):
            name = getattr(s.bind, "name", None)
            if not isinstance(name, str) or s.attrs or s.init is None:
                raise _Reject
            if name == self.stmt.var or self.local(name) is not None:
                raise _Reject
            value = self._expr(s.init, env)
            env[name] = (_UNKNOWN, set()) if name in _assigned_names(self.stmt.body) else value
            return
        if isinstance(s, AssignStmt):
            self._assign(s, env)
            return
        raise _Reject

    def _assign(self, s: AssignStmt, env) -> None:
        target = s.target
        op = None if s.op in (None, "=") else s.op.rstrip("=")
        if not isinstance(target, IdentExpr):
            self._place(target, env)
            self._expr(s.value, env)
            return
        name = target.name
        if name not in self.mutated:
            if name not in env:
                raise _Reject  # assigns something this analysis cannot see
            self._expr(s.value, env)
            return
        # `v = v + e`, `v += e` move `v` by at most |e|
        delta, value = None, s.value
        if op in ("+", "-"):
            delta = value
        elif op is None and isinstance(value, BinExpr) and value.op in ("+", "-"):
            if isinstance(value.left, IdentExpr) and value.left.name == name:
                delta = value.right
        bound, used = self._expr(value, env)
        if not self.recording:
            if delta is None:
                self.steps[name] = _UNKNOWN
            else:
                step, step_names = self._expr(delta, env)
                self.steps[name] += step
                self.step_names[name] |= step_names
        elif op is not None and delta is not None and self.local(name) == "i64":
            step, step_names = self._expr(delta, env)
            if self.mutated[name] + step <= _MAX:
                self._prove(s, {name} | self.step_names[name] | step_names)

    def _place(self, e: Expr, env) -> None:
        if isinstance(e, IndexExpr):
            self.indexes = True
            self._expr(e.index, env)
            self._place(e.target, env)
        elif isinstance(e, FieldExpr):
            self._place(e.target, env)
        elif not isinstance(e, IdentExpr):
            raise _Reject

    def _prove(self, node: object, names: Set[str]) -> None:
        self.proven.add(id(node))
        self.names |= {n for n in names if n != self.stmt.var and self.local(n) == "i64"}
        if names - {self.stmt.var}:
            self.worth_it = True

    def _expr(self, e: Expr, env) -> Tuple[int, Set[str]]:
        if isinstance(e, LitExpr):
            if e.kind == "int" and isinstance(e.value, int):
                return abs(e.value), set()
            return (1, set()) if e.kind == "bool" else (_UNKNOWN, set())
        if isinstance(e, IdentExpr):
            name = e.name
            if name == self.stmt.var:
                return ENTRY_BOUND, {name}
            if name in env:
                return env[name]
            ty = self.local(name)
            if name in self.mutated:
                return self.mutated[name], {name} | self.step_names[name]
            if ty in _NARROW:
                return _NARROW[ty], set()
            if ty == "i64":
                return ENTRY_BOUND, {name}
            return _UNKNOWN, set()
        if isinstance(e, IndexExpr):
            self._place(e, env)
            return _NARROW.get(self.type_name(e) or "", _UNKNOWN), set()
        if isinstance(e, FieldExpr):
            self._place(e, env)
            if e.field == "len" and self.type_name(e.target) == "array":
                return 1 << 32, set()
            return _NARROW.get(self.type_name(e) or "", _UNKNOWN), set()
        if isinstance(e, CastExpr):
            bound, used = self._expr(e.expr, env)
            source = self.type_name(e.expr)
            if source in _NARROW:
                bound = min(bound, _NARROW[source])
            elif source not in ("i64", "bool"):
                bound = _UNKNOWN
            return bound, used
        if isinstance(e, UnaryExpr):
            if e.op not in ("-", "!", "~", "+"):
                raise _Reject
            bound, used = self._expr(e.operand, env)
            return (bound + 1 if e.op == "~" else bound), used
        if isinstance(e, BinExpr):
            a, ua = self._expr(e.left, env)
            b, ub = self._expr(e.right, env)
            used = ua | ub
            if e.op in _COMPARE or e.op in ("and", "or"):
                return 1, set()
            if e.op in ("+", "-", "*"):
                value = a * b if e.op == "*" else a + b
                if value > _MAX:
                    return _UNKNOWN, used
                if self.recording and self.type_name(e) == "i64":
                    self._prove(e, used)
                return value, used
            c = e.right.value if isinstance(e.right, LitExpr) and e.right.kind == "int" else None
            if e.op == "%":
                return min(a, b), used
            if e.op == "/":
                return (a // c if c and c > 0 else a), used
            if e.op == "&" and c is not None and c >= 0:
                return c, used
            if e.op == ">>":
                return a, used
            return _UNKNOWN, used
        if isinstance(e, TernaryExpr):
            self._expr(e.cond, env)
            a, ua = self._expr(e.then_expr, env)
            b, ub = self._expr(e.else_expr, env)
            return max(a, b), ua | ub
        if isinstance(e, IfExpr):
            if e.cond_inits or e.is_bare_decl_cond:
                raise _Reject
            self._expr(e.cond, env)
            results = [(0, set())]
            for branch in (e.then_block, e.else_branch):
                if isinstance(branch, Block):
                    results.append(self._block(branch, dict(env)))
                elif branch is not None:
                    results.append(self._expr(branch, env))
            return max(r[0] for r in results), set().union(*(r[1] for r in results))
        raise _Reject


def _assigned_names(node: object) -> Set[str]:
    out: Set[str] = set()
    if isinstance(node, AssignStmt) and isinstance(node.target, IdentExpr):
        out.add(node.target.name)
    if isinstance(node, tuple):
        for item in node:
            out |= _assigned_names(item)
    elif hasattr(node, "__dataclass_fields__"):
        for field in node.__dataclass_fields__:
            if field != "span":
                out |= _assigned_names(getattr(node, field))
    return out
