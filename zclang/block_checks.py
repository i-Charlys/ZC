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
    ContinueStmt,
    Expr,
    ExprStmt,
    ForStmt,
    IdentExpr,
    IfExpr,
    LetStmt,
    LitExpr,
    Stmt,
    TernaryExpr,
    UnaryExpr,
)

_MAX = (1 << 63) - 1
_MAX_BOUND = 1 << 62
# A bound below this would send ordinary values to the checked copy.
_MIN_USEFUL_BOUND = 1 << 32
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
            if bound < _MIN_USEFUL_BOUND:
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
        lo, hi = 0, _MAX_BOUND
        while lo < hi:
            mid = (lo + hi + 1) // 2
            if self._fits(group, mid, rounds):
                lo = mid
            else:
                hi = mid - 1
        return lo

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
