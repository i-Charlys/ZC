"""Exact whole-function value ranges for integer *counter* variables.

A counter is a local ``name := <int const>`` whose only mutations in the whole
function are ``name += k`` / ``name -= k`` / ``name = name + k`` with ``k`` a
non-negative integer constant.  If every mutation site is nested only inside
``for`` loops with constant bounds, the number of executions of each site per
function call is bounded by the product of the enclosing trip counts, so::

    init - sum(dec_k * trips) <= name <= init + sum(inc_k * trips)

holds at *every* program point of every call.  The code generator uses this to
drop overflow checks on ``count += 1`` style statements (the most common
reduction in real code), which also unblocks GCC/Clang vectorization.

The analysis is fail-closed: any construct it does not understand (address-of,
closures, while loops around a mutation, shadowing, pattern binders with the
same name, non-constant loop bounds, ...) disqualifies the variable.
"""

from __future__ import annotations

import dataclasses
from typing import Callable, Dict, Optional, Set, Tuple

from .ast import (
    AssignStmt,
    BinExpr,
    CallExpr,
    ClosureExpr,
    CondInit,
    ForStmt,
    IdentBind,
    IdentExpr,
    LetStmt,
    LitExpr,
    Param,
    UnaryExpr,
    VarPat,
    WhileStmt,
    ClosureParam,
    ComptimeBlockExpr,
    ForEachStmt,
    ParallelExpr,
    ParForStmt,
    ParReduceExpr,
    RawBlockExpr,
)

_UNBOUNDED_NODES = (WhileStmt, ForEachStmt, ParForStmt, ParallelExpr, ParReduceExpr, ClosureExpr, ComptimeBlockExpr)

_MAX_TRIPS = 1 << 62


def _children(node: object):
    if isinstance(node, (tuple, list)):
        for x in node:
            yield x
        return
    if dataclasses.is_dataclass(node) and not isinstance(node, type):
        for f in dataclasses.fields(node):
            v = getattr(node, f.name, None)
            if isinstance(v, (tuple, list)) or (dataclasses.is_dataclass(v) and not isinstance(v, type)):
                yield v


def _lit_int(e: object) -> Optional[int]:
    if isinstance(e, LitExpr) and e.kind in ("int", "byte") and isinstance(e.value, int) and not isinstance(e.value, bool):
        return e.value
    return None


def compute_counter_ranges(
    params: Tuple[Param, ...],
    body: object,
    const_eval: Callable[[object], Optional[int]],
    is_arg_mut: Optional[Callable[[CallExpr, int], bool]] = None,
) -> Dict[str, Tuple[int, int]]:
    """Return ``{name: (lo, hi)}`` for provable counters in ``body``."""
    binders: Dict[str, int] = {}
    for p in params:
        binders[p.name] = binders.get(p.name, 0) + 2  # params are never counters
    inits: Dict[str, int] = {}
    bad: Set[str] = set()

    def _bind(name: str) -> None:
        binders[name] = binders.get(name, 0) + 1

    def scan_binders(node: object) -> None:
        if isinstance(node, LetStmt) and isinstance(node.bind, IdentBind):
            _bind(node.bind.name)
            iv = _lit_int(node.init) if node.init is not None else None
            if iv is None or node.is_const or node.is_uninit:
                bad.add(node.bind.name)
            else:
                inits[node.bind.name] = iv
            for c in (node.type_expr, node.init):
                if c is not None:
                    scan_binders(c)
            return
        if isinstance(node, (ForStmt, ForEachStmt, ParForStmt, ParReduceExpr)):
            _bind(node.var)
            bad.add(node.var)
        elif isinstance(node, (CondInit, VarPat, ClosureParam, IdentBind)):
            nm = getattr(node, "name", None)
            if isinstance(nm, str):
                _bind(nm)
                bad.add(nm)
        for c in _children(node):
            scan_binders(c)

    scan_binders(body)
    cands = {n for n, v in inits.items() if binders.get(n, 0) == 1 and n not in bad}
    if not cands:
        return {}
    local_names = set(binders)

    def trips(fs: ForStmt) -> Optional[int]:
        for e in (fs.start, fs.end):
            if isinstance(e, IdentExpr) and e.name in local_names:
                return None
        s = _lit_int(fs.start)
        if s is None:
            s = const_eval(fs.start)
        t = _lit_int(fs.end)
        if t is None:
            t = const_eval(fs.end)
        if s is None or t is None:
            return None
        n = t - s + (1 if fs.inclusive else 0)
        return max(0, n)

    inc: Dict[str, int] = {n: 0 for n in cands}
    dec: Dict[str, int] = {n: 0 for n in cands}

    def step_of(st: AssignStmt, name: str) -> Optional[Tuple[int, int]]:
        if st.op in ("+", "-"):
            k = _lit_int(st.value)
            if k is None or k < 0:
                return None
            return (k, 0) if st.op == "+" else (0, k)
        if st.op is None and isinstance(st.value, BinExpr) and st.value.op in ("+", "-"):
            l, r = st.value.left, st.value.right
            if isinstance(l, IdentExpr) and l.name == name:
                k = _lit_int(r)
                if k is not None and k >= 0:
                    return (k, 0) if st.value.op == "+" else (0, k)
            if st.value.op == "+" and isinstance(r, IdentExpr) and r.name == name:
                k = _lit_int(l)
                if k is not None and k >= 0:
                    return (k, 0)
        return None

    def _drop_mentions(node: object) -> None:
        if isinstance(node, IdentExpr):
            cands.discard(node.name)
        for c in _children(node):
            _drop_mentions(c)

    def walk(node: object, mult: Optional[int]) -> None:
        if isinstance(node, AssignStmt):
            tgt = node.target
            if isinstance(tgt, IdentExpr) and tgt.name in cands:
                stp = step_of(node, tgt.name)
                if stp is None or mult is None:
                    cands.discard(tgt.name)
                else:
                    inc[tgt.name] += stp[0] * mult
                    dec[tgt.name] += stp[1] * mult
                walk(node.value, mult)
                return
        if isinstance(node, CallExpr):
            for pidx, arg in enumerate(node.args):
                if isinstance(arg, IdentExpr):
                    if is_arg_mut is None or is_arg_mut(node, pidx):
                        cands.discard(arg.name)
        if isinstance(node, UnaryExpr) and node.op not in ("-", "!", "~"):
            # `&x`, `&mut x`, `*x`, ... : any non-value use disqualifies.
            if isinstance(node.operand, IdentExpr):
                cands.discard(node.operand.name)
        if isinstance(node, RawBlockExpr):
            _drop_mentions(node)
            return
        if isinstance(node, _UNBOUNDED_NODES):
            for c in _children(node):
                walk(c, None)
            return
        if isinstance(node, ForStmt):
            walk(node.start, mult)
            walk(node.end, mult)
            t = trips(node)
            m2 = None if (t is None or mult is None) else mult * t
            if m2 is not None and m2 > _MAX_TRIPS:
                m2 = None
            walk(node.body, m2)
            return
        for c in _children(node):
            walk(c, mult)

    walk(body, 1)
    out: Dict[str, Tuple[int, int]] = {}
    for n in cands:
        out[n] = (inits[n] - dec[n], inits[n] + inc[n])
    return out


def find_loop_local_counters(
    body: object,
    iv_name: str,
    const_eval: Callable[[object], Optional[int]],
    is_arg_mut: Optional[Callable[[CallExpr, int], bool]] = None,
) -> Dict[str, Tuple[int, int, Set[int]]]:
    """Return ``{name: (max_inc_per_iter, max_dec_per_iter, stmt_or_expr_ids)}`` for
    variables whose only mutations inside ``body`` are ``+= k`` / ``-= k`` (constant ``k >= 0``)
    and that are not shadowed or taken by mutable reference inside ``body``.
    """
    shadowed: Set[str] = {iv_name}

    def scan_shadow(node: object) -> None:
        if isinstance(node, LetStmt) and isinstance(node.bind, IdentBind):
            shadowed.add(node.bind.name)
        elif isinstance(node, (ForStmt, ForEachStmt, ParForStmt, ParReduceExpr)):
            shadowed.add(node.var)
        elif isinstance(node, (CondInit, VarPat, ClosureParam)):
            nm = getattr(node, "name", None)
            if isinstance(nm, str):
                shadowed.add(nm)
        for c in _children(node):
            scan_shadow(c)

    scan_shadow(body)

    bad: Set[str] = set(shadowed)
    stats: Dict[str, Tuple[int, int, Set[int]]] = {}

    def step_of(st: AssignStmt, name: str) -> Optional[Tuple[int, int, int]]:
        if st.op in ("+", "-"):
            k = _lit_int(st.value)
            if k is None or k < 0:
                return None
            return (k, 0, id(st)) if st.op == "+" else (0, k, id(st))
        if st.op is None and isinstance(st.value, BinExpr) and st.value.op in ("+", "-"):
            l, r = st.value.left, st.value.right
            if isinstance(l, IdentExpr) and l.name == name:
                k = _lit_int(r)
                if k is not None and k >= 0:
                    return (k, 0, id(st.value)) if st.value.op == "+" else (0, k, id(st.value))
            if st.value.op == "+" and isinstance(r, IdentExpr) and r.name == name:
                k = _lit_int(l)
                if k is not None and k >= 0:
                    return (k, 0, id(st.value))
        return None

    def trips(fs: ForStmt) -> Optional[int]:
        s = _lit_int(fs.start)
        if s is None:
            s = const_eval(fs.start)
        t = _lit_int(fs.end)
        if t is None:
            t = const_eval(fs.end)
        if s is None or t is None:
            return None
        return max(0, t - s + (1 if fs.inclusive else 0))

    def _drop_mentions(node: object) -> None:
        if isinstance(node, IdentExpr):
            bad.add(node.name)
        for c in _children(node):
            _drop_mentions(c)

    def walk(node: object, mult: Optional[int]) -> None:
        if isinstance(node, AssignStmt):
            tgt = node.target
            if isinstance(tgt, IdentExpr):
                if tgt.name not in bad:
                    stp = step_of(node, tgt.name)
                    if stp is None or mult is None:
                        bad.add(tgt.name)
                    else:
                        ci, cd, ids = stats.get(tgt.name, (0, 0, set()))
                        ids.add(stp[2])
                        stats[tgt.name] = (ci + stp[0] * mult, cd + stp[1] * mult, ids)
                walk(node.value, mult)
                return
            _drop_mentions(tgt)
            walk(node.value, mult)
            return
        if isinstance(node, CallExpr):
            for pidx, arg in enumerate(node.args):
                if isinstance(arg, IdentExpr) and (is_arg_mut is None or is_arg_mut(node, pidx)):
                    bad.add(arg.name)
        if isinstance(node, UnaryExpr) and node.op not in ("-", "!", "~"):
            if isinstance(node.operand, IdentExpr):
                bad.add(node.operand.name)
        if isinstance(node, RawBlockExpr):
            _drop_mentions(node)
            return
        if isinstance(node, _UNBOUNDED_NODES):
            for c in _children(node):
                walk(c, None)
            return
        if isinstance(node, ForStmt):
            walk(node.start, mult)
            walk(node.end, mult)
            t = trips(node)
            m2 = None if (t is None or mult is None) else mult * t
            if m2 is not None and m2 > _MAX_TRIPS:
                m2 = None
            walk(node.body, m2)
            return
        for c in _children(node):
            walk(c, mult)

    walk(body, 1)
    return {
        n: v
        for n, v in stats.items()
        if n not in bad and (v[0] > 0 or v[1] > 0) and v[0] <= _MAX_TRIPS and v[1] <= _MAX_TRIPS
    }
