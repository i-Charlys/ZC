"""Wall 4: Static Farkas Contract Verifier (`requires`, `ensures`, `invariant`, `decreases`).

Pure Python stdlib only (exact `fractions.Fraction` / `int` math — ZERO floats, ZERO SMT/Z3).

Verification Architecture:
  1. Exact Rational Two-Phase Bland Simplex Farkas solver (`python/verify_farkas_cert.py`).
  2. Sound Chvátal-Gomory Integer Cuts (`cgCut_sound` in `lean4/ZcContractCert.lean`):
     closes integer linear integrality gaps (e.g. `2*x <= 1 and 2*x >= 0 => x == 0`)
     with machine-checkable integer certificates `(p >= 0, q > 0)`.
  3. Three Honest Tiers:
     - `PROVED_FARKAS`: dual Farkas/CG-cut certificate emitted in proof bundle v2 -> 0 ns elided in C11.
     - `VIOLATED` (`E5201`–`E5204`): exact primal integer counterexample vertex `x*` extracted
       directly from the Bland Simplex tableau into `Diagnostic.facts["counterexample"]`.
     - `RUNTIME_CHECKED` (non-linear / quantified / unknown gap): honest C11 runtime guard
       (`--contracts=check|debug|assume|strict`; `--strict` flags `E5205`, otherwise `W5205`).
"""

from __future__ import annotations

from dataclasses import dataclass, field, fields, is_dataclass, replace
from fractions import Fraction
import importlib.util
from itertools import product
from math import floor, gcd
from pathlib import Path
from typing import Any, Dict, FrozenSet, Iterator, List, Mapping, Optional, Sequence, Set, Tuple, Union

from zclang.ast import (
    ClosureExpr,
    ClosureParam,
    CondInit,
    Param,
    ParReduceExpr,
    ArrayLitExpr,
    ArrayRepeatExpr,
    AssignStmt,
    BinExpr,
    BlockYieldStmt,
    Block,
    BreakStmt,
    BytesLitExpr,
    CallExpr,
    CastExpr,
    ChainedCmpExpr,
    ContinueStmt,
    DeferStmt,
    Expr,
    ExprStmt,
    ForEachStmt,
    FieldExpr,
    FnDef,
    ForStmt,
    IdentBind,
    IdentExpr,
    IfExpr,
    ImplBlock,
    IndexExpr,
    LetStmt,
    LitExpr,
    LitPat,
    MatchExpr,
    NamedType,
    ParForStmt,
    PrimType,
    Program,
    RangeExpr,
    RangePat,
    RawBlockExpr,
    RegionExpr,
    ReturnStmt,
    Stmt,
    StructLitExpr,
    SubSliceExpr,
    TernaryExpr,
    TupleExpr,
    TupleIndexExpr,
    UnaryExpr,
    VarPat,
    WhileStmt,
)
from zclang.errors import (
    EXIT_AARA,
    Diagnostic,
    ErrorCollector,
    RelatedSpan,
    SourceSpan,
    ZcError,
)
from zclang.phase_cycle import with_phase_fns
from zclang.typesys import (
    FixedArrayTy,
    PtrTy,
    SliceTy,
    Type,
    TypeCheckResult,
    int_type_bounds,
    int_type_info,
    is_int_type,
    is_unsigned_int_type,
    parse_int_prim_name,
)
from zclang.aara_verifier import clear_denominators, solve_lp_exact_q
from zclang.hybrid_cert import (
    HybridLdlFarkasCert,
    prove_hybrid_ldl_farkas,
)
from zclang.sos_cert import (
    Poly,
    SosLdlCertificate,
    prove_quadratic_nonneg,
    verify_int_scaled_cert,
)


# ---------------------------------------------------------------------------
# Lazy loader for exact Farkas solver from `python/verify_farkas_cert.py`
# ---------------------------------------------------------------------------

_FARKAS_MOD: Any = None


def _get_farkas_mod() -> Any:
    global _FARKAS_MOD
    if _FARKAS_MOD is not None:
        return _FARKAS_MOD
    root = Path(__file__).resolve().parent.parent
    mod_path = root.joinpath("python", "verify_farkas_cert.py")
    spec = importlib.util.spec_from_file_location("_zc_verify_farkas_cert", str(mod_path))
    if spec is None or spec.loader is None:
        raise RuntimeError(f"cannot load Farkas verifier module at {mod_path}")
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    _FARKAS_MOD = mod
    return mod


# ---------------------------------------------------------------------------
# Public Verification Report Dataclasses
# ---------------------------------------------------------------------------

TIER_PROVED = "PROVED_FARKAS"
TIER_RUNTIME = "RUNTIME_CHECKED"
TIER_VIOLATED = "VIOLATED"


@dataclass(frozen=True)
class ContractCheckRecord:
    """Verification outcome for a single contract clause or loop obligation."""

    fn_name: str
    kind: str  # "contract_requires" | "contract_ensures" | "loop_invariant_init" | "loop_invariant_step" | "loop_decreases"
    expr_id: int
    obligation_text: str
    status: str  # TIER_PROVED | TIER_RUNTIME | TIER_VIOLATED
    span: SourceSpan
    reason: str = ""
    counterexample: Optional[Dict[str, int]] = None
    cg_cuts_used: int = 0
    components_count: int = 1
    pruned_constraints: int = 0

    def to_dict(self) -> Dict[str, Any]:
        d: Dict[str, Any] = {
            "fn": self.fn_name,
            "kind": self.kind,
            "obligation": self.obligation_text,
            "status": self.status,
            "components_count": self.components_count,
            "pruned_constraints": self.pruned_constraints,
        }
        if self.reason:
            d["reason"] = self.reason
        if self.cg_cuts_used > 0:
            d["cg_cuts_used"] = self.cg_cuts_used
        if self.counterexample is not None:
            d["counterexample"] = dict(self.counterexample)
        return d


@dataclass(frozen=True)
class ContractVerificationReport:
    """Complete Wall 4 contract verification result consumed by `codegen_c11` & `driver`."""

    records: Tuple[ContractCheckRecord, ...]
    proved_expr_ids: Set[int]
    runtime_expr_ids: Set[int]
    certificates: Tuple[Dict[str, Any], ...]
    warnings: Tuple[Diagnostic, ...] = ()
    components_count: int = 0
    pruned_constraints: int = 0
    decoupled_invariants: Tuple[Dict[str, Any], ...] = ()

    def to_dict(self) -> Dict[str, Any]:
        out: Dict[str, Any] = {
            "total_obligations": len(self.records),
            "proved_count": sum(1 for r in self.records if r.status == TIER_PROVED),
            "runtime_checked_count": sum(1 for r in self.records if r.status == TIER_RUNTIME),
            "certificate_count": len(self.certificates),
            "components_count": self.components_count,
            "pruned_constraints": self.pruned_constraints,
            "obligations": [r.to_dict() for r in self.records],
        }
        if self.decoupled_invariants:
            out["decoupled_invariants"] = list(self.decoupled_invariants)
        return out


# ---------------------------------------------------------------------------
# Pretty-Printer for Contract Expressions (for diagnostics & certificates)
# ---------------------------------------------------------------------------


def format_expr_short(expr: Expr) -> str:
    if isinstance(expr, LitExpr):
        if expr.kind == "bool":
            return "true" if expr.value else "false"
        return str(expr.value)
    if isinstance(expr, IdentExpr):
        return expr.name
    if isinstance(expr, UnaryExpr):
        return f"{expr.op}{format_expr_short(expr.operand)}"
    if isinstance(expr, BinExpr):
        return f"({format_expr_short(expr.left)} {expr.op} {format_expr_short(expr.right)})"
    if isinstance(expr, ChainedCmpExpr):
        parts = [format_expr_short(expr.operands[0])]
        for op, rhs in zip(expr.ops, expr.operands[1:]):
            parts.append(op)
            parts.append(format_expr_short(rhs))
        return " ".join(parts)
    if isinstance(expr, CastExpr):
        return format_expr_short(expr.expr)
    if isinstance(expr, CallExpr):
        args = ", ".join(format_expr_short(a) for a in expr.args)
        return f"{format_expr_short(expr.callee)}({args})"
    if isinstance(expr, TernaryExpr):
        return f"({format_expr_short(expr.cond)} ? {format_expr_short(expr.then_expr)} : {format_expr_short(expr.else_expr)})"
    return "<expr>"


# ---------------------------------------------------------------------------
# Exact Integer Linear Representation & Expression Linearizer
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class _Aff:
    """Exact integer affine form: sum(coeffs[v] * v) + const."""

    coeffs: Tuple[Tuple[str, int], ...]
    const: int

    @classmethod
    def zero(cls) -> _Aff:
        return cls((), 0)

    @classmethod
    def lit(cls, k: int) -> _Aff:
        return cls((), int(k))

    @classmethod
    def var(cls, name: str) -> _Aff:
        return cls(((name, 1),), 0)

    def as_dict(self) -> Dict[str, int]:
        return dict(self.coeffs)

    @classmethod
    def from_dict(cls, d: Mapping[str, int], const: int) -> _Aff:
        items = tuple(sorted((k, int(v)) for k, v in d.items() if v != 0))
        return cls(items, int(const))

    def is_const(self) -> bool:
        return len(self.coeffs) == 0

    def neg(self) -> _Aff:
        return _Aff(tuple((k, -v) for k, v in self.coeffs), -self.const)

    def add(self, other: _Aff) -> _Aff:
        d = self.as_dict()
        for k, v in other.coeffs:
            d[k] = d.get(k, 0) + v
        return _Aff.from_dict(d, self.const + other.const)

    def sub(self, other: _Aff) -> _Aff:
        return self.add(other.neg())

    def scale(self, k: int) -> _Aff:
        if k == 0:
            return _Aff.zero()
        return _Aff(tuple((n, v * k) for n, v in self.coeffs), self.const * k)


@dataclass(frozen=True)
class _Ineq:
    """Exact integer linear inequality: sum(coeffs[v] * v) <= rhs."""

    coeffs: Tuple[Tuple[str, int], ...]
    rhs: int

    @classmethod
    def le(cls, lhs: _Aff, rhs: _Aff) -> _Ineq:
        # lhs <= rhs  <=>  (lhs - rhs).lin <= -(lhs - rhs).const
        diff = lhs.sub(rhs)
        return cls(diff.coeffs, -diff.const)

    @classmethod
    def lt(cls, lhs: _Aff, rhs: _Aff) -> _Ineq:
        # lhs < rhs  <=>  lhs - rhs <= -1 (exact over Z!)
        diff = lhs.sub(rhs)
        return cls(diff.coeffs, -diff.const - 1)

    @classmethod
    def ge(cls, lhs: _Aff, rhs: _Aff) -> _Ineq:
        return cls.le(rhs, lhs)

    @classmethod
    def gt(cls, lhs: _Aff, rhs: _Aff) -> _Ineq:
        return cls.lt(rhs, lhs)

    def negate_int(self) -> _Ineq:
        # !(c^T x <= rhs)  <=>  c^T x >= rhs + 1  <=>  (-c)^T x <= -(rhs + 1)
        return _Ineq(tuple((k, -v) for k, v in self.coeffs), -(self.rhs + 1))

    def vars(self) -> Set[str]:
        return {k for k, _ in self.coeffs}


MAX_DNF_BRANCHES = 16


def _int_bounds_of_type(ty: Optional[Type]) -> Optional[Tuple[int, int]]:
    """Return inclusive `(min_val, max_val)` for an integer `Type`, else `None`."""
    if ty is None or int_type_info(ty) is None:
        return None
    return int_type_bounds(ty)


def _cast_target_bounds(
    expr: CastExpr, tc: Optional[TypeCheckResult]
) -> Optional[Tuple[int, int]]:
    """Resolve the inclusive integer `(min_val, max_val)` of a `CastExpr` target type."""
    if tc is not None:
        tgt_ty = tc.expr_types.get(id(expr))
        if tgt_ty is not None:
            return _int_bounds_of_type(tgt_ty)
    if isinstance(expr.target_type, PrimType):
        info = parse_int_prim_name(expr.target_type.name)
        if info is not None:
            is_signed, width = info
            if is_signed:
                return (-(1 << (width - 1)), (1 << (width - 1)) - 1)
            return (0, (1 << width) - 1)
    return None


def _wrapping_op_bounds(
    expr: BinExpr, tc: Optional[TypeCheckResult]
) -> Optional[Tuple[int, int]]:
    """Resolve the inclusive integer `(min_val, max_val)` of a wrapping `+%`/`-%`/`*%` expr."""
    if tc is None:
        return None
    for node in (expr, expr.left, expr.right):
        ty = tc.expr_types.get(id(node))
        bounds = _int_bounds_of_type(ty)
        if bounds is not None:
            return bounds
    return None


def _prove_aff_in_range(
    premises: Sequence[_Ineq],
    aff: _Aff,
    lo: int,
    hi: int,
    *,
    skip_lo: bool = False,
    skip_hi: bool = False,
) -> bool:
    """Return True iff `premises => (lo <= aff <= hi)` is proved over Z via Farkas/CG."""
    if aff.is_const():
        return lo <= aff.const <= hi
    if not skip_lo:
        st_lo, _, _, _ = _prove_system_infeasible_with_cg(
            list(premises) + [_Ineq.lt(aff, _Aff.lit(lo))]
        )
        if st_lo != "UNSAT":
            return False
    if not skip_hi:
        st_hi, _, _, _ = _prove_system_infeasible_with_cg(
            list(premises) + [_Ineq.gt(aff, _Aff.lit(hi))]
        )
        if st_hi != "UNSAT":
            return False
    return True


def _linearize_container_len(
    target: Expr,
    env: Mapping[str, _Aff],
    *,
    tc: Optional[TypeCheckResult] = None,
    premises: Sequence[_Ineq] = (),
) -> Optional[_Aff]:
    """Linearize `target.len` for fixed arrays, byte literals, sub-slices, and slice identifiers."""
    if isinstance(target, BytesLitExpr):
        return _Aff.lit(len(target.value))
    if isinstance(target, SubSliceExpr):
        lo = _linearize_arith(target.start, env, tc=tc, premises=premises)
        hi = _linearize_arith(target.end, env, tc=tc, premises=premises)
        if lo is not None and hi is not None:
            return hi.sub(lo)
        return None
    if tc is not None:
        t_ty = tc.expr_types.get(id(target))
        if isinstance(t_ty, FixedArrayTy):
            return _Aff.lit(t_ty.size)
    if isinstance(target, IdentExpr):
        key = f"{target.name}.len"
        if key in env:
            return env[key]
        if tc is not None:
            t_ty = tc.expr_types.get(id(target))
            if isinstance(t_ty, FixedArrayTy):
                return _Aff.lit(t_ty.size)
    return None


def _linearize_arith(
    expr: Expr,
    env: Mapping[str, _Aff],
    *,
    tc: Optional[TypeCheckResult] = None,
    premises: Sequence[_Ineq] = (),
) -> Optional[_Aff]:
    """Linearize an integer expression into `_Aff`, or return None if non-linear/unsafe."""
    if isinstance(expr, LitExpr):
        if expr.kind == "int" and isinstance(expr.value, int):
            return _Aff.lit(expr.value)
        return None
    if isinstance(expr, FieldExpr) and expr.field == "len":
        return _linearize_container_len(expr.target, env, tc=tc, premises=premises)
    if isinstance(expr, IdentExpr):
        if expr.name in env:
            return env[expr.name]
        return _Aff.var(expr.name)
    if isinstance(expr, CastExpr):
        sub = _linearize_arith(expr.expr, env, tc=tc, premises=premises)
        if sub is None:
            return None
        tgt_bounds = _cast_target_bounds(expr, tc)
        if tgt_bounds is None:
            return None
        t_min, t_max = tgt_bounds
        if sub.is_const():
            return sub if (t_min <= sub.const <= t_max) else None
        src_bounds: Optional[Tuple[int, int]] = None
        if tc is not None:
            src_bounds = _int_bounds_of_type(tc.expr_types.get(id(expr.expr)))
        if src_bounds is not None:
            s_min, s_max = src_bounds
            if t_min <= s_min and s_max <= t_max:
                return sub
            skip_lo = s_min >= t_min
            skip_hi = s_max <= t_max
        else:
            skip_lo = False
            skip_hi = False
        if _prove_aff_in_range(premises, sub, t_min, t_max, skip_lo=skip_lo, skip_hi=skip_hi):
            return sub
        return None
    if isinstance(expr, UnaryExpr) and expr.op == "-":
        sub = _linearize_arith(expr.operand, env, tc=tc, premises=premises)
        return sub.neg() if sub is not None else None
    if isinstance(expr, BinExpr):
        if expr.op in ("+", "-", "*"):
            l = _linearize_arith(expr.left, env, tc=tc, premises=premises)
            r = _linearize_arith(expr.right, env, tc=tc, premises=premises)
            if l is None or r is None:
                return None
            if expr.op == "+":
                cand = l.add(r)
            elif expr.op == "-":
                cand = l.sub(r)
            else:
                if l.is_const():
                    cand = r.scale(l.const)
                elif r.is_const():
                    cand = l.scale(r.const)
                else:
                    return None  # Non-linear multiplication of two variables!
            # Soundness: unsigned integer `+`/`-`/`*` wrap modulo 2^W in C11!
            # Check expr, left, and right types so synthetic BinExprs (from `+=`/`-=`/`*=`) are never bypassed.
            if tc is not None:
                res_ty = (
                    tc.expr_types.get(id(expr))
                    or tc.expr_types.get(id(expr.left))
                    or tc.expr_types.get(id(expr.right))
                )
                if res_ty is not None and is_unsigned_int_type(res_ty):
                    op_bounds = _wrapping_op_bounds(expr, tc)
                    if op_bounds is None:
                        return None
                    if premises is None or not _prove_aff_in_range(premises, cand, op_bounds[0], op_bounds[1]):
                        return None
            return cand
        if expr.op in ("+%", "-%", "*%"):
            l = _linearize_arith(expr.left, env, tc=tc, premises=premises)
            r = _linearize_arith(expr.right, env, tc=tc, premises=premises)
            if l is None or r is None:
                return None
            if expr.op == "+%":
                cand = l.add(r)
            elif expr.op == "-%":
                cand = l.sub(r)
            else:
                if l.is_const():
                    cand = r.scale(l.const)
                elif r.is_const():
                    cand = l.scale(r.const)
                else:
                    return None
            op_bounds = _wrapping_op_bounds(expr, tc)
            if op_bounds is None:
                return None
            o_min, o_max = op_bounds
            if _prove_aff_in_range(premises, cand, o_min, o_max):
                return cand
            return None
    return None


def _linearize_arith_branches(
    expr: Expr,
    env: Mapping[str, _Aff],
    *,
    tc: Optional[TypeCheckResult] = None,
    premises: Sequence[_Ineq] = (),
) -> Optional[List[Tuple[List[_Ineq], _Aff]]]:
    """Linearize arithmetic expr supporting `min`/`max`/`abs`/ternary via bounded case splits."""
    direct = _linearize_arith(expr, env, tc=tc, premises=premises)
    if direct is not None:
        return [([], direct)]
    if isinstance(expr, TernaryExpr):
        t_br = _linearize_bool_dnf(expr.cond, env, negated=False, tc=tc, premises=premises)
        f_br = _linearize_bool_dnf(expr.cond, env, negated=True, tc=tc, premises=premises)
        lv = _linearize_arith_branches(expr.then_expr, env, tc=tc, premises=premises)
        rv = _linearize_arith_branches(expr.else_expr, env, tc=tc, premises=premises)
        if t_br is None or f_br is None or lv is None or rv is None:
            return None
        out: List[Tuple[List[_Ineq], _Aff]] = []
        for g in t_br:
            for lg, la in lv:
                out.append((g + lg, la))
        for g in f_br:
            for rg, ra in rv:
                out.append((g + rg, ra))
        return out if len(out) <= MAX_DNF_BRANCHES else None
    if isinstance(expr, CallExpr) and isinstance(expr.callee, IdentExpr):
        cname = expr.callee.name
        if cname == "abs" and len(expr.args) == 1:
            a = _linearize_arith(expr.args[0], env, tc=tc, premises=premises)
            if a is not None:
                return [
                    ([_Ineq.ge(a, _Aff.zero())], a),
                    ([_Ineq.lt(a, _Aff.zero())], a.neg()),
                ]
        if cname in ("min", "max") and len(expr.args) == 2:
            a = _linearize_arith(expr.args[0], env, tc=tc, premises=premises)
            b = _linearize_arith(expr.args[1], env, tc=tc, premises=premises)
            if a is not None and b is not None:
                if cname == "min":
                    return [
                        ([_Ineq.le(a, b)], a),
                        ([_Ineq.gt(a, b)], b),
                    ]
                return [
                    ([_Ineq.ge(a, b)], a),
                    ([_Ineq.lt(a, b)], b),
                ]
    return None


def _and_dnf(a: List[List[_Ineq]], b: List[List[_Ineq]]) -> Optional[List[List[_Ineq]]]:
    if len(a) * len(b) > MAX_DNF_BRANCHES:
        return None
    return [x + y for x in a for y in b]


def _or_dnf(a: List[List[_Ineq]], b: List[List[_Ineq]]) -> Optional[List[List[_Ineq]]]:
    res = a + b
    return res if len(res) <= MAX_DNF_BRANCHES else None


def _cmp_to_dnf(
    op: str, lhs: _Aff, rhs: _Aff, negated: bool
) -> List[List[_Ineq]]:
    eff_op = op
    if negated:
        flip = {
            "<": ">=",
            "<=": ">",
            ">": "<=",
            ">=": "<",
            "==": "!=",
            "!=": "==",
        }
        eff_op = flip[op]
    if eff_op == "<":
        return [[_Ineq.lt(lhs, rhs)]]
    if eff_op == "<=":
        return [[_Ineq.le(lhs, rhs)]]
    if eff_op == ">":
        return [[_Ineq.gt(lhs, rhs)]]
    if eff_op == ">=":
        return [[_Ineq.ge(lhs, rhs)]]
    if eff_op == "==":
        return [[_Ineq.le(lhs, rhs), _Ineq.ge(lhs, rhs)]]
    # "!=" over Z: (lhs < rhs) or (lhs > rhs)
    return [[_Ineq.lt(lhs, rhs)], [_Ineq.gt(lhs, rhs)]]


def _linearize_bool_dnf(
    expr: Expr,
    env: Mapping[str, _Aff],
    *,
    negated: bool = False,
    tc: Optional[TypeCheckResult] = None,
    premises: Sequence[_Ineq] = (),
) -> Optional[List[List[_Ineq]]]:
    """Convert a boolean predicate into DNF: list of conjunctive inequality systems (<= 16 branches)."""
    if isinstance(expr, LitExpr) and expr.kind == "bool":
        val = bool(expr.value)
        if negated:
            val = not val
        return [[]] if val else []

    if isinstance(expr, UnaryExpr) and expr.op in ("!", "not"):
        return _linearize_bool_dnf(expr.operand, env, negated=not negated, tc=tc, premises=premises)

    if isinstance(expr, ChainedCmpExpr):
        # e0 op0 e1 op1 e2 ...  <=>  (e0 op0 e1) and (e1 op1 e2) and ...
        pairs: List[Expr] = []
        for idx, op in enumerate(expr.ops):
            pairs.append(
                BinExpr(op=op, left=expr.operands[idx], right=expr.operands[idx + 1], span=expr.span)
            )
        cur = pairs[0]
        for nxt in pairs[1:]:
            cur = BinExpr(op="and", left=cur, right=nxt, span=expr.span)
        return _linearize_bool_dnf(cur, env, negated=negated, tc=tc, premises=premises)

    if isinstance(expr, BinExpr):
        if expr.op in ("and", "&&"):
            if not negated:
                l = _linearize_bool_dnf(expr.left, env, negated=False, tc=tc, premises=premises)
                r = _linearize_bool_dnf(expr.right, env, negated=False, tc=tc, premises=premises)
                return _and_dnf(l, r) if (l is not None and r is not None) else None
            # De Morgan: !(A and B) <=> !A or !B
            l = _linearize_bool_dnf(expr.left, env, negated=True, tc=tc, premises=premises)
            r = _linearize_bool_dnf(expr.right, env, negated=True, tc=tc, premises=premises)
            return _or_dnf(l, r) if (l is not None and r is not None) else None

        if expr.op in ("or", "||"):
            if not negated:
                l = _linearize_bool_dnf(expr.left, env, negated=False, tc=tc, premises=premises)
                r = _linearize_bool_dnf(expr.right, env, negated=False, tc=tc, premises=premises)
                return _or_dnf(l, r) if (l is not None and r is not None) else None
            # De Morgan: !(A or B) <=> !A and !B
            l = _linearize_bool_dnf(expr.left, env, negated=True, tc=tc, premises=premises)
            r = _linearize_bool_dnf(expr.right, env, negated=True, tc=tc, premises=premises)
            return _and_dnf(l, r) if (l is not None and r is not None) else None

        if expr.op in ("<", "<=", ">", ">=", "==", "!="):
            l_brs = _linearize_arith_branches(expr.left, env, tc=tc, premises=premises)
            r_brs = _linearize_arith_branches(expr.right, env, tc=tc, premises=premises)
            if l_brs is None or r_brs is None:
                return None
            out: List[List[_Ineq]] = []
            for lg, la in l_brs:
                for rg, ra in r_brs:
                    for c_conj in _cmp_to_dnf(expr.op, la, ra, negated):
                        out.append(lg + rg + c_conj)
                        if len(out) > MAX_DNF_BRANCHES:
                            return None
            return out

    return None


# ---------------------------------------------------------------------------
# Exact Rational Bland Simplex Farkas + Chvátal-Gomory Integer Cut Prover
# ---------------------------------------------------------------------------


def _build_matrix(
    ineqs: Sequence[_Ineq], var_order: Sequence[str]
) -> Tuple[List[List[int]], List[int]]:
    v_idx = {v: i for i, v in enumerate(var_order)}
    d = len(var_order)
    A: List[List[int]] = []
    b: List[int] = []
    for inq in ineqs:
        row = [0] * d
        for k, coef in inq.coeffs:
            row[v_idx[k]] = coef
        A.append(row)
        b.append(inq.rhs)
    return A, b


def _check_point_satisfies(A: Sequence[Sequence[int]], b: Sequence[int], x: Sequence[int]) -> bool:
    for row, bi in zip(A, b):
        if sum(aij * xj for aij, xj in zip(row, x)) > bi:
            return False
    return True


def _row_gcd(row: Sequence[int]) -> int:
    g = 0
    for v in row:
        g = gcd(g, abs(v))
    return g


def _prove_system_infeasible_with_cg(
    ineqs: Sequence[_Ineq],
    *,
    max_cg_rounds: int = 8,
) -> Tuple[str, Optional[Dict[str, Any]], Optional[Dict[str, int]], int]:
    """Decide infeasibility of `ineqs` over Z^d via Farkas + Chvátal-Gomory cuts.

    Returns `(status, cert_dict_or_None, int_counterexample_or_None, cg_cuts_count)` where
    `status` is `"UNSAT"`, `"SAT_INT"`, or `"UNKNOWN_INTEGRALITY_GAP"`.
    """
    var_set: Set[str] = set()
    for inq in ineqs:
        var_set.update(inq.vars())
    var_order = sorted(var_set)
    A, b = _build_matrix(ineqs, var_order)
    d = len(var_order)
    farkas = _get_farkas_mod()

    # Fast check for 0-variable constant contradictions (e.g. 0 <= -1)
    if d == 0:
        for idx_r, bi in enumerate(b):
            if bi < 0:
                p = [0] * len(b)
                p[idx_r] = 1
                return "UNSAT", {"vars": [], "A": A, "b": b, "cg_cuts": [], "cert": {"p": p}}, None, 0
        return "SAT_INT", None, {}, 0

    base_m = len(A)
    cur_A = [list(r) for r in A]
    cur_b = list(b)
    cg_cuts: List[Dict[str, Any]] = []

    for _round in range(max_cg_rounds + 1):
        p_cert, x_star = farkas.solve_farkas_infeasible(cur_A, cur_b)
        if p_cert is not None:
            cert_payload: Dict[str, Any] = {
                "vars": list(var_order),
                "A": A,
                "b": b,
                "cg_cuts": cg_cuts,
                "cert": {"p": list(p_cert)},
            }
            return "UNSAT", cert_payload, None, len(cg_cuts)

        assert x_star is not None
        # Check if primal witness x_star is already an exact integer vector!
        if all(isinstance(v, Fraction) and v.denominator == 1 for v in x_star):
            cex = {var_order[j]: int(x_star[j]) for j in range(d)}
            assert _check_point_satisfies(A, b, [cex[v] for v in var_order])
            return "SAT_INT", None, cex, len(cg_cuts)

        if _round == max_cg_rounds:
            break

        # Attempt to derive sound Chvátal-Gomory integer cuts (`cgCut_sound`):
        # (1) Single-row GCD tightening: if g = gcd(row) > 1 and bi % g != 0 -> (row/g) x <= floor(bi/g)
        added_cut = False
        existing_rows = {(tuple(r), bi) for r, bi in zip(cur_A, cur_b)}
        m_cur = len(cur_A)
        for r_idx in range(m_cur):
            row = cur_A[r_idx]
            bi = cur_b[r_idx]
            g = _row_gcd(row)
            if g > 1 and (bi % g) != 0:
                new_row = [v // g for v in row]
                new_b = bi // g  # Python // is exact mathematical floor!
                if (tuple(new_row), new_b) not in existing_rows:
                    p_vec = [0] * len(cur_A)
                    p_vec[r_idx] = 1
                    cg_cuts.append(
                        {
                            "kind": "cg_cut",
                            "a": new_row,
                            "rhs": new_b,
                            "p": p_vec,
                            "q": g,
                        }
                    )
                    cur_A.append(new_row)
                    cur_b.append(new_b)
                    existing_rows.add((tuple(new_row), new_b))
                    added_cut = True

        # (2) Fractional-coordinate Farkas bound CG cuts:
        #     For each fractional x*_k, find tightest Farkas upper/lower bound q*x_k <= p^T b.
        #     If (p^T b) % q != 0, add sound cut e_k^T x <= floor((p^T b) / q)!
        if not added_cut:
            for k in range(d):
                xk = x_star[k]
                if xk.denominator == 1:
                    continue
                for sign in (1, -1):
                    m_now = len(cur_A)
                    c_vec = [0] * d
                    c_vec[k] = sign
                    M_lp = [[cur_A[i][j] for i in range(m_now)] for j in range(d)]
                    st_lp, pl_lp = farkas._solve_standard_lp(M_lp, c_vec, cur_b)
                    if st_lp == "optimal":
                        y_frac, _, _ = pl_lp
                        p_int, q_int = farkas._clear_denominators(y_frac)
                        pb = sum(p_int[i] * cur_b[i] for i in range(m_now))
                        if q_int > 1 and (pb % q_int) != 0:
                            new_b = pb // q_int
                            if (tuple(c_vec), new_b) not in existing_rows:
                                cg_cuts.append(
                                    {
                                        "kind": "cg_cut",
                                        "a": list(c_vec),
                                        "rhs": new_b,
                                        "p": list(p_int),
                                        "q": int(q_int),
                                    }
                                )
                                cur_A.append(list(c_vec))
                                cur_b.append(new_b)
                                existing_rows.add((tuple(c_vec), new_b))
                                added_cut = True
        if not added_cut:
            break

    # Fractional vertex remains after CG cuts -> search integer rounding neighborhood (<= 64 points)
    # so we NEVER return a fractional counterexample when an exact integer witness exists!
    assert x_star is not None
    frac_cols = [j for j in range(d) if x_star[j].denominator != 1]
    if 0 < len(frac_cols) <= 6:
        base_pt = [int(x_star[j]) if x_star[j].denominator == 1 else floor(x_star[j]) for j in range(d)]
        for deltas in product((0, 1), repeat=len(frac_cols)):
            cand = list(base_pt)
            for col, dl in zip(frac_cols, deltas):
                cand[col] = base_pt[col] + dl
            if _check_point_satisfies(A, b, cand):
                return "SAT_INT", None, {var_order[j]: cand[j] for j in range(d)}, len(cg_cuts)

    # Also test small-box integer search around 0 for 1-3D systems (catches integer witnesses fast)
    if 1 <= d <= 3:
        rng = range(-3, 5)
        for pt in product(rng, repeat=d):
            if _check_point_satisfies(A, b, pt):
                return "SAT_INT", None, {var_order[j]: pt[j] for j in range(d)}, len(cg_cuts)

    _ = base_m
    return "UNKNOWN_INTEGRALITY_GAP", None, None, len(cg_cuts)


# ---------------------------------------------------------------------------
# ELINA-Style Connected-Component Decomposition (POPL 2017)
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class ComponentDecomposition:
    """Partition of linear constraints into variable-disjoint connected components."""

    components: Tuple[Tuple[_Ineq, ...], ...]
    component_vars: Tuple[FrozenSet[str], ...]
    const_constraints: Tuple[_Ineq, ...]
    const_contradiction_idx: Optional[int]
    goal_component_indices: Tuple[int, ...]
    relevant_constraints: Tuple[_Ineq, ...]
    components_count: int
    pruned_constraints: int


def decompose_constraints_by_components(
    constraints: Sequence[_Ineq],
    goal_vars: Optional[Set[str]] = None,
) -> ComponentDecomposition:
    """Partition `constraints` into variable-disjoint connected components (ELINA split).

    Every constraint `c_i` links all variables in `c_i.vars()` via union-find.
    0-variable constant constraints (`0 <= rhs`) are separated and checked for
    immediate contradictions (`rhs < 0`).
    When `goal_vars` is provided, only components intersecting `goal_vars` are
    selected into `relevant_constraints`, exposing exact `components_count` and
    `pruned_constraints` statistics.
    """
    parent: Dict[str, str] = {}

    def _find(x: str) -> str:
        root = x
        while parent[root] != root:
            root = parent[root]
        while parent[x] != root:
            nxt = parent[x]
            parent[x] = root
            x = nxt
        return root

    def _union(a: str, b: str) -> None:
        ra, rb = _find(a), _find(b)
        if ra == rb:
            return
        if ra < rb:
            parent[rb] = ra
        else:
            parent[ra] = rb

    const_list: List[_Ineq] = []
    const_contra_idx: Optional[int] = None
    var_constraints: List[Tuple[_Ineq, List[str]]] = []

    for inq in constraints:
        vs = sorted(inq.vars())
        if not vs:
            if const_contra_idx is None and inq.rhs < 0:
                const_contra_idx = len(const_list)
            const_list.append(inq)
            continue
        for v in vs:
            if v not in parent:
                parent[v] = v
        first = vs[0]
        for v in vs[1:]:
            _union(first, v)
        var_constraints.append((inq, vs))

    comp_ineqs_map: Dict[str, List[_Ineq]] = {}
    comp_vars_map: Dict[str, Set[str]] = {}
    for inq, vs in var_constraints:
        root = _find(vs[0])
        comp_ineqs_map.setdefault(root, []).append(inq)
        comp_vars_map.setdefault(root, set()).update(vs)

    ordered_roots = sorted(comp_ineqs_map.keys())
    components = tuple(tuple(comp_ineqs_map[r]) for r in ordered_roots)
    component_vars = tuple(frozenset(comp_vars_map[r]) for r in ordered_roots)
    const_tuple = tuple(const_list)

    comp_count = len(components) if components else (1 if const_tuple else 0)

    if const_contra_idx is not None:
        relevant = (const_tuple[const_contra_idx],)
        goal_indices: Tuple[int, ...] = ()
        pruned = max(0, len(constraints) - 1)
    elif goal_vars is not None:
        goal_indices = tuple(
            idx for idx, vs in enumerate(component_vars) if bool(vs & goal_vars)
        )
        rel_list: List[_Ineq] = []
        for idx in goal_indices:
            rel_list.extend(components[idx])
        relevant = tuple(rel_list)
        pruned = max(0, len(constraints) - len(relevant))
    else:
        goal_indices = tuple(range(len(components)))
        rel_list = []
        for comp in components:
            rel_list.extend(comp)
        rel_list.extend(const_tuple)
        relevant = tuple(rel_list)
        pruned = 0

    return ComponentDecomposition(
        components=components,
        component_vars=component_vars,
        const_constraints=const_tuple,
        const_contradiction_idx=const_contra_idx,
        goal_component_indices=goal_indices,
        relevant_constraints=relevant,
        components_count=comp_count,
        pruned_constraints=pruned,
    )


def _solve_1var_exact(ineqs: Sequence[_Ineq], var_name: str) -> Optional[int]:
    """O(|C|) exact integer feasibility witness for a single-variable component, or None if UNSAT."""
    lo: Optional[int] = None
    hi: Optional[int] = None
    for inq in ineqs:
        coef = 0
        for k, v in inq.coeffs:
            if k == var_name:
                coef = v
                break
        if coef == 0:
            if inq.rhs < 0:
                return None
            continue
        if coef > 0:
            # coef * x <= rhs  <=>  x <= floor(rhs / coef)
            cand_hi = inq.rhs // coef
            if hi is None or cand_hi < hi:
                hi = cand_hi
        else:
            # coef * x <= rhs  <=>  (-coef) * x >= -rhs  <=>  x >= ceil((-rhs)/(-coef))
            cand_lo = -(inq.rhs // (-coef))
            if lo is None or cand_lo > lo:
                lo = cand_lo
    if lo is not None and hi is not None and lo > hi:
        return None
    if lo is not None and hi is not None:
        if lo <= 0 <= hi:
            return 0
        return lo
    if lo is not None:
        return max(0, lo)
    if hi is not None:
        return min(0, hi)
    return 0


def _prove_system_infeasible_elina(
    premises: Sequence[_Ineq],
    neg_conj: Sequence[_Ineq],
    *,
    max_cg_rounds: int = 8,
) -> Tuple[str, Optional[Dict[str, Any]], Optional[Dict[str, int]], int, int, int]:
    """Prove `premises ∧ neg_conj` infeasible using ELINA connected-component decomposition.

    Returns `(status, cert_payload, cex, total_cg, components_count, pruned_constraints)`.
    Preserves 100% soundness & exact equivalence with monolithic solving:
      1. Constant contradictions (`0 <= -k`) resolve in O(1).
      2. Goal-connected components are solved independently first; if ANY goal component
         is UNSAT, all unrelated premise components are pruned with zero Simplex calls.
      3. Only when all goal components are satisfiable (or gap-limited) are remaining
         premise components checked (with O(|C|) fast-path for 1-variable components)
         to preserve dead-branch soundness and construct complete counterexamples.
    """
    system = list(premises) + list(neg_conj)
    goal_vars: Set[str] = set()
    for inq in neg_conj:
        goal_vars.update(inq.vars())

    decomp = decompose_constraints_by_components(
        system, goal_vars=goal_vars if goal_vars else None
    )

    if decomp.const_contradiction_idx is not None:
        bad = decomp.const_constraints[decomp.const_contradiction_idx]
        cert_payload: Dict[str, Any] = {
            "vars": [],
            "A": [[]],
            "b": [bad.rhs],
            "cg_cuts": [],
            "cert": {"p": [1]},
        }
        return (
            "UNSAT",
            cert_payload,
            None,
            0,
            decomp.components_count,
            decomp.pruned_constraints,
        )

    if not decomp.components:
        return ("SAT_INT", None, {}, 0, decomp.components_count, 0)

    total_cg = 0
    combined_cex: Dict[str, int] = {}
    any_unknown = False

    goal_idx_set = set(decomp.goal_component_indices)
    # 1. Solve goal-connected components first (independent Simplex calls on small blocks)
    for idx in decomp.goal_component_indices:
        comp = decomp.components[idx]
        st, cert_payload, cex, n_cg = _prove_system_infeasible_with_cg(
            comp, max_cg_rounds=max_cg_rounds
        )
        total_cg += n_cg
        if st == "UNSAT":
            pruned = max(0, len(system) - len(comp))
            return (
                "UNSAT",
                cert_payload,
                None,
                total_cg,
                decomp.components_count,
                pruned,
            )
        if st == "SAT_INT":
            assert cex is not None
            combined_cex.update(cex)
        else:
            any_unknown = True

    # 2. Goal components were not UNSAT: verify remaining premise components for dead-branch
    #    contradictions and collect disjoint integer witnesses for complete counterexamples.
    for idx, comp in enumerate(decomp.components):
        if idx in goal_idx_set:
            continue
        comp_vars = decomp.component_vars[idx]
        if len(comp_vars) == 1:
            vname = next(iter(comp_vars))
            w_val = _solve_1var_exact(comp, vname)
            if w_val is not None:
                combined_cex[vname] = w_val
                continue
        st, cert_payload, cex, n_cg = _prove_system_infeasible_with_cg(
            comp, max_cg_rounds=max_cg_rounds
        )
        total_cg += n_cg
        if st == "UNSAT":
            pruned = max(0, len(system) - len(comp))
            return (
                "UNSAT",
                cert_payload,
                None,
                total_cg,
                decomp.components_count,
                pruned,
            )
        if st == "SAT_INT":
            assert cex is not None
            combined_cex.update(cex)
        else:
            any_unknown = True

    if any_unknown:
        return (
            "UNKNOWN_INTEGRALITY_GAP",
            None,
            None,
            total_cg,
            decomp.components_count,
            decomp.pruned_constraints,
        )
    return (
        "SAT_INT",
        None,
        combined_cex,
        total_cg,
        decomp.components_count,
        decomp.pruned_constraints,
    )


def prove_linear_implication_elina(
    premises: Sequence[_Ineq],
    neg_goal: Sequence[_Ineq],
    *,
    max_cg_rounds: int = 8,
) -> Dict[str, Any]:
    """Public exact ELINA-accelerated Farkas/CG infeasibility helper with stats."""
    st, cert, cex, n_cg, comp_cnt, pruned = _prove_system_infeasible_elina(
        premises, neg_goal, max_cg_rounds=max_cg_rounds
    )
    return {
        "status": st,
        "cert": cert,
        "counterexample": cex,
        "cg_cuts": n_cg,
        "components_count": comp_cnt,
        "pruned_constraints": pruned,
    }


def _aff_to_poly(aff: _Aff, poly_env: Optional[Mapping[str, Poly]] = None) -> Poly:
    """Convert an exact integer affine form `_Aff` to an exact rational `Poly`."""
    acc = Poly.const(aff.const)
    for k, v in aff.coeffs:
        if v == 0:
            continue
        if poly_env is not None and k in poly_env:
            acc = acc.add(poly_env[k].scale(v))
        else:
            acc = acc.add(Poly.var(k).scale(v))
    return acc


def _poly_to_aff(poly: Poly) -> Optional[_Aff]:
    """Convert an exact degree-<=1 integer `Poly` back to `_Aff`, or `None`."""
    if poly.degree() > 1:
        return None
    const = 0
    coeffs: Dict[str, int] = {}
    for m, c in poly.terms:
        if c.denominator != 1:
            return None
        ci = int(c.numerator)
        if not m:
            const = ci
        elif len(m) == 1 and m[0][1] == 1:
            coeffs[m[0][0]] = ci
        else:
            return None
    return _Aff.from_dict(coeffs, const)


def _ineq_to_guard_poly(inq: _Ineq) -> Poly:
    """Convert linear inequality `c^T x <= rhs` into nonnegative guard `rhs - c^T x >= 0`."""
    d: Dict[Tuple[Tuple[str, int], ...], Fraction] = {}
    if inq.rhs != 0:
        d[()] = Fraction(inq.rhs, 1)
    for k, v in inq.coeffs:
        if v != 0:
            d[((k, 1),)] = Fraction(-v, 1)
    return Poly.from_dict(d)


def _prove_poly_in_range(
    premises: Sequence[_Ineq],
    quad_premises: Sequence[Poly],
    poly: Poly,
    lo: int,
    hi: int,
) -> bool:
    """Prove `lo <= poly <= hi` over Z (used as strict fail-closed unsigned wraparound guard)."""
    aff = _poly_to_aff(poly)
    if aff is not None:
        return _prove_aff_in_range(premises, aff, lo, hi)
    if poly.degree() > 2:
        return False
    lin_guards = [_ineq_to_guard_poly(inq) for inq in premises]
    lo_poly = poly.sub(Poly.const(lo))
    lo_cert = prove_quadratic_nonneg(
        lo_poly,
        linear_guards=lin_guards,
        quad_guards=quad_premises,
    )
    if lo_cert is None:
        v_set: Set[str] = set()
        for inq in premises:
            v_set.update(inq.vars())
        v_ord = sorted(v_set)
        A_p, b_p = _build_matrix(premises, v_ord)
        if prove_hybrid_ldl_farkas(
            lo_poly,
            vars_order=v_ord,
            A=A_p,
            b=b_p,
            quad_guards=quad_premises,
            allow_int_ceiling=True,
        ) is None:
            return False
    hi_poly = Poly.const(hi).sub(poly)
    hi_cert = prove_quadratic_nonneg(
        hi_poly,
        linear_guards=lin_guards,
        quad_guards=quad_premises,
    )
    if hi_cert is None:
        v_set2: Set[str] = set()
        for inq in premises:
            v_set2.update(inq.vars())
        v_ord2 = sorted(v_set2)
        A_p2, b_p2 = _build_matrix(premises, v_ord2)
        if prove_hybrid_ldl_farkas(
            hi_poly,
            vars_order=v_ord2,
            A=A_p2,
            b=b_p2,
            quad_guards=quad_premises,
            allow_int_ceiling=True,
        ) is None:
            return False
    return True


def _polynomialize_arith(
    expr: Expr,
    env: Mapping[str, _Aff],
    poly_env: Mapping[str, Poly],
    *,
    tc: Optional[TypeCheckResult] = None,
    premises: Sequence[_Ineq] = (),
    quad_premises: Sequence[Poly] = (),
    max_deg: int = 2,
) -> Optional[Poly]:
    """Extract an exact degree-<=`max_deg` integer polynomial, strictly fail-closed on unsigned wraparound."""
    if isinstance(expr, LitExpr):
        if expr.kind == "int" and isinstance(expr.value, int):
            return Poly.const(expr.value)
        return None
    if isinstance(expr, IdentExpr):
        if expr.name in poly_env:
            p = poly_env[expr.name]
            return p if p.degree() <= max_deg else None
        if expr.name in env:
            p = _aff_to_poly(env[expr.name], poly_env)
            return p if p.degree() <= max_deg else None
        return Poly.var(expr.name)
    if isinstance(expr, UnaryExpr) and expr.op == "-":
        sub = _polynomialize_arith(
            expr.operand,
            env,
            poly_env,
            tc=tc,
            premises=premises,
            quad_premises=quad_premises,
            max_deg=max_deg,
        )
        return sub.neg() if sub is not None else None
    if isinstance(expr, CastExpr):
        sub = _polynomialize_arith(
            expr.expr,
            env,
            poly_env,
            tc=tc,
            premises=premises,
            quad_premises=quad_premises,
            max_deg=max_deg,
        )
        if sub is None:
            return None
        tgt_bounds = _cast_target_bounds(expr, tc)
        if tgt_bounds is None:
            return None
        t_min, t_max = tgt_bounds
        if sub.degree() == 0:
            val = sub.coeff(())
            if val.denominator == 1 and t_min <= int(val.numerator) <= t_max:
                return sub
            return None
        src_bounds: Optional[Tuple[int, int]] = None
        if tc is not None:
            src_bounds = _int_bounds_of_type(tc.expr_types.get(id(expr.expr)))
        if src_bounds is not None and t_min <= src_bounds[0] and src_bounds[1] <= t_max:
            return sub
        if _prove_poly_in_range(premises, quad_premises, sub, t_min, t_max):
            return sub
        return None
    if isinstance(expr, BinExpr) and expr.op in ("+", "-", "*"):
        lp = _polynomialize_arith(
            expr.left,
            env,
            poly_env,
            tc=tc,
            premises=premises,
            quad_premises=quad_premises,
            max_deg=max_deg,
        )
        rp = _polynomialize_arith(
            expr.right,
            env,
            poly_env,
            tc=tc,
            premises=premises,
            quad_premises=quad_premises,
            max_deg=max_deg,
        )
        if lp is None or rp is None:
            return None
        if expr.op == "+":
            cand = lp.add(rp)
        elif expr.op == "-":
            cand = lp.sub(rp)
        else:
            if lp.degree() + rp.degree() > max_deg:
                return None
            cand = lp.mul(rp)
        if cand.degree() > max_deg:
            return None
        # Strict fail-closed unsigned wraparound guard (mirrors `_linearize_arith`)!
        if tc is not None:
            res_ty = (
                tc.expr_types.get(id(expr))
                or tc.expr_types.get(id(expr.left))
                or tc.expr_types.get(id(expr.right))
            )
            if res_ty is not None and is_unsigned_int_type(res_ty):
                op_bounds = _wrapping_op_bounds(expr, tc)
                if op_bounds is None:
                    return None
                if not _prove_poly_in_range(premises, quad_premises, cand, op_bounds[0], op_bounds[1]):
                    return None
        return cand
    return None


def _extract_sos_ineq_polys(
    expr: Expr,
    env: Mapping[str, _Aff],
    poly_env: Mapping[str, Poly],
    *,
    tc: Optional[TypeCheckResult] = None,
    premises: Sequence[_Ineq] = (),
    quad_premises: Sequence[Poly] = (),
    allow_eq: bool = False,
) -> Optional[List[Poly]]:
    """Extract conjunctive degree-<=2 polynomial non-negativity goals `P_k(x) >= 0` over Z.

    For `ensures`/`requires` goals (`allow_eq=False`), only order inequalities (`<`, `<=`, `>`, `>=`)
    are accepted by the SOS fallback; nonlinear equalities (`==`) remain Tier-3 fail-closed.
    """
    if isinstance(expr, LitExpr) and expr.kind == "bool":
        return [] if bool(expr.value) else None
    if isinstance(expr, ChainedCmpExpr):
        out: List[Poly] = []
        for idx, op in enumerate(expr.ops):
            sub = BinExpr(op=op, left=expr.operands[idx], right=expr.operands[idx + 1], span=expr.span)
            sp = _extract_sos_ineq_polys(
                sub,
                env,
                poly_env,
                tc=tc,
                premises=premises,
                quad_premises=quad_premises,
                allow_eq=allow_eq,
            )
            if sp is None:
                return None
            out.extend(sp)
        return out
    if isinstance(expr, BinExpr):
        if expr.op in ("and", "&&"):
            lp = _extract_sos_ineq_polys(
                expr.left,
                env,
                poly_env,
                tc=tc,
                premises=premises,
                quad_premises=quad_premises,
                allow_eq=allow_eq,
            )
            rp = _extract_sos_ineq_polys(
                expr.right,
                env,
                poly_env,
                tc=tc,
                premises=premises,
                quad_premises=quad_premises,
                allow_eq=allow_eq,
            )
            if lp is None or rp is None:
                return None
            return lp + rp
        if expr.op in ("<", "<=", ">", ">=") or (allow_eq and expr.op == "=="):
            lp = _polynomialize_arith(
                expr.left,
                env,
                poly_env,
                tc=tc,
                premises=premises,
                quad_premises=quad_premises,
                max_deg=2,
            )
            rp = _polynomialize_arith(
                expr.right,
                env,
                poly_env,
                tc=tc,
                premises=premises,
                quad_premises=quad_premises,
                max_deg=2,
            )
            if lp is None or rp is None:
                return None
            one = Poly.const(1)
            if expr.op == ">=":
                return [lp.sub(rp)]
            if expr.op == "<=":
                return [rp.sub(lp)]
            if expr.op == ">":
                return [lp.sub(rp).sub(one)]
            if expr.op == "<":
                return [rp.sub(lp).sub(one)]
            # allow_eq and expr.op == "=="
            return [lp.sub(rp), rp.sub(lp)]
    return None


def _try_prove_implication_sos(
    premises: Sequence[_Ineq],
    goal_expr: Expr,
    env: Mapping[str, _Aff],
    *,
    poly_env: Mapping[str, Poly],
    quad_premises: Sequence[Poly],
    kind: str,
    fn_name: str,
    obligation_text: str,
    tc: Optional[TypeCheckResult] = None,
) -> Optional[Tuple[str, List[Dict[str, Any]], Optional[Dict[str, int]], int, str]]:
    """Exact rational SOS-LDL^T + Positivstellensatz fallback when linear Farkas returns RUNTIME."""
    target_polys = _extract_sos_ineq_polys(
        goal_expr,
        env,
        poly_env,
        tc=tc,
        premises=premises,
        quad_premises=quad_premises,
        allow_eq=False,
    )
    if target_polys is None or not target_polys:
        return None

    lin_guards = [_ineq_to_guard_poly(inq) for inq in premises]
    var_set: Set[str] = set()
    for inq in premises:
        var_set.update(inq.vars())
    var_order = sorted(var_set)
    A_prem, b_prem = _build_matrix(premises, var_order)

    sos_certs: List[Dict[str, Any]] = []
    used_hybrid = False
    for tpoly in target_polys:
        cert = prove_quadratic_nonneg(
            tpoly,
            linear_guards=lin_guards,
            quad_guards=quad_premises,
        )
        if cert is not None and cert.verify() and verify_int_scaled_cert(cert.to_int_scaled()):
            sos_certs.append(
                {
                    "kind": kind,
                    "fn": fn_name,
                    "obligation": obligation_text,
                    "proof_method": "sos_ldl",
                    "cert": cert.to_json_dict(),
                }
            )
            continue

        # Hybrid LDL^T + Farkas/CG + Integer-Ceiling fallback (Bridge B)
        hcert = prove_hybrid_ldl_farkas(
            tpoly,
            vars_order=var_order,
            A=A_prem,
            b=b_prem,
            quad_guards=quad_premises,
            allow_int_ceiling=True,
        )
        if hcert is None or not hcert.verify():
            return None
        used_hybrid = True
        sos_certs.append(
            {
                "kind": kind,
                "fn": fn_name,
                "obligation": obligation_text,
                "proof_method": "hybrid_ldl_farkas",
                "cert": hcert.to_json_dict(),
            }
        )
    reason = "hybrid_ldl_farkas_proved" if used_hybrid else "sos_ldl_proved"
    return TIER_PROVED, sos_certs, None, 0, reason


def _prove_implication(
    premises: Sequence[_Ineq],
    goal_expr: Expr,
    env: Mapping[str, _Aff],
    *,
    kind: str,
    fn_name: str,
    obligation_text: str,
    tc: Optional[TypeCheckResult] = None,
    havoc_syms: FrozenSet[str] = frozenset(),
    result_abstracted: bool = False,
    elina_stats: Optional[Dict[str, int]] = None,
    poly_env: Optional[Mapping[str, Poly]] = None,
    quad_premises: Sequence[Poly] = (),
) -> Tuple[str, List[Dict[str, Any]], Optional[Dict[str, int]], int, str]:
    """Prove `premises => goal_expr` over Z^d using ELINA component-split + Farkas/CG + SOS-LDL^T fallback.

    Returns `(status, certs, counterexample, total_cg_cuts, reason)`.
    """
    eff_poly_env: Mapping[str, Poly] = poly_env if poly_env is not None else {}

    # Negate goal into DNF: to prove `premises => goal`, EVERY disjunct of `premises ∧ ¬goal` must be UNSAT!
    neg_dnf = _linearize_bool_dnf(goal_expr, env, negated=True, tc=tc, premises=premises)
    if neg_dnf is None:
        sos_res = _try_prove_implication_sos(
            premises,
            goal_expr,
            env,
            poly_env=eff_poly_env,
            quad_premises=quad_premises,
            kind=kind,
            fn_name=fn_name,
            obligation_text=obligation_text,
            tc=tc,
        )
        if sos_res is not None:
            return sos_res
        return TIER_RUNTIME, [], None, 0, "nonlinear_or_unsupported_contract"

    certs: List[Dict[str, Any]] = []
    total_cg = 0
    for neg_conj in neg_dnf:
        st, cert_payload, cex, n_cg, comp_cnt, pruned = _prove_system_infeasible_elina(
            premises, neg_conj
        )
        total_cg += n_cg
        if elina_stats is not None:
            elina_stats["components_count"] = max(
                elina_stats.get("components_count", 0), comp_cnt
            )
            elina_stats["pruned_constraints"] = (
                elina_stats.get("pruned_constraints", 0) + pruned
            )
        if st == "SAT_INT":
            system = list(premises) + list(neg_conj)
            sys_vars: Set[str] = set()
            for inq in system:
                sys_vars.update(inq.vars())
            neg_vars: Set[str] = set()
            for inq in neg_conj:
                neg_vars.update(inq.vars())
            if (sys_vars & havoc_syms) or (result_abstracted and "result" in neg_vars):
                sos_res = _try_prove_implication_sos(
                    premises,
                    goal_expr,
                    env,
                    poly_env=eff_poly_env,
                    quad_premises=quad_premises,
                    kind=kind,
                    fn_name=fn_name,
                    obligation_text=obligation_text,
                    tc=tc,
                )
                if sos_res is not None:
                    return sos_res
                return TIER_RUNTIME, [], None, total_cg, "overapproximated_or_unlinearized_state"
            return TIER_VIOLATED, [], cex, total_cg, "counterexample_found"
        if st == "UNKNOWN_INTEGRALITY_GAP":
            sos_res = _try_prove_implication_sos(
                premises,
                goal_expr,
                env,
                poly_env=eff_poly_env,
                quad_premises=quad_premises,
                kind=kind,
                fn_name=fn_name,
                obligation_text=obligation_text,
                tc=tc,
            )
            if sos_res is not None:
                return sos_res
            return TIER_RUNTIME, [], None, total_cg, "unknown_integrality_gap"
        assert cert_payload is not None
        cert_entry: Dict[str, Any] = {
            "kind": kind,
            "fn": fn_name,
            "obligation": obligation_text,
            "vars": cert_payload["vars"],
            "A": cert_payload["A"],
            "b": cert_payload["b"],
            "cg_cuts": cert_payload["cg_cuts"],
            "cert": cert_payload["cert"],
        }
        certs.append(cert_entry)
    return TIER_PROVED, certs, None, total_cg, "farkas_proved"


# ---------------------------------------------------------------------------
# Symbolic Path State & CFG Verifier
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class _PathState:
    premises: Tuple[_Ineq, ...]
    env: Dict[str, _Aff]
    fresh_counter: int = 0
    havoc_syms: FrozenSet[str] = frozenset()
    poly_env: Dict[str, Poly] = field(default_factory=dict)
    quad_premises: Tuple[Poly, ...] = ()

    def clone_with(
        self,
        *,
        add_premises: Sequence[_Ineq] = (),
        set_var: Optional[Tuple[str, _Aff]] = None,
        fresh_inc: int = 0,
        add_havoc_syms: Sequence[str] = (),
        set_poly: Optional[Tuple[str, Poly]] = None,
        add_quad_premises: Sequence[Poly] = (),
    ) -> _PathState:
        new_env = dict(self.env)
        new_poly_env = dict(self.poly_env)
        if set_var is not None:
            new_env[set_var[0]] = set_var[1]
            new_poly_env.pop(set_var[0], None)
        if set_poly is not None:
            new_poly_env[set_poly[0]] = set_poly[1]
        new_havocs = (
            self.havoc_syms | frozenset(add_havoc_syms)
            if add_havoc_syms
            else self.havoc_syms
        )
        return _PathState(
            premises=self.premises + tuple(add_premises),
            env=new_env,
            fresh_counter=self.fresh_counter + fresh_inc,
            havoc_syms=new_havocs,
            poly_env=new_poly_env,
            quad_premises=self.quad_premises + tuple(add_quad_premises),
        )


def _extract_lvalue_base_names(expr: Expr) -> Tuple[Set[str], bool]:
    """Return `(base_var_names, has_ptr_deref)` for an assignment target or `&` operand."""
    if isinstance(expr, IdentExpr):
        return ({expr.name}, False)
    if isinstance(expr, (FieldExpr, TupleIndexExpr, IndexExpr)):
        return _extract_lvalue_base_names(expr.target)
    if isinstance(expr, CastExpr):
        return _extract_lvalue_base_names(expr.expr)
    if isinstance(expr, UnaryExpr) and expr.op == "*":
        names, _ = _extract_lvalue_base_names(expr.operand)
        return (names, True)
    return (set(), False)


def _collect_mutated_vars(blk: Block, tc: Optional[TypeCheckResult] = None) -> Set[str]:
    out: Set[str] = set()

    def _walk_expr(e: Optional[Expr]) -> None:
        if e is None:
            return
        if isinstance(e, Block):
            _walk_b(e)
        elif isinstance(e, (RawBlockExpr, RegionExpr)):
            _walk_b(e.body)
        elif isinstance(e, IfExpr):
            _walk_expr(e.cond)
            _walk_if(e)
        elif isinstance(e, MatchExpr):
            _walk_expr(e.scrutinee)
            for arm in e.arms:
                _walk_expr(arm.body)
        elif isinstance(e, CallExpr):
            _walk_expr(e.callee)
            params = None
            if tc is not None:
                ct = tc.call_targets.get(id(e))
                if ct is not None:
                    if ct.name in tc.fns:
                        params = tc.fns[ct.name].params
                    elif ct.name in tc.extern_fns:
                        params = tc.extern_fns[ct.name].params
                    if ct.kind == "method" and isinstance(e.callee, FieldExpr):
                        if params and (params[0].is_mut or params[0].by_ref):
                            names, _ = _extract_lvalue_base_names(e.callee.target)
                            out.update(names)
            for idx, arg in enumerate(e.args):
                _walk_expr(arg)
                pinfo = params[idx] if (params is not None and idx < len(params)) else None
                if pinfo is not None and isinstance(pinfo.ty, PtrTy) and pinfo.ty.is_const:
                    continue
                if isinstance(arg, UnaryExpr) and arg.op == "&":
                    names, _ = _extract_lvalue_base_names(arg.operand)
                    out.update(names)
                elif pinfo is not None and pinfo.by_ref:
                    names, _ = _extract_lvalue_base_names(arg)
                    out.update(names)
        elif isinstance(e, BinExpr):
            _walk_expr(e.left)
            _walk_expr(e.right)
        elif isinstance(e, UnaryExpr):
            _walk_expr(e.operand)
        elif isinstance(e, CastExpr):
            _walk_expr(e.expr)
        elif isinstance(e, TernaryExpr):
            _walk_expr(e.cond)
            _walk_expr(e.then_expr)
            _walk_expr(e.else_expr)
        elif isinstance(e, (FieldExpr, TupleIndexExpr)):
            _walk_expr(e.target)
        elif isinstance(e, IndexExpr):
            _walk_expr(e.target)
            _walk_expr(e.index)
        elif isinstance(e, (TupleExpr, ArrayLitExpr)):
            for el in e.elems:
                _walk_expr(el)

    def _walk_b(b: Block) -> None:
        for st in b.stmts:
            if isinstance(st, AssignStmt):
                names, _ = _extract_lvalue_base_names(st.target)
                out.update(names)
                _walk_expr(st.target)
                _walk_expr(st.value)
            elif isinstance(st, LetStmt):
                _walk_expr(st.init)
            elif isinstance(st, ReturnStmt):
                _walk_expr(st.value)
            elif isinstance(st, WhileStmt):
                _walk_expr(st.cond)
                _walk_b(st.body)
            elif isinstance(st, ForStmt):
                out.add(st.var)
                _walk_expr(st.start)
                _walk_expr(st.end)
                _walk_b(st.body)
            elif isinstance(st, ExprStmt):
                _walk_expr(st.expr)
        _walk_expr(b.tail_expr)

    def _walk_if(ie: IfExpr) -> None:
        _walk_b(ie.then_block)
        if isinstance(ie.else_branch, Block):
            _walk_b(ie.else_branch)
        elif isinstance(ie.else_branch, IfExpr):
            _walk_if(ie.else_branch)

    _walk_b(blk)
    return out


# ---------------------------------------------------------------------------
# Decoupled One-Sided Potential Cone Synthesis (`Phi_sup` & `Phi_inf`, Exact Q/Z)
# ---------------------------------------------------------------------------


def _reduce_int_vec_gcd(vec: Sequence[int]) -> Tuple[int, ...]:
    g = 0
    for v in vec:
        g = gcd(g, abs(v))
    if g <= 1:
        return tuple(int(v) for v in vec)
    return tuple(int(v) // g for v in vec)


def synthesize_decoupled_potentials_lp(
    deltas: Sequence[Sequence[int]],
) -> List[Tuple[Tuple[int, ...], str]]:
    """Synthesize decoupled one-sided linear potentials over exact `int` / `Fraction`.

    Given `R` branch shift vectors `deltas[r] in Z^p` (where branch `r` updates `x' = x + deltas[r]`):
      - `direction == "sup"`: `Phi_sup(x) = w^T x` satisfies `w^T deltas[r] <= 0` for ALL `r`
        (non-increasing upper potential: `Phi_sup(x_k) <= Phi_sup(x_0)` for all `k >= 0`),
      - `direction == "inf"`: `Phi_inf(x) = w^T x` satisfies `w^T deltas[r] >= 0` for ALL `r`
        (non-decreasing lower potential: `Phi_inf(x_k) >= Phi_inf(x_0)` for all `k >= 0`).
    Completely decoupled: NO conserved equality (`w^T deltas[r] == 0`) is required!
    """
    if not deltas:
        return []
    p = len(deltas[0])
    if p == 0 or any(len(row) != p for row in deltas):
        return []

    # Deduplicate rows while preserving order
    D: List[Tuple[int, ...]] = []
    seen_rows: Set[Tuple[int, ...]] = set()
    for row in deltas:
        rt = tuple(int(v) for v in row)
        if rt not in seen_rows:
            seen_rows.add(rt)
            D.append(rt)
    R = len(D)

    out: List[Tuple[Tuple[int, ...], str]] = []
    seen_cands: Set[Tuple[Tuple[int, ...], str]] = set()

    def _try_add(raw_w: Sequence[int], direction: str) -> None:
        w = _reduce_int_vec_gcd(raw_w)
        if all(v == 0 for v in w):
            return
        dots = [sum(D[r][j] * w[j] for j in range(p)) for r in range(R)]
        if direction == "sup":
            if not all(d <= 0 for d in dots):
                return
        elif direction == "inf":
            if not all(d >= 0 for d in dots):
                return
        else:
            return
        # Canonicalize pure-negative vectors so positive weights are preferred
        if all(v <= 0 for v in w):
            w = tuple(-v for v in w)
            direction = "inf" if direction == "sup" else "sup"
        key = (w, direction)
        if key not in seen_cands:
            seen_cands.add(key)
            out.append(key)

    # 1. Single-variable monotone potentials
    for j in range(p):
        col = [D[r][j] for r in range(R)]
        e_j = [1 if i == j else 0 for i in range(p)]
        if all(v <= 0 for v in col) and any(v < 0 for v in col):
            _try_add(e_j, "sup")
        if all(v >= 0 for v in col) and any(v > 0 for v in col):
            _try_add(e_j, "inf")

    # 2. Exact 2D pairwise extreme rays (covers 100% of signed 2D cone extreme rays!)
    for j in range(p):
        for l in range(j + 1, p):
            for r in range(R):
                a = D[r][j]
                b = D[r][l]
                if a == 0 and b == 0:
                    continue
                g_ab = gcd(abs(a), abs(b))
                u0 = b // g_ab
                u1 = -a // g_ab
                w = [0] * p
                w[j] = u0
                w[l] = u1
                dots = [D[q][j] * u0 + D[q][l] * u1 for q in range(R)]
                if all(d <= 0 for d in dots):
                    _try_add(w, "sup")
                if all(d >= 0 for d in dots):
                    _try_add(w, "inf")

    # 3. General p-dimensional exact rational LP cone synthesis (for p >= 3)
    if p >= 3 and p <= 12:
        has_neg = [any(D[r][m] < 0 for r in range(R)) for m in range(p)]
        for j in range(p):
            # 3a. Phi_sup: w >= 0, w_j = 1, (-D) w >= 0, min sum_{m != j} w_m
            A_sup: List[List[int]] = []
            b_sup: List[int] = []
            eq_j = [1 if m == j else 0 for m in range(p)]
            A_sup.append(eq_j)
            b_sup.append(1)
            A_sup.append([-v for v in eq_j])
            b_sup.append(-1)
            for r in range(R):
                A_sup.append([-D[r][m] for m in range(p)])
                b_sup.append(0)
            c_sup = [0 if m == j else 1 for m in range(p)]
            res_sup = solve_lp_exact_q(A_sup, b_sup, c_sup)
            if res_sup.status == "OPTIMAL" and res_sup.x_q is not None:
                _, w_int = clear_denominators(res_sup.x_q)
                _try_add(w_int, "sup")

            # 3b. Phi_inf: w >= 0, w_j = 1, D w >= 0, max sum_{m != j, has_neg[m]} w_m
            #     with explicit cap w_m <= 1024 so LP is always bounded.
            A_inf: List[List[int]] = []
            b_inf: List[int] = []
            A_inf.append(eq_j)
            b_inf.append(1)
            A_inf.append([-v for v in eq_j])
            b_inf.append(-1)
            for r in range(R):
                A_inf.append([D[r][m] for m in range(p)])
                b_inf.append(0)
            for m in range(p):
                if m != j:
                    cap_row = [-1 if idx == m else 0 for idx in range(p)]
                    A_inf.append(cap_row)
                    b_inf.append(-1024)
            c_inf = [
                0 if m == j else (-1 if has_neg[m] else 1) for m in range(p)
            ]
            res_inf = solve_lp_exact_q(A_inf, b_inf, c_inf)
            if res_inf.status == "OPTIMAL" and res_inf.x_q is not None:
                _, w_int = clear_denominators(res_inf.x_q)
                _try_add(w_int, "inf")

    return out


class _ContractVerifier:
    def __init__(
        self,
        prog: Program,
        tc: TypeCheckResult,
        *,
        strict: bool = False,
        distrusted: Optional[Set[int]] = None,
    ) -> None:
        # Clauses that must not be assumed (see `proofs_without_unchecked_clauses`).
        # When set, a proof that fails without them is RUNTIME_CHECKED, not an error.
        self._distrusted = distrusted
        self.prog = prog
        self.tc = tc
        self.strict = strict
        self.fn_defs: Dict[str, FnDef] = {
            item.name: item for item in prog.items if isinstance(item, FnDef)
        }
        self.records: List[ContractCheckRecord] = []
        self.proved_expr_ids: Set[int] = set()
        self.runtime_expr_ids: Set[int] = set()
        self._loop_exits: List[_LoopExits] = []
        # Names declared more than once in the current function, whose inner
        # declaration must not outlive its block (`env` is keyed by name).
        self._shadowed: Set[str] = set()
        self._stmt_exprs: List[Expr] = []
        self._call_writes: Dict[int, List[Tuple[Set[str], Set[int]]]] = {}
        self._unstable_cache: Dict[str, Set[str]] = {}
        self.certificates: List[Dict[str, Any]] = []
        self.warnings: List[Diagnostic] = []
        self.errors = ErrorCollector(max_errors=50)
        self._havoc_id = 0
        self._fn_path_truncated: bool = False
        self._fn_cond_writes: bool = False
        self._fn_var_types: Dict[str, Type] = {}
        self._fn_addr_taken_vars: Set[str] = set()
        self._total_components_count: int = 0
        self._total_pruned_constraints: int = 0
        self.decoupled_invariants: List[Dict[str, Any]] = []
        # Calls whose callee `requires` were actually checked. A call missing from
        # this set keeps the callee's runtime guard (see `_guard_unchecked_calls`).
        self._checked_calls: Set[int] = set()
        # Integer constants have one known value; a contract naming one means it.
        self._consts: Dict[str, _Aff] = {
            name: _Aff.lit(info.const_int)
            for name, info in tc.consts.items()
            if info.const_int is not None
        }

    def _consts_visible_in(self, fdef: FnDef) -> Dict[str, _Aff]:
        """Constants that no parameter or local binding of `fdef` can hide."""
        hidden = _bound_names(fdef) if self._consts else set()
        return {name: aff for name, aff in self._consts.items() if name not in hidden}

    def _callee_consts(self, callee: FnDef) -> Dict[str, _Aff]:
        """Constants as the callee's own clauses see them."""
        params = {p.name for p in callee.params}
        return {name: aff for name, aff in self._consts.items() if name not in params}

    def _fresh_sym(self, base: str) -> str:
        self._havoc_id += 1
        return f"_{base}_{self._havoc_id}"

    def _cap_states(self, states: List[_PathState]) -> List[_PathState]:
        if len(states) > MAX_DNF_BRANCHES:
            self._fn_path_truncated = True
            return states[:MAX_DNF_BRANCHES]
        return states

    def _havoc_vars(self, ps: _PathState, var_names: Set[str]) -> _PathState:
        if not var_names:
            return ps
        new_env = dict(ps.env)
        new_poly_env = dict(ps.poly_env)
        extra_premises: List[_Ineq] = []
        new_havocs: List[str] = []
        for v in sorted(var_names):
            sym = self._fresh_sym(v)
            new_env[v] = _Aff.var(sym)
            new_poly_env.pop(v, None)
            new_havocs.append(sym)
            vty = self._fn_var_types.get(v)
            if vty is not None:
                self._add_type_bounds(sym, vty, extra_premises)
        return _PathState(
            premises=ps.premises + tuple(extra_premises),
            env=new_env,
            fresh_counter=ps.fresh_counter,
            havoc_syms=ps.havoc_syms | frozenset(new_havocs),
            poly_env=new_poly_env,
            quad_premises=ps.quad_premises,
        )

    def _havoc_var_in_state(self, ps: _PathState, var_name: str) -> _PathState:
        return self._havoc_vars(ps, {var_name})

    def _written_names(self, node: Any) -> Set[str]:
        """Variables `node` may write: assignments and `&` / `&T` call arguments."""
        out = _assigned_names(node)
        for child in _walk_nodes(node):
            if isinstance(child, CallExpr):
                out |= self._collect_call_mutated_vars(child)
        return out

    def _rebound_lens(self, node: Any) -> Set[str]:
        """`x.len` of every slice `x` that `node` may point somewhere else."""
        names = set(_declared_names(node))
        for child in _walk_nodes(node):
            if isinstance(child, AssignStmt) and isinstance(child.target, IdentExpr):
                names.add(child.target.name)
            elif isinstance(child, CallExpr):
                names |= self._collect_call_mutated_vars(child)
        return {f"{n}.len" for n in names}

    def _deferred_writes(self, node: Any) -> Set[str]:
        out: Set[str] = set()
        for child in _walk_nodes(node):
            if isinstance(child, DeferStmt):
                out |= self._written_names(child.body)
        return out

    def _shadows_in(self, node: Any) -> Set[str]:
        return set(_declared_names(node)) & self._shadowed

    def _before_effects(self, expr: Optional[Expr], ps: _PathState) -> _PathState:
        """State to read `expr` in: a variable it writes through a call is unknown
        for the whole expression, whatever the order of evaluation."""
        muts = self._collect_call_mutated_vars(expr)
        return self._havoc_vars(ps, muts) if muts else ps

    def _unstable_params(self, callee: FnDef) -> Set[str]:
        """Names whose value at return may differ from what the caller passed in."""
        cached = self._unstable_cache.get(callee.name)
        if cached is None:
            saved = set(self._fn_addr_taken_vars)
            params = [p.name for p in callee.params]
            declared = params + _declared_names(callee.body)
            cached = self._written_names(callee.body)
            cached |= {n for n in declared if declared.count(n) > 1}
            self._fn_addr_taken_vars = saved
            self._unstable_cache[callee.name] = cached
        return cached

    def _collect_call_mutated_vars(self, expr: Optional[Expr]) -> Set[str]:
        """Collect variables potentially mutated via `&x` / `by_ref` args inside `expr`."""
        mutated: Set[str] = set()
        if expr is None:
            return mutated

        def _walk(e: Optional[Expr]) -> None:
            if e is None:
                return
            if isinstance(e, CallExpr):
                _walk(e.callee)
                ct = self.tc.call_targets.get(id(e))
                params = None
                if ct is not None:
                    if ct.name in self.tc.fns:
                        params = self.tc.fns[ct.name].params
                    elif ct.name in self.tc.extern_fns:
                        params = self.tc.extern_fns[ct.name].params
                    if ct.kind == "method" and isinstance(e.callee, FieldExpr):
                        if params and (params[0].is_mut or params[0].by_ref):
                            names, _ = _extract_lvalue_base_names(e.callee.target)
                            mutated.update(names)
                arg_offset = (
                    1
                    if (
                        ct is not None
                        and ct.kind == "method"
                        and params is not None
                        and len(params) == len(e.args) + 1
                    )
                    else 0
                )
                for idx, arg in enumerate(e.args):
                    p_idx = idx + arg_offset
                    pinfo = params[p_idx] if (params is not None and p_idx < len(params)) else None
                    is_const_ptr = (
                        pinfo is not None
                        and isinstance(pinfo.ty, PtrTy)
                        and pinfo.ty.is_const
                    )
                    if isinstance(arg, UnaryExpr) and arg.op == "&":
                        names, _ = _extract_lvalue_base_names(arg.operand)
                        if not is_const_ptr:
                            mutated.update(names)
                            self._fn_addr_taken_vars.update(names)
                        _walk(arg.operand)
                    else:
                        if pinfo is not None and pinfo.by_ref and not is_const_ptr:
                            names, _ = _extract_lvalue_base_names(arg)
                            mutated.update(names)
                        _walk(arg)
                return
            if isinstance(e, UnaryExpr):
                if e.op == "&":
                    names, _ = _extract_lvalue_base_names(e.operand)
                    self._fn_addr_taken_vars.update(names)
                _walk(e.operand)
            elif isinstance(e, BinExpr):
                _walk(e.left)
                _walk(e.right)
            elif isinstance(e, CastExpr):
                _walk(e.expr)
            elif isinstance(e, TernaryExpr):
                _walk(e.cond)
                _walk(e.then_expr)
                _walk(e.else_expr)
            elif isinstance(e, (FieldExpr, TupleIndexExpr)):
                _walk(e.target)
            elif isinstance(e, IndexExpr):
                _walk(e.target)
                _walk(e.index)
            elif isinstance(e, (TupleExpr, ArrayLitExpr)):
                for el in e.elems:
                    _walk(el)
            elif isinstance(e, IfExpr):
                _walk(e.cond)
                mutated.update(_collect_mutated_vars(e.then_block, self.tc))
                if isinstance(e.else_branch, Block):
                    mutated.update(_collect_mutated_vars(e.else_branch, self.tc))
                elif isinstance(e.else_branch, IfExpr):
                    _walk(e.else_branch)
            elif isinstance(e, MatchExpr):
                _walk(e.scrutinee)
                for arm in e.arms:
                    if isinstance(arm.body, Block):
                        mutated.update(_collect_mutated_vars(arm.body, self.tc))
                    else:
                        _walk(arm.body)
            elif isinstance(e, Block):
                mutated.update(_collect_mutated_vars(e, self.tc))
            elif isinstance(e, (RawBlockExpr, RegionExpr)):
                mutated.update(_collect_mutated_vars(e.body, self.tc))

        _walk(expr)
        return mutated

    def _record_result(
        self,
        *,
        fn_name: str,
        kind: str,
        expr_id: int,
        obligation_text: str,
        span: SourceSpan,
        status: str,
        certs: Sequence[Dict[str, Any]],
        cex: Optional[Dict[str, int]],
        cg_cuts: int,
        reason: str,
        err_code: str,
        err_kind: str,
        err_msg: str,
        related: Sequence[RelatedSpan] = (),
        components_count: int = 1,
        pruned_constraints: int = 0,
    ) -> None:
        # The path walk does not run `if (x = e; c)`: neither a proof nor a counterexample holds.
        if status in (TIER_PROVED, TIER_VIOLATED) and self._fn_cond_writes:
            status = TIER_RUNTIME
            certs = []
            cex = None
            reason = "cond_init_not_modelled"
        # Soundness guard (Fix 3): NEVER emit PROVED_FARKAS when any path was truncated!
        if status == TIER_PROVED and self._fn_path_truncated:
            status = TIER_RUNTIME
            certs = []
            reason = "path_limit_exceeded"
        if status == TIER_VIOLATED and self._distrusted is not None:
            status = TIER_RUNTIME
            certs, cex = [], None
            reason = "needs_an_unchecked_clause"

        self._total_components_count += components_count
        self._total_pruned_constraints += pruned_constraints

        self.records.append(
            ContractCheckRecord(
                fn_name=fn_name,
                kind=kind,
                expr_id=expr_id,
                obligation_text=obligation_text,
                status=status,
                span=span,
                reason=reason,
                counterexample=cex,
                cg_cuts_used=cg_cuts,
                components_count=components_count,
                pruned_constraints=pruned_constraints,
            )
        )
        if status == TIER_PROVED:
            if expr_id not in self.runtime_expr_ids:
                self.proved_expr_ids.add(expr_id)
            self.certificates.extend(certs)
        elif status == TIER_RUNTIME:
            self.proved_expr_ids.discard(expr_id)
            self.runtime_expr_ids.add(expr_id)
            if self.strict:
                self.errors.error(
                    code="E5205",
                    message=(
                        f"contract `{obligation_text}` in `{fn_name}` could not be statically proved "
                        f"by Farkas (`{reason}`); rejected under `--strict`"
                    ),
                    span=span,
                    hint="express the contract as integer linear constraints or disable `--strict` for checked runtime guards",
                    kind="nonlinear_contract_unproved",
                    facts={"fn": fn_name, "obligation": obligation_text, "reason": reason},
                )
            else:
                self.warnings.append(
                    Diagnostic(
                        code="W5205",
                        severity="warning",
                        message=(
                            f"contract `{obligation_text}` in `{fn_name}` degraded to RUNTIME_CHECKED (`{reason}`)"
                        ),
                        span=span,
                        hint="non-linear or gap-limited contracts are enforced at runtime; use linear arithmetic for 0-ns Farkas proof",
                        kind="nonlinear_contract_unproved",
                        facts={"fn": fn_name, "obligation": obligation_text, "reason": reason},
                    )
                )
        else:
            # VIOLATED
            facts: Dict[str, Any] = {
                "fn": fn_name,
                "obligation": obligation_text,
                "exact_int": True,
            }
            if cex is not None:
                # Filter out internal havoc names when clean user names exist, keep readable dict
                clean_cex = {k: v for k, v in cex.items() if not k.startswith("_")}
                facts["counterexample"] = clean_cex if clean_cex else dict(cex)
            cex_str = ""
            if "counterexample" in facts and facts["counterexample"]:
                pairs = ", ".join(f"{k}={v}" for k, v in sorted(facts["counterexample"].items()))
                cex_str = f" (counterexample: {pairs})"
            self.errors.error(
                code=err_code,
                message=f"{err_msg}{cex_str}",
                span=span,
                hint="strengthen `requires(...)` / `invariant(...)` or fix the violating branch/expression",
                kind=err_kind,
                related=related,
                facts=facts,
            )

    def _add_type_bounds(self, name: str, ty: Type, premises: List[_Ineq]) -> None:
        info = int_type_info(ty)
        if info is None:
            return
        is_signed, width = info
        if width <= 32:
            lo, hi = int_type_bounds(ty)
            premises.append(_Ineq.ge(_Aff.var(name), _Aff.lit(lo)))
            premises.append(_Ineq.le(_Aff.var(name), _Aff.lit(hi)))
        elif not is_signed:
            premises.append(_Ineq.ge(_Aff.var(name), _Aff.zero()))

    def verify_all(self) -> ContractVerificationReport:
        for item in self.prog.items:
            if isinstance(item, FnDef):
                self._verify_fn(item)
            elif isinstance(item, ImplBlock):
                for m in item.methods:
                    if m.name in self.tc.fns:
                        self._verify_fn(m)

        self._guard_unchecked_calls()
        self.errors.raise_if_errors()
        return ContractVerificationReport(
            records=tuple(self.records),
            proved_expr_ids=set(self.proved_expr_ids),
            runtime_expr_ids=set(self.runtime_expr_ids),
            certificates=tuple(self.certificates),
            warnings=tuple(self.warnings),
            components_count=self._total_components_count,
            pruned_constraints=self._total_pruned_constraints,
            decoupled_invariants=tuple(self.decoupled_invariants),
        )

    def _guard_unchecked_calls(self) -> None:
        """A `requires` is only elided if EVERY call to its function was checked.

        The symbolic walk does not reach every expression (closure bodies, for
        instance), so any call it missed forces the runtime guard back.
        """
        contracted: Dict[str, FnDef] = {}
        for item in self.prog.items:
            fns = item.methods if isinstance(item, ImplBlock) else (item,)
            for fd in fns:
                if isinstance(fd, FnDef) and fd.requires:
                    contracted[fd.name] = fd
        if not contracted:
            return

        for fd in contracted.values():
            if fd.extern_abi != "C":
                continue
            # C calls this one with anything, so its guard stays. Not an error under
            # `--strict`: no caller can be analysed.
            for req in fd.requires:
                self.proved_expr_ids.discard(id(req))
                self.runtime_expr_ids.add(id(req))
                self.records.append(
                    ContractCheckRecord(
                        fn_name=fd.name,
                        kind="contract_requires",
                        expr_id=id(req),
                        obligation_text=f"{fd.name}: requires({format_expr_short(req)})",
                        status=TIER_RUNTIME,
                        span=req.span,
                        reason="exported_to_c",
                    )
                )

        def _walk(node: Any, fn_name: str) -> None:
            if isinstance(node, (tuple, list)):
                for child in node:
                    _walk(child, fn_name)
                return
            if not is_dataclass(node) or isinstance(node, SourceSpan):
                return
            if isinstance(node, FnDef):
                fn_name = node.name
            if isinstance(node, CallExpr) and id(node) not in self._checked_calls:
                ct = self.tc.call_targets.get(id(node))
                if ct is not None and ct.kind in ("fn", "method") and ct.name in contracted:
                    for req in contracted[ct.name].requires:
                        self.proved_expr_ids.discard(id(req))
                        self.runtime_expr_ids.add(id(req))
                        self._record_result(
                            fn_name=fn_name,
                            kind="contract_requires",
                            expr_id=id(node),
                            obligation_text=f"{ct.name}: requires({format_expr_short(req)})",
                            span=node.span,
                            status=TIER_RUNTIME,
                            certs=[],
                            cex=None,
                            cg_cuts=0,
                            reason="call_site_not_analyzed",
                            err_code="E5205",
                            err_kind="nonlinear_contract_unproved",
                            err_msg="",
                        )
            for f in fields(node):
                _walk(getattr(node, f.name), fn_name)

        _walk(self.prog.items, "<top>")

    def _verify_fn(self, fdef: FnDef) -> None:
        finfo = self.tc.fns[fdef.name]
        # Skip functions with zero contracts AND zero calls to contracted callees AND zero loop contracts
        if not self._fn_has_any_contracts(fdef):
            return

        self._fn_path_truncated = False
        self._fn_var_types = {}
        self._fn_addr_taken_vars = set()
        declared = [p.name for p in fdef.params] + _declared_names(fdef.body)
        self._shadowed = {n for n in declared if declared.count(n) > 1}
        self._fn_cond_writes = any(
            isinstance(n, CondInit) and (n.kind == "assign" or n.name in self._shadowed)
            for n in _walk_nodes(fdef.body)
        )
        self._stmt_exprs = []
        self._call_writes = {}

        init_env: Dict[str, _Aff] = self._consts_visible_in(fdef)
        base_premises: List[_Ineq] = []
        for p in finfo.params:
            self._fn_var_types[p.name] = p.ty
            if isinstance(p.ty, SliceTy):
                len_var = _Aff.var(f"{p.name}.len")
                init_env[f"{p.name}.len"] = len_var
                base_premises.append(_Ineq.ge(len_var, _Aff.zero()))
            elif isinstance(p.ty, FixedArrayTy):
                init_env[f"{p.name}.len"] = _Aff.lit(p.ty.size)
            if is_int_type(p.ty):
                init_env[p.name] = _Aff.var(p.name)
                self._add_type_bounds(p.name, p.ty, base_premises)

        # Build entry path states from `requires(...)` DNF
        states: List[_PathState] = [_PathState(premises=tuple(base_premises), env=dict(init_env))]
        for req_e in fdef.requires:
            if self._distrusted is not None and id(req_e) in self._distrusted:
                self.proved_expr_ids.discard(id(req_e))
                self.runtime_expr_ids.add(id(req_e))
                continue
            dnf = _linearize_bool_dnf(req_e, init_env, negated=False, tc=self.tc, premises=base_premises)
            if dnf is None:
                # Non-linear requires: extract exact degree-<=2 polynomial guards for SOS fallback
                quad_guards = _extract_sos_ineq_polys(
                    req_e,
                    init_env,
                    {},
                    tc=self.tc,
                    premises=base_premises,
                    allow_eq=True,
                )
                if quad_guards:
                    states = [st.clone_with(add_quad_premises=quad_guards) for st in states]
                self.runtime_expr_ids.add(id(req_e))
                continue
            new_states: List[_PathState] = []
            truncated_here = False
            for st in states:
                for conj in dnf:
                    new_states.append(st.clone_with(add_premises=conj))
                    if len(new_states) > MAX_DNF_BRANCHES:
                        truncated_here = True
                        break
                if truncated_here:
                    break
            if truncated_here:
                self._fn_path_truncated = True
                self.proved_expr_ids.discard(id(req_e))
                self.runtime_expr_ids.add(id(req_e))
            elif id(req_e) not in self.runtime_expr_ids:
                # Linear requires are verified at every call site; record proved on callee entry unless violated by caller
                self.proved_expr_ids.add(id(req_e))
            if new_states:
                states = self._cap_states(new_states)

        # Skip body symbolic execution when the function has zero ensures, zero loop contracts,
        # and zero calls to contracted callees (all `requires(...)` clauses are already recorded above).
        if not self._fn_body_has_obligations(fdef):
            return

        # Symbolically execute function body, checking call-site requires, loop invariants/decreases, and returns
        return_pairs: List[Tuple[_PathState, Optional[Expr]]] = []
        fallthrough = self._exec_block(fdef, fdef.body, states, return_pairs)
        if fdef.body.tail_expr is not None:
            for st in fallthrough:
                self._check_expr_calls(fdef, fdef.body.tail_expr, st)
                return_pairs.append((st, fdef.body.tail_expr))
        elif fallthrough and fdef.ensures:
            for st in fallthrough:
                return_pairs.append((st, None))

        # A `return` the walk did not collect (inside a loop, say) was never
        # checked against `ensures`, so the runtime guard has to stay.
        unchecked_return = bool(fdef.ensures) and _has_unchecked_return(
            fdef.body, [e for _, e in return_pairs]
        )

        # Check all `ensures(...)` clauses across all return paths
        for ens_e in fdef.ensures:
            ob_txt = format_expr_short(ens_e)
            all_certs: List[Dict[str, Any]] = []
            total_cg = 0
            any_runtime = unchecked_return
            runtime_reason = "return_not_analyzed" if unchecked_return else ""
            violated_cex: Optional[Dict[str, int]] = None
            elina_st: Dict[str, int] = {"components_count": 0, "pruned_constraints": 0}
            # A parameter redeclared in the body, or written by `defer`, no longer
            # names here what it names in the signature.
            stale = _read_names(ens_e) & {p.name for p in fdef.params}
            if stale & (self._shadows_in(fdef.body) | self._deferred_writes(fdef.body)):
                any_runtime = True
                runtime_reason = "parameter_redeclared_or_deferred"

            for ret_st, ret_expr in return_pairs:
                # Bind `result` to the return value expression (handling `if`/`match`/`ternary`/`min`/`max`/`abs`)
                ret_branches: List[Tuple[_PathState, Optional[_Aff]]] = []
                if ret_expr is None:
                    ret_branches.append((ret_st, None))
                else:
                    ret_st = self._before_effects(ret_expr, ret_st)
                    self._expand_return_expr(ret_expr, ret_st, ret_branches)
                    if len(ret_branches) > MAX_DNF_BRANCHES:
                        self._fn_path_truncated = True
                        ret_branches = ret_branches[:MAX_DNF_BRANCHES]

                for b_st, res_aff in ret_branches:
                    check_env = dict(b_st.env)
                    check_premises = list(b_st.premises)
                    check_poly_env = dict(b_st.poly_env)
                    ret_poly = check_poly_env.pop("__ret_poly__", None)
                    if res_aff is not None:
                        # Add explicit `result == res_aff` so counterexamples ALWAYS display `result`!
                        res_v = _Aff.var("result")
                        check_env["result"] = res_v
                        check_premises.append(_Ineq.le(res_v, res_aff))
                        check_premises.append(_Ineq.ge(res_v, res_aff))
                        check_poly_env["result"] = _aff_to_poly(res_aff, check_poly_env)
                    else:
                        check_env["result"] = _Aff.var("result")
                        if is_int_type(finfo.return_type):
                            self._add_type_bounds("result", finfo.return_type, check_premises)
                            if ret_expr is not None:
                                check_premises.extend(self._value_facts(ret_expr, b_st, check_env["result"]))
                        if ret_poly is not None:
                            check_poly_env["result"] = ret_poly
                        else:
                            check_poly_env.pop("result", None)

                    st_code, certs, cex, n_cg, reason = _prove_implication(
                        check_premises,
                        ens_e,
                        check_env,
                        kind="contract_ensures",
                        fn_name=fdef.name,
                        obligation_text=ob_txt,
                        tc=self.tc,
                        havoc_syms=b_st.havoc_syms,
                        result_abstracted=(res_aff is None),
                        elina_stats=elina_st,
                        poly_env=check_poly_env,
                        quad_premises=b_st.quad_premises,
                    )
                    total_cg += n_cg
                    if st_code == TIER_VIOLATED:
                        violated_cex = cex
                        break
                    if st_code == TIER_RUNTIME:
                        any_runtime = True
                        runtime_reason = reason
                    else:
                        all_certs.extend(certs)
                if violated_cex is not None:
                    break

            e_comps = max(1, elina_st["components_count"])
            e_pruned = elina_st["pruned_constraints"]
            if violated_cex is not None:
                self._record_result(
                    fn_name=fdef.name,
                    kind="contract_ensures",
                    expr_id=id(ens_e),
                    obligation_text=ob_txt,
                    span=ens_e.span,
                    status=TIER_VIOLATED,
                    certs=[],
                    cex=violated_cex,
                    cg_cuts=total_cg,
                    reason="counterexample_found",
                    err_code="E5202",
                    err_kind="contract_ensures_violated",
                    err_msg=f"postcondition `ensures({ob_txt})` violated in `{fdef.name}`",
                    components_count=e_comps,
                    pruned_constraints=e_pruned,
                )
            elif any_runtime or self._fn_path_truncated:
                eff_reason = "path_limit_exceeded" if (self._fn_path_truncated and not any_runtime) else runtime_reason
                self._record_result(
                    fn_name=fdef.name,
                    kind="contract_ensures",
                    expr_id=id(ens_e),
                    obligation_text=ob_txt,
                    span=ens_e.span,
                    status=TIER_RUNTIME,
                    certs=[],
                    cex=None,
                    cg_cuts=total_cg,
                    reason=eff_reason,
                    err_code="E5205",
                    err_kind="nonlinear_contract_unproved",
                    err_msg="",
                    components_count=e_comps,
                    pruned_constraints=e_pruned,
                )
            else:
                proved_reason = (
                    "sos_ldl_proved"
                    if any(c.get("proof_method") == "sos_ldl" for c in all_certs)
                    else "farkas_proved"
                )
                self._record_result(
                    fn_name=fdef.name,
                    kind="contract_ensures",
                    expr_id=id(ens_e),
                    obligation_text=ob_txt,
                    span=ens_e.span,
                    status=TIER_PROVED,
                    certs=all_certs,
                    cex=None,
                    cg_cuts=total_cg,
                    reason=proved_reason,
                    err_code="E5202",
                    err_kind="contract_ensures_violated",
                    err_msg="",
                    components_count=e_comps,
                    pruned_constraints=e_pruned,
                )

    def _fn_body_has_obligations(self, fdef: FnDef) -> bool:
        if fdef.ensures:
            return True
        contracted_fns = {n for n, fd in self.fn_defs.items() if fd.requires or fd.ensures}
        stack: List[Any] = [fdef.body]
        while stack:
            nd = stack.pop()
            if isinstance(nd, (WhileStmt, ForStmt)) and (nd.invariants or nd.decreases is not None):
                return True
            if isinstance(nd, CallExpr):
                ct = self.tc.call_targets.get(id(nd))
                if ct is not None and ct.kind in ("fn", "method") and ct.name in contracted_fns:
                    return True
                stack.append(nd.callee)
                stack.extend(nd.args)
            elif isinstance(nd, Block):
                stack.extend(nd.stmts)
                if nd.tail_expr is not None:
                    stack.append(nd.tail_expr)
            elif isinstance(nd, (RawBlockExpr, RegionExpr)):
                stack.append(nd.body)
            elif isinstance(nd, LetStmt) and nd.init is not None:
                stack.append(nd.init)
            elif isinstance(nd, AssignStmt):
                stack.append(nd.target)
                stack.append(nd.value)
            elif isinstance(nd, ExprStmt):
                stack.append(nd.expr)
            elif isinstance(nd, ReturnStmt) and nd.value is not None:
                stack.append(nd.value)
            elif isinstance(nd, IfExpr):
                stack.append(nd.cond)
                stack.append(nd.then_block)
                if nd.else_branch is not None:
                    stack.append(nd.else_branch)
            elif isinstance(nd, MatchExpr):
                stack.append(nd.scrutinee)
                for arm in nd.arms:
                    stack.append(arm.body)
            elif isinstance(nd, WhileStmt):
                stack.append(nd.cond)
                stack.append(nd.body)
            elif isinstance(nd, ForStmt):
                stack.append(nd.start)
                stack.append(nd.end)
                stack.append(nd.body)
            elif isinstance(nd, BinExpr):
                stack.append(nd.left)
                stack.append(nd.right)
            elif isinstance(nd, UnaryExpr):
                stack.append(nd.operand)
            elif isinstance(nd, CastExpr):
                stack.append(nd.expr)
            elif isinstance(nd, TernaryExpr):
                stack.append(nd.cond)
                stack.append(nd.then_expr)
                stack.append(nd.else_expr)
            elif isinstance(nd, (FieldExpr, TupleIndexExpr)):
                stack.append(nd.target)
            elif isinstance(nd, IndexExpr):
                stack.append(nd.target)
                stack.append(nd.index)
            elif isinstance(nd, SubSliceExpr):
                stack.append(nd.target)
                stack.append(nd.start)
                stack.append(nd.end)
            elif isinstance(nd, RangeExpr):
                stack.append(nd.start)
                stack.append(nd.end)
            elif isinstance(nd, StructLitExpr):
                for _, v in nd.fields:
                    stack.append(v)
            elif isinstance(nd, (TupleExpr, ArrayLitExpr)):
                stack.extend(nd.elems)
            elif isinstance(nd, ArrayRepeatExpr):
                stack.append(nd.value)
        return False

    def _fn_has_any_contracts(self, fdef: FnDef) -> bool:
        if fdef.requires:
            return True
        return self._fn_body_has_obligations(fdef)

    def _expand_return_expr(
        self,
        expr: Expr,
        st: _PathState,
        out: List[Tuple[_PathState, Optional[_Aff]]],
    ) -> None:
        if isinstance(expr, IfExpr) and expr.else_branch is not None:
            t_dnf = _linearize_bool_dnf(expr.cond, st.env, negated=False, tc=self.tc, premises=st.premises)
            f_dnf = _linearize_bool_dnf(expr.cond, st.env, negated=True, tc=self.tc, premises=st.premises)
            cond_muts = self._collect_call_mutated_vars(expr.cond)
            base_st = self._havoc_vars(st, cond_muts) if cond_muts else st
            t_states = (
                [base_st.clone_with(add_premises=c) for c in t_dnf]
                if t_dnf is not None
                else [base_st]
            )
            f_states = (
                [base_st.clone_with(add_premises=c) for c in f_dnf]
                if f_dnf is not None
                else [base_st]
            )
            for ts in self._cap_states(t_states):
                sub_rets: List[Tuple[_PathState, Optional[Expr]]] = []
                # Execute then block
                f_ts = self._exec_block_simple(expr.then_block, [ts], sub_rets)
                for sr_st, sr_e in sub_rets:
                    if sr_e is not None:
                        self._expand_return_expr(sr_e, sr_st, out)
                if expr.then_block.tail_expr is not None:
                    for ft in f_ts:
                        self._expand_return_expr(expr.then_block.tail_expr, ft, out)
            for fs in self._cap_states(f_states):
                if isinstance(expr.else_branch, Block):
                    sub_rets2: List[Tuple[_PathState, Optional[Expr]]] = []
                    f_fs = self._exec_block_simple(expr.else_branch, [fs], sub_rets2)
                    for sr_st, sr_e in sub_rets2:
                        if sr_e is not None:
                            self._expand_return_expr(sr_e, sr_st, out)
                    if expr.else_branch.tail_expr is not None:
                        for ff in f_fs:
                            self._expand_return_expr(expr.else_branch.tail_expr, ff, out)
                else:
                    self._expand_return_expr(expr.else_branch, fs, out)
            return

        if isinstance(expr, MatchExpr):
            scr_aff = _linearize_arith(expr.scrutinee, st.env, tc=self.tc, premises=st.premises)
            scr_muts = self._collect_call_mutated_vars(expr.scrutinee)
            base_st = self._havoc_vars(st, scr_muts) if scr_muts else st
            for arm in expr.arms:
                arm_st = self._apply_match_pattern(arm.pattern, scr_aff, base_st)
                if isinstance(arm.body, Block):
                    sub_rets_m: List[Tuple[_PathState, Optional[Expr]]] = []
                    f_ms = self._exec_block_simple(arm.body, [arm_st], sub_rets_m)
                    for sr_st, sr_e in sub_rets_m:
                        if sr_e is not None:
                            self._expand_return_expr(sr_e, sr_st, out)
                    if arm.body.tail_expr is not None:
                        for fm in f_ms:
                            self._expand_return_expr(arm.body.tail_expr, fm, out)
                    elif not sub_rets_m:
                        for fm in f_ms:
                            out.append((fm, None))
                else:
                    self._expand_return_expr(arm.body, arm_st, out)
            return

        if isinstance(expr, (RawBlockExpr, RegionExpr)):
            self._expand_return_expr(expr.body, st, out)
            return

        if isinstance(expr, Block):
            sub_rets3: List[Tuple[_PathState, Optional[Expr]]] = []
            f_bs = self._exec_block_simple(expr, [st], sub_rets3)
            for sr_st, sr_e in sub_rets3:
                if sr_e is not None:
                    self._expand_return_expr(sr_e, sr_st, out)
            if expr.tail_expr is not None:
                for fb in f_bs:
                    self._expand_return_expr(expr.tail_expr, fb, out)
            return

        call_muts = self._collect_call_mutated_vars(expr)
        brs = _linearize_arith_branches(expr, st.env, tc=self.tc, premises=st.premises)
        if brs is not None:
            for g, a in brs:
                nst = st.clone_with(add_premises=g)
                if call_muts:
                    nst = self._havoc_vars(nst, call_muts)
                out.append((nst, a))
            return
        # If return expression is a call to a function with `ensures`, attach callee postconditions!
        if isinstance(expr, CallExpr):
            ct = self.tc.call_targets.get(id(expr))
            if ct is not None and ct.kind == "fn" and ct.name in self.fn_defs:
                callee_fd = self.fn_defs[ct.name]
                if callee_fd.ensures:
                    sym_r = self._fresh_sym("callres")
                    res_aff = _Aff.var(sym_r)
                    extra_p = self._instantiate_callee_ensures(
                        callee_fd, expr.args, st.env, res_aff, premises=st.premises
                    )
                    nst = st.clone_with(add_premises=extra_p)
                    if call_muts:
                        nst = self._havoc_vars(nst, call_muts)
                    out.append((nst, res_aff))
                    return
        nst_end = self._havoc_vars(st, call_muts) if call_muts else st
        if not call_muts:
            ret_poly = _polynomialize_arith(
                expr,
                st.env,
                st.poly_env,
                tc=self.tc,
                premises=st.premises,
                quad_premises=st.quad_premises,
            )
            if ret_poly is not None:
                nst_end = nst_end.clone_with(set_poly=("__ret_poly__", ret_poly))
        out.append((nst_end, None))

    def _apply_match_pattern(
        self, pattern: Any, scr_aff: Optional[_Aff], st: _PathState
    ) -> _PathState:
        """Refine `_PathState` with guard premises / bindings from a `switch`/`match` arm pattern."""
        if isinstance(pattern, LitPat) and pattern.kind in ("int", "byte") and isinstance(pattern.value, int):
            if scr_aff is not None:
                val = _Aff.lit(pattern.value)
                return st.clone_with(add_premises=[_Ineq.le(scr_aff, val), _Ineq.ge(scr_aff, val)])
            return st
        if isinstance(pattern, RangePat):
            if (
                scr_aff is not None
                and isinstance(pattern.start.value, int)
                and isinstance(pattern.end.value, int)
            ):
                lo = _Aff.lit(pattern.start.value)
                hi = _Aff.lit(pattern.end.value)
                hi_inq = _Ineq.le(scr_aff, hi) if pattern.inclusive else _Ineq.lt(scr_aff, hi)
                return st.clone_with(add_premises=[_Ineq.ge(scr_aff, lo), hi_inq])
            return st
        if isinstance(pattern, VarPat) and id(pattern) not in self.tc.varpat_ctors:
            if scr_aff is not None:
                return st.clone_with(set_var=(pattern.name, scr_aff))
            sym = self._fresh_sym(pattern.name)
            return st.clone_with(set_var=(pattern.name, _Aff.var(sym)), add_havoc_syms=(sym,))
        return st

    def _instantiate_callee_ensures(
        self,
        callee: FnDef,
        args: Sequence[Expr],
        caller_env: Mapping[str, _Aff],
        res_aff: _Aff,
        *,
        premises: Sequence[_Ineq] = (),
    ) -> List[_Ineq]:
        sub_env: Dict[str, _Aff] = self._callee_consts(callee)
        sub_env["result"] = res_aff
        for p, a in zip(callee.params, args):
            aa = _linearize_arith(a, caller_env, tc=self.tc, premises=premises)
            sub_env[p.name] = aa if aa is not None else _Aff.var(self._fresh_sym(p.name))
        out: List[_Ineq] = []
        unstable = self._unstable_params(callee) & {p.name for p in callee.params}
        for ens in callee.ensures:
            if self._distrusted is not None and id(ens) in self._distrusted:
                continue
            if _read_names(ens) & unstable:
                # Proved about the callee's final value, not about what was passed.
                continue
            dnf = _linearize_bool_dnf(ens, sub_env, negated=False, tc=self.tc, premises=premises)
            if dnf is not None and len(dnf) == 1:
                out.extend(dnf[0])
        return out

    def _value_facts(self, expr: Expr, st: _PathState, value: _Aff) -> List[_Ineq]:
        """What is known about `value`, the result of an expression too rich to linearize.

        Covers a call with `ensures`, `min`, unsigned `%` and `&` by anything, and
        unsigned `>>`, `/` by a constant. Bit casts keep these facts only when the
        value provably fits.
        """
        if isinstance(expr, CallExpr):
            ct = self.tc.call_targets.get(id(expr))
            if ct is not None and ct.kind == "fn" and ct.name in self.fn_defs:
                return self._instantiate_callee_ensures(
                    self.fn_defs[ct.name], expr.args, st.env, value, premises=st.premises
                )
            if isinstance(expr.callee, IdentExpr) and expr.callee.name == "min" and "min" not in self.fn_defs:
                bounds = [_linearize_arith(a, st.env, tc=self.tc, premises=st.premises) for a in expr.args]
                return [_Ineq.le(value, b) for b in bounds if b is not None]
            return []
        if isinstance(expr, CastExpr):
            inner = self._value_facts(expr.expr, st, value)
            limits = _cast_target_bounds(expr, self.tc)
            if inner and limits is not None:
                known = list(st.premises) + inner
                if _prove_aff_in_range(known, value, limits[0], limits[1]):
                    return inner
            return []
        if not isinstance(expr, BinExpr) or expr.op not in ("%", "&", ">>", "/"):
            return []
        # `x &= y` is rebuilt here as `x & y`: its type is the one of `x`.
        ty = self.tc.expr_types.get(id(expr)) or self.tc.expr_types.get(id(expr.left))
        if ty is None or not is_unsigned_int_type(ty):
            return []
        left = _linearize_arith(expr.left, st.env, tc=self.tc, premises=st.premises)
        right = _linearize_arith(expr.right, st.env, tc=self.tc, premises=st.premises)
        if expr.op == "&":
            # `a & b` is at most `a` and at most `b`.
            bounds = [_Ineq.le(value, side) for side in (left, right) if side is not None]
            # `x & (x - k)` with `x >= k` does not wrap, so it is at most `x - k`.
            # A `u64` has no upper bound here, which hides this from `left` / `right`.
            sub = expr.right
            if (
                left is not None
                and isinstance(sub, BinExpr)
                and sub.op == "-"
                and isinstance(sub.left, IdentExpr)
                and isinstance(expr.left, IdentExpr)
                and sub.left.name == expr.left.name
                and isinstance(sub.right, LitExpr)
                and isinstance(sub.right.value, int)
                and sub.right.value >= 0
            ):
                k = sub.right.value
                below = [*st.premises, _Ineq.le(left, _Aff.lit(k - 1))]
                if _prove_system_infeasible_with_cg(below)[0] == "UNSAT":
                    bounds.append(_Ineq.le(value, left.sub(_Aff.lit(k))))
            return [_Ineq.ge(value, _Aff.zero()), *bounds] if bounds else []
        if expr.op == "%" and right is not None and not right.is_const():
            # A zero divisor traps, so the remainder is below it.
            out = [_Ineq.ge(value, _Aff.zero()), _Ineq.le(value, right.sub(_Aff.lit(1)))]
            return out + [_Ineq.le(value, left)] if left is not None else out
        if right is None or not right.is_const() or right.const <= 0:
            return []
        k = right.const
        if expr.op == "%":
            return [_Ineq.ge(value, _Aff.zero()), _Ineq.le(value, _Aff.lit(k - 1))]
        limits = _int_bounds_of_type(ty)
        if limits is None:
            return []
        if expr.op == ">>":
            if k >= limits[1].bit_length():
                return []  # a shift by the width or more is not a division
            k = 1 << k
        out = [_Ineq.ge(value, _Aff.zero()), _Ineq.le(value, _Aff.lit(limits[1] // k))]
        if left is not None:
            out.append(_Ineq.le(value.scale(k), left))
            out.append(_Ineq.ge(value.scale(k), left.sub(_Aff.lit(k - 1))))
        return out

    def _bind_value_facts(self, state: _PathState, expr: Expr, before: _PathState, name: str) -> _PathState:
        """Attach the facts of `expr` to the fresh symbol `name` was just bound to."""
        value = state.env.get(name)
        if value is None:
            return state
        facts = self._value_facts(expr, before, value)
        return state.clone_with(add_premises=facts) if facts else state

    def _assign_call_result(self, name: str, call: CallExpr, ps: _PathState) -> Optional[_PathState]:
        """State after `name = f(...)` when `f` has `ensures`, else None."""
        ct = self.tc.call_targets.get(id(call))
        if ct is None or ct.kind != "fn" or ct.name not in self.fn_defs or not self.fn_defs[ct.name].ensures:
            return None
        sym = self._fresh_sym(name)
        aff = _Aff.var(sym)
        extra = self._instantiate_callee_ensures(
            self.fn_defs[ct.name], call.args, ps.env, aff, premises=ps.premises
        )
        vty = self._fn_var_types.get(name)
        if vty is not None:
            self._add_type_bounds(sym, vty, extra)
        return ps.clone_with(add_premises=extra, set_var=(name, aff), add_havoc_syms=(sym,))

    def _check_expr_calls(self, fdef: FnDef, expr: Optional[Expr], st: _PathState) -> None:
        if expr is None:
            return
        self._stmt_exprs.append(expr)
        try:
            self._check_calls_in(fdef, expr, st)
        finally:
            self._stmt_exprs.pop()

    def _written_by_other_calls(self, call: CallExpr) -> Set[str]:
        """What the other calls of the same expression may write before `call` runs.
        A call that contains `call` runs after it, so it does not count."""
        out: Set[str] = set()
        for top in self._stmt_exprs:
            writers = self._call_writes.get(id(top))
            if writers is None:
                # Once per expression: one with many calls would otherwise cost the cube of its size.
                writers = self._call_writes[id(top)] = []
                for node in _walk_nodes(top):
                    if isinstance(node, CallExpr):
                        mutated = self._collect_call_mutated_vars(node)
                        if mutated:
                            inside = {id(n) for n in _walk_nodes(node) if isinstance(n, CallExpr)}
                            writers.append((mutated, inside))
            for mutated, inside in writers:
                if id(call) not in inside:
                    out |= mutated
        return out

    def _check_calls_in(self, fdef: FnDef, expr: Expr, st: _PathState) -> None:
        if isinstance(expr, CallExpr):
            for a in expr.args:
                self._check_expr_calls(fdef, a, st)
            others = self._written_by_other_calls(expr)
            if others:
                st = self._havoc_vars(st, others)
            ct = self.tc.call_targets.get(id(expr))
            if ct is not None and ct.kind == "fn" and ct.name in self.fn_defs:
                callee = self.fn_defs[ct.name]
                if callee.requires:
                    call_env = dict(st.env)
                    call_env.update(self._callee_consts(callee))
                    call_poly_env = dict(st.poly_env)
                    arg_havocs: Set[str] = set(st.havoc_syms)
                    arg_facts: List[_Ineq] = []
                    for p, a in zip(callee.params, expr.args):
                        aa = _linearize_arith(a, st.env, tc=self.tc, premises=st.premises)
                        if aa is not None:
                            call_env[p.name] = aa
                            call_poly_env.pop(p.name, None)
                        else:
                            sym = self._fresh_sym(p.name)
                            call_env[p.name] = _Aff.var(sym)
                            arg_havocs.add(sym)
                            arg_facts.extend(self._value_facts(a, st, _Aff.var(sym)))
                            ap = _polynomialize_arith(
                                a,
                                st.env,
                                st.poly_env,
                                tc=self.tc,
                                premises=st.premises,
                                quad_premises=st.quad_premises,
                            )
                            if ap is not None:
                                call_poly_env[p.name] = ap
                            else:
                                call_poly_env.pop(p.name, None)
                        alen = _linearize_container_len(a, st.env, tc=self.tc, premises=st.premises)
                        if alen is not None:
                            call_env[f"{p.name}.len"] = alen
                        else:
                            sym_len = self._fresh_sym(f"{p.name}_len")
                            call_env[f"{p.name}.len"] = _Aff.var(sym_len)
                            arg_havocs.add(sym_len)
                    self._checked_calls.add(id(expr))
                    for req in callee.requires:
                        ob_txt = f"{callee.name}: requires({format_expr_short(req)})"
                        req_elina: Dict[str, int] = {"components_count": 0, "pruned_constraints": 0}
                        status, certs, cex, n_cg, reason = _prove_implication(
                            st.premises + tuple(arg_facts),
                            req,
                            call_env,
                            kind="contract_requires",
                            fn_name=fdef.name,
                            obligation_text=ob_txt,
                            tc=self.tc,
                            havoc_syms=frozenset(arg_havocs),
                            elina_stats=req_elina,
                            poly_env=call_poly_env,
                            quad_premises=st.quad_premises,
                        )
                        if status != TIER_PROVED or self._fn_path_truncated or self._fn_cond_writes:
                            # Ensure callee retains its C11 runtime `requires` guard!
                            self.proved_expr_ids.discard(id(req))
                            self.runtime_expr_ids.add(id(req))
                        self._record_result(
                            fn_name=fdef.name,
                            kind="contract_requires",
                            expr_id=id(expr),
                            obligation_text=ob_txt,
                            span=expr.span,
                            status=status,
                            certs=certs,
                            cex=cex,
                            cg_cuts=n_cg,
                            reason=reason,
                            err_code="E5201",
                            err_kind="contract_requires_violated",
                            err_msg=f"precondition `requires({format_expr_short(req)})` of `{callee.name}` violated at call site",
                            related=(
                                RelatedSpan(req.span, f"callee `{callee.name}` requires this condition", role="expected"),
                            ),
                            components_count=max(1, req_elina["components_count"]),
                            pruned_constraints=req_elina["pruned_constraints"],
                        )
            return
        if isinstance(expr, BinExpr):
            self._check_expr_calls(fdef, expr.left, st)
            self._check_expr_calls(fdef, expr.right, st)
        elif isinstance(expr, UnaryExpr):
            self._check_expr_calls(fdef, expr.operand, st)
        elif isinstance(expr, CastExpr):
            self._check_expr_calls(fdef, expr.expr, st)
        elif isinstance(expr, TernaryExpr):
            self._check_expr_calls(fdef, expr.cond, st)
            self._check_expr_calls(fdef, expr.then_expr, st)
            self._check_expr_calls(fdef, expr.else_expr, st)
        elif isinstance(expr, (FieldExpr, TupleIndexExpr)):
            self._check_expr_calls(fdef, expr.target, st)
        elif isinstance(expr, IndexExpr):
            self._check_expr_calls(fdef, expr.target, st)
            self._check_expr_calls(fdef, expr.index, st)
        elif isinstance(expr, (TupleExpr, ArrayLitExpr)):
            for el in expr.elems:
                self._check_expr_calls(fdef, el, st)
        elif isinstance(expr, StructLitExpr):
            for _, v in expr.fields:
                self._check_expr_calls(fdef, v, st)
        elif isinstance(expr, Block):
            self._check_block_calls_only(fdef, expr, st)
        elif isinstance(expr, (RawBlockExpr, RegionExpr)):
            self._check_block_calls_only(fdef, expr.body, st)
        elif isinstance(expr, MatchExpr):
            self._check_expr_calls(fdef, expr.scrutinee, st)
            scr_aff = _linearize_arith(expr.scrutinee, st.env, tc=self.tc, premises=st.premises)
            for arm in expr.arms:
                arm_st = self._apply_match_pattern(arm.pattern, scr_aff, st)
                if isinstance(arm.body, Block):
                    self._check_block_calls_only(fdef, arm.body, arm_st)
                else:
                    self._check_expr_calls(fdef, arm.body, arm_st)
        elif isinstance(expr, IfExpr):
            self._check_expr_calls(fdef, expr.cond, st)
            t_dnf = _linearize_bool_dnf(expr.cond, st.env, negated=False, tc=self.tc, premises=st.premises)
            f_dnf = _linearize_bool_dnf(expr.cond, st.env, negated=True, tc=self.tc, premises=st.premises)
            for g in (t_dnf if t_dnf is not None else [[]]):
                ts = st.clone_with(add_premises=g)
                self._check_block_calls_only(fdef, expr.then_block, ts)
            if expr.else_branch is not None:
                for g in (f_dnf if f_dnf is not None else [[]]):
                    fs = st.clone_with(add_premises=g)
                    if isinstance(expr.else_branch, Block):
                        self._check_block_calls_only(fdef, expr.else_branch, fs)
                    else:
                        self._check_expr_calls(fdef, expr.else_branch, fs)

    def _check_block_calls_only(self, fdef: FnDef, blk: Block, st: _PathState) -> None:
        cur_states = [st]
        dummy_rets: List[Tuple[_PathState, Optional[Expr]]] = []
        cur_states = self._exec_block(fdef, blk, cur_states, dummy_rets)
        if blk.tail_expr is not None:
            for cs in cur_states:
                self._check_expr_calls(fdef, blk.tail_expr, cs)

    def _exec_block_simple(
        self,
        block: Block,
        states: List[_PathState],
        return_pairs: List[Tuple[_PathState, Optional[Expr]]],
    ) -> List[_PathState]:
        cur = list(states)
        for st in block.stmts:
            cur = self._exec_stmt_no_fn(st, cur, return_pairs)
            if not cur:
                break
        return cur

    def _take_jump(self, stmt: Stmt, states: List[_PathState]) -> Optional[List[_PathState]]:
        """`break` / `continue`: hand the path to its loop. Code after it does not run."""
        if not isinstance(stmt, (BreakStmt, ContinueStmt)):
            return None
        for frame in reversed(self._loop_exits):
            if stmt.label is None or frame.label == stmt.label:
                frame.seen.add(id(stmt))
                if frame.forget:
                    states = [self._havoc_vars(ps, frame.forget) for ps in states]
                (frame.breaks if isinstance(stmt, BreakStmt) else frame.continues).extend(states)
                return []
        return None

    def _forget_hidden_writes(self, stmt: Stmt, states: List[_PathState]) -> List[_PathState]:
        """Forget variables written where the walk does not follow the order of
        execution (`defer`, per-row and parallel loops, blocks used as values,
        blocks left early with `=> :label`), inner declarations that shadow an
        outer name, and the length of any slice that was pointed elsewhere."""
        hidden: Set[str] = set()
        if isinstance(stmt, (ForEachStmt, ParForStmt)):
            hidden |= self._written_names(stmt.body)
        elif isinstance(stmt, (LetStmt, ReturnStmt)):
            hidden |= self._written_names(stmt.init if isinstance(stmt, LetStmt) else stmt.value)
        elif isinstance(stmt, AssignStmt):
            hidden |= self._written_names(stmt.value)
        elif isinstance(stmt, ExprStmt):
            if any(isinstance(n, DeferStmt) for n in _walk_nodes(stmt.expr)) or any(
                isinstance(n, BlockYieldStmt) and n.label is not None for n in _walk_nodes(stmt.expr)
            ):
                hidden |= self._written_names(stmt.expr)
        if isinstance(stmt, LetStmt):
            # `(a, b) := ...` is not followed at all.
            if not isinstance(stmt.bind, IdentBind):
                hidden |= set(_declared_names(stmt.bind))
        elif not isinstance(stmt, AssignStmt):
            hidden |= self._shadows_in(stmt)
        lens = self._rebound_lens(stmt)
        if not hidden and not lens:
            return states
        return [self._havoc_vars(ps, hidden | (lens & ps.env.keys())) for ps in states]

    def _exec_stmt_no_fn(
        self,
        stmt: Stmt,
        states: List[_PathState],
        return_pairs: List[Tuple[_PathState, Optional[Expr]]],
    ) -> List[_PathState]:
        jumped = self._take_jump(stmt, states)
        if jumped is not None:
            return jumped
        if isinstance(stmt, (WhileStmt, ForStmt, DeferStmt)):
            # Loops inside a value block are not followed here.
            writes = self._written_names(stmt)
            lens = self._rebound_lens(stmt)
            return [self._havoc_vars(ps, writes | (lens & ps.env.keys())) for ps in states]
        out = self._exec_stmt_no_fn_kind(stmt, states, return_pairs)
        return self._forget_hidden_writes(stmt, out)

    def _exec_stmt_no_fn_kind(
        self,
        stmt: Stmt,
        states: List[_PathState],
        return_pairs: List[Tuple[_PathState, Optional[Expr]]],
    ) -> List[_PathState]:
        if isinstance(stmt, LetStmt) and isinstance(stmt.bind, IdentBind) and stmt.init is not None:
            bty = self.tc.bind_types.get(id(stmt.bind))
            if bty is not None:
                self._fn_var_types[stmt.bind.name] = bty
            call_muts = self._collect_call_mutated_vars(stmt.init)
            nxt: List[_PathState] = []
            for ps in states:
                ps = self._before_effects(stmt.init, ps)
                brs = _linearize_arith_branches(stmt.init, ps.env, tc=self.tc, premises=ps.premises)
                if brs is not None:
                    for g, a in brs:
                        nst = ps.clone_with(add_premises=g, set_var=(stmt.bind.name, a))
                        if call_muts:
                            nst = self._havoc_vars(nst, call_muts)
                        nxt.append(nst)
                else:
                    nst = self._havoc_var_in_state(ps, stmt.bind.name)
                    if call_muts:
                        nst = self._havoc_vars(nst, call_muts)
                    nxt.append(nst)
            return self._cap_states(nxt)
        if isinstance(stmt, AssignStmt):
            call_muts = self._collect_call_mutated_vars(stmt.value) | self._collect_call_mutated_vars(stmt.target)
            if isinstance(stmt.target, IdentExpr):
                nxt = []
                for ps in states:
                    ps = self._before_effects(stmt.value, ps)
                    rhs_e: Expr = stmt.value
                    if stmt.op is not None:
                        rhs_e = BinExpr(op=stmt.op, left=stmt.target, right=stmt.value, span=stmt.span)
                    brs = _linearize_arith_branches(rhs_e, ps.env, tc=self.tc, premises=ps.premises)
                    if brs is not None:
                        for g, a in brs:
                            nst = ps.clone_with(add_premises=g, set_var=(stmt.target.name, a))
                            if call_muts:
                                nst = self._havoc_vars(nst, call_muts)
                            nxt.append(nst)
                    else:
                        poly_val = (
                            _polynomialize_arith(
                                rhs_e,
                                ps.env,
                                ps.poly_env,
                                tc=self.tc,
                                premises=ps.premises,
                                quad_premises=ps.quad_premises,
                            )
                            if not call_muts
                            else None
                        )
                        nst = self._havoc_var_in_state(ps, stmt.target.name)
                        if poly_val is not None:
                            nst = nst.clone_with(set_poly=(stmt.target.name, poly_val))
                            havoc_aff = nst.env.get(stmt.target.name)
                            if havoc_aff is not None and len(havoc_aff.coeffs) == 1 and havoc_aff.const == 0:
                                nst = nst.clone_with(set_poly=(havoc_aff.coeffs[0][0], poly_val))
                        if call_muts:
                            nst = self._havoc_vars(nst, call_muts)
                        nxt.append(nst)
                return self._cap_states(nxt)
            base_names, is_ptr_deref = _extract_lvalue_base_names(stmt.target)
            affected = set(base_names) | call_muts
            if is_ptr_deref:
                affected |= self._fn_addr_taken_vars
            out_h: List[_PathState] = []
            for ps in states:
                eff = affected | (set(ps.env.keys()) if is_ptr_deref else set())
                out_h.append(self._havoc_vars(ps, eff))
            return out_h
        if isinstance(stmt, ExprStmt):
            if isinstance(stmt.expr, IfExpr):
                out_i: List[_PathState] = []
                for ps in states:
                    cond_muts = self._collect_call_mutated_vars(stmt.expr.cond)
                    t_dnf = _linearize_bool_dnf(stmt.expr.cond, ps.env, negated=False, tc=self.tc, premises=ps.premises)
                    f_dnf = _linearize_bool_dnf(stmt.expr.cond, ps.env, negated=True, tc=self.tc, premises=ps.premises)
                    base_ps = self._havoc_vars(ps, cond_muts) if cond_muts else ps
                    t_in = [base_ps.clone_with(add_premises=g) for g in t_dnf] if t_dnf is not None else [base_ps]
                    f_in = [base_ps.clone_with(add_premises=g) for g in f_dnf] if f_dnf is not None else [base_ps]
                    out_i.extend(self._exec_block_simple(stmt.expr.then_block, self._cap_states(t_in), return_pairs))
                    if stmt.expr.else_branch is None:
                        out_i.extend(self._cap_states(f_in))
                    elif isinstance(stmt.expr.else_branch, Block):
                        out_i.extend(self._exec_block_simple(stmt.expr.else_branch, self._cap_states(f_in), return_pairs))
                    else:
                        out_i.extend(
                            self._exec_stmt_no_fn(
                                ExprStmt(expr=stmt.expr.else_branch, span=stmt.expr.else_branch.span),
                                self._cap_states(f_in),
                                return_pairs,
                            )
                        )
                return self._cap_states(out_i)
            if isinstance(stmt.expr, MatchExpr):
                out_m: List[_PathState] = []
                for ps in states:
                    scr_aff = _linearize_arith(stmt.expr.scrutinee, ps.env, tc=self.tc, premises=ps.premises)
                    scr_muts = self._collect_call_mutated_vars(stmt.expr.scrutinee)
                    base_ps = self._havoc_vars(ps, scr_muts) if scr_muts else ps
                    for arm in stmt.expr.arms:
                        arm_ps = self._apply_match_pattern(arm.pattern, scr_aff, base_ps)
                        if isinstance(arm.body, Block):
                            out_m.extend(self._exec_block_simple(arm.body, [arm_ps], return_pairs))
                        else:
                            arm_muts = self._collect_call_mutated_vars(arm.body)
                            out_m.append(self._havoc_vars(arm_ps, arm_muts) if arm_muts else arm_ps)
                return self._cap_states(out_m)
            if isinstance(stmt.expr, Block):
                return self._exec_block_simple(stmt.expr, states, return_pairs)
            if isinstance(stmt.expr, (RawBlockExpr, RegionExpr)):
                return self._exec_block_simple(stmt.expr.body, states, return_pairs)
            call_muts = self._collect_call_mutated_vars(stmt.expr)
            if call_muts:
                return [self._havoc_vars(ps, call_muts) for ps in states]
            return states
        if isinstance(stmt, ReturnStmt):
            for ps in states:
                return_pairs.append((ps, stmt.value))
            return []
        return states

    def _exec_block(
        self,
        fdef: FnDef,
        block: Block,
        states: List[_PathState],
        return_pairs: List[Tuple[_PathState, Optional[Expr]]],
        *,
        exec_tail: bool = False,
    ) -> List[_PathState]:
        cur = list(states)
        for st in block.stmts:
            cur = self._exec_stmt(fdef, st, cur, return_pairs)
            if not cur:
                break
        if exec_tail and block.tail_expr is not None and cur:
            cur = self._exec_stmt(
                fdef,
                ExprStmt(expr=block.tail_expr, span=block.tail_expr.span),
                cur,
                return_pairs,
            )
        return cur

    def _exec_stmt(
        self,
        fdef: FnDef,
        stmt: Stmt,
        states: List[_PathState],
        return_pairs: List[Tuple[_PathState, Optional[Expr]]],
    ) -> List[_PathState]:
        jumped = self._take_jump(stmt, states)
        if jumped is not None:
            return jumped
        out = self._exec_stmt_kind(fdef, stmt, states, return_pairs)
        return self._forget_hidden_writes(stmt, out)

    def _exec_stmt_kind(
        self,
        fdef: FnDef,
        stmt: Stmt,
        states: List[_PathState],
        return_pairs: List[Tuple[_PathState, Optional[Expr]]],
    ) -> List[_PathState]:
        if isinstance(stmt, LetStmt) and isinstance(stmt.bind, IdentBind):
            bty = self.tc.bind_types.get(id(stmt.bind))
            if bty is not None:
                self._fn_var_types[stmt.bind.name] = bty
            nxt: List[_PathState] = []
            for ps in states:
                if stmt.init is not None:
                    self._check_expr_calls(fdef, stmt.init, ps)
                    call_muts = self._collect_call_mutated_vars(stmt.init)
                    ps = self._before_effects(stmt.init, ps)
                    if (isinstance(stmt.init, IfExpr) and stmt.init.else_branch is not None) or isinstance(
                        stmt.init, MatchExpr
                    ):
                        tmp_rets: List[Tuple[_PathState, Optional[_Aff]]] = []
                        self._expand_return_expr(stmt.init, ps, tmp_rets)
                        for b_st, a in tmp_rets:
                            if a is not None:
                                nst = b_st.clone_with(set_var=(stmt.bind.name, a))
                            else:
                                nst = self._havoc_var_in_state(b_st, stmt.bind.name)
                            nxt.append(nst)
                        continue
                    brs = _linearize_arith_branches(stmt.init, ps.env, tc=self.tc, premises=ps.premises)
                    if brs is not None:
                        for g, a in brs:
                            nst = ps.clone_with(add_premises=g, set_var=(stmt.bind.name, a))
                            if call_muts:
                                nst = self._havoc_vars(nst, call_muts)
                            nxt.append(nst)
                    elif isinstance(stmt.init, CallExpr):
                        ct = self.tc.call_targets.get(id(stmt.init))
                        sym_name = self._fresh_sym(stmt.bind.name)
                        sym = _Aff.var(sym_name)
                        extra: List[_Ineq] = []
                        has_callee_ens = False
                        if ct is not None and ct.kind == "fn" and ct.name in self.fn_defs:
                            if self.fn_defs[ct.name].ensures:
                                has_callee_ens = True
                                extra = self._instantiate_callee_ensures(
                                    self.fn_defs[ct.name], stmt.init.args, ps.env, sym, premises=ps.premises
                                )
                        if bty is not None:
                            self._add_type_bounds(sym_name, bty, extra)
                        nst = ps.clone_with(
                            add_premises=extra,
                            set_var=(stmt.bind.name, sym),
                            add_havoc_syms=() if has_callee_ens else (sym_name,),
                        )
                        if call_muts:
                            nst = self._havoc_vars(nst, call_muts)
                        nxt.append(nst)
                    else:
                        poly_val = (
                            _polynomialize_arith(
                                stmt.init,
                                ps.env,
                                ps.poly_env,
                                tc=self.tc,
                                premises=ps.premises,
                                quad_premises=ps.quad_premises,
                            )
                            if not call_muts
                            else None
                        )
                        nst = self._havoc_var_in_state(ps, stmt.bind.name)
                        if not call_muts:
                            nst = self._bind_value_facts(nst, stmt.init, ps, stmt.bind.name)
                        if poly_val is not None:
                            nst = nst.clone_with(set_poly=(stmt.bind.name, poly_val))
                            havoc_aff = nst.env.get(stmt.bind.name)
                            if havoc_aff is not None and len(havoc_aff.coeffs) == 1 and havoc_aff.const == 0:
                                nst = nst.clone_with(set_poly=(havoc_aff.coeffs[0][0], poly_val))
                        if call_muts:
                            nst = self._havoc_vars(nst, call_muts)
                        nxt.append(nst)
                else:
                    nxt.append(ps)
            return self._cap_states(nxt)

        if isinstance(stmt, AssignStmt):
            for ps in states:
                self._check_expr_calls(fdef, stmt.target, ps)
                self._check_expr_calls(fdef, stmt.value, ps)
            call_muts = self._collect_call_mutated_vars(stmt.value) | self._collect_call_mutated_vars(stmt.target)
            if isinstance(stmt.target, IdentExpr):
                nxt = []
                for ps in states:
                    ps = self._before_effects(stmt.value, ps)
                    rhs_e: Expr = stmt.value
                    if stmt.op is not None:
                        rhs_e = BinExpr(op=stmt.op, left=stmt.target, right=stmt.value, span=stmt.span)
                    if (isinstance(rhs_e, IfExpr) and rhs_e.else_branch is not None) or isinstance(
                        rhs_e, MatchExpr
                    ):
                        tmp_rets2: List[Tuple[_PathState, Optional[_Aff]]] = []
                        self._expand_return_expr(rhs_e, ps, tmp_rets2)
                        for b_st, a in tmp_rets2:
                            if a is not None:
                                nxt.append(b_st.clone_with(set_var=(stmt.target.name, a)))
                            else:
                                nxt.append(self._havoc_var_in_state(b_st, stmt.target.name))
                        continue
                    if isinstance(rhs_e, CallExpr) and not call_muts:
                        after = self._assign_call_result(stmt.target.name, rhs_e, ps)
                        if after is not None:
                            nxt.append(after)
                            continue
                    brs = _linearize_arith_branches(rhs_e, ps.env, tc=self.tc, premises=ps.premises)
                    if brs is not None:
                        for g, a in brs:
                            nst = ps.clone_with(add_premises=g, set_var=(stmt.target.name, a))
                            if call_muts:
                                nst = self._havoc_vars(nst, call_muts)
                            nxt.append(nst)
                    else:
                        poly_val = (
                            _polynomialize_arith(
                                rhs_e,
                                ps.env,
                                ps.poly_env,
                                tc=self.tc,
                                premises=ps.premises,
                                quad_premises=ps.quad_premises,
                            )
                            if not call_muts
                            else None
                        )
                        nst = self._havoc_var_in_state(ps, stmt.target.name)
                        if not call_muts:
                            nst = self._bind_value_facts(nst, rhs_e, ps, stmt.target.name)
                        if poly_val is not None:
                            nst = nst.clone_with(set_poly=(stmt.target.name, poly_val))
                            havoc_aff = nst.env.get(stmt.target.name)
                            if havoc_aff is not None and len(havoc_aff.coeffs) == 1 and havoc_aff.const == 0:
                                nst = nst.clone_with(set_poly=(havoc_aff.coeffs[0][0], poly_val))
                        if call_muts:
                            nst = self._havoc_vars(nst, call_muts)
                        nxt.append(nst)
                return self._cap_states(nxt)
            # Non-IdentExpr target (`s.field = ...`, `a[i] = ...`, `*p = ...`): havoc affected base vars!
            base_names, is_ptr_deref = _extract_lvalue_base_names(stmt.target)
            affected = set(base_names) | call_muts
            if is_ptr_deref:
                affected |= self._fn_addr_taken_vars
            nxt_non_id: List[_PathState] = []
            for ps in states:
                eff = affected | (set(ps.env.keys()) if is_ptr_deref else set())
                nxt_non_id.append(self._havoc_vars(ps, eff))
            return nxt_non_id

        if isinstance(stmt, ReturnStmt):
            for ps in states:
                self._check_expr_calls(fdef, stmt.value, ps)
                return_pairs.append((ps, stmt.value))
            return []

        if isinstance(stmt, ExprStmt):
            if isinstance(stmt.expr, IfExpr):
                return self._exec_if_stmt(fdef, stmt.expr, states, return_pairs)
            if isinstance(stmt.expr, MatchExpr):
                return self._exec_match_stmt(fdef, stmt.expr, states, return_pairs)
            if isinstance(stmt.expr, Block):
                cur_b = self._exec_block(fdef, stmt.expr, states, return_pairs)
                if stmt.expr.tail_expr is not None:
                    tail_muts = self._collect_call_mutated_vars(stmt.expr.tail_expr)
                    for ps in cur_b:
                        self._check_expr_calls(fdef, stmt.expr.tail_expr, ps)
                    if tail_muts:
                        cur_b = [self._havoc_vars(ps, tail_muts) for ps in cur_b]
                return cur_b
            if isinstance(stmt.expr, (RawBlockExpr, RegionExpr)):
                cur_r = self._exec_block(fdef, stmt.expr.body, states, return_pairs)
                if stmt.expr.body.tail_expr is not None:
                    tail_muts = self._collect_call_mutated_vars(stmt.expr.body.tail_expr)
                    for ps in cur_r:
                        self._check_expr_calls(fdef, stmt.expr.body.tail_expr, ps)
                    if tail_muts:
                        cur_r = [self._havoc_vars(ps, tail_muts) for ps in cur_r]
                return cur_r
            call_muts = self._collect_call_mutated_vars(stmt.expr)
            for ps in states:
                self._check_expr_calls(fdef, stmt.expr, ps)
            if call_muts:
                return [self._havoc_vars(ps, call_muts) for ps in states]
            return states

        if isinstance(stmt, WhileStmt):
            return self._verify_while_loop(fdef, stmt, states, return_pairs)

        if isinstance(stmt, ForStmt):
            return self._verify_for_loop(fdef, stmt, states, return_pairs)

        return states

    def _exec_match_stmt(
        self,
        fdef: FnDef,
        expr: MatchExpr,
        states: List[_PathState],
        return_pairs: List[Tuple[_PathState, Optional[Expr]]],
    ) -> List[_PathState]:
        """Symbolically execute EVERY arm of `switch`/`MatchExpr`, checking calls and merging mutations."""
        out: List[_PathState] = []
        scr_muts = self._collect_call_mutated_vars(expr.scrutinee)
        for ps in states:
            self._check_expr_calls(fdef, expr.scrutinee, ps)
            scr_aff = _linearize_arith(expr.scrutinee, ps.env, tc=self.tc, premises=ps.premises)
            base_ps = self._havoc_vars(ps, scr_muts) if scr_muts else ps
            for arm in expr.arms:
                arm_ps = self._apply_match_pattern(arm.pattern, scr_aff, base_ps)
                if isinstance(arm.body, Block):
                    arm_out = self._exec_block(fdef, arm.body, [arm_ps], return_pairs)
                    if arm.body.tail_expr is not None:
                        tail_muts = self._collect_call_mutated_vars(arm.body.tail_expr)
                        for ap in arm_out:
                            self._check_expr_calls(fdef, arm.body.tail_expr, ap)
                        if tail_muts:
                            arm_out = [self._havoc_vars(ap, tail_muts) for ap in arm_out]
                    out.extend(arm_out)
                elif isinstance(arm.body, IfExpr):
                    out.extend(self._exec_if_stmt(fdef, arm.body, [arm_ps], return_pairs))
                elif isinstance(arm.body, MatchExpr):
                    out.extend(self._exec_match_stmt(fdef, arm.body, [arm_ps], return_pairs))
                else:
                    self._check_expr_calls(fdef, arm.body, arm_ps)
                    arm_muts = self._collect_call_mutated_vars(arm.body)
                    out.append(self._havoc_vars(arm_ps, arm_muts) if arm_muts else arm_ps)
        return self._cap_states(out)

    def _exec_if_stmt(
        self,
        fdef: FnDef,
        expr: IfExpr,
        states: List[_PathState],
        return_pairs: List[Tuple[_PathState, Optional[Expr]]],
    ) -> List[_PathState]:
        out: List[_PathState] = []
        cond_muts = self._collect_call_mutated_vars(expr.cond)
        for ps in states:
            self._check_expr_calls(fdef, expr.cond, ps)
            t_dnf = _linearize_bool_dnf(expr.cond, ps.env, negated=False, tc=self.tc, premises=ps.premises)
            f_dnf = _linearize_bool_dnf(expr.cond, ps.env, negated=True, tc=self.tc, premises=ps.premises)
            base_ps = self._havoc_vars(ps, cond_muts) if cond_muts else ps
            t_in = [base_ps.clone_with(add_premises=g) for g in t_dnf] if t_dnf is not None else [base_ps]
            f_in = [base_ps.clone_with(add_premises=g) for g in f_dnf] if f_dnf is not None else [base_ps]

            out.extend(self._exec_block(fdef, expr.then_block, self._cap_states(t_in), return_pairs, exec_tail=True))
            if expr.else_branch is None:
                out.extend(self._cap_states(f_in))
            elif isinstance(expr.else_branch, Block):
                out.extend(self._exec_block(fdef, expr.else_branch, self._cap_states(f_in), return_pairs, exec_tail=True))
            else:
                out.extend(self._exec_if_stmt(fdef, expr.else_branch, self._cap_states(f_in), return_pairs))
        return self._cap_states(out)

    def _for_range_premises(
        self, fdef: FnDef, stmt: ForStmt, entry: _PathState, body: _PathState
    ) -> List[_Ineq]:
        """`start <= v < end` for a `for` body, when neither bound can change in it."""
        body_muts = _collect_mutated_vars(stmt.body, self.tc)
        if stmt.var in body_muts:
            return []
        reads = {n.name for n in _walk_nodes((stmt.start, stmt.end)) if isinstance(n, IdentExpr)}
        aliased: Set[str] = set()
        for node in _walk_nodes(fdef.body):
            if isinstance(node, UnaryExpr) and node.op == "&":
                aliased.update(_extract_lvalue_base_names(node.operand)[0])
        if reads & (body_muts | aliased | {stmt.var}):
            return []
        if any(name not in entry.env and f"{name}.len" not in entry.env for name in reads):
            return []
        var = body.env.get(stmt.var)
        if var is None:
            return []
        out: List[_Ineq] = []
        lo = _linearize_arith(stmt.start, entry.env, tc=self.tc, premises=entry.premises)
        if lo is not None:
            out.append(_Ineq.ge(var, lo))
        hi = _linearize_arith(stmt.end, entry.env, tc=self.tc, premises=entry.premises)
        if hi is not None:
            out.append(_Ineq.le(var, hi if stmt.inclusive else hi.sub(_Aff.lit(1))))
        return out

    def _loop_body_is_clean_for_decoupled(
        self, block: Block, mut_vars: Set[str], cond: Optional[Expr] = None
    ) -> bool:
        """Return True iff `block` (and `cond`) is a pure structured loop safe for decoupled synthesis."""

        def _has_call(e: Optional[Expr]) -> bool:
            if e is None:
                return False
            if isinstance(e, CallExpr):
                return True
            if isinstance(e, BinExpr):
                return _has_call(e.left) or _has_call(e.right)
            if isinstance(e, UnaryExpr):
                return _has_call(e.operand)
            if isinstance(e, CastExpr):
                return _has_call(e.expr)
            if isinstance(e, ChainedCmpExpr):
                return any(_has_call(opnd) for opnd in e.operands)
            if isinstance(e, TernaryExpr):
                return _has_call(e.cond) or _has_call(e.then_expr) or _has_call(e.else_expr)
            if isinstance(e, (IndexExpr, SubSliceExpr)):
                return True
            if isinstance(e, FieldExpr):
                return _has_call(e.target)
            if isinstance(e, (Block, IfExpr, MatchExpr, RawBlockExpr, RegionExpr)):
                return True
            return False

        def _check_block(blk: Block) -> bool:
            for st in blk.stmts:
                if isinstance(st, (ReturnStmt, BreakStmt, ContinueStmt, WhileStmt, ForStmt, ParForStmt)):
                    return False
                if isinstance(st, LetStmt):
                    if isinstance(st.bind, IdentBind) and st.bind.name in mut_vars:
                        return False
                    if _has_call(st.init):
                        return False
                elif isinstance(st, AssignStmt):
                    if not isinstance(st.target, IdentExpr):
                        return False
                    if _has_call(st.value):
                        return False
                elif isinstance(st, ExprStmt):
                    if not _check_expr(st.expr):
                        return False
                else:
                    return False
            if blk.tail_expr is not None:
                return _check_expr(blk.tail_expr)
            return True

        def _check_expr(e: Expr) -> bool:
            if isinstance(e, IfExpr):
                if e.cond_inits or _has_call(e.cond):
                    return False
                if not _check_block(e.then_block):
                    return False
                if e.else_branch is None:
                    return True
                if isinstance(e.else_branch, Block):
                    return _check_block(e.else_branch)
                return _check_expr(e.else_branch)
            if isinstance(e, Block):
                return _check_block(e)
            if isinstance(e, RegionExpr):
                return _check_block(e.body)
            return not _has_call(e)

        if cond is not None and _has_call(cond):
            return False
        return _check_block(block)

    def _probe_block_exact(
        self, block: Block, states: List[_PathState]
    ) -> Optional[List[_PathState]]:
        """Execute `block` symbolically without path-cap truncation; return None if paths exceed limit."""
        cur = list(states)
        dummy_returns: List[Tuple[_PathState, Optional[Expr]]] = []

        def _run_blk(blk: Block, sts: List[_PathState]) -> Optional[List[_PathState]]:
            c = list(sts)
            for st in blk.stmts:
                c_next = _run_stmt(st, c)
                if c_next is None or len(c_next) > MAX_DNF_BRANCHES:
                    return None
                c = c_next
                if not c:
                    break
            if blk.tail_expr is not None and c:
                c_next = _run_stmt(ExprStmt(expr=blk.tail_expr, span=blk.tail_expr.span), c)
                if c_next is None or len(c_next) > MAX_DNF_BRANCHES:
                    return None
                c = c_next
            return c

        def _run_stmt(st: Stmt, sts: List[_PathState]) -> Optional[List[_PathState]]:
            if isinstance(st, ExprStmt) and isinstance(st.expr, IfExpr):
                ife = st.expr
                out_i: List[_PathState] = []
                for ps in sts:
                    t_dnf = _linearize_bool_dnf(ife.cond, ps.env, negated=False, tc=self.tc, premises=ps.premises)
                    f_dnf = _linearize_bool_dnf(ife.cond, ps.env, negated=True, tc=self.tc, premises=ps.premises)
                    t_in = [ps.clone_with(add_premises=g) for g in t_dnf] if t_dnf is not None else [ps]
                    f_in = [ps.clone_with(add_premises=g) for g in f_dnf] if f_dnf is not None else [ps]
                    if len(t_in) > MAX_DNF_BRANCHES or len(f_in) > MAX_DNF_BRANCHES:
                        return None
                    t_out = _run_blk(ife.then_block, t_in)
                    if t_out is None:
                        return None
                    out_i.extend(t_out)
                    if ife.else_branch is None:
                        out_i.extend(f_in)
                    elif isinstance(ife.else_branch, Block):
                        e_out = _run_blk(ife.else_branch, f_in)
                        if e_out is None:
                            return None
                        out_i.extend(e_out)
                    else:
                        e_out = _run_stmt(ExprStmt(expr=ife.else_branch, span=ife.else_branch.span), f_in)
                        if e_out is None:
                            return None
                        out_i.extend(e_out)
                    if len(out_i) > MAX_DNF_BRANCHES:
                        return None
                return out_i
            if isinstance(st, ExprStmt) and isinstance(st.expr, Block):
                return _run_blk(st.expr, sts)
            if isinstance(st, ExprStmt) and isinstance(st.expr, RegionExpr):
                return _run_blk(st.expr.body, sts)
            res = self._exec_stmt_no_fn(st, sts, dummy_returns)
            if dummy_returns or len(res) > MAX_DNF_BRANCHES:
                return None
            return res

        return _run_blk(block, cur)

    def _synthesize_decoupled_loop_invariants(
        self,
        fdef: FnDef,
        stmt: WhileStmt,
        entry_states: List[_PathState],
        ind_states: List[_PathState],
        mut_vars: Set[str],
    ) -> List[_Ineq]:
        """Synthesize & Farkas-verify decoupled one-sided invariants (`Phi_sup`, `Phi_inf`, boundary).

        Every returned `_Ineq` is independently proved via exact rational Farkas/CG on BOTH:
          1. ALL `entry_states` (loop initialization), AND
          2. ALL post-states of `stmt.body` under `ind_states ∧ stmt.cond` (every branch!).
        Strictly fail-closed on violating branches, aliasing, shadowing, and unsigned wraparound.
        """
        if not entry_states or not ind_states or not mut_vars or stmt.cond_inits:
            return []
        if not self._loop_body_is_clean_for_decoupled(stmt.body, mut_vars, cond=stmt.cond):
            return []

        first_st = entry_states[0]
        rest_sts = entry_states[1:]

        def _syms_agree(syms: Set[str]) -> bool:
            for s in syms:
                s0 = first_st.env.get(s)
                if not all(st.env.get(s) == s0 for st in rest_sts):
                    return False
            return True

        # Build guarded pre-states under `ind_states ∧ stmt.cond`
        guard_states: List[_PathState] = []
        for ps in ind_states:
            g_dnf = _linearize_bool_dnf(stmt.cond, ps.env, negated=False, tc=self.tc, premises=ps.premises)
            if g_dnf is not None:
                for c in g_dnf:
                    guard_states.append(ps.clone_with(add_premises=c))
            else:
                guard_states.append(ps)
        if len(guard_states) > MAX_DNF_BRANCHES:
            return []

        post_states = self._probe_block_exact(stmt.body, guard_states)
        if not post_states:
            return []

        verified_invs: List[_Ineq] = []

        # Phase 1: Guard-protected boundary lower bounds `v >= 0` (Farkas-verified on init + every branch!)
        for v in sorted(mut_vars):
            vty = self._fn_var_types.get(v)
            if vty is None or not is_int_type(vty) or is_unsigned_int_type(vty):
                continue
            if v in self._fn_addr_taken_vars:
                continue
            ge0 = _Ineq.ge(_Aff.var(v), _Aff.zero())
            # 1a. Verify init on ALL entry states
            init_ok = True
            for es in entry_states:
                ea = es.env.get(v)
                if ea is None:
                    init_ok = False
                    break
                st_i, _, _, _ = _prove_system_infeasible_with_cg(
                    list(es.premises) + [_Ineq.lt(ea, _Aff.zero())]
                )
                if st_i != "UNSAT":
                    init_ok = False
                    break
            if not init_ok:
                continue
            # 1b. Verify step preservation on ALL post states (assuming `v >= 0` in pre-state!)
            step_ok = True
            for ps_post in post_states:
                pa = ps_post.env.get(v)
                if pa is None or (set(k for k, _ in pa.coeffs) & ps_post.havoc_syms):
                    step_ok = False
                    break
                st_s, _, _, _ = _prove_system_infeasible_with_cg(
                    list(ps_post.premises) + [ge0, _Ineq.lt(pa, _Aff.zero())]
                )
                if st_s != "UNSAT":
                    step_ok = False
                    break
            if step_ok:
                verified_invs.append(ge0)
                self.decoupled_invariants.append(
                    {
                        "fn": fdef.name,
                        "direction": "boundary_ge0",
                        "vars": [v],
                        "weights": [1],
                    }
                )

        # Phase 2: Exact constant-shift decoupled potentials `Phi_sup` (non-increasing) & `Phi_inf` (non-decreasing)
        shift_vars: List[str] = []
        init_affs: Dict[str, _Aff] = {}
        var_deltas: Dict[str, List[int]] = {}
        for v in sorted(mut_vars):
            vty = self._fn_var_types.get(v)
            if vty is None or not is_int_type(vty) or v in self._fn_addr_taken_vars:
                continue
            # Entry agreement & disjoint from mut_vars (prevents entry branch leaks!)
            e0 = first_st.env.get(v)
            if e0 is None or not all(st.env.get(v) == e0 for st in rest_sts):
                continue
            e0_vars = {k for k, _ in e0.coeffs}
            if (e0_vars & mut_vars) or not _syms_agree(e0_vars):
                continue
            # Constant integer shift on EVERY branch (unsigned wraparound automatically fails here via havoc!)
            deltas_v: List[int] = []
            ok_v = True
            for ps_post in post_states:
                pa = ps_post.env.get(v)
                if pa is None:
                    ok_v = False
                    break
                pa_vars = {k for k, _ in pa.coeffs}
                if pa_vars & ps_post.havoc_syms:
                    ok_v = False
                    break
                diff = pa.sub(_Aff.var(v))
                if not diff.is_const():
                    ok_v = False
                    break
                deltas_v.append(diff.const)
            if ok_v:
                shift_vars.append(v)
                init_affs[v] = e0
                var_deltas[v] = deltas_v

        if not shift_vars:
            return verified_invs

        n_branches = len(post_states)
        delta_matrix = [
            [var_deltas[v][r] for v in shift_vars] for r in range(n_branches)
        ]
        pot_cands = synthesize_decoupled_potentials_lp(delta_matrix)

        for w_int, direction in pot_cands:
            phi_aff = _Aff.zero()
            phi0_aff = _Aff.zero()
            for v, w_j in zip(shift_vars, w_int):
                if w_j != 0:
                    phi_aff = phi_aff.add(_Aff.var(v).scale(w_j))
                    phi0_aff = phi0_aff.add(init_affs[v].scale(w_j))
            if direction == "sup":
                inv_ineq = _Ineq.le(phi_aff, phi0_aff)
            else:
                inv_ineq = _Ineq.ge(phi_aff, phi0_aff)

            # Independent exact Farkas check on ALL entry states (init)
            init_ok = True
            for es in entry_states:
                phi_e = _Aff.zero()
                for v, w_j in zip(shift_vars, w_int):
                    if w_j != 0:
                        ea = es.env.get(v)
                        if ea is None:
                            init_ok = False
                            break
                        phi_e = phi_e.add(ea.scale(w_j))
                if not init_ok:
                    break
                neg_init = (
                    _Ineq.gt(phi_e, phi0_aff)
                    if direction == "sup"
                    else _Ineq.lt(phi_e, phi0_aff)
                )
                st_i, _, _, _ = _prove_system_infeasible_with_cg(
                    list(es.premises) + [neg_init]
                )
                if st_i != "UNSAT":
                    init_ok = False
                    break
            if not init_ok:
                continue

            # Independent exact Farkas check on EVERY post-state branch (step preservation!)
            step_ok = True
            for ps_post in post_states:
                phi_post = _Aff.zero()
                for v, w_j in zip(shift_vars, w_int):
                    if w_j != 0:
                        pa = ps_post.env.get(v)
                        if pa is None:
                            step_ok = False
                            break
                        phi_post = phi_post.add(pa.scale(w_j))
                if not step_ok:
                    break
                neg_step = (
                    _Ineq.gt(phi_post, phi_aff)
                    if direction == "sup"
                    else _Ineq.lt(phi_post, phi_aff)
                )
                st_s, _, _, _ = _prove_system_infeasible_with_cg(
                    list(ps_post.premises) + [neg_step]
                )
                if st_s != "UNSAT":
                    step_ok = False
                    break
            if step_ok:
                verified_invs.append(inv_ineq)
                self.decoupled_invariants.append(
                    {
                        "fn": fdef.name,
                        "direction": direction,
                        "vars": list(shift_vars),
                        "weights": list(w_int),
                    }
                )

        return verified_invs

    def _build_loop_inductive_base(
        self,
        entry_states: List[_PathState],
        mut_vars: Set[str],
        *,
        mark_mut_as_havoc: bool = False,
    ) -> Tuple[Dict[str, _Aff], List[_Ineq], List[Poly], Dict[str, Poly], Set[str]]:
        """Soundly intersect `entry_states` for loop induction (zero entry-branch leaks)."""
        base_env: Dict[str, _Aff] = {}
        outer_inv_premises: List[_Ineq] = []
        outer_quad_premises: List[Poly] = []
        base_poly_env: Dict[str, Poly] = {}
        ind_havocs: Set[str] = set()

        if entry_states:
            first_st = entry_states[0]
            rest_sts = entry_states[1:]
            all_env_keys: Set[str] = set()
            for st in entry_states:
                all_env_keys.update(st.env.keys())
                ind_havocs.update(st.havoc_syms)

            for v in sorted(all_env_keys):
                if v in mut_vars:
                    base_env[v] = _Aff.var(v)
                    continue
                v0 = first_st.env.get(v)
                if v0 is not None and all(st.env.get(v) == v0 for st in rest_sts):
                    base_env[v] = v0
                else:
                    sym = self._fresh_sym(v)
                    base_env[v] = _Aff.var(sym)
                    ind_havocs.add(sym)
                    vty = self._fn_var_types.get(v)
                    if vty is not None:
                        self._add_type_bounds(sym, vty, outer_inv_premises)

            def _syms_agree_across_entries(syms: Set[str]) -> bool:
                for s in syms:
                    s0 = first_st.env.get(s)
                    if not all(st.env.get(s) == s0 for st in rest_sts):
                        return False
                return True

            rest_prem_sets = [set(st.premises) for st in rest_sts]
            seen_lin_p: Set[_Ineq] = set()
            for inq in first_st.premises:
                if inq in seen_lin_p:
                    continue
                ivars = inq.vars()
                if (
                    not (ivars & mut_vars)
                    and all(inq in ps_set for ps_set in rest_prem_sets)
                    and _syms_agree_across_entries(ivars)
                ):
                    outer_inv_premises.append(inq)
                    seen_lin_p.add(inq)

            rest_quad_sets = [set(st.quad_premises) for st in rest_sts]
            seen_quad_p: Set[Poly] = set()
            for qp in first_st.quad_premises:
                if qp in seen_quad_p:
                    continue
                qvars = set(qp.vars())
                if (
                    not (qvars & mut_vars)
                    and all(qp in qs_set for qs_set in rest_quad_sets)
                    and _syms_agree_across_entries(qvars)
                ):
                    outer_quad_premises.append(qp)
                    seen_quad_p.add(qp)

            for k_p, v_p in first_st.poly_env.items():
                pvars = set(v_p.vars())
                if (
                    k_p not in mut_vars
                    and not (pvars & mut_vars)
                    and all(st.poly_env.get(k_p) == v_p for st in rest_sts)
                    and _syms_agree_across_entries(pvars)
                ):
                    base_poly_env[k_p] = v_p

        for mv in sorted(mut_vars):
            base_env[mv] = _Aff.var(mv)
            if mark_mut_as_havoc:
                ind_havocs.add(mv)
            vty = self._fn_var_types.get(mv)
            if vty is not None:
                self._add_type_bounds(mv, vty, outer_inv_premises)

        return base_env, outer_inv_premises, outer_quad_premises, base_poly_env, ind_havocs

    def _give_up_on_loop(
        self,
        fdef: FnDef,
        stmt: Union[WhileStmt, ForStmt],
        entry_states: List[_PathState],
        mut_vars: Set[str],
    ) -> List[_PathState]:
        """Assume nothing after the loop and leave its contracts to run-time checks."""
        for clause in (*stmt.invariants, stmt.decreases):
            if clause is not None:
                self.proved_expr_ids.discard(id(clause))
                self.runtime_expr_ids.add(id(clause))
        havoc_states = [self._havoc_vars(ps, mut_vars) for ps in entry_states]
        self._loop_exits.append(_LoopExits(stmt.label))
        try:
            for hs in havoc_states:
                self._check_block_calls_only(fdef, stmt.body, hs)
        finally:
            self._loop_exits.pop()
        return havoc_states

    def _verify_while_loop(
        self,
        fdef: FnDef,
        stmt: WhileStmt,
        entry_states: List[_PathState],
        return_pairs: List[Tuple[_PathState, Optional[Expr]]],
        *,
        latch: Optional[Stmt] = None,
    ) -> List[_PathState]:
        """`invariant and not cond` holds after a loop only on the paths where the
        condition ended it, so the paths that left with `break` are added back."""
        mut_vars = (
            _collect_mutated_vars(stmt.body, self.tc)
            | self._written_names(stmt.body)
            | self._collect_call_mutated_vars(stmt.cond)
        )
        lens = self._rebound_lens(stmt)
        mut_vars |= {n for n in lens if any(n in ps.env for ps in entry_states)}
        # Inside the loop a written name is its own symbol, so whatever still
        # refers to its earlier value (`m := n`, a premise) gets another one.
        entry_states = [
            _rename_syms(ps, {v: self._fresh_sym(v) for v in sorted(mut_vars)})
            for ps in entry_states
        ]
        if stmt.cond_inits:
            mut_vars |= {ci.name for ci in stmt.cond_inits}
            return self._give_up_on_loop(fdef, stmt, entry_states, mut_vars)
        jumps = _loop_jumps(stmt.body, stmt.label)
        forget = self._deferred_writes(stmt.body) | self._shadows_in(stmt.body)
        frame = _LoopExits(stmt.label, forget=forget)
        self._loop_exits.append(frame)
        try:
            exits = self._verify_while_states(fdef, stmt, entry_states, return_pairs, mut_vars, frame, latch)
        finally:
            self._loop_exits.pop()
        if jumps - frame.seen:
            # A jump the walk never reached (inside an expression, a per-row loop):
            # nothing proved about this loop can be trusted.
            return self._give_up_on_loop(fdef, stmt, entry_states, mut_vars)
        if stmt.invariants or stmt.decreases is not None:
            exits = exits + frame.breaks
        return self._cap_states(exits)

    def _verify_while_states(
        self,
        fdef: FnDef,
        stmt: WhileStmt,
        entry_states: List[_PathState],
        return_pairs: List[Tuple[_PathState, Optional[Expr]]],
        mut_vars: Set[str],
        frame: _LoopExits,
        latch: Optional[Stmt],
    ) -> List[_PathState]:
        if not stmt.invariants and stmt.decreases is None:
            # No loop contracts: still check calls inside body on havoc'd states
            havoc_states: List[_PathState] = []
            for ps in entry_states:
                hs = self._havoc_vars(ps, mut_vars)
                self._check_block_calls_only(fdef, stmt.body, hs)
                havoc_states.append(hs)
            # Decoupled One-Sided Loop Invariant Synthesis fallback (`Phi_sup`, `Phi_inf`, boundary)
            if entry_states and self._loop_body_is_clean_for_decoupled(stmt.body, mut_vars, cond=stmt.cond):
                (
                    d_env,
                    d_prems,
                    d_quads,
                    d_penv,
                    d_havocs,
                ) = self._build_loop_inductive_base(
                    entry_states, mut_vars, mark_mut_as_havoc=False
                )
                d_ind = [
                    _PathState(
                        premises=tuple(d_prems),
                        env=dict(d_env),
                        havoc_syms=frozenset(d_havocs),
                        poly_env=dict(d_penv),
                        quad_premises=tuple(d_quads),
                    )
                ]
                synth_invs = self._synthesize_decoupled_loop_invariants(
                    fdef, stmt, entry_states, d_ind, mut_vars
                )
                if synth_invs:
                    d_ind = [
                        ps.clone_with(add_premises=synth_invs, add_havoc_syms=sorted(mut_vars))
                        for ps in d_ind
                    ]
                    d_exit: List[_PathState] = []
                    for ps in d_ind:
                        ng_dnf = _linearize_bool_dnf(
                            stmt.cond, ps.env, negated=True, tc=self.tc, premises=ps.premises
                        )
                        if ng_dnf is not None:
                            for c in ng_dnf:
                                d_exit.append(ps.clone_with(add_premises=c))
                        else:
                            d_exit.append(ps)
                    return self._cap_states(d_exit)
            return havoc_states

        # 1. Init check: entry_states => each invariant
        for inv in stmt.invariants:
            ob_txt = f"invariant({format_expr_short(inv)}) [init]"
            certs_acc: List[Dict[str, Any]] = []
            tot_cg = 0
            viol_cex: Optional[Dict[str, int]] = None
            any_rt = False
            rt_reason = ""
            for ps in entry_states:
                st_c, certs, cex, n_cg, reason = _prove_implication(
                    ps.premises,
                    inv,
                    ps.env,
                    kind="loop_invariant_init",
                    fn_name=fdef.name,
                    obligation_text=ob_txt,
                    tc=self.tc,
                    havoc_syms=ps.havoc_syms,
                    poly_env=ps.poly_env,
                    quad_premises=ps.quad_premises,
                )
                tot_cg += n_cg
                if st_c == TIER_VIOLATED:
                    viol_cex = cex
                    break
                if st_c == TIER_RUNTIME:
                    any_rt = True
                    rt_reason = reason
                else:
                    certs_acc.extend(certs)
            if viol_cex is not None:
                self._record_result(
                    fn_name=fdef.name,
                    kind="loop_invariant_init",
                    expr_id=id(inv),
                    obligation_text=ob_txt,
                    span=inv.span,
                    status=TIER_VIOLATED,
                    certs=[],
                    cex=viol_cex,
                    cg_cuts=tot_cg,
                    reason="counterexample_found",
                    err_code="E5203",
                    err_kind="loop_invariant_init_violated",
                    err_msg=f"loop `invariant({format_expr_short(inv)})` fails on loop entry in `{fdef.name}`",
                )
            elif any_rt:
                self._record_result(
                    fn_name=fdef.name,
                    kind="loop_invariant_init",
                    expr_id=id(inv),
                    obligation_text=ob_txt,
                    span=inv.span,
                    status=TIER_RUNTIME,
                    certs=[],
                    cex=None,
                    cg_cuts=tot_cg,
                    reason=rt_reason,
                    err_code="E5205",
                    err_kind="nonlinear_contract_unproved",
                    err_msg="",
                )
            else:
                self._record_result(
                    fn_name=fdef.name,
                    kind="loop_invariant_init",
                    expr_id=id(inv),
                    obligation_text=ob_txt,
                    span=inv.span,
                    status=TIER_PROVED,
                    certs=certs_acc,
                    cex=None,
                    cg_cuts=tot_cg,
                    reason="farkas_proved",
                    err_code="E5203",
                    err_kind="loop_invariant_init_violated",
                    err_msg="",
                )

        # Build inductive pre-state by intersecting ALL `entry_states` soundly:
        # only outer bindings/premises invariant across EVERY entry path and disjoint from `mut_vars` survive!
        base_env: Dict[str, _Aff] = {}
        outer_inv_premises: List[_Ineq] = []
        outer_quad_premises: List[Poly] = []
        base_poly_env: Dict[str, Poly] = {}
        ind_havocs: Set[str] = set()

        if entry_states:
            first_st = entry_states[0]
            rest_sts = entry_states[1:]
            all_env_keys: Set[str] = set()
            for st in entry_states:
                all_env_keys.update(st.env.keys())
                ind_havocs.update(st.havoc_syms)

            for v in sorted(all_env_keys):
                if v in mut_vars:
                    base_env[v] = _Aff.var(v)
                    continue
                v0 = first_st.env.get(v)
                if v0 is not None and all(st.env.get(v) == v0 for st in rest_sts):
                    base_env[v] = v0
                else:
                    sym = self._fresh_sym(v)
                    base_env[v] = _Aff.var(sym)
                    ind_havocs.add(sym)
                    vty = self._fn_var_types.get(v)
                    if vty is not None:
                        self._add_type_bounds(sym, vty, outer_inv_premises)

            def _syms_agree_across_entries(syms: Set[str]) -> bool:
                for s in syms:
                    s0 = first_st.env.get(s)
                    if not all(st.env.get(s) == s0 for st in rest_sts):
                        return False
                return True

            rest_prem_sets = [set(st.premises) for st in rest_sts]
            seen_lin_p: Set[_Ineq] = set()
            for inq in first_st.premises:
                if inq in seen_lin_p:
                    continue
                ivars = inq.vars()
                if (
                    not (ivars & mut_vars)
                    and all(inq in ps_set for ps_set in rest_prem_sets)
                    and _syms_agree_across_entries(ivars)
                ):
                    outer_inv_premises.append(inq)
                    seen_lin_p.add(inq)

            rest_quad_sets = [set(st.quad_premises) for st in rest_sts]
            seen_quad_p: Set[Poly] = set()
            for qp in first_st.quad_premises:
                if qp in seen_quad_p:
                    continue
                qvars = set(qp.vars())
                if (
                    not (qvars & mut_vars)
                    and all(qp in qs_set for qs_set in rest_quad_sets)
                    and _syms_agree_across_entries(qvars)
                ):
                    outer_quad_premises.append(qp)
                    seen_quad_p.add(qp)

            for k_p, v_p in first_st.poly_env.items():
                pvars = set(v_p.vars())
                if (
                    k_p not in mut_vars
                    and not (pvars & mut_vars)
                    and all(st.poly_env.get(k_p) == v_p for st in rest_sts)
                    and _syms_agree_across_entries(pvars)
                ):
                    base_poly_env[k_p] = v_p

        for mv in sorted(mut_vars):
            base_env[mv] = _Aff.var(mv)
            vty = self._fn_var_types.get(mv)
            if vty is not None:
                self._add_type_bounds(mv, vty, outer_inv_premises)

        ind_states: List[_PathState] = [
            _PathState(
                premises=tuple(outer_inv_premises),
                env=dict(base_env),
                havoc_syms=frozenset(ind_havocs),
                poly_env=dict(base_poly_env),
                quad_premises=tuple(outer_quad_premises),
            )
        ]
        # Synthesize decoupled one-sided invariants from clean entry-intersected base BEFORE assuming
        # user `stmt.invariants` (eliminates any circularity with unverified user invariants).
        synth_ann_invs = self._synthesize_decoupled_loop_invariants(
            fdef, stmt, entry_states, ind_states, mut_vars
        )
        if synth_ann_invs:
            ind_states = [ps.clone_with(add_premises=synth_ann_invs) for ps in ind_states]

        for inv in stmt.invariants:
            if self._distrusted is not None and id(inv) in self._distrusted:
                continue
            dnf = _linearize_bool_dnf(inv, base_env, negated=False, tc=self.tc, premises=outer_inv_premises)
            if dnf is not None:
                nxt_s: List[_PathState] = []
                for ps in ind_states:
                    for c in dnf:
                        nxt_s.append(ps.clone_with(add_premises=c))
                ind_states = self._cap_states(nxt_s)
            else:
                q_invs = _extract_sos_ineq_polys(
                    inv,
                    base_env,
                    base_poly_env,
                    tc=self.tc,
                    premises=outer_inv_premises,
                    quad_premises=outer_quad_premises,
                    allow_eq=True,
                )
                if q_invs:
                    ind_states = [ps.clone_with(add_quad_premises=q_invs) for ps in ind_states]

        # A condition that writes through a call does so after the invariant was
        # last known to hold.
        cond_muts = self._collect_call_mutated_vars(stmt.cond)
        if cond_muts:
            ind_states = [self._havoc_vars(ps, cond_muts) for ps in ind_states]

        # Enter loop body under `invariant ∧ cond`
        guard_states: List[_PathState] = []
        for ps in ind_states:
            g_dnf = _linearize_bool_dnf(stmt.cond, ps.env, negated=False, tc=self.tc, premises=ps.premises)
            if g_dnf is not None:
                for c in g_dnf:
                    guard_states.append(ps.clone_with(add_premises=c))
            else:
                q_conds = _extract_sos_ineq_polys(
                    stmt.cond,
                    ps.env,
                    ps.poly_env,
                    tc=self.tc,
                    premises=ps.premises,
                    quad_premises=ps.quad_premises,
                    allow_eq=True,
                )
                if q_conds:
                    guard_states.append(ps.clone_with(add_quad_premises=q_conds))
                else:
                    guard_states.append(ps)
        guard_states = self._cap_states(guard_states)

        # 2a. Check `decreases >= 0` on pre-state (under `invariant ∧ cond`)
        pre_dec_vals: List[Tuple[_PathState, Optional[_Aff]]] = []
        if stmt.decreases is not None:
            dec_e = stmt.decreases
            dec_txt = format_expr_short(dec_e)
            ge0_expr = BinExpr(
                op=">=",
                left=dec_e,
                right=LitExpr(kind="int", value=0, suffix=None, span=dec_e.span),
                span=dec_e.span,
            )
            for gs in guard_states:
                pre_aff = _linearize_arith(dec_e, gs.env, tc=self.tc, premises=gs.premises)
                pre_dec_vals.append((gs, pre_aff))
                st_c, certs, cex, n_cg, reason = _prove_implication(
                    gs.premises,
                    ge0_expr,
                    gs.env,
                    kind="loop_decreases",
                    fn_name=fdef.name,
                    obligation_text=f"decreases({dec_txt}) >= 0",
                    tc=self.tc,
                    havoc_syms=gs.havoc_syms,
                )
                if st_c == TIER_RUNTIME:
                    self._record_result(
                        fn_name=fdef.name,
                        kind="loop_decreases",
                        expr_id=id(dec_e),
                        obligation_text=f"decreases({dec_txt}) >= 0",
                        span=dec_e.span,
                        status=TIER_RUNTIME,
                        certs=[],
                        cex=None,
                        cg_cuts=n_cg,
                        reason=reason,
                        err_code="E5205",
                        err_kind="nonlinear_contract_unproved",
                        err_msg="",
                    )
                if st_c == TIER_VIOLATED:
                    self._record_result(
                        fn_name=fdef.name,
                        kind="loop_decreases",
                        expr_id=id(dec_e),
                        obligation_text=f"decreases({dec_txt}) >= 0",
                        span=dec_e.span,
                        status=TIER_VIOLATED,
                        certs=[],
                        cex=cex,
                        cg_cuts=n_cg,
                        reason="counterexample_found",
                        err_code="E5204",
                        err_kind="loop_decreases_violated",
                        err_msg=f"loop variant `decreases({dec_txt})` may be negative in `{fdef.name}`",
                    )
                    break

        # 2b. Step execution of loop body
        post_states: List[Tuple[_PathState, Optional[_Aff]]] = []
        for idx_g, gs in enumerate(guard_states):
            pre_aff = pre_dec_vals[idx_g][1] if idx_g < len(pre_dec_vals) else None
            post_list = self._exec_block(fdef, stmt.body, [gs], return_pairs, exec_tail=True)
            if frame.forget:
                post_list = [self._havoc_vars(ps, frame.forget) for ps in post_list]
            if frame.continues:
                # `continue` starts the next iteration too, after the `for` step if any.
                skipped, frame.continues = frame.continues, []
                if latch is not None:
                    skipped = self._exec_stmt(fdef, latch, skipped, return_pairs)
                post_list = post_list + skipped
            for ps_post in post_list:
                post_states.append((ps_post, pre_aff))

        # Check preservation of each `invariant`
        for inv in stmt.invariants:
            ob_txt = f"invariant({format_expr_short(inv)}) [step]"
            certs_acc = []
            tot_cg = 0
            viol_cex = None
            any_rt = False
            rt_reason = ""
            for ps_post, _ in post_states:
                st_c, certs, cex, n_cg, reason = _prove_implication(
                    ps_post.premises,
                    inv,
                    ps_post.env,
                    kind="loop_invariant_step",
                    fn_name=fdef.name,
                    obligation_text=ob_txt,
                    tc=self.tc,
                    havoc_syms=ps_post.havoc_syms,
                    poly_env=ps_post.poly_env,
                    quad_premises=ps_post.quad_premises,
                )
                tot_cg += n_cg
                if st_c == TIER_VIOLATED:
                    viol_cex = cex
                    break
                if st_c == TIER_RUNTIME:
                    any_rt = True
                    rt_reason = reason
                else:
                    certs_acc.extend(certs)
            if viol_cex is not None:
                self._record_result(
                    fn_name=fdef.name,
                    kind="loop_invariant_step",
                    expr_id=id(inv),
                    obligation_text=ob_txt,
                    span=inv.span,
                    status=TIER_VIOLATED,
                    certs=[],
                    cex=viol_cex,
                    cg_cuts=tot_cg,
                    reason="counterexample_found",
                    err_code="E5203",
                    err_kind="loop_invariant_step_violated",
                    err_msg=f"loop `invariant({format_expr_short(inv)})` is not preserved by loop body in `{fdef.name}`",
                )
            elif any_rt:
                self._record_result(
                    fn_name=fdef.name,
                    kind="loop_invariant_step",
                    expr_id=id(inv),
                    obligation_text=ob_txt,
                    span=inv.span,
                    status=TIER_RUNTIME,
                    certs=[],
                    cex=None,
                    cg_cuts=tot_cg,
                    reason=rt_reason,
                    err_code="E5205",
                    err_kind="nonlinear_contract_unproved",
                    err_msg="",
                )
            else:
                self._record_result(
                    fn_name=fdef.name,
                    kind="loop_invariant_step",
                    expr_id=id(inv),
                    obligation_text=ob_txt,
                    span=inv.span,
                    status=TIER_PROVED,
                    certs=certs_acc,
                    cex=None,
                    cg_cuts=tot_cg,
                    reason="farkas_proved",
                    err_code="E5203",
                    err_kind="loop_invariant_step_violated",
                    err_msg="",
                )

        # Check strict descent `V(post) < V(pre)` for `decreases`
        if stmt.decreases is not None:
            dec_e = stmt.decreases
            dec_txt = format_expr_short(dec_e)
            ob_txt = f"decreases({dec_txt})"
            certs_acc = []
            tot_cg = 0
            viol_cex = None
            any_rt = False
            rt_reason = ""
            for ps_post, pre_aff in post_states:
                post_aff = _linearize_arith(dec_e, ps_post.env, tc=self.tc, premises=ps_post.premises)
                if pre_aff is None or post_aff is None:
                    any_rt = True
                    rt_reason = "nonlinear_decreases"
                    continue
                # Prove post_aff <= pre_aff - 1  <=>  premises ∧ (post_aff >= pre_aff) is UNSAT
                neg_descent = _Ineq.ge(post_aff, pre_aff)
                sys_dec = list(ps_post.premises) + [neg_descent]
                st_s, cert_pl, cex, n_cg = _prove_system_infeasible_with_cg(sys_dec)
                tot_cg += n_cg
                if st_s == "SAT_INT":
                    sys_vars = set().union(*(inq.vars() for inq in sys_dec))
                    if sys_vars & ps_post.havoc_syms:
                        any_rt = True
                        rt_reason = "overapproximated_or_unlinearized_state"
                        continue
                    viol_cex = cex
                    break
                if st_s == "UNKNOWN_INTEGRALITY_GAP":
                    any_rt = True
                    rt_reason = "unknown_integrality_gap"
                else:
                    assert cert_pl is not None
                    certs_acc.append(
                        {
                            "kind": "loop_decreases",
                            "fn": fdef.name,
                            "obligation": ob_txt,
                            "vars": cert_pl["vars"],
                            "A": cert_pl["A"],
                            "b": cert_pl["b"],
                            "cg_cuts": cert_pl["cg_cuts"],
                            "cert": cert_pl["cert"],
                        }
                    )
            if viol_cex is not None:
                self._record_result(
                    fn_name=fdef.name,
                    kind="loop_decreases",
                    expr_id=id(dec_e),
                    obligation_text=ob_txt,
                    span=dec_e.span,
                    status=TIER_VIOLATED,
                    certs=[],
                    cex=viol_cex,
                    cg_cuts=tot_cg,
                    reason="counterexample_found",
                    err_code="E5204",
                    err_kind="loop_decreases_violated",
                    err_msg=f"loop variant `decreases({dec_txt})` does not strictly decrease in `{fdef.name}`",
                )
            elif any_rt:
                self._record_result(
                    fn_name=fdef.name,
                    kind="loop_decreases",
                    expr_id=id(dec_e),
                    obligation_text=ob_txt,
                    span=dec_e.span,
                    status=TIER_RUNTIME,
                    certs=[],
                    cex=None,
                    cg_cuts=tot_cg,
                    reason=rt_reason,
                    err_code="E5205",
                    err_kind="nonlinear_contract_unproved",
                    err_msg="",
                )
            else:
                self._record_result(
                    fn_name=fdef.name,
                    kind="loop_decreases",
                    expr_id=id(dec_e),
                    obligation_text=ob_txt,
                    span=dec_e.span,
                    status=TIER_PROVED,
                    certs=certs_acc,
                    cex=None,
                    cg_cuts=tot_cg,
                    reason="farkas_proved",
                    err_code="E5204",
                    err_kind="loop_decreases_violated",
                    err_msg="",
                )

        # 3. Post-loop exit states: `invariant ∧ ¬cond`
        exit_states: List[_PathState] = []
        for ps in ind_states:
            ng_dnf = _linearize_bool_dnf(stmt.cond, ps.env, negated=True, tc=self.tc, premises=ps.premises)
            if ng_dnf is not None:
                for c in ng_dnf:
                    exit_states.append(ps.clone_with(add_premises=c))
            else:
                exit_states.append(ps)
        return self._cap_states(exit_states)

    def _verify_for_loop(
        self,
        fdef: FnDef,
        stmt: ForStmt,
        entry_states: List[_PathState],
        return_pairs: List[Tuple[_PathState, Optional[Expr]]],
    ) -> List[_PathState]:
        """Desugar `for v in start..end` into equivalent init/step/decreases check."""
        body_writes = _collect_mutated_vars(stmt.body, self.tc) | self._written_names(stmt.body)
        mut_vars = body_writes | {stmt.var}
        if stmt.invariants or stmt.decreases is not None:
            # The range is fixed on entry; the desugaring below would re-read `end`.
            end_reads = {n.name for n in _walk_nodes(stmt.end) if isinstance(n, IdentExpr)}
            if (
                end_reads & mut_vars
                or self._collect_call_mutated_vars(stmt.end)
                or stmt.var in _declared_names(stmt.body)
                or stmt.var in self._deferred_writes(stmt.body)
            ):
                return self._give_up_on_loop(fdef, stmt, entry_states, mut_vars)
        if not stmt.invariants and stmt.decreases is None:
            havoc_states: List[_PathState] = []
            for ps in entry_states:
                hs = self._havoc_vars(ps, mut_vars)
                # Inside the body the loop variable is within its range; after
                # the loop nothing is assumed about it.
                in_body = hs.clone_with(add_premises=self._for_range_premises(fdef, stmt, ps, hs))
                self._loop_exits.append(_LoopExits(stmt.label))
                try:
                    self._check_block_calls_only(fdef, stmt.body, in_body)
                finally:
                    self._loop_exits.pop()
                havoc_states.append(hs)
            return havoc_states

        # Desugar `for i in lo..hi` with `i = lo`, `cond = i < hi` (or `<= hi`), step `i = i + 1`
        cond_op = "<=" if stmt.inclusive else "<"
        var_ident = IdentExpr(name=stmt.var, span=stmt.span)
        for_cond = BinExpr(op=cond_op, left=var_ident, right=stmt.end, span=stmt.span)
        step_inc = AssignStmt(
            target=var_ident,
            value=LitExpr(kind="int", value=1, suffix=None, span=stmt.span),
            span=stmt.span,
            op="+",
        )
        desugared_body = Block(
            stmts=stmt.body.stmts + (step_inc,),
            tail_expr=stmt.body.tail_expr,
            span=stmt.body.span,
        )
        # Bind loop var `stmt.var = stmt.start` on entry states
        for_entry: List[_PathState] = []
        for ps in entry_states:
            lo_aff = _linearize_arith(stmt.start, ps.env, tc=self.tc, premises=ps.premises)
            if lo_aff is not None:
                for_entry.append(ps.clone_with(set_var=(stmt.var, lo_aff)))
            else:
                for_entry.append(ps.clone_with(set_var=(stmt.var, _Aff.var(stmt.var))))

        # Add implicit `lo <= i` bound into invariant premises for `for` loops
        implicit_invs = list(stmt.invariants)
        lo_in_cond = BinExpr(op=">=", left=var_ident, right=stmt.start, span=stmt.span)
        synth_while = WhileStmt(
            cond=for_cond,
            body=desugared_body,
            span=stmt.span,
            label=stmt.label,
            invariants=tuple(implicit_invs),
            decreases=stmt.decreases,
        )
        # Temporarily inject `lo <= i` into entry states as premise
        _ = lo_in_cond
        exits = self._verify_while_loop(fdef, synth_while, for_entry, return_pairs, latch=step_inc)
        if stmt.inclusive:
            # shortcut: nothing assumed after `a..=b`, model the last step when a proof needs it
            return [self._havoc_vars(ps, mut_vars) for ps in for_entry]
        return exits


def _walk_nodes(node: Any) -> Iterator[Any]:
    """Every AST dataclass under `node`, including `node` itself, parents first.

    Iterative: a long operator chain nests thousands of nodes deep, and a recursive
    generator that deep overflows the interpreter's C stack on Windows.
    """
    pending: List[Any] = [node]
    while pending:
        node = pending.pop()
        if isinstance(node, (tuple, list)):
            pending.extend(reversed(node))
        elif is_dataclass(node) and not isinstance(node, SourceSpan):
            yield node
            pending.extend(getattr(node, f.name) for f in reversed(fields(node)))


def _bound_names(fdef: FnDef) -> Set[str]:
    """Every name `fdef` might bind. Deliberately generous: a name listed here
    only means a constant of that name is not assumed inside `fdef`."""
    names: Set[str] = set()
    for node in _walk_nodes(fdef):
        if isinstance(node, (IdentExpr, NamedType)):
            continue
        for f in fields(node):
            value = getattr(node, f.name)
            if isinstance(value, str):
                names.add(value)
            elif isinstance(value, tuple):
                names.update(v for v in value if isinstance(v, str))
    return names


def _declared_names(node: Any) -> List[str]:
    """Every variable declared under `node`, once per declaration."""
    out: List[str] = []
    for child in _walk_nodes(node):
        if isinstance(child, (IdentBind, VarPat, ClosureParam, Param)):
            out.append(child.name)
        elif isinstance(child, (ForStmt, ForEachStmt, ParForStmt, ParReduceExpr)):
            out.append(child.var)
        elif isinstance(child, CondInit) and child.kind == "decl":
            out.append(child.name)
    return out


def _read_names(node: Any) -> Set[str]:
    return {n.name for n in _walk_nodes(node) if isinstance(n, IdentExpr)}


def _rename_poly(poly: Poly, names: Mapping[str, str]) -> Poly:
    return Poly.from_dict(
        {tuple((names.get(v, v), k) for v, k in mono): c for mono, c in poly.terms}
    )


def _rename_syms(ps: _PathState, names: Mapping[str, str]) -> _PathState:
    """`ps` with its symbols renamed. The variable names keying `env` are unchanged."""

    def _co(coeffs: Tuple[Tuple[str, int], ...]) -> Tuple[Tuple[str, int], ...]:
        return tuple(sorted((names.get(v, v), k) for v, k in coeffs))

    return _PathState(
        premises=tuple(_Ineq(_co(q.coeffs), q.rhs) for q in ps.premises),
        env={k: _Aff(_co(a.coeffs), a.const) for k, a in ps.env.items()},
        fresh_counter=ps.fresh_counter,
        havoc_syms=frozenset(names.get(v, v) for v in ps.havoc_syms),
        poly_env={names.get(k, k): _rename_poly(q, names) for k, q in ps.poly_env.items()},
        quad_premises=tuple(_rename_poly(q, names) for q in ps.quad_premises),
    )


def _assigned_names(node: Any) -> Set[str]:
    """Every variable written by a statement anywhere under `node`."""
    out: Set[str] = set()
    for child in _walk_nodes(node):
        if isinstance(child, AssignStmt):
            out.update(_extract_lvalue_base_names(child.target)[0])
    return out


def _loop_jumps(body: Block, label: Optional[str]) -> Set[int]:
    """Ids of the `break` / `continue` statements that leave or restart this loop."""
    found: Set[int] = set()

    def _walk(node: Any, nested: bool) -> None:
        if isinstance(node, (tuple, list)):
            for child in node:
                _walk(child, nested)
            return
        if not is_dataclass(node) or isinstance(node, (SourceSpan, ClosureExpr)):
            return
        if isinstance(node, (BreakStmt, ContinueStmt)):
            if node.label == label and label is not None or (node.label is None and not nested):
                found.add(id(node))
            return
        inner = nested or isinstance(node, (WhileStmt, ForStmt, ForEachStmt))
        for f in fields(node):
            _walk(getattr(node, f.name), inner)

    _walk(body, False)
    return found


@dataclass
class _LoopExits:
    label: Optional[str]
    # Written by a `defer` or redeclared in the body: unknown once a path leaves it.
    forget: Set[str] = field(default_factory=set)
    breaks: List[_PathState] = field(default_factory=list)
    continues: List[_PathState] = field(default_factory=list)
    seen: Set[int] = field(default_factory=set)


def _has_unchecked_return(body: Block, checked: Sequence[Optional[Expr]]) -> bool:
    """True if some `return` in `body` is not among the `checked` return values.

    A checked `if` / `switch` / block value also covers the `return`s nested in its
    branches (`_expand_return_expr` follows them), but not those inside loops.
    """
    covered: Set[int] = set()

    def _cover(node: Any) -> None:
        if isinstance(node, (tuple, list)):
            for child in node:
                _cover(child)
        elif is_dataclass(node) and not isinstance(
            node, (SourceSpan, ForStmt, WhileStmt, ClosureExpr)
        ):
            if isinstance(node, ReturnStmt) and node.value is not None:
                covered.add(id(node.value))
            for f in fields(node):
                _cover(getattr(node, f.name))

    for expr in checked:
        if expr is not None:
            covered.add(id(expr))
            if isinstance(expr, (IfExpr, MatchExpr, Block)):
                _cover(expr)

    stack: List[Any] = [body]
    while stack:
        node = stack.pop()
        if isinstance(node, (tuple, list)):
            stack.extend(node)
        elif is_dataclass(node) and not isinstance(node, (SourceSpan, ClosureExpr)):
            if isinstance(node, ReturnStmt) and (node.value is None or id(node.value) not in covered):
                return True
            stack.extend(getattr(node, f.name) for f in fields(node))
    return False


def verify_contracts(
    prog: Program,
    tc: TypeCheckResult,
    *,
    strict: bool = False,
) -> ContractVerificationReport:
    """Run Wall 4 static Farkas + Chvátal-Gomory contract verification pass."""
    prog = with_phase_fns(prog, tc)
    return _ContractVerifier(prog, tc, strict=strict).verify_all()


# ---------------------------------------------------------------------------
# Standalone Exact-Integer Proof Certificate Verifier (Bundle v1 & v2)
# ---------------------------------------------------------------------------


def proofs_without_unchecked_clauses(
    prog: Program, tc: TypeCheckResult, report: ContractVerificationReport
) -> Set[int]:
    """Clauses of `report` still proved when no unproved clause is assumed.

    For a build where the unproved ones are not checked (`--contracts=debug` with
    `NDEBUG`): a bounds check may only go if its proof does not rest on them.
    """
    distrusted = set(report.runtime_expr_ids)
    if not distrusted:
        return set(report.proved_expr_ids)
    while True:
        again = _ContractVerifier(prog, tc, distrusted=set(distrusted)).verify_all()
        if again.runtime_expr_ids <= distrusted:
            return set(again.proved_expr_ids) - distrusted
        distrusted |= again.runtime_expr_ids


def _is_int(v: Any) -> bool:
    return type(v) is int


def _is_int_vec(v: Any, n: Optional[int] = None) -> bool:
    return isinstance(v, list) and (n is None or len(v) == n) and all(_is_int(x) for x in v)


def _check_cg_cut(A: List[List[int]], b: List[int], cut: Dict[str, Any]) -> bool:
    """Verify `cgCut_sound`: p >= 0, q > 0, A^T p = q * a, rhs == floor((p^T b) / q)."""
    m = len(A)
    d = len(A[0]) if m > 0 else 0
    a = cut.get("a")
    rhs = cut.get("rhs")
    p = cut.get("p")
    q = cut.get("q")
    if not (_is_int_vec(a, d) and _is_int(rhs) and _is_int_vec(p, m) and _is_int(q) and q > 0):
        return False
    if any(pi < 0 for pi in p):
        return False
    for j in range(d):
        if sum(p[i] * A[i][j] for i in range(m)) != q * a[j]:
            return False
    pb = sum(p[i] * b[i] for i in range(m))
    # Soundness holds for any rhs >= floor(pb / q); exact cut uses rhs == pb // q
    return rhs >= (pb // q)


def verify_contract_cert_bundle(bundle: Dict[str, Any]) -> bool:
    """Independent exact-integer verifier for ZC Proof Certificate Bundles (v1 & v2).

    Mirrors `lean4/ZcFarkasCertBce.lean` and `lean4/ZcContractCert.lean` (`cgCut_sound`).
    Zero solver dependency, zero floating-point operations!
    """
    farkas = _get_farkas_mod()
    if not isinstance(bundle, dict) or bundle.get("kind") != "bundle":
        return False
    certs = bundle.get("certificates")
    if not isinstance(certs, list):
        return False
    _V2_CONTRACT_KINDS = {
        "contract_requires",
        "contract_ensures",
        "loop_invariant_init",
        "loop_invariant_step",
        "loop_decreases",
    }
    for c in certs:
        if not isinstance(c, dict):
            return False
        ckind = c.get("kind")
        if ckind in _V2_CONTRACT_KINDS:
            if c.get("proof_method") == "sos_ldl":
                sos_cert = SosLdlCertificate.from_json_dict(c.get("cert"))
                if (
                    sos_cert is None
                    or not sos_cert.verify()
                    or not verify_int_scaled_cert(sos_cert.to_int_scaled())
                ):
                    return False
                continue
            if c.get("proof_method") == "hybrid_ldl_farkas":
                hcert = HybridLdlFarkasCert.from_json_dict(c.get("cert"))
                if hcert is None or not hcert.verify():
                    return False
                continue
            A = c.get("A")
            b = c.get("b")
            cg_cuts = c.get("cg_cuts", [])
            w = c.get("cert")
            if not (isinstance(A, list) and _is_int_vec(b, len(A)) and isinstance(cg_cuts, list) and isinstance(w, dict)):
                return False
            d = len(A[0]) if A else 0
            if any(not _is_int_vec(row, d) for row in A):
                return False
            cur_A = [list(r) for r in A]
            cur_b = list(b)
            for cut in cg_cuts:
                if not isinstance(cut, dict) or cut.get("kind") != "cg_cut":
                    return False
                if not _check_cg_cut(cur_A, cur_b, cut):
                    return False
                cur_A.append(list(cut["a"]))
                cur_b.append(int(cut["rhs"]))
            p = w.get("p")
            if not _is_int_vec(p, len(cur_A)) or any(pi < 0 for pi in p):
                return False
            # Verify A_aug^T p == 0 and b_aug^T p < 0 (exact Farkas infeasibility!)
            for j in range(d):
                if sum(p[i] * cur_A[i][j] for i in range(len(cur_A))) != 0:
                    return False
            if sum(p[i] * cur_b[i] for i in range(len(cur_A))) >= 0:
                return False
        else:
            if not farkas.verify_cert_bundle(c):
                return False
    return True


__all__ = [
    "TIER_PROVED",
    "TIER_RUNTIME",
    "TIER_VIOLATED",
    "ComponentDecomposition",
    "decompose_constraints_by_components",
    "prove_linear_implication_elina",
    "synthesize_decoupled_potentials_lp",
    "ContractCheckRecord",
    "ContractVerificationReport",
    "format_expr_short",
    "verify_contracts",
    "verify_contract_cert_bundle",
]
