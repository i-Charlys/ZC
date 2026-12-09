"""AI Revolution #1: Neuro-Symbolic Typed Holes, Exact Farkas CEGIS Synthesis, and Agent-Loop Oracle.

Pure Python 3 stdlib only. Exact `int` and `fractions.Fraction` arithmetic throughout —
ZERO floating-point literals, divisions, or calls.

Capabilities:
  1. `inspect_holes(source, filename)`:
     Extracts every typed/synthesis hole (`_?`, `hole(...)`, `synth(...)`) with its
     inferred expected type, enclosing function, in-scope bindings + exact Farkas LP
     integer bounds (`{min, max}`), enclosing `ensures(...)` obligations, and ranked
     type-compatible expression candidates.
  2. `synthesize_hole(source, filename, hole_info)` / `synthesize_source(source, filename)`:
     Exact Counterexample-Guided Inductive Synthesis (CEGIS) powered by ZC's Bland
     Simplex Farkas + Chvátal-Gomory contract verifier (`zclang/contract_verifier.py`):
       - Exact Farkas realizability pre-check (proves contradictory specs `UNSAT_FARKAS`
         immediately with `E2091`).
       - Spec-guided structured expression grammar (direct vars/constants/arithmetic,
         2-way & 3-way piecewise `if`/`else` branches, and bitwise power-of-2 templates).
       - O(1) concrete counterexample pruning using exact primal vertices `x*` from
         Bland Simplex, followed by formal Farkas proof and full-pipeline confirmation.
  3. `run_agent_loop(source, filename)`:
     Single-call sub-50ms structured JSON oracle combining diagnostics, holes,
     synthesized verified fixes, contract verification status, and `proof_cert_ready`.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
import json
import time
from typing import Any, Dict, List, Mapping, Optional, Sequence, Set, Tuple, Union

from zclang.aara_verifier import verify_aara_bounds
from zclang.ast import (
    BinExpr,
    Block,
    CallExpr,
    CastExpr,
    ChainedCmpExpr,
    Expr,
    FnDef,
    HoleExpr,
    IdentBind,
    IdentExpr,
    IfExpr,
    LetStmt,
    LitExpr,
    Program,
    ReturnStmt,
    TernaryExpr,
    UnaryExpr,
)
from zclang.contract_verifier import (
    MAX_DNF_BRANCHES,
    TIER_PROVED,
    TIER_RUNTIME,
    TIER_VIOLATED,
    _Aff,
    _ContractVerifier,
    _Ineq,
    _build_matrix,
    _get_farkas_mod,
    _linearize_arith,
    _linearize_bool_dnf,
    _prove_implication,
    _prove_system_infeasible_with_cg,
    format_expr_short,
    verify_contracts,
)
from zclang.diag_explain import get_explanation
from zclang.diag_fix import apply_text_edits
from zclang.errors import (
    EXIT_AARA,
    EXIT_OK,
    EXIT_TYPE,
    Diagnostic,
    SourceSpan,
    TextEdit,
    ZcError,
    exit_code_for_diagnostics,
    format_diagnostics_ai,
)
from zclang.loop_fusion import analyze_loop_fusion
from zclang.mem_budget import analyze_program_mem_budget, extract_program_ram_budgets
from zclang.parser import parse_source
from zclang.phase_scheduler import analyze_phase_schedules
from zclang.qtt_regions import analyze_qtt_regions
from zclang.storage_coloring import analyze_storage_coloring
from zclang.typecheck import (
    HoleInfo,
    TypeChecker,
    check_program,
    inspect_program_holes,
)
from zclang.typesys import (
    BOOL_TY,
    EnumTy,
    StructTy,
    Type,
    int_type_bounds,
    is_int_type,
    is_unsigned_int_type,
)


# ---------------------------------------------------------------------------
# Public Dataclasses
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class ScopedBindingReport:
    """In-scope binding visible at a hole with optional exact integer bounds."""

    name: str
    type_name: str
    is_mut: bool
    bounds: Optional[Dict[str, int]] = None  # {"min": int, "max": int} for integer types

    def to_dict(self) -> Dict[str, Any]:
        d: Dict[str, Any] = {
            "name": self.name,
            "type": self.type_name,
        }
        if self.bounds is not None:
            d["bounds"] = dict(self.bounds)
        return d


@dataclass(frozen=True)
class InspectedHole:
    """Structured inspection record for a single typed or synthesis hole."""

    index: int
    name: Optional[str]
    is_synth: bool
    expected_type: str
    enclosing_fn: str
    loc: str
    src: str
    span: SourceSpan
    in_scope: Tuple[ScopedBindingReport, ...]
    obligations: Tuple[str, ...]
    candidates: Tuple[str, ...]
    raw_info: HoleInfo

    def to_dict(self) -> Dict[str, Any]:
        return {
            "index": self.index,
            "name": self.name,
            "is_synth": self.is_synth,
            "expected_type": self.expected_type,
            "enclosing_fn": self.enclosing_fn,
            "loc": self.loc,
            "src": self.src,
            "in_scope": [b.to_dict() for b in self.in_scope],
            "obligations": list(self.obligations),
            "candidates": list(self.candidates),
        }


@dataclass(frozen=True)
class HoleInspectionReport:
    """Complete result of `inspect_holes(source, filename)`."""

    file: str
    holes: Tuple[InspectedHole, ...]
    diagnostics: Tuple[Diagnostic, ...]
    elapsed_ms: int

    def to_dict(self) -> Dict[str, Any]:
        return {
            "file": self.file,
            "hole_count": len(self.holes),
            "holes": [h.to_dict() for h in self.holes],
            "elapsed_ms": self.elapsed_ms,
        }


@dataclass(frozen=True)
class SynthesizedSolution:
    """Result of synthesizing a single hole with exact Farkas CEGIS."""

    code: str
    verified: bool
    proof_kind: str  # "PROVED_FARKAS" | "UNSAT_FARKAS" | "SYNTH_UNSATISFIABLE" | "CONCRETE_CHECKED"
    cegis_iters: int
    counterexamples_pruned: int
    elapsed_ms: int
    edit: Optional[TextEdit]
    hole_loc: str = ""
    enclosing_fn: str = ""
    hole_name: Optional[str] = None
    error_code: Optional[str] = None
    reason: str = ""
    certificates_count: int = 0

    def to_dict(self) -> Dict[str, Any]:
        d: Dict[str, Any] = {
            "code": self.code,
            "verified": self.verified,
            "proof_kind": self.proof_kind,
            "cegis_iters": self.cegis_iters,
            "counterexamples_pruned": self.counterexamples_pruned,
            "elapsed_ms": self.elapsed_ms,
            "edit": self.edit.to_dict() if self.edit is not None else None,
            "hole_loc": self.hole_loc,
            "enclosing_fn": self.enclosing_fn,
        }
        if self.hole_name is not None:
            d["hole_name"] = self.hole_name
        if self.error_code is not None:
            d["error_code"] = self.error_code
        if self.reason:
            d["reason"] = self.reason
        if self.certificates_count > 0:
            d["certificates_count"] = self.certificates_count
        return d


# ---------------------------------------------------------------------------
# Exact Integer Utilities (ZERO Floats)
# ---------------------------------------------------------------------------


def _elapsed_ms_since(t0_ns: int) -> int:
    return (time.perf_counter_ns() - t0_ns) // 1_000_000


def _floor_fraction(val: Fraction) -> int:
    """Exact mathematical floor of a Fraction using integer division only."""
    return val.numerator // val.denominator


def _trunc_div_int(a: int, b: int) -> int:
    """Exact C-style truncating integer division without floats."""
    neg = (a < 0) ^ (b < 0)
    q = abs(a) // abs(b)
    return -q if neg else q


def _extract_src_line(source: str, span: SourceSpan) -> str:
    lines = source.splitlines()
    idx = span.start_line - 1
    if 0 <= idx < len(lines):
        return lines[idx].strip()
    return ""


# ---------------------------------------------------------------------------
# Exact Farkas LP Variable Bounds Inference
# ---------------------------------------------------------------------------


def _build_hole_premise_dnf(hole: HoleInfo) -> List[List[_Ineq]]:
    """Build exact integer linear DNF premises active at `hole`."""
    env: Dict[str, _Aff] = {}
    base_ineqs: List[_Ineq] = []

    for name, ty, _ in hole.in_scope:
        if is_int_type(ty):
            env[name] = _Aff.var(name)
            lo_ty, hi_ty = int_type_bounds(ty)
            base_ineqs.append(_Ineq.ge(_Aff.var(name), _Aff.lit(lo_ty)))
            base_ineqs.append(_Ineq.le(_Aff.var(name), _Aff.lit(hi_ty)))

    for name, lo_c, hi_c in hole.const_bounds:
        if name in env:
            if lo_c is not None:
                base_ineqs.append(_Ineq.ge(_Aff.var(name), _Aff.lit(lo_c)))
            if hi_c is not None:
                base_ineqs.append(_Ineq.le(_Aff.var(name), _Aff.lit(hi_c)))

    for var_name, start_e, end_e, inclusive in hole.for_bounds:
        if var_name not in env:
            env[var_name] = _Aff.var(var_name)
        s_aff = _linearize_arith(start_e, env)
        e_aff = _linearize_arith(end_e, env)
        v_aff = _Aff.var(var_name)
        if s_aff is not None:
            base_ineqs.append(_Ineq.ge(v_aff, s_aff))
        if e_aff is not None:
            if inclusive:
                base_ineqs.append(_Ineq.le(v_aff, e_aff))
            else:
                base_ineqs.append(_Ineq.lt(v_aff, e_aff))

    branches: List[List[_Ineq]] = [base_ineqs]

    def _conj_predicate(pred: Expr, positive: bool) -> None:
        nonlocal branches
        dnf = _linearize_bool_dnf(pred, env, negated=not positive)
        if dnf is None or not dnf:
            return
        nxt: List[List[_Ineq]] = []
        for b in branches:
            for c in dnf:
                nxt.append(b + c)
                if len(nxt) >= MAX_DNF_BRANCHES:
                    break
            if len(nxt) >= MAX_DNF_BRANCHES:
                break
        if nxt:
            branches = nxt

    for req_e in hole.requires:
        _conj_predicate(req_e, True)
    for inv_e in hole.invariants:
        _conj_predicate(inv_e, True)
    for guard_e, is_pos in hole.path_guards:
        _conj_predicate(guard_e, is_pos)

    return branches


def _compute_exact_farkas_bounds(hole: HoleInfo) -> Dict[str, Dict[str, int]]:
    """Compute exact integer `{min, max}` bounds for all integer variables in scope at `hole`.

    Uses ZC's exact rational Bland Simplex LP solver via LP duality:
      max c^T x  s.t. A x <= b  ==  min b^T y  s.t. A^T y = c, y >= 0.
    """
    int_vars: Dict[str, Tuple[int, int]] = {}
    for name, ty, _ in hole.in_scope:
        if is_int_type(ty):
            int_vars[name] = int_type_bounds(ty)

    if not int_vars:
        return {}

    branches = _build_hole_premise_dnf(hole)
    farkas = _get_farkas_mod()

    # Hull over feasible DNF branches
    hull_lo: Dict[str, Optional[int]] = {v: None for v in int_vars}
    hull_hi: Dict[str, Optional[int]] = {v: None for v in int_vars}
    any_feasible = False

    for ineqs in branches:
        var_set: Set[str] = set(int_vars.keys())
        for inq in ineqs:
            var_set.update(inq.vars())
        var_order = sorted(var_set)
        A, b = _build_matrix(ineqs, var_order)
        m = len(A)
        d = len(var_order)
        if m == 0 or d == 0:
            continue

        # Check branch feasibility first
        p_inf, _ = farkas.solve_farkas_infeasible(A, b)
        if p_inf is not None:
            continue
        any_feasible = True

        M_lp = [[A[i][j] for i in range(m)] for j in range(d)]
        v_to_idx = {v: i for i, v in enumerate(var_order)}

        for vname, (ty_lo, ty_hi) in int_vars.items():
            k = v_to_idx[vname]
            branch_lo = ty_lo
            branch_hi = ty_hi

            # Tightest upper bound: max x_k = min b^T y s.t. A^T y = e_k, y >= 0
            c_up = [0] * d
            c_up[k] = 1
            st_u, pl_u = farkas._solve_standard_lp(M_lp, c_up, b)
            if st_u == "optimal":
                _, opt_val, _ = pl_u
                u_int = _floor_fraction(opt_val)
                if u_int < branch_hi:
                    branch_hi = u_int

            # Tightest lower bound: max (-x_k) = min b^T y s.t. A^T y = -e_k, y >= 0
            c_lo = [0] * d
            c_lo[k] = -1
            st_l, pl_l = farkas._solve_standard_lp(M_lp, c_lo, b)
            if st_l == "optimal":
                _, opt_val_l, _ = pl_l
                l_int = -_floor_fraction(opt_val_l)
                if l_int > branch_lo:
                    branch_lo = l_int

            if hull_lo[vname] is None or branch_lo < hull_lo[vname]:  # type: ignore[operator]
                hull_lo[vname] = branch_lo
            if hull_hi[vname] is None or branch_hi > hull_hi[vname]:  # type: ignore[operator]
                hull_hi[vname] = branch_hi

    result: Dict[str, Dict[str, int]] = {}
    for vname, (ty_lo, ty_hi) in int_vars.items():
        if any_feasible and hull_lo[vname] is not None and hull_hi[vname] is not None:
            result[vname] = {"min": int(hull_lo[vname]), "max": int(hull_hi[vname])}
        else:
            result[vname] = {"min": int(ty_lo), "max": int(ty_hi)}
    return result


# ---------------------------------------------------------------------------
# Candidate Ranking for `inspect_holes`
# ---------------------------------------------------------------------------


def _rank_hole_candidates(hole: HoleInfo, prog: Program) -> Tuple[str, ...]:
    """Generate ranked type-compatible expression candidates for a typed hole."""
    exp = hole.expected_type
    cands: List[str] = []
    seen: Set[str] = set()

    def _add(expr_str: str) -> None:
        if expr_str not in seen:
            seen.add(expr_str)
            cands.append(expr_str)

    # 1. Exact-type bindings in scope (innermost first)
    exact_vars: List[str] = []
    for name, ty, _ in hole.in_scope:
        if exp is None or ty == exp:
            exact_vars.append(name)
            _add(name)

    # 2. Type-specific literals & simple combinations
    if exp is not None:
        if is_int_type(exp):
            _add("0")
            _add("1")
            for v in exact_vars[:3]:
                _add(f"{v} + 1")
                _add(f"{v} - 1")
            if len(exact_vars) >= 2:
                a, b = exact_vars[0], exact_vars[1]
                _add(f"{a} + {b}")
                _add(f"{a} - {b}")
        elif exp == BOOL_TY:
            _add("true")
            _add("false")
            int_names = [n for n, t, _ in hole.in_scope if is_int_type(t)]
            if len(int_names) >= 2:
                _add(f"{int_names[0]} < {int_names[1]}")
                _add(f"{int_names[0]} == {int_names[1]}")
        elif isinstance(exp, EnumTy):
            for item in prog.items:
                if hasattr(item, "variants") and getattr(item, "name", None) == exp.name:
                    for v in item.variants:
                        if not v.payload_types:
                            _add(f"{exp.name}.{v.name}")
        elif isinstance(exp, StructTy):
            for name, ty, _ in hole.in_scope:
                if ty == exp:
                    _add(name)

    return tuple(cands[:10])


# ---------------------------------------------------------------------------
# Public API 1: `inspect_holes`
# ---------------------------------------------------------------------------


def inspect_holes(source: str, filename: str = "<input>") -> HoleInspectionReport:
    """Inspect all typed/synthesis holes in `source` with exact Farkas bounds & candidates."""
    t0_ns = time.perf_counter_ns()
    prog = parse_source(source, filename=filename)
    raw_holes, diags, _tc = inspect_program_holes(prog)

    inspected: List[InspectedHole] = []
    for idx, h in enumerate(raw_holes):
        bounds_map = _compute_exact_farkas_bounds(h)
        scoped_reports: List[ScopedBindingReport] = []
        for name, ty, is_mut in h.in_scope:
            scoped_reports.append(
                ScopedBindingReport(
                    name=name,
                    type_name=ty.pretty(),
                    is_mut=is_mut,
                    bounds=bounds_map.get(name),
                )
            )
        obligations = tuple(format_expr_short(e) for e in h.ensures)
        candidates = _rank_hole_candidates(h, prog)
        exp_str = h.expected_type.pretty() if h.expected_type is not None else "<unknown>"
        inspected.append(
            InspectedHole(
                index=idx,
                name=h.name,
                is_synth=h.is_synth,
                expected_type=exp_str,
                enclosing_fn=h.enclosing_fn,
                loc=h.span.format_loc(),
                src=_extract_src_line(source, h.span),
                span=h.span,
                in_scope=tuple(scoped_reports),
                obligations=obligations,
                candidates=candidates,
                raw_info=h,
            )
        )

    return HoleInspectionReport(
        file=filename,
        holes=tuple(inspected),
        diagnostics=tuple(diags),
        elapsed_ms=_elapsed_ms_since(t0_ns),
    )


# ---------------------------------------------------------------------------
# Exact Concrete Integer Evaluator (for O(1) CEGIS Counterexample Filtering)
# ---------------------------------------------------------------------------


def _eval_expr_exact(
    expr: Expr, env: Mapping[str, int]
) -> Optional[Union[int, bool]]:
    """Evaluate a ZC AST expression exactly over Python arbitrary-precision `int`/`bool`."""
    if isinstance(expr, LitExpr):
        if expr.kind in ("int", "byte") and isinstance(expr.value, int):
            return int(expr.value)
        if expr.kind == "bool":
            return bool(expr.value)
        return None
    if isinstance(expr, IdentExpr):
        if expr.name in env:
            return env[expr.name]
        return None
    if isinstance(expr, CastExpr):
        return _eval_expr_exact(expr.expr, env)
    if isinstance(expr, UnaryExpr):
        v = _eval_expr_exact(expr.operand, env)
        if v is None:
            return None
        if expr.op == "-" and isinstance(v, int) and not isinstance(v, bool):
            return -v
        if expr.op == "~" and isinstance(v, int) and not isinstance(v, bool):
            return ~v
        if expr.op in ("!", "not") and isinstance(v, bool):
            return not v
        return None
    if isinstance(expr, ChainedCmpExpr):
        vals: List[int] = []
        for opnd in expr.operands:
            v = _eval_expr_exact(opnd, env)
            if v is None or isinstance(v, bool):
                return None
            vals.append(v)
        for op, a, b in zip(expr.ops, vals, vals[1:]):
            if not _eval_cmp_op(op, a, b):
                return False
        return True
    if isinstance(expr, BinExpr):
        if expr.op in ("and", "&&"):
            lv = _eval_expr_exact(expr.left, env)
            if lv is False:
                return False
            if lv is not True:
                return None
            rv = _eval_expr_exact(expr.right, env)
            return rv if isinstance(rv, bool) else None
        if expr.op in ("or", "||"):
            lv = _eval_expr_exact(expr.left, env)
            if lv is True:
                return True
            if lv is not False:
                return None
            rv = _eval_expr_exact(expr.right, env)
            return rv if isinstance(rv, bool) else None
        lv = _eval_expr_exact(expr.left, env)
        rv = _eval_expr_exact(expr.right, env)
        if lv is None or rv is None:
            return None
        if isinstance(lv, bool) or isinstance(rv, bool):
            if expr.op == "==":
                return lv == rv
            if expr.op == "!=":
                return lv != rv
            return None
        if expr.op in ("<", "<=", ">", ">=", "==", "!="):
            return _eval_cmp_op(expr.op, lv, rv)
        if expr.op in ("+", "+%"):
            return lv + rv
        if expr.op in ("-", "-%"):
            return lv - rv
        if expr.op in ("*", "*%"):
            return lv * rv
        if expr.op == "/" and rv != 0:
            return _trunc_div_int(lv, rv)
        if expr.op == "%" and rv != 0:
            return lv - _trunc_div_int(lv, rv) * rv
        if expr.op == "&":
            return lv & rv
        if expr.op == "|":
            return lv | rv
        if expr.op == "^":
            return lv ^ rv
        if expr.op == "<<" and 0 <= rv < 64:
            return lv << rv
        if expr.op == ">>" and 0 <= rv < 64:
            return lv >> rv
        return None
    if isinstance(expr, TernaryExpr):
        cv = _eval_expr_exact(expr.cond, env)
        if cv is True:
            return _eval_expr_exact(expr.then_expr, env)
        if cv is False:
            return _eval_expr_exact(expr.else_expr, env)
        return None
    if isinstance(expr, IfExpr) and expr.else_branch is not None:
        cv = _eval_expr_exact(expr.cond, env)
        if cv is True:
            if expr.then_block.tail_expr is not None:
                return _eval_expr_exact(expr.then_block.tail_expr, env)
            return None
        if cv is False:
            if isinstance(expr.else_branch, Block):
                if expr.else_branch.tail_expr is not None:
                    return _eval_expr_exact(expr.else_branch.tail_expr, env)
                return None
            return _eval_expr_exact(expr.else_branch, env)
        return None
    if isinstance(expr, CallExpr) and isinstance(expr.callee, IdentExpr):
        cname = expr.callee.name
        if cname == "abs" and len(expr.args) == 1:
            v = _eval_expr_exact(expr.args[0], env)
            return abs(v) if isinstance(v, int) and not isinstance(v, bool) else None
        if cname in ("min", "max") and len(expr.args) == 2:
            a = _eval_expr_exact(expr.args[0], env)
            b = _eval_expr_exact(expr.args[1], env)
            if isinstance(a, int) and not isinstance(a, bool) and isinstance(b, int) and not isinstance(b, bool):
                return min(a, b) if cname == "min" else max(a, b)
    return None


def _eval_cmp_op(op: str, a: int, b: int) -> bool:
    if op == "<":
        return a < b
    if op == "<=":
        return a <= b
    if op == ">":
        return a > b
    if op == ">=":
        return a >= b
    if op == "==":
        return a == b
    if op == "!=":
        return a != b
    return False


# ---------------------------------------------------------------------------
# Spec-Guided Candidate AST & Template Generator
# ---------------------------------------------------------------------------


_SYN_SPAN = SourceSpan("<synth>", 1, 1, 1, 1, 0, 0)


@dataclass(frozen=True)
class _CandExpr:
    """Candidate expression with its canonical ZC source text and symbolic AST."""

    code: str
    ast_node: Expr
    is_bitwise: bool = False


def _expr_mentions(expr: Expr, name: str) -> bool:
    if isinstance(expr, IdentExpr):
        return expr.name == name
    if isinstance(expr, UnaryExpr):
        return _expr_mentions(expr.operand, name)
    if isinstance(expr, BinExpr):
        return _expr_mentions(expr.left, name) or _expr_mentions(expr.right, name)
    if isinstance(expr, ChainedCmpExpr):
        return any(_expr_mentions(o, name) for o in expr.operands)
    if isinstance(expr, CastExpr):
        return _expr_mentions(expr.expr, name)
    if isinstance(expr, CallExpr):
        return _expr_mentions(expr.callee, name) or any(_expr_mentions(a, name) for a in expr.args)
    if isinstance(expr, TernaryExpr):
        return (
            _expr_mentions(expr.cond, name)
            or _expr_mentions(expr.then_expr, name)
            or _expr_mentions(expr.else_expr, name)
        )
    return False


def _expr_has_bitwise(expr: Expr) -> bool:
    if isinstance(expr, UnaryExpr):
        return expr.op == "~" or _expr_has_bitwise(expr.operand)
    if isinstance(expr, BinExpr):
        if expr.op in ("&", "|", "^", "<<", ">>"):
            return True
        return _expr_has_bitwise(expr.left) or _expr_has_bitwise(expr.right)
    if isinstance(expr, ChainedCmpExpr):
        return any(_expr_has_bitwise(o) for o in expr.operands)
    return False


def _fmt_zc_expr(expr: Expr) -> str:
    """Render a clean, idiomatic canonical ZC expression string (no redundant outer parens)."""
    if isinstance(expr, LitExpr):
        if expr.kind == "bool":
            return "true" if expr.value else "false"
        return str(expr.value)
    if isinstance(expr, IdentExpr):
        return expr.name
    if isinstance(expr, UnaryExpr):
        if isinstance(expr.operand, BinExpr):
            return f"{expr.op}({_fmt_zc_expr(expr.operand)})"
        return f"{expr.op}{_fmt_zc_expr(expr.operand)}"
    if isinstance(expr, BinExpr):
        l_s = _fmt_zc_expr(expr.left)
        r_s = _fmt_zc_expr(expr.right)
        if expr.op in ("*", "&", "|", "^", "<<", ">>"):
            if isinstance(expr.left, BinExpr) and expr.left.op in ("+", "-"):
                l_s = f"({l_s})"
            if isinstance(expr.right, BinExpr) and expr.right.op in ("+", "-"):
                r_s = f"({r_s})"
        if expr.op == "-" and isinstance(expr.right, BinExpr) and expr.right.op in ("+", "-"):
            r_s = f"({r_s})"
        return f"{l_s} {expr.op} {r_s}"
    if isinstance(expr, IfExpr) and expr.else_branch is not None:
        cond_s = _fmt_zc_expr(expr.cond)
        then_s = _fmt_zc_expr(expr.then_block.tail_expr) if expr.then_block.tail_expr is not None else "0"
        if isinstance(expr.else_branch, Block):
            else_s = _fmt_zc_expr(expr.else_branch.tail_expr) if expr.else_branch.tail_expr is not None else "0"
            return f"if {cond_s} {{ {then_s} }} else {{ {else_s} }}"
        return f"if {cond_s} {{ {then_s} }} else {_fmt_zc_expr(expr.else_branch)}"
    return format_expr_short(expr)


def _lit_int(v: int) -> LitExpr:
    return LitExpr(kind="int", value=v, suffix=None, span=_SYN_SPAN)


def _ident(name: str) -> IdentExpr:
    return IdentExpr(name=name, span=_SYN_SPAN)


def _bin(op: str, l: Expr, r: Expr) -> BinExpr:
    return BinExpr(op=op, left=l, right=r, span=_SYN_SPAN)


def _un(op: str, x: Expr) -> UnaryExpr:
    return UnaryExpr(op=op, operand=x, span=_SYN_SPAN)


def _make_if2(cond: Expr, then_e: Expr, else_e: Expr) -> IfExpr:
    return IfExpr(
        cond=cond,
        then_block=Block(stmts=(), tail_expr=then_e, span=_SYN_SPAN),
        else_branch=Block(stmts=(), tail_expr=else_e, span=_SYN_SPAN),
        span=_SYN_SPAN,
    )


def _make_if3(c1: Expr, e1: Expr, c2: Expr, e2: Expr, e3: Expr) -> IfExpr:
    inner = _make_if2(c2, e2, e3)
    return IfExpr(
        cond=c1,
        then_block=Block(stmts=(), tail_expr=e1, span=_SYN_SPAN),
        else_branch=inner,
        span=_SYN_SPAN,
    )


def _extract_spec_components(
    fdef: FnDef, allowed_vars: Set[str]
) -> Tuple[List[int], List[Expr], List[Expr]]:
    """Extract constants, candidate result values, and boolean guards from `requires`/`ensures`."""
    consts: List[int] = []
    seen_c: Set[int] = set()
    spec_vals: List[Expr] = []
    seen_v: Set[str] = set()
    spec_guards: List[Expr] = []
    seen_g: Set[str] = set()

    def _only_allowed_vars(e: Expr) -> bool:
        if isinstance(e, IdentExpr):
            return e.name in allowed_vars
        if isinstance(e, LitExpr):
            return e.kind in ("int", "byte", "bool")
        if isinstance(e, UnaryExpr):
            return _only_allowed_vars(e.operand)
        if isinstance(e, BinExpr):
            return _only_allowed_vars(e.left) and _only_allowed_vars(e.right)
        if isinstance(e, CastExpr):
            return _only_allowed_vars(e.expr)
        return False

    def _add_const(c: int) -> None:
        if c not in seen_c and len(consts) < 6:
            seen_c.add(c)
            consts.append(c)

    def _add_val(e: Expr) -> None:
        if not _only_allowed_vars(e):
            return
        key = _fmt_zc_expr(e)
        if key not in seen_v:
            seen_v.add(key)
            spec_vals.append(e)

    def _add_guard(e: Expr) -> None:
        if not _only_allowed_vars(e):
            return
        key = _fmt_zc_expr(e)
        if key not in seen_g:
            seen_g.add(key)
            spec_guards.append(e)

    def _walk(e: Expr) -> None:
        if isinstance(e, LitExpr) and e.kind == "int" and isinstance(e.value, int):
            _add_const(int(e.value))
            return
        if isinstance(e, ChainedCmpExpr):
            for op, l, r in zip(e.ops, e.operands, e.operands[1:]):
                _walk(BinExpr(op=op, left=l, right=r, span=e.span))
            return
        if isinstance(e, UnaryExpr):
            _walk(e.operand)
            return
        if isinstance(e, BinExpr):
            if e.op in ("and", "&&", "or", "||"):
                _walk(e.left)
                _walk(e.right)
                return
            if e.op in ("<", "<=", ">", ">=", "==", "!="):
                l_res = isinstance(e.left, IdentExpr) and e.left.name == "result"
                r_res = isinstance(e.right, IdentExpr) and e.right.name == "result"
                if e.op == "==" and l_res and not _expr_mentions(e.right, "result"):
                    _add_val(e.right)
                elif e.op == "==" and r_res and not _expr_mentions(e.left, "result"):
                    _add_val(e.left)
                elif not _expr_mentions(e, "result"):
                    _add_guard(e)
                _walk(e.left)
                _walk(e.right)
                return
            if e.op in ("+", "-", "*", "&", "|", "^") and not _expr_mentions(e, "result"):
                _add_val(e)
            _walk(e.left)
            _walk(e.right)

    for r in fdef.requires:
        _walk(r)
    for en in fdef.ensures:
        _walk(en)

    return consts, spec_vals, spec_guards


def _generate_candidates(
    fdef: FnDef,
    hole: HoleInfo,
    int_vars: List[str],
    *,
    is_unsigned: bool,
):
    """Generate ordered, deduplicated candidates across Tiers 1, 2a, 2b, and 3."""
    allowed = set(int_vars)
    spec_consts, spec_vals, spec_guards = _extract_spec_components(fdef, allowed)

    # --- Tier 1: Direct value atoms ---
    val_atoms: List[Expr] = []
    seen_val_codes: Set[str] = set()

    def _push_val(e: Expr) -> None:
        code = _fmt_zc_expr(e)
        if code not in seen_val_codes:
            seen_val_codes.add(code)
            val_atoms.append(e)

    # Priority 1: spec-extracted result values (e.g. `0`, `head + 1`, `a - b`, `b - a`)
    for sv in spec_vals:
        _push_val(sv)

    # Priority 2: constants `0`, `1` and variables
    _push_val(_lit_int(0))
    _push_val(_lit_int(1))
    for c in spec_consts:
        if c >= 0 or not is_unsigned:
            _push_val(_lit_int(c))
    for v in int_vars:
        _push_val(_ident(v))

    # Priority 3: simple unary/binary arithmetic on variables
    for v in int_vars:
        _push_val(_bin("+", _ident(v), _lit_int(1)))
        _push_val(_bin("-", _ident(v), _lit_int(1)))
        if not is_unsigned:
            _push_val(_un("-", _ident(v)))
    for i in range(len(int_vars)):
        for j in range(i + 1, len(int_vars)):
            u, w = int_vars[i], int_vars[j]
            _push_val(_bin("+", _ident(u), _ident(w)))
            _push_val(_bin("-", _ident(u), _ident(w)))
            _push_val(_bin("-", _ident(w), _ident(u)))

    # --- Guard predicates for piecewise conditionals ---
    guards: List[Expr] = []
    seen_guard_codes: Set[str] = set()

    def _push_guard(g: Expr) -> None:
        code = _fmt_zc_expr(g)
        if code not in seen_guard_codes:
            seen_guard_codes.add(code)
            guards.append(g)

    # Priority 1: spec-extracted guards (prefer `==`/`<`/`<=`/`>`/`>=` before `!=` for tighter Farkas branches)
    for sg in spec_guards:
        if not (isinstance(sg, BinExpr) and sg.op == "!="):
            _push_guard(sg)

    # Priority 2: wraparound / step guards `v + 1 == u`, `v + 1 < u`
    if len(int_vars) >= 2:
        for i in range(len(int_vars)):
            for j in range(len(int_vars)):
                if i == j:
                    continue
                u, w = int_vars[i], int_vars[j]
                _push_guard(_bin("==", _bin("+", _ident(u), _lit_int(1)), _ident(w)))
                _push_guard(_bin("<", _bin("+", _ident(u), _lit_int(1)), _ident(w)))

    for sg in spec_guards:
        if isinstance(sg, BinExpr) and sg.op == "!=":
            _push_guard(sg)

    # Priority 3: pairwise variable comparisons
    for i in range(len(int_vars)):
        for j in range(i + 1, len(int_vars)):
            u, w = int_vars[i], int_vars[j]
            for op in ("<", "<=", ">", ">=", "=="):
                _push_guard(_bin(op, _ident(u), _ident(w)))

    # Priority 4: comparisons with 0 (only meaningful for signed or equality)
    for v in int_vars:
        if not is_unsigned:
            _push_guard(_bin("<", _ident(v), _lit_int(0)))
            _push_guard(_bin(">=", _ident(v), _lit_int(0)))
        _push_guard(_bin("==", _ident(v), _lit_int(0)))

    seen_all: Set[str] = set()

    def _yield_unique(e: Expr, *, is_bitwise: bool = False):
        code = _fmt_zc_expr(e)
        if code not in seen_all:
            seen_all.add(code)
            return _CandExpr(code=code, ast_node=e, is_bitwise=is_bitwise)
        return None

    # Tier 1: Direct expressions
    for va in val_atoms:
        c = _yield_unique(va)
        if c is not None:
            yield c

    # Tier 2a: 2-way conditionals `if cond { e1 } else { e2 }`
    branch_vals = val_atoms[: min(len(val_atoms), 10)]
    branch_val_strs = [_fmt_zc_expr(e) for e in branch_vals]
    top_guards = guards[: min(len(guards), 12)]
    for g in top_guards:
        for i1, e1 in enumerate(branch_vals):
            c1 = branch_val_strs[i1]
            for i2, e2 in enumerate(branch_vals):
                if c1 == branch_val_strs[i2]:
                    continue
                c = _yield_unique(_make_if2(g, e1, e2))
                if c is not None:
                    yield c

    # Tier 2b: 3-way conditionals `if c1 { e1 } else if c2 { e2 } else { e3 }`
    if len(int_vars) >= 3 or len(spec_guards) >= 2:
        g3_pool: List[Expr] = []
        seen_g3: Set[str] = set()
        if len(int_vars) >= 3:
            v0, v1, v2 = int_vars[0], int_vars[1], int_vars[2]
            for g in (
                _bin("<", _ident(v0), _ident(v1)),
                _bin(">", _ident(v0), _ident(v2)),
                _bin("<=", _ident(v0), _ident(v1)),
                _bin(">=", _ident(v0), _ident(v2)),
            ):
                k = _fmt_zc_expr(g)
                if k not in seen_g3:
                    seen_g3.add(k)
                    g3_pool.append(g)
        for g in spec_guards:
            if isinstance(g, BinExpr) and g.op == "!=":
                continue
            k = _fmt_zc_expr(g)
            if k not in seen_g3:
                seen_g3.add(k)
                g3_pool.append(g)
        g3_pool = g3_pool[:6]
        v3_pool: List[Expr] = []
        seen_v3: Set[str] = set()
        for e in (list(spec_vals) + [_ident(v) for v in int_vars] + [_lit_int(0)]):
            k = _fmt_zc_expr(e)
            if k not in seen_v3:
                seen_v3.add(k)
                v3_pool.append(e)
        v3_pool = v3_pool[:5]
        v3_strs = [_fmt_zc_expr(e) for e in v3_pool]

        for i_g, g1 in enumerate(g3_pool):
            for j_g, g2 in enumerate(g3_pool):
                if i_g == j_g:
                    continue
                for i1, e1 in enumerate(v3_pool):
                    s1 = v3_strs[i1]
                    for i2, e2 in enumerate(v3_pool):
                        s2 = v3_strs[i2]
                        if s2 == s1:
                            continue
                        for i3, e3 in enumerate(v3_pool):
                            s3 = v3_strs[i3]
                            if s3 == s1 or s3 == s2:
                                continue
                            c = _yield_unique(_make_if3(g1, e1, g2, e2, e3))
                            if c is not None:
                                yield c

    # Tier 3: Bitwise / power-of-2 templates
    wants_bitwise = any(_expr_has_bitwise(e) for e in fdef.ensures) or (
        hole.name is not None
        and any(k in hole.name.lower() for k in ("pow2", "mask", "align", "bit", "wrap"))
    )
    if wants_bitwise and len(int_vars) >= 2:
        x_v, m_v = _ident(int_vars[0]), _ident(int_vars[1])
        m_minus_1 = _bin("-", m_v, _lit_int(1))
        for bw_e in (
            _bin("&", x_v, m_minus_1),
            _bin("&", _bin("+", x_v, _lit_int(1)), m_minus_1),
            _bin("&", _bin("+", x_v, m_minus_1), _un("~", m_minus_1)),
        ):
            c = _yield_unique(bw_e, is_bitwise=True)
            if c is not None:
                yield c


# ---------------------------------------------------------------------------
# Fast Symbolic Farkas Verifier & Realizability Pre-Check for CEGIS
# ---------------------------------------------------------------------------


def _build_fn_base_states(
    fdef: FnDef, hole: HoleInfo
) -> Tuple[List[List[_Ineq]], Dict[str, _Aff]]:
    """Build linear premise DNF and initial affine env for `fdef` up to `hole`."""
    env: Dict[str, _Aff] = {}
    base: List[_Ineq] = []
    for name, ty, _ in hole.in_scope:
        if is_int_type(ty):
            env[name] = _Aff.var(name)
            if is_unsigned_int_type(ty):
                base.append(_Ineq.ge(_Aff.var(name), _Aff.zero()))

    # Collect simple straight-line `LetStmt` affine bindings in `fdef.body` prior to hole
    for st in fdef.body.stmts:
        if st.span.start_offset >= hole.span.start_offset:
            break
        if isinstance(st, LetStmt) and isinstance(st.bind, IdentBind) and st.init is not None:
            aff = _linearize_arith(st.init, env)
            if aff is not None:
                env[st.bind.name] = aff

    states: List[List[_Ineq]] = [base]

    def _add_pred(pred: Expr, positive: bool) -> None:
        nonlocal states
        dnf = _linearize_bool_dnf(pred, env, negated=not positive)
        if dnf is None or not dnf:
            return
        nxt: List[List[_Ineq]] = []
        for s in states:
            for c in dnf:
                nxt.append(s + c)
                if len(nxt) >= MAX_DNF_BRANCHES:
                    break
            if len(nxt) >= MAX_DNF_BRANCHES:
                break
        if nxt:
            states = nxt

    for req_e in fdef.requires:
        _add_pred(req_e, True)
    for inv_e in hole.invariants:
        _add_pred(inv_e, True)
    for g_e, is_pos in hole.path_guards:
        _add_pred(g_e, is_pos)

    return states, env


def _expand_cand_branches(
    expr: Expr, env: Mapping[str, _Aff]
) -> Optional[List[Tuple[List[_Ineq], _Aff]]]:
    """Expand a candidate expression (affine or nested `if`/`else`) into linear branches."""
    if isinstance(expr, IfExpr) and expr.else_branch is not None:
        t_dnf = _linearize_bool_dnf(expr.cond, env, negated=False)
        f_dnf = _linearize_bool_dnf(expr.cond, env, negated=True)
        if t_dnf is None or f_dnf is None or expr.then_block.tail_expr is None:
            return None
        t_br = _expand_cand_branches(expr.then_block.tail_expr, env)
        if isinstance(expr.else_branch, Block):
            if expr.else_branch.tail_expr is None:
                return None
            f_br = _expand_cand_branches(expr.else_branch.tail_expr, env)
        else:
            f_br = _expand_cand_branches(expr.else_branch, env)
        if t_br is None or f_br is None:
            return None
        out: List[Tuple[List[_Ineq], _Aff]] = []
        for tg in t_dnf:
            for lg, la in t_br:
                out.append((tg + lg, la))
        for fg in f_dnf:
            for rg, ra in f_br:
                out.append((fg + rg, ra))
        return out if len(out) <= MAX_DNF_BRANCHES * 2 else None

    aff = _linearize_arith(expr, env)
    if aff is None:
        return None
    return [([], aff)]


def _check_spec_realizable(
    req_states: Sequence[List[_Ineq]],
    ensures: Sequence[Expr],
    env: Mapping[str, _Aff],
) -> Tuple[bool, str]:
    """Exact Farkas realizability check: returns `(False, reason)` if spec is provably UNSAT."""
    if not ensures:
        return True, ""

    # First check if ANY premise branch is feasible
    feasible_reqs: List[List[_Ineq]] = []
    for r_sys in req_states:
        st, _, _, _ = _prove_system_infeasible_with_cg(r_sys)
        if st != "UNSAT":
            feasible_reqs.append(r_sys)
    if not feasible_reqs:
        return True, ""  # Vacuous requires -> any type-valid expression satisfies it

    # Check if `requires ∧ ensures_1 ∧ ... ∧ ensures_k` is UNSAT for all branches!
    check_env = dict(env)
    check_env["result"] = _Aff.var("result")

    # Build joint positive DNF of all linearizable ensures clauses
    joint_systems: List[List[_Ineq]] = [list(rs) for rs in feasible_reqs]
    any_linear = False
    for ens_e in ensures:
        pos_dnf = _linearize_bool_dnf(ens_e, check_env, negated=False)
        if pos_dnf is None:
            continue
        any_linear = True
        if not pos_dnf:
            return False, "postcondition is identically false"
        nxt: List[List[_Ineq]] = []
        for js in joint_systems:
            for c in pos_dnf:
                nxt.append(js + c)
                if len(nxt) > MAX_DNF_BRANCHES * 2:
                    return True, ""  # Too many disjuncts to refute cheaply; proceed to CEGIS
        joint_systems = nxt

    if not any_linear:
        return True, ""

    # If EVERY disjunct of `requires ∧ ensures` is Farkas-UNSAT, no solution can exist!
    for js in joint_systems:
        st, _, _, _ = _prove_system_infeasible_with_cg(js)
        if st != "UNSAT":
            return True, ""
    return False, "Farkas proved `requires ∧ ensures` has no integer solution for `result`"


def _verify_candidate_fast(
    fdef: FnDef,
    cand: _CandExpr,
    req_states: Sequence[List[_Ineq]],
    env: Mapping[str, _Aff],
) -> Tuple[str, Optional[Dict[str, int]], int]:
    """Fast exact Farkas check of `cand` against all `fdef.ensures`.

    Returns `(status, primal_cex_or_None, cert_count)`.
    """
    branches = _expand_cand_branches(cand.ast_node, env)
    if branches is None:
        return TIER_RUNTIME, None, 0

    total_certs = 0
    any_runtime = False
    for ens_e in fdef.ensures:
        ob_txt = format_expr_short(ens_e)
        for r_sys in req_states:
            for b_guard, res_aff in branches:
                check_env = dict(env)
                res_v = _Aff.var("result")
                check_env["result"] = res_v
                premises = list(r_sys) + list(b_guard) + [
                    _Ineq.le(res_v, res_aff),
                    _Ineq.ge(res_v, res_aff),
                ]
                st_code, certs, cex, _n_cg, _reason = _prove_implication(
                    premises,
                    ens_e,
                    check_env,
                    kind="contract_ensures",
                    fn_name=fdef.name,
                    obligation_text=ob_txt,
                )
                if st_code == TIER_VIOLATED:
                    return TIER_VIOLATED, cex, 0
                if st_code == TIER_RUNTIME:
                    any_runtime = True
                else:
                    total_certs += len(certs)

    if any_runtime:
        return TIER_RUNTIME, None, total_certs
    return TIER_PROVED, None, total_certs


def _confirm_solution_end_to_end(
    source: str,
    filename: str,
    fdef_name: str,
    edit: TextEdit,
) -> Tuple[bool, int]:
    """Confirm a candidate edit via full `parse_source -> TypeChecker -> _ContractVerifier` on `fdef_name`."""
    patched = apply_text_edits(source, [edit], filename=filename)
    try:
        prog = parse_source(patched, filename=filename)
    except ZcError:
        return False, 0

    checker = TypeChecker(prog)
    try:
        tc = checker.check()
    except ZcError as err:
        # Allow E2090 holes ONLY in OTHER functions (multi-hole files!)
        for d in err.diagnostics:
            if d.code != "E2090":
                return False, 0
            if d.facts.get("enclosing_fn") == fdef_name:
                return False, 0
        # Build partial TypedProgram-compatible result via checker attributes
        from zclang.typesys import TypeCheckResult, TypedProgram

        typed = TypedProgram(
            program=prog,
            enums=checker.enums,
            structs=checker.structs,
            extern_fns=checker.extern_fns,
            fns=checker.fns,
            expr_types=checker.expr_types,
            pat_types=checker.pat_types,
            bind_types=checker.bind_types,
            varpat_ctors=checker.varpat_ctors,
            ident_ctors=checker.ident_ctors,
            call_targets=checker.call_targets,
            opaques=checker.opaques,
            consts=checker.consts,
            cond_opt_unwraps=checker.cond_opt_unwraps,
            sizeof_types=checker.sizeof_types,
            flags=checker.flags,
            flags_member_refs=checker.flags_member_refs,
            array_init_plans=checker.array_init_plans,
            block_yield_targets=checker.block_yield_targets,
            block_has_yields=checker.block_has_yields,
            wire_structs=checker.wire_structs,
            gpu_loops=checker.gpu_loops,
            tables=checker.tables,
            incremental_views=checker.incremental_views,
            phases=checker.phases,
            for_each_info=checker.for_each_info,
            run_phases_calls=checker.run_phases_calls,
            table_apply_calls=checker.table_apply_calls,
            table_move_state_calls=checker.table_move_state_calls,
        )
        tc = TypeCheckResult(typed_program=typed, warnings=tuple(checker.warnings))

    # Run Wall 4 ContractVerifier specifically on `fdef_name`
    verifier = _ContractVerifier(prog, tc, strict=True)
    target_fn = verifier.fn_defs.get(fdef_name)
    if target_fn is None:
        return False, 0
    verifier._verify_fn(target_fn)
    if verifier.errors.has_errors():
        return False, 0
    for rec in verifier.records:
        if rec.fn_name == fdef_name and rec.status != TIER_PROVED:
            return False, 0
    return True, len(verifier.certificates)


# ---------------------------------------------------------------------------
# Public API 2: Exact Farkas CEGIS `synthesize_hole` & `synthesize_source`
# ---------------------------------------------------------------------------


def synthesize_hole(
    source: str,
    filename: str,
    hole_info: Union[HoleInfo, InspectedHole],
) -> SynthesizedSolution:
    """Synthesize and formally prove a replacement expression for `hole_info` via Exact Farkas CEGIS."""
    t0_ns = time.perf_counter_ns()
    raw = hole_info.raw_info if isinstance(hole_info, InspectedHole) else hole_info
    hole_loc = raw.span.format_loc()
    fdef = raw.enclosing_fn_node

    if fdef is None:
        return SynthesizedSolution(
            code="",
            verified=False,
            proof_kind="SYNTH_UNSATISFIABLE",
            cegis_iters=0,
            counterexamples_pruned=0,
            elapsed_ms=_elapsed_ms_since(t0_ns),
            edit=None,
            hole_loc=hole_loc,
            enclosing_fn=raw.enclosing_fn,
            hole_name=raw.name,
            error_code="E2091",
            reason="hole is not inside a function definition",
        )

    exp_ty = raw.expected_type
    if exp_ty is None or not is_int_type(exp_ty):
        # Non-integer trivial fallback if bool/enum without contracts
        if exp_ty == BOOL_TY and not fdef.ensures:
            ed = TextEdit.from_span(raw.span, "false")
            return SynthesizedSolution(
                code="false",
                verified=True,
                proof_kind="PROVED_FARKAS",
                cegis_iters=1,
                counterexamples_pruned=0,
                elapsed_ms=_elapsed_ms_since(t0_ns),
                edit=ed,
                hole_loc=hole_loc,
                enclosing_fn=fdef.name,
                hole_name=raw.name,
            )
        return SynthesizedSolution(
            code="",
            verified=False,
            proof_kind="SYNTH_UNSATISFIABLE",
            cegis_iters=0,
            counterexamples_pruned=0,
            elapsed_ms=_elapsed_ms_since(t0_ns),
            edit=None,
            hole_loc=hole_loc,
            enclosing_fn=fdef.name,
            hole_name=raw.name,
            error_code="E2091",
            reason=f"synthesis requires an integer target type, found `{exp_ty.pretty() if exp_ty else '<unknown>'}`",
        )

    # Order integer variables: function parameters first, then other in-scope integer locals
    param_names = [p.name for p in fdef.params]
    scope_int_map: Dict[str, Type] = {n: t for n, t, _ in raw.in_scope if is_int_type(t)}
    int_vars: List[str] = [p for p in param_names if p in scope_int_map]
    for n in scope_int_map:
        if n not in int_vars:
            int_vars.append(n)

    req_states, base_env = _build_fn_base_states(fdef, raw)

    # Stage 0: Exact Farkas realizability check (detects impossible specs in <1ms!)
    realizable, unreal_reason = _check_spec_realizable(req_states, fdef.ensures, base_env)
    if not realizable:
        return SynthesizedSolution(
            code="",
            verified=False,
            proof_kind="UNSAT_FARKAS",
            cegis_iters=1,
            counterexamples_pruned=0,
            elapsed_ms=_elapsed_ms_since(t0_ns),
            edit=None,
            hole_loc=hole_loc,
            enclosing_fn=fdef.name,
            hole_name=raw.name,
            error_code="E2091",
            reason=unreal_reason,
        )

    is_unsigned = is_unsigned_int_type(exp_ty)
    # Stage 0.5: Manthan2-style Unate + FindUniqueDef pre-extraction before CEGIS search
    m2_extract = manthan2_pre_extract(fdef, set(int_vars), is_unsigned=is_unsigned)
    base_candidates = _generate_candidates(fdef, raw, int_vars, is_unsigned=is_unsigned)
    if m2_extract.candidates:
        seen_codes: Set[str] = set()
        merged_cands: List[_CandExpr] = []
        for c in list(m2_extract.candidates) + list(base_candidates):
            if c.code not in seen_codes:
                seen_codes.add(c.code)
                merged_cands.append(c)
        candidates = merged_cands
    else:
        candidates = base_candidates

    # Stage 1: Exact Farkas CEGIS Loop
    # Counterexamples are exact primal integer input valuations x* from Bland Simplex.
    counterexamples: List[Dict[str, int]] = []
    seen_cex_keys: Set[Tuple[Tuple[str, int], ...]] = set()
    cegis_iters = 0
    pruned = 0
    best_bitwise_cand: Optional[_CandExpr] = None

    def _passes_all_cex(cand_ast: Expr) -> bool:
        for pt in counterexamples:
            val = _eval_expr_exact(cand_ast, pt)
            if val is None or isinstance(val, bool):
                return False
            if is_unsigned and val < 0:
                return False
            eval_env = dict(pt)
            eval_env["result"] = val
            for ens_e in fdef.ensures:
                ok = _eval_expr_exact(ens_e, eval_env)
                if ok is False:
                    return False
        return True

    def _record_cex(cex: Optional[Dict[str, int]]) -> None:
        if not cex:
            return
        pt = {k: int(v) for k, v in cex.items() if k != "result" and not k.startswith("_")}
        # Ensure all base_env vars are populated so concrete eval never hits missing var
        for v in int_vars:
            if v not in pt:
                pt[v] = 0
        # Also evaluate any local `LetStmt` affine bindings at `pt`
        for k, aff in base_env.items():
            if k not in pt:
                pt[k] = aff.const + sum(c * pt.get(vn, 0) for vn, c in aff.coeffs)
        key = tuple(sorted(pt.items()))
        if key not in seen_cex_keys:
            seen_cex_keys.add(key)
            counterexamples.append(pt)

    for cand in candidates:
        # O(1) fast filter against accumulated Bland Simplex primal counterexamples
        if counterexamples and not _passes_all_cex(cand.ast_node):
            pruned += 1
            continue

        if cand.is_bitwise:
            # Test bitwise candidate against small concrete power-of-2 test vectors
            if best_bitwise_cand is None and _passes_concrete_bitwise_vectors(fdef, cand.ast_node, int_vars, is_unsigned):
                best_bitwise_cand = cand
            continue

        cegis_iters += 1
        if not fdef.ensures:
            ed = TextEdit.from_span(raw.span, cand.code)
            ok_e2e, n_certs = _confirm_solution_end_to_end(source, filename, fdef.name, ed)
            if ok_e2e:
                return SynthesizedSolution(
                    code=cand.code,
                    verified=True,
                    proof_kind="PROVED_FARKAS",
                    cegis_iters=cegis_iters,
                    counterexamples_pruned=pruned,
                    elapsed_ms=_elapsed_ms_since(t0_ns),
                    edit=ed,
                    hole_loc=hole_loc,
                    enclosing_fn=fdef.name,
                    hole_name=raw.name,
                    certificates_count=n_certs,
                )
            continue

        status, cex, _n_certs_fast = _verify_candidate_fast(fdef, cand, req_states, base_env)
        if status == TIER_VIOLATED:
            _record_cex(cex)
            continue
        if status == TIER_PROVED:
            ed = TextEdit.from_span(raw.span, cand.code)
            ok_e2e, n_certs = _confirm_solution_end_to_end(source, filename, fdef.name, ed)
            if ok_e2e:
                return SynthesizedSolution(
                    code=cand.code,
                    verified=True,
                    proof_kind="PROVED_FARKAS",
                    cegis_iters=cegis_iters,
                    counterexamples_pruned=pruned,
                    elapsed_ms=_elapsed_ms_since(t0_ns),
                    edit=ed,
                    hole_loc=hole_loc,
                    enclosing_fn=fdef.name,
                    hole_name=raw.name,
                    certificates_count=n_certs,
                )

    # Honest fallback for non-linear bitwise template (never claims PROVED_FARKAS!)
    if best_bitwise_cand is not None:
        ed = TextEdit.from_span(raw.span, best_bitwise_cand.code)
        return SynthesizedSolution(
            code=best_bitwise_cand.code,
            verified=False,
            proof_kind="CONCRETE_CHECKED",
            cegis_iters=cegis_iters,
            counterexamples_pruned=pruned,
            elapsed_ms=_elapsed_ms_since(t0_ns),
            edit=ed,
            hole_loc=hole_loc,
            enclosing_fn=fdef.name,
            hole_name=raw.name,
            reason="bitwise non-linear template passed concrete checks (outside linear Farkas fragment)",
        )

    return SynthesizedSolution(
        code="",
        verified=False,
        proof_kind="SYNTH_UNSATISFIABLE",
        cegis_iters=cegis_iters,
        counterexamples_pruned=pruned,
        elapsed_ms=_elapsed_ms_since(t0_ns),
        edit=None,
        hole_loc=hole_loc,
        enclosing_fn=fdef.name,
        hole_name=raw.name,
        error_code="E2091",
        reason="no candidate expression in the synthesis grammar satisfies all `ensures(...)` obligations",
    )


def _passes_concrete_bitwise_vectors(
    fdef: FnDef,
    cand_ast: Expr,
    int_vars: Sequence[str],
    is_unsigned: bool,
) -> bool:
    """Check a bitwise candidate on power-of-2 concrete test points (exact int only)."""
    if len(int_vars) < 2:
        return False
    tested = 0
    for x_val in (0, 1, 2, 3, 7, 8, 15, 16, 31):
        for p2 in (1, 2, 4, 8, 16, 64):
            pt: Dict[str, int] = {int_vars[0]: x_val, int_vars[1]: p2}
            for extra in int_vars[2:]:
                pt[extra] = 0
            # Check requires
            req_ok = True
            for r in fdef.requires:
                rv = _eval_expr_exact(r, pt)
                if rv is not True:
                    req_ok = False
                    break
            if not req_ok:
                continue
            val = _eval_expr_exact(cand_ast, pt)
            if val is None or isinstance(val, bool):
                return False
            if is_unsigned and val < 0:
                return False
            pt["result"] = val
            for en in fdef.ensures:
                ev = _eval_expr_exact(en, pt)
                if ev is False:
                    return False
            tested += 1
    return tested > 0


def synthesize_source(
    source: str,
    filename: str = "<input>",
    *,
    only_synth_holes: bool = False,
) -> Tuple[List[SynthesizedSolution], List[Diagnostic], str, int]:
    """Synthesize all targeted holes in `source`.

    Returns `(solutions, diagnostics, patched_source, elapsed_ms)`.
    """
    t0_ns = time.perf_counter_ns()
    report = inspect_holes(source, filename=filename)
    solutions: List[SynthesizedSolution] = []
    diags: List[Diagnostic] = []
    verified_edits: List[TextEdit] = []

    for ih in report.holes:
        if only_synth_holes and not ih.is_synth:
            continue
        sol = synthesize_hole(source, filename, ih)
        solutions.append(sol)
        if sol.verified and sol.edit is not None:
            verified_edits.append(sol.edit)
        elif sol.error_code == "E2091":
            diags.append(
                Diagnostic(
                    code="E2091",
                    severity="error",
                    message=(
                        f"synthesis failed for hole in `{sol.enclosing_fn}`: {sol.reason}"
                    ),
                    span=ih.span,
                    hint="check contradictory `requires(...)`/`ensures(...)` clauses or inspect with `zc holes`",
                    kind="synth_unsatisfiable",
                    facts={
                        "enclosing_fn": sol.enclosing_fn,
                        "proof_kind": sol.proof_kind,
                        "cegis_iters": sol.cegis_iters,
                        "counterexamples_pruned": sol.counterexamples_pruned,
                    },
                )
            )

    patched = source
    if verified_edits:
        patched = apply_text_edits(source, verified_edits, filename=filename)

    return solutions, diags, patched, _elapsed_ms_since(t0_ns)


# ---------------------------------------------------------------------------
# Public API 3: Single-Call Sub-50ms Coding-Agent Oracle (`zc agent-loop`)
# ---------------------------------------------------------------------------


def _diag_list_to_ai_dicts(
    diagnostics: Sequence[Diagnostic],
    *,
    source: str,
) -> List[Dict[str, Any]]:
    if not diagnostics:
        return []
    raw = format_diagnostics_ai(diagnostics, source=source)
    parsed = json.loads(raw)
    return list(parsed.get("diagnostics", []))


def _build_diag_explain(diagnostics: Sequence[Diagnostic]) -> Dict[str, Dict[str, Any]]:
    """Collect structured `diag_explain` entries for active diagnostic error/warning codes."""
    out: Dict[str, Dict[str, Any]] = {}
    for d in diagnostics:
        if d.code in out:
            continue
        exp = get_explanation(d.code)
        if exp is not None:
            out[d.code] = exp.to_dict()
    return out


def run_agent_loop(
    source: str,
    filename: str = "<input>",
    *,
    strict_contracts: bool = False,
    ram_budget: Optional[int] = None,
) -> Dict[str, Any]:
    """Single-call sub-50ms oracle combining diagnostics, holes, synthesized fixes, contracts, AARA, fusion, RAM budget, and diag_explain."""
    t0_ns = time.perf_counter_ns()
    empty_contracts: Dict[str, Any] = {
        "total_obligations": 0,
        "proved_count": 0,
        "runtime_checked_count": 0,
        "certificate_count": 0,
        "obligations": [],
    }
    empty_aara: Dict[str, Any] = {
        "status": "skipped",
        "function_count": 0,
        "max_hwm_bytes": 0,
        "all_dual_verified": False,
        "functions": {},
    }
    empty_fusion: Dict[str, Any] = {
        "fused_group_count": 0,
        "elided_temp_count": 0,
        "contracted_temps": [],
    }

    # 1. Parse
    try:
        prog = parse_source(source, filename=filename)
    except ZcError as err:
        return {
            "status": "error",
            "file": filename,
            "exit_code": err.exit_code,
            "diagnostics": _diag_list_to_ai_dicts(err.diagnostics, source=source),
            "holes": [],
            "synthesized_fixes": [],
            "contracts": empty_contracts,
            "aara": empty_aara,
            "fusion": empty_fusion,
            "ram_budget": None,
            "diag_explain": _build_diag_explain(err.diagnostics),
            "proof_cert_ready": False,
            "elapsed_ms": _elapsed_ms_since(t0_ns),
        }

    # 2. Typecheck + hole collection in 1 pass
    raw_holes, tc_diags, tc = inspect_program_holes(prog)
    inspected_holes: List[InspectedHole] = []
    for idx, h in enumerate(raw_holes):
        bounds_map = _compute_exact_farkas_bounds(h)
        scoped_reports = tuple(
            ScopedBindingReport(
                name=name,
                type_name=ty.pretty(),
                is_mut=is_mut,
                bounds=bounds_map.get(name),
            )
            for name, ty, is_mut in h.in_scope
        )
        inspected_holes.append(
            InspectedHole(
                index=idx,
                name=h.name,
                is_synth=h.is_synth,
                expected_type=h.expected_type.pretty() if h.expected_type is not None else "<unknown>",
                enclosing_fn=h.enclosing_fn,
                loc=h.span.format_loc(),
                src=_extract_src_line(source, h.span),
                span=h.span,
                in_scope=scoped_reports,
                obligations=tuple(format_expr_short(e) for e in h.ensures),
                candidates=_rank_hole_candidates(h, prog),
                raw_info=h,
            )
        )

    # 3. If holes exist, synthesize fixes for synth() or contracted holes
    all_diags: List[Diagnostic] = list(tc_diags)
    synth_fixes: List[SynthesizedSolution] = []
    if inspected_holes:
        for ih in inspected_holes:
            if ih.is_synth or ih.obligations:
                sol = synthesize_hole(source, filename, ih)
                synth_fixes.append(sol)
                if sol.error_code == "E2091":
                    all_diags.append(
                        Diagnostic(
                            code="E2091",
                            severity="error",
                            message=f"synthesis failed for hole in `{sol.enclosing_fn}`: {sol.reason}",
                            span=ih.span,
                            hint="resolve contradictory contracts or inspect `zc holes`",
                            kind="synth_unsatisfiable",
                            facts={
                                "enclosing_fn": sol.enclosing_fn,
                                "proof_kind": sol.proof_kind,
                                "cegis_iters": sol.cegis_iters,
                                "counterexamples_pruned": sol.counterexamples_pruned,
                            },
                        )
                    )
        non_hole_errors = [d for d in all_diags if d.is_error() and d.code != "E2090"]
        status = "error" if non_hole_errors else "holes"
        return {
            "status": status,
            "file": filename,
            "exit_code": exit_code_for_diagnostics(all_diags),
            "diagnostics": _diag_list_to_ai_dicts(all_diags, source=source),
            "holes": [h.to_dict() for h in inspected_holes],
            "synthesized_fixes": [s.to_dict() for s in synth_fixes],
            "contracts": empty_contracts,
            "aara": empty_aara,
            "fusion": empty_fusion,
            "ram_budget": None,
            "diag_explain": _build_diag_explain(all_diags),
            "proof_cert_ready": False,
            "elapsed_ms": _elapsed_ms_since(t0_ns),
        }

    # 4. No holes -> if typecheck failed, return diagnostics
    if tc is None:
        return {
            "status": "error",
            "file": filename,
            "exit_code": exit_code_for_diagnostics(all_diags),
            "diagnostics": _diag_list_to_ai_dicts(all_diags, source=source),
            "holes": [],
            "synthesized_fixes": [],
            "contracts": empty_contracts,
            "aara": empty_aara,
            "fusion": empty_fusion,
            "ram_budget": None,
            "diag_explain": _build_diag_explain(all_diags),
            "proof_cert_ready": False,
            "elapsed_ms": _elapsed_ms_since(t0_ns),
        }

    # 5. Full static verification passes (QTT/Regions -> Loop Fusion -> Storage -> Contracts -> AARA -> RAM Budget)
    contracts_summary = empty_contracts
    aara_summary = empty_aara
    fusion_summary = empty_fusion
    ram_budget_summary: Optional[Dict[str, Any]] = None
    try:
        qr = analyze_qtt_regions(prog, tc)
        all_diags.extend(qr.warnings)
        fusion_rep = analyze_loop_fusion(prog, tc, qr)
        fusion_summary = {
            "fused_group_count": len(fusion_rep.groups),
            "elided_temp_count": len(fusion_rep.elided_let_ids),
            "contracted_temps": [
                ct.var_name for g in fusion_rep.groups for ct in g.contracted_temps
            ],
        }
        elided_lets: Optional[Set[int]] = (
            fusion_rep.elided_let_ids if fusion_rep.elided_let_ids else None
        )
        sc = analyze_storage_coloring(prog, tc, qr, elided_let_ids=elided_lets)
        all_diags.extend(sc.warnings)
        contract_rep = verify_contracts(prog, tc, strict=strict_contracts)
        all_diags.extend(contract_rep.warnings)
        contracts_summary = contract_rep.to_dict()
        aara = verify_aara_bounds(prog, tc, qr, elided_let_ids=elided_lets)
        aara_summary = {
            "status": "ok",
            "function_count": len(aara.functions),
            "max_hwm_bytes": max(
                (c.hwm_bytes_const for c in aara.functions.values()), default=0
            ),
            "all_dual_verified": all(c.dual_verified for c in aara.functions.values()),
            "functions": {
                fn_name: {
                    "hwm_bytes_const": c.hwm_bytes_const,
                    "hwm_expr_desc": c.hwm_expr_desc,
                    "lp_status": c.lp_status,
                    "dual_verified": c.dual_verified,
                }
                for fn_name, c in aara.functions.items()
            },
        }
        if ram_budget is not None or extract_program_ram_budgets(prog):
            phase_rep = analyze_phase_schedules(prog, tc) if tc.phases else None
            ram_rep = analyze_program_mem_budget(
                prog,
                tc,
                sc,
                aara,
                phase_rep=phase_rep,
                fusion_rep=fusion_rep,
                ram_budget_override=ram_budget,
                enforce=False,
            )
            ram_budget_summary = ram_rep.to_dict()
            all_diags.extend(ram_rep.diagnostics)
    except ZcError as err:
        all_diags.extend(err.diagnostics)
        err_aara = (
            {
                "status": "error",
                "function_count": 0,
                "max_hwm_bytes": 0,
                "all_dual_verified": False,
                "functions": {},
            }
            if any(d.code.startswith("E50") for d in err.diagnostics)
            else aara_summary
        )
        return {
            "status": "error",
            "file": filename,
            "exit_code": err.exit_code,
            "diagnostics": _diag_list_to_ai_dicts(all_diags, source=source),
            "holes": [],
            "synthesized_fixes": [],
            "contracts": contracts_summary,
            "aara": err_aara,
            "fusion": fusion_summary,
            "ram_budget": ram_budget_summary,
            "diag_explain": _build_diag_explain(all_diags),
            "proof_cert_ready": False,
            "elapsed_ms": _elapsed_ms_since(t0_ns),
        }

    has_err = any(d.is_error() for d in all_diags)
    final_rc = EXIT_AARA if has_err else EXIT_OK
    proof_ready = (
        contracts_summary["runtime_checked_count"] == 0
        and not has_err
    )
    return {
        "status": "error" if has_err else "ok",
        "file": filename,
        "exit_code": final_rc,
        "diagnostics": _diag_list_to_ai_dicts(all_diags, source=source),
        "holes": [],
        "synthesized_fixes": [],
        "contracts": contracts_summary,
        "aara": aara_summary,
        "fusion": fusion_summary,
        "ram_budget": ram_budget_summary,
        "diag_explain": _build_diag_explain(all_diags),
        "proof_cert_ready": proof_ready,
        "elapsed_ms": _elapsed_ms_since(t0_ns),
    }


# ---------------------------------------------------------------------------
# Bitwuzla-Style >=33-Bit Abstraction-Refinement & Ternary Constant Propagation
# ---------------------------------------------------------------------------

MASK64 = (1 << 64) - 1


@dataclass(frozen=True)
class TernaryWord64:
    """Bitwuzla-style 64-bit ternary abstract domain (known-0 / known-1 / unknown masks).

    Invariant: `(zeros & ones) == 0`, and both masks lie in `[0, 2^64 - 1]`.
    A concrete 64-bit unsigned value `x` belongs to this abstract word iff
    `(x & zeros) == 0` and `(x & ones) == ones`.
    """

    zeros: int
    ones: int

    def __post_init__(self) -> None:
        z = int(self.zeros) & MASK64
        o = int(self.ones) & MASK64
        if (z & o) != 0:
            raise ValueError(
                f"inconsistent TernaryWord64: zeros & ones != 0 (0x{z & o:x})"
            )
        object.__setattr__(self, "zeros", z)
        object.__setattr__(self, "ones", o)

    @classmethod
    def const(cls, val: int) -> TernaryWord64:
        v = int(val) & MASK64
        return cls(zeros=(~v) & MASK64, ones=v)

    @classmethod
    def unknown(cls) -> TernaryWord64:
        return cls(zeros=0, ones=0)

    @classmethod
    def from_range(cls, lo: int, hi: int) -> TernaryWord64:
        """Build tightest sound ternary prefix abstraction covering unsigned `[lo, hi]`."""
        lo_u = int(lo) & MASK64
        hi_u = int(hi) & MASK64
        if lo_u > hi_u:
            raise ValueError(f"from_range requires lo <= hi, got {lo_u} > {hi_u}")
        diff = lo_u ^ hi_u
        if diff == 0:
            return cls.const(lo_u)
        vary_mask = (1 << diff.bit_length()) - 1
        known_mask = MASK64 ^ vary_mask
        return cls(zeros=(~lo_u) & known_mask, ones=lo_u & known_mask)

    @property
    def unknown_mask(self) -> int:
        return MASK64 ^ (self.zeros | self.ones)

    @property
    def min_val(self) -> int:
        return self.ones

    @property
    def max_val(self) -> int:
        return MASK64 ^ self.zeros

    def is_const(self) -> bool:
        return (self.zeros | self.ones) == MASK64

    def contains(self, val: int) -> bool:
        v = int(val) & MASK64
        return (v & self.zeros) == 0 and (v & self.ones) == self.ones

    def is_disjoint(self, other: TernaryWord64) -> bool:
        return ((self.ones & other.zeros) | (self.zeros & other.ones)) != 0

    def join(self, other: TernaryWord64) -> TernaryWord64:
        return TernaryWord64(
            zeros=self.zeros & other.zeros,
            ones=self.ones & other.ones,
        )

    def meet(self, other: TernaryWord64) -> Optional[TernaryWord64]:
        if self.is_disjoint(other):
            return None
        return TernaryWord64(
            zeros=self.zeros | other.zeros,
            ones=self.ones | other.ones,
        )

    def bitnot(self) -> TernaryWord64:
        return TernaryWord64(zeros=self.ones, ones=self.zeros)

    def bitand(self, other: TernaryWord64) -> TernaryWord64:
        return TernaryWord64(
            zeros=self.zeros | other.zeros,
            ones=self.ones & other.ones,
        )

    def bitor(self, other: TernaryWord64) -> TernaryWord64:
        return TernaryWord64(
            zeros=self.zeros & other.zeros,
            ones=self.ones | other.ones,
        )

    def bitxor(self, other: TernaryWord64) -> TernaryWord64:
        return TernaryWord64(
            zeros=(self.ones & other.ones) | (self.zeros & other.zeros),
            ones=(self.ones & other.zeros) | (self.zeros & other.ones),
        )

    def add(self, other: TernaryWord64) -> TernaryWord64:
        """Exact O(1) modular 64-bit addition abstract transformer (Bitwuzla / KnownBits)."""
        a_min = self.ones
        a_max = self.max_val
        b_min = other.ones
        b_max = other.max_val
        sum_min = (a_min + b_min) & MASK64
        sum_max = (a_max + b_max) & MASK64
        carry_min = (sum_min ^ a_min ^ b_min) & MASK64
        carry_max = (sum_max ^ a_max ^ b_max) & MASK64
        unk = self.unknown_mask | other.unknown_mask | (carry_min ^ carry_max)
        known = MASK64 ^ unk
        return TernaryWord64(
            zeros=(~sum_min) & known,
            ones=sum_min & known,
        )

    def sub(self, other: TernaryWord64) -> TernaryWord64:
        """Exact O(1) modular 64-bit subtraction `a - b == a + ~b + 1` abstract transformer."""
        nb = other.bitnot()
        a_min = self.ones
        a_max = self.max_val
        b_min = nb.ones
        b_max = nb.max_val
        sum_min = (a_min + b_min + 1) & MASK64
        sum_max = (a_max + b_max + 1) & MASK64
        carry_min = (sum_min ^ a_min ^ b_min) & MASK64
        carry_max = (sum_max ^ a_max ^ b_max) & MASK64
        unk = self.unknown_mask | nb.unknown_mask | (carry_min ^ carry_max)
        known = MASK64 ^ unk
        return TernaryWord64(
            zeros=(~sum_min) & known,
            ones=sum_min & known,
        )

    def shl_const(self, k: int) -> TernaryWord64:
        if k <= 0:
            return self
        if k >= 64:
            return TernaryWord64.const(0)
        low_zeros = (1 << k) - 1
        return TernaryWord64(
            zeros=((self.zeros << k) | low_zeros) & MASK64,
            ones=(self.ones << k) & MASK64,
        )

    def lshr_const(self, k: int) -> TernaryWord64:
        if k <= 0:
            return self
        if k >= 64:
            return TernaryWord64.const(0)
        high_zeros = MASK64 ^ ((1 << (64 - k)) - 1)
        return TernaryWord64(
            zeros=(self.zeros >> k) | high_zeros,
            ones=self.ones >> k,
        )

    def shl(self, other: TernaryWord64) -> TernaryWord64:
        if other.is_const():
            return self.shl_const(other.ones)
        acc: Optional[TernaryWord64] = None
        for k in range(64):
            if other.contains(k):
                cand = self.shl_const(k)
                acc = cand if acc is None else acc.join(cand)
        if other.max_val >= 64:
            z = TernaryWord64.const(0)
            acc = z if acc is None else acc.join(z)
        return acc if acc is not None else TernaryWord64.unknown()

    def lshr(self, other: TernaryWord64) -> TernaryWord64:
        if other.is_const():
            return self.lshr_const(other.ones)
        acc: Optional[TernaryWord64] = None
        for k in range(64):
            if other.contains(k):
                cand = self.lshr_const(k)
                acc = cand if acc is None else acc.join(cand)
        if other.max_val >= 64:
            z = TernaryWord64.const(0)
            acc = z if acc is None else acc.join(z)
        return acc if acc is not None else TernaryWord64.unknown()

    def mul(self, other: TernaryWord64) -> TernaryWord64:
        """Sound modular 64-bit multiplication via exact ternary partial-product accumulation."""
        if self.is_const() and other.is_const():
            return TernaryWord64.const((self.ones * other.ones) & MASK64)
        acc = TernaryWord64.const(0)
        for i in range(64):
            if (other.zeros >> i) & 1:
                continue
            shifted = self.shl_const(i)
            if (other.ones >> i) & 1:
                acc = acc.add(shifted)
            else:
                # Partial product is either 0 or (self << i)
                partial = TernaryWord64(zeros=shifted.zeros, ones=0)
                acc = acc.add(partial)
        return acc

    def __invert__(self) -> TernaryWord64:
        return self.bitnot()

    def __and__(self, other: TernaryWord64) -> TernaryWord64:
        return self.bitand(other)

    def __or__(self, other: TernaryWord64) -> TernaryWord64:
        return self.bitor(other)

    def __xor__(self, other: TernaryWord64) -> TernaryWord64:
        return self.bitxor(other)

    def __add__(self, other: TernaryWord64) -> TernaryWord64:
        return self.add(other)

    def __sub__(self, other: TernaryWord64) -> TernaryWord64:
        return self.sub(other)

    def __mul__(self, other: TernaryWord64) -> TernaryWord64:
        return self.mul(other)

    def __lshift__(self, other: TernaryWord64) -> TernaryWord64:
        return self.shl(other)

    def __rshift__(self, other: TernaryWord64) -> TernaryWord64:
        return self.lshr(other)


def bitwuzla_eval_ternary(
    expr: Expr,
    env: Mapping[str, TernaryWord64],
) -> TernaryWord64:
    """Evaluate a ZC AST expression abstractly in `TernaryWord64` (mod 2^64)."""
    if isinstance(expr, LitExpr):
        if expr.kind in ("int", "byte") and isinstance(expr.value, int):
            return TernaryWord64.const(expr.value)
        return TernaryWord64.unknown()
    if isinstance(expr, IdentExpr):
        return env.get(expr.name, TernaryWord64.unknown())
    if isinstance(expr, CastExpr):
        return bitwuzla_eval_ternary(expr.expr, env)
    if isinstance(expr, UnaryExpr):
        sub = bitwuzla_eval_ternary(expr.operand, env)
        if expr.op == "~":
            return sub.bitnot()
        if expr.op == "-":
            return TernaryWord64.const(0).sub(sub)
        return TernaryWord64.unknown()
    if isinstance(expr, BinExpr):
        l = bitwuzla_eval_ternary(expr.left, env)
        r = bitwuzla_eval_ternary(expr.right, env)
        if expr.op in ("+", "+%"):
            return l.add(r)
        if expr.op in ("-", "-%"):
            return l.sub(r)
        if expr.op in ("*", "*%"):
            return l.mul(r)
        if expr.op == "&":
            return l.bitand(r)
        if expr.op == "|":
            return l.bitor(r)
        if expr.op == "^":
            return l.bitxor(r)
        if expr.op == "<<":
            return l.shl(r)
        if expr.op == ">>":
            return l.lshr(r)
    return TernaryWord64.unknown()


def _eval_bv_mod(expr: Expr, env: Mapping[str, int], mask: int, width: int) -> Optional[int]:
    """Evaluate a BV AST expression exactly modulo `2^width` (zero floats)."""
    if isinstance(expr, LitExpr):
        if expr.kind in ("int", "byte") and isinstance(expr.value, int):
            return int(expr.value) & mask
        return None
    if isinstance(expr, IdentExpr):
        if expr.name in env:
            return int(env[expr.name]) & mask
        return None
    if isinstance(expr, CastExpr):
        return _eval_bv_mod(expr.expr, env, mask, width)
    if isinstance(expr, UnaryExpr):
        v = _eval_bv_mod(expr.operand, env, mask, width)
        if v is None:
            return None
        if expr.op == "~":
            return (~v) & mask
        if expr.op == "-":
            return (-v) & mask
        return None
    if isinstance(expr, BinExpr):
        lv = _eval_bv_mod(expr.left, env, mask, width)
        rv = _eval_bv_mod(expr.right, env, mask, width)
        if lv is None or rv is None:
            return None
        if expr.op in ("+", "+%"):
            return (lv + rv) & mask
        if expr.op in ("-", "-%"):
            return (lv - rv) & mask
        if expr.op in ("*", "*%"):
            return (lv * rv) & mask
        if expr.op == "&":
            return lv & rv
        if expr.op == "|":
            return lv | rv
        if expr.op == "^":
            return lv ^ rv
        if expr.op == "<<":
            return ((lv << rv) & mask) if rv < width else 0
        if expr.op == ">>":
            return (lv >> rv) if rv < width else 0
    return None


def _collect_expr_vars(expr: Expr, out: Set[str]) -> None:
    if isinstance(expr, IdentExpr):
        out.add(expr.name)
    elif isinstance(expr, UnaryExpr):
        _collect_expr_vars(expr.operand, out)
    elif isinstance(expr, CastExpr):
        _collect_expr_vars(expr.expr, out)
    elif isinstance(expr, BinExpr):
        _collect_expr_vars(expr.left, out)
        _collect_expr_vars(expr.right, out)


@dataclass(frozen=True)
class BitwuzlaCheckResult:
    """Result of Bitwuzla-style >=33-bit abstraction-refinement + ternary propagation check."""

    status: str  # "PROVED_TERNARY" | "REFUTED_TERNARY" | "COUNTEREXAMPLE" | "CONSISTENT_ABREF"
    width: int
    lhs_ternary: TernaryWord64
    rhs_ternary: TernaryWord64
    refined_widths: Tuple[int, ...]
    counterexample: Optional[Dict[str, int]] = None
    reason: str = ""


def _constrain_to_ternary(val: int, tw: TernaryWord64, mask: int) -> int:
    """Project `val` onto the nearest concrete value inside `tw` masked to `mask`."""
    return ((val & (~tw.zeros)) | tw.ones) & mask


def bitwuzla_abref_check(
    lhs: Expr,
    rhs: Expr,
    env: Mapping[str, TernaryWord64],
    *,
    width: int = 64,
) -> BitwuzlaCheckResult:
    """Bitwuzla-style >=33-bit abstraction-refinement + ternary constant propagation equivalence check.

    Stage 1: O(1) `TernaryWord64` propagation refutes bitmask-disjoint expressions or
             proves constant collapses immediately.
    Stage 2: Progressive width abstraction-refinement (`8 -> 16 -> 33 -> width`) lifts
             low-width counterexamples to concrete `width`-bit witnesses and checks high-bit
             (`>= 33`-bit) patterns invisible to 32-bit reasoning.
    """
    if width < 33 or width > 64:
        raise ValueError(f"bitwuzla_abref_check requires width in [33, 64], got {width}")
    full_mask = (1 << width) - 1

    # Enforce bitwidth upper zeros into ternary environment
    high_zero_mask = MASK64 ^ full_mask
    norm_env: Dict[str, TernaryWord64] = {}
    all_vars: Set[str] = set()
    _collect_expr_vars(lhs, all_vars)
    _collect_expr_vars(rhs, all_vars)
    for v in sorted(all_vars):
        base = env.get(v, TernaryWord64.unknown())
        norm_env[v] = TernaryWord64(
            zeros=(base.zeros | high_zero_mask) & MASK64,
            ones=base.ones & full_mask,
        )

    tl = bitwuzla_eval_ternary(lhs, norm_env)
    tr = bitwuzla_eval_ternary(rhs, norm_env)
    if width < 64:
        tl = TernaryWord64(zeros=(tl.zeros | high_zero_mask) & MASK64, ones=tl.ones & full_mask)
        tr = TernaryWord64(zeros=(tr.zeros | high_zero_mask) & MASK64, ones=tr.ones & full_mask)

    if tl.is_disjoint(tr):
        return BitwuzlaCheckResult(
            status="REFUTED_TERNARY",
            width=width,
            lhs_ternary=tl,
            rhs_ternary=tr,
            refined_widths=(),
            counterexample=None,
            reason="ternary_bitmask_disjoint",
        )
    if tl.is_const() and tr.is_const() and tl.ones == tr.ones:
        return BitwuzlaCheckResult(
            status="PROVED_TERNARY",
            width=width,
            lhs_ternary=tl,
            rhs_ternary=tr,
            refined_widths=(),
            counterexample=None,
            reason="ternary_constant_match",
        )

    # Progressive abstraction-refinement schedule: 8 -> 16 -> 33 -> width
    schedule: List[int] = [8, 16, 33]
    if width not in schedule:
        schedule.append(width)
    refined: List[int] = []
    var_list = sorted(all_vars)

    def _test_concrete_full(assign: Dict[str, int]) -> bool:
        lv = _eval_bv_mod(lhs, assign, full_mask, width)
        rv = _eval_bv_mod(rhs, assign, full_mask, width)
        return lv is not None and rv is not None and lv != rv

    for w_abs in schedule:
        refined.append(w_abs)
        w_mask = (1 << w_abs) - 1
        half_bit = 1 << (w_abs - 1)
        # Deterministic structured BV corner patterns for width `w_abs`
        seeds = [
            0,
            1,
            3,
            w_mask,
            half_bit,
            half_bit - 1,
            half_bit | 1,
            (1 << (w_abs // 2)) & w_mask,
            ((1 << (w_abs // 2)) + 1) & w_mask,
        ]
        # Single-var sweep + pairwise sweep (capped deterministically for speed)
        test_pts: List[Dict[str, int]] = []
        for s in seeds:
            test_pts.append(
                {v: _constrain_to_ternary(s, norm_env[v], w_mask) for v in var_list}
            )
        if len(var_list) >= 2:
            v0, v1 = var_list[0], var_list[1]
            for s0 in seeds[:6]:
                for s1 in seeds[:6]:
                    pt = {v: _constrain_to_ternary(0, norm_env[v], w_mask) for v in var_list}
                    pt[v0] = _constrain_to_ternary(s0, norm_env[v0], w_mask)
                    pt[v1] = _constrain_to_ternary(s1, norm_env[v1], w_mask)
                    test_pts.append(pt)

        for pt in test_pts:
            lv_a = _eval_bv_mod(lhs, pt, w_mask, w_abs)
            rv_a = _eval_bv_mod(rhs, pt, w_mask, w_abs)
            if lv_a is not None and rv_a is not None and lv_a != rv_a:
                # Lift abstract counterexample to concrete `width`-bit assignment
                lifted_zext = {
                    v: _constrain_to_ternary(pt[v], norm_env[v], full_mask)
                    for v in var_list
                }
                if _test_concrete_full(lifted_zext):
                    return BitwuzlaCheckResult(
                        status="COUNTEREXAMPLE",
                        width=width,
                        lhs_ternary=tl,
                        rhs_ternary=tr,
                        refined_widths=tuple(refined),
                        counterexample=lifted_zext,
                        reason=f"lifted_from_{w_abs}bit_abstraction",
                    )
                # Also try high-bit sign-extended lift for >=33-bit boundary cases
                lifted_hi = {
                    v: _constrain_to_ternary(
                        pt[v] | ((full_mask ^ w_mask) if (pt[v] & half_bit) else 0),
                        norm_env[v],
                        full_mask,
                    )
                    for v in var_list
                }
                if _test_concrete_full(lifted_hi):
                    return BitwuzlaCheckResult(
                        status="COUNTEREXAMPLE",
                        width=width,
                        lhs_ternary=tl,
                        rhs_ternary=tr,
                        refined_widths=tuple(refined),
                        counterexample=lifted_hi,
                        reason=f"sign_lifted_from_{w_abs}bit_abstraction",
                    )

    return BitwuzlaCheckResult(
        status="CONSISTENT_ABREF",
        width=width,
        lhs_ternary=tl,
        rhs_ternary=tr,
        refined_widths=tuple(refined),
        counterexample=None,
        reason="no_counterexample_in_abref_schedule",
    )


# ---------------------------------------------------------------------------
# Manthan2-Style Unate Variable Detection & `FindUniqueDef` Pre-Extraction
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class Manthan2PreExtract:
    """Manthan2-style pre-CEGIS extraction of unique definitions and unate bounds."""

    unique_defs: Tuple[str, ...]
    result_polarity: str  # "unique" | "positive_unate" | "negative_unate" | "binate" | "unconstrained"
    lower_bound_exprs: Tuple[str, ...]
    upper_bound_exprs: Tuple[str, ...]
    candidates: Tuple[_CandExpr, ...]


def _aff_to_expr(aff: _Aff) -> Expr:
    """Convert an exact integer affine form `_Aff` into a canonical ZC AST `Expr`."""
    terms: List[Tuple[int, Optional[str]]] = []
    for v, c in aff.coeffs:
        if c != 0:
            terms.append((c, v))
    if aff.const != 0 or not terms:
        terms.append((aff.const, None))

    def _term_ast(coef: int, var: Optional[str]) -> Expr:
        if var is None:
            return _lit_int(coef)
        if coef == 1:
            return _ident(var)
        if coef == -1:
            return _un("-", _ident(var))
        return _bin("*", _lit_int(coef), _ident(var))

    cur = _term_ast(terms[0][0], terms[0][1])
    for coef, var in terms[1:]:
        if coef > 0:
            cur = _bin("+", cur, _term_ast(coef, var))
        else:
            cur = _bin("-", cur, _term_ast(-coef, var))
    return cur


def _solve_result_from_equality(lhs: Expr, rhs: Expr, allowed_vars: Set[str]) -> Optional[Expr]:
    """Extract unique definition `result = E` from linear equality `lhs == rhs`."""
    env: Dict[str, _Aff] = {v: _Aff.var(v) for v in allowed_vars}
    env["result"] = _Aff.var("result")
    la = _linearize_arith(lhs, env)
    ra = _linearize_arith(rhs, env)
    if la is None or ra is None:
        return None
    diff = la.sub(ra)  # diff == 0
    d_map = diff.as_dict()
    c_res = d_map.pop("result", 0)
    if c_res == 0:
        return None
    # c_res * result + rest == 0  <=>  result == (-rest) / c_res
    if c_res == 1:
        rhs_aff = _Aff.from_dict({k: -v for k, v in d_map.items()}, -diff.const)
        return _aff_to_expr(rhs_aff)
    if c_res == -1:
        rhs_aff = _Aff.from_dict(d_map, diff.const)
        return _aff_to_expr(rhs_aff)
    # Exact divisibility check (zero floats)
    if diff.const % c_res == 0 and all(v % c_res == 0 for v in d_map.values()):
        rhs_aff = _Aff.from_dict(
            {k: (-v) // c_res for k, v in d_map.items()},
            (-diff.const) // c_res,
        )
        return _aff_to_expr(rhs_aff)
    return None


def manthan2_pre_extract(
    fdef: FnDef,
    allowed_vars: Set[str],
    *,
    is_unsigned: bool = False,
) -> Manthan2PreExtract:
    """Manthan2-style `FindUniqueDef` + unate polarity pre-extraction before CEGIS search.

    1. `FindUniqueDef`: extracts exact linear definitions `result == E` (including shifted
       forms like `result + c == E`, exact scalar multiples, and tight squeezes
       `result >= E ∧ result <= E`).
    2. Unate detection: classifies `result` across `ensures(...)` clauses as
       `positive_unate` (only lower bounds `result >= L_i`), `negative_unate` (only upper
       bounds `result <= U_i`), or `binate`, synthesizing dominant boundary candidates
       (`max(L_i)` / `min(U_i)`) to short-circuit CEGIS on iteration 1.
    """
    _ = is_unsigned
    env: Dict[str, _Aff] = {v: _Aff.var(v) for v in allowed_vars}
    env["result"] = _Aff.var("result")

    unique_asts: List[Expr] = []
    unique_strs: List[str] = []
    seen_u: Set[str] = set()

    lb_affs: List[_Aff] = []
    ub_affs: List[_Aff] = []
    lb_strs: List[str] = []
    ub_strs: List[str] = []

    def _add_unique(e: Expr) -> None:
        s = _fmt_zc_expr(e)
        if s not in seen_u:
            seen_u.add(s)
            unique_strs.append(s)
            unique_asts.append(e)

    def _collect_conjuncts(e: Expr, out: List[Expr]) -> None:
        if isinstance(e, BinExpr) and e.op in ("and", "&&"):
            _collect_conjuncts(e.left, out)
            _collect_conjuncts(e.right, out)
        elif isinstance(e, ChainedCmpExpr):
            for idx, op in enumerate(e.ops):
                out.append(
                    BinExpr(
                        op=op,
                        left=e.operands[idx],
                        right=e.operands[idx + 1],
                        span=e.span,
                    )
                )
        else:
            out.append(e)

    atoms: List[Expr] = []
    for ens_e in fdef.ensures:
        _collect_conjuncts(ens_e, atoms)

    has_lb = False
    has_ub = False
    has_unclassified_result = False

    for atom in atoms:
        if not _expr_mentions(atom, "result"):
            continue
        if isinstance(atom, BinExpr) and atom.op == "==":
            u_def = _solve_result_from_equality(atom.left, atom.right, allowed_vars)
            if u_def is not None:
                _add_unique(u_def)
                continue
        if isinstance(atom, BinExpr) and atom.op in ("<", "<=", ">", ">="):
            la = _linearize_arith(atom.left, env)
            ra = _linearize_arith(atom.right, env)
            if la is not None and ra is not None:
                # Normalize to `lhs <= rhs`
                if atom.op == "<=":
                    diff = la.sub(ra)  # diff <= 0
                elif atom.op == "<":
                    diff = la.sub(ra).add(_Aff.lit(1))  # la - ra + 1 <= 0
                elif atom.op == ">=":
                    diff = ra.sub(la)  # ra - la <= 0
                else:
                    diff = ra.sub(la).add(_Aff.lit(1))  # ra - la + 1 <= 0
                d_map = diff.as_dict()
                c_res = d_map.pop("result", 0)
                if c_res == 1:
                    # result <= -rest
                    ub = _Aff.from_dict({k: -v for k, v in d_map.items()}, -diff.const)
                    has_ub = True
                    ub_affs.append(ub)
                    ub_strs.append(_fmt_zc_expr(_aff_to_expr(ub)))
                    continue
                if c_res == -1:
                    # -result + rest <= 0 <=> result >= rest
                    lb = _Aff.from_dict(d_map, diff.const)
                    has_lb = True
                    lb_affs.append(lb)
                    lb_strs.append(_fmt_zc_expr(_aff_to_expr(lb)))
                    continue
        has_unclassified_result = True

    # FindUniqueDef squeeze check: if same affine form appears as both LB and UB -> unique def!
    ub_set = set(ub_affs)
    for lb in lb_affs:
        if lb in ub_set:
            _add_unique(_aff_to_expr(lb))

    # Build prioritized candidate list
    cands: List[_CandExpr] = []
    seen_c: Set[str] = set()

    def _emit_cand(e: Expr) -> None:
        s = _fmt_zc_expr(e)
        if s not in seen_c:
            seen_c.add(s)
            cands.append(_CandExpr(code=s, ast_node=e))

    for ue in unique_asts:
        _emit_cand(ue)

    polarity = "unconstrained"
    if unique_asts:
        polarity = "unique"
    elif has_lb and not has_ub and not has_unclassified_result:
        polarity = "positive_unate"
        lb_exprs = [_aff_to_expr(a) for a in lb_affs]
        if len(lb_exprs) == 1:
            _emit_cand(lb_exprs[0])
        elif len(lb_exprs) == 2:
            _emit_cand(_make_if2(_bin(">=", lb_exprs[0], lb_exprs[1]), lb_exprs[0], lb_exprs[1]))
            _emit_cand(lb_exprs[0])
            _emit_cand(lb_exprs[1])
        else:
            for e in lb_exprs[:4]:
                _emit_cand(e)
    elif has_ub and not has_lb and not has_unclassified_result:
        polarity = "negative_unate"
        ub_exprs = [_aff_to_expr(a) for a in ub_affs]
        if len(ub_exprs) == 1:
            _emit_cand(ub_exprs[0])
        elif len(ub_exprs) == 2:
            _emit_cand(_make_if2(_bin("<=", ub_exprs[0], ub_exprs[1]), ub_exprs[0], ub_exprs[1]))
            _emit_cand(ub_exprs[0])
            _emit_cand(ub_exprs[1])
        else:
            for e in ub_exprs[:4]:
                _emit_cand(e)
    elif has_lb or has_ub or has_unclassified_result:
        polarity = "binate"

    return Manthan2PreExtract(
        unique_defs=tuple(unique_strs),
        result_polarity=polarity,
        lower_bound_exprs=tuple(lb_strs),
        upper_bound_exprs=tuple(ub_strs),
        candidates=tuple(cands),
    )


__all__ = [
    "MASK64",
    "TernaryWord64",
    "BitwuzlaCheckResult",
    "bitwuzla_eval_ternary",
    "bitwuzla_abref_check",
    "Manthan2PreExtract",
    "manthan2_pre_extract",
    "ScopedBindingReport",
    "InspectedHole",
    "HoleInspectionReport",
    "SynthesizedSolution",
    "inspect_holes",
    "synthesize_hole",
    "synthesize_source",
    "run_agent_loop",
]
