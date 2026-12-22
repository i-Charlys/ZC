"""Wall 1A: Automatic Inter-Loop Fusion & Zero-Materialization (Array Contraction).

Pure Python stdlib only (exact `int` / `fractions.Fraction` math — ZERO floats).

Algorithm:
  1. Scan consecutive `ForStmt` / `ParForStmt` (and trailing `ParReduceExpr`) runs
     in every lexical `Block` sharing an identical `[lo, hi)` domain and execution space.
  2. Respect `#[no_fuse]` opt-out attributes on any loop.
  3. Prove fusion legality via exact Farkas rational infeasibility (`solve_farkas_infeasible`
     from `python/verify_farkas_cert.py`):
       - Sequential `for` + `for`: legal iff NO negative-distance cross-loop dependence
         (i.e. no `i < j` with `idx1(j) == idx2(i)` on any aliasing write/read or write/write).
       - Parallel `par for` + `par for` (or `par for` + `par reduce`): legal iff strictly
         pointwise coupling on any shared written array (`a1 == a2 != 0, b1 == b2`).
  4. Dead-temp Array Contraction (Zero-Materialization): if a block-local array `tmp`
     is written and read strictly pointwise (`tmp[i]`) inside the fused group and is
     dead outside the group, eliminate `tmp`'s backing allocation entirely and promote
     `tmp[i]` to a loop-local register scalar!
  5. Resource-Bounded Grouping (`R_max` live DRAM streams cap + E-Graph P0/P1/P2
     lossless Pareto pruning): partition fusible runs to minimize DRAM bytes per
     element without exceeding `R_max` live streams.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from fractions import Fraction
import importlib.util
from math import gcd
from pathlib import Path
from typing import Any, Dict, List, Mapping, Optional, Sequence, Set, Tuple

from zclang.ast import (
    ArrayFillExpr,
    ArrayLitExpr,
    ArrayRepeatExpr,
    AssignStmt,
    Attr,
    BinExpr,
    Block,
    BlockYieldStmt,
    BreakStmt,
    CallExpr,
    CastExpr,
    ChainedCmpExpr,
    ChanNewExpr,
    ClosureExpr,
    ComptimeBlockExpr,
    ComptimeIfExpr,
    ContinueStmt,
    Expr,
    ExprStmt,
    FieldExpr,
    FnDef,
    ForStmt,
    IdentBind,
    IdentExpr,
    IfExpr,
    IndexExpr,
    LetBind,
    LetStmt,
    LitExpr,
    MatchExpr,
    ParallelExpr,
    ParForStmt,
    ParReduceExpr,
    PathExpr,
    Program,
    RangeExpr,
    RawBlockExpr,
    RegionExpr,
    ReturnStmt,
    SizeofExpr,
    Stmt,
    StructLitExpr,
    SubSliceExpr,
    TernaryExpr,
    TryExpr,
    TupleBind,
    TupleExpr,
    TupleIndexExpr,
    UnaryExpr,
    UninitExpr,
    VarArrayLitExpr,
    VarArrayNewExpr,
    WhileStmt,
)
from zclang.egraph_opt import (
    EGraph,
    EGraphDispatchResult,
    ExtractedTerm,
    LfpExtractionResult,
    SimpleGraph,
    default_loop_fusion_rules,
    dispatch_egraph_extraction,
    extract_acyclic_lfp,
    verify_amortized_sim_cert,
    verify_extracted_term,
)
from zclang.qtt_regions import QttRegionReport
from zclang.typesys import (
    FixedArrayTy,
    PrimTy,
    SliceTy,
    Type,
    TypeCheckResult,
    VarArrayTy,
    c_size_estimate,
)


# ---------------------------------------------------------------------------
# Lazy loader for exact Farkas solver from `python/verify_farkas_cert.py`
# ---------------------------------------------------------------------------

_FARKAS_MOD: Any = None


def _get_farkas_solver() -> Any:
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
# Public Report Dataclasses
# ---------------------------------------------------------------------------

DEFAULT_R_MAX_X86 = 8
DEFAULT_R_MAX_ARM64 = 12

_PURE_SCALAR_BUILTINS = frozenset(
    {
        "abs",
        "min",
        "max",
        "sqrt",
        "fma",
        "sin",
        "cos",
        "tan",
        "exp",
        "log",
        "floor",
        "ceil",
        "clamp",
        "len",
    }
)


@dataclass(frozen=True)
class ContractedTemp:
    """Dead pointwise temporary array contracted into a loop-local register scalar."""

    var_name: str
    decl_stmt_id: int
    elem_ty: Type
    elem_bytes: int
    loop_var: str


@dataclass(frozen=True)
class FusedLoopGroup:
    """A certified group of 2+ consecutive loops fused into one single loop."""

    fn_name: str
    block_id: int
    start_stmt_idx: int
    end_stmt_idx: int  # exclusive index in block.stmts
    kind: str  # "for" | "par_for" | "par_for_reduce"
    loop_stmts: Tuple[Stmt, ...]
    trailing_reduce_stmt: Optional[Stmt]
    trailing_reduce_expr: Optional[ParReduceExpr]
    contracted_temps: Tuple[ContractedTemp, ...]
    live_streams: Tuple[str, ...]
    dram_bytes_before_per_elem: int
    dram_bytes_after_per_elem: int
    farkas_proved: bool
    pre_stmts: Tuple[Stmt, ...] = ()

    def to_dict(self) -> Dict[str, Any]:
        return {
            "fn": self.fn_name,
            "kind": self.kind,
            "stmt_range": [self.start_stmt_idx, self.end_stmt_idx],
            "fused_loop_count": len(self.loop_stmts) + (1 if self.trailing_reduce_expr is not None else 0),
            "contracted_temps": [
                {
                    "name": ct.var_name,
                    "elem_type": ct.elem_ty.pretty(),
                    "elem_bytes": ct.elem_bytes,
                }
                for ct in self.contracted_temps
            ],
            "live_streams": list(self.live_streams),
            "live_stream_count": len(self.live_streams),
            "dram_bytes_before_per_elem": self.dram_bytes_before_per_elem,
            "dram_bytes_after_per_elem": self.dram_bytes_after_per_elem,
            "farkas_proved": self.farkas_proved,
        }


@dataclass(frozen=True)
class FusionRejection:
    """Diagnostic record explaining why two adjacent loops were NOT fused."""

    fn_name: str
    stmt_indices: Tuple[int, int]
    reason: str
    counterexample: Optional[Dict[str, int]] = None

    def to_dict(self) -> Dict[str, Any]:
        d: Dict[str, Any] = {
            "fn": self.fn_name,
            "stmt_indices": [self.stmt_indices[0], self.stmt_indices[1]],
            "reason": self.reason,
        }
        if self.counterexample is not None:
            d["counterexample"] = dict(self.counterexample)
        return d


@dataclass(frozen=True)
class FusionRunEGraphCert:
    """Certified Bridge 04 (Bramble/TD dispatch) + Bridge 08 (cyclic Bellman LFP) record for a fusion run."""

    fn_name: str
    run_stmt_range: Tuple[int, int]
    dispatch: EGraphDispatchResult
    lfp_extraction: LfpExtractionResult
    extracted_spans: Tuple[Tuple[int, int], ...]
    extracted_term_verified: bool
    amortized_cert_verified: bool

    def to_dict(self) -> Dict[str, Any]:
        return {
            "fn": self.fn_name,
            "run_stmt_range": [self.run_stmt_range[0], self.run_stmt_range[1]],
            "dispatch": self.dispatch.to_dict(),
            "lfp_extraction": self.lfp_extraction.to_dict(),
            "extracted_spans": [[s, e] for s, e in self.extracted_spans],
            "extracted_term_verified": self.extracted_term_verified,
            "amortized_cert_verified": self.amortized_cert_verified,
        }


@dataclass(frozen=True)
class LoopFusionReport:
    """Complete Wall 1A inter-loop fusion & array contraction plan for codegen."""

    groups: Tuple[FusedLoopGroup, ...]
    rejections: Tuple[FusionRejection, ...]
    groups_by_block: Dict[int, Dict[int, FusedLoopGroup]]
    elided_let_ids: Set[int]
    r_max: int
    egraph_certs: Tuple[FusionRunEGraphCert, ...] = ()

    def to_dict(self) -> Dict[str, Any]:
        total_before = sum(g.dram_bytes_before_per_elem for g in self.groups)
        total_after = sum(g.dram_bytes_after_per_elem for g in self.groups)
        return {
            "r_max_streams": self.r_max,
            "fused_group_count": len(self.groups),
            "contracted_temp_count": sum(len(g.contracted_temps) for g in self.groups),
            "total_dram_bytes_before_per_elem": total_before,
            "total_dram_bytes_after_per_elem": total_after,
            "groups": [g.to_dict() for g in self.groups],
            "rejections": [r.to_dict() for r in self.rejections],
            "egraph_certs": [c.to_dict() for c in self.egraph_certs],
        }


# ---------------------------------------------------------------------------
# AST Structural Helpers
# ---------------------------------------------------------------------------


def _has_attr(attrs: Tuple[Attr, ...], name: str) -> bool:
    return any(a.name == name for a in attrs)


def _expr_struct_eq(a: Optional[Expr], b: Optional[Expr]) -> bool:
    if a is None or b is None:
        return a is None and b is None
    if type(a) is not type(b):
        return False
    if isinstance(a, LitExpr) and isinstance(b, LitExpr):
        return a.kind == b.kind and a.value == b.value and a.suffix == b.suffix
    if isinstance(a, IdentExpr) and isinstance(b, IdentExpr):
        return a.name == b.name
    if isinstance(a, BinExpr) and isinstance(b, BinExpr):
        return a.op == b.op and _expr_struct_eq(a.left, b.left) and _expr_struct_eq(a.right, b.right)
    if isinstance(a, UnaryExpr) and isinstance(b, UnaryExpr):
        return a.op == b.op and _expr_struct_eq(a.operand, b.operand)
    if isinstance(a, FieldExpr) and isinstance(b, FieldExpr):
        return a.field == b.field and _expr_struct_eq(a.target, b.target)
    if isinstance(a, CastExpr) and isinstance(b, CastExpr):
        return _expr_struct_eq(a.expr, b.expr) and repr(a.target_type) == repr(b.target_type)
    if isinstance(a, CallExpr) and isinstance(b, CallExpr):
        return (
            _expr_struct_eq(a.callee, b.callee)
            and len(a.args) == len(b.args)
            and all(_expr_struct_eq(x, y) for x, y in zip(a.args, b.args))
        )
    return False


def _const_int_expr(e: Expr) -> Optional[int]:
    if isinstance(e, LitExpr) and e.kind == "int" and isinstance(e.value, int):
        return e.value
    if isinstance(e, UnaryExpr) and e.op == "-":
        v = _const_int_expr(e.operand)
        return -v if v is not None else None
    if isinstance(e, BinExpr):
        lv = _const_int_expr(e.left)
        rv = _const_int_expr(e.right)
        if lv is None or rv is None:
            return None
        if e.op in ("+", "+%"):
            return lv + rv
        if e.op in ("-", "-%"):
            return lv - rv
        if e.op in ("*", "*%"):
            return lv * rv
    return None


def _extract_affine_1d(expr: Expr, loop_var: str) -> Optional[Tuple[int, int]]:
    """Extract `(a, b)` for `a * loop_var + b`, or None if non-affine."""
    if isinstance(expr, IdentExpr):
        if expr.name == loop_var:
            return (1, 0)
        return None
    if isinstance(expr, LitExpr) and expr.kind == "int" and isinstance(expr.value, int):
        return (0, expr.value)
    if isinstance(expr, CastExpr):
        return _extract_affine_1d(expr.expr, loop_var)
    if isinstance(expr, UnaryExpr) and expr.op == "-":
        sub = _extract_affine_1d(expr.operand, loop_var)
        return (-sub[0], -sub[1]) if sub is not None else None
    if isinstance(expr, BinExpr):
        if expr.op in ("+", "+%"):
            l = _extract_affine_1d(expr.left, loop_var)
            r = _extract_affine_1d(expr.right, loop_var)
            if l is not None and r is not None:
                return (l[0] + r[0], l[1] + r[1])
        elif expr.op in ("-", "-%"):
            l = _extract_affine_1d(expr.left, loop_var)
            r = _extract_affine_1d(expr.right, loop_var)
            if l is not None and r is not None:
                return (l[0] - r[0], l[1] - r[1])
        elif expr.op in ("*", "*%"):
            l = _extract_affine_1d(expr.left, loop_var)
            r = _extract_affine_1d(expr.right, loop_var)
            if l is not None and r is not None:
                if l[0] == 0:
                    return (l[1] * r[0], l[1] * r[1])
                if r[0] == 0:
                    return (r[1] * l[0], r[1] * l[1])
    return None


def _collect_expr_idents(expr: Optional[Expr], out: Set[str]) -> None:
    if expr is None:
        return
    if isinstance(expr, IdentExpr):
        out.add(expr.name)
    elif isinstance(expr, BinExpr):
        _collect_expr_idents(expr.left, out)
        _collect_expr_idents(expr.right, out)
    elif isinstance(expr, UnaryExpr):
        _collect_expr_idents(expr.operand, out)
    elif isinstance(expr, FieldExpr):
        _collect_expr_idents(expr.target, out)
    elif isinstance(expr, TupleIndexExpr):
        _collect_expr_idents(expr.target, out)
    elif isinstance(expr, IndexExpr):
        _collect_expr_idents(expr.target, out)
        _collect_expr_idents(expr.index, out)
    elif isinstance(expr, SubSliceExpr):
        _collect_expr_idents(expr.target, out)
        _collect_expr_idents(expr.start, out)
        _collect_expr_idents(expr.end, out)
    elif isinstance(expr, CastExpr):
        _collect_expr_idents(expr.expr, out)
    elif isinstance(expr, CallExpr):
        _collect_expr_idents(expr.callee, out)
        for a in expr.args:
            _collect_expr_idents(a, out)
    elif isinstance(expr, TernaryExpr):
        _collect_expr_idents(expr.cond, out)
        _collect_expr_idents(expr.then_expr, out)
        _collect_expr_idents(expr.else_expr, out)
    elif isinstance(expr, ChainedCmpExpr):
        for o in expr.operands:
            _collect_expr_idents(o, out)
    elif isinstance(expr, IfExpr):
        for ci in expr.cond_inits:
            _collect_expr_idents(ci.init, out)
        _collect_expr_idents(expr.cond, out)
        _collect_block_idents(expr.then_block, out)
        if isinstance(expr.else_branch, Block):
            _collect_block_idents(expr.else_branch, out)
        elif expr.else_branch is not None:
            _collect_expr_idents(expr.else_branch, out)
    elif isinstance(expr, Block):
        _collect_block_idents(expr, out)
    elif isinstance(expr, MatchExpr):
        _collect_expr_idents(expr.scrutinee, out)
        for arm in expr.arms:
            _collect_expr_idents(arm.body, out)
    elif isinstance(expr, TupleExpr):
        for el in expr.elems:
            _collect_expr_idents(el, out)
    elif isinstance(expr, ArrayLitExpr):
        for el in expr.elems:
            _collect_expr_idents(el, out)
    elif isinstance(expr, ArrayRepeatExpr):
        _collect_expr_idents(expr.value, out)
    elif isinstance(expr, ArrayFillExpr):
        for el in expr.prefix:
            _collect_expr_idents(el, out)
        for ent in expr.entries:
            _collect_expr_idents(ent.start, out)
            _collect_expr_idents(ent.end, out)
            _collect_expr_idents(ent.value, out)
        _collect_expr_idents(expr.fill, out)
    elif isinstance(expr, StructLitExpr):
        for _, fe in expr.fields:
            _collect_expr_idents(fe, out)
    elif isinstance(expr, TryExpr):
        _collect_expr_idents(expr.expr, out)
    elif isinstance(expr, VarArrayNewExpr):
        _collect_expr_idents(expr.cap, out)
    elif isinstance(expr, VarArrayLitExpr):
        for el in expr.elems:
            _collect_expr_idents(el, out)
    elif isinstance(expr, ParReduceExpr):
        _collect_expr_idents(expr.start, out)
        _collect_expr_idents(expr.end, out)
        _collect_block_idents(expr.body, out)
    elif isinstance(expr, (RegionExpr, RawBlockExpr, ComptimeBlockExpr)):
        _collect_block_idents(expr.body, out)
    elif isinstance(expr, ParallelExpr):
        _collect_expr_idents(expr.left, out)
        _collect_expr_idents(expr.right, out)
        _collect_expr_idents(expr.shared, out)
    elif isinstance(expr, ClosureExpr):
        _collect_expr_idents(expr.body, out)
    elif isinstance(expr, RangeExpr):
        _collect_expr_idents(expr.start, out)
        _collect_expr_idents(expr.end, out)
    elif isinstance(expr, ChanNewExpr):
        _collect_expr_idents(expr.producers, out)
        _collect_expr_idents(expr.cap, out)


def _collect_stmt_idents(stmt: Stmt, out: Set[str]) -> None:
    if isinstance(stmt, LetStmt):
        _collect_expr_idents(stmt.init, out)
    elif isinstance(stmt, AssignStmt):
        _collect_expr_idents(stmt.target, out)
        _collect_expr_idents(stmt.value, out)
    elif isinstance(stmt, ExprStmt):
        _collect_expr_idents(stmt.expr, out)
    elif isinstance(stmt, ReturnStmt):
        _collect_expr_idents(stmt.value, out)
    elif isinstance(stmt, BlockYieldStmt):
        _collect_expr_idents(stmt.value, out)
    elif isinstance(stmt, WhileStmt):
        for ci in stmt.cond_inits:
            _collect_expr_idents(ci.init, out)
        _collect_expr_idents(stmt.cond, out)
        _collect_block_idents(stmt.body, out)
    elif isinstance(stmt, (ForStmt, ParForStmt)):
        _collect_expr_idents(stmt.start, out)
        _collect_expr_idents(stmt.end, out)
        _collect_block_idents(stmt.body, out)


def _collect_block_idents(block: Block, out: Set[str]) -> None:
    for st in block.stmts:
        _collect_stmt_idents(st, out)
    _collect_expr_idents(block.tail_expr, out)


def _bind_names(b: LetBind) -> Set[str]:
    if isinstance(b, IdentBind):
        return {b.name}
    if isinstance(b, TupleBind):
        out: Set[str] = set()
        for el in b.elems:
            out.update(_bind_names(el))
        return out
    return set()


# ---------------------------------------------------------------------------
# Per-Loop Access Summary
# ---------------------------------------------------------------------------


@dataclass
class _LoopSummary:
    stmt_idx: int
    stmt: Stmt
    kind: str  # "for" | "par_for" | "par_reduce_stmt"
    loop_var: str
    start: Expr
    end: Expr
    inclusive: bool
    body: Block
    exec_space: str
    gpu_index: Optional[Expr]
    tile: Optional[Expr]
    halo: Optional[Expr]
    threads: Optional[Expr]
    has_no_fuse: bool
    is_fusible: bool
    ineligible_reason: str
    # List of (arr_name, is_write, affine_ab_or_None, is_uncond_full_write)
    array_accesses: List[Tuple[str, bool, Optional[Tuple[int, int]], bool]]
    # Non-array outer scalar names read or written
    scalar_reads: Set[str]
    scalar_writes: Set[str]
    # Array names referenced in non-index positions (e.g. passed as arg / subslice)
    escaped_arrays: Set[str]
    reduce_expr: Optional[ParReduceExpr] = None
    reduce_target_var: Optional[str] = None
    push_written_arrays: Set[str] = field(default_factory=set)


def _collect_pure_scalar_fns(prog: Program, tc: TypeCheckResult) -> Set[str]:
    """Identify pure single-expression scalar functions safe to call inside fused loops."""
    pure: Set[str] = set()

    def _is_pure_expr(e: Expr) -> bool:
        if isinstance(e, (IdentExpr, LitExpr)):
            return True
        if isinstance(e, BinExpr):
            return _is_pure_expr(e.left) and _is_pure_expr(e.right)
        if isinstance(e, UnaryExpr):
            return e.op not in ("&", "&mut", "*") and _is_pure_expr(e.operand)
        if isinstance(e, CastExpr):
            return _is_pure_expr(e.expr)
        if isinstance(e, TernaryExpr):
            return _is_pure_expr(e.cond) and _is_pure_expr(e.then_expr) and _is_pure_expr(e.else_expr)
        if isinstance(e, CallExpr):
            ct = tc.call_targets.get(id(e))
            if ct is not None and ct.kind == "builtin" and ct.name in _PURE_SCALAR_BUILTINS:
                return all(_is_pure_expr(a) for a in e.args)
        return False

    for item in prog.items:
        if not isinstance(item, FnDef) or item.body is None:
            continue
        finfo = tc.fns.get(item.name)
        if finfo is None:
            continue
        if not isinstance(finfo.return_type, PrimTy):
            continue
        if not all(isinstance(pt, PrimTy) for pt in finfo.fn_type.params):
            continue
        ret_e: Optional[Expr] = None
        if len(item.body.stmts) == 1 and isinstance(item.body.stmts[0], ReturnStmt) and item.body.stmts[0].value is not None and item.body.tail_expr is None:
            ret_e = item.body.stmts[0].value
        elif not item.body.stmts and item.body.tail_expr is not None:
            ret_e = item.body.tail_expr
        if ret_e is not None and _is_pure_expr(ret_e):
            pure.add(item.name)
    return pure


def _summarize_loop(
    stmt_idx: int,
    stmt: Stmt,
    tc: TypeCheckResult,
    pure_fns: Optional[Set[str]] = None,
) -> Optional[_LoopSummary]:
    """Extract fusibility and affine array access summary for a loop or trailing par-reduce stmt."""
    reduce_expr: Optional[ParReduceExpr] = None
    reduce_target: Optional[str] = None
    if isinstance(stmt, ForStmt):
        kind = "for"
        loop_var = stmt.var
        start, end, inclusive = stmt.start, stmt.end, stmt.inclusive
        body = stmt.body
        exec_space = "seq"
        gpu_index = tile = halo = threads = None
        has_no_fuse = _has_attr(stmt.attrs, "no_fuse")
    elif isinstance(stmt, ParForStmt):
        kind = "par_for"
        loop_var = stmt.var
        start, end, inclusive = stmt.start, stmt.end, stmt.inclusive
        body = stmt.body
        exec_space = stmt.exec_space
        gpu_index, tile, halo, threads = stmt.gpu_index, stmt.tile, stmt.halo, stmt.threads
        has_no_fuse = _has_attr(stmt.attrs, "no_fuse")
    elif (
        isinstance(stmt, LetStmt)
        and isinstance(stmt.init, ParReduceExpr)
        and isinstance(stmt.bind, IdentBind)
    ):
        reduce_expr = stmt.init
        reduce_target = stmt.bind.name
        kind = "par_reduce_stmt"
        loop_var = reduce_expr.var
        start, end, inclusive = reduce_expr.start, reduce_expr.end, reduce_expr.inclusive
        body = reduce_expr.body
        exec_space = reduce_expr.exec_space
        gpu_index, tile, halo, threads = (
            reduce_expr.gpu_index,
            reduce_expr.tile,
            reduce_expr.halo,
            reduce_expr.threads,
        )
        has_no_fuse = _has_attr(stmt.attrs, "no_fuse")
    elif (
        isinstance(stmt, AssignStmt)
        and stmt.op is None
        and isinstance(stmt.target, IdentExpr)
        and isinstance(stmt.value, ParReduceExpr)
    ):
        reduce_expr = stmt.value
        reduce_target = stmt.target.name
        kind = "par_reduce_stmt"
        loop_var = reduce_expr.var
        start, end, inclusive = reduce_expr.start, reduce_expr.end, reduce_expr.inclusive
        body = reduce_expr.body
        exec_space = reduce_expr.exec_space
        gpu_index, tile, halo, threads = (
            reduce_expr.gpu_index,
            reduce_expr.tile,
            reduce_expr.halo,
            reduce_expr.threads,
        )
        has_no_fuse = False
    else:
        return None

    # Do not fuse GPU loops with host loops unless same exec space, and avoid fusing GPU kernels for now
    if exec_space in ("gpu", "gpu_idx", "gpus", "all"):
        return _LoopSummary(
            stmt_idx=stmt_idx,
            stmt=stmt,
            kind=kind,
            loop_var=loop_var,
            start=start,
            end=end,
            inclusive=inclusive,
            body=body,
            exec_space=exec_space,
            gpu_index=gpu_index,
            tile=tile,
            halo=halo,
            threads=threads,
            has_no_fuse=has_no_fuse,
            is_fusible=False,
            ineligible_reason="gpu_kernel_isolated",
            array_accesses=[],
            scalar_reads=set(),
            scalar_writes=set(),
            escaped_arrays=set(),
            reduce_expr=reduce_expr,
            reduce_target_var=reduce_target,
        )

    if has_no_fuse:
        return _LoopSummary(
            stmt_idx=stmt_idx,
            stmt=stmt,
            kind=kind,
            loop_var=loop_var,
            start=start,
            end=end,
            inclusive=inclusive,
            body=body,
            exec_space=exec_space,
            gpu_index=gpu_index,
            tile=tile,
            halo=halo,
            threads=threads,
            has_no_fuse=True,
            is_fusible=False,
            ineligible_reason="no_fuse_attr",
            array_accesses=[],
            scalar_reads=set(),
            scalar_writes=set(),
            escaped_arrays=set(),
            reduce_expr=reduce_expr,
            reduce_target_var=reduce_target,
        )

    array_accesses: List[Tuple[str, bool, Optional[Tuple[int, int]], bool]] = []
    scalar_reads: Set[str] = set()
    scalar_writes: Set[str] = set()
    escaped_arrays: Set[str] = set()
    push_written_arrays: Set[str] = set()
    domain_idents: Set[str] = set()
    _collect_expr_idents(start, domain_idents)
    _collect_expr_idents(end, domain_idents)
    ineligible: List[str] = []
    _pure_fns = pure_fns if pure_fns is not None else set()

    def _is_array_ty(ty: Type) -> bool:
        return isinstance(ty, (FixedArrayTy, VarArrayTy, SliceTy))

    def _walk_expr(e: Expr, locals_set: Set[str], in_cond: bool) -> None:
        if ineligible:
            return
        if isinstance(e, IndexExpr):
            if isinstance(e.target, IdentExpr) and e.target.name not in locals_set:
                desc = _extract_affine_1d(e.index, loop_var)
                array_accesses.append((e.target.name, False, desc, False))
                _walk_expr(e.index, locals_set, in_cond)
                return
            _walk_expr(e.target, locals_set, in_cond)
            _walk_expr(e.index, locals_set, in_cond)
            return
        if isinstance(e, IdentExpr):
            if e.name not in locals_set and e.name != loop_var:
                ty = tc.type_of(e)
                if _is_array_ty(ty):
                    escaped_arrays.add(e.name)
                else:
                    scalar_reads.add(e.name)
            return
        if isinstance(e, CallExpr):
            ct = tc.call_targets.get(id(e))
            if ct is not None and ct.kind == "fn" and ct.name in _pure_fns:
                for a in e.args:
                    _walk_expr(a, locals_set, in_cond)
                return
            if (
                ct is not None
                and ct.kind == "builtin"
                and ct.name == "push"
                and len(e.args) == 2
                and isinstance(e.args[0], IdentExpr)
                and e.args[0].name not in locals_set
                and not in_cond
                and kind == "for"
                and not inclusive
                and _const_int_expr(start) == 0
                and e.args[0].name not in push_written_arrays
            ):
                push_written_arrays.add(e.args[0].name)
                array_accesses.append((e.args[0].name, True, (1, 0), True))
                _walk_expr(e.args[1], locals_set, in_cond)
                return
            if ct is None or ct.kind not in ("builtin",) or ct.name not in _PURE_SCALAR_BUILTINS:
                ineligible.append("side_effect_or_call")
                return
            for a in e.args:
                _walk_expr(a, locals_set, in_cond)
            return
        if isinstance(e, (RawBlockExpr, RegionExpr, ParallelExpr, ParReduceExpr, ClosureExpr)):
            ineligible.append("side_effect_or_control_flow")
            return
        if isinstance(e, BinExpr):
            _walk_expr(e.left, locals_set, in_cond)
            _walk_expr(e.right, locals_set, in_cond)
        elif isinstance(e, UnaryExpr):
            _walk_expr(e.operand, locals_set, in_cond)
        elif isinstance(e, CastExpr):
            _walk_expr(e.expr, locals_set, in_cond)
        elif isinstance(e, FieldExpr):
            _walk_expr(e.target, locals_set, in_cond)
        elif isinstance(e, TupleIndexExpr):
            _walk_expr(e.target, locals_set, in_cond)
        elif isinstance(e, TernaryExpr):
            _walk_expr(e.cond, locals_set, in_cond)
            _walk_expr(e.then_expr, locals_set, True)
            _walk_expr(e.else_expr, locals_set, True)
        elif isinstance(e, ChainedCmpExpr):
            for o in e.operands:
                _walk_expr(o, locals_set, in_cond)
        elif isinstance(e, IfExpr):
            if e.cond_inits:
                ineligible.append("side_effect_or_control_flow")
                return
            _walk_expr(e.cond, locals_set, in_cond)
            _walk_block(e.then_block, set(locals_set), True)
            if isinstance(e.else_branch, Block):
                _walk_block(e.else_branch, set(locals_set), True)
            elif e.else_branch is not None:
                _walk_expr(e.else_branch, locals_set, True)
        elif isinstance(e, Block):
            _walk_block(e, set(locals_set), in_cond)
        elif isinstance(e, TupleExpr):
            for el in e.elems:
                _collect_expr_idents(el, escaped_arrays)
                _walk_expr(el, locals_set, in_cond)
        elif isinstance(e, SubSliceExpr):
            if isinstance(e.target, IdentExpr):
                escaped_arrays.add(e.target.name)
            _walk_expr(e.start, locals_set, in_cond)
            _walk_expr(e.end, locals_set, in_cond)
        elif isinstance(e, StructLitExpr):
            for _, fe in e.fields:
                _walk_expr(fe, locals_set, in_cond)
        elif isinstance(e, (TryExpr, MatchExpr, VarArrayNewExpr, VarArrayLitExpr, ChanNewExpr)):
            ineligible.append("side_effect_or_control_flow")

    def _walk_block(blk: Block, locals_set: Set[str], in_cond: bool) -> None:
        cur_locals = set(locals_set)
        for st in blk.stmts:
            if ineligible:
                return
            if isinstance(st, (BreakStmt, ContinueStmt, ReturnStmt, BlockYieldStmt, WhileStmt)):
                ineligible.append("side_effect_or_control_flow")
                return
            if isinstance(st, (ForStmt, ParForStmt)):
                # Nested loop: walk conservatively; disallow fusing loops with inner loops for now
                ineligible.append("nested_loop")
                return
            if isinstance(st, LetStmt):
                if st.init is not None:
                    _walk_expr(st.init, cur_locals, in_cond)
                cur_locals.update(_bind_names(st.bind))
            elif isinstance(st, AssignStmt):
                # Check RHS first
                _walk_expr(st.value, cur_locals, in_cond)
                if isinstance(st.target, IndexExpr) and isinstance(st.target.target, IdentExpr):
                    arr_name = st.target.target.name
                    if arr_name not in cur_locals:
                        desc = _extract_affine_1d(st.target.index, loop_var)
                        if st.op is not None:
                            # Compound assignment reads then writes
                            array_accesses.append((arr_name, False, desc, False))
                        array_accesses.append((arr_name, True, desc, (not in_cond and st.op is None)))
                        _walk_expr(st.target.index, cur_locals, in_cond)
                    else:
                        _walk_expr(st.target.index, cur_locals, in_cond)
                elif isinstance(st.target, IdentExpr):
                    if st.target.name not in cur_locals:
                        if st.target.name in domain_idents or st.target.name == loop_var:
                            ineligible.append("mutates_domain")
                            return
                        if st.op is not None:
                            scalar_reads.add(st.target.name)
                        scalar_writes.add(st.target.name)
                elif isinstance(st.target, FieldExpr):
                    # e.g. s.x[i] = ... or s.x = ...
                    ineligible.append("field_write_in_loop")
                    return
                else:
                    ineligible.append("complex_lvalue")
                    return
            elif isinstance(st, ExprStmt):
                _walk_expr(st.expr, cur_locals, in_cond)
        if blk.tail_expr is not None:
            _walk_expr(blk.tail_expr, cur_locals, in_cond)

    _walk_block(body, {loop_var}, False)

    return _LoopSummary(
        stmt_idx=stmt_idx,
        stmt=stmt,
        kind=kind,
        loop_var=loop_var,
        start=start,
        end=end,
        inclusive=inclusive,
        body=body,
        exec_space=exec_space,
        gpu_index=gpu_index,
        tile=tile,
        halo=halo,
        threads=threads,
        has_no_fuse=False,
        is_fusible=(len(ineligible) == 0),
        ineligible_reason=ineligible[0] if ineligible else "",
        array_accesses=array_accesses,
        scalar_reads=scalar_reads,
        scalar_writes=scalar_writes,
        escaped_arrays=escaped_arrays,
        reduce_expr=reduce_expr,
        reduce_target_var=reduce_target,
        push_written_arrays=push_written_arrays,
    )


# ---------------------------------------------------------------------------
# Exact Farkas Cross-Loop Fusion Legality Prover
# ---------------------------------------------------------------------------


def _domains_match(s1: _LoopSummary, s2: _LoopSummary) -> bool:
    if s1.inclusive != s2.inclusive:
        return False
    if not _expr_struct_eq(s1.start, s2.start) or not _expr_struct_eq(s1.end, s2.end):
        return False
    if s1.kind == "for" and s2.kind == "for":
        return True
    if s1.kind == "par_for" and s2.kind in ("par_for", "par_reduce_stmt"):
        return (
            s1.exec_space == s2.exec_space
            and _expr_struct_eq(s1.gpu_index, s2.gpu_index)
            and _expr_struct_eq(s1.tile, s2.tile)
            and _expr_struct_eq(s1.halo, s2.halo)
            and _expr_struct_eq(s1.threads, s2.threads)
        )
    return False


def _farkas_check_pair_fusible(
    s1: _LoopSummary, s2: _LoopSummary
) -> Tuple[bool, str, Optional[Dict[str, int]]]:
    """Check exact Farkas legality of fusing loop `s1` followed by loop `s2`."""
    if not s1.is_fusible:
        return False, s1.ineligible_reason or "ineligible_loop", None
    if not s2.is_fusible:
        return False, s2.ineligible_reason or "ineligible_loop", None
    if not _domains_match(s1, s2):
        return False, "domain_mismatch", None

    # Disallow cross-loop scalar dependencies (RAW/WAR/WAW on outer scalars)
    if (s1.scalar_writes & (s2.scalar_reads | s2.scalar_writes)) or (
        s2.scalar_writes & s1.scalar_reads
    ):
        return False, "scalar_cross_loop_dependence", None
    if s2.reduce_target_var is not None and (
        s2.reduce_target_var in s1.scalar_reads or s2.reduce_target_var in s1.scalar_writes
    ):
        return False, "scalar_cross_loop_dependence", None

    # Check if any array escaped in non-index position while written in the other loop
    arrs_w1 = {a for a, is_w, _, _ in s1.array_accesses if is_w}
    arrs_w2 = {a for a, is_w, _, _ in s2.array_accesses if is_w}
    if (arrs_w1 & s2.escaped_arrays) or (arrs_w2 & s1.escaped_arrays):
        return False, "escaped_array_aliasing", None

    lo_c = _const_int_expr(s1.start)
    hi_c = _const_int_expr(s1.end)
    if hi_c is not None and s1.inclusive:
        hi_c += 1

    farkas = _get_farkas_solver()
    is_par = s1.kind == "par_for"

    # Pairwise cross-loop dependence check on every array touched in both loops
    for arr1, w1, d1, _ in s1.array_accesses:
        for arr2, w2, d2, _ in s2.array_accesses:
            if arr1 != arr2:
                continue
            if not w1 and not w2:
                continue  # RAR is always legal
            if d1 is None or d2 is None:
                return False, "non_affine_dependence", None
            a1, b1 = d1
            a2, b2 = d2

            if is_par:
                # Parallel fusion requires strictly pointwise coupling: idx1(i) == idx2(j) => i == j
                if a1 == a2 and a1 != 0 and b1 == b2:
                    continue
                return (
                    False,
                    "non_pointwise_par_dependence",
                    {"i": 0, "j": 1},
                )

            # Sequential `for` + `for`:
            # Fusion flips L1(j) and L2(i) whenever lo <= i < j < hi and a1*j + b1 == a2*i + b2.
            # Test feasibility of:
            #   i - j <= -1
            #   -a2*i + a1*j <= b2 - b1
            #   a2*i - a1*j <= b1 - b2
            #   (plus domain bounds when known constants)
            A: List[List[int]] = [
                [1, -1],       # i - j <= -1  (i < j)
                [-a2, a1],     # a1*j - a2*i <= b2 - b1
                [a2, -a1],     # -a1*j + a2*i <= b1 - b2
            ]
            b_vec: List[int] = [
                -1,
                b2 - b1,
                b1 - b2,
            ]
            if lo_c is not None:
                A.append([-1, 0])  # -i <= -lo
                b_vec.append(-lo_c)
            if hi_c is not None:
                A.append([0, 1])   # j <= hi - 1
                b_vec.append(hi_c - 1)

            p_cert, witness_x = farkas.solve_farkas_infeasible(A, b_vec)
            if p_cert is not None:
                # Farkas proved NO negative-distance dependence exists!
                continue

            # Check for GCD integrality (e.g., 2*j - 2*i = 1 has no integer solution)
            g = gcd(abs(a1), abs(a2))
            if g > 1 and (b2 - b1) % g != 0:
                # Exact integer Diophantine infeasibility (no integer solution!)
                continue

            # Otherwise a genuine negative-distance dependence exists!
            cex: Dict[str, int] = {}
            if witness_x is not None and len(witness_x) == 2:
                iv, jv = witness_x[0], witness_x[1]
                if isinstance(iv, Fraction) and iv.denominator == 1 and isinstance(jv, Fraction) and jv.denominator == 1:
                    cex = {"i": int(iv), "j": int(jv)}
                else:
                    # Find small exact integer counterexample
                    base_lo = lo_c if lo_c is not None else 0
                    found_int = False
                    for ii in range(base_lo, base_lo + 16):
                        for jj in range(ii + 1, base_lo + 17):
                            if a1 * jj + b1 == a2 * ii + b2:
                                cex = {"i": ii, "j": jj}
                                found_int = True
                                break
                        if found_int:
                            break
            return False, "negative_distance_dependence", cex or None

    return True, "farkas_proved", None


# ---------------------------------------------------------------------------
# Dead-Temp Array Contraction & Resource-Bounded Partitioning (P0/P1/P2)
# ---------------------------------------------------------------------------


def _is_pure_array_init(expr: Optional[Expr]) -> bool:
    if expr is None or isinstance(expr, UninitExpr):
        return True
    if isinstance(expr, ArrayRepeatExpr):
        return isinstance(expr.value, LitExpr)
    if isinstance(expr, ArrayFillExpr):
        return (
            not expr.prefix
            and not expr.entries
            and (expr.fill is None or isinstance(expr.fill, LitExpr))
        )
    if isinstance(expr, VarArrayNewExpr):
        return True
    return False


def _find_contractable_temps(
    block: Block,
    group_summaries: Sequence[_LoopSummary],
    tc: TypeCheckResult,
) -> List[ContractedTemp]:
    """Identify block-local arrays that are strictly pointwise temps inside `group_summaries` and dead outside."""
    if not group_summaries:
        return []
    start_idx = group_summaries[0].stmt_idx
    end_idx = group_summaries[-1].stmt_idx + 1
    primary_var = group_summaries[0].loop_var

    # Candidate local array declarations in this block strictly before start_idx
    cand_decls: Dict[str, Tuple[int, LetStmt, Type]] = {}
    for idx in range(start_idx):
        st = block.stmts[idx]
        if isinstance(st, LetStmt) and isinstance(st.bind, IdentBind):
            bty = tc.bind_types.get(id(st.bind))
            if isinstance(bty, (FixedArrayTy, VarArrayTy)) and _is_pure_array_init(st.init):
                cand_decls[st.bind.name] = (idx, st, bty.elem)

    if not cand_decls:
        return []

    # Collect all identifier references OUTSIDE [start_idx, end_idx) in this block
    outside_refs_after: Set[str] = set()
    for idx in range(end_idx, len(block.stmts)):
        _collect_stmt_idents(block.stmts[idx], outside_refs_after)
    _collect_expr_idents(block.tail_expr, outside_refs_after)

    contracted: List[ContractedTemp] = []
    for arr_name, (decl_idx, decl_stmt, elem_ty) in cand_decls.items():
        if arr_name in outside_refs_after:
            continue
        # Must not be referenced between decl_idx + 1 and start_idx
        between_refs: Set[str] = set()
        for idx in range(decl_idx + 1, start_idx):
            _collect_stmt_idents(block.stmts[idx], between_refs)
        if arr_name in between_refs:
            continue

        # Must not escape inside the group
        if any(arr_name in s.escaped_arrays for s in group_summaries):
            continue

        # If written via `push`, verify trap-preservation: empty VarArrayNewExpr with cap >= end
        push_loops = [s for s in group_summaries if arr_name in s.push_written_arrays]
        if push_loops:
            if len(push_loops) != 1:
                continue
            if not isinstance(decl_stmt.init, VarArrayNewExpr):
                continue
            cap_c = _const_int_expr(decl_stmt.init.cap)
            lo_c = _const_int_expr(push_loops[0].start)
            hi_c = _const_int_expr(push_loops[0].end)
            if cap_c is None or lo_c != 0 or hi_c is None or hi_c < 0 or hi_c > cap_c:
                continue

        # Inspect all accesses to arr_name in iteration order across the group:
        # Must be strictly pointwise (a=1, b=0), must have an unconditional write BEFORE first read,
        # and must actually be both written and read inside the group.
        seen_uncond_write = False
        seen_read = False
        all_pointwise = True
        for s in group_summaries:
            for a_name, is_w, desc, is_uncond_w in s.array_accesses:
                if a_name != arr_name:
                    continue
                if desc != (1, 0):
                    all_pointwise = False
                    break
                if is_w:
                    if is_uncond_w:
                        seen_uncond_write = True
                else:
                    if not seen_uncond_write:
                        # Reading before unconditional write (depends on initial array contents)
                        all_pointwise = False
                        break
                    seen_read = True
            if not all_pointwise:
                break

        if all_pointwise and seen_uncond_write and seen_read:
            eb = max(1, c_size_estimate(elem_ty, tc.enums, tc.structs))
            contracted.append(
                ContractedTemp(
                    var_name=arr_name,
                    decl_stmt_id=id(decl_stmt),
                    elem_ty=elem_ty,
                    elem_bytes=eb,
                    loop_var=primary_var,
                )
            )
    return contracted


def _array_elem_bytes(arr_name: str, summaries: Sequence[_LoopSummary], tc: TypeCheckResult) -> int:
    """Estimate element byte size of an array referenced in `summaries`."""
    for s in summaries:
        stack: List[Any] = [s.body]
        while stack:
            node = stack.pop()
            if isinstance(node, IndexExpr) and isinstance(node.target, IdentExpr) and node.target.name == arr_name:
                ty = tc.type_of(node)
                sz = c_size_estimate(ty, tc.enums, tc.structs)
                if sz > 0:
                    return sz
            elif isinstance(node, Block):
                stack.extend(node.stmts)
                if node.tail_expr is not None:
                    stack.append(node.tail_expr)
            elif isinstance(node, AssignStmt):
                stack.append(node.target)
                stack.append(node.value)
            elif isinstance(node, LetStmt) and node.init is not None:
                stack.append(node.init)
            elif isinstance(node, ExprStmt):
                stack.append(node.expr)
            elif isinstance(node, BinExpr):
                stack.append(node.left)
                stack.append(node.right)
            elif isinstance(node, UnaryExpr):
                stack.append(node.operand)
            elif isinstance(node, CastExpr):
                stack.append(node.expr)
            elif isinstance(node, CallExpr):
                stack.extend(node.args)
            elif isinstance(node, TernaryExpr):
                stack.append(node.cond)
                stack.append(node.then_expr)
                stack.append(node.else_expr)
    return 4


def _eval_group_cost(
    block: Block,
    group_summaries: Sequence[_LoopSummary],
    tc: TypeCheckResult,
) -> Tuple[int, int, List[str], List[ContractedTemp]]:
    """Compute `(dram_before, dram_after, live_streams, contracted_temps)` with exact integer bytes."""
    contracted = _find_contractable_temps(block, group_summaries, tc)
    contracted_names = {c.var_name for c in contracted}

    # Unfused DRAM bytes per element: sum over each individual loop of distinct (arr, r/w) traffic
    # (write-allocate RFO counted as 2*elem_bytes for write or 1*elem_bytes for read;
    # here we count honest architectural traffic: each distinct array read = 1*B, each distinct array write = 1*B,
    # so writing+reading a dead temp costs 2*B unfused and 0*B fused!)
    dram_before = 0
    for s in group_summaries:
        touched_r = {a for a, is_w, _, _ in s.array_accesses if not is_w}
        touched_w = {a for a, is_w, _, _ in s.array_accesses if is_w}
        for a in touched_r:
            dram_before += _array_elem_bytes(a, (s,), tc)
        for a in touched_w:
            dram_before += _array_elem_bytes(a, (s,), tc)

    # Fused DRAM bytes per element: contracted temps cost 0 B; distinct remaining arrays read/written once
    fused_r: Set[str] = set()
    fused_w: Set[str] = set()
    for s in group_summaries:
        for a, is_w, _, _ in s.array_accesses:
            if a in contracted_names:
                continue
            if is_w:
                fused_w.add(a)
            else:
                fused_r.add(a)
    live_streams = sorted(fused_r | fused_w)
    dram_after = 0
    for a in fused_r:
        dram_after += _array_elem_bytes(a, group_summaries, tc)
    for a in fused_w:
        dram_after += _array_elem_bytes(a, group_summaries, tc)

    return dram_before, dram_after, live_streams, contracted


def _build_fusion_incidence_graph(run: Sequence[_LoopSummary]) -> SimpleGraph:
    """Build bipartite loop-array incidence graph for Bridge 04 Bramble/TD dispatch (avoids clique gap)."""
    m = len(run)
    arrays = sorted({a for s in run for a, _, _, _ in s.array_accesses})
    arr_to_idx = {a: m + idx for idx, a in enumerate(arrays)}
    edges: List[Tuple[int, int]] = []
    for i, summ in enumerate(run):
        seen_arrs: Set[str] = set()
        for a, _, _, _ in summ.array_accesses:
            if a not in seen_arrs:
                seen_arrs.add(a)
                edges.append((i, arr_to_idx[a]))
    return SimpleGraph.from_edges(m + len(arrays), edges)


def _extract_spans_from_lfp_term(term: Optional[ExtractedTerm]) -> Tuple[Tuple[int, int], ...]:
    """Walk an acyclic Bellman LFP extracted fusion plan term to recover ordered spans `(s, e)`."""
    if term is None:
        return ()
    spans: List[Tuple[int, int]] = []
    cur: Optional[ExtractedTerm] = term
    while cur is not None:
        if cur.op == "fuse_span" and isinstance(cur.payload, tuple) and len(cur.payload) == 2:
            s_idx, e_idx = cur.payload
            spans.append((int(s_idx), int(e_idx)))
            cur = cur.children[0] if cur.children else None
        elif cur.op == "empty_plan":
            break
        elif cur.children:
            cur = cur.children[0]
        else:
            break
    spans.reverse()
    return tuple(spans)


def _certify_run_with_egraph(
    fn_name: str,
    run: Sequence[_LoopSummary],
    legal_span: Sequence[Sequence[bool]],
    span_info: Mapping[Tuple[int, int], Tuple[int, int, List[str], List[ContractedTemp]]],
    r_max: int,
) -> FusionRunEGraphCert:
    """Certify a fusible loop run with Bridge 04 Bramble/TD dispatch + Bridge 08 cyclic Bellman LFP."""
    m = len(run)
    inc_graph = _build_fusion_incidence_graph(run)
    width_thresh = min(max(1, r_max), 4)
    dispatch_res = dispatch_egraph_extraction(
        inc_graph,
        width_threshold=width_thresh,
        domain_size=2,
        include_chip_sweep=True,
    )

    # Build a cyclic Fusion Plan E-Graph where e-class prefix_cls[e] represents all legal
    # fusion partitions of run[0:e], with exact additive cost = dram_after * (m + 1) + 1.
    cost_scale = m + 1
    eg = EGraph()
    prefix_cls: Dict[int, int] = {0: eg.add_node("empty_plan", (), self_cost=0)}
    for e in range(1, m + 1):
        cls_e: Optional[int] = None
        for s in range(e):
            if not legal_span[s][e]:
                continue
            _, dram_after, _, _ = span_info[(s, e)]
            node_cost = dram_after * cost_scale + 1
            if cls_e is None:
                cls_e = eg.add_node(
                    "fuse_span",
                    (prefix_cls[s],),
                    self_cost=node_cost,
                    payload=(s, e),
                )
            else:
                cls_e = eg.add_node_to_class(
                    cls_e,
                    "fuse_span",
                    (prefix_cls[s],),
                    self_cost=node_cost,
                    payload=(s, e),
                )
        if cls_e is None:
            raise RuntimeError(f"internal error: prefix {e} unreachable in fusion E-graph")
        prefix_cls[e] = cls_e

    # Add cyclic identity equivalence `fuse_id(plan) <-> plan` and saturate (exercises cycle-safe LFP!)
    root_cls = prefix_cls[m]
    eg.add_node_to_class(root_cls, "fuse_id", (root_cls,), self_cost=1)
    eg.saturate(default_loop_fusion_rules(), max_iters=4)

    lfp_res = extract_acyclic_lfp(eg, root_cls)
    term_ok = False
    if lfp_res.term is not None:
        term_ok, _ = verify_extracted_term(eg, root_cls, lfp_res.term)
    amort_ok, _ = verify_amortized_sim_cert(lfp_res.amortized_cert)
    extracted_spans = _extract_spans_from_lfp_term(lfp_res.term)

    return FusionRunEGraphCert(
        fn_name=fn_name,
        run_stmt_range=(run[0].stmt_idx, run[-1].stmt_idx + 1),
        dispatch=dispatch_res,
        lfp_extraction=lfp_res,
        extracted_spans=extracted_spans,
        extracted_term_verified=term_ok,
        amortized_cert_verified=amort_ok,
    )


def _partition_fusible_run(
    fn_name: str,
    block: Block,
    run: List[_LoopSummary],
    tc: TypeCheckResult,
    r_max: int,
    rejections: List[FusionRejection],
    egraph_certs: Optional[List[FusionRunEGraphCert]] = None,
) -> List[FusedLoopGroup]:
    """Partition a contiguous run of loops using E-Graph P0/P1/P2 Pareto DP + Bridge 04/08 certification."""
    m = len(run)
    if m < 2:
        return []

    # Precompute pairwise legality matrix: legal_span[s][e] is True iff run[s:e] can be fused
    # Note: a trailing par_reduce_stmt can only be the LAST element of a group.
    legal_span: List[List[bool]] = [[False] * (m + 1) for _ in range(m)]
    span_info: Dict[Tuple[int, int], Tuple[int, int, List[str], List[ContractedTemp]]] = {}

    for s in range(m):
        legal_span[s][s + 1] = True  # P0: singleton identity
        span_info[(s, s + 1)] = _eval_group_cost(block, run[s : s + 1], tc)
        if run[s].kind == "par_reduce_stmt":
            continue  # Cannot fuse a loop AFTER a par_reduce_stmt
        for e in range(s + 2, m + 1):
            # Check new loop run[e-1] against every earlier loop run[k] in [s, e-1)
            ok = True
            for k in range(s, e - 1):
                if run[k].kind == "par_reduce_stmt":
                    ok = False
                    break
                pair_ok, reason, cex = _farkas_check_pair_fusible(run[k], run[e - 1])
                if not pair_ok:
                    ok = False
                    if e == s + 2:
                        rejections.append(
                            FusionRejection(
                                fn_name=fn_name,
                                stmt_indices=(run[k].stmt_idx, run[e - 1].stmt_idx),
                                reason=reason,
                                counterexample=cex,
                            )
                        )
                    break
            if not ok:
                break
            cost_info = _eval_group_cost(block, run[s:e], tc)
            _, _, streams, contracted = cost_info
            # Push soundness gate: any array pushed in run[s:e] that is also accessed
            # by another loop in run[s:e] MUST be contracted (empty VarArray, cap >= end,
            # single push loop, pointwise reads after push); otherwise fusing would either
            # interleave pushes or misalign push indices on a non-empty VarArray.
            contracted_names = {c.var_name for c in contracted}
            push_conflict = False
            for p_idx in range(s, e):
                for p_arr in run[p_idx].push_written_arrays:
                    if p_arr in contracted_names:
                        continue
                    for o_idx in range(s, e):
                        if o_idx == p_idx:
                            continue
                        other = run[o_idx]
                        if (
                            p_arr in other.push_written_arrays
                            or p_arr in other.escaped_arrays
                            or any(a[0] == p_arr for a in other.array_accesses)
                        ):
                            push_conflict = True
                            break
                    if push_conflict:
                        break
                if push_conflict:
                    break
            if push_conflict:
                if e == s + 2:
                    rejections.append(
                        FusionRejection(
                            fn_name=fn_name,
                            stmt_indices=(run[s].stmt_idx, run[e - 1].stmt_idx),
                            reason="push_order_or_non_empty_vararray",
                        )
                    )
                continue
            # Rule P2: resource-infeasible prune (live streams > R_max)
            if len(streams) > r_max:
                if e == s + 2:
                    rejections.append(
                        FusionRejection(
                            fn_name=fn_name,
                            stmt_indices=(run[s].stmt_idx, run[e - 1].stmt_idx),
                            reason="resource_cap_exceeded",
                        )
                    )
                continue
            legal_span[s][e] = True
            span_info[(s, e)] = cost_info

    # Bridge 04 (Bramble/TD dispatch) + Bridge 08 (cyclic Bellman LFP optimal plan extraction)
    eg_cert = _certify_run_with_egraph(fn_name, run, legal_span, span_info, r_max)
    if egraph_certs is not None:
        egraph_certs.append(eg_cert)

    # DP with P1 Pareto frontier pruning:
    # frontier[i] = list of (total_dram_after, num_groups, max_streams, partition_list)
    frontier: List[List[Tuple[int, int, int, List[Tuple[int, int]]]]] = [[] for _ in range(m + 1)]
    frontier[0] = [(0, 0, 0, [])]

    for e in range(1, m + 1):
        cands: List[Tuple[int, int, int, List[Tuple[int, int]]]] = []
        for s in range(e):
            if not legal_span[s][e]:
                continue
            _, dram_after, streams, _ = span_info[(s, e)]
            n_streams = len(streams)
            for prev_dram, prev_grps, prev_max_s, prev_part in frontier[s]:
                cands.append(
                    (
                        prev_dram + dram_after,
                        prev_grps + 1,
                        max(prev_max_s, n_streams),
                        prev_part + [(s, e)],
                    )
                )
        # Rule P1: Pareto prune dominated states (higher or equal on all 3 objectives)
        cands.sort(key=lambda x: (x[0], x[1], x[2]))
        pruned: List[Tuple[int, int, int, List[Tuple[int, int]]]] = []
        for c in cands:
            dominated = False
            for p in pruned:
                if p[0] <= c[0] and p[1] <= c[1] and p[2] <= c[2]:
                    dominated = True
                    break
            if not dominated:
                pruned.append(c)
        frontier[e] = pruned

    if not frontier[m]:
        return []
    # Optimal partition: minimum DRAM bytes, then fewest groups (barriers), then fewest streams
    dp_dram, dp_groups, _, best_part = frontier[m][0]
    expected_lfp_cost = dp_dram * (m + 1) + dp_groups
    if eg_cert.lfp_extraction.optimal_cost != expected_lfp_cost:
        raise RuntimeError(
            f"Bridge 08 LFP/Pareto optimality mismatch in {fn_name}: "
            f"lfp={eg_cert.lfp_extraction.optimal_cost} != dp={expected_lfp_cost}"
        )
    if not eg_cert.extracted_term_verified or not eg_cert.amortized_cert_verified:
        raise RuntimeError(f"Bridge 08 extraction or amortized certificate failed verification in {fn_name}")
    out_groups: List[FusedLoopGroup] = []
    for s, e in best_part:
        if e - s < 2:
            continue
        sub = run[s:e]
        dram_before, dram_after, streams, contracted = span_info[(s, e)]
        # Collect any interleaved pure scalar LetStmts between sub[0] and sub[-1]
        sub_indices = {x.stmt_idx for x in sub}
        pre_stmts_list: List[Stmt] = []
        for mid_i in range(sub[0].stmt_idx, sub[-1].stmt_idx):
            if mid_i not in sub_indices:
                pre_stmts_list.append(block.stmts[mid_i])
        has_red = sub[-1].kind == "par_reduce_stmt"
        if has_red:
            g_kind = "par_for_reduce"
            loop_stmts = tuple(x.stmt for x in sub[:-1])
            red_stmt: Optional[Stmt] = sub[-1].stmt
            red_expr: Optional[ParReduceExpr] = sub[-1].reduce_expr
        elif sub[0].kind == "par_for":
            g_kind = "par_for"
            loop_stmts = tuple(x.stmt for x in sub)
            red_stmt = None
            red_expr = None
        else:
            g_kind = "for"
            loop_stmts = tuple(x.stmt for x in sub)
            red_stmt = None
            red_expr = None
        out_groups.append(
            FusedLoopGroup(
                fn_name=fn_name,
                block_id=id(block),
                start_stmt_idx=sub[0].stmt_idx,
                end_stmt_idx=sub[-1].stmt_idx + 1,
                kind=g_kind,
                loop_stmts=loop_stmts,
                trailing_reduce_stmt=red_stmt,
                trailing_reduce_expr=red_expr,
                contracted_temps=tuple(contracted),
                live_streams=tuple(streams),
                dram_bytes_before_per_elem=dram_before,
                dram_bytes_after_per_elem=dram_after,
                farkas_proved=True,
                pre_stmts=tuple(pre_stmts_list),
            )
        )
    return out_groups


# ---------------------------------------------------------------------------
# Block / Function Walker
# ---------------------------------------------------------------------------


def _is_hoistable_interleaved_scalar_let(
    st: Stmt, run: Sequence[_LoopSummary], tc: TypeCheckResult
) -> bool:
    """True iff `st` is a pure scalar `let x := const;` independent of all preceding loops in `run`."""
    if not (isinstance(st, LetStmt) and isinstance(st.bind, IdentBind) and st.init is not None):
        return False
    bty = tc.bind_types.get(id(st.bind))
    if not isinstance(bty, PrimTy):
        return False
    if not isinstance(st.init, LitExpr):
        return False
    nm = st.bind.name
    for s in run:
        dom_ids: Set[str] = set()
        _collect_expr_idents(s.start, dom_ids)
        _collect_expr_idents(s.end, dom_ids)
        if (
            nm == s.loop_var
            or nm in s.scalar_reads
            or nm in s.scalar_writes
            or nm in dom_ids
            or nm in s.escaped_arrays
            or nm in s.push_written_arrays
            or any(a[0] == nm for a in s.array_accesses)
        ):
            return False
    return True


def _analyze_block(
    fn_name: str,
    block: Block,
    tc: TypeCheckResult,
    r_max: int,
    groups: List[FusedLoopGroup],
    rejections: List[FusionRejection],
    egraph_certs: List[FusionRunEGraphCert],
    pure_fns: Optional[Set[str]] = None,
) -> None:
    # Collect contiguous runs of loops/par-reduces in block.stmts
    n = len(block.stmts)
    idx = 0
    while idx < n:
        summ = _summarize_loop(idx, block.stmts[idx], tc, pure_fns)
        if summ is None:
            # Still recurse into nested blocks inside control-flow statements
            _recurse_stmt(fn_name, block.stmts[idx], tc, r_max, groups, rejections, egraph_certs, pure_fns)
            idx += 1
            continue
        run: List[_LoopSummary] = [summ]
        j = idx + 1
        while j < n:
            nxt = _summarize_loop(j, block.stmts[j], tc, pure_fns)
            if nxt is not None:
                run.append(nxt)
                j += 1
                continue
            # Allow hoisting a pure scalar constant `let acc := 0;` between fusible loops
            if (
                _is_hoistable_interleaved_scalar_let(block.stmts[j], run, tc)
                and j + 1 < n
                and _summarize_loop(j + 1, block.stmts[j + 1], tc, pure_fns) is not None
            ):
                j += 1
                continue
            break
        if len(run) >= 2:
            # Record explicit rejections for #[no_fuse] adjacent pairs
            for k in range(len(run) - 1):
                if run[k].has_no_fuse or run[k + 1].has_no_fuse:
                    rejections.append(
                        FusionRejection(
                            fn_name=fn_name,
                            stmt_indices=(run[k].stmt_idx, run[k + 1].stmt_idx),
                            reason="no_fuse_attr",
                        )
                    )
            # Split run into fusible sub-runs (skipping ineligible/no_fuse items)
            sub_start = 0
            while sub_start < len(run):
                if not run[sub_start].is_fusible:
                    sub_start += 1
                    continue
                sub_end = sub_start + 1
                while sub_end < len(run) and run[sub_end].is_fusible:
                    sub_end += 1
                if sub_end - sub_start >= 2:
                    groups.extend(
                        _partition_fusible_run(
                            fn_name,
                            block,
                            run[sub_start:sub_end],
                            tc,
                            r_max,
                            rejections,
                            egraph_certs,
                        )
                    )
                sub_start = sub_end
        # Recurse into loop bodies for any inner block fusion opportunities
        for item in run:
            _analyze_block(fn_name, item.body, tc, r_max, groups, rejections, egraph_certs, pure_fns)
        idx = j

    if block.tail_expr is not None:
        _recurse_expr(fn_name, block.tail_expr, tc, r_max, groups, rejections, egraph_certs, pure_fns)


def _recurse_stmt(
    fn_name: str,
    st: Stmt,
    tc: TypeCheckResult,
    r_max: int,
    groups: List[FusedLoopGroup],
    rejections: List[FusionRejection],
    egraph_certs: List[FusionRunEGraphCert],
    pure_fns: Optional[Set[str]] = None,
) -> None:
    if isinstance(st, WhileStmt):
        _analyze_block(fn_name, st.body, tc, r_max, groups, rejections, egraph_certs, pure_fns)
    elif isinstance(st, ExprStmt):
        _recurse_expr(fn_name, st.expr, tc, r_max, groups, rejections, egraph_certs, pure_fns)
    elif isinstance(st, LetStmt) and st.init is not None:
        _recurse_expr(fn_name, st.init, tc, r_max, groups, rejections, egraph_certs, pure_fns)
    elif isinstance(st, AssignStmt):
        _recurse_expr(fn_name, st.value, tc, r_max, groups, rejections, egraph_certs, pure_fns)
    elif isinstance(st, ReturnStmt) and st.value is not None:
        _recurse_expr(fn_name, st.value, tc, r_max, groups, rejections, egraph_certs, pure_fns)


def _recurse_expr(
    fn_name: str,
    expr: Expr,
    tc: TypeCheckResult,
    r_max: int,
    groups: List[FusedLoopGroup],
    rejections: List[FusionRejection],
    egraph_certs: List[FusionRunEGraphCert],
    pure_fns: Optional[Set[str]] = None,
) -> None:
    if isinstance(expr, Block):
        _analyze_block(fn_name, expr, tc, r_max, groups, rejections, egraph_certs, pure_fns)
    elif isinstance(expr, IfExpr):
        _analyze_block(fn_name, expr.then_block, tc, r_max, groups, rejections, egraph_certs, pure_fns)
        if isinstance(expr.else_branch, Block):
            _analyze_block(fn_name, expr.else_branch, tc, r_max, groups, rejections, egraph_certs, pure_fns)
        elif expr.else_branch is not None:
            _recurse_expr(fn_name, expr.else_branch, tc, r_max, groups, rejections, egraph_certs, pure_fns)
    elif isinstance(expr, (RegionExpr, RawBlockExpr, ComptimeBlockExpr)):
        _analyze_block(fn_name, expr.body, tc, r_max, groups, rejections, egraph_certs, pure_fns)
    elif isinstance(expr, MatchExpr):
        for arm in expr.arms:
            _recurse_expr(fn_name, arm.body, tc, r_max, groups, rejections, egraph_certs, pure_fns)


def analyze_loop_fusion(
    prog: Program,
    tc: TypeCheckResult,
    qr: Optional[QttRegionReport] = None,
    *,
    target_arch: str = "x86_64",
    r_max: Optional[int] = None,
) -> LoopFusionReport:
    """Run Wall 1A inter-loop fusion & dead-temp array contraction analysis."""
    _ = qr  # Reserved for future region-interval cross-checks
    eff_r_max = (
        r_max
        if r_max is not None
        else (DEFAULT_R_MAX_ARM64 if target_arch == "aarch64" else DEFAULT_R_MAX_X86)
    )
    groups: List[FusedLoopGroup] = []
    rejections: List[FusionRejection] = []
    egraph_certs: List[FusionRunEGraphCert] = []
    pure_fns = _collect_pure_scalar_fns(prog, tc)

    for item in prog.items:
        if isinstance(item, FnDef):
            _analyze_block(item.name, item.body, tc, eff_r_max, groups, rejections, egraph_certs, pure_fns)

    groups_by_block: Dict[int, Dict[int, FusedLoopGroup]] = {}
    elided_let_ids: Set[int] = set()
    for g in groups:
        groups_by_block.setdefault(g.block_id, {})[g.start_stmt_idx] = g
        for ct in g.contracted_temps:
            elided_let_ids.add(ct.decl_stmt_id)

    return LoopFusionReport(
        groups=tuple(groups),
        rejections=tuple(rejections),
        groups_by_block=groups_by_block,
        elided_let_ids=elided_let_ids,
        r_max=eff_r_max,
        egraph_certs=tuple(egraph_certs),
    )


__all__ = [
    "DEFAULT_R_MAX_X86",
    "DEFAULT_R_MAX_ARM64",
    "ContractedTemp",
    "FusedLoopGroup",
    "FusionRejection",
    "FusionRunEGraphCert",
    "LoopFusionReport",
    "analyze_loop_fusion",
]
