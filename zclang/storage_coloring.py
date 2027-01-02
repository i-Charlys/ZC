"""Pass 3: O(I) Storage-Coloring Inference & FBIP Reuse Analysis (`docs/syntax.md`).

Directly mirrors:
  - Brick 3 (`csrc/zc_inplace_mutation.h`): `ZcFbipSlab`, `ZC_IM_CELL_BYTES = 24`
  - Brick 6 (`csrc/zc_bipolar_zipper_logaara.h`): `zc_bip_overlaps`, `zc_bip_2color_intervals`, `ZcRingBuf`
  - `csrc/zc_packed_compact.h`: `ZcPackBuffer` (`PACKED_COMPACT` when chi(O(I)) > 2)
  - `csrc/zc_vm_graph.h`: `ZcVmGraph` (`VM_LANE` for Tier-1 virtual memory growth)
"""

from __future__ import annotations

from collections import deque
from dataclasses import dataclass
from enum import Enum
from typing import Any, Dict, List, Optional, Set, Tuple

from zclang.ast import (
    ArrayFillExpr,
    ArrayLitExpr,
    ArrayRepeatExpr,
    AssignStmt,
    Attr,
    BinExpr,
    Block,
    BlockYieldStmt,
    CallExpr,
    CastExpr,
    ChainedCmpExpr,
    ChanNewExpr,
    ClosureExpr,
    CtorPat,
    Expr,
    ExprStmt,
    FnDef,
    ForStmt,
    IdentExpr,
    IfExpr,
    IndexExpr,
    FieldExpr,
    LetStmt,
    LitExpr,
    MatchExpr,
    ParForStmt,
    ParReduceExpr,
    ParallelExpr,
    PathExpr,
    Pattern,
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
    TupleExpr,
    TupleIndexExpr,
    UnaryExpr,
    UninitExpr,
    VarArrayLitExpr,
    VarArrayNewExpr,
    VarPat,
    WhileStmt,
    WildcardPat,
)
from zclang.errors import Diagnostic, SourceSpan, ZcError
from zclang.qtt_regions import FbipCandidate, FnQttRegionInfo, IntervalInfo, QttRegionReport
from zclang.phase_cycle import with_phase_fns
from zclang.typesys import (
    ZC_IM_CELL_BYTES,
    ChanTy,
    EnumTy,
    FnTy,
    Mult,
    OpaqueTy,
    OptionTy,
    PrimTy,
    PtrTy,
    ResultTy,
    SliceTy,
    StructTy,
    TupleTy,
    Type,
    TypeCheckResult,
    VarArrayTy,
    c_size_estimate,
    contains_slice_type,
    is_copyable_value,
    is_scalar,
    is_simd_type,
)


_VALID_STORAGE_HINTS = frozenset({"lifo", "bipolar", "ring", "packed", "vm", "fbip"})


# ---------------------------------------------------------------------------
# Public Enum & Dataclasses (consumed by M4 `codegen_c11.py` & `--dump-analysis`)
# ---------------------------------------------------------------------------


class StorageClass(str, Enum):
    """Inferred certified C11 runtime storage class for a ZcLang variable."""

    LIFO = "LIFO"
    BIPOLAR = "BIPOLAR"
    BIPOLAR_LANE = "BIPOLAR_LANE"
    RING = "RING"
    PACKED_COMPACT = "PACKED_COMPACT"
    VM_LANE = "VM_LANE"
    CHANNEL = "CHANNEL"
    FBIP_SLAB = "FBIP_SLAB"
    CLOSURE_ARENA = "CLOSURE_ARENA"
    SCALAR = "SCALAR"

    def __str__(self) -> str:
        return self.value


@dataclass(frozen=True)
class OverlapEdge:
    """Undirected edge in the interval overlap graph O(I)."""

    var_a: str
    var_b: str

    def to_json_dict(self) -> Dict[str, str]:
        return {"var_a": self.var_a, "var_b": self.var_b}


@dataclass(frozen=True)
class VarStorageDecision:
    """Complete storage-coloring decision for a single tracked binding/allocation."""

    var_id: int
    name: str
    fn_name: str
    storage_class: StorageClass
    bipolar_side: Optional[int]  # 0 = LEFT, 1 = RIGHT, None otherwise
    region_depth: int
    hoisted_to_caller: bool
    elem_c_size: int
    static_cap: Optional[int]
    birth: int
    death: int
    component_id: int
    rationale: str
    bipolar_lane: Optional[int] = None  # 0..7 for BIPOLAR_LANE, None otherwise

    def to_json_dict(self) -> Dict[str, Any]:
        return {
            "var_id": self.var_id,
            "name": self.name,
            "fn_name": self.fn_name,
            "storage_class": self.storage_class.value,
            "bipolar_lane": self.bipolar_lane,
            "bipolar_side": self.bipolar_side,
            "region_depth": self.region_depth,
            "hoisted_to_caller": self.hoisted_to_caller,
            "elem_c_size": self.elem_c_size,
            "static_cap": self.static_cap,
            "birth": self.birth,
            "death": self.death,
            "component_id": self.component_id,
            "rationale": self.rationale,
        }


@dataclass(frozen=True)
class FbipArmDecision:
    """Per-arm FBIP in-place reuse vs shared fallback decision for `MatchExpr`."""

    match_expr_id: int
    arm_index: int
    ctor_name: str
    scrutinee_name: str
    is_reuse: bool
    is_shared_fallback: bool
    rationale: str

    def to_json_dict(self) -> Dict[str, Any]:
        return {
            "match_expr_id": self.match_expr_id,
            "arm_index": self.arm_index,
            "ctor_name": self.ctor_name,
            "scrutinee_name": self.scrutinee_name,
            "is_reuse": self.is_reuse,
            "is_shared_fallback": self.is_shared_fallback,
            "rationale": self.rationale,
        }


@dataclass(frozen=True)
class FnStorageReport:
    """Per-function O(I) overlap graph, 2-coloring, storage decisions, and FBIP report."""

    fn_name: str
    decisions: Dict[str, VarStorageDecision]
    interval_order: List[str]
    overlap_edges: List[OverlapEdge]
    components: List[Dict[str, Any]]
    fbip_decisions: Dict[int, List[FbipArmDecision]]
    uses_packed_compact: bool
    uses_vm_graph: bool
    uses_fbip_slab: bool
    uses_multi_bipolar: bool = False
    max_bipolar_lanes: int = 0
    warnings: Tuple[Diagnostic, ...] = ()

    def to_json_dict(self) -> Dict[str, Any]:
        return {
            "fn_name": self.fn_name,
            "interval_order": list(self.interval_order),
            "decisions": {k: v.to_json_dict() for k, v in self.decisions.items()},
            "overlap_edges": [e.to_json_dict() for e in self.overlap_edges],
            "components": list(self.components),
            "fbip_decisions": {
                str(mid): [arm.to_json_dict() for arm in arms]
                for mid, arms in self.fbip_decisions.items()
            },
            "uses_packed_compact": self.uses_packed_compact,
            "uses_vm_graph": self.uses_vm_graph,
            "uses_fbip_slab": self.uses_fbip_slab,
            "uses_multi_bipolar": self.uses_multi_bipolar,
            "max_bipolar_lanes": self.max_bipolar_lanes,
        }


@dataclass(frozen=True)
class StorageColorReport:
    """Complete Pass 3 storage-coloring & FBIP report for a ZcLang program."""

    functions: Dict[str, FnStorageReport]
    warnings: Tuple[Diagnostic, ...] = ()

    def to_json_dict(self) -> Dict[str, Any]:
        return {
            "functions": {
                fn_name: fn_rep.to_json_dict()
                for fn_name, fn_rep in self.functions.items()
            }
        }


# ---------------------------------------------------------------------------
# AST Indexing & FBIP / Metadata Helpers
# ---------------------------------------------------------------------------


def _index_program_nodes(prog: Program) -> Tuple[Dict[int, Expr], Dict[int, MatchExpr]]:
    """Build object-id lookup maps for expressions and `MatchExpr` nodes in `prog`."""
    exprs: Dict[int, Expr] = {}
    matches: Dict[int, MatchExpr] = {}

    def _walk_stmt(stmt: Stmt) -> None:
        if isinstance(stmt, LetStmt):
            if stmt.init is not None:
                _walk_expr(stmt.init)
        elif isinstance(stmt, BlockYieldStmt):
            if stmt.value is not None:
                _walk_expr(stmt.value)
        elif isinstance(stmt, AssignStmt):
            _walk_expr(stmt.target)
            _walk_expr(stmt.value)
        elif isinstance(stmt, WhileStmt):
            for ci in stmt.cond_inits:
                _walk_expr(ci.init)
            _walk_expr(stmt.cond)
            _walk_expr(stmt.body)
        elif isinstance(stmt, (ForStmt, ParForStmt)):
            _walk_expr(stmt.start)
            _walk_expr(stmt.end)
            _walk_expr(stmt.body)
        elif isinstance(stmt, ReturnStmt):
            if stmt.value is not None:
                _walk_expr(stmt.value)
        elif isinstance(stmt, ExprStmt):
            _walk_expr(stmt.expr)

    def _walk_expr(expr: Expr) -> None:
        exprs[id(expr)] = expr
        if isinstance(expr, Block):
            for st in expr.stmts:
                _walk_stmt(st)
            if expr.tail_expr is not None:
                _walk_expr(expr.tail_expr)
        elif isinstance(expr, RegionExpr):
            _walk_expr(expr.body)
        elif isinstance(expr, RawBlockExpr):
            _walk_expr(expr.body)
        elif isinstance(expr, ChainedCmpExpr):
            for opnd in expr.operands:
                _walk_expr(opnd)
        elif isinstance(expr, TernaryExpr):
            _walk_expr(expr.cond)
            _walk_expr(expr.then_expr)
            _walk_expr(expr.else_expr)
        elif isinstance(expr, SizeofExpr):
            pass
        elif isinstance(expr, IfExpr):
            for ci in expr.cond_inits:
                _walk_expr(ci.init)
            _walk_expr(expr.cond)
            _walk_expr(expr.then_block)
            if expr.else_branch is not None:
                _walk_expr(expr.else_branch)
        elif isinstance(expr, MatchExpr):
            matches[id(expr)] = expr
            _walk_expr(expr.scrutinee)
            for arm in expr.arms:
                _walk_expr(arm.body)
        elif isinstance(expr, ParallelExpr):
            _walk_expr(expr.left)
            _walk_expr(expr.right)
            _walk_expr(expr.shared)
        elif isinstance(expr, ClosureExpr):
            _walk_expr(expr.body)
        elif isinstance(expr, BinExpr):
            _walk_expr(expr.left)
            _walk_expr(expr.right)
        elif isinstance(expr, UnaryExpr):
            _walk_expr(expr.operand)
        elif isinstance(expr, CallExpr):
            _walk_expr(expr.callee)
            for a in expr.args:
                _walk_expr(a)
        elif isinstance(expr, StructLitExpr):
            for _, fe in expr.fields:
                _walk_expr(fe)
        elif isinstance(expr, TryExpr):
            _walk_expr(expr.expr)
        elif isinstance(expr, IndexExpr):
            _walk_expr(expr.target)
            _walk_expr(expr.index)
        elif isinstance(expr, SubSliceExpr):
            _walk_expr(expr.target)
            _walk_expr(expr.start)
            _walk_expr(expr.end)
        elif isinstance(expr, FieldExpr):
            _walk_expr(expr.target)
        elif isinstance(expr, TupleIndexExpr):
            _walk_expr(expr.target)
        elif isinstance(expr, CastExpr):
            _walk_expr(expr.expr)
        elif isinstance(expr, VarArrayNewExpr):
            _walk_expr(expr.cap)
        elif isinstance(expr, VarArrayLitExpr):
            for el in expr.elems:
                _walk_expr(el)
        elif isinstance(expr, ArrayRepeatExpr):
            _walk_expr(expr.value)
        elif isinstance(expr, ArrayLitExpr):
            for el in expr.elems:
                _walk_expr(el)
        elif isinstance(expr, ArrayFillExpr):
            for el in expr.prefix:
                _walk_expr(el)
            for ent in expr.entries:
                _walk_expr(ent.start)
                if ent.end is not None:
                    _walk_expr(ent.end)
                _walk_expr(ent.value)
            if expr.fill is not None:
                _walk_expr(expr.fill)
        elif isinstance(expr, RangeExpr):
            _walk_expr(expr.start)
            _walk_expr(expr.end)
        elif isinstance(expr, UninitExpr):
            pass
        elif isinstance(expr, ParReduceExpr):
            _walk_expr(expr.start)
            _walk_expr(expr.end)
            _walk_expr(expr.body)
        elif isinstance(expr, ChanNewExpr):
            if expr.producers is not None:
                _walk_expr(expr.producers)
            _walk_expr(expr.cap)
        elif isinstance(expr, TupleExpr):
            for el in expr.elems:
                _walk_expr(el)

    for item in prog.items:
        if isinstance(item, FnDef):
            _walk_expr(item.body)

    return exprs, matches


def _extract_storage_hint_from_attrs(attrs: Tuple[Attr, ...]) -> Optional[str]:
    for attr in attrs:
        if attr.name == "storage" and attr.args:
            arg0 = attr.args[0]
            if isinstance(arg0.value, str):
                return arg0.value
    return None


def _extract_static_cap(
    init_expr_id: Optional[int], expr_by_id: Dict[int, Expr]
) -> Optional[int]:
    if init_expr_id is None:
        return None
    node = expr_by_id.get(init_expr_id)
    if isinstance(node, VarArrayNewExpr):
        if isinstance(node.cap, LitExpr) and node.cap.kind == "int" and isinstance(node.cap.value, int):
            return node.cap.value
        return None
    if isinstance(node, VarArrayLitExpr):
        return len(node.elems)
    if isinstance(node, ChanNewExpr):
        if isinstance(node.cap, LitExpr) and node.cap.kind == "int" and isinstance(node.cap.value, int):
            return node.cap.value
        return None
    return None


def _arm_constructs_enum(expr: Expr, enum_name: str, tc: TypeCheckResult) -> bool:
    """Return True if evaluating `expr` produces/constructs a variant of `enum_name`."""
    if isinstance(expr, CallExpr):
        ct = tc.call_targets.get(id(expr))
        if ct is not None and ct.kind == "ctor" and ct.enum_name == enum_name:
            return True
        return False
    if isinstance(expr, (PathExpr, IdentExpr)):
        ic = tc.ident_ctors.get(id(expr))
        if ic is not None and not ic.is_option and ic.enum_name == enum_name:
            return True
        return False
    if isinstance(expr, Block):
        if expr.tail_expr is not None and _arm_constructs_enum(expr.tail_expr, enum_name, tc):
            return True
        for st in expr.stmts:
            if isinstance(st, BlockYieldStmt) and st.value is not None and _arm_constructs_enum(st.value, enum_name, tc):
                return True
        return False
    if isinstance(expr, RegionExpr):
        return _arm_constructs_enum(expr.body, enum_name, tc)
    if isinstance(expr, RawBlockExpr):
        return _arm_constructs_enum(expr.body, enum_name, tc)
    if isinstance(expr, IfExpr):
        if _arm_constructs_enum(expr.then_block, enum_name, tc):
            return True
        if expr.else_branch is not None:
            return _arm_constructs_enum(expr.else_branch, enum_name, tc)
        return False
    if isinstance(expr, MatchExpr):
        return any(_arm_constructs_enum(a.body, enum_name, tc) for a in expr.arms)
    return False


def _pat_ctor_name(pat: Pattern, tc: TypeCheckResult) -> str:
    if isinstance(pat, CtorPat):
        return pat.ctor_name
    if isinstance(pat, VarPat):
        vc = tc.varpat_ctors.get(id(pat))
        if vc is not None:
            return vc.ctor_name
        return pat.name
    if isinstance(pat, WildcardPat):
        return "_"
    return "_"


def _validate_storage_hint(iv: IntervalInfo, tc: TypeCheckResult) -> None:
    """Validate explicit `#[storage(...)]` hints against ZcLang type compatibility (`E4002`)."""
    hint = iv.storage_hint
    if hint is None:
        return
    if hint not in _VALID_STORAGE_HINTS:
        raise ZcError.single(
            code="E4002",
            message=f"unknown storage class hint `#[storage({hint})]` on `{iv.name}`",
            span=iv.span,
            hint="valid storage hints are: lifo, bipolar, ring, packed, vm, fbip",
        )

    ty = iv.ty
    if isinstance(ty, ChanTy):
        raise ZcError.single(
            code="E4002",
            message=f"invalid storage hint `#[storage({hint})]` on channel `{iv.name}` of type `{ty.pretty()}`",
            span=iv.span,
            hint="`chan<T>` always uses certified `CHANNEL` storage (`ZcSpscChan`/`ZcMpscWfChan`)",
        )
    if isinstance(ty, FnTy):
        raise ZcError.single(
            code="E4002",
            message=f"invalid storage hint `#[storage({hint})]` on closure `{iv.name}`",
            span=iv.span,
            hint="closures use `CLOSURE_ARENA` (`ZcCloArena`/defunctionalized env)",
        )
    if is_scalar(ty) or is_simd_type(ty) or isinstance(ty, (OpaqueTy, SliceTy)):
        raise ZcError.single(
            code="E4002",
            message=f"invalid storage hint `#[storage({hint})]` on `{iv.name}` of type `{ty.pretty()}`",
            span=iv.span,
            hint="scalar primitives, opaque handles, and borrowed slices do not use container/slab storage classes",
        )
    if hint == "fbip" and not isinstance(ty, EnumTy):
        raise ZcError.single(
            code="E4002",
            message=f"invalid storage hint `#[storage(fbip)]` on `{iv.name}` of non-enum type `{ty.pretty()}`",
            span=iv.span,
            hint="`#[storage(fbip)]` is only valid on algebraic `enum` types",
        )
    if hint == "ring" and not isinstance(ty, VarArrayTy):
        raise ZcError.single(
            code="E4002",
            message=f"invalid storage hint `#[storage(ring)]` on `{iv.name}` of type `{ty.pretty()}`",
            span=iv.span,
            hint="`#[storage(ring)]` is only valid on `VarArray<T>` FIFO queues",
        )
    if isinstance(ty, EnumTy) and ty.name in tc.enums and tc.enums[ty.name].is_recursive:
        if hint != "fbip":
            raise ZcError.single(
                code="E4002",
                message=f"invalid storage hint `#[storage({hint})]` on recursive enum `{iv.name}` (`{ty.name}`)",
                span=iv.span,
                hint="recursive algebraic enums require `FBIP_SLAB` (`ZcFbipSlab`)",
            )
    if isinstance(ty, (TupleTy, OptionTy, ResultTy, StructTy)) and hint in ("ring", "fbip", "vm"):
        raise ZcError.single(
            code="E4002",
            message=f"invalid storage hint `#[storage({hint})]` on `{iv.name}` of type `{ty.pretty()}`",
            span=iv.span,
        )


# ---------------------------------------------------------------------------
# Exact O(I) Overlap Relation (matches `zc_bip_overlaps` in Brick 6)
# ---------------------------------------------------------------------------


def _intervals_overlap(b_a: int, d_a: int, b_b: int, d_b: int) -> bool:
    """Exact match to `zc_bip_overlaps` in `csrc/zc_bipolar_zipper_logaara.h`."""
    return (b_a < b_b < d_a < d_b) or (b_b < b_a < d_b < d_a)


ZC_MB_MAX_LANES = 8
ZC_MB_MAX_COLORS = 2 * ZC_MB_MAX_LANES


def _kempe_compact_colors(
    comp_nodes: List[int],
    adj: List[List[int]],
    colors: Dict[int, int],
    num_colors: int,
    target_max: int,
) -> Tuple[Dict[int, int], int]:
    """Try greedy Kempe-chain color compaction when DSATUR exceeds `target_max`."""
    if num_colors <= target_max:
        return colors, num_colors
    comp_set = set(comp_nodes)
    cur = dict(colors)
    cur_max = num_colors
    while cur_max > target_max:
        top_c = cur_max - 1
        top_nodes = [u for u in comp_nodes if cur[u] == top_c]
        moved_all = True
        for u in top_nodes:
            used_by_u = {cur[v] for v in adj[u] if v in comp_set}
            recolored = False
            # Try direct lower color first
            for c in range(top_c):
                if c not in used_by_u:
                    cur[u] = c
                    recolored = True
                    break
            if recolored:
                continue
            # Try 1-step Kempe chain swap between two colors c1, c2 < top_c
            for c1 in range(top_c):
                for c2 in range(c1 + 1, top_c):
                    # Find connected component in G[{c1, c2}] of neighbors of u with color c1
                    seeds = [v for v in adj[u] if v in comp_set and cur[v] == c1]
                    if not seeds:
                        continue
                    visited: Set[int] = set(seeds)
                    q: deque[int] = deque(seeds)
                    touches_c2_nbr = False
                    while q:
                        w = q.popleft()
                        for nb in adj[w]:
                            if nb not in comp_set or nb == u:
                                continue
                            if cur[nb] in (c1, c2) and nb not in visited:
                                visited.add(nb)
                                q.append(nb)
                    for nb in adj[u]:
                        if nb in visited and cur[nb] == c2:
                            touches_c2_nbr = True
                            break
                    if not touches_c2_nbr:
                        for w in visited:
                            cur[w] = c2 if cur[w] == c1 else c1
                        cur[u] = c1
                        recolored = True
                        break
                if recolored:
                    break
            if not recolored:
                moved_all = False
                break
        if not moved_all:
            break
        cur_max -= 1
    if cur_max < num_colors:
        return cur, cur_max
    return colors, num_colors


def _dsatur_color_component(
    comp_nodes: List[int], adj: List[List[int]]
) -> Tuple[Dict[int, int], int]:
    """Deterministic DSATUR graph coloring (mirrors `zc_mb_dsatur_color` in Brique 10)."""
    ordered = sorted(comp_nodes)
    comp_set = set(ordered)
    colors: Dict[int, int] = {}
    neigh_colors: Dict[int, Set[int]] = {u: set() for u in ordered}
    uncolored: Set[int] = set(ordered)
    num_colors = 0

    for _ in range(len(ordered)):
        best_u = -1
        best_sat = -1
        best_deg = -1
        for u in ordered:
            if u not in uncolored:
                continue
            sat = len(neigh_colors[u])
            deg = sum(1 for v in adj[u] if v in uncolored)
            if (
                best_u == -1
                or sat > best_sat
                or (sat == best_sat and deg > best_deg)
            ):
                best_u = u
                best_sat = sat
                best_deg = deg
        used = neigh_colors[best_u]
        c = 0
        while c in used:
            c += 1
        colors[best_u] = c
        uncolored.remove(best_u)
        if c + 1 > num_colors:
            num_colors = c + 1
        for v in adj[best_u]:
            if v in comp_set and v in uncolored:
                neigh_colors[v].add(c)

    return colors, num_colors


def _compute_elem_c_size(
    ty: Type, storage_class: StorageClass, tc: TypeCheckResult
) -> int:
    if isinstance(ty, (VarArrayTy, ChanTy)):
        return c_size_estimate(ty.elem, tc.enums, tc.structs)
    if isinstance(ty, EnumTy) and storage_class == StorageClass.FBIP_SLAB:
        return ZC_IM_CELL_BYTES
    return c_size_estimate(ty, tc.enums, tc.structs)


def _collect_fbip_enums(
    prog: Program,
    tc: TypeCheckResult,
    qr: QttRegionReport,
    match_by_id: Dict[int, MatchExpr],
) -> Set[str]:
    """Identify enums that use `ZcFbipSlab` across the program."""
    fbip_enums: Set[str] = set()
    for ename, einfo in tc.enums.items():
        if einfo.is_recursive:
            fbip_enums.add(ename)
        if _extract_storage_hint_from_attrs(einfo.attrs) == "fbip":
            fbip_enums.add(ename)

    for fn_qr in qr.functions.values():
        for iv in fn_qr.intervals:
            if isinstance(iv.ty, EnumTy) and iv.storage_hint == "fbip":
                fbip_enums.add(iv.ty.name)
        for cand in fn_qr.fbip_candidates:
            if cand.is_unique and cand.match_expr_id in match_by_id:
                mexpr = match_by_id[cand.match_expr_id]
                if any(
                    _arm_constructs_enum(arm.body, cand.enum_name, tc)
                    for arm in mexpr.arms
                ):
                    fbip_enums.add(cand.enum_name)
    return fbip_enums


# ---------------------------------------------------------------------------
# Per-Function Analysis
# ---------------------------------------------------------------------------


def _assign_unique_keys(intervals: Tuple[IntervalInfo, ...]) -> List[Tuple[str, IntervalInfo]]:
    """Assign deterministic unique string keys per variable in a function."""
    name_counts: Dict[str, int] = {}
    for iv in intervals:
        name_counts[iv.name] = name_counts.get(iv.name, 0) + 1

    seen_name: Set[str] = set()
    out: List[Tuple[str, IntervalInfo]] = []
    for iv in intervals:
        if name_counts[iv.name] == 1:
            key = iv.name
        elif iv.name not in seen_name:
            key = iv.name
            seen_name.add(iv.name)
        else:
            key = f"{iv.name}#{iv.var_id}"
        out.append((key, iv))
    return out


def _analyze_function(
    fn_qr: FnQttRegionInfo,
    tc: TypeCheckResult,
    expr_by_id: Dict[int, Expr],
    match_by_id: Dict[int, MatchExpr],
    fbip_enums: Set[str],
    *,
    max_bipolar_lanes: int = ZC_MB_MAX_LANES,
    spill_to_vm_lane: bool = False,
    elided_let_ids: Optional[Set[int]] = None,
) -> FnStorageReport:
    eff_max_lanes = max(1, max_bipolar_lanes)
    eff_max_colors = 2 * eff_max_lanes
    raw_intervals = (
        tuple(iv for iv in fn_qr.intervals if iv.ast_node_id not in elided_let_ids)
        if elided_let_ids
        else fn_qr.intervals
    )
    keyed_ivs = _assign_unique_keys(raw_intervals)
    interval_order: List[str] = [k for k, _ in keyed_ivs]

    decisions: Dict[str, VarStorageDecision] = {}
    stackable: List[Tuple[str, IntervalInfo]] = []
    fn_warnings: List[Diagnostic] = []

    # 1. Validate hints and pre-classify dedicated non-stack storage classes
    for key, iv in keyed_ivs:
        _validate_storage_hint(iv, tc)
        cap = _extract_static_cap(iv.init_expr_id, expr_by_id)
        ty = iv.ty
        hint = iv.storage_hint

        if iv.is_chan or isinstance(ty, ChanTy):
            sc = StorageClass.CHANNEL
            rationale = "channel endpoint lowered to certified ZcSpscChan/ZcMpscWfChan + ZcPingPongPool"
        elif isinstance(ty, EnumTy) and (ty.name in fbip_enums or hint == "fbip"):
            sc = StorageClass.FBIP_SLAB
            rationale = (
                f"algebraic enum `{ty.name}` managed in uniform {ZC_IM_CELL_BYTES}-byte ZcFbipSlab"
            )
        elif iv.is_closure or isinstance(ty, FnTy):
            sc = StorageClass.CLOSURE_ARENA
            rationale = "closure lowered to ZcCloArena / defunctionalized stack environment"
        elif hint == "vm":
            sc = StorageClass.VM_LANE
            rationale = "explicit #[storage(vm)] Tier-1 virtual-address lane (ZcVmGraph)"
        elif hint == "packed":
            sc = StorageClass.PACKED_COMPACT
            rationale = "explicit #[storage(packed)] relocatable packed-compact buffer (ZcPackBuffer)"
        elif hint == "ring" or (hint is None and iv.is_fifo):
            sc = StorageClass.RING
            rationale = (
                "explicit #[storage(ring)] FIFO circular buffer (ZcRingBuf)"
                if hint == "ring"
                else "streaming FIFO pop pattern lowered to ZcRingBuf"
            )
        elif is_scalar(ty) or is_simd_type(ty) or isinstance(ty, (OpaqueTy, SliceTy)):
            sc = StorageClass.SCALAR
            rationale = "scalar/SIMD/opaque/slice value stored in C11 register/stack local"
        elif (
            not isinstance(ty, VarArrayTy)
            and hint is None
            and (
                isinstance(ty, (OptionTy, ResultTy))
                or is_copyable_value(ty, tc.enums, tc.structs)
                or contains_slice_type(ty, tc.structs, tc.enums)
            )
        ):
            sc = StorageClass.SCALAR
            rationale = f"flat value `{ty.pretty()}` stored as C11 stack value"
        else:
            stackable.append((key, iv))
            continue

        decisions[key] = VarStorageDecision(
            var_id=iv.var_id,
            name=iv.name,
            fn_name=fn_qr.fn_name,
            storage_class=sc,
            bipolar_side=None,
            region_depth=iv.region_depth,
            hoisted_to_caller=iv.hoisted_to_caller,
            elem_c_size=_compute_elem_c_size(ty, sc, tc),
            static_cap=cap,
            birth=iv.birth,
            death=iv.death,
            component_id=-1,
            rationale=rationale,
        )

    # 2. Construct exact O(I) overlap graph over region-stackable allocations
    n = len(stackable)
    adj: List[List[int]] = [[] for _ in range(n)]
    overlap_edges: List[OverlapEdge] = []

    for i in range(n):
        key_i, iv_i = stackable[i]
        for j in range(i + 1, n):
            key_j, iv_j = stackable[j]
            if iv_i.hoisted_to_caller != iv_j.hoisted_to_caller:
                continue
            if _intervals_overlap(iv_i.birth, iv_i.death, iv_j.birth, iv_j.death):
                adj[i].append(j)
                adj[j].append(i)
                overlap_edges.append(OverlapEdge(var_a=key_i, var_b=key_j))

    # 3. Connected components & BFS 2-coloring (exact match to `zc_bip_2color_intervals`)
    comp_id_of: List[int] = [-1] * n
    color_of: List[int] = [-1] * n
    components_meta: List[Dict[str, Any]] = []
    comp_counter = 0

    for start in range(n):
        if comp_id_of[start] != -1:
            continue
        cid = comp_counter
        comp_counter += 1

        comp_nodes: List[int] = []
        is_2_colorable = True
        queue: deque[int] = deque([start])
        comp_id_of[start] = cid
        color_of[start] = 0

        while queue:
            u = queue.popleft()
            comp_nodes.append(u)
            cu = color_of[u]
            next_c = 1 - cu
            for v in adj[u]:
                if comp_id_of[v] == -1:
                    comp_id_of[v] = cid
                    color_of[v] = next_c
                    queue.append(v)
                elif color_of[v] == cu:
                    is_2_colorable = False

        edge_count = sum(len(adj[u]) for u in comp_nodes) // 2

        # Check explicit hint conflicts & apply deterministic storage cascade
        forced_bipolar_members = [
            stackable[u] for u in comp_nodes if stackable[u][1].storage_hint == "bipolar"
        ]
        forced_lifo_members = [
            stackable[u] for u in comp_nodes if stackable[u][1].storage_hint == "lifo"
        ]

        if edge_count > 0 and forced_lifo_members:
            _, bad_iv = forced_lifo_members[0]
            raise ZcError.single(
                code="E4001",
                message=(
                    f"variable `{bad_iv.name}` has non-laminar overlap edges in O(I) "
                    "and cannot use `#[storage(lifo)]`"
                ),
                span=bad_iv.span,
                hint="use `#[storage(bipolar)]` (if 2-colorable) or remove `#[storage(lifo)]`",
            )

        if not is_2_colorable and forced_bipolar_members:
            _, bad_iv = forced_bipolar_members[0]
            raise ZcError.single(
                code="E4001",
                message=(
                    f"overlap graph component containing `{bad_iv.name}` is not 2-colorable "
                    "(K_3 / odd cycle in O(I)); cannot use single-lane Bipolar storage"
                ),
                span=bad_iv.span,
                hint="remove `#[storage(bipolar)]` to allow multi-lane `BIPOLAR_LANE` (zero-relocation), or nest variable lifetimes",
            )

        dsatur_colors: Dict[int, int] = {}
        vm_spill_nodes: Set[int] = set()
        if edge_count == 0:
            if forced_bipolar_members:
                comp_sc = StorageClass.BIPOLAR
                comp_rationale = "explicit #[storage(bipolar)] on trivially 2-colorable component"
            else:
                comp_sc = StorageClass.LIFO
                comp_rationale = "deg_O(I) == 0 (laminar lifetimes); allocated on LIFO ZcRegionStack"
            chi_bound = 1
        elif is_2_colorable:
            comp_sc = StorageClass.BIPOLAR
            comp_rationale = "overlapping lifetimes with chi(C) <= 2 via BFS 2-coloring; assigned to ZcBipolarStack"
            chi_bound = 2
        else:
            dsatur_colors, num_colors = _dsatur_color_component(comp_nodes, adj)
            if num_colors > eff_max_colors:
                dsatur_colors, num_colors = _kempe_compact_colors(
                    comp_nodes, adj, dsatur_colors, num_colors, eff_max_colors
                )
            chi_bound = num_colors
            if num_colors <= eff_max_colors:
                num_lanes = (num_colors + 1) // 2
                comp_sc = StorageClass.BIPOLAR_LANE
                comp_rationale = (
                    f"non-2-colorable overlap component (chi(C) <= {num_colors} via DSATUR); "
                    f"assigned to {num_lanes} zero-relocation Multi-Bipolar lanes (ZcMultiBipolarArena)"
                )
            elif spill_to_vm_lane:
                comp_sc = StorageClass.BIPOLAR_LANE
                vm_spill_nodes = {u for u in comp_nodes if dsatur_colors[u] >= eff_max_colors}
                comp_rationale = (
                    f"overlap component chromatic number {num_colors} exceeds {eff_max_colors} "
                    f"multi-bipolar colors; colors 0..{eff_max_colors - 1} kept in BIPOLAR_LANE "
                    "and overflow colors spilled to relocation-free VM_LANE (ZcVmGraph)"
                )
            else:
                comp_sc = StorageClass.PACKED_COMPACT
                comp_rationale = (
                    f"overlap component chromatic number {num_colors} exceeds {eff_max_colors} "
                    "multi-bipolar colors; promoted to ZcPackBuffer"
                )

        for u in comp_nodes:
            key_u, iv_u = stackable[u]
            node_sc = StorageClass.VM_LANE if u in vm_spill_nodes else comp_sc
            node_rationale = (
                f"overflow color {dsatur_colors[u]} >= {eff_max_colors} spilled to relocation-free VM_LANE (ZcVmGraph)"
                if u in vm_spill_nodes
                else comp_rationale
            )
            if node_sc == StorageClass.PACKED_COMPACT and iv_u.slice_borrow_span is not None:
                raise ZcError.single(
                    code="E2006",
                    message=(
                        f"cannot borrow contiguous `Slice`/`MutSlice` of `VarArray` `{iv_u.name}` "
                        "promoted to relocatable `PACKED_COMPACT` storage"
                    ),
                    span=iv_u.slice_borrow_span,
                    hint="`PACKED_COMPACT` buffers can relocate on compaction/resize; nest lifetimes or use `#[storage(vm)]` for slices",
                )
            if (
                node_sc == StorageClass.PACKED_COMPACT
                and iv_u.storage_hint != "packed"
                and isinstance(iv_u.ty, VarArrayTy)
            ):
                fn_warnings.append(
                    Diagnostic(
                        code="W4001",
                        severity="warning",
                        message=(
                            f"in `{fn_qr.fn_name}`: dynamic array `{iv_u.name}` fell back to "
                            f"relocatable `PACKED_COMPACT` storage (chi(O(I)) = {chi_bound} > {eff_max_colors})"
                        ),
                        span=iv_u.span,
                        hint=(
                            "add `#[storage(packed)]` explicitly to acknowledge relocation latency, "
                            "or split lifetimes into a nested `region { ... }`"
                        ),
                    )
                )
            cap_u = _extract_static_cap(iv_u.init_expr_id, expr_by_id)
            blane: Optional[int] = None
            if node_sc == StorageClass.BIPOLAR:
                bside: Optional[int] = color_of[u]
            elif node_sc == StorageClass.BIPOLAR_LANE:
                cu = dsatur_colors[u]
                blane = cu // 2
                bside = cu % 2
            else:
                bside = None

            decisions[key_u] = VarStorageDecision(
                var_id=iv_u.var_id,
                name=iv_u.name,
                fn_name=fn_qr.fn_name,
                storage_class=node_sc,
                bipolar_side=bside,
                bipolar_lane=blane,
                region_depth=iv_u.region_depth,
                hoisted_to_caller=iv_u.hoisted_to_caller,
                elem_c_size=_compute_elem_c_size(iv_u.ty, node_sc, tc),
                static_cap=cap_u,
                birth=iv_u.birth,
                death=iv_u.death,
                component_id=cid,
                rationale=node_rationale,
            )

        components_meta.append(
            {
                "component_id": cid,
                "members": [stackable[u][0] for u in comp_nodes],
                "edge_count": edge_count,
                "is_2_colorable": is_2_colorable,
                "chromatic_bound": chi_bound,
                "storage_class": comp_sc.value,
            }
        )

    # 4. FBIP In-Place Reuse Inference (Brick 3 `ZcFbipSlab`)
    fbip_decisions: Dict[int, List[FbipArmDecision]] = {}
    for cand in fn_qr.fbip_candidates:
        if cand.enum_name not in fbip_enums:
            continue
        mexpr = match_by_id.get(cand.match_expr_id)
        if mexpr is None:
            continue
        scrut_label = cand.scrutinee_name if cand.scrutinee_name is not None else "<expr>"
        arm_list: List[FbipArmDecision] = []
        for idx, arm in enumerate(mexpr.arms):
            ctor_name = _pat_ctor_name(arm.pattern, tc)
            constructs_same = _arm_constructs_enum(arm.body, cand.enum_name, tc)
            if cand.is_unique and constructs_same:
                is_reuse = True
                is_shared_fallback = False
                arm_rat = (
                    f"QTT 1 unique `{cand.enum_name}` cell reused in-place "
                    f"(uniform {ZC_IM_CELL_BYTES}B ZcFbipSlab via zc_fbip_try_drop_reuse + zc_fbip_reuse_overwrite)"
                )
            elif not cand.is_unique and constructs_same:
                is_reuse = False
                is_shared_fallback = True
                arm_rat = (
                    f"QTT omega shared `{cand.enum_name}` cannot reuse in-place; "
                    "allocates fresh cell via zc_fbip_alloc_cell while preserving shared cell"
                )
            else:
                is_reuse = False
                is_shared_fallback = False
                arm_rat = (
                    f"arm does not reconstruct `{cand.enum_name}`; "
                    + ("consumes linear cell" if cand.is_unique else "reads shared cell")
                )

            arm_list.append(
                FbipArmDecision(
                    match_expr_id=cand.match_expr_id,
                    arm_index=idx,
                    ctor_name=ctor_name,
                    scrutinee_name=scrut_label,
                    is_reuse=is_reuse,
                    is_shared_fallback=is_shared_fallback,
                    rationale=arm_rat,
                )
            )
        fbip_decisions[cand.match_expr_id] = arm_list

    uses_packed_compact = any(
        d.storage_class == StorageClass.PACKED_COMPACT for d in decisions.values()
    )
    uses_vm_graph = any(
        d.storage_class == StorageClass.VM_LANE for d in decisions.values()
    )
    uses_multi_bipolar = any(
        d.storage_class == StorageClass.BIPOLAR_LANE for d in decisions.values()
    )
    max_bipolar_lanes = max(
        (
            (d.bipolar_lane + 1)
            for d in decisions.values()
            if d.storage_class == StorageClass.BIPOLAR_LANE and d.bipolar_lane is not None
        ),
        default=0,
    )
    uses_fbip_slab = any(
        d.storage_class == StorageClass.FBIP_SLAB for d in decisions.values()
    ) or any(
        arm.is_reuse or arm.is_shared_fallback
        for arms in fbip_decisions.values()
        for arm in arms
    )

    return FnStorageReport(
        fn_name=fn_qr.fn_name,
        decisions=decisions,
        interval_order=interval_order,
        overlap_edges=overlap_edges,
        components=components_meta,
        fbip_decisions=fbip_decisions,
        uses_packed_compact=uses_packed_compact,
        uses_vm_graph=uses_vm_graph,
        uses_fbip_slab=uses_fbip_slab,
        uses_multi_bipolar=uses_multi_bipolar,
        max_bipolar_lanes=max_bipolar_lanes,
        warnings=tuple(fn_warnings),
    )


# ---------------------------------------------------------------------------
# Public Entrypoint
# ---------------------------------------------------------------------------


def analyze_storage_coloring(
    prog: Program,
    tc: TypeCheckResult,
    qr: QttRegionReport,
    *,
    max_bipolar_lanes: int = ZC_MB_MAX_LANES,
    spill_to_vm_lane: bool = False,
    elided_let_ids: Optional[Set[int]] = None,
) -> StorageColorReport:
    """Run Pass 3: O(I) storage-coloring inference & FBIP reuse analysis."""
    prog = with_phase_fns(prog, tc)
    expr_by_id, match_by_id = _index_program_nodes(prog)
    fbip_enums = _collect_fbip_enums(prog, tc, qr, match_by_id)

    functions: Dict[str, FnStorageReport] = {}
    all_warnings: List[Diagnostic] = []
    for fn_name, fn_qr in qr.functions.items():
        fn_rep = _analyze_function(
            fn_qr=fn_qr,
            tc=tc,
            expr_by_id=expr_by_id,
            match_by_id=match_by_id,
            fbip_enums=fbip_enums,
            max_bipolar_lanes=max_bipolar_lanes,
            spill_to_vm_lane=spill_to_vm_lane,
            elided_let_ids=elided_let_ids,
        )
        functions[fn_name] = fn_rep
        all_warnings.extend(fn_rep.warnings)

    return StorageColorReport(functions=functions, warnings=tuple(all_warnings))


__all__ = [
    "StorageClass",
    "OverlapEdge",
    "VarStorageDecision",
    "FbipArmDecision",
    "FnStorageReport",
    "StorageColorReport",
    "analyze_storage_coloring",
]
