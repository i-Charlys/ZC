"""Pass 2: QTT {0, 1, ω} multiplicity, region inference (wfIn d), and structured concurrency (`docs/syntax.md`)."""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import Dict, List, Optional, Set, Tuple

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
    BytesLitExpr,
    CallExpr,
    CastExpr,
    ChainedCmpExpr,
    ChanNewExpr,
    ClosureExpr,
    CondInit,
    ContinueStmt,
    CtorPat,
    Expr,
    DeferStmt,
    ExprStmt,
    GhostStmt,
    FieldExpr,
    FnDef,
    ForEachStmt,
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
    PathExpr,
    Pattern,
    PhaseDef,
    Program,
    RangeExpr,
    RawBlockExpr,
    RegionExpr,
    ReturnStmt,
    SizeofExpr,
    StateTransitionExpr,
    Stmt,
    StructLitExpr,
    SubSliceExpr,
    TernaryExpr,
    TryExpr,
    TupleBind,
    TupleExpr,
    TupleIndexExpr,
    TuplePat,
    UnaryExpr,
    UninitExpr,
    VarArrayLitExpr,
    VarArrayNewExpr,
    VarPat,
    WhileStmt,
    WildcardPat,
)
from zclang.errors import Diagnostic, RelatedSpan, SourceSpan, ZcError
from zclang.typesys import (
    ZC_CLOSURE_ENV_MAX,
    ZC_RD_MAX_DEPTH,
    ZCRUDP_PAGE_SIZE,
    ChanTy,
    EnumTy,
    FixedArrayTy,
    FnTy,
    Mult,
    OpaqueTy,
    OptionTy,
    ResultTy,
    SliceTy,
    StructTy,
    TupleTy,
    Type,
    TypeCheckResult,
    UNKNOWN_TY,
    VarArrayTy,
    c_size_estimate,
    closure_env_size_estimate,
    contains_slice_type,
    is_copyable_value,
    is_linear_default,
    is_scalar,
    is_simd_type,
    is_strict_linear_struct_type,
    mult_from_qual,
)


# ---------------------------------------------------------------------------
# Public Report Dataclasses (consumed by M3 & M4)
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class IntervalInfo:
    """Normalized allocation/binding lifetime interval `[birth, death)` and region metadata."""

    var_id: int
    name: str
    fn_name: str
    ty: Type
    mult: Mult
    is_mut: bool
    region_depth: int
    birth: int
    death: int
    hoisted_to_caller: bool
    storage_hint: Optional[str]
    is_fifo: bool
    is_chan: bool
    is_closure: bool
    captures: Tuple[str, ...]
    ast_node_id: int
    init_expr_id: Optional[int]
    span: SourceSpan
    slice_borrow_span: Optional[SourceSpan] = None


@dataclass(frozen=True)
class FbipCandidate:
    """FBIP in-place reuse classification for a `match` on an algebraic enum."""

    match_expr_id: int
    scrutinee_name: Optional[str]
    scrutinee_mult: Mult
    is_unique: bool
    enum_name: str


@dataclass(frozen=True)
class ParallelCheckInfo:
    """Verified isolation and channel capability-splitting metadata for `parallel(a, b, shared)`."""

    expr_id: int
    d_ro: int
    shared_names: Tuple[str, ...]
    chan_modes: Dict[str, str]  # chan_name -> "spsc" | "mpsc"


@dataclass(frozen=True)
class FnQttRegionInfo:
    """Per-function QTT, region, FBIP, and concurrency summary."""

    fn_name: str
    intervals: Tuple[IntervalInfo, ...]
    max_region_depth: int
    fbip_candidates: Tuple[FbipCandidate, ...]
    parallel_checks: Tuple[ParallelCheckInfo, ...]
    closure_captures: Dict[int, Tuple[str, ...]]
    expr_regions: Dict[int, int]
    closure_capture_types: Dict[int, Tuple[Type, ...]] = field(default_factory=dict)
    closure_mut_captures: Dict[int, Tuple[str, ...]] = field(default_factory=dict)


@dataclass(frozen=True)
class QttRegionReport:
    """Complete Pass 2 output consumed by M3 (`storage_coloring`, `aara_verifier`) and M4 (`codegen_c11`)."""

    functions: Dict[str, FnQttRegionInfo]
    all_intervals: Tuple[IntervalInfo, ...]
    warnings: Tuple[Diagnostic, ...] = ()


# ---------------------------------------------------------------------------
# Internal Mutable State During Analysis
# ---------------------------------------------------------------------------


@dataclass
class _BindingState:
    var_id: int
    name: str
    ty: Type
    mult: Mult
    rem_mult: Mult
    is_strict_linear: bool
    is_region_resource: bool
    is_mut: bool
    reg: int
    birth: int
    last_use: int
    scope_depth: int
    hoisted_to_caller: bool
    storage_hint: Optional[str]
    is_fifo: bool
    is_chan: bool
    is_closure: bool
    captures: Tuple[str, ...]
    ast_node_id: int
    init_expr_id: Optional[int]
    span: SourceSpan
    is_capture_alias: bool = False
    is_param: bool = False
    chan_is_mpsc: bool = False
    chan_producers: Optional[int] = None
    chan_had_send: bool = False
    chan_used: bool = False
    had_as_ptr_span: Optional[SourceSpan] = None
    slice_borrow_span: Optional[SourceSpan] = None
    moved_from_var_ids: Tuple[int, ...] = ()
    elem_results: Optional[Tuple["_ExprResult", ...]] = None
    borrow_scope_depth: int = 0
    borrowed_var_ids: Set[int] = field(default_factory=set)
    origin_var_ids: Set[int] = field(default_factory=set)
    shrunk_by_var: Optional[str] = None
    shrunk_by_span: Optional[SourceSpan] = None
    consumed_span: Optional[SourceSpan] = None
    captures_borrowed_scope: int = -1


@dataclass
class _ExprResult:
    """Semantic ownership/region result of evaluating an expression."""

    reg: int
    mult: Mult
    is_strict_linear: bool
    is_region_resource: bool
    source_var_id: Optional[int] = None
    source_var_ids: Tuple[int, ...] = ()
    captures: Tuple[str, ...] = ()
    captures_inner_reg: int = -1
    borrow_scope_depth: int = 0
    captures_inner_scope: int = -1
    elem_results: Optional[Tuple["_ExprResult", ...]] = None
    chan_is_mpsc: bool = False
    chan_producers: Optional[int] = None
    borrowed_var_ids: Tuple[int, ...] = ()
    origin_var_ids: Tuple[int, ...] = ()
    shrunk_by_var: Optional[str] = None


@dataclass
class _ParallelBranchLog:
    d_ro: int
    outer_var_ids: Set[int]
    outer_reads: Set[int] = field(default_factory=set)
    outer_mutations: Set[int] = field(default_factory=set)
    outer_consumes: Set[int] = field(default_factory=set)
    chan_sends: Dict[int, List[Optional[int]]] = field(default_factory=dict)
    chan_recvs: Set[int] = field(default_factory=set)
    chan_try_recvs: Set[int] = field(default_factory=set)
    has_blocking_recv: bool = False


class _QttRegionAnalyzer:
    """Enforces QTT {0,1,ω}, region inference (wfIn d), and HasTypeConc."""

    def __init__(self, prog: Program, tc: TypeCheckResult) -> None:
        self.prog = prog
        self.tc = tc
        self.warnings: List[Diagnostic] = []

        self._next_var_id = 1
        self._step = 0
        self._reg_depth = 0
        self._max_reg_depth = 0
        self._parallel_depth = 0

        self._fn_name = ""
        self._scopes: List[List[_BindingState]] = []
        self._all_vars: Dict[int, _BindingState] = {}
        self._borrow_tracked_vids: Set[int] = set()
        self._fn_vars: List[_BindingState] = []
        self._fbip_candidates: List[FbipCandidate] = []
        self._parallel_checks: List[ParallelCheckInfo] = []
        self._closure_captures: Dict[int, Tuple[str, ...]] = {}
        self._expr_regions: Dict[int, int] = {}
        self._parallel_stack: List[_ParallelBranchLog] = []
        self._loop_scope_depths: List[Tuple[Optional[str], int]] = []

    def analyze(self) -> QttRegionReport:
        # Validate channel payload sizes in extern/fn signatures too
        for fdef in (item for item in self.prog.items if isinstance(item, FnDef)):
            finfo = self.tc.fns[fdef.name]
            for p in finfo.params:
                self._check_chan_payload_size(p.ty, p.ast_node.span)
            self._check_chan_payload_size(finfo.return_type, fdef.span)

        functions: Dict[str, FnQttRegionInfo] = {}
        all_intervals: List[IntervalInfo] = []

        for item in self.prog.items:
            if isinstance(item, FnDef):
                fn_info = self._analyze_fn(item)
                functions[item.name] = fn_info
                all_intervals.extend(fn_info.intervals)

        return QttRegionReport(
            functions=functions,
            all_intervals=tuple(all_intervals),
            warnings=tuple(self.warnings),
        )

    def _check_chan_payload_size(self, ty: Type, span: SourceSpan) -> None:
        if isinstance(ty, ChanTy):
            sz = c_size_estimate(ty.elem, self.tc.enums, self.tc.structs)
            if sz > ZCRUDP_PAGE_SIZE:
                raise ZcError.single(
                    code="E3011",
                    message=f"channel payload type `{ty.elem.pretty()}` is {sz} bytes, exceeding `ZCRUDP_PAGE_SIZE` ({ZCRUDP_PAGE_SIZE} B)",
                    span=span,
                    hint="keep zero-copy channel message payloads <= 4096 bytes",
                )

    def _next_id(self) -> int:
        vid = self._next_var_id
        self._next_var_id += 1
        return vid

    def _tick(self) -> int:
        t = self._step
        self._step += 1
        return t

    def _extract_storage_hint(self, attrs: Tuple[Attr, ...]) -> Optional[str]:
        for a in attrs:
            if a.name == "storage" and a.args:
                arg0 = a.args[0]
                if isinstance(arg0.value, str):
                    return arg0.value
        return None

    def _lookup(self, name: str) -> Optional[_BindingState]:
        for scope in reversed(self._scopes):
            for st in reversed(scope):
                if st.name == name:
                    return st
        return None

    def _snapshot_rem(self) -> Dict[int, Mult]:
        snap: Dict[int, Mult] = {}
        for scope in self._scopes:
            for st in scope:
                snap[st.var_id] = st.rem_mult
        return snap

    def _restore_rem(self, snap: Dict[int, Mult]) -> None:
        for vid, rm in snap.items():
            if vid in self._all_vars:
                self._all_vars[vid].rem_mult = rm

    def _snapshot_slice_borrows(self) -> Dict[int, Tuple[Tuple[int, ...], Optional[str]]]:
        snap: Dict[int, Tuple[Tuple[int, ...], Optional[str]]] = {}
        for vid in self._borrow_tracked_vids:
            st = self._all_vars.get(vid)
            if st is not None and (st.borrowed_var_ids or st.shrunk_by_var is not None):
                snap[vid] = (tuple(sorted(st.borrowed_var_ids)), st.shrunk_by_var)
        return snap

    def _restore_slice_borrows(
        self, snap: Dict[int, Tuple[Tuple[int, ...], Optional[str]]]
    ) -> None:
        for vid in self._borrow_tracked_vids:
            st = self._all_vars.get(vid)
            if st is None:
                continue
            entry = snap.get(vid)
            if entry is not None:
                bvids, shrunk = entry
                st.borrowed_var_ids = set(bvids)
                st.shrunk_by_var = shrunk
            else:
                st.borrowed_var_ids = set()
                st.shrunk_by_var = None

    def _merge_slice_borrows(
        self, states: Sequence[Dict[int, Tuple[Tuple[int, ...], Optional[str]]]]
    ) -> None:
        if not states or not self._borrow_tracked_vids:
            return
        for vid in self._borrow_tracked_vids:
            st = self._all_vars.get(vid)
            if st is None:
                continue
            merged_ids: Set[int] = set()
            merged_shrunk: Optional[str] = None
            for s in states:
                entry = s.get(vid)
                if entry is not None:
                    bvids, shrunk = entry
                    merged_ids.update(bvids)
                    if shrunk is not None and merged_shrunk is None:
                        merged_shrunk = shrunk
            st.borrowed_var_ids = merged_ids
            st.shrunk_by_var = merged_shrunk

    def _mark_vararray_popped(
        self, arr_st: _BindingState, pop_span: Optional[SourceSpan] = None
    ) -> None:
        for vid in self._borrow_tracked_vids:
            st = self._all_vars.get(vid)
            if st is not None and arr_st.var_id in st.borrowed_var_ids and st.shrunk_by_var is None:
                st.shrunk_by_var = arr_st.name
                st.shrunk_by_span = pop_span

    def _related_for_result(
        self, res: _ExprResult, *, role: str = "origin", label_prefix: str = "buffer"
    ) -> List[RelatedSpan]:
        rels: List[RelatedSpan] = []
        seen: Set[int] = set()
        cand_ids: List[int] = []
        if res.source_var_id is not None:
            cand_ids.append(res.source_var_id)
        cand_ids.extend(res.source_var_ids)
        cand_ids.extend(res.borrowed_var_ids)
        cand_ids.extend(res.origin_var_ids)
        for vid in cand_ids:
            if vid in seen:
                continue
            seen.add(vid)
            src_st = self._all_vars.get(vid)
            if src_st is not None:
                rels.append(
                    RelatedSpan(
                        src_st.span,
                        f"{label_prefix} `{src_st.name}` declared here (region {src_st.reg}, scope {src_st.scope_depth})",
                        role=role,
                    )
                )
        return rels

    def _collect_slice_borrowed_var_ids(
        self, buf_expr: Expr, buf_res: _ExprResult
    ) -> Tuple[int, ...]:
        bvids: Set[int] = set(buf_res.borrowed_var_ids)
        buf_st: Optional[_BindingState] = None
        if isinstance(buf_expr, IdentExpr):
            buf_st = self._lookup(buf_expr.name)
        elif buf_res.source_var_id is not None:
            buf_st = self._all_vars.get(buf_res.source_var_id)
        if buf_st is not None and isinstance(buf_st.ty, VarArrayTy):
            bvids.add(buf_st.var_id)
        return tuple(sorted(bvids))

    def _check_slice_not_shrunk(self, st: _BindingState, span: SourceSpan) -> None:
        if st.shrunk_by_var is not None:
            rels: List[RelatedSpan] = [
                RelatedSpan(st.span, f"slice `{st.name}` declared here", role="definition")
            ]
            if st.shrunk_by_span is not None:
                rels.append(
                    RelatedSpan(
                        st.shrunk_by_span,
                        f"`{st.shrunk_by_var}` shrunk by `pop(...)` here",
                        role="conflict",
                    )
                )
            raise ZcError.single(
                code="E3007",
                message=(
                    f"slice shrink violation: `{st.name}` borrows `VarArray` `{st.shrunk_by_var}` "
                    f"which was shrunk by `pop({st.shrunk_by_var})`"
                ),
                span=span,
                hint="finish using the borrowed `const T[]`/`mut T[]` slice before calling `pop(...)`, or re-slice after `pop(...)`",
                kind="slice_shrink_violation",
                related=rels,
                facts={
                    "slice": st.name,
                    "backing_array": st.shrunk_by_var,
                    "function": self._fn_name,
                },
            )

    def _check_loop_slice_pops(
        self, outer_ids: Set[int], loop_start: int, span: SourceSpan
    ) -> None:
        for vid in outer_ids:
            st = self._all_vars.get(vid)
            if st is not None and st.borrowed_var_ids and st.last_use >= loop_start:
                self._check_slice_not_shrunk(st, span)

    def _mark_use(self, st: _BindingState) -> int:
        t = self._tick()
        if t > st.last_use:
            st.last_use = t
        return t

    def _record_outer_access(
        self,
        st: _BindingState,
        *,
        is_mut: bool = False,
        is_consume: bool = False,
    ) -> None:
        for log in self._parallel_stack:
            if st.var_id in log.outer_var_ids:
                log.outer_reads.add(st.var_id)
                if is_mut:
                    log.outer_mutations.add(st.var_id)
                if is_consume:
                    log.outer_consumes.add(st.var_id)

    def _make_binding(
        self,
        *,
        name: str,
        ty: Type,
        explicit_mult: Optional[Mult],
        is_mut: bool,
        reg: int,
        birth: int,
        storage_hint: Optional[str],
        ast_node_id: int,
        init_expr_id: Optional[int],
        span: SourceSpan,
        init_res: Optional[_ExprResult] = None,
        is_capture_alias: bool = False,
        is_param: bool = False,
    ) -> _BindingState:
        # Determine multiplicity & strict linearity
        is_lin_struct = is_strict_linear_struct_type(ty, self.tc.structs, self.tc.enums)
        if explicit_mult == Mult.ZERO:
            if is_lin_struct or (init_res is not None and init_res.is_strict_linear):
                raise ZcError.single(
                    code="E3003",
                    message=f"cannot discard linear (`own`) resource into `erased` binding `{name}`",
                    span=span,
                )
            mult = Mult.ZERO
            is_strict_linear = False
            is_region_resource = False
        elif explicit_mult == Mult.ONE:
            mult = Mult.ONE
            is_strict_linear = True
            is_region_resource = not is_copyable_value(ty, self.tc.enums, self.tc.structs)
        elif explicit_mult == Mult.MANY:
            if is_lin_struct or (init_res is not None and init_res.is_strict_linear):
                raise ZcError.single(
                    code="E3003",
                    message=f"cannot promote linear (`own`) resource to `shared` binding `{name}`",
                    span=span,
                )
            mult = Mult.MANY
            is_strict_linear = False
            is_region_resource = False
        else:
            # No explicit qualifier
            if is_lin_struct or (init_res is not None and init_res.is_strict_linear):
                mult = Mult.ONE
                is_strict_linear = True
                is_region_resource = not is_copyable_value(ty, self.tc.enums, self.tc.structs)
            elif isinstance(ty, (VarArrayTy, ChanTy)):
                mult = Mult.MANY
                is_strict_linear = False
                is_region_resource = True
            elif isinstance(ty, EnumTy) and ty.name in self.tc.enums and self.tc.enums[ty.name].is_recursive:
                mult = Mult.MANY
                is_strict_linear = False
                is_region_resource = True
            elif isinstance(ty, OptionTy) and is_linear_default(ty.elem, self.tc.enums):
                mult = Mult.MANY
                is_strict_linear = False
                is_region_resource = True
            elif (
                init_res is not None
                and init_res.is_region_resource
                and not isinstance(ty, FnTy)
                and not is_copyable_value(ty, self.tc.enums, self.tc.structs)
            ):
                mult = Mult.MANY
                is_strict_linear = False
                is_region_resource = True
            else:
                mult = Mult.MANY
                is_strict_linear = False
                is_region_resource = False

        captures = init_res.captures if init_res is not None else ()
        cur_scope_d = len(self._scopes) - 1
        eff_reg = reg
        cap_borrowed_scope = -1
        if contains_slice_type(ty, self.tc.structs, self.tc.enums):
            if init_res is not None:
                eff_reg = max(init_res.reg, init_res.captures_inner_reg) if init_res.captures_inner_reg >= 0 else init_res.reg
            borrow_scope_d = (
                max(init_res.borrow_scope_depth, init_res.captures_inner_scope)
                if init_res is not None
                else cur_scope_d
            )
            if self._contains_fn_type(ty) and init_res is not None and init_res.captures_inner_scope >= 0:
                cap_borrowed_scope = init_res.captures_inner_scope
        elif self._contains_fn_type(ty):
            if init_res is not None:
                if init_res.captures_inner_reg > eff_reg:
                    eff_reg = init_res.captures_inner_reg
                if init_res.captures_inner_scope >= 0:
                    cap_borrowed_scope = init_res.captures_inner_scope
            borrow_scope_d = cur_scope_d
        else:
            if init_res is not None and init_res.reg > eff_reg:
                # Value from inner region cannot outlive its region into outer binding
                if not is_copyable_value(ty, self.tc.enums, self.tc.structs):
                    eff_reg = init_res.reg
            borrow_scope_d = cur_scope_d

        moved_from: Tuple[int, ...] = ()
        if init_res is not None and init_res.source_var_ids:
            moved_from = init_res.source_var_ids
        elif init_res is not None and init_res.source_var_id is not None:
            moved_from = (init_res.source_var_id,)

        st = _BindingState(
            var_id=self._next_id(),
            name=name,
            ty=ty,
            mult=mult,
            rem_mult=mult,
            is_strict_linear=is_strict_linear,
            is_region_resource=is_region_resource,
            is_mut=is_mut,
            reg=eff_reg,
            birth=birth,
            last_use=birth,
            scope_depth=cur_scope_d,
            hoisted_to_caller=False,
            storage_hint=storage_hint,
            is_fifo=(storage_hint == "ring"),
            is_chan=isinstance(ty, ChanTy),
            is_closure=isinstance(ty, FnTy),
            captures=captures,
            ast_node_id=ast_node_id,
            init_expr_id=init_expr_id,
            span=span,
            is_capture_alias=is_capture_alias,
            is_param=is_param,
            chan_is_mpsc=(init_res.chan_is_mpsc if (init_res is not None and isinstance(ty, ChanTy)) else False),
            chan_producers=(init_res.chan_producers if (init_res is not None and isinstance(ty, ChanTy)) else None),
            moved_from_var_ids=moved_from,
            elem_results=(init_res.elem_results if init_res is not None else None),
            borrow_scope_depth=borrow_scope_d,
            borrowed_var_ids=(set(init_res.borrowed_var_ids) if init_res is not None else set()),
            origin_var_ids=(set(init_res.origin_var_ids) if init_res is not None else set()),
            shrunk_by_var=(init_res.shrunk_by_var if init_res is not None else None),
            captures_borrowed_scope=cap_borrowed_scope,
        )
        self._all_vars[st.var_id] = st
        if st.borrowed_var_ids or st.shrunk_by_var is not None:
            self._borrow_tracked_vids.add(st.var_id)
        if not is_capture_alias:
            self._fn_vars.append(st)
        self._scopes[-1].append(st)
        return st

    # ------------------------------------------------------------------
    # Function Analysis
    # ------------------------------------------------------------------

    def _analyze_fn(self, fdef: FnDef) -> FnQttRegionInfo:
        finfo = self.tc.fns[fdef.name]
        self._fn_name = fdef.name
        self._step = 0
        self._reg_depth = 0
        self._max_reg_depth = 0
        self._parallel_depth = 0
        self._scopes = [[]]
        self._all_vars = {}
        self._borrow_tracked_vids = set()
        self._fn_vars = []
        self._fbip_candidates = []
        self._parallel_checks = []
        self._closure_captures = {}
        self._closure_capture_types: Dict[int, Tuple[Type, ...]] = {}
        self._closure_mut_captures: Dict[int, Tuple[str, ...]] = {}
        self._expr_regions = {}
        self._parallel_stack = []
        self._loop_scope_depths = []
        self._block_label_scope_depths: List[Tuple[Optional[str], int]] = []

        # Bind parameters at depth 0, birth = 0
        for p in finfo.params:
            b = self._tick()
            self._make_binding(
                name=p.name,
                ty=p.ty,
                explicit_mult=p.explicit_mult,
                is_mut=p.is_mut,
                reg=0,
                birth=b,
                storage_hint=None,
                ast_node_id=id(p.ast_node),
                init_expr_id=None,
                span=p.ast_node.span,
                is_param=True,
            )

        body_res = self._analyze_block(
            fdef.body,
            target_reg=0,
            is_region_block=False,
            is_fn_tail=True,
        )

        # Check remaining strict-linear variables in param scope (block scope already checked)
        if not self._block_always_returns(fdef.body):
            excluded = set(body_res.source_var_ids)
            if body_res.source_var_id is not None:
                excluded.add(body_res.source_var_id)
            self._check_scope_exit(self._scopes[0], exclude_var_ids=excluded)
        self._scopes = []

        # If function returns value(s) allocated at reg 0 without inner captures, mark DPS hoisted
        self._hoist_returned_vars(body_res)

        # Build IntervalInfo records for non-scalar / tracked allocations
        intervals: List[IntervalInfo] = []
        for st in self._fn_vars:
            if (is_scalar(st.ty) or is_simd_type(st.ty) or isinstance(st.ty, OpaqueTy)) and not st.is_strict_linear and not st.is_closure:
                continue
            death = max(st.birth + 1, st.last_use + 1)
            intervals.append(
                IntervalInfo(
                    var_id=st.var_id,
                    name=st.name,
                    fn_name=fdef.name,
                    ty=st.ty,
                    mult=st.mult,
                    is_mut=st.is_mut,
                    region_depth=st.reg,
                    birth=st.birth,
                    death=death,
                    hoisted_to_caller=st.hoisted_to_caller,
                    storage_hint=st.storage_hint,
                    is_fifo=st.is_fifo,
                    is_chan=st.is_chan,
                    is_closure=st.is_closure,
                    captures=st.captures,
                    ast_node_id=st.ast_node_id,
                    init_expr_id=st.init_expr_id,
                    span=st.span,
                    slice_borrow_span=st.slice_borrow_span,
                )
            )

        return FnQttRegionInfo(
            fn_name=fdef.name,
            intervals=tuple(intervals),
            max_region_depth=self._max_reg_depth,
            fbip_candidates=tuple(self._fbip_candidates),
            parallel_checks=tuple(self._parallel_checks),
            closure_captures=dict(self._closure_captures),
            expr_regions=dict(self._expr_regions),
            closure_capture_types=dict(self._closure_capture_types),
            closure_mut_captures=dict(self._closure_mut_captures),
        )

    def _hoist_returned_vars(self, res: _ExprResult) -> None:
        if res.captures_inner_reg > 0:
            return
        seen: Set[int] = set()
        stack: List[int] = list(res.source_var_ids)
        if res.source_var_id is not None:
            stack.append(res.source_var_id)
        while stack:
            vid = stack.pop()
            if vid in seen or vid not in self._all_vars:
                continue
            seen.add(vid)
            st = self._all_vars[vid]
            if st.reg == 0:
                st.hoisted_to_caller = True
                stack.extend(st.moved_from_var_ids)

    def _check_scope_exit(
        self,
        scope_vars: List[_BindingState],
        *,
        exclude_var_id: Optional[int] = None,
        exclude_var_ids: Optional[Set[int]] = None,
    ) -> None:
        excluded: Set[int] = set(exclude_var_ids) if exclude_var_ids is not None else set()
        if exclude_var_id is not None:
            excluded.add(exclude_var_id)
        for st in scope_vars:
            if st.var_id in excluded:
                continue
            if st.is_strict_linear and st.rem_mult == Mult.ONE:
                raise ZcError.single(
                    code="E3002",
                    message=f"linear (`own`) variable `{st.name}` dropped at end of scope without consumption",
                    span=st.span,
                    kind="linear_unconsumed",
                    facts={"variable": st.name, "multiplicity": st.mult.value, "function": self._fn_name},
                )
            if (
                st.is_chan
                and not st.is_param
                and not st.is_capture_alias
                and st.mult != Mult.ZERO
                and not st.chan_used
            ):
                raise ZcError.single(
                    code="E3002",
                    message=f"channel `{st.name}` created and dropped without use",
                    span=st.span,
                    kind="channel_unused",
                    facts={"variable": st.name, "function": self._fn_name},
                )

    def _check_all_live_before_return(
        self,
        span: SourceSpan,
        *,
        exclude_var_id: Optional[int] = None,
        exclude_var_ids: Optional[Set[int]] = None,
    ) -> None:
        excluded: Set[int] = set(exclude_var_ids) if exclude_var_ids is not None else set()
        if exclude_var_id is not None:
            excluded.add(exclude_var_id)
        for scope in self._scopes:
            for st in scope:
                if st.var_id in excluded:
                    continue
                if st.is_strict_linear and st.rem_mult == Mult.ONE:
                    raise ZcError.single(
                        code="E3002",
                        message=f"linear (`own`) variable `{st.name}` dropped unconsumed before early `return`",
                        span=span,
                        kind="linear_unconsumed",
                        related=(
                            RelatedSpan(st.span, f"linear variable `{st.name}` declared here", role="definition"),
                        ),
                        facts={"variable": st.name, "multiplicity": st.mult.value, "function": self._fn_name},
                    )
                if (
                    st.is_chan
                    and not st.is_param
                    and not st.is_capture_alias
                    and st.mult != Mult.ZERO
                    and not st.chan_used
                ):
                    raise ZcError.single(
                        code="E3002",
                        message=f"channel `{st.name}` created and dropped without use before `return`",
                        span=st.span,
                    )

    # ------------------------------------------------------------------
    # Blocks & Statements
    # ------------------------------------------------------------------

    def _block_always_returns(self, block: Block) -> bool:
        for st in block.stmts:
            if self._stmt_always_returns(st):
                return True
        if block.tail_expr is not None:
            return self._expr_always_returns(block.tail_expr)
        return False

    def _stmt_always_returns(self, stmt: Stmt) -> bool:
        if isinstance(stmt, (ReturnStmt, BreakStmt, ContinueStmt)):
            return True
        if isinstance(stmt, ExprStmt):
            return self._expr_always_returns(stmt.expr)
        return False

    def _expr_always_returns(self, expr: Expr) -> bool:
        if isinstance(expr, Block):
            return self._block_always_returns(expr)
        if isinstance(expr, RegionExpr):
            return self._block_always_returns(expr.body)
        if isinstance(expr, RawBlockExpr):
            return self._block_always_returns(expr.body)
        if isinstance(expr, IfExpr):
            if expr.else_branch is None:
                return False
            then_ret = self._block_always_returns(expr.then_block)
            else_ret = (
                self._block_always_returns(expr.else_branch)
                if isinstance(expr.else_branch, Block)
                else self._expr_always_returns(expr.else_branch)
            )
            return then_ret and else_ret
        if isinstance(expr, MatchExpr):
            return all(self._expr_always_returns(a.body) for a in expr.arms)
        return False

    def _analyze_block(
        self,
        block: Block,
        *,
        target_reg: int,
        is_region_block: bool,
        is_fn_tail: bool = False,
    ) -> _ExprResult:
        if is_region_block:
            self._reg_depth += 1
            if self._reg_depth >= ZC_RD_MAX_DEPTH:
                raise ZcError.single(
                    code="E3006",
                    message=f"region nesting depth exceeds maximum `ZC_RD_MAX_DEPTH` ({ZC_RD_MAX_DEPTH})",
                    span=block.span,
                )
            if self._reg_depth > self._max_reg_depth:
                self._max_reg_depth = self._reg_depth

        cur_reg = self._reg_depth
        self._scopes.append([])
        cur_scope_d = len(self._scopes) - 1
        self._block_label_scope_depths.append((block.label, cur_scope_d))

        for st in block.stmts:
            self._analyze_stmt(st, cur_reg=cur_reg)

        tail_res = _ExprResult(
            reg=cur_reg,
            mult=Mult.MANY,
            is_strict_linear=False,
            is_region_resource=False,
        )
        if block.tail_expr is not None:
            blk_ty = self.tc.type_of(block)
            raw_tail_ty = self.tc.type_of(block.tail_expr)
            is_tail_slice_coerce = isinstance(blk_ty, SliceTy) and raw_tail_ty != blk_ty
            tail_res = self._analyze_expr(
                block.tail_expr,
                cur_reg=cur_reg,
                consume=not is_tail_slice_coerce,
                allow_hoist=(is_fn_tail and not is_region_block),
            )
            if is_tail_slice_coerce:
                self._check_slice_borrow_source(
                    block.tail_expr, tail_res, is_mut=blk_ty.is_mut, span=block.tail_expr.span
                )
            tail_ty = blk_ty if is_tail_slice_coerce else raw_tail_ty
            if is_region_block and not is_copyable_value(
                tail_ty, self.tc.enums, self.tc.structs
            ):
                if tail_res.reg >= cur_reg or tail_res.captures_inner_reg >= cur_reg:
                    rels = self._related_for_result(tail_res, role="origin", label_prefix="resource")
                    rels.append(RelatedSpan(block.span, f"`region` scope (depth {cur_reg}) ends here", role="context"))
                    raise ZcError.single(
                        code="E3006",
                        message="region escape: value allocated inside `region` block cannot outlive its scope",
                        span=block.tail_expr.span,
                        kind="region_escape",
                        related=rels,
                        facts={
                            "region_depth": cur_reg,
                            "value_region": max(tail_res.reg, tail_res.captures_inner_reg),
                            "function": self._fn_name,
                        },
                    )
            if (
                contains_slice_type(tail_ty, self.tc.structs, self.tc.enums)
                or tail_res.captures_inner_scope >= cur_scope_d
            ):
                if (
                    tail_res.borrow_scope_depth >= cur_scope_d
                    or tail_res.captures_inner_scope >= cur_scope_d
                ):
                    is_clo_esc = (
                        self._contains_fn_type(tail_ty)
                        and tail_res.captures_inner_scope >= cur_scope_d
                    )
                    rels = self._related_for_result(tail_res, role="origin", label_prefix="borrowed buffer")
                    if is_clo_esc:
                        raise ZcError.single(
                            code="E3007",
                            message="closure escape: closure capturing borrowed `Slice`/`MutSlice` or local resource cannot outlive its backing scope",
                            span=block.tail_expr.span,
                            hint="avoid returning or storing closures that capture borrowed slices or local `VarArray`s; copy values or call the closure within the buffer's scope",
                            kind="closure_borrow_escape",
                            related=rels,
                            facts={
                                "borrow_scope_depth": tail_res.captures_inner_scope,
                                "block_scope_depth": cur_scope_d,
                                "function": self._fn_name,
                            },
                        )
                    raise ZcError.single(
                        code="E3006",
                        message="region escape: borrowed `Slice`/`MutSlice` cannot outlive the buffer scope it borrows from",
                        span=block.tail_expr.span,
                        kind="escaping_slice",
                        related=rels,
                        facts={
                            "borrow_scope_depth": max(tail_res.borrow_scope_depth, tail_res.captures_inner_scope),
                            "block_scope_depth": cur_scope_d,
                            "function": self._fn_name,
                        },
                    )

        # Check scope exit for variables bound in this block
        self._block_label_scope_depths.pop()
        scope_vars = self._scopes.pop()
        if not self._block_always_returns(block):
            excluded_ids = set(tail_res.source_var_ids)
            if tail_res.source_var_id is not None:
                excluded_ids.add(tail_res.source_var_id)
            self._check_scope_exit(scope_vars, exclude_var_ids=excluded_ids)
            exit_step = self._tick()
            for v in scope_vars:
                if v.var_id not in excluded_ids and exit_step - 1 > v.last_use:
                    # Keep allocation interval at least through its last use / region end if region-bound
                    if is_region_block:
                        v.last_use = max(v.last_use, exit_step - 1)

        if is_region_block:
            self._reg_depth -= 1

        self._expr_regions[id(block)] = tail_res.reg
        return tail_res

    def _analyze_stmt(self, stmt: Stmt, *, cur_reg: int) -> None:
        if isinstance(stmt, LetStmt):
            if stmt.init is None or isinstance(stmt.init, UninitExpr):
                ty = self.tc.bind_types.get(id(stmt.bind), UNKNOWN_TY)
                self._check_chan_payload_size(ty, stmt.span)
                birth = self._tick()
                hint = self._extract_storage_hint(stmt.attrs)
                self._bind_let(
                    stmt.bind,
                    ty=ty,
                    reg=cur_reg,
                    birth=birth,
                    storage_hint=hint,
                    ast_node_id=id(stmt),
                    init_expr_id=(id(stmt.init) if stmt.init is not None else None),
                    init_res=None,
                )
                return
            ty = self.tc.bind_types.get(id(stmt.bind), self.tc.type_of(stmt.init))
            raw_init_ty = self.tc.type_of(stmt.init)
            is_slice_coerce = isinstance(ty, SliceTy) and raw_init_ty != ty
            self._check_chan_payload_size(ty, stmt.span)
            init_res = self._analyze_expr(
                stmt.init, cur_reg=cur_reg, consume=not is_slice_coerce, allow_hoist=False
            )
            if is_slice_coerce:
                assert isinstance(ty, SliceTy)
                self._check_slice_borrow_source(
                    stmt.init, init_res, is_mut=ty.is_mut, span=stmt.init.span
                )
                bvids = self._collect_slice_borrowed_var_ids(stmt.init, init_res)
                if init_res.source_var_id is None and not isinstance(raw_init_ty, SliceTy):
                    cur_sd = len(self._scopes) - 1
                    init_res = _ExprResult(
                        reg=init_res.reg,
                        mult=init_res.mult,
                        is_strict_linear=init_res.is_strict_linear,
                        is_region_resource=init_res.is_region_resource,
                        source_var_id=init_res.source_var_id,
                        source_var_ids=init_res.source_var_ids,
                        captures=init_res.captures,
                        captures_inner_reg=max(init_res.captures_inner_reg, init_res.reg),
                        borrow_scope_depth=max(init_res.borrow_scope_depth, cur_sd),
                        captures_inner_scope=max(init_res.captures_inner_scope, cur_sd),
                        elem_results=init_res.elem_results,
                        chan_is_mpsc=init_res.chan_is_mpsc,
                        chan_producers=init_res.chan_producers,
                        borrowed_var_ids=bvids,
                        shrunk_by_var=init_res.shrunk_by_var,
                    )
                elif bvids != init_res.borrowed_var_ids:
                    init_res = _ExprResult(
                        reg=init_res.reg,
                        mult=init_res.mult,
                        is_strict_linear=init_res.is_strict_linear,
                        is_region_resource=init_res.is_region_resource,
                        source_var_id=init_res.source_var_id,
                        source_var_ids=init_res.source_var_ids,
                        captures=init_res.captures,
                        captures_inner_reg=init_res.captures_inner_reg,
                        borrow_scope_depth=init_res.borrow_scope_depth,
                        captures_inner_scope=init_res.captures_inner_scope,
                        elem_results=init_res.elem_results,
                        chan_is_mpsc=init_res.chan_is_mpsc,
                        chan_producers=init_res.chan_producers,
                        borrowed_var_ids=bvids,
                        shrunk_by_var=init_res.shrunk_by_var,
                    )
            birth = self._tick()
            hint = self._extract_storage_hint(stmt.attrs)
            bound_vars = self._bind_let(
                stmt.bind,
                ty=ty,
                reg=cur_reg,
                birth=birth,
                storage_hint=hint,
                ast_node_id=id(stmt),
                init_expr_id=id(stmt.init),
                init_res=init_res,
            )
            # Attach channel metadata if initialized from ChanNewExpr
            if isinstance(stmt.init, ChanNewExpr) and len(bound_vars) == 1:
                ch_var = bound_vars[0]
                ch_var.chan_is_mpsc = stmt.init.producers is not None
                if isinstance(stmt.init.producers, LitExpr) and isinstance(
                    stmt.init.producers.value, int
                ):
                    ch_var.chan_producers = stmt.init.producers.value
            return

        if isinstance(stmt, AssignStmt):
            lhs_ty = self.tc.type_of(stmt.target)
            rhs_ty = self.tc.type_of(stmt.value)
            is_slice_coerce = isinstance(lhs_ty, SliceTy) and rhs_ty != lhs_ty
            rhs_res = self._analyze_expr(
                stmt.value, cur_reg=cur_reg, consume=not is_slice_coerce, allow_hoist=False
            )
            if is_slice_coerce:
                assert isinstance(lhs_ty, SliceTy)
                self._check_slice_borrow_source(
                    stmt.value, rhs_res, is_mut=lhs_ty.is_mut, span=stmt.value.span
                )
                rhs_bvids = self._collect_slice_borrowed_var_ids(stmt.value, rhs_res)
                if rhs_res.source_var_id is None and not isinstance(rhs_ty, SliceTy):
                    cur_sd = len(self._scopes) - 1
                    rhs_res = _ExprResult(
                        reg=rhs_res.reg,
                        mult=rhs_res.mult,
                        is_strict_linear=rhs_res.is_strict_linear,
                        is_region_resource=rhs_res.is_region_resource,
                        source_var_id=rhs_res.source_var_id,
                        source_var_ids=rhs_res.source_var_ids,
                        captures=rhs_res.captures,
                        captures_inner_reg=max(rhs_res.captures_inner_reg, rhs_res.reg),
                        borrow_scope_depth=max(rhs_res.borrow_scope_depth, cur_sd),
                        captures_inner_scope=max(rhs_res.captures_inner_scope, cur_sd),
                        elem_results=rhs_res.elem_results,
                        chan_is_mpsc=rhs_res.chan_is_mpsc,
                        chan_producers=rhs_res.chan_producers,
                        borrowed_var_ids=rhs_bvids,
                        shrunk_by_var=rhs_res.shrunk_by_var,
                    )
                elif rhs_bvids != rhs_res.borrowed_var_ids:
                    rhs_res = _ExprResult(
                        reg=rhs_res.reg,
                        mult=rhs_res.mult,
                        is_strict_linear=rhs_res.is_strict_linear,
                        is_region_resource=rhs_res.is_region_resource,
                        source_var_id=rhs_res.source_var_id,
                        source_var_ids=rhs_res.source_var_ids,
                        captures=rhs_res.captures,
                        captures_inner_reg=rhs_res.captures_inner_reg,
                        borrow_scope_depth=rhs_res.borrow_scope_depth,
                        captures_inner_scope=rhs_res.captures_inner_scope,
                        elem_results=rhs_res.elem_results,
                        chan_is_mpsc=rhs_res.chan_is_mpsc,
                        chan_producers=rhs_res.chan_producers,
                        borrowed_var_ids=rhs_bvids,
                        shrunk_by_var=rhs_res.shrunk_by_var,
                    )
            eff_rhs_ty = lhs_ty if is_slice_coerce else rhs_ty
            # Walk LValue
            cur_lv: Expr = stmt.target
            while isinstance(cur_lv, (FieldExpr, IndexExpr)):
                if isinstance(cur_lv, IndexExpr):
                    self._analyze_expr(cur_lv.index, cur_reg=cur_reg, consume=False)
                cur_lv = cur_lv.target
            if isinstance(cur_lv, IdentExpr):
                st = self._lookup(cur_lv.name)
                if st is not None:
                    if st.mult == Mult.ZERO:
                        raise ZcError.single(
                            code="E3004",
                            message=f"cannot mutate `erased` binding `{st.name}` at runtime",
                            span=stmt.span,
                        )
                    self._mark_use(st)
                    if not isinstance(stmt.target, IdentExpr):
                        self._check_slice_not_shrunk(st, stmt.span)
                    self._record_outer_access(st, is_mut=True, is_consume=False)
                    # Check HasTypeConc d_ro mutation
                    for log in self._parallel_stack:
                        if st.var_id in log.outer_var_ids:
                            raise ZcError.single(
                                code="E3008",
                                message=f"cannot mutate outer variable `{st.name}` inside `parallel` (d_ro = {log.d_ro})",
                                span=stmt.span,
                            )
                    # Check outlives: storing inner non-scalar or shorter-lived slice into outer binding
                    if (
                        not is_copyable_value(eff_rhs_ty, self.tc.enums, self.tc.structs)
                        and (rhs_res.reg > st.reg or rhs_res.captures_inner_reg > st.reg)
                    ):
                        inner_r = max(rhs_res.reg, rhs_res.captures_inner_reg)
                        rels = [
                            RelatedSpan(
                                st.span,
                                f"outer binding `{st.name}` declared here (region {st.reg})",
                                role="definition",
                            )
                        ]
                        rels.extend(self._related_for_result(rhs_res, role="origin", label_prefix="inner value"))
                        raise ZcError.single(
                            code="E3007",
                            message=f"outlives violation: outer `{st.name}` (region {st.reg}) cannot store shorter-lived value from region {inner_r}",
                            span=stmt.span,
                            kind="outlives_violation",
                            related=rels,
                            facts={
                                "target": st.name,
                                "outer_region": st.reg,
                                "inner_region": inner_r,
                                "function": self._fn_name,
                            },
                        )
                    if (
                        contains_slice_type(eff_rhs_ty, self.tc.structs, self.tc.enums)
                        or rhs_res.captures_inner_scope > st.scope_depth
                    ) and (
                        rhs_res.borrow_scope_depth > st.scope_depth
                        or rhs_res.captures_inner_scope > st.scope_depth
                    ):
                        inner_sd = max(rhs_res.borrow_scope_depth, rhs_res.captures_inner_scope)
                        rels = [
                            RelatedSpan(
                                st.span,
                                f"outer slice binding `{st.name}` declared here (scope {st.scope_depth})",
                                role="definition",
                            )
                        ]
                        rels.extend(self._related_for_result(rhs_res, role="origin", label_prefix="borrowed buffer"))
                        raise ZcError.single(
                            code="E3007",
                            message=f"outlives violation: outer `{st.name}` cannot store borrowed `Slice`/`MutSlice` referencing shorter-lived inner scope",
                            span=stmt.span,
                            kind="escaping_slice",
                            related=rels,
                            facts={
                                "target": st.name,
                                "outer_scope": st.scope_depth,
                                "inner_scope": inner_sd,
                                "function": self._fn_name,
                            },
                        )
                    # Monotonically widen binding's tracked borrow scope/region so a later return/escape
                    # cannot smuggle a shorter-lived same-scope buffer through a `let mut s = param;` variable.
                    if contains_slice_type(st.ty, self.tc.structs, self.tc.enums) or contains_slice_type(
                        eff_rhs_ty, self.tc.structs, self.tc.enums
                    ):
                        rhs_bscope = max(rhs_res.borrow_scope_depth, rhs_res.captures_inner_scope)
                        if rhs_bscope > st.borrow_scope_depth:
                            st.borrow_scope_depth = rhs_bscope
                        rhs_reg = max(rhs_res.reg, rhs_res.captures_inner_reg)
                        if rhs_reg > st.reg:
                            st.reg = rhs_reg
                        if isinstance(stmt.target, IdentExpr):
                            st.borrowed_var_ids = set(rhs_res.borrowed_var_ids)
                            st.shrunk_by_var = rhs_res.shrunk_by_var
                        else:
                            st.borrowed_var_ids.update(rhs_res.borrowed_var_ids)
                            if rhs_res.shrunk_by_var is not None and st.shrunk_by_var is None:
                                st.shrunk_by_var = rhs_res.shrunk_by_var
                        if st.borrowed_var_ids or st.shrunk_by_var is not None:
                            self._borrow_tracked_vids.add(st.var_id)
                    if self._contains_fn_type(st.ty) or self._contains_fn_type(eff_rhs_ty):
                        if rhs_res.captures_inner_scope > st.captures_borrowed_scope:
                            st.captures_borrowed_scope = rhs_res.captures_inner_scope
                        if rhs_res.captures_inner_reg > st.reg:
                            st.reg = rhs_res.captures_inner_reg
                        st.borrowed_var_ids.update(rhs_res.borrowed_var_ids)
                        st.origin_var_ids.update(rhs_res.origin_var_ids)
                        if st.borrowed_var_ids or st.shrunk_by_var is not None:
                            self._borrow_tracked_vids.add(st.var_id)
            return

        if isinstance(stmt, WhileStmt):
            snap = self._snapshot_rem()
            outer_ids = set(snap.keys())
            loop_start = self._tick()
            self._scopes.append([])
            self._analyze_cond_inits(stmt, stmt.cond_inits, cur_reg=cur_reg)
            if not (stmt.is_bare_decl_cond and id(stmt) in self.tc.cond_opt_unwraps):
                self._analyze_expr(stmt.cond, cur_reg=cur_reg, consume=True)
            self._loop_scope_depths.append((stmt.label, len(self._scopes)))
            try:
                self._analyze_block(
                    stmt.body, target_reg=cur_reg, is_region_block=False, is_fn_tail=False
                )
            finally:
                self._loop_scope_depths.pop()
                w_scope = self._scopes.pop()
                self._check_scope_exit(w_scope)
            loop_end = self._tick()
            self._check_loop_consumption(snap, outer_ids, stmt.span)
            self._check_loop_slice_pops(outer_ids, loop_start, stmt.span)
            self._extend_loop_uses(outer_ids, loop_start, loop_end)
            return

        if isinstance(stmt, ForEachStmt):
            self._analyze_expr(stmt.iterable, cur_reg=cur_reg, consume=False)
            snap = self._snapshot_rem()
            outer_ids = set(snap.keys())
            loop_start = self._tick()
            self._scopes.append([])
            fe_info = self.tc.for_each_info.get(id(stmt))
            from zclang.typesys import RowViewTy
            row_ty: Type = (
                RowViewTy(fe_info.table_name, fe_info.state_name, fe_info.is_instance)
                if fe_info is not None
                else UNKNOWN_TY
            )
            self._make_binding(
                name=stmt.var,
                ty=row_ty,
                explicit_mult=Mult.MANY,
                is_mut=True,
                reg=cur_reg,
                birth=self._tick(),
                storage_hint=None,
                ast_node_id=id(stmt),
                init_expr_id=None,
                span=stmt.span,
            )
            self._loop_scope_depths.append((stmt.label, len(self._scopes)))
            try:
                self._analyze_block(
                    stmt.body, target_reg=cur_reg, is_region_block=False, is_fn_tail=False
                )
            finally:
                self._loop_scope_depths.pop()
                self._scopes.pop()
            loop_end = self._tick()
            self._check_loop_consumption(snap, outer_ids, stmt.span)
            self._check_loop_slice_pops(outer_ids, loop_start, stmt.span)
            self._extend_loop_uses(outer_ids, loop_start, loop_end)
            return

        if isinstance(stmt, ForStmt):
            self._analyze_expr(stmt.start, cur_reg=cur_reg, consume=True)
            self._analyze_expr(stmt.end, cur_reg=cur_reg, consume=True)
            snap = self._snapshot_rem()
            outer_ids = set(snap.keys())
            loop_start = self._tick()
            self._scopes.append([])
            idx_ty = self.tc.type_of(stmt.start)
            self._make_binding(
                name=stmt.var,
                ty=idx_ty,
                explicit_mult=Mult.MANY,
                is_mut=False,
                reg=cur_reg,
                birth=self._tick(),
                storage_hint=None,
                ast_node_id=id(stmt),
                init_expr_id=None,
                span=stmt.span,
            )
            self._loop_scope_depths.append((stmt.label, len(self._scopes)))
            try:
                self._analyze_block(
                    stmt.body, target_reg=cur_reg, is_region_block=False, is_fn_tail=False
                )
            finally:
                self._loop_scope_depths.pop()
                self._scopes.pop()
            loop_end = self._tick()
            self._check_loop_consumption(snap, outer_ids, stmt.span)
            self._check_loop_slice_pops(outer_ids, loop_start, stmt.span)
            self._extend_loop_uses(outer_ids, loop_start, loop_end)
            return

        if isinstance(stmt, (BreakStmt, ContinueStmt)):
            if self._loop_scope_depths:
                min_sd = self._loop_scope_depths[-1][1]
                if stmt.label is not None:
                    for lbl, sd in reversed(self._loop_scope_depths):
                        if lbl == stmt.label:
                            min_sd = sd
                            break
                for scope in self._scopes[min_sd:]:
                    self._check_scope_exit(scope)
            return

        if isinstance(stmt, ReturnStmt):
            excluded_ret: Set[int] = set()
            if stmt.value is not None:
                fn_ret_ty = self.tc.fns[self._fn_name].return_type
                raw_ret_ty = self.tc.type_of(stmt.value)
                is_ret_slice_coerce = isinstance(fn_ret_ty, SliceTy) and raw_ret_ty != fn_ret_ty
                res = self._analyze_expr(
                    stmt.value, cur_reg=cur_reg, consume=not is_ret_slice_coerce, allow_hoist=True
                )
                if is_ret_slice_coerce:
                    assert isinstance(fn_ret_ty, SliceTy)
                    self._check_slice_borrow_source(
                        stmt.value, res, is_mut=fn_ret_ty.is_mut, span=stmt.value.span
                    )
                excluded_ret.update(res.source_var_ids)
                if res.source_var_id is not None:
                    excluded_ret.add(res.source_var_id)
                ret_ty = fn_ret_ty if is_ret_slice_coerce else raw_ret_ty
                if not is_copyable_value(ret_ty, self.tc.enums, self.tc.structs):
                    if res.reg > 0 or res.captures_inner_reg > 0:
                        rels = self._related_for_result(res, role="origin", label_prefix="inner resource")
                        raise ZcError.single(
                            code="E3006",
                            message="region escape: cannot `return` value referencing inner `region` scope",
                            span=stmt.span,
                            kind="region_escape",
                            related=rels,
                            facts={
                                "value_region": max(res.reg, res.captures_inner_reg),
                                "function": self._fn_name,
                            },
                        )
                if (
                    contains_slice_type(ret_ty, self.tc.structs, self.tc.enums)
                    or res.captures_inner_scope > 0
                ):
                    if res.borrow_scope_depth > 0 or res.captures_inner_scope > 0:
                        is_clo_ret_esc = (
                            self._contains_fn_type(ret_ty) and res.captures_inner_scope > 0
                        )
                        rels = self._related_for_result(res, role="origin", label_prefix="local buffer")
                        if is_clo_ret_esc:
                            raise ZcError.single(
                                code="E3007",
                                message="closure escape: cannot `return` closure capturing borrowed `Slice`/`MutSlice` or local resource",
                                span=stmt.span,
                                hint="avoid returning closures that capture borrowed slices or local `VarArray`s; copy scalar/owned values instead",
                                kind="closure_borrow_escape",
                                related=rels,
                                facts={
                                    "borrow_scope_depth": res.captures_inner_scope,
                                    "function": self._fn_name,
                                },
                            )
                        raise ZcError.single(
                            code="E3006",
                            message="region escape: cannot `return` borrowed `Slice`/`MutSlice` referencing local buffer",
                            span=stmt.span,
                            kind="escaping_slice",
                            related=rels,
                            facts={
                                "borrow_scope_depth": max(res.borrow_scope_depth, res.captures_inner_scope),
                                "function": self._fn_name,
                            },
                        )
                self._hoist_returned_vars(res)
            self._check_all_live_before_return(stmt.span, exclude_var_ids=excluded_ret)
            return

        if isinstance(stmt, BlockYieldStmt):
            if stmt.value is not None:
                yres = self._analyze_expr(stmt.value, cur_reg=cur_reg, consume=True, allow_hoist=False)
                yty = self.tc.type_of(stmt.value)
                target_sd = len(self._scopes) - 1
                if stmt.label is not None:
                    for lbl, sd in reversed(self._block_label_scope_depths):
                        if lbl == stmt.label:
                            target_sd = sd
                            break
                elif self._block_label_scope_depths:
                    target_sd = self._block_label_scope_depths[-1][1]
                if (
                    contains_slice_type(yty, self.tc.structs, self.tc.enums)
                    or yres.captures_inner_scope >= target_sd
                ) and (
                    yres.borrow_scope_depth >= target_sd
                    or yres.captures_inner_scope >= target_sd
                ):
                    is_clo_y = self._contains_fn_type(yty) and yres.captures_inner_scope >= target_sd
                    raise ZcError.single(
                        code="E3007" if is_clo_y else "E3006",
                        message=(
                            "closure escape: cannot yield closure capturing borrowed `Slice`/`MutSlice` or local resource out of block"
                            if is_clo_y
                            else "region escape: cannot yield borrowed `Slice`/`MutSlice` referencing local buffer out of block"
                        ),
                        span=stmt.span,
                        kind="closure_borrow_escape" if is_clo_y else "escaping_slice",
                    )
            return

        if isinstance(stmt, DeferStmt):
            self._analyze_expr(stmt.body, cur_reg=cur_reg, consume=False)
            return

        if isinstance(stmt, GhostStmt):
            return

        if isinstance(stmt, ExprStmt):
            res = self._analyze_expr(stmt.expr, cur_reg=cur_reg, consume=False)
            et = self.tc.type_of(stmt.expr)
            if is_strict_linear_struct_type(et, self.tc.structs, self.tc.enums) and not isinstance(stmt.expr, IdentExpr):
                raise ZcError.single(
                    code="E3002",
                    message=f"linear struct value of type `{et.pretty()}` discarded without consumption",
                    span=stmt.expr.span,
                    kind="linear_unconsumed",
                    facts={"type": et.pretty(), "function": self._fn_name},
                )
            _ = res
            return

    def _contains_fn_type(self, ty: Type, _seen: Optional[Set[str]] = None) -> bool:
        if isinstance(ty, FnTy):
            return True
        if isinstance(ty, (OptionTy, FixedArrayTy, VarArrayTy, SliceTy, ChanTy)):
            return self._contains_fn_type(ty.elem, _seen)
        if isinstance(ty, ResultTy):
            return self._contains_fn_type(ty.ok, _seen) or self._contains_fn_type(ty.err, _seen)
        if isinstance(ty, TupleTy):
            return any(self._contains_fn_type(e, _seen) for e in ty.elems)
        if isinstance(ty, StructTy):
            seen = set() if _seen is None else _seen
            if ty.name in seen:
                return False
            seen.add(ty.name)
            sinfo = self.tc.structs.get(ty.name)
            if sinfo is None:
                return False
            return any(self._contains_fn_type(f.ty, seen) for f in sinfo.fields)
        if isinstance(ty, EnumTy):
            seen = set() if _seen is None else _seen
            if ty.name in seen:
                return False
            seen.add(ty.name)
            einfo = self.tc.enums.get(ty.name)
            if einfo is None:
                return False
            return any(
                self._contains_fn_type(pt, seen)
                for v in einfo.variants
                for pt in v.payload_types
            )
        return False

    def _bind_let(
        self,
        bind: LetBind,
        *,
        ty: Type,
        reg: int,
        birth: int,
        storage_hint: Optional[str],
        ast_node_id: int,
        init_expr_id: Optional[int],
        init_res: Optional[_ExprResult],
    ) -> List[_BindingState]:
        if isinstance(bind, IdentBind):
            st = self._make_binding(
                name=bind.name,
                ty=ty,
                explicit_mult=mult_from_qual(bind.mult),
                is_mut=bind.is_mut,
                reg=reg,
                birth=birth,
                storage_hint=storage_hint,
                ast_node_id=ast_node_id,
                init_expr_id=init_expr_id,
                span=bind.span,
                init_res=init_res,
            )
            return [st]
        if isinstance(bind, TupleBind):
            assert isinstance(ty, TupleTy)
            out: List[_BindingState] = []
            for idx, (sub_b, sub_t) in enumerate(zip(bind.elems, ty.elems)):
                sub_res: Optional[_ExprResult] = None
                if (
                    init_res is not None
                    and init_res.elem_results is not None
                    and idx < len(init_res.elem_results)
                ):
                    sub_res = init_res.elem_results[idx]
                elif init_res is not None:
                    sub_is_copy = is_copyable_value(sub_t, self.tc.enums, self.tc.structs)
                    sub_has_slice = contains_slice_type(sub_t, self.tc.structs, self.tc.enums)
                    sub_res = _ExprResult(
                        reg=reg if (sub_is_copy and not sub_has_slice) else init_res.reg,
                        mult=Mult.MANY if sub_is_copy else init_res.mult,
                        is_strict_linear=False if sub_is_copy else init_res.is_strict_linear,
                        is_region_resource=False
                        if sub_is_copy
                        else (init_res.is_region_resource or is_linear_default(sub_t, self.tc.enums)),
                        captures=() if sub_is_copy else init_res.captures,
                        captures_inner_reg=-1 if (sub_is_copy and not sub_has_slice) else init_res.captures_inner_reg,
                        borrow_scope_depth=init_res.borrow_scope_depth if sub_has_slice else 0,
                        captures_inner_scope=init_res.captures_inner_scope if sub_has_slice else -1,
                    )
                out.extend(
                    self._bind_let(
                        sub_b,
                        ty=sub_t,
                        reg=reg,
                        birth=birth,
                        storage_hint=storage_hint,
                        ast_node_id=ast_node_id,
                        init_expr_id=None,
                        init_res=sub_res,
                    )
                )
            return out
        return []

    def _check_loop_consumption(
        self, snap: Dict[int, Mult], outer_ids: Set[int], span: SourceSpan
    ) -> None:
        for vid in outer_ids:
            st = self._all_vars[vid]
            if (st.is_strict_linear or st.is_region_resource) and snap[vid] != st.rem_mult:
                raise ZcError.single(
                    code="E3001",
                    message=f"linear/region variable `{st.name}` cannot be moved/consumed inside a loop body",
                    span=span,
                    hint="move linear/region resources outside loops or pass as `shared` if non-linear",
                )

    def _extend_loop_uses(
        self, outer_ids: Set[int], loop_start: int, loop_end: int
    ) -> None:
        for vid in outer_ids:
            st = self._all_vars[vid]
            if st.last_use >= loop_start:
                st.last_use = max(st.last_use, loop_end)

    # ------------------------------------------------------------------
    # Expressions
    # ------------------------------------------------------------------

    def _analyze_expr(
        self,
        expr: Expr,
        *,
        cur_reg: int,
        consume: bool,
        allow_hoist: bool = False,
    ) -> _ExprResult:
        res = self._analyze_expr_inner(
            expr, cur_reg=cur_reg, consume=consume, allow_hoist=allow_hoist
        )
        self._expr_regions[id(expr)] = res.reg
        return res

    def _analyze_expr_inner(
        self,
        expr: Expr,
        *,
        cur_reg: int,
        consume: bool,
        allow_hoist: bool,
    ) -> _ExprResult:
        if isinstance(expr, (LitExpr, StateTransitionExpr)):
            return _ExprResult(
                reg=cur_reg,
                mult=Mult.MANY,
                is_strict_linear=False,
                is_region_resource=False,
            )

        if isinstance(expr, BytesLitExpr):
            return _ExprResult(
                reg=0,
                mult=Mult.MANY,
                is_strict_linear=False,
                is_region_resource=False,
                borrow_scope_depth=0,
                captures_inner_scope=0,
            )

        if isinstance(expr, PathExpr):
            return _ExprResult(
                reg=cur_reg,
                mult=Mult.MANY,
                is_strict_linear=False,
                is_region_resource=False,
            )

        if isinstance(expr, IdentExpr):
            if id(expr) in self.tc.ident_ctors:
                return _ExprResult(
                    reg=cur_reg,
                    mult=Mult.MANY,
                    is_strict_linear=False,
                    is_region_resource=False,
                )
            st = self._lookup(expr.name)
            if st is None:
                return _ExprResult(
                    reg=cur_reg,
                    mult=Mult.MANY,
                    is_strict_linear=False,
                    is_region_resource=False,
                )
            if st.mult == Mult.ZERO:
                raise ZcError.single(
                    code="E3004",
                    message=f"cannot use `erased` variable `{st.name}` in a runtime expression",
                    span=expr.span,
                )
            self._mark_use(st)
            self._check_slice_not_shrunk(st, expr.span)
            st.chan_used = True
            if st.rem_mult == Mult.ZERO and (st.is_strict_linear or st.is_region_resource):
                rels: List[RelatedSpan] = [
                    RelatedSpan(st.span, f"linear variable `{st.name}` declared here", role="definition")
                ]
                if st.consumed_span is not None:
                    rels.append(
                        RelatedSpan(
                            st.consumed_span,
                            f"`{st.name}` was already moved/consumed here",
                            role="conflict",
                        )
                    )
                raise ZcError.single(
                    code="E3001",
                    message=f"linear variable `{st.name}` used more than once (already moved/consumed)",
                    span=expr.span,
                    kind="linear_use_after_move",
                    related=rels,
                    facts={"variable": st.name, "multiplicity": st.mult.value, "function": self._fn_name},
                )

            did_consume = False
            if consume and (st.is_strict_linear or st.is_region_resource):
                st.rem_mult = Mult.ZERO
                st.consumed_span = expr.span
                did_consume = True

            self._record_outer_access(st, is_mut=False, is_consume=did_consume)
            eff_scope_d = (
                st.borrow_scope_depth
                if contains_slice_type(st.ty, self.tc.structs, self.tc.enums)
                else st.scope_depth
            )
            eff_cap_scope = (
                eff_scope_d
                if contains_slice_type(st.ty, self.tc.structs, self.tc.enums)
                else -1
            )
            if st.captures_borrowed_scope > eff_cap_scope:
                eff_cap_scope = st.captures_borrowed_scope
            eff_cap_reg = (
                st.reg
                if (not is_copyable_value(st.ty, self.tc.enums, self.tc.structs) or st.captures_borrowed_scope >= 0)
                else -1
            )
            return _ExprResult(
                reg=st.reg,
                mult=st.mult,
                is_strict_linear=st.is_strict_linear,
                is_region_resource=st.is_region_resource,
                source_var_id=st.var_id,
                source_var_ids=(st.var_id,),
                captures=st.captures,
                captures_inner_reg=eff_cap_reg,
                borrow_scope_depth=eff_scope_d,
                captures_inner_scope=eff_cap_scope,
                elem_results=st.elem_results,
                chan_is_mpsc=st.chan_is_mpsc,
                chan_producers=st.chan_producers,
                borrowed_var_ids=tuple(sorted(st.borrowed_var_ids)),
                origin_var_ids=tuple(sorted(st.origin_var_ids)),
                shrunk_by_var=st.shrunk_by_var,
            )

        if isinstance(expr, UnaryExpr):
            return self._analyze_expr(expr.operand, cur_reg=cur_reg, consume=True)

        if isinstance(expr, BinExpr):
            self._analyze_expr(expr.left, cur_reg=cur_reg, consume=True)
            self._analyze_expr(expr.right, cur_reg=cur_reg, consume=True)
            return _ExprResult(
                reg=cur_reg,
                mult=Mult.MANY,
                is_strict_linear=False,
                is_region_resource=False,
            )

        if isinstance(expr, CastExpr):
            return self._analyze_expr(expr.expr, cur_reg=cur_reg, consume=True)

        if isinstance(expr, TupleExpr):
            max_reg = cur_reg
            any_strict = False
            any_res = False
            max_cap = -1
            max_bscope = 0
            max_cap_scope = -1
            elem_res: List[_ExprResult] = []
            tup_bvids: Set[int] = set()
            tup_shrunk: Optional[str] = None
            for el in expr.elems:
                r = self._analyze_expr(el, cur_reg=cur_reg, consume=True)
                elem_res.append(r)
                tup_bvids.update(r.borrowed_var_ids)
                if r.shrunk_by_var is not None and tup_shrunk is None:
                    tup_shrunk = r.shrunk_by_var
                if r.reg > max_reg:
                    max_reg = r.reg
                if r.captures_inner_reg > max_cap:
                    max_cap = r.captures_inner_reg
                if r.borrow_scope_depth > max_bscope:
                    max_bscope = r.borrow_scope_depth
                if r.captures_inner_scope > max_cap_scope:
                    max_cap_scope = r.captures_inner_scope
                any_strict = any_strict or r.is_strict_linear
                any_res = any_res or r.is_region_resource
            return _ExprResult(
                reg=max_reg,
                mult=Mult.ONE if any_strict else Mult.MANY,
                is_strict_linear=any_strict,
                is_region_resource=any_res,
                captures_inner_reg=max_cap,
                borrow_scope_depth=max_bscope,
                captures_inner_scope=max_cap_scope,
                elem_results=tuple(elem_res),
                borrowed_var_ids=tuple(sorted(tup_bvids)),
                shrunk_by_var=tup_shrunk,
            )

        if isinstance(expr, TupleIndexExpr):
            # Projecting scalar field from tuple does not consume whole tuple unless non-copyable
            sub = self._analyze_expr(expr.target, cur_reg=cur_reg, consume=False)
            elem_ty = self.tc.type_of(expr)
            if sub.elem_results is not None and 0 <= expr.index < len(sub.elem_results):
                el_r = sub.elem_results[expr.index]
                if contains_slice_type(elem_ty, self.tc.structs, self.tc.enums):
                    return _ExprResult(
                        reg=el_r.reg,
                        mult=el_r.mult,
                        is_strict_linear=el_r.is_strict_linear,
                        is_region_resource=el_r.is_region_resource,
                        source_var_id=el_r.source_var_id,
                        source_var_ids=el_r.source_var_ids,
                        captures_inner_reg=el_r.captures_inner_reg,
                        borrow_scope_depth=el_r.borrow_scope_depth,
                        captures_inner_scope=el_r.captures_inner_scope,
                        elem_results=el_r.elem_results,
                        borrowed_var_ids=el_r.borrowed_var_ids or sub.borrowed_var_ids,
                        shrunk_by_var=el_r.shrunk_by_var or sub.shrunk_by_var,
                    )
            if is_copyable_value(elem_ty, self.tc.enums, self.tc.structs):
                if contains_slice_type(elem_ty, self.tc.structs, self.tc.enums):
                    return sub
                return _ExprResult(
                    reg=cur_reg,
                    mult=Mult.MANY,
                    is_strict_linear=False,
                    is_region_resource=False,
                )
            return sub

        if isinstance(expr, FieldExpr):
            sub = self._analyze_expr(expr.target, cur_reg=cur_reg, consume=False)
            fty = self.tc.type_of(expr)
            if is_copyable_value(fty, self.tc.enums, self.tc.structs):
                if contains_slice_type(fty, self.tc.structs, self.tc.enums):
                    return sub
                return _ExprResult(
                    reg=cur_reg,
                    mult=Mult.MANY,
                    is_strict_linear=False,
                    is_region_resource=False,
                )
            return sub

        if isinstance(expr, IndexExpr):
            # Borrowing arr[i]
            self._analyze_expr(expr.target, cur_reg=cur_reg, consume=False)
            self._analyze_expr(expr.index, cur_reg=cur_reg, consume=False)
            elem_ty = self.tc.type_of(expr)
            if is_copyable_value(elem_ty, self.tc.enums, self.tc.structs):
                return _ExprResult(
                    reg=cur_reg,
                    mult=Mult.MANY,
                    is_strict_linear=False,
                    is_region_resource=False,
                )
            return _ExprResult(
                reg=cur_reg,
                mult=Mult.MANY,
                is_strict_linear=False,
                is_region_resource=True,
            )

        if isinstance(expr, SubSliceExpr):
            buf_res = self._analyze_expr(expr.target, cur_reg=cur_reg, consume=False)
            self._analyze_expr(expr.start, cur_reg=cur_reg, consume=False)
            self._analyze_expr(expr.end, cur_reg=cur_reg, consume=False)
            sl_ty = self.tc.type_of(expr)
            eff_is_mut = expr.is_mut or (isinstance(sl_ty, SliceTy) and sl_ty.is_mut)
            self._check_slice_borrow_source(
                expr.target, buf_res, is_mut=eff_is_mut, span=expr.span
            )
            buf_scope_d = buf_res.borrow_scope_depth
            if buf_res.source_var_id is None and not isinstance(self.tc.type_of(expr.target), SliceTy):
                buf_scope_d = len(self._scopes) - 1
            orig_ids: Set[int] = set(buf_res.origin_var_ids)
            if buf_res.source_var_id is not None:
                orig_ids.add(buf_res.source_var_id)
            elif isinstance(expr.target, IdentExpr):
                t_st = self._lookup(expr.target.name)
                if t_st is not None:
                    orig_ids.add(t_st.var_id)
            return _ExprResult(
                reg=buf_res.reg,
                mult=Mult.MANY,
                is_strict_linear=False,
                is_region_resource=False,
                captures_inner_reg=buf_res.reg,
                borrow_scope_depth=buf_scope_d,
                captures_inner_scope=buf_scope_d,
                borrowed_var_ids=self._collect_slice_borrowed_var_ids(expr.target, buf_res),
                origin_var_ids=tuple(sorted(orig_ids)),
                shrunk_by_var=buf_res.shrunk_by_var,
            )

        if isinstance(expr, VarArrayNewExpr):
            self._analyze_expr(expr.cap, cur_reg=cur_reg, consume=False)
            return _ExprResult(
                reg=cur_reg,
                mult=Mult.MANY,
                is_strict_linear=False,
                is_region_resource=True,
            )

        if isinstance(expr, VarArrayLitExpr):
            for el in expr.elems:
                r = self._analyze_expr(el, cur_reg=cur_reg, consume=True)
                el_ty = self.tc.type_of(el)
                if not is_copyable_value(el_ty, self.tc.enums, self.tc.structs):
                    if r.reg > cur_reg or r.captures_inner_reg > cur_reg:
                        raise ZcError.single(
                            code="E3007",
                            message="outlives violation: `VarArray` cannot store value from shorter-lived inner region",
                            span=el.span,
                        )
            return _ExprResult(
                reg=cur_reg,
                mult=Mult.MANY,
                is_strict_linear=False,
                is_region_resource=True,
            )

        if isinstance(expr, ArrayRepeatExpr):
            r = self._analyze_expr(expr.value, cur_reg=cur_reg, consume=True)
            el_ty = self.tc.type_of(expr.value)
            is_copy = is_copyable_value(el_ty, self.tc.enums, self.tc.structs)
            return _ExprResult(
                reg=max(cur_reg, r.reg) if not is_copy else cur_reg,
                mult=Mult.MANY,
                is_strict_linear=False,
                is_region_resource=not is_copy,
            )

        if isinstance(expr, ArrayFillExpr):
            max_r = cur_reg
            any_res = False
            for pe in expr.prefix:
                r = self._analyze_expr(pe, cur_reg=cur_reg, consume=True)
                el_ty = self.tc.type_of(pe)
                if not is_copyable_value(el_ty, self.tc.enums, self.tc.structs):
                    any_res = True
                    max_r = max(max_r, r.reg)
            for ent in expr.entries:
                self._analyze_expr(ent.start, cur_reg=cur_reg, consume=False)
                if ent.end is not None:
                    self._analyze_expr(ent.end, cur_reg=cur_reg, consume=False)
                r = self._analyze_expr(ent.value, cur_reg=cur_reg, consume=True)
                el_ty = self.tc.type_of(ent.value)
                if not is_copyable_value(el_ty, self.tc.enums, self.tc.structs):
                    any_res = True
                    max_r = max(max_r, r.reg)
            if expr.fill is not None:
                r = self._analyze_expr(expr.fill, cur_reg=cur_reg, consume=True)
                el_ty = self.tc.type_of(expr.fill)
                if not is_copyable_value(el_ty, self.tc.enums, self.tc.structs):
                    any_res = True
                    max_r = max(max_r, r.reg)
            return _ExprResult(
                reg=max_r,
                mult=Mult.MANY,
                is_strict_linear=False,
                is_region_resource=any_res,
            )

        if isinstance(expr, RangeExpr):
            self._analyze_expr(expr.start, cur_reg=cur_reg, consume=False)
            self._analyze_expr(expr.end, cur_reg=cur_reg, consume=False)
            return _ExprResult(
                reg=cur_reg,
                mult=Mult.MANY,
                is_strict_linear=False,
                is_region_resource=False,
            )

        if isinstance(expr, UninitExpr):
            return _ExprResult(
                reg=cur_reg,
                mult=Mult.MANY,
                is_strict_linear=False,
                is_region_resource=False,
            )

        if isinstance(expr, ArrayLitExpr):
            if isinstance(self.tc.type_of(expr), VarArrayTy):
                for el in expr.elems:
                    r = self._analyze_expr(el, cur_reg=cur_reg, consume=True)
                    el_ty = self.tc.type_of(el)
                    if not is_copyable_value(el_ty, self.tc.enums, self.tc.structs):
                        if r.reg > cur_reg or r.captures_inner_reg > cur_reg:
                            raise ZcError.single(
                                code="E3007",
                                message="outlives violation: `VarArray` cannot store value from shorter-lived inner region",
                                span=el.span,
                            )
                return _ExprResult(
                    reg=cur_reg,
                    mult=Mult.MANY,
                    is_strict_linear=False,
                    is_region_resource=True,
                )
            max_r = cur_reg
            any_res = False
            for el in expr.elems:
                r = self._analyze_expr(el, cur_reg=cur_reg, consume=True)
                el_ty = self.tc.type_of(el)
                if not is_copyable_value(el_ty, self.tc.enums, self.tc.structs):
                    any_res = True
                    if r.reg > max_r:
                        max_r = r.reg
            return _ExprResult(
                reg=max_r,
                mult=Mult.MANY,
                is_strict_linear=False,
                is_region_resource=any_res,
            )

        if isinstance(expr, ChanNewExpr):
            ch_ty = self.tc.type_of(expr)
            self._check_chan_payload_size(ch_ty, expr.span)
            prod_count: Optional[int] = None
            if expr.producers is not None:
                self._analyze_expr(expr.producers, cur_reg=cur_reg, consume=False)
                if isinstance(expr.producers, LitExpr) and isinstance(
                    expr.producers.value, int
                ):
                    prod_count = expr.producers.value
            self._analyze_expr(expr.cap, cur_reg=cur_reg, consume=False)
            return _ExprResult(
                reg=cur_reg,
                mult=Mult.MANY,
                is_strict_linear=False,
                is_region_resource=True,
                chan_is_mpsc=(expr.producers is not None),
                chan_producers=prod_count,
            )

        if isinstance(expr, Block):
            return self._analyze_block(
                expr, target_reg=cur_reg, is_region_block=False, is_fn_tail=allow_hoist
            )

        if isinstance(expr, RegionExpr):
            return self._analyze_block(
                expr.body, target_reg=cur_reg, is_region_block=True, is_fn_tail=False
            )

        if isinstance(expr, RawBlockExpr):
            return self._analyze_block(
                expr.body, target_reg=cur_reg, is_region_block=False, is_fn_tail=allow_hoist
            )

        if isinstance(expr, ChainedCmpExpr):
            for opnd in expr.operands:
                self._analyze_expr(opnd, cur_reg=cur_reg, consume=True)
            return _ExprResult(
                reg=cur_reg, mult=Mult.MANY, is_strict_linear=False, is_region_resource=False
            )

        if isinstance(expr, TernaryExpr):
            return self._analyze_ternary_expr(expr, cur_reg=cur_reg, allow_hoist=allow_hoist)

        if isinstance(expr, SizeofExpr):
            return _ExprResult(
                reg=cur_reg, mult=Mult.MANY, is_strict_linear=False, is_region_resource=False
            )

        if isinstance(expr, IfExpr):
            return self._analyze_if_expr(expr, cur_reg=cur_reg, allow_hoist=allow_hoist)

        if isinstance(expr, MatchExpr):
            return self._analyze_match_expr(expr, cur_reg=cur_reg, allow_hoist=allow_hoist)

        if isinstance(expr, ClosureExpr):
            return self._analyze_closure_expr(expr, cur_reg=cur_reg)

        if isinstance(expr, ParallelExpr):
            return self._analyze_parallel_expr(expr, cur_reg=cur_reg)

        if isinstance(expr, StructLitExpr):
            res_ty = self.tc.type_of(expr)
            assert isinstance(res_ty, StructTy)
            sinfo = self.tc.structs[res_ty.name]
            max_reg = cur_reg
            max_cap = -1
            max_bscope = 0
            max_cap_scope = -1
            sl_bvids: Set[int] = set()
            sl_oids: Set[int] = set()
            sl_shrunk: Optional[str] = None
            for fname, fexpr in expr.fields:
                fty = sinfo.field_map[fname].ty
                is_sl_coerce = isinstance(fty, SliceTy) and self.tc.type_of(fexpr) != fty
                r = self._analyze_expr(fexpr, cur_reg=cur_reg, consume=not is_sl_coerce)
                if is_sl_coerce:
                    assert isinstance(fty, SliceTy)
                    self._check_slice_borrow_source(
                        fexpr, r, is_mut=fty.is_mut, span=fexpr.span
                    )
                    sl_bvids.update(self._collect_slice_borrowed_var_ids(fexpr, r))
                    fbscope = r.borrow_scope_depth
                    if r.source_var_id is None and not isinstance(self.tc.type_of(fexpr), SliceTy):
                        fbscope = len(self._scopes) - 1
                    if fbscope > max_bscope:
                        max_bscope = fbscope
                    if fbscope > max_cap_scope:
                        max_cap_scope = fbscope
                else:
                    sl_bvids.update(r.borrowed_var_ids)
                sl_oids.update(r.origin_var_ids)
                if r.shrunk_by_var is not None and sl_shrunk is None:
                    sl_shrunk = r.shrunk_by_var
                if r.reg > max_reg:
                    max_reg = r.reg
                if r.captures_inner_reg > max_cap:
                    max_cap = r.captures_inner_reg
                if r.borrow_scope_depth > max_bscope:
                    max_bscope = r.borrow_scope_depth
                if r.captures_inner_scope > max_cap_scope:
                    max_cap_scope = r.captures_inner_scope
            is_lin_s = is_strict_linear_struct_type(res_ty, self.tc.structs, self.tc.enums)
            return _ExprResult(
                reg=max_reg,
                mult=Mult.ONE if is_lin_s else Mult.MANY,
                is_strict_linear=is_lin_s,
                is_region_resource=not is_copyable_value(res_ty, self.tc.enums, self.tc.structs),
                captures_inner_reg=max_cap,
                borrow_scope_depth=max_bscope,
                captures_inner_scope=max_cap_scope,
                borrowed_var_ids=tuple(sorted(sl_bvids)),
                origin_var_ids=tuple(sorted(sl_oids)),
                shrunk_by_var=sl_shrunk,
            )

        if isinstance(expr, TryExpr):
            inner_ty = self.tc.type_of(expr.expr)
            res = self._analyze_expr(expr.expr, cur_reg=cur_reg, consume=True, allow_hoist=False)
            excluded_try: Set[int] = set(res.source_var_ids)
            if res.source_var_id is not None:
                excluded_try.add(res.source_var_id)
            if isinstance(inner_ty, ResultTy):
                err_ty = inner_ty.err
                if not is_copyable_value(err_ty, self.tc.enums, self.tc.structs):
                    if res.reg > 0 or res.captures_inner_reg > 0:
                        raise ZcError.single(
                            code="E3006",
                            message="region escape: `?` cannot return `Err` referencing inner `region` scope",
                            span=expr.span,
                        )
                if contains_slice_type(err_ty, self.tc.structs, self.tc.enums) or self._contains_fn_type(err_ty):
                    if res.borrow_scope_depth > 0 or res.captures_inner_scope > 0:
                        is_clo_try = self._contains_fn_type(err_ty) and res.captures_inner_scope > 0
                        raise ZcError.single(
                            code="E3007" if is_clo_try else "E3006",
                            message=(
                                "closure escape: `?` cannot return `Err` containing closure capturing borrowed slice or local resource"
                                if is_clo_try
                                else "region escape: `?` cannot return `Err` containing borrowed `Slice`/`MutSlice` referencing local buffer"
                            ),
                            span=expr.span,
                            kind="closure_borrow_escape" if is_clo_try else "escaping_slice",
                        )
            self._check_all_live_before_return(expr.span, exclude_var_ids=excluded_try)
            out_ty = self.tc.type_of(expr)
            return _ExprResult(
                reg=res.reg,
                mult=res.mult,
                is_strict_linear=res.is_strict_linear,
                is_region_resource=not is_copyable_value(out_ty, self.tc.enums, self.tc.structs),
                source_var_id=res.source_var_id,
                source_var_ids=res.source_var_ids,
                captures_inner_reg=res.captures_inner_reg,
                borrow_scope_depth=res.borrow_scope_depth,
                captures_inner_scope=res.captures_inner_scope,
            )

        if isinstance(expr, CallExpr):
            return self._analyze_call_expr(expr, cur_reg=cur_reg)

        return _ExprResult(
            reg=cur_reg,
            mult=Mult.MANY,
            is_strict_linear=False,
            is_region_resource=False,
        )

    @staticmethod
    def _merge_elem_results(
        branch_results: List[_ExprResult],
    ) -> Optional[Tuple[_ExprResult, ...]]:
        if not branch_results:
            return None
        first_elems = branch_results[0].elem_results
        if first_elems is None:
            return None
        n = len(first_elems)
        if any(
            r.elem_results is None or len(r.elem_results) != n
            for r in branch_results[1:]
        ):
            return None
        merged: List[_ExprResult] = []
        for idx in range(n):
            items = [r.elem_results[idx] for r in branch_results if r.elem_results is not None]
            is_strict = any(x.is_strict_linear for x in items)
            is_res = any(x.is_region_resource for x in items)
            merged.append(
                _ExprResult(
                    reg=max(x.reg for x in items),
                    mult=Mult.ONE if is_strict else Mult.MANY,
                    is_strict_linear=is_strict,
                    is_region_resource=is_res,
                    captures_inner_reg=max(x.captures_inner_reg for x in items),
                    borrow_scope_depth=max(x.borrow_scope_depth for x in items),
                    captures_inner_scope=max(x.captures_inner_scope for x in items),
                    elem_results=_QttRegionAnalyzer._merge_elem_results(items),
                    chan_is_mpsc=any(x.chan_is_mpsc for x in items),
                    chan_producers=(
                        items[0].chan_producers
                        if all(x.chan_producers == items[0].chan_producers for x in items)
                        else None
                    ),
                    borrowed_var_ids=tuple(sorted({vid for x in items for vid in x.borrowed_var_ids})),
                    shrunk_by_var=next((x.shrunk_by_var for x in items if x.shrunk_by_var is not None), None),
                )
            )
        return tuple(merged)

    def _analyze_cond_inits(
        self, owner_node: object, cond_inits: Tuple[CondInit, ...], *, cur_reg: int
    ) -> None:
        for ci in cond_inits:
            res = self._analyze_expr(ci.init, cur_reg=cur_reg, consume=True)
            if ci.kind == "assign":
                st = self._lookup(ci.name)
                if st is not None:
                    self._mark_use(st)
                    self._record_outer_access(st, is_mut=True)
                    st.borrowed_var_ids = set(res.borrowed_var_ids)
                    st.shrunk_by_var = res.shrunk_by_var
                    if st.borrowed_var_ids or st.shrunk_by_var is not None:
                        self._borrow_tracked_vids.add(st.var_id)
            else:
                b_ty = self.tc.bind_types.get(id(ci), self.tc.type_of(ci.init))
                self._make_binding(
                    name=ci.name,
                    ty=b_ty,
                    explicit_mult=None,
                    is_mut=True,
                    reg=res.reg if not is_copyable_value(b_ty, self.tc.enums, self.tc.structs) else cur_reg,
                    birth=self._tick(),
                    storage_hint=None,
                    ast_node_id=id(ci),
                    init_expr_id=id(ci.init),
                    span=ci.span,
                    init_res=res,
                )

    def _analyze_ternary_expr(
        self, expr: TernaryExpr, *, cur_reg: int, allow_hoist: bool
    ) -> _ExprResult:
        self._analyze_expr(expr.cond, cur_reg=cur_reg, consume=True)
        snap = self._snapshot_rem()
        borrow_snap = self._snapshot_slice_borrows()

        then_ret = self._expr_always_returns(expr.then_expr)
        r1 = self._analyze_expr(
            expr.then_expr, cur_reg=cur_reg, consume=True, allow_hoist=allow_hoist
        )
        then_after = self._snapshot_rem()
        then_borrows = self._snapshot_slice_borrows()

        self._restore_rem(snap)
        self._restore_slice_borrows(borrow_snap)

        else_ret = self._expr_always_returns(expr.else_expr)
        r2 = self._analyze_expr(
            expr.else_expr, cur_reg=cur_reg, consume=True, allow_hoist=allow_hoist
        )
        else_after = self._snapshot_rem()
        else_borrows = self._snapshot_slice_borrows()

        if not then_ret and not else_ret:
            for vid, _prev_m in snap.items():
                if then_after[vid] != else_after[vid]:
                    st = self._all_vars[vid]
                    if st.is_strict_linear or st.is_region_resource:
                        raise ZcError.single(
                            code="E3005",
                            message=f"inconsistent linear consumption of `{st.name}` across ternary `? :` branches",
                            span=expr.span,
                            kind="linear_branch_mismatch",
                            related=(
                                RelatedSpan(
                                    st.span,
                                    f"linear resource `{st.name}` declared here",
                                    role="definition",
                                ),
                            ),
                            facts={"variable": st.name, "function": self._fn_name},
                        )
            self._restore_rem(then_after)
            self._merge_slice_borrows((then_borrows, else_borrows))
        elif then_ret and not else_ret:
            self._restore_rem(else_after)
            self._restore_slice_borrows(else_borrows)
        elif else_ret and not then_ret:
            self._restore_rem(then_after)
            self._restore_slice_borrows(then_borrows)

        live_branches: List[_ExprResult] = []
        if not then_ret:
            live_branches.append(r1)
        if not else_ret:
            live_branches.append(r2)

        merged_sources: List[int] = []
        for br in live_branches:
            if br.source_var_ids:
                merged_sources.extend(br.source_var_ids)
            elif br.source_var_id is not None:
                merged_sources.append(br.source_var_id)

        is_strict = r1.is_strict_linear or r2.is_strict_linear
        is_res = r1.is_region_resource or r2.is_region_resource
        chan_mpsc = any(br.chan_is_mpsc for br in live_branches)
        chan_prods = (
            live_branches[0].chan_producers
            if live_branches
            and all(br.chan_producers == live_branches[0].chan_producers for br in live_branches)
            else None
        )
        merged_bvids: Set[int] = set()
        merged_shrunk: Optional[str] = None
        for br in live_branches:
            merged_bvids.update(br.borrowed_var_ids)
            if br.shrunk_by_var is not None and merged_shrunk is None:
                merged_shrunk = br.shrunk_by_var

        return _ExprResult(
            reg=max(r1.reg, r2.reg),
            mult=Mult.ONE if is_strict else Mult.MANY,
            is_strict_linear=is_strict,
            is_region_resource=is_res,
            source_var_ids=tuple(dict.fromkeys(merged_sources)),
            captures_inner_reg=max(r1.captures_inner_reg, r2.captures_inner_reg),
            borrow_scope_depth=max(r1.borrow_scope_depth, r2.borrow_scope_depth),
            captures_inner_scope=max(r1.captures_inner_scope, r2.captures_inner_scope),
            elem_results=self._merge_elem_results(live_branches),
            chan_is_mpsc=chan_mpsc,
            chan_producers=chan_prods,
            borrowed_var_ids=tuple(sorted(merged_bvids)),
            shrunk_by_var=merged_shrunk,
        )

    def _analyze_if_expr(
        self, expr: IfExpr, *, cur_reg: int, allow_hoist: bool
    ) -> _ExprResult:
        self._scopes.append([])
        try:
            self._analyze_cond_inits(expr, expr.cond_inits, cur_reg=cur_reg)
            if not (expr.is_bare_decl_cond and id(expr) in self.tc.cond_opt_unwraps):
                self._analyze_expr(expr.cond, cur_reg=cur_reg, consume=True)
            snap = self._snapshot_rem()
            borrow_snap = self._snapshot_slice_borrows()

            then_ret = self._block_always_returns(expr.then_block)
            then_res = self._analyze_block(
                expr.then_block, target_reg=cur_reg, is_region_block=False, is_fn_tail=allow_hoist
            )
            then_after = self._snapshot_rem()
            then_borrows = self._snapshot_slice_borrows()

            self._restore_rem(snap)
            self._restore_slice_borrows(borrow_snap)
            if expr.else_branch is None:
                else_ret = False
                else_res = _ExprResult(
                    reg=cur_reg, mult=Mult.MANY, is_strict_linear=False, is_region_resource=False
                )
                else_after = snap
                else_borrows = borrow_snap
            elif isinstance(expr.else_branch, Block):
                else_ret = self._block_always_returns(expr.else_branch)
                else_res = self._analyze_block(
                    expr.else_branch,
                    target_reg=cur_reg,
                    is_region_block=False,
                    is_fn_tail=allow_hoist,
                )
                else_after = self._snapshot_rem()
                else_borrows = self._snapshot_slice_borrows()
            else:
                else_ret = self._expr_always_returns(expr.else_branch)
                else_res = self._analyze_expr(
                    expr.else_branch, cur_reg=cur_reg, consume=True, allow_hoist=allow_hoist
                )
                else_after = self._snapshot_rem()
                else_borrows = self._snapshot_slice_borrows()

            if not then_ret and not else_ret:
                for vid, prev_m in snap.items():
                    if then_after[vid] != else_after[vid]:
                        st = self._all_vars[vid]
                        if st.is_strict_linear or st.is_region_resource:
                            raise ZcError.single(
                                code="E3005",
                                message=f"inconsistent linear consumption of `{st.name}` across `if`/`else` branches",
                                span=expr.span,
                                kind="linear_branch_mismatch",
                                related=(
                                    RelatedSpan(st.span, f"linear resource `{st.name}` declared here", role="definition"),
                                ),
                                facts={"variable": st.name, "function": self._fn_name},
                            )
                self._restore_rem(then_after)
                self._merge_slice_borrows((then_borrows, else_borrows))
            elif then_ret and not else_ret:
                self._restore_rem(else_after)
                self._restore_slice_borrows(else_borrows)
            elif else_ret and not then_ret:
                self._restore_rem(then_after)
                self._restore_slice_borrows(then_borrows)

            live_branches: List[_ExprResult] = []
            if not then_ret:
                live_branches.append(then_res)
            if expr.else_branch is not None and not else_ret:
                live_branches.append(else_res)

            merged_sources: List[int] = []
            for br in live_branches:
                if br.source_var_ids:
                    merged_sources.extend(br.source_var_ids)
                elif br.source_var_id is not None:
                    merged_sources.append(br.source_var_id)

            eff_reg = max(then_res.reg, else_res.reg)
            eff_cap = max(then_res.captures_inner_reg, else_res.captures_inner_reg)
            eff_bscope = max(then_res.borrow_scope_depth, else_res.borrow_scope_depth)
            eff_cap_scope = max(then_res.captures_inner_scope, else_res.captures_inner_scope)
            is_strict = then_res.is_strict_linear or else_res.is_strict_linear
            is_res = then_res.is_region_resource or else_res.is_region_resource
            chan_mpsc = any(br.chan_is_mpsc for br in live_branches)
            chan_prods = (
                live_branches[0].chan_producers
                if live_branches
                and all(br.chan_producers == live_branches[0].chan_producers for br in live_branches)
                else None
            )
            merged_bvids: Set[int] = set()
            merged_shrunk: Optional[str] = None
            for br in live_branches:
                merged_bvids.update(br.borrowed_var_ids)
                if br.shrunk_by_var is not None and merged_shrunk is None:
                    merged_shrunk = br.shrunk_by_var
            return _ExprResult(
                reg=eff_reg,
                mult=Mult.ONE if is_strict else Mult.MANY,
                is_strict_linear=is_strict,
                is_region_resource=is_res,
                source_var_ids=tuple(dict.fromkeys(merged_sources)),
                captures_inner_reg=eff_cap,
                borrow_scope_depth=eff_bscope,
                captures_inner_scope=eff_cap_scope,
                elem_results=self._merge_elem_results(live_branches),
                chan_is_mpsc=chan_mpsc,
                chan_producers=chan_prods,
                borrowed_var_ids=tuple(sorted(merged_bvids)),
                shrunk_by_var=merged_shrunk,
            )
        finally:
            if_scope = self._scopes.pop()
            self._check_scope_exit(if_scope)

    def _analyze_match_expr(
        self, expr: MatchExpr, *, cur_reg: int, allow_hoist: bool
    ) -> _ExprResult:
        scrut_ty = self.tc.type_of(expr.scrutinee)
        scrut_res = self._analyze_expr(expr.scrutinee, cur_reg=cur_reg, consume=True)

        # Record FBIP candidate if matching on an EnumTy
        if isinstance(scrut_ty, EnumTy):
            scrut_name: Optional[str] = None
            if isinstance(expr.scrutinee, IdentExpr):
                scrut_name = expr.scrutinee.name
            self._fbip_candidates.append(
                FbipCandidate(
                    match_expr_id=id(expr),
                    scrutinee_name=scrut_name,
                    scrutinee_mult=scrut_res.mult,
                    is_unique=(scrut_res.mult == Mult.ONE),
                    enum_name=scrut_ty.name,
                )
            )

        snap = self._snapshot_rem()
        borrow_snap = self._snapshot_slice_borrows()
        non_ret_states: List[Dict[int, Mult]] = []
        non_ret_borrows: List[Dict[int, Tuple[Tuple[int, ...], Optional[str]]]] = []
        arm_results: List[_ExprResult] = []
        live_arms: List[_ExprResult] = []

        for arm in expr.arms:
            self._restore_rem(snap)
            self._restore_slice_borrows(borrow_snap)
            self._scopes.append([])
            arm_scope_d = len(self._scopes) - 1
            self._bind_pattern(
                arm.pattern,
                ty=scrut_ty,
                scrut_mult=scrut_res.mult,
                scrut_strict=scrut_res.is_strict_linear,
                scrut_reg=scrut_res.reg,
                scrut_borrow_scope=max(scrut_res.borrow_scope_depth, scrut_res.captures_inner_scope)
                if contains_slice_type(scrut_ty, self.tc.structs, self.tc.enums)
                else arm_scope_d,
                scrut_borrowed_var_ids=scrut_res.borrowed_var_ids,
                scrut_shrunk_by_var=scrut_res.shrunk_by_var,
                scrut_elem_results=scrut_res.elem_results,
            )
            arm_ret = self._expr_always_returns(arm.body)
            ares = self._analyze_expr(
                arm.body, cur_reg=cur_reg, consume=True, allow_hoist=allow_hoist
            )
            arm_ty = self.tc.type_of(arm.body)
            if (
                contains_slice_type(arm_ty, self.tc.structs, self.tc.enums)
                or ares.captures_inner_scope >= arm_scope_d
            ):
                if (
                    ares.borrow_scope_depth >= arm_scope_d
                    or ares.captures_inner_scope >= arm_scope_d
                ):
                    is_clo_arm = self._contains_fn_type(arm_ty) and ares.captures_inner_scope >= arm_scope_d
                    raise ZcError.single(
                        code="E3007" if is_clo_arm else "E3006",
                        message=(
                            "closure escape: closure capturing borrowed `Slice`/`MutSlice` or local resource cannot outlive the `match` arm scope"
                            if is_clo_arm
                            else "region escape: borrowed `Slice`/`MutSlice` cannot outlive the `match` arm scope it borrows from"
                        ),
                        span=arm.body.span,
                        kind="closure_borrow_escape" if is_clo_arm else "escaping_slice",
                    )
            arm_vars = self._scopes.pop()
            if not arm_ret:
                arm_excl = set(ares.source_var_ids)
                if ares.source_var_id is not None:
                    arm_excl.add(ares.source_var_id)
                self._check_scope_exit(arm_vars, exclude_var_ids=arm_excl)
                non_ret_states.append(self._snapshot_rem())
                non_ret_borrows.append(self._snapshot_slice_borrows())
                live_arms.append(ares)
            arm_results.append(ares)

        if non_ret_states:
            ref = non_ret_states[0]
            for other in non_ret_states[1:]:
                for vid in snap:
                    if ref[vid] != other[vid]:
                        st = self._all_vars[vid]
                        if st.is_strict_linear or st.is_region_resource:
                            raise ZcError.single(
                                code="E3005",
                                message=f"inconsistent linear consumption of `{st.name}` across `match` arms",
                                span=expr.span,
                                kind="linear_branch_mismatch",
                                related=(
                                    RelatedSpan(st.span, f"linear resource `{st.name}` declared here", role="definition"),
                                ),
                                facts={"variable": st.name, "function": self._fn_name},
                            )
            self._restore_rem(ref)
            self._merge_slice_borrows(non_ret_borrows)

        merged_sources: List[int] = []
        for ar in live_arms:
            if ar.source_var_ids:
                merged_sources.extend(ar.source_var_ids)
            elif ar.source_var_id is not None:
                merged_sources.append(ar.source_var_id)

        eff_reg = max((r.reg for r in arm_results), default=cur_reg)
        eff_cap = max((r.captures_inner_reg for r in arm_results), default=-1)
        eff_bscope = max((r.borrow_scope_depth for r in arm_results), default=0)
        eff_cap_scope = max((r.captures_inner_scope for r in arm_results), default=-1)
        is_strict = any(r.is_strict_linear for r in arm_results)
        is_res = any(r.is_region_resource for r in arm_results)
        chan_mpsc = any(ar.chan_is_mpsc for ar in live_arms)
        chan_prods = (
            live_arms[0].chan_producers
            if live_arms
            and all(ar.chan_producers == live_arms[0].chan_producers for ar in live_arms)
            else None
        )
        merged_arm_bvids: Set[int] = set()
        merged_arm_shrunk: Optional[str] = None
        for ar in live_arms:
            merged_arm_bvids.update(ar.borrowed_var_ids)
            if ar.shrunk_by_var is not None and merged_arm_shrunk is None:
                merged_arm_shrunk = ar.shrunk_by_var
        return _ExprResult(
            reg=eff_reg,
            mult=Mult.ONE if is_strict else Mult.MANY,
            is_strict_linear=is_strict,
            is_region_resource=is_res,
            source_var_ids=tuple(dict.fromkeys(merged_sources)),
            captures_inner_reg=eff_cap,
            borrow_scope_depth=eff_bscope,
            captures_inner_scope=eff_cap_scope,
            elem_results=self._merge_elem_results(live_arms),
            chan_is_mpsc=chan_mpsc,
            chan_producers=chan_prods,
            borrowed_var_ids=tuple(sorted(merged_arm_bvids)),
            shrunk_by_var=merged_arm_shrunk,
        )

    def _bind_pattern(
        self,
        pat: Pattern,
        *,
        ty: Type,
        scrut_mult: Mult,
        scrut_strict: bool,
        scrut_reg: int,
        scrut_borrow_scope: int = 0,
        scrut_borrowed_var_ids: Tuple[int, ...] = (),
        scrut_shrunk_by_var: Optional[str] = None,
        scrut_elem_results: Optional[Tuple[_ExprResult, ...]] = None,
    ) -> None:
        if isinstance(pat, WildcardPat):
            return
        if isinstance(pat, VarPat):
            if id(pat) in self.tc.varpat_ctors:
                return
            is_copy = is_copyable_value(ty, self.tc.enums, self.tc.structs)
            if is_strict_linear_struct_type(ty, self.tc.structs, self.tc.enums):
                exp_mult: Optional[Mult] = Mult.ONE
            elif is_copy:
                exp_mult = Mult.MANY
            elif scrut_strict and scrut_mult == Mult.ONE:
                exp_mult = Mult.ONE
            elif scrut_mult == Mult.MANY and is_linear_default(ty, self.tc.enums):
                # Shared algebraic enum sub-binding remains shared (MANY)
                exp_mult = Mult.MANY
            else:
                exp_mult = None
            pat_init_res: Optional[_ExprResult] = None
            if contains_slice_type(ty, self.tc.structs, self.tc.enums) or scrut_borrowed_var_ids or scrut_shrunk_by_var is not None:
                pat_init_res = _ExprResult(
                    reg=scrut_reg,
                    mult=Mult.MANY,
                    is_strict_linear=False,
                    is_region_resource=False,
                    captures_inner_reg=scrut_reg,
                    borrow_scope_depth=scrut_borrow_scope,
                    captures_inner_scope=scrut_borrow_scope,
                    borrowed_var_ids=scrut_borrowed_var_ids,
                    shrunk_by_var=scrut_shrunk_by_var,
                )
            self._make_binding(
                name=pat.name,
                ty=ty,
                explicit_mult=exp_mult,
                is_mut=False,
                reg=scrut_reg,
                birth=self._tick(),
                storage_hint=None,
                ast_node_id=id(pat),
                init_expr_id=None,
                span=pat.span,
                init_res=pat_init_res,
            )
            return
        if isinstance(pat, TuplePat):
            assert isinstance(ty, TupleTy)
            for idx, (sub_p, sub_t) in enumerate(zip(pat.elems, ty.elems)):
                el_bvids = scrut_borrowed_var_ids
                el_shrunk = scrut_shrunk_by_var
                el_sub = None
                if scrut_elem_results is not None and idx < len(scrut_elem_results):
                    el_r = scrut_elem_results[idx]
                    el_bvids = el_r.borrowed_var_ids
                    el_shrunk = el_r.shrunk_by_var
                    el_sub = el_r.elem_results
                self._bind_pattern(
                    sub_p,
                    ty=sub_t,
                    scrut_mult=scrut_mult,
                    scrut_strict=scrut_strict,
                    scrut_reg=scrut_reg,
                    scrut_borrow_scope=scrut_borrow_scope,
                    scrut_borrowed_var_ids=el_bvids,
                    scrut_shrunk_by_var=el_shrunk,
                    scrut_elem_results=el_sub,
                )
            return
        if isinstance(pat, CtorPat):
            if isinstance(ty, OptionTy):
                if pat.ctor_name == "Some":
                    self._bind_pattern(
                        pat.args[0],
                        ty=ty.elem,
                        scrut_mult=scrut_mult,
                        scrut_strict=scrut_strict,
                        scrut_reg=scrut_reg,
                        scrut_borrow_scope=scrut_borrow_scope,
                        scrut_borrowed_var_ids=scrut_borrowed_var_ids,
                        scrut_shrunk_by_var=scrut_shrunk_by_var,
                    )
                return
            if isinstance(ty, ResultTy):
                sub_ty = ty.ok if pat.ctor_name == "Ok" else ty.err
                self._bind_pattern(
                    pat.args[0],
                    ty=sub_ty,
                    scrut_mult=scrut_mult,
                    scrut_strict=scrut_strict,
                    scrut_reg=scrut_reg,
                    scrut_borrow_scope=scrut_borrow_scope,
                    scrut_borrowed_var_ids=scrut_borrowed_var_ids,
                    scrut_shrunk_by_var=scrut_shrunk_by_var,
                )
                return
            if isinstance(ty, EnumTy) and ty.name in self.tc.enums:
                vinfo = self.tc.enums[ty.name].variant_map[pat.ctor_name]
                for sub_p, sub_t in zip(pat.args, vinfo.payload_types):
                    self._bind_pattern(
                        sub_p,
                        ty=sub_t,
                        scrut_mult=scrut_mult,
                        scrut_strict=scrut_strict,
                        scrut_reg=scrut_reg,
                        scrut_borrow_scope=scrut_borrow_scope,
                        scrut_borrowed_var_ids=scrut_borrowed_var_ids,
                        scrut_shrunk_by_var=scrut_shrunk_by_var,
                    )
                return

    # ------------------------------------------------------------------
    # Closures
    # ------------------------------------------------------------------

    def _collect_free_vars(self, expr: Expr, bound: Set[str]) -> List[Tuple[str, SourceSpan]]:
        out: List[Tuple[str, SourceSpan]] = []
        seen: Set[str] = set()

        def _add(name: str, sp: SourceSpan) -> None:
            if name not in bound and name not in seen and self._lookup(name) is not None:
                seen.add(name)
                out.append((name, sp))

        def _walk_pat(pat: Pattern, inner_bound: Set[str]) -> None:
            if isinstance(pat, VarPat) and id(pat) not in self.tc.varpat_ctors:
                inner_bound.add(pat.name)
            elif isinstance(pat, TuplePat):
                for p in pat.elems:
                    _walk_pat(p, inner_bound)
            elif isinstance(pat, CtorPat):
                for p in pat.args:
                    _walk_pat(p, inner_bound)

        def _walk_bind(b: LetBind, inner_bound: Set[str]) -> None:
            if isinstance(b, IdentBind):
                inner_bound.add(b.name)
            elif isinstance(b, TupleBind):
                for sb in b.elems:
                    _walk_bind(sb, inner_bound)

        def _walk_expr(e: Expr, cur_bound: Set[str]) -> None:
            if isinstance(e, IdentExpr):
                if id(e) not in self.tc.ident_ctors:
                    _add(e.name, e.span)
            elif isinstance(e, UnaryExpr):
                _walk_expr(e.operand, cur_bound)
            elif isinstance(e, BinExpr):
                _walk_expr(e.left, cur_bound)
                _walk_expr(e.right, cur_bound)
            elif isinstance(e, CastExpr):
                _walk_expr(e.expr, cur_bound)
            elif isinstance(e, TupleExpr):
                for el in e.elems:
                    _walk_expr(el, cur_bound)
            elif isinstance(e, TupleIndexExpr):
                _walk_expr(e.target, cur_bound)
            elif isinstance(e, FieldExpr):
                _walk_expr(e.target, cur_bound)
            elif isinstance(e, IndexExpr):
                _walk_expr(e.target, cur_bound)
                _walk_expr(e.index, cur_bound)
            elif isinstance(e, SubSliceExpr):
                _walk_expr(e.target, cur_bound)
                _walk_expr(e.start, cur_bound)
                _walk_expr(e.end, cur_bound)
            elif isinstance(e, VarArrayNewExpr):
                _walk_expr(e.cap, cur_bound)
            elif isinstance(e, VarArrayLitExpr):
                for el in e.elems:
                    _walk_expr(el, cur_bound)
            elif isinstance(e, ArrayRepeatExpr):
                _walk_expr(e.value, cur_bound)
            elif isinstance(e, ArrayFillExpr):
                for pe in e.prefix:
                    _walk_expr(pe, cur_bound)
                for ent in e.entries:
                    _walk_expr(ent.start, cur_bound)
                    if ent.end is not None:
                        _walk_expr(ent.end, cur_bound)
                    _walk_expr(ent.value, cur_bound)
                if e.fill is not None:
                    _walk_expr(e.fill, cur_bound)
            elif isinstance(e, RangeExpr):
                _walk_expr(e.start, cur_bound)
                _walk_expr(e.end, cur_bound)
            elif isinstance(e, UninitExpr):
                pass
            elif isinstance(e, ArrayLitExpr):
                for el in e.elems:
                    _walk_expr(el, cur_bound)
            elif isinstance(e, ChanNewExpr):
                if e.producers is not None:
                    _walk_expr(e.producers, cur_bound)
                _walk_expr(e.cap, cur_bound)
            elif isinstance(e, CallExpr):
                if not (
                    isinstance(e.callee, IdentExpr)
                    and e.callee.name not in cur_bound
                    and self._lookup(e.callee.name) is None
                ):
                    _walk_expr(e.callee, cur_bound)
                for a in e.args:
                    _walk_expr(a, cur_bound)
            elif isinstance(e, StructLitExpr):
                for _, fe in e.fields:
                    _walk_expr(fe, cur_bound)
            elif isinstance(e, TryExpr):
                _walk_expr(e.expr, cur_bound)
            elif isinstance(e, RegionExpr):
                _walk_expr(e.body, cur_bound)
            elif isinstance(e, RawBlockExpr):
                _walk_expr(e.body, cur_bound)
            elif isinstance(e, ChainedCmpExpr):
                for opnd in e.operands:
                    _walk_expr(opnd, cur_bound)
            elif isinstance(e, TernaryExpr):
                _walk_expr(e.cond, cur_bound)
                _walk_expr(e.then_expr, cur_bound)
                _walk_expr(e.else_expr, cur_bound)
            elif isinstance(e, ParallelExpr):
                _walk_expr(e.left, cur_bound)
                _walk_expr(e.right, cur_bound)
                _walk_expr(e.shared, cur_bound)
            elif isinstance(e, IfExpr):
                nb_if = set(cur_bound)
                for ci in e.cond_inits:
                    _walk_expr(ci.init, nb_if)
                    if ci.kind == "decl":
                        nb_if.add(ci.name)
                _walk_expr(e.cond, nb_if)
                _walk_expr(e.then_block, nb_if)
                if e.else_branch is not None:
                    _walk_expr(e.else_branch, cur_bound)
            elif isinstance(e, MatchExpr):
                _walk_expr(e.scrutinee, cur_bound)
                for arm in e.arms:
                    nb = set(cur_bound)
                    _walk_pat(arm.pattern, nb)
                    _walk_expr(arm.body, nb)
            elif isinstance(e, ClosureExpr):
                nb = set(cur_bound)
                for p in e.params:
                    nb.add(p.name)
                _walk_expr(e.body, nb)
            elif isinstance(e, Block):
                nb = set(cur_bound)
                for st in e.stmts:
                    if isinstance(st, LetStmt):
                        if st.init is not None:
                            _walk_expr(st.init, nb)
                        _walk_bind(st.bind, nb)
                    elif isinstance(st, BlockYieldStmt):
                        if st.value is not None:
                            _walk_expr(st.value, nb)
                    elif isinstance(st, AssignStmt):
                        _walk_expr(st.target, nb)
                        _walk_expr(st.value, nb)
                    elif isinstance(st, WhileStmt):
                        nb_w = set(nb)
                        for ci in st.cond_inits:
                            _walk_expr(ci.init, nb_w)
                            if ci.kind == "decl":
                                nb_w.add(ci.name)
                        _walk_expr(st.cond, nb_w)
                        _walk_expr(st.body, nb_w)
                    elif isinstance(st, ForEachStmt):
                        _walk_expr(st.iterable, nb)
                        nb2 = set(nb)
                        nb2.add(st.var)
                        _walk_expr(st.body, nb2)
                    elif isinstance(st, ForStmt):
                        _walk_expr(st.start, nb)
                        _walk_expr(st.end, nb)
                        nb2 = set(nb)
                        nb2.add(st.var)
                        _walk_expr(st.body, nb2)
                    elif isinstance(st, ReturnStmt):
                        if st.value is not None:
                            _walk_expr(st.value, nb)
                    elif isinstance(st, ExprStmt):
                        _walk_expr(st.expr, nb)
                if e.tail_expr is not None:
                    _walk_expr(e.tail_expr, nb)

        _walk_expr(expr, bound)
        return out

    def _collect_mutated_free_vars(self, expr: Expr, bound: Set[str]) -> Set[str]:
        """Collect free variable names mutated in `expr` (assignment, `&v`, or `mut` method/fn arg)."""
        muts: Set[str] = set()

        def _root_ident(e: Expr) -> Optional[str]:
            cur = e
            while isinstance(cur, (FieldExpr, IndexExpr, TupleIndexExpr)):
                cur = cur.target
            if isinstance(cur, UnaryExpr) and cur.op == "&":
                return _root_ident(cur.operand)
            return cur.name if isinstance(cur, IdentExpr) else None

        def _walk_bind(b: LetBind, bset: Set[str]) -> None:
            if isinstance(b, IdentBind):
                bset.add(b.name)
            elif isinstance(b, TupleBind):
                for el in b.elems:
                    _walk_bind(el, bset)

        def _walk_pat(p: Pattern, bset: Set[str]) -> None:
            if isinstance(p, VarPat) and id(p) not in self.tc.varpat_ctors:
                bset.add(p.name)
            elif isinstance(p, TuplePat):
                for el in p.elems:
                    _walk_pat(el, bset)
            elif isinstance(p, CtorPat):
                for el in p.args:
                    _walk_pat(el, bset)

        def _walk_e(e: Expr, cur_bound: Set[str]) -> None:
            if isinstance(e, UnaryExpr):
                if e.op == "&":
                    rn = _root_ident(e.operand)
                    if rn is not None and rn not in cur_bound:
                        muts.add(rn)
                _walk_e(e.operand, cur_bound)
            elif isinstance(e, (FieldExpr, TupleIndexExpr)):
                _walk_e(e.target, cur_bound)
            elif isinstance(e, CastExpr):
                _walk_e(e.expr, cur_bound)
            elif isinstance(e, BinExpr):
                _walk_e(e.left, cur_bound)
                _walk_e(e.right, cur_bound)
            elif isinstance(e, IndexExpr):
                _walk_e(e.target, cur_bound)
                _walk_e(e.index, cur_bound)
            elif isinstance(e, SubSliceExpr):
                if e.is_mut:
                    rn = _root_ident(e.target)
                    if rn is not None and rn not in cur_bound:
                        muts.add(rn)
                _walk_e(e.target, cur_bound)
                _walk_e(e.start, cur_bound)
                _walk_e(e.end, cur_bound)
            elif isinstance(e, CallExpr):
                ct = self.tc.call_targets.get(id(e))
                if ct is not None and ct.kind == "fn" and ct.name in self.tc.fns:
                    finfo = self.tc.fns[ct.name]
                    for arg, p in zip(e.args, finfo.params):
                        if p.by_ref:
                            rn = _root_ident(arg)
                            if rn is not None and rn not in cur_bound:
                                muts.add(rn)
                if ct is not None and ct.kind == "builtin" and ct.name in ("push", "pop", "set") and e.args:
                    rn = _root_ident(e.args[0])
                    if rn is not None and rn not in cur_bound:
                        muts.add(rn)
                _walk_e(e.callee, cur_bound)
                for a in e.args:
                    _walk_e(a, cur_bound)
            elif isinstance(e, (TupleExpr, ArrayLitExpr, VarArrayLitExpr)):
                for el in e.elems:
                    _walk_e(el, cur_bound)
            elif isinstance(e, StructLitExpr):
                for _, fe in e.fields:
                    _walk_e(fe, cur_bound)
            elif isinstance(e, ArrayRepeatExpr):
                _walk_e(e.value, cur_bound)
            elif isinstance(e, TryExpr):
                _walk_e(e.expr, cur_bound)
            elif isinstance(e, TernaryExpr):
                _walk_e(e.cond, cur_bound)
                _walk_e(e.then_expr, cur_bound)
                _walk_e(e.else_expr, cur_bound)
            elif isinstance(e, (RegionExpr, RawBlockExpr)):
                _walk_e(e.body, cur_bound)
            elif isinstance(e, IfExpr):
                nb = set(cur_bound)
                for ci in e.cond_inits:
                    _walk_e(ci.init, nb)
                    if ci.kind == "decl":
                        nb.add(ci.name)
                    elif ci.name not in nb:
                        muts.add(ci.name)
                _walk_e(e.cond, nb)
                _walk_e(e.then_block, nb)
                if e.else_branch is not None:
                    _walk_e(e.else_branch, nb)
            elif isinstance(e, MatchExpr):
                _walk_e(e.scrutinee, cur_bound)
                for arm in e.arms:
                    nb = set(cur_bound)
                    _walk_pat(arm.pattern, nb)
                    _walk_e(arm.body, nb)
            elif isinstance(e, ClosureExpr):
                nb = set(cur_bound)
                for p in e.params:
                    nb.add(p.name)
                _walk_e(e.body, nb)
            elif isinstance(e, Block):
                nb = set(cur_bound)
                for st in e.stmts:
                    if isinstance(st, LetStmt):
                        if st.init is not None:
                            _walk_e(st.init, nb)
                        _walk_bind(st.bind, nb)
                    elif isinstance(st, AssignStmt):
                        rn = _root_ident(st.target)
                        if rn is not None and rn not in nb:
                            muts.add(rn)
                        _walk_e(st.target, nb)
                        _walk_e(st.value, nb)
                    elif isinstance(st, WhileStmt):
                        nb_w = set(nb)
                        for ci in st.cond_inits:
                            _walk_e(ci.init, nb_w)
                            if ci.kind == "decl":
                                nb_w.add(ci.name)
                            elif ci.name not in nb_w:
                                muts.add(ci.name)
                        _walk_e(st.cond, nb_w)
                        _walk_e(st.body, nb_w)
                    elif isinstance(st, ForStmt):
                        _walk_e(st.start, nb)
                        _walk_e(st.end, nb)
                        nb2 = set(nb)
                        nb2.add(st.var)
                        _walk_e(st.body, nb2)
                    elif isinstance(st, ForEachStmt):
                        _walk_e(st.iterable, nb)
                        nb2 = set(nb)
                        nb2.add(st.var)
                        _walk_e(st.body, nb2)
                    elif isinstance(st, ReturnStmt) and st.value is not None:
                        _walk_e(st.value, nb)
                    elif isinstance(st, BlockYieldStmt) and st.value is not None:
                        _walk_e(st.value, nb)
                    elif isinstance(st, ExprStmt):
                        _walk_e(st.expr, nb)
                if e.tail_expr is not None:
                    _walk_e(e.tail_expr, nb)

        _walk_e(expr, set(bound))
        return muts

    def _analyze_closure_expr(self, expr: ClosureExpr, *, cur_reg: int) -> _ExprResult:
        fn_ty = self.tc.type_of(expr)
        assert isinstance(fn_ty, FnTy)
        param_names = {p.name for p in expr.params}
        free_vars = self._collect_free_vars(expr.body, param_names)
        mut_free_vars = self._collect_mutated_free_vars(expr.body, param_names)

        captured_names: List[str] = []
        captured_bindings: List[_BindingState] = []
        captures_linear = False
        max_cap_reg = -1
        max_cap_scope = -1
        closure_borrowed_var_ids: Set[int] = set()
        closure_origin_var_ids: Set[int] = set()

        for cname, cspan in free_vars:
            st = self._lookup(cname)
            assert st is not None
            if st.mult == Mult.ZERO:
                raise ZcError.single(
                    code="E3004",
                    message=f"closure cannot capture `erased` variable `{cname}` at runtime",
                    span=cspan,
                )
            self._mark_use(st)
            self._check_slice_not_shrunk(st, expr.span)
            st.chan_used = True
            is_mut_cap = cname in mut_free_vars
            if st.is_strict_linear or st.is_region_resource:
                if st.rem_mult == Mult.ZERO:
                    rels = [RelatedSpan(st.span, f"linear variable `{cname}` declared here", role="definition")]
                    if st.consumed_span is not None:
                        rels.append(RelatedSpan(st.consumed_span, f"`{cname}` already consumed here", role="conflict"))
                    raise ZcError.single(
                        code="E3001",
                        message=f"linear variable `{cname}` already consumed before closure capture",
                        span=cspan,
                        kind="linear_use_after_move",
                        related=rels,
                        facts={"variable": cname, "function": self._fn_name},
                    )
                st.rem_mult = Mult.ZERO
                st.consumed_span = cspan
                captures_linear = True
                self._record_outer_access(st, is_mut=is_mut_cap, is_consume=True)
            else:
                self._record_outer_access(st, is_mut=is_mut_cap, is_consume=False)
                if is_mut_cap:
                    self._check_parallel_mut(st, cspan)
            if is_mut_cap:
                # Mutable capture borrows outer variable by pointer -> cannot outlive outer variable's scope!
                cap_sd = max(1, st.scope_depth)
                if cap_sd > max_cap_scope:
                    max_cap_scope = cap_sd
                if st.reg > max_cap_reg:
                    max_cap_reg = st.reg
                closure_origin_var_ids.add(st.var_id)
            if contains_slice_type(st.ty, self.tc.structs, self.tc.enums):
                # Closures erase slice lifetimes; a captured slice (local OR param) cannot escape the function/backing scope!
                cap_sd = max(1, st.borrow_scope_depth)
                if cap_sd > max_cap_scope:
                    max_cap_scope = cap_sd
                if st.reg > max_cap_reg:
                    max_cap_reg = st.reg
                closure_borrowed_var_ids.update(st.borrowed_var_ids)
                closure_origin_var_ids.update(st.origin_var_ids)
                closure_origin_var_ids.add(st.var_id)
            elif isinstance(st.ty, VarArrayTy) or (
                not is_copyable_value(st.ty, self.tc.enums, self.tc.structs)
                and not st.is_closure
                and st.is_region_resource
            ):
                # Local VarArray / region-backed resources point into the enclosing function's LIFO arena
                if not st.is_param:
                    cap_sd = max(1, st.scope_depth)
                    if cap_sd > max_cap_scope:
                        max_cap_scope = cap_sd
                    closure_origin_var_ids.add(st.var_id)
                if st.reg > max_cap_reg:
                    max_cap_reg = st.reg
            elif st.is_closure or self._contains_fn_type(st.ty):
                if st.captures_borrowed_scope >= 0:
                    if st.captures_borrowed_scope > max_cap_scope:
                        max_cap_scope = st.captures_borrowed_scope
                    closure_borrowed_var_ids.update(st.borrowed_var_ids)
                    closure_origin_var_ids.update(st.origin_var_ids)
                    closure_origin_var_ids.add(st.var_id)
                if st.reg > max_cap_reg:
                    max_cap_reg = st.reg
            elif not is_copyable_value(st.ty, self.tc.enums, self.tc.structs):
                if st.reg > max_cap_reg:
                    max_cap_reg = st.reg
            captured_names.append(cname)
            captured_bindings.append(st)

        self._closure_captures[id(expr)] = tuple(captured_names)
        mut_caps_tuple = tuple(sorted(c for c in captured_names if c in mut_free_vars))
        self._closure_mut_captures[id(expr)] = mut_caps_tuple
        cap_tys = tuple(cb.ty for cb in captured_bindings)
        self._closure_capture_types[id(expr)] = cap_tys
        est_env = closure_env_size_estimate(cap_tys, self.tc.enums, self.tc.structs)
        if est_env > ZC_CLOSURE_ENV_MAX:
            raise ZcError.single(
                code="E3011",
                message=(
                    f"closure environment size ({est_env} B) exceeds maximum inline closure capacity "
                    f"({ZC_CLOSURE_ENV_MAX} B)"
                ),
                span=expr.span,
                hint="capture a borrowed slice (`const T[]`) or reduce captured value sizes (<= 512 B)",
                kind="closure_env_overflow",
                facts={"env_bytes": est_env, "limit_bytes": ZC_CLOSURE_ENV_MAX},
            )

        # Analyze closure body in an isolated scope with parameters & captured vars
        saved_scopes = self._scopes
        saved_reg = self._reg_depth
        closure_reg = max(cur_reg, max_cap_reg)
        self._reg_depth = closure_reg
        self._scopes = [[]]

        # Re-bind captured variables inside closure body scope.
        # Captured slices refer to outer buffers (borrow_scope_depth=0 relative to closure call frame);
        # non-slice captured buffers (e.g. `[u8; N]`) are copied into the closure frame by value,
        # so borrowing them inside the closure cannot escape the closure call (`borrow_scope_depth=1`).
        for cb in captured_bindings:
            cap_st = self._make_binding(
                name=cb.name,
                ty=cb.ty,
                explicit_mult=Mult.ONE if cb.is_strict_linear else cb.mult,
                is_mut=(cb.name in mut_free_vars),
                reg=cb.reg,
                birth=self._tick(),
                storage_hint=cb.storage_hint,
                ast_node_id=cb.ast_node_id,
                init_expr_id=None,
                span=cb.span,
                is_capture_alias=True,
            )
            cap_st.chan_is_mpsc = cb.chan_is_mpsc
            cap_st.chan_producers = cb.chan_producers
            if not contains_slice_type(cb.ty, self.tc.structs, self.tc.enums):
                cap_st.scope_depth = 1
                cap_st.borrow_scope_depth = 1
            else:
                cap_st.scope_depth = 0
                cap_st.borrow_scope_depth = 0

        for cp, pty in zip(expr.params, fn_ty.params):
            exp_m = Mult.ONE if is_linear_default(pty, self.tc.enums) else Mult.MANY
            self._make_binding(
                name=cp.name,
                ty=pty,
                explicit_mult=exp_m,
                is_mut=False,
                reg=closure_reg,
                birth=self._tick(),
                storage_hint=None,
                ast_node_id=id(cp),
                init_expr_id=None,
                span=cp.span,
                is_param=True,
            )

        body_res = self._analyze_expr(
            expr.body, cur_reg=closure_reg, consume=True, allow_hoist=True
        )
        if contains_slice_type(fn_ty.return_type, self.tc.structs, self.tc.enums):
            if body_res.borrow_scope_depth > 0 or body_res.captures_inner_scope > 0:
                raise ZcError.single(
                    code="E3006",
                    message="region escape: closure cannot return borrowed `Slice`/`MutSlice` referencing local or value-captured buffer",
                    span=expr.body.span,
                )
        closure_scope = self._scopes.pop()
        if not self._expr_always_returns(expr.body):
            c_excl = set(body_res.source_var_ids)
            if body_res.source_var_id is not None:
                c_excl.add(body_res.source_var_id)
            self._check_scope_exit(closure_scope, exclude_var_ids=c_excl)

        self._scopes = saved_scopes
        self._reg_depth = saved_reg

        return _ExprResult(
            reg=closure_reg,
            mult=Mult.ONE if captures_linear else Mult.MANY,
            is_strict_linear=captures_linear,
            is_region_resource=captures_linear,
            captures=tuple(captured_names),
            captures_inner_reg=max_cap_reg,
            borrow_scope_depth=max(0, max_cap_scope),
            captures_inner_scope=max_cap_scope,
            borrowed_var_ids=tuple(sorted(closure_borrowed_var_ids)),
            origin_var_ids=tuple(sorted(closure_origin_var_ids)),
        )

    # ------------------------------------------------------------------
    # Structured Concurrency: parallel(left, right, shared)
    # ------------------------------------------------------------------

    def _analyze_parallel_expr(
        self, expr: ParallelExpr, *, cur_reg: int
    ) -> _ExprResult:
        d_ro = cur_reg

        # 1. Inspect `shared` argument
        shared_vars: List[_BindingState] = []
        shared_names: List[str] = []
        if isinstance(expr.shared, LitExpr) and expr.shared.kind == "unit":
            pass
        elif isinstance(expr.shared, IdentExpr):
            st = self._lookup(expr.shared.name)
            if st is None:
                raise ZcError.single(
                    code="E3009",
                    message=f"unknown variable `{expr.shared.name}` in `parallel` `shared` argument",
                    span=expr.shared.span,
                )
            shared_vars.append(st)
            shared_names.append(st.name)
        elif isinstance(expr.shared, TupleExpr) and all(
            isinstance(e, IdentExpr) for e in expr.shared.elems
        ):
            for e in expr.shared.elems:
                assert isinstance(e, IdentExpr)
                st = self._lookup(e.name)
                if st is None:
                    raise ZcError.single(
                        code="E3009",
                        message=f"unknown variable `{e.name}` in `parallel` `shared` argument",
                        span=e.span,
                    )
                shared_vars.append(st)
                shared_names.append(st.name)
        else:
            raise ZcError.single(
                code="E3009",
                message="`parallel` `shared` argument must be `()` or immutable binding(s)",
                span=expr.shared.span,
            )

        for sv in shared_vars:
            if sv.mult == Mult.ZERO:
                raise ZcError.single(
                    code="E3004",
                    message=f"cannot pass `erased` variable `{sv.name}` as `shared` in `parallel`",
                    span=expr.shared.span,
                )
            if sv.is_strict_linear:
                raise ZcError.single(
                    code="E3009",
                    message=f"unsafe `parallel` sharing: linear (`own`) variable `{sv.name}` cannot be passed as `shared`",
                    span=expr.shared.span,
                )
            if sv.is_mut or (isinstance(sv.ty, SliceTy) and sv.ty.is_mut):
                raise ZcError.single(
                    code="E3009",
                    message=f"unsafe `parallel` sharing: mutable variable `{sv.name}` cannot be passed as `shared`",
                    span=expr.shared.span,
                )
            if sv.rem_mult == Mult.ZERO and sv.is_region_resource:
                raise ZcError.single(
                    code="E3001",
                    message=f"variable `{sv.name}` was already consumed before `parallel`",
                    span=expr.shared.span,
                )
            self._mark_use(sv)

        shared_ids = {sv.var_id for sv in shared_vars}
        snap = self._snapshot_rem()
        outer_ids = set(snap.keys())

        # 2. Check left and right branches independently under HasTypeConc
        left_log = _ParallelBranchLog(d_ro=d_ro, outer_var_ids=outer_ids)
        right_log = _ParallelBranchLog(d_ro=d_ro, outer_var_ids=outer_ids)

        self._parallel_depth += 1
        try:
            self._parallel_stack.append(left_log)
            try:
                left_res = self._analyze_expr(
                    expr.left, cur_reg=cur_reg, consume=True, allow_hoist=False
                )
            finally:
                self._parallel_stack.pop()
            left_after = self._snapshot_rem()

            self._restore_rem(snap)
            self._parallel_stack.append(right_log)
            try:
                right_res = self._analyze_expr(
                    expr.right, cur_reg=cur_reg, consume=True, allow_hoist=False
                )
            finally:
                self._parallel_stack.pop()
            right_after = self._snapshot_rem()
        finally:
            self._parallel_depth -= 1

        # 3. Validate HasTypeConc isolation rules
        # 3a. Shared bindings cannot be mutated (already caught by E3008 in AssignStmt/push/pop/set, double check)
        for sv_id in shared_ids:
            if sv_id in left_log.outer_mutations or sv_id in right_log.outer_mutations:
                st = self._all_vars[sv_id]
                raise ZcError.single(
                    code="E3009",
                    message=f"cannot mutate `shared` variable `{st.name}` inside `parallel`",
                    span=expr.span,
                )

        # 3b. Non-channel outer bindings used across both branches
        for vid in outer_ids:
            st = self._all_vars[vid]
            if st.is_chan or vid in shared_ids:
                continue
            in_left = vid in left_log.outer_reads
            in_right = vid in right_log.outer_reads
            if in_left and in_right:
                if st.is_strict_linear:
                    raise ZcError.single(
                        code="E3009",
                        message=f"linear (`own`) variable `{st.name}` cannot be used in both `parallel` branches",
                        span=expr.span,
                    )
                if not is_copyable_value(st.ty, self.tc.enums, self.tc.structs):
                    raise ZcError.single(
                        code="E3009",
                        message=f"non-copyable outer variable `{st.name}` used in both `parallel` branches without `shared`",
                        span=expr.span,
                    )

        # Update consumption for outer variables consumed in one branch
        merged_rem = dict(snap)
        for vid in outer_ids:
            if left_after[vid] == Mult.ZERO or right_after[vid] == Mult.ZERO:
                merged_rem[vid] = Mult.ZERO
        self._restore_rem(merged_rem)

        # 3c. Channel capability splitting (E3010) & inline fallback deadlock guard (E3012)
        touched_chans = (
            set(left_log.chan_sends.keys())
            | set(right_log.chan_sends.keys())
            | left_log.chan_recvs
            | right_log.chan_recvs
            | left_log.chan_try_recvs
            | right_log.chan_try_recvs
        )
        chan_modes: Dict[str, str] = {}
        for ch_id in touched_chans:
            ch_st = self._all_vars[ch_id]
            mode = "mpsc" if ch_st.chan_is_mpsc else "spsc"
            chan_modes[ch_st.name] = mode

            l_sends = left_log.chan_sends.get(ch_id, [])
            r_sends = right_log.chan_sends.get(ch_id, [])
            l_recv = (ch_id in left_log.chan_recvs) or (ch_id in left_log.chan_try_recvs)
            r_recv = (ch_id in right_log.chan_recvs) or (ch_id in right_log.chan_try_recvs)

            if l_recv and r_recv:
                raise ZcError.single(
                    code="E3010",
                    message=f"unsafe concurrent channel access: multiple concurrent receivers on `{ch_st.name}`",
                    span=expr.span,
                )

            if not ch_st.chan_is_mpsc:
                if l_sends and r_sends:
                    raise ZcError.single(
                        code="E3010",
                        message=f"unsafe concurrent SPSC channel access: multiple concurrent senders on `{ch_st.name}`",
                        span=expr.span,
                    )
            else:
                # MPSC: validate producer IDs
                all_pids = l_sends + r_sends
                for pid in all_pids:
                    if pid is not None and (
                        pid < 0
                        or (ch_st.chan_producers is not None and pid >= ch_st.chan_producers)
                    ):
                        raise ZcError.single(
                            code="E3010",
                            message=f"MPSC producer id {pid} out of bounds for channel `{ch_st.name}`",
                            span=expr.span,
                        )
                if l_sends and r_sends:
                    if any(p is None for p in all_pids):
                        raise ZcError.single(
                            code="E3010",
                            message=f"unsafe concurrent MPSC senders on `{ch_st.name}` without distinct producer IDs",
                            span=expr.span,
                        )
                    l_set = {p for p in l_sends if p is not None}
                    r_set = {p for p in r_sends if p is not None}
                    if l_set & r_set:
                        raise ZcError.single(
                            code="E3010",
                            message=f"unsafe concurrent MPSC senders on `{ch_st.name}` share duplicate producer ID {sorted(l_set & r_set)[0]}",
                            span=expr.span,
                        )

            # Inline-fallback deadlock guard (E3012)
            l_blocking = ch_id in left_log.chan_recvs
            r_blocking = ch_id in right_log.chan_recvs
            if self._parallel_depth > 0 and (l_blocking or r_blocking):
                raise ZcError.single(
                    code="E3012",
                    message=f"potential deadlock under sequential fallback: blocking `recv({ch_st.name})` inside nested `parallel`",
                    span=expr.span,
                    hint="use non-blocking `try_recv` or avoid nested blocking `recv` inside `parallel`",
                )
            if l_blocking and (r_sends or not ch_st.chan_had_send):
                raise ZcError.single(
                    code="E3012",
                    message=f"potential deadlock under sequential fallback: blocking `recv({ch_st.name})` in left branch while producer runs in right branch",
                    span=expr.span,
                    hint="place producer in left branch and consumer in right branch, or use `try_recv`",
                )
            if l_sends or r_sends:
                ch_st.chan_had_send = True

        self._parallel_checks.append(
            ParallelCheckInfo(
                expr_id=id(expr),
                d_ro=d_ro,
                shared_names=tuple(shared_names),
                chan_modes=chan_modes,
            )
        )

        eff_reg = max(left_res.reg, right_res.reg)
        eff_cap = max(left_res.captures_inner_reg, right_res.captures_inner_reg)
        eff_bscope = max(left_res.borrow_scope_depth, right_res.borrow_scope_depth)
        eff_cap_scope = max(left_res.captures_inner_scope, right_res.captures_inner_scope)
        is_strict = left_res.is_strict_linear or right_res.is_strict_linear
        is_res = left_res.is_region_resource or right_res.is_region_resource
        return _ExprResult(
            reg=eff_reg,
            mult=Mult.ONE if is_strict else Mult.MANY,
            is_strict_linear=is_strict,
            is_region_resource=is_res,
            captures_inner_reg=eff_cap,
            borrow_scope_depth=eff_bscope,
            captures_inner_scope=eff_cap_scope,
            elem_results=(left_res, right_res),
        )

    # ------------------------------------------------------------------
    # Calls & Built-ins
    # ------------------------------------------------------------------

    def _analyze_call_expr(self, expr: CallExpr, *, cur_reg: int) -> _ExprResult:
        target_info = self.tc.call_targets.get(id(expr))
        callee = expr.callee

        if target_info is not None and target_info.kind == "method":
            assert isinstance(callee, FieldExpr)
            self._analyze_expr(callee.target, cur_reg=cur_reg, consume=False)
            return _ExprResult(
                reg=cur_reg, mult=Mult.MANY, is_strict_linear=False, is_region_resource=False
            )

        if target_info is not None and target_info.kind == "builtin":
            bname = target_info.name
            if bname == "drop":
                self._analyze_expr(expr.args[0], cur_reg=cur_reg, consume=True)
                return _ExprResult(
                    reg=cur_reg, mult=Mult.MANY, is_strict_linear=False, is_region_resource=False
                )
            if bname in ("len", "cap"):
                self._analyze_expr(expr.args[0], cur_reg=cur_reg, consume=False)
                return _ExprResult(
                    reg=cur_reg, mult=Mult.MANY, is_strict_linear=False, is_region_resource=False
                )

            if bname in ("slice", "mut_slice"):
                buf_res = self._analyze_expr(expr.args[0], cur_reg=cur_reg, consume=False)
                self._analyze_expr(expr.args[1], cur_reg=cur_reg, consume=False)
                self._analyze_expr(expr.args[2], cur_reg=cur_reg, consume=False)
                self._check_slice_borrow_source(
                    expr.args[0], buf_res, is_mut=(bname == "mut_slice"), span=expr.span
                )
                buf_scope_d = buf_res.borrow_scope_depth
                if buf_res.source_var_id is None and not isinstance(self.tc.type_of(expr.args[0]), SliceTy):
                    buf_scope_d = len(self._scopes) - 1
                return _ExprResult(
                    reg=buf_res.reg,
                    mult=Mult.MANY,
                    is_strict_linear=False,
                    is_region_resource=False,
                    captures_inner_reg=buf_res.reg,
                    borrow_scope_depth=buf_scope_d,
                    captures_inner_scope=buf_scope_d,
                    borrowed_var_ids=self._collect_slice_borrowed_var_ids(expr.args[0], buf_res),
                    shrunk_by_var=buf_res.shrunk_by_var,
                )

            if bname in ("as_ptr", "as_bytes_ptr", "as_mut_bytes_ptr"):
                arr_res = self._analyze_expr(expr.args[0], cur_reg=cur_reg, consume=False)
                arr_st: Optional[_BindingState] = None
                if isinstance(expr.args[0], IdentExpr):
                    arr_st = self._lookup(expr.args[0].name)
                elif arr_res.source_var_id is not None:
                    arr_st = self._all_vars.get(arr_res.source_var_id)
                if arr_st is not None:
                    if arr_st.storage_hint == "ring" or arr_st.is_fifo:
                        raise ZcError.single(
                            code="E2006",
                            message=f"cannot take raw pointer `{bname}({arr_st.name})` of circular `ring` / FIFO `VarArray`",
                            span=expr.span,
                            hint="ring buffers are non-contiguous and cannot yield a flat C pointer",
                        )
                    if arr_st.had_as_ptr_span is None:
                        arr_st.had_as_ptr_span = expr.span
                    if bname == "as_mut_bytes_ptr":
                        self._check_parallel_mut(arr_st, expr.span)
                return _ExprResult(
                    reg=cur_reg, mult=Mult.MANY, is_strict_linear=False, is_region_resource=False
                )

            if bname in (
                "u8x16_store",
                "i32x4_store",
                "u32x4_store",
                "f32x4_store",
                "u8x32_store",
                "i32x8_store",
                "u32x8_store",
                "f32x8_store",
                "write_u16_le",
                "write_u32_le",
                "write_u64_le",
                "write_i64_le",
                "write_u16_be",
                "write_u32_be",
                "write_u64_be",
                "write_i64_be",
                "magic_div_u32_buf",
                "magic_mod_u32_buf",
            ):
                arr_res = self._analyze_expr(expr.args[0], cur_reg=cur_reg, consume=False)
                self._analyze_expr(expr.args[1], cur_reg=cur_reg, consume=False)
                self._analyze_expr(expr.args[2], cur_reg=cur_reg, consume=False)
                arr_st = None
                if isinstance(expr.args[0], IdentExpr):
                    arr_st = self._lookup(expr.args[0].name)
                elif arr_res.source_var_id is not None:
                    arr_st = self._all_vars.get(arr_res.source_var_id)
                if arr_st is not None:
                    self._check_parallel_mut(arr_st, expr.span)
                return _ExprResult(
                    reg=cur_reg, mult=Mult.MANY, is_strict_linear=False, is_region_resource=False
                )

            if bname not in ("get", "push", "pop", "set", "send", "try_send", "recv", "try_recv"):
                # Pure SIMD intrinsics, SIMD loads, and wire-IO reads: copyable non-consuming args
                for a in expr.args:
                    self._analyze_expr(a, cur_reg=cur_reg, consume=False)
                return _ExprResult(
                    reg=cur_reg, mult=Mult.MANY, is_strict_linear=False, is_region_resource=False
                )

            if bname == "get":
                self._analyze_expr(expr.args[0], cur_reg=cur_reg, consume=False)
                self._analyze_expr(expr.args[1], cur_reg=cur_reg, consume=False)
                elem_ty = self.tc.type_of(expr)
                return _ExprResult(
                    reg=cur_reg,
                    mult=Mult.MANY,
                    is_strict_linear=False,
                    is_region_resource=not is_copyable_value(elem_ty, self.tc.enums, self.tc.structs),
                )

            if bname == "push":
                arr_res = self._analyze_expr(expr.args[0], cur_reg=cur_reg, consume=False)
                val_res = self._analyze_expr(expr.args[1], cur_reg=cur_reg, consume=True)
                self._check_vararray_mut_and_outlives(
                    expr.args[0], arr_res, val_res, self.tc.type_of(expr.args[1]), expr.span
                )
                return _ExprResult(
                    reg=cur_reg, mult=Mult.MANY, is_strict_linear=False, is_region_resource=False
                )

            if bname == "pop":
                arr_res = self._analyze_expr(expr.args[0], cur_reg=cur_reg, consume=False)
                if isinstance(expr.args[0], IdentExpr):
                    st = self._lookup(expr.args[0].name)
                    if st is not None:
                        if not st.is_param and st.storage_hint in (None, "ring"):
                            if st.had_as_ptr_span is not None:
                                raise ZcError.single(
                                    code="E2006",
                                    message=f"cannot use `as_ptr({st.name})` on `VarArray` lowered to circular `ring` / FIFO storage by `pop({st.name})`",
                                    span=st.had_as_ptr_span,
                                    hint="ring buffers are non-contiguous and cannot yield a flat C pointer",
                                )
                            st.is_fifo = True
                        self._mark_vararray_popped(st, expr.span)
                        self._check_parallel_mut(st, expr.span)
                _ = arr_res
                elem_ty = self.tc.type_of(expr)
                return _ExprResult(
                    reg=cur_reg,
                    mult=Mult.MANY,
                    is_strict_linear=False,
                    is_region_resource=not is_copyable_value(elem_ty, self.tc.enums, self.tc.structs),
                )

            if bname == "set":
                arr_res = self._analyze_expr(expr.args[0], cur_reg=cur_reg, consume=False)
                self._analyze_expr(expr.args[1], cur_reg=cur_reg, consume=False)
                val_res = self._analyze_expr(expr.args[2], cur_reg=cur_reg, consume=True)
                self._check_vararray_mut_and_outlives(
                    expr.args[0], arr_res, val_res, self.tc.type_of(expr.args[2]), expr.span
                )
                return _ExprResult(
                    reg=cur_reg, mult=Mult.MANY, is_strict_linear=False, is_region_resource=False
                )

            if bname in ("send", "try_send"):
                ch_res = self._analyze_expr(expr.args[0], cur_reg=cur_reg, consume=False)
                ch_st: Optional[_BindingState] = None
                if isinstance(expr.args[0], IdentExpr):
                    ch_st = self._lookup(expr.args[0].name)
                elif ch_res.source_var_id is not None:
                    ch_st = self._all_vars.get(ch_res.source_var_id)
                is_mpsc = ch_st.chan_is_mpsc if ch_st is not None else ch_res.chan_is_mpsc
                chan_producers = ch_st.chan_producers if ch_st is not None else ch_res.chan_producers
                ch_name = ch_st.name if ch_st is not None else "<channel>"
                if is_mpsc and len(expr.args) != 3:
                    raise ZcError.single(
                        code="E3010",
                        message=f"MPSC channel `{ch_name}` requires producer id: `{bname}({ch_name}, producer_id, value)`",
                        span=expr.span,
                    )
                if not is_mpsc and len(expr.args) != 2:
                    raise ZcError.single(
                        code="E3010",
                        message=f"SPSC channel `{ch_name}` does not take a producer id: `{bname}({ch_name}, value)`",
                        span=expr.span,
                    )
                pid_val: Optional[int] = None
                if len(expr.args) == 2:
                    val_expr = expr.args[1]
                    val_res = self._analyze_expr(val_expr, cur_reg=cur_reg, consume=True)
                else:
                    self._analyze_expr(expr.args[1], cur_reg=cur_reg, consume=False)
                    if isinstance(expr.args[1], LitExpr) and isinstance(
                        expr.args[1].value, int
                    ):
                        pid_val = expr.args[1].value
                        if pid_val < 0 or (
                            chan_producers is not None and pid_val >= chan_producers
                        ):
                            raise ZcError.single(
                                code="E3010",
                                message=f"MPSC producer id {pid_val} out of bounds for channel `{ch_name}`",
                                span=expr.span,
                            )
                    val_expr = expr.args[2]
                    val_res = self._analyze_expr(val_expr, cur_reg=cur_reg, consume=True)
                if val_res.captures_inner_scope >= 0 and self._contains_fn_type(self.tc.type_of(val_expr)):
                    raise ZcError.single(
                        code="E3007",
                        message="closure escape: cannot send closure capturing borrowed slice or local resource over channel",
                        span=val_expr.span,
                        kind="closure_borrow_escape",
                    )
                if ch_st is not None:
                    ch_st.chan_had_send = True
                    for log in self._parallel_stack:
                        if ch_st.var_id in log.outer_var_ids:
                            log.chan_sends.setdefault(ch_st.var_id, []).append(pid_val)
                return _ExprResult(
                    reg=cur_reg, mult=Mult.MANY, is_strict_linear=False, is_region_resource=False
                )

            if bname in ("recv", "try_recv"):
                self._analyze_expr(expr.args[0], cur_reg=cur_reg, consume=False)
                if isinstance(expr.args[0], IdentExpr):
                    ch_st = self._lookup(expr.args[0].name)
                    if ch_st is not None:
                        for log in self._parallel_stack:
                            if ch_st.var_id in log.outer_var_ids:
                                if bname == "recv":
                                    log.chan_recvs.add(ch_st.var_id)
                                    log.has_blocking_recv = True
                                else:
                                    log.chan_try_recvs.add(ch_st.var_id)
                ret_ty = self.tc.type_of(expr)
                is_lin = is_linear_default(ret_ty, self.tc.enums)
                return _ExprResult(
                    reg=cur_reg,
                    mult=Mult.MANY,
                    is_strict_linear=False,
                    is_region_resource=is_lin,
                )

        if target_info is not None and target_info.kind in (
            "ctor",
            "option_some",
            "result_ok",
            "result_err",
            "struct_ctor",
        ):
            res_ty = self.tc.type_of(expr)
            max_reg = cur_reg
            max_cap = -1
            max_bscope = 0
            max_cap_scope = -1
            ctor_src_ids: List[int] = []
            ctor_bvids: Set[int] = set()
            ctor_shrunk: Optional[str] = None
            for arg in expr.args:
                expected_payload_slice: Optional[SliceTy] = None
                if (
                    target_info.kind == "option_some"
                    and isinstance(res_ty, OptionTy)
                    and isinstance(res_ty.elem, SliceTy)
                    and self.tc.type_of(arg) != res_ty.elem
                ):
                    expected_payload_slice = res_ty.elem
                elif (
                    target_info.kind == "result_ok"
                    and isinstance(res_ty, ResultTy)
                    and isinstance(res_ty.ok, SliceTy)
                    and self.tc.type_of(arg) != res_ty.ok
                ):
                    expected_payload_slice = res_ty.ok
                elif (
                    target_info.kind == "result_err"
                    and isinstance(res_ty, ResultTy)
                    and isinstance(res_ty.err, SliceTy)
                    and self.tc.type_of(arg) != res_ty.err
                ):
                    expected_payload_slice = res_ty.err
                is_opt_slice_coerce = expected_payload_slice is not None
                r = self._analyze_expr(arg, cur_reg=cur_reg, consume=not is_opt_slice_coerce)
                if r.source_var_ids:
                    ctor_src_ids.extend(r.source_var_ids)
                elif r.source_var_id is not None:
                    ctor_src_ids.append(r.source_var_id)
                if r.shrunk_by_var is not None and ctor_shrunk is None:
                    ctor_shrunk = r.shrunk_by_var
                if is_opt_slice_coerce:
                    assert expected_payload_slice is not None
                    self._check_slice_borrow_source(
                        arg, r, is_mut=expected_payload_slice.is_mut, span=arg.span
                    )
                    ctor_bvids.update(self._collect_slice_borrowed_var_ids(arg, r))
                    arg_bscope = r.borrow_scope_depth
                    if r.source_var_id is None and not isinstance(self.tc.type_of(arg), SliceTy):
                        arg_bscope = len(self._scopes) - 1
                    if arg_bscope > max_bscope:
                        max_bscope = arg_bscope
                    if arg_bscope > max_cap_scope:
                        max_cap_scope = arg_bscope
                else:
                    ctor_bvids.update(r.borrowed_var_ids)
                if r.reg > max_reg:
                    max_reg = r.reg
                if r.captures_inner_reg > max_cap:
                    max_cap = r.captures_inner_reg
                if r.borrow_scope_depth > max_bscope:
                    max_bscope = r.borrow_scope_depth
                if r.captures_inner_scope > max_cap_scope:
                    max_cap_scope = r.captures_inner_scope
            is_lin_ctor = is_strict_linear_struct_type(res_ty, self.tc.structs, self.tc.enums)
            return _ExprResult(
                reg=max_reg,
                mult=Mult.ONE if is_lin_ctor else Mult.MANY,
                is_strict_linear=is_lin_ctor,
                is_region_resource=not is_copyable_value(res_ty, self.tc.enums, self.tc.structs),
                source_var_ids=tuple(dict.fromkeys(ctor_src_ids)),
                captures_inner_reg=max_cap,
                borrow_scope_depth=max_bscope,
                captures_inner_scope=max_cap_scope,
                borrowed_var_ids=tuple(sorted(ctor_bvids)),
                shrunk_by_var=ctor_shrunk,
            )

        if target_info is not None and target_info.kind == "fn":
            finfo = self.tc.fns[target_info.name]
            max_borrow_reg = 0
            max_borrow_scope = 0
            has_borrow_arg = False
            max_fn_cap_scope = -1
            max_fn_cap_reg = -1
            all_borrowed_ids: Set[int] = set()
            by_ref_slice_targets: List[Tuple[_BindingState, SourceSpan]] = []
            for arg, param in zip(expr.args, finfo.params):
                if param.explicit_mult == Mult.ZERO:
                    if isinstance(arg, IdentExpr):
                        st = self._lookup(arg.name)
                        if st is not None and st.is_strict_linear:
                            raise ZcError.single(
                                code="E3003",
                                message=f"cannot discard linear (`own`) variable `{st.name}` into `erased` parameter `{param.name}`",
                                span=arg.span,
                            )
                    continue
                if param.by_ref:
                    # `&T` / `mut self` / `mut r: T`: mutates target in place without consuming ownership
                    cur_lv: Expr = arg.operand if (isinstance(arg, UnaryExpr) and arg.op == "&") else arg
                    while isinstance(cur_lv, (FieldExpr, IndexExpr)):
                        if isinstance(cur_lv, IndexExpr):
                            self._analyze_expr(cur_lv.index, cur_reg=cur_reg, consume=False)
                        cur_lv = cur_lv.target
                    if isinstance(cur_lv, IdentExpr):
                        rst = self._lookup(cur_lv.name)
                        if rst is not None:
                            if rst.mult == Mult.ZERO:
                                raise ZcError.single(
                                    code="E3004",
                                    message=f"cannot mutate `erased` binding `{rst.name}` via `&` / `mut` reference",
                                    span=arg.span,
                                )
                            self._mark_use(rst)
                            self._record_outer_access(rst, is_mut=True, is_consume=False)
                            self._check_parallel_mut(rst, arg.span)
                            if (
                                contains_slice_type(param.ty, self.tc.structs, self.tc.enums)
                                or contains_slice_type(rst.ty, self.tc.structs, self.tc.enums)
                                or self._contains_fn_type(param.ty)
                                or self._contains_fn_type(rst.ty)
                            ):
                                by_ref_slice_targets.append((rst, arg.span))
                            if isinstance(param.ty, (FixedArrayTy, VarArrayTy)) or isinstance(
                                rst.ty, (FixedArrayTy, VarArrayTy)
                            ):
                                all_borrowed_ids.add(rst.var_id)
                                if not has_borrow_arg or rst.reg > max_borrow_reg:
                                    max_borrow_reg = rst.reg
                                if not has_borrow_arg or rst.scope_depth > max_borrow_scope:
                                    max_borrow_scope = rst.scope_depth
                                has_borrow_arg = True
                            elif rst.borrowed_var_ids:
                                all_borrowed_ids.update(rst.borrowed_var_ids)
                            if rst.captures_borrowed_scope > max_fn_cap_scope:
                                max_fn_cap_scope = rst.captures_borrowed_scope
                                max_fn_cap_reg = max(max_fn_cap_reg, rst.reg)
                    continue
                if isinstance(param.ty, SliceTy):
                    r = self._analyze_expr(arg, cur_reg=cur_reg, consume=False)
                    self._check_slice_borrow_source(
                        arg, r, is_mut=param.ty.is_mut, span=arg.span
                    )
                    arg_bscope = max(r.borrow_scope_depth, r.captures_inner_scope)
                    if r.source_var_id is None and not isinstance(self.tc.type_of(arg), SliceTy):
                        arg_bscope = max(arg_bscope, len(self._scopes) - 1)
                    arg_breg = max(r.reg, r.captures_inner_reg)
                    if not has_borrow_arg or arg_breg > max_borrow_reg:
                        max_borrow_reg = arg_breg
                    if not has_borrow_arg or arg_bscope > max_borrow_scope:
                        max_borrow_scope = arg_bscope
                    has_borrow_arg = True
                    all_borrowed_ids.update(self._collect_slice_borrowed_var_ids(arg, r))
                    continue
                is_shared_param = param.explicit_mult == Mult.MANY or (
                    isinstance(param.ty, FnTy) and param.explicit_mult != Mult.ONE
                )
                r = self._analyze_expr(arg, cur_reg=cur_reg, consume=not is_shared_param)
                if isinstance(param.ty, (FixedArrayTy, VarArrayTy)) or contains_slice_type(
                    param.ty, self.tc.structs, self.tc.enums
                ):
                    arg_bscope = max(r.borrow_scope_depth, r.captures_inner_scope)
                    if r.source_var_id is None and isinstance(param.ty, (FixedArrayTy, VarArrayTy)):
                        arg_bscope = max(arg_bscope, len(self._scopes) - 1)
                    arg_breg = max(r.reg, r.captures_inner_reg)
                    if not has_borrow_arg or arg_breg > max_borrow_reg:
                        max_borrow_reg = arg_breg
                    if not has_borrow_arg or arg_bscope > max_borrow_scope:
                        max_borrow_scope = arg_bscope
                    has_borrow_arg = True
                    all_borrowed_ids.update(self._collect_slice_borrowed_var_ids(arg, r))
                if (self._contains_fn_type(param.ty) or r.captures_inner_scope >= 0) and r.captures_inner_scope >= 0:
                    if r.captures_inner_scope > max_fn_cap_scope:
                        max_fn_cap_scope = r.captures_inner_scope
                    if r.captures_inner_reg > max_fn_cap_reg:
                        max_fn_cap_reg = r.captures_inner_reg
                    all_borrowed_ids.update(r.borrowed_var_ids)
                if param.is_mut and isinstance(param.ty, (FixedArrayTy, VarArrayTy)) and isinstance(arg, IdentExpr):
                    ast_st = self._lookup(arg.name)
                    if ast_st is not None:
                        self._check_parallel_mut(ast_st, arg.span)
                if is_shared_param and r.is_strict_linear:
                    raise ZcError.single(
                        code="E3003",
                        message=f"cannot pass linear (`own`) value to non-linear parameter `{param.name}` of `{finfo.name}`",
                        span=arg.span,
                    )
            # Prevent smuggling a shorter-lived slice/borrow or borrowing closure into an outer `by_ref` target
            if by_ref_slice_targets:
                for idx_t, (rst, ref_span) in enumerate(by_ref_slice_targets):
                    is_fn_target = self._contains_fn_type(rst.ty)
                    eff_scope = max_borrow_scope if has_borrow_arg else -1
                    eff_reg = max_borrow_reg if has_borrow_arg else -1
                    if is_fn_target and max_fn_cap_scope > eff_scope:
                        eff_scope = max_fn_cap_scope
                    if is_fn_target and max_fn_cap_reg > eff_reg:
                        eff_reg = max_fn_cap_reg
                    for idx_o, (other_st, _) in enumerate(by_ref_slice_targets):
                        if idx_o == idx_t:
                            continue
                        if is_fn_target:
                            other_bscope = other_st.captures_borrowed_scope
                        else:
                            other_bscope = max(other_st.borrow_scope_depth, other_st.scope_depth)
                        if other_bscope > eff_scope:
                            eff_scope = other_bscope
                        if other_st.reg > eff_reg:
                            eff_reg = other_st.reg
                    if eff_scope > rst.scope_depth or eff_reg > rst.reg:
                        raise ZcError.single(
                            code="E3007",
                            message=(
                                f"closure or borrow escapes into outer `&` / `mut` target `{rst.name}` "
                                f"(scope depth {rst.scope_depth}) via call to `{finfo.name}`"
                                if is_fn_target
                                else f"slice or borrow escapes into outer `&` / `mut` target `{rst.name}` "
                                f"(scope depth {rst.scope_depth}) via call to `{finfo.name}`"
                            ),
                            span=ref_span,
                            hint="copy elements into an owned buffer or keep the slice/closure within the target's lifetime",
                            kind="closure_borrow_escape" if is_fn_target else "slice_escape",
                        )
                    if is_fn_target:
                        if eff_scope > rst.captures_borrowed_scope:
                            rst.captures_borrowed_scope = eff_scope
                    elif eff_scope > rst.borrow_scope_depth:
                        rst.borrow_scope_depth = eff_scope
                    if all_borrowed_ids:
                        rst.borrowed_var_ids.update(all_borrowed_ids)
                        self._borrow_tracked_vids.add(rst.var_id)
            ret_ty = finfo.return_type
            if contains_slice_type(ret_ty, self.tc.structs, self.tc.enums):
                ret_reg = max_borrow_reg if has_borrow_arg else cur_reg
                ret_bscope = max_borrow_scope if has_borrow_arg else (len(self._scopes) - 1)
                return _ExprResult(
                    reg=ret_reg,
                    mult=Mult.MANY,
                    is_strict_linear=False,
                    is_region_resource=False,
                    captures_inner_reg=ret_reg,
                    borrow_scope_depth=ret_bscope,
                    captures_inner_scope=ret_bscope,
                    borrowed_var_ids=tuple(sorted(all_borrowed_ids)),
                )
            if self._contains_fn_type(ret_ty) and max_fn_cap_scope >= 0:
                return _ExprResult(
                    reg=max(cur_reg, max_fn_cap_reg),
                    mult=Mult.MANY,
                    is_strict_linear=False,
                    is_region_resource=False,
                    captures_inner_reg=max_fn_cap_reg,
                    borrow_scope_depth=max_fn_cap_scope,
                    captures_inner_scope=max_fn_cap_scope,
                    borrowed_var_ids=tuple(sorted(all_borrowed_ids)),
                )
            is_lin_ret = is_strict_linear_struct_type(ret_ty, self.tc.structs, self.tc.enums)
            return _ExprResult(
                reg=cur_reg,
                mult=Mult.ONE if is_lin_ret else Mult.MANY,
                is_strict_linear=is_lin_ret,
                is_region_resource=not is_copyable_value(ret_ty, self.tc.enums, self.tc.structs),
            )

        if target_info is not None and target_info.kind in (
            "table_method",
            "row_method",
            "view_method",
            "run_phases",
        ):
            if isinstance(callee, FieldExpr):
                self._analyze_expr(callee.target, cur_reg=cur_reg, consume=False)
            for arg in expr.args:
                self._analyze_expr(arg, cur_reg=cur_reg, consume=False)
            return _ExprResult(
                reg=cur_reg,
                mult=Mult.MANY,
                is_strict_linear=False,
                is_region_resource=False,
            )

        if target_info is not None and target_info.kind == "extern":
            for arg in expr.args:
                self._analyze_expr(arg, cur_reg=cur_reg, consume=False)
            ret_ty = self.tc.type_of(expr)
            is_lin_ret = is_strict_linear_struct_type(ret_ty, self.tc.structs, self.tc.enums)
            return _ExprResult(
                reg=cur_reg,
                mult=Mult.ONE if is_lin_ret else Mult.MANY,
                is_strict_linear=is_lin_ret,
                is_region_resource=not is_copyable_value(ret_ty, self.tc.enums, self.tc.structs),
            )

        # Local callable / closure invocation
        callee_res = self._analyze_expr(callee, cur_reg=cur_reg, consume=False)
        if isinstance(callee, IdentExpr):
            cst = self._lookup(callee.name)
            if cst is not None and cst.is_strict_linear:
                if cst.rem_mult == Mult.ZERO:
                    raise ZcError.single(
                        code="E3001",
                        message=f"linear closure `{cst.name}` called more than once",
                        span=callee.span,
                    )
                cst.rem_mult = Mult.ZERO
                self._record_outer_access(cst, is_mut=False, is_consume=True)
        max_arg_reg = callee_res.captures_inner_reg if callee_res.captures_inner_reg >= 0 else 0
        max_arg_bscope = callee_res.captures_inner_scope if callee_res.captures_inner_scope >= 0 else 0
        has_borrow = callee_res.captures_inner_scope >= 0
        closure_borrowed_ids: Set[int] = set(callee_res.borrowed_var_ids)
        callee_fn_ty = self.tc.type_of(callee)
        callee_params = callee_fn_ty.params if isinstance(callee_fn_ty, FnTy) else ()
        for idx, arg in enumerate(expr.args):
            pty = callee_params[idx] if idx < len(callee_params) else None
            if isinstance(pty, SliceTy):
                ar = self._analyze_expr(arg, cur_reg=cur_reg, consume=False)
                self._check_slice_borrow_source(arg, ar, is_mut=pty.is_mut, span=arg.span)
                ab = ar.borrow_scope_depth
                if ar.source_var_id is None and not isinstance(self.tc.type_of(arg), SliceTy):
                    ab = len(self._scopes) - 1
                max_arg_reg = max(max_arg_reg, ar.reg)
                max_arg_bscope = max(max_arg_bscope, ab)
                has_borrow = True
                closure_borrowed_ids.update(self._collect_slice_borrowed_var_ids(arg, ar))
            else:
                ar = self._analyze_expr(arg, cur_reg=cur_reg, consume=True)
                if contains_slice_type(self.tc.type_of(arg), self.tc.structs, self.tc.enums):
                    max_arg_reg = max(max_arg_reg, ar.reg)
                    max_arg_bscope = max(max_arg_bscope, max(ar.borrow_scope_depth, ar.captures_inner_scope))
                    has_borrow = True
                    closure_borrowed_ids.update(self._collect_slice_borrowed_var_ids(arg, ar))
        ret_ty = self.tc.type_of(expr)
        if contains_slice_type(ret_ty, self.tc.structs, self.tc.enums):
            ret_reg = max_arg_reg if has_borrow else cur_reg
            ret_bscope = max_arg_bscope if has_borrow else (len(self._scopes) - 1)
            return _ExprResult(
                reg=ret_reg,
                mult=Mult.MANY,
                is_strict_linear=False,
                is_region_resource=False,
                captures_inner_reg=ret_reg,
                borrow_scope_depth=ret_bscope,
                captures_inner_scope=ret_bscope,
                borrowed_var_ids=tuple(sorted(closure_borrowed_ids)),
            )
        return _ExprResult(
            reg=cur_reg,
            mult=Mult.MANY,
            is_strict_linear=False,
            is_region_resource=not is_copyable_value(ret_ty, self.tc.enums, self.tc.structs),
        )

    def _check_slice_borrow_source(
        self,
        buf_expr: Expr,
        buf_res: _ExprResult,
        *,
        is_mut: bool,
        span: SourceSpan,
    ) -> None:
        buf_st: Optional[_BindingState] = None
        if isinstance(buf_expr, IdentExpr):
            buf_st = self._lookup(buf_expr.name)
        elif buf_res.source_var_id is not None:
            buf_st = self._all_vars.get(buf_res.source_var_id)
        if buf_st is not None:
            if isinstance(buf_st.ty, VarArrayTy):
                if buf_st.storage_hint == "ring" or buf_st.is_fifo:
                    raise ZcError.single(
                        code="E2006",
                        message=f"cannot borrow contiguous slice of circular `ring` / FIFO `VarArray` `{buf_st.name}`",
                        span=span,
                        hint="ring buffers are non-contiguous and cannot yield a contiguous `Slice<T>`/`MutSlice<T>`",
                    )
                if buf_st.storage_hint == "packed":
                    raise ZcError.single(
                        code="E2006",
                        message=f"cannot borrow contiguous slice of relocatable `packed` `VarArray` `{buf_st.name}`",
                        span=span,
                        hint="`PACKED_COMPACT` buffers can relocate on compaction/resize; use `LIFO`, `BIPOLAR`, or `VM_LANE` storage for slices",
                    )
                if buf_st.had_as_ptr_span is None:
                    buf_st.had_as_ptr_span = span
                if buf_st.slice_borrow_span is None:
                    buf_st.slice_borrow_span = span
            if is_mut:
                self._check_parallel_mut(buf_st, span)

    def _check_parallel_mut(self, st: _BindingState, span: SourceSpan) -> None:
        self._record_outer_access(st, is_mut=True, is_consume=False)
        for log in self._parallel_stack:
            if st.var_id in log.outer_var_ids:
                raise ZcError.single(
                    code="E3008",
                    message=f"cannot mutate outer container `{st.name}` inside `parallel` (d_ro = {log.d_ro})",
                    span=span,
                )

    def _check_vararray_mut_and_outlives(
        self,
        target: Expr,
        arr_res: _ExprResult,
        val_res: _ExprResult,
        val_ty: Type,
        span: SourceSpan,
    ) -> None:
        if isinstance(target, IdentExpr):
            st = self._lookup(target.name)
            if st is not None:
                self._check_parallel_mut(st, span)
                if (
                    not is_copyable_value(val_ty, self.tc.enums, self.tc.structs)
                    and (val_res.reg > st.reg or val_res.captures_inner_reg > st.reg)
                ):
                    inner_r = max(val_res.reg, val_res.captures_inner_reg)
                    rels = [
                        RelatedSpan(st.span, f"outer `{st.name}` declared here (region {st.reg})", role="definition")
                    ]
                    rels.extend(self._related_for_result(val_res, role="origin", label_prefix="inner value"))
                    raise ZcError.single(
                        code="E3007",
                        message=f"outlives violation: outer `{st.name}` (region {st.reg}) cannot store value from inner region {inner_r}",
                        span=span,
                        kind="outlives_violation",
                        related=rels,
                        facts={
                            "target": st.name,
                            "outer_region": st.reg,
                            "inner_region": inner_r,
                            "function": self._fn_name,
                        },
                    )
                if (
                    val_res.captures_inner_scope > st.scope_depth
                    or (
                        contains_slice_type(val_ty, self.tc.structs, self.tc.enums)
                        and val_res.borrow_scope_depth > st.scope_depth
                    )
                ):
                    is_clo_va = self._contains_fn_type(val_ty) and val_res.captures_inner_scope > st.scope_depth
                    rels = [
                        RelatedSpan(st.span, f"outer `{st.name}` declared here (scope {st.scope_depth})", role="definition")
                    ]
                    rels.extend(self._related_for_result(val_res, role="origin", label_prefix="borrowed buffer"))
                    raise ZcError.single(
                        code="E3007",
                        message=(
                            f"closure escape: outer `{st.name}` cannot store closure capturing shorter-lived borrowed slice or local resource"
                            if is_clo_va
                            else f"outlives violation: outer `{st.name}` cannot store borrowed value referencing shorter-lived inner scope"
                        ),
                        span=span,
                        kind="closure_borrow_escape" if is_clo_va else "escaping_slice",
                        related=rels,
                        facts={
                            "target": st.name,
                            "outer_scope": st.scope_depth,
                            "inner_scope": max(val_res.borrow_scope_depth, val_res.captures_inner_scope),
                            "function": self._fn_name,
                        },
                    )
        elif (
            not is_copyable_value(val_ty, self.tc.enums, self.tc.structs)
            and (val_res.reg > arr_res.reg or val_res.captures_inner_reg > arr_res.reg)
        ):
            inner_r = max(val_res.reg, val_res.captures_inner_reg)
            rels = self._related_for_result(val_res, role="origin", label_prefix="inner value")
            raise ZcError.single(
                code="E3007",
                message="outlives violation: outer container cannot store value from shorter-lived inner region",
                span=span,
                kind="outlives_violation",
                related=rels,
                facts={"outer_region": arr_res.reg, "inner_region": inner_r, "function": self._fn_name},
            )


def analyze_qtt_regions(prog: Program, tc: TypeCheckResult) -> QttRegionReport:
    """Run Pass 2 (QTT {0,1,ω}, region inference wfIn d, and structured concurrency)."""
    return _QttRegionAnalyzer(prog, tc).analyze()


__all__ = [
    "IntervalInfo",
    "FbipCandidate",
    "ParallelCheckInfo",
    "FnQttRegionInfo",
    "QttRegionReport",
    "analyze_qtt_regions",
]
