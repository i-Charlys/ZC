"""Pass 5: Strict ISO C11 Code Generator over `csrc/zclang_rt.h` (`docs/ZC_SYNTAX.md`)."""

from __future__ import annotations

from dataclasses import dataclass
import re
from typing import Any, Callable, Dict, FrozenSet, List, Optional, Set, Tuple

from zclang.aara_verifier import AaraCertificateReport
from zclang.apa_recursion import analyze_fn_apa, emit_apa_c11_helpers
from zclang.ast import (
    ArrayFillExpr,
    ArrayInitEntry,
    ArrayLitExpr,
    ArrayRepeatExpr,
    AssignStmt,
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
    ConstDef,
    ContinueStmt,
    CtorPat,
    Expr,
    ExprStmt,
    FieldExpr,
    FnDef,
    ForEachStmt,
    ForStmt,
    IdentBind,
    IdentExpr,
    IfExpr,
    ImplBlock,
    IncrementalViewDef,
    IndexExpr,
    LetBind,
    LetStmt,
    LitExpr,
    LitPat,
    MatchExpr,
    ParForStmt,
    ParReduceExpr,
    ParallelExpr,
    PathExpr,
    Pattern,
    PhaseDef,
    Program,
    RangeExpr,
    RangePat,
    RawBlockExpr,
    RegionExpr,
    ReturnStmt,
    SizeofExpr,
    StateTransitionExpr,
    Stmt,
    StructLitExpr,
    SubSliceExpr,
    TableDef,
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
from zclang.errors import SourceSpan, ZcError
from zclang.qtt_regions import FnQttRegionInfo, IntervalInfo, QttRegionReport
from zclang.storage_coloring import (
    FbipArmDecision,
    FnStorageReport,
    StorageClass,
    StorageColorReport,
    VarStorageDecision,
)
from zclang.typesys import (
    F32_TY,
    F64_TY,
    F32X4_TY,
    F32X8_TY,
    I32_TY,
    I32X4_TY,
    I32X8_TY,
    I64_TY,
    U8_TY,
    U8X16_TY,
    U8X32_TY,
    U16_TY,
    U32_TY,
    U32X4_TY,
    U32X8_TY,
    U64_TY,
    ArrayInitPlan,
    ChanTy,
    EnumDefInfo,
    EnumTy,
    FixedArrayTy,
    FlagsDefInfo,
    FlagsTy,
    FnTy,
    Mult,
    OpaqueTy,
    OptionTy,
    PhaseRefTy,
    PrimTy,
    PtrTy,
    RangeTy,
    ResultTy,
    RowHandleTy,
    RowViewTy,
    SliceTy,
    StateTransitionTy,
    StructDefInfo,
    StructTy,
    TableDefInfo,
    TablePatchTy,
    TableRefTy,
    TableSnapshotTy,
    TupleTy,
    Type,
    TypeCheckResult,
    UNIT_TY,
    VarArrayTy,
    ViewRefTy,
    c_align_of,
    c_size_estimate,
    int_backing_bytes,
    is_float_type,
    is_int_type,
    is_scalar,
    is_signed_int_type,
    is_simd_type,
    is_unit_or_void,
    is_unsigned_int_type,
    parse_int_prim_name,
    soa_conflict_free_stride_bytes,
)

# Load Brique 9 exact-integer Farkas certificate synthesizer & independent verifier
import importlib.util as _importlib_util
from pathlib import Path as _Path

def _load_farkas_module():
    mod_path = _Path(__file__).resolve().parent.parent / "python" / "verify_farkas_cert.py"
    spec = _importlib_util.spec_from_file_location("_zc_verify_farkas_cert", str(mod_path))
    if spec is None or spec.loader is None:
        raise RuntimeError(f"cannot load Farkas certificate module at {mod_path}")
    mod = _importlib_util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod

_FARKAS_MOD = _load_farkas_module()


def _c_string_literal(s: str) -> str:
    out = ['"']
    for ch in s:
        if ch == "\\":
            out.append("\\\\")
        elif ch == '"':
            out.append('\\"')
        elif ch == "\n":
            out.append("\\n")
        elif ch == "\r":
            out.append("\\r")
        elif ch == "\t":
            out.append("\\t")
        elif 32 <= ord(ch) < 127:
            out.append(ch)
        else:
            b = ch.encode("utf-8")
            for byte in b:
                out.append(f"\\x{byte:02x}")
    out.append('"')
    return "".join(out)


def _next_pow2(n: int) -> int:
    if n <= 2:
        return 2
    p = 2
    while p < n:
        p *= 2
    return p


def _mangle_ident(text: str) -> str:
    return "".join(c if (c.isalnum() or c == "_") else "_" for c in text)


def _strip_outer_parens(expr: str) -> str:
    """Strip balanced outermost parentheses so `if (...)` never triggers `-Wparentheses-equality`."""
    s = expr.strip()
    while len(s) >= 2 and s[0] == "(" and s[-1] == ")":
        depth = 0
        in_str = False
        esc = False
        closes_at_end = True
        for i, ch in enumerate(s):
            if in_str:
                if esc:
                    esc = False
                elif ch == "\\":
                    esc = True
                elif ch == '"':
                    in_str = False
                continue
            if ch == '"':
                in_str = True
                continue
            if ch == "(":
                depth += 1
            elif ch == ")":
                depth -= 1
                if depth == 0 and i < len(s) - 1:
                    closes_at_end = False
                    break
        if closes_at_end and depth == 0:
            s = s[1:-1].strip()
        else:
            break
    return s


def _is_simple_c_atom(s: str) -> bool:
    """Return True if `s` is an atomic C expression that needs no extra parentheses."""
    s = s.strip()
    if not s:
        return False
    if s in ("true", "false", "INT64_MIN"):
        return True
    if s[0].isdigit():
        return all(c.isalnum() or c in (".", "_", "+", "-") for c in s) and (" " not in s)
    if s[0] == "_" or s[0].isalpha():
        return all(c.isalnum() or c in ("_", ".") for c in s)
    return False


def _paren_operand(s: str) -> str:
    s = s.strip()
    if _is_simple_c_atom(s):
        return s
    # Avoid double-wrapping already-parenthesized expressions
    if len(s) >= 2 and s[0] == "(" and s[-1] == ")" and _strip_outer_parens(s) != s:
        return s
    return f"({s})"


_STATIC_BUF_THRESHOLD = 4096
_NONSTATIC_RSTACK_THRESHOLD = 16384

_INT_TYPE_BOUNDS: Dict[str, Tuple[int, int]] = {
    **{f"u{w}": (0, (1 << w) - 1) for w in range(1, 65)},
    **{f"i{w}": (-(1 << (w - 1)), (1 << (w - 1)) - 1) for w in range(1, 65)},
}

_SIMD_LOAD_INFO: Dict[str, Tuple[str, str, int, Type]] = {
    "u8x16_load": ("zc_u8x16", "zc_rt_u8x16_load_u", 16, U8_TY),
    "i32x4_load": ("zc_i32x4", "zc_rt_i32x4_load_u", 4, I32_TY),
    "u32x4_load": ("zc_u32x4", "zc_rt_u32x4_load_u", 4, U32_TY),
    "f32x4_load": ("zc_f32x4", "zc_rt_f32x4_load_u", 4, F32_TY),
    "u8x32_load": ("zc_u8x32", "zc_rt_u8x32_load_u", 32, U8_TY),
    "i32x8_load": ("zc_i32x8", "zc_rt_i32x8_load_u", 8, I32_TY),
    "u32x8_load": ("zc_u32x8", "zc_rt_u32x8_load_u", 8, U32_TY),
    "f32x8_load": ("zc_f32x8", "zc_rt_f32x8_load_u", 8, F32_TY),
}

_SIMD_STORE_INFO: Dict[str, Tuple[str, str, int, Type]] = {
    "u8x16_store": ("zc_u8x16", "zc_rt_u8x16_store_u", 16, U8_TY),
    "i32x4_store": ("zc_i32x4", "zc_rt_i32x4_store_u", 4, I32_TY),
    "u32x4_store": ("zc_u32x4", "zc_rt_u32x4_store_u", 4, U32_TY),
    "f32x4_store": ("zc_f32x4", "zc_rt_f32x4_store_u", 4, F32_TY),
    "u8x32_store": ("zc_u8x32", "zc_rt_u8x32_store_u", 32, U8_TY),
    "i32x8_store": ("zc_i32x8", "zc_rt_i32x8_store_u", 8, I32_TY),
    "u32x8_store": ("zc_u32x8", "zc_rt_u32x8_store_u", 8, U32_TY),
    "f32x8_store": ("zc_f32x8", "zc_rt_f32x8_store_u", 8, F32_TY),
}

_SIMD_PURE_C_FN: Dict[str, str] = {
    "u8x16_splat": "zc_rt_u8x16_splat",
    "u8x16_xor": "zc_rt_u8x16_xor",
    "u8x16_and": "zc_rt_u8x16_and",
    "u8x16_or": "zc_rt_u8x16_or",
    "u8x16_add": "zc_rt_u8x16_add",
    "u8x16_shr4": "zc_rt_u8x16_shr4",
    "u8x16_tbl": "zc_rt_u8x16_tbl",
    "u8x16_select": "zc_rt_u8x16_select",
    "i32x4_splat": "zc_rt_i32x4_splat",
    "i32x4_add": "zc_rt_i32x4_add",
    "i32x4_sub": "zc_rt_i32x4_sub",
    "i32x4_mul": "zc_rt_i32x4_mul",
    "i32x4_hsum": "zc_rt_i32x4_hsum",
    "u32x4_splat": "zc_rt_u32x4_splat",
    "u32x4_add": "zc_rt_u32x4_add",
    "u32x4_xor": "zc_rt_u32x4_xor",
    "u32x4_and": "zc_rt_u32x4_and",
    "u32x4_hsum": "zc_rt_u32x4_hsum",
    "u32x4_div_const": "zc_rt_u32x4_div_const",
    "u32x4_mod_const": "zc_rt_u32x4_mod_const",
    "f32x4_splat": "zc_rt_f32x4_splat",
    "f32x4_add": "zc_rt_f32x4_add",
    "f32x4_sub": "zc_rt_f32x4_sub",
    "f32x4_mul": "zc_rt_f32x4_mul",
    "f32x4_fma": "zc_rt_f32x4_fma",
    "f32x4_hsum": "zc_rt_f32x4_hsum",
    "f32x4_select": "zc_rt_f32x4_select",
    "u8x32_splat": "zc_rt_u8x32_splat",
    "u8x32_and": "zc_rt_u8x32_and",
    "u8x32_or": "zc_rt_u8x32_or",
    "u8x32_xor": "zc_rt_u8x32_xor",
    "u8x32_add": "zc_rt_u8x32_add",
    "u8x32_shr4": "zc_rt_u8x32_shr4",
    "u8x32_tbl": "zc_rt_u8x32_tbl",
    "u8x32_tbl32": "zc_rt_u8x32_tbl32",
    "f32x8_splat": "zc_rt_f32x8_splat",
    "f32x8_add": "zc_rt_f32x8_add",
    "f32x8_sub": "zc_rt_f32x8_sub",
    "f32x8_mul": "zc_rt_f32x8_mul",
    "f32x8_fma": "zc_rt_f32x8_fma",
    "f32x8_hsum": "zc_rt_f32x8_hsum",
    "i32x8_splat": "zc_rt_i32x8_splat",
    "i32x8_add": "zc_rt_i32x8_add",
    "i32x8_sub": "zc_rt_i32x8_sub",
    "i32x8_mul": "zc_rt_i32x8_mul",
    "i32x8_hsum": "zc_rt_i32x8_hsum",
    "u32x8_splat": "zc_rt_u32x8_splat",
    "u32x8_add": "zc_rt_u32x8_add",
    "u32x8_and": "zc_rt_u32x8_and",
    "u32x8_or": "zc_rt_u32x8_or",
    "u32x8_xor": "zc_rt_u32x8_xor",
    "u32x8_hsum": "zc_rt_u32x8_hsum",
    "u32x8_div_const": "zc_rt_u32x8_div_const",
    "u32x8_mod_const": "zc_rt_u32x8_mod_const",
}

_WIRE_READ_INFO: Dict[str, Tuple[str, str, int]] = {
    "read_u16_le": ("uint16_t", "zc_rt_read_u16_le_u", 2),
    "read_u32_le": ("uint32_t", "zc_rt_read_u32_le_u", 4),
    "read_u64_le": ("uint64_t", "zc_rt_read_u64_le_u", 8),
    "read_i64_le": ("int64_t", "zc_rt_read_i64_le_u", 8),
    "read_u16_be": ("uint16_t", "zc_rt_read_u16_be_u", 2),
    "read_u32_be": ("uint32_t", "zc_rt_read_u32_be_u", 4),
    "read_u64_be": ("uint64_t", "zc_rt_read_u64_be_u", 8),
    "read_i64_be": ("int64_t", "zc_rt_read_i64_be_u", 8),
}

_WIRE_WRITE_INFO: Dict[str, Tuple[str, str, int]] = {
    "write_u16_le": ("uint16_t", "zc_rt_write_u16_le_u", 2),
    "write_u32_le": ("uint32_t", "zc_rt_write_u32_le_u", 4),
    "write_u64_le": ("uint64_t", "zc_rt_write_u64_le_u", 8),
    "write_i64_le": ("int64_t", "zc_rt_write_i64_le_u", 8),
    "write_u16_be": ("uint16_t", "zc_rt_write_u16_be_u", 2),
    "write_u32_be": ("uint32_t", "zc_rt_write_u32_be_u", 4),
    "write_u64_be": ("uint64_t", "zc_rt_write_u64_be_u", 8),
    "write_i64_be": ("int64_t", "zc_rt_write_i64_be_u", 8),
}


@dataclass
class _HoistedArrayInfo:
    """Loop-invariant hoisted contiguous pointer & bounds for an array variable."""

    zc_name: str
    var_c_name: str
    elem_ty: Type
    elem_c: str
    ptr_c: str
    len_c: str
    is_fixed_array: bool
    is_writable: bool
    unchecked_node_ids: Set[int]
    is_byte_ptr: bool = False


class _GuardState:
    """Flow-sensitive sound bounds & length facts for guard-dominated elimination."""

    def __init__(self) -> None:
        self.var_bounds: Dict[str, Tuple[int, Optional[int]]] = {}
        self.var_margin: Dict[Tuple[str, str], int] = {}
        self.var_le_len: Set[Tuple[str, str]] = set()
        self.arr_min_len: Dict[str, int] = {}
        self.len_aliases: Dict[str, str] = {}
        self.expr_margin: Dict[Tuple[Any, str], Tuple[int, FrozenSet[str]]] = {}
        # Brique 9 exact-integer polyhedral Farkas state:
        # poly_constraints: list of (coeffs_map, rhs) representing sum(c[v]*v) <= rhs
        self.poly_constraints: List[Tuple[Dict[str, int], int]] = []
        # len_products: list of (arr_c_name, H_aff, W_aff) representing H_aff * W_aff <= len(arr_c)
        self.len_products: List[Tuple[str, Tuple[Dict[str, int], int], Tuple[Dict[str, int], int]]] = []
        # slice_ranges: slice_c_name -> (base_arr_c_name, lo_aff, hi_aff)
        self.slice_ranges: Dict[str, Tuple[str, Tuple[Dict[str, int], int], Tuple[Dict[str, int], int]]] = {}
        # disjoint_pairs: Farkas-certified disjoint slice pairs (min_c, max_c)
        self.disjoint_pairs: Set[Tuple[str, str]] = set()
        # Inductive loop nonnegativity invariants: c_names proven >= 0 across the active loop body
        self.nonneg_invariants: Set[str] = set()

    def copy(self) -> _GuardState:
        g = _GuardState()
        g.var_bounds = dict(self.var_bounds)
        g.var_margin = dict(self.var_margin)
        g.var_le_len = set(self.var_le_len)
        g.arr_min_len = dict(self.arr_min_len)
        g.len_aliases = dict(self.len_aliases)
        g.expr_margin = dict(self.expr_margin)
        g.poly_constraints = [(dict(cm), rhs) for cm, rhs in self.poly_constraints]
        g.len_products = [
            (ac, (dict(h[0]), h[1]), (dict(w[0]), w[1]))
            for ac, h, w in self.len_products
        ]
        g.slice_ranges = {
            k: (b, (dict(lo[0]), lo[1]), (dict(hi[0]), hi[1]))
            for k, (b, lo, hi) in self.slice_ranges.items()
        }
        g.disjoint_pairs = set(self.disjoint_pairs)
        g.nonneg_invariants = set(self.nonneg_invariants)
        return g

    def invalidate_var(self, c_name: str) -> None:
        self.var_bounds.pop(c_name, None)
        self.arr_min_len.pop(c_name, None)
        self.len_aliases.pop(c_name, None)
        for k in [k for k, v in self.len_aliases.items() if v == c_name]:
            del self.len_aliases[k]
        for k in [k for k in self.var_margin if k[0] == c_name or k[1] == c_name]:
            del self.var_margin[k]
        for k in [k for k in self.var_le_len if k[0] == c_name or k[1] == c_name]:
            self.var_le_len.discard(k)
        for k in [
            k
            for k, (_, deps) in self.expr_margin.items()
            if k[1] == c_name or c_name in deps
        ]:
            del self.expr_margin[k]
        len_key = f"__len:{c_name}"
        self.poly_constraints = [
            (cm, rhs)
            for cm, rhs in self.poly_constraints
            if c_name not in cm and len_key not in cm
        ]
        self.len_products = [
            (ac, h, w)
            for ac, h, w in self.len_products
            if ac != c_name
            and c_name not in h[0]
            and len_key not in h[0]
            and c_name not in w[0]
            and len_key not in w[0]
        ]
        self.slice_ranges.pop(c_name, None)
        for k in [
            k
            for k, (b, lo, hi) in self.slice_ranges.items()
            if b == c_name
            or c_name in lo[0]
            or len_key in lo[0]
            or c_name in hi[0]
            or len_key in hi[0]
        ]:
            del self.slice_ranges[k]
        for pair in [p for p in self.disjoint_pairs if c_name in p]:
            self.disjoint_pairs.discard(pair)

    def add_poly_le(self, coeffs: Dict[str, int], rhs: int) -> None:
        """Record exact linear inequality sum(coeffs[v]*v) <= rhs."""
        clean = {k: v for k, v in coeffs.items() if v != 0}
        if not clean:
            return
        # Deduplicate exact identical constraints
        for cm, r in self.poly_constraints:
            if cm == clean and r <= rhs:
                return
        self.poly_constraints.append((clean, rhs))

    def refine_bound(self, c_name: str, lo: Optional[int], hi: Optional[int]) -> None:
        cur_lo, cur_hi = self.var_bounds.get(c_name, (-(1 << 63), None))
        new_lo = max(cur_lo, lo) if lo is not None else cur_lo
        if hi is not None:
            new_hi: Optional[int] = min(cur_hi, hi) if cur_hi is not None else hi
        else:
            new_hi = cur_hi
        self.var_bounds[c_name] = (new_lo, new_hi)

    def add_margin(self, idx_c: str, arr_c: str, margin: int, *, arr_max_len: int = 0xFFFFFFFF) -> None:
        if margin <= 0:
            return
        prev = self.var_margin.get((idx_c, arr_c), 0)
        if margin > prev:
            self.var_margin[(idx_c, arr_c)] = margin
        self.var_le_len.add((idx_c, arr_c))
        if arr_max_len >= margin:
            self.refine_bound(idx_c, None, arr_max_len - margin)

    def add_le_len(self, idx_c: str, arr_c: str, *, arr_max_len: int = 0xFFFFFFFF) -> None:
        self.var_le_len.add((idx_c, arr_c))
        self.refine_bound(idx_c, None, arr_max_len)

    def add_min_len(self, arr_c: str, min_l: int) -> None:
        if min_l <= 0:
            return
        prev = self.arr_min_len.get(arr_c, 0)
        if min_l > prev:
            self.arr_min_len[arr_c] = min_l

    def add_expr_margin(
        self, canon_key: Any, arr_c: str, margin: int, deps: FrozenSet[str]
    ) -> None:
        if margin <= 0:
            return
        prev = self.expr_margin.get((canon_key, arr_c))
        if prev is None or margin > prev[0]:
            self.expr_margin[(canon_key, arr_c)] = (margin, deps)


@dataclass
class _VarBinding:
    zc_name: str
    c_name: str
    ty: Type
    mult: Mult
    storage: Optional[VarStorageDecision]
    is_any_array: bool = False
    is_chan_scalar: bool = False
    is_chan_mpsc: bool = False
    is_pointer_param: bool = False
    is_mut: bool = False
    is_fixed_array_ptr: bool = False
    is_fixed_array_const: bool = False
    is_fixed_array_byte_ptr: bool = False
    unboxed_view_mode: Optional[str] = None  # None | "ro" | "rw"
    unboxed_view_c_type: Optional[str] = None
    slice_c_type: Optional[str] = None
    fn_param_idx: Optional[int] = None
    nibble_proven: bool = False


@dataclass
class _ScopeCleanup:
    kind: str  # "lifo" | "bip" | "pack" | "vm" | "any_arr" | "ring_cursor" | "chan_cursor" | "aux_rstack" | "region"
    c_expr: str
    extra: str = ""


@dataclass
class _LoopFrame:
    label: Optional[str]
    cleanup_depth: int
    brk_label: str
    cont_label: str
    brk_used: bool = False
    cont_used: bool = False


@dataclass
class _BlockFrame:
    block_id: int
    label: Optional[str]
    cleanup_depth: int
    res_var: Optional[str]
    res_ty: Type
    end_label: str
    expect_unit: bool
    end_used: bool = False


class _C11Codegen:
    """Deterministic ISO C11 emitter consuming M1-M3 typed/colored/AARA IR."""

    def __init__(
        self,
        prog: Program,
        tc: TypeCheckResult,
        qr: QttRegionReport,
        sc: StorageColorReport,
        aara: AaraCertificateReport,
        *,
        lib_mode: bool = False,
        cert_sink: Optional[List[Dict[str, Any]]] = None,
        emit_line_directives: bool = False,
        backend: str = "c11",
        fusion_report: Optional[Any] = None,
        contract_report: Optional[Any] = None,
        contracts_mode: str = "check",
        emit_gpu: Optional[str] = None,
        gpu_bundles_sink: Optional[List[Any]] = None,
        dbsp_report: Optional[Any] = None,
        phase_report: Optional[Any] = None,
        ram_budget_rep: Optional[Any] = None,
    ) -> None:
        self.prog = prog
        self.tc = tc
        self.qr = qr
        self.sc = sc
        self.aara = aara
        self.lib_mode = lib_mode
        self._cert_sink: Optional[List[Dict[str, Any]]] = cert_sink
        self.emit_line_directives = emit_line_directives
        self.backend = backend
        self._fusion_report = fusion_report
        self._fusion_groups_by_block: Dict[int, Dict[int, Any]] = (
            dict(fusion_report.groups_by_block) if fusion_report is not None else {}
        )
        self._fusion_elided_let_ids: Set[int] = (
            set(fusion_report.elided_let_ids) if fusion_report is not None else set()
        )
        self._contracted_temp_scalars: Dict[str, str] = {}
        self._contract_report = contract_report
        self._contract_proved_ids: Set[int] = (
            set(contract_report.proved_expr_ids) if contract_report is not None else set()
        )
        self._contracts_mode = contracts_mode
        self._emit_gpu = emit_gpu
        self._gpu_bundles_sink = gpu_bundles_sink
        self.uses_gpu_runtime = bool(getattr(tc, "gpu_loops", None))
        self.uses_zc20_tables = bool(getattr(tc, "tables", None))
        self.uses_zc20_dbsp = bool(getattr(tc, "incremental_views", None))
        self.uses_zc20_phases = bool(getattr(tc, "phases", None))
        self._dbsp_report = dbsp_report
        self._phase_report = phase_report
        self._ram_budget_rep = ram_budget_rep
        if self.uses_zc20_dbsp and self._dbsp_report is None:
            from zclang.dbsp_compiler import analyze_dbsp_views
            self._dbsp_report = analyze_dbsp_views(prog, tc)
        if self.uses_zc20_phases and self._phase_report is None:
            from zclang.phase_scheduler import analyze_phase_schedules
            self._phase_report = analyze_phase_schedules(prog, tc)
        self._zc20_defs: List[str] = []
        self._zc20_phase_defs: List[str] = []
        self._zc20_phase_protos: List[str] = []
        self._zc20_wave_defs: List[str] = []
        self._zc20_wave_id = 0
        self._zc20_needs_par_preamble = False
        self._table_col_ids: Dict[Tuple[str, str, str], int] = {}
        self._table_unified_cols: Dict[str, List[Tuple[str, Type, int, int]]] = {}
        self._table_arena_bytes: Dict[str, int] = {}
        self._table_patch_bytes: Dict[str, int] = {}
        self._table_patch_max_cells: Dict[str, int] = {}
        if self.uses_zc20_tables:
            self._init_zc20_table_layouts()
        self.uses_dag_wire_validator = any(
            w.schema == "dag" for w in getattr(tc, "wire_structs", {}).values()
        )
        self._wire_helpers_emitted: Set[str] = set()
        self._apa_helpers_needed: Set[str] = set()
        self._apa_certs: Dict[str, Dict[str, Any]] = {}
        self._all_fn_defs_by_name: Dict[str, FnDef] = {
            item.name: item for item in prog.items if isinstance(item, FnDef)
        }
        self._last_line_directive: Optional[Tuple[str, int]] = None
        self._farkas_seen_keys: Set[str] = set()

        self._tmp_id = 0
        self._clo_id = 0
        self._par_id = 0

        # Program-wide feature flags
        self.uses_packed_compact = any(
            fn.uses_packed_compact for fn in sc.functions.values()
        )
        self.uses_vm_graph = any(
            fn.uses_vm_graph for fn in sc.functions.values()
        )
        self.uses_fbip_slab = any(
            fn.uses_fbip_slab for fn in sc.functions.values()
        )
        self.uses_bipolar = any(
            d.storage_class == StorageClass.BIPOLAR
            for fn in sc.functions.values()
            for d in fn.decisions.values()
        )
        self.uses_multi_bipolar = any(
            fn.uses_multi_bipolar for fn in sc.functions.values()
        )
        self.mb_num_lanes = max(
            (fn.max_bipolar_lanes for fn in sc.functions.values()),
            default=0,
        )
        self.uses_parallel = self._detect_uses_parallel()

        # Identify FBIP-managed enums
        self.fbip_enums: Set[str] = set()
        for ename, einfo in tc.enums.items():
            if einfo.is_recursive:
                self.fbip_enums.add(ename)
        for fn_rep in sc.functions.values():
            fn_qr = self.qr.functions.get(fn_rep.fn_name)
            for dec in fn_rep.decisions.values():
                if dec.storage_class == StorageClass.FBIP_SLAB and fn_qr is not None:
                    for iv in fn_qr.intervals:
                        if iv.var_id == dec.var_id and isinstance(iv.ty, EnumTy):
                            self.fbip_enums.add(iv.ty.name)
            for arms in fn_rep.fbip_decisions.values():
                if fn_qr is not None:
                    for arm in arms:
                        for cand in fn_qr.fbip_candidates:
                            if cand.match_expr_id == arm.match_expr_id:
                                self.fbip_enums.add(cand.enum_name)

        self.fbip_variant_layouts: Dict[str, Dict[str, Dict[str, Any]]] = {}
        self.uses_fbip_aux_tuples = False
        self.max_fbip_aux_fields = 4
        self._compute_fbip_layouts()

        # Type registry
        self._type_defs: List[str] = []
        self._type_names: Dict[str, str] = {}
        self._registered_type_keys: Set[str] = set()
        self._const_defs: List[str] = []
        self._bytes_defs: List[str] = []
        self._bytes_literals: Dict[bytes, str] = {}
        self._const_bindings: Dict[str, _VarBinding] = {}
        self._helper_defs: List[str] = []
        self._closure_defs: List[str] = []
        self._parallel_defs: List[str] = []
        self._par_loop_defs: List[str] = []
        self._fn_protos: List[str] = []
        self._fn_defs: List[str] = []

        # Per-function / per-closure generation state
        self._cur_fn: Optional[FnDef] = None
        self._cur_ret_type: Type = UNIT_TY
        self._cur_is_recursive: bool = False
        self._cur_fn_qr: Optional[FnQttRegionInfo] = None
        self._cur_fn_sc: Optional[FnStorageReport] = None
        self._var_dec_by_ast_id: Dict[Tuple[int, str], VarStorageDecision] = {}
        self._var_dec_by_var_id: Dict[int, VarStorageDecision] = {}
        self._intervals_by_ast_id: Dict[Tuple[int, str], IntervalInfo] = {}

        self._scopes: List[Dict[str, _VarBinding]] = []
        self._c_names_in_fn: Set[str] = set()
        self._cleanup_stack: List[List[_ScopeCleanup]] = []
        self._fn_region_var: Optional[str] = None
        self._fn_caller_reg_var: Optional[str] = None
        self._stmts: List[str] = []
        self._indent = 1
        self._in_parallel_branch: bool = False
        self._parallel_depth: int = 0
        self._hoisted_arrays: Dict[str, _HoistedArrayInfo] = {}
        self._hoisted_soa_fields: Dict[Tuple[str, str], _HoistedArrayInfo] = {}
        self._loop_var_ranges: Dict[str, Tuple[Optional[int], Optional[int], str, str, Type, Tuple[str, ...]]] = {}
        self._dynamic_hoist_depth: int = 0
        self._guard_state: _GuardState = _GuardState()
        self._mutated_c_names_stack: List[Set[str]] = []
        self._fn_mutated_var_names: Set[str] = set()
        self._loop_frames: List[_LoopFrame] = []
        self._block_frames: List[_BlockFrame] = []
        self._cur_memo_ctx: Optional[Dict[str, Any]] = None
        self._cur_tce_ctx: Optional[Dict[str, Any]] = None
        self._fn_hoisted_slices: Dict[str, Tuple[str, str, str, bool, int]] = {}

        # Call-graph & whole-program unboxed-view / pure-leaf analysis
        self._fns_in_parallel: Set[str] = set()
        self._recursive_fns: Set[str] = set()
        self._first_class_fns: Set[str] = set()
        self._exported_fns: Set[str] = {
            finfo.name for finfo in tc.fns.values() if finfo.extern_abi == "C"
        }
        self._exported_reachable_fns: Set[str] = set()
        self._fns_needing_env: Set[str] = set()
        self._fn_param_views: Dict[Tuple[str, int], str] = {}  # (fn_name, param_idx) -> "ro" | "rw"
        self._fn_param_disjoint: Set[Tuple[str, int, int]] = set()
        self._closure_env_bytes: int = self._compute_closure_env_bytes()
        self._compute_program_call_flags()
        self._analyze_unboxed_fn_params()
        self._analyze_param_disjointness()
        self._nonstatic_rstack_fixed_tys: Set[FixedArrayTy] = self._collect_nonstatic_rstack_fixed_tys()
        self._guaranteed_typed_slice_params: Set[Tuple[str, int]] = self._compute_guaranteed_typed_slice_params()

    def _compute_closure_env_bytes(self) -> int:
        """Compute a compact upper bound on closure capture size (64B default, up to 512B)."""
        max_est = 64
        def _walk_e(e: Expr) -> None:
            nonlocal max_est
            if isinstance(e, ClosureExpr):
                free_v = self._collect_free_vars(e.body, {p.name for p in e.params})
                # Conservative 80 bytes per capture (covers ZcRtAnyArray/structs), or 512 if >5 captures
                if len(free_v) >= 6:
                    max_est = 512
                else:
                    est = max(64, ((len(free_v) * 96 + 15) // 16) * 16)
                    if est > max_est:
                        max_est = min(512, est)
                _walk_e(e.body)
            elif isinstance(e, Block):
                for st in e.stmts:
                    _walk_s(st)
                if e.tail_expr is not None:
                    _walk_e(e.tail_expr)
            elif isinstance(e, IfExpr):
                for ci in e.cond_inits:
                    _walk_e(ci.init)
                _walk_e(e.cond)
                _walk_e(e.then_block)
                if e.else_branch is not None:
                    _walk_e(e.else_branch)
            elif isinstance(e, MatchExpr):
                _walk_e(e.scrutinee)
                for arm in e.arms:
                    _walk_e(arm.body)
            elif isinstance(e, (RegionExpr, RawBlockExpr)):
                _walk_e(e.body)
            elif isinstance(e, CallExpr):
                _walk_e(e.callee)
                for a in e.args:
                    _walk_e(a)
            elif isinstance(e, ParallelExpr):
                _walk_e(e.shared)
                _walk_e(e.left)
                _walk_e(e.right)
            elif isinstance(e, ParReduceExpr):
                _walk_e(e.body)
            elif isinstance(e, (BinExpr, IndexExpr)):
                _walk_e(e.left if isinstance(e, BinExpr) else e.target)
                _walk_e(e.right if isinstance(e, BinExpr) else e.index)
            elif isinstance(e, ArrayFillExpr):
                for el in e.prefix:
                    _walk_e(el)
                for ent in e.entries:
                    _walk_e(ent.start)
                    if ent.end is not None:
                        _walk_e(ent.end)
                    _walk_e(ent.value)
                if e.fill is not None:
                    _walk_e(e.fill)
            elif isinstance(e, RangeExpr):
                _walk_e(e.start)
                _walk_e(e.end)
            elif isinstance(e, TernaryExpr):
                _walk_e(e.cond)
                _walk_e(e.then_expr)
                _walk_e(e.else_expr)
        def _walk_s(s: Stmt) -> None:
            if isinstance(s, LetStmt):
                if s.init is not None:
                    _walk_e(s.init)
            elif isinstance(s, AssignStmt):
                _walk_e(s.target)
                _walk_e(s.value)
            elif isinstance(s, (WhileStmt, ForStmt, ParForStmt)):
                _walk_e(s.body)
            elif isinstance(s, ReturnStmt) and s.value is not None:
                _walk_e(s.value)
            elif isinstance(s, BlockYieldStmt) and s.value is not None:
                _walk_e(s.value)
            elif isinstance(s, ExprStmt):
                _walk_e(s.expr)
        for item in self.prog.items:
            if isinstance(item, FnDef):
                _walk_e(item.body)
        return max_est

    def _param_is_const_ref(self, fn_name: str, p: Any) -> bool:
        """Pass large immutable StructTy (> 64B) by const pointer in internal ZC functions."""
        if p.by_ref or p.is_mut or p.mult == Mult.ONE:
            return False
        if fn_name in self._exported_fns or fn_name in self._first_class_fns or fn_name == "main":
            return False
        if not isinstance(p.ty, StructTy):
            return False
        if self._type_contains_vararray(p.ty):
            return False
        return c_size_estimate(p.ty, self.tc.enums, self.tc.structs) > 64

    def _fn_can_use_static_storage(self, fn_name: str) -> bool:
        return (
            not self.lib_mode
            and fn_name not in self._exported_reachable_fns
            and fn_name not in self._fns_in_parallel
            and fn_name not in self._recursive_fns
            and fn_name not in self._first_class_fns
        )

    def _can_use_static_storage(self) -> bool:
        if self._cur_fn is None:
            return False
        if not self._fn_can_use_static_storage(self._cur_fn.name):
            return False
        if self._parallel_depth == 0:
            return True
        # Top-level parallel branches (`zc_par_l_k` / `zc_par_r_k`) inside a non-recursive,
        # non-parallel-reachable function are distinct single-invocation C functions (race-free).
        return self._parallel_depth == 1

    def _compute_program_call_flags(self) -> None:
        """Compute transitive parallel-reachable, recursive, and first-class function sets."""
        call_graph: Dict[str, Set[str]] = {fn: set() for fn in self.tc.fns}
        direct_par_callees: Set[str] = set()
        first_class: Set[str] = set()

        def _walk_e(fn_name: str, e: Expr, in_par: bool) -> None:
            if isinstance(e, IdentExpr):
                if e.name in self.tc.fns and id(e) not in self.tc.ident_ctors:
                    first_class.add(e.name)
            elif isinstance(e, ParallelExpr):
                _walk_e(fn_name, e.shared, in_par)
                _walk_e(fn_name, e.left, True)
                _walk_e(fn_name, e.right, True)
            elif isinstance(e, ParReduceExpr):
                _walk_e(fn_name, e.start, in_par)
                _walk_e(fn_name, e.end, in_par)
                _walk_e(fn_name, e.body, True)
            elif isinstance(e, CallExpr):
                ct = self.tc.call_targets.get(id(e))
                if ct is not None and ct.kind == "fn":
                    call_graph[fn_name].add(ct.name)
                    if in_par:
                        direct_par_callees.add(ct.name)
                elif not isinstance(e.callee, IdentExpr):
                    _walk_e(fn_name, e.callee, in_par)
                for a in e.args:
                    _walk_e(fn_name, a, in_par)
            elif isinstance(e, Block):
                for st in e.stmts:
                    _walk_s(fn_name, st, in_par)
                if e.tail_expr is not None:
                    _walk_e(fn_name, e.tail_expr, in_par)
            elif isinstance(e, (RegionExpr, RawBlockExpr)):
                _walk_e(fn_name, e.body, in_par)
            elif isinstance(e, IfExpr):
                for ci in e.cond_inits:
                    _walk_e(fn_name, ci.init, in_par)
                _walk_e(fn_name, e.cond, in_par)
                _walk_e(fn_name, e.then_block, in_par)
                if e.else_branch is not None:
                    _walk_e(fn_name, e.else_branch, in_par)
            elif isinstance(e, ChainedCmpExpr):
                for opnd in e.operands:
                    _walk_e(fn_name, opnd, in_par)
            elif isinstance(e, TernaryExpr):
                _walk_e(fn_name, e.cond, in_par)
                _walk_e(fn_name, e.then_expr, in_par)
                _walk_e(fn_name, e.else_expr, in_par)
            elif isinstance(e, MatchExpr):
                _walk_e(fn_name, e.scrutinee, in_par)
                for arm in e.arms:
                    _walk_e(fn_name, arm.body, in_par)
            elif isinstance(e, ClosureExpr):
                _walk_e(fn_name, e.body, in_par)
            elif isinstance(e, (BinExpr, IndexExpr)):
                l = e.left if isinstance(e, BinExpr) else e.target
                r = e.right if isinstance(e, BinExpr) else e.index
                _walk_e(fn_name, l, in_par)
                _walk_e(fn_name, r, in_par)
            elif isinstance(e, SubSliceExpr):
                _walk_e(fn_name, e.target, in_par)
                _walk_e(fn_name, e.start, in_par)
                _walk_e(fn_name, e.end, in_par)
            elif isinstance(e, (UnaryExpr, FieldExpr, TupleIndexExpr, CastExpr)):
                sub = e.operand if isinstance(e, UnaryExpr) else (e.expr if isinstance(e, CastExpr) else e.target)
                _walk_e(fn_name, sub, in_par)
            elif isinstance(e, (TupleExpr, VarArrayLitExpr, ArrayLitExpr)):
                for el in e.elems:
                    _walk_e(fn_name, el, in_par)
            elif isinstance(e, VarArrayNewExpr):
                _walk_e(fn_name, e.cap, in_par)
            elif isinstance(e, ArrayRepeatExpr):
                _walk_e(fn_name, e.value, in_par)
            elif isinstance(e, ArrayFillExpr):
                for el in e.prefix:
                    _walk_e(fn_name, el, in_par)
                for ent in e.entries:
                    _walk_e(fn_name, ent.start, in_par)
                    if ent.end is not None:
                        _walk_e(fn_name, ent.end, in_par)
                    _walk_e(fn_name, ent.value, in_par)
                if e.fill is not None:
                    _walk_e(fn_name, e.fill, in_par)
            elif isinstance(e, RangeExpr):
                _walk_e(fn_name, e.start, in_par)
                _walk_e(fn_name, e.end, in_par)
            elif isinstance(e, ChanNewExpr):
                if e.producers is not None:
                    _walk_e(fn_name, e.producers, in_par)
                _walk_e(fn_name, e.cap, in_par)
            elif isinstance(e, StructLitExpr):
                for _, fe in e.fields:
                    _walk_e(fn_name, fe, in_par)
            elif isinstance(e, TryExpr):
                _walk_e(fn_name, e.expr, in_par)

        def _walk_s(fn_name: str, s: Stmt, in_par: bool) -> None:
            if isinstance(s, LetStmt):
                if s.init is not None:
                    _walk_e(fn_name, s.init, in_par)
            elif isinstance(s, AssignStmt):
                _walk_e(fn_name, s.target, in_par)
                _walk_e(fn_name, s.value, in_par)
            elif isinstance(s, WhileStmt):
                for ci in s.cond_inits:
                    _walk_e(fn_name, ci.init, in_par)
                _walk_e(fn_name, s.cond, in_par)
                _walk_e(fn_name, s.body, in_par)
            elif isinstance(s, ForStmt):
                _walk_e(fn_name, s.start, in_par)
                _walk_e(fn_name, s.end, in_par)
                _walk_e(fn_name, s.body, in_par)
            elif isinstance(s, ParForStmt):
                _walk_e(fn_name, s.start, in_par)
                _walk_e(fn_name, s.end, in_par)
                _walk_e(fn_name, s.body, True)
            elif isinstance(s, ReturnStmt) and s.value is not None:
                _walk_e(fn_name, s.value, in_par)
            elif isinstance(s, BlockYieldStmt) and s.value is not None:
                _walk_e(fn_name, s.value, in_par)
            elif isinstance(s, ExprStmt):
                _walk_e(fn_name, s.expr, in_par)

        for item in self.prog.items:
            if isinstance(item, FnDef):
                _walk_e(item.name, item.body, False)

        # Transitive closure for parallel-reachable functions
        par_set = set(direct_par_callees)
        stack = list(direct_par_callees)
        while stack:
            cur = stack.pop()
            for nxt in call_graph.get(cur, ()):
                if nxt not in par_set:
                    par_set.add(nxt)
                    stack.append(nxt)
        self._fns_in_parallel = par_set
        self._first_class_fns = first_class

        # Transitive closure for exported C-ABI reachable functions (must avoid non-TLS `static` buffers)
        exp_set = set(self._exported_fns)
        exp_stack = list(self._exported_fns)
        while exp_stack:
            cur = exp_stack.pop()
            for nxt in call_graph.get(cur, ()):
                if nxt not in exp_set:
                    exp_set.add(nxt)
                    exp_stack.append(nxt)
        self._exported_reachable_fns = exp_set

        # Cycle detection for recursive functions (direct or mutual)
        for fn_name in call_graph:
            visited: Set[str] = set()
            work = list(call_graph[fn_name])
            while work:
                cur = work.pop()
                if cur == fn_name:
                    self._recursive_fns.add(fn_name)
                    break
                if cur not in visited:
                    visited.add(cur)
                    work.extend(call_graph.get(cur, ()))

        # Pure leaf / env-free function analysis:
        # A function needs `ZcRtEnv *zc_env` iff it is `main`, first-class, allocates
        # in region/bipolar/pack/vm/fbip/chan/closure/parallel, calls a closure, or
        # transitively calls a function needing `zc_env`.
        needs_env: Set[str] = set(self._first_class_fns)
        if "main" in self.tc.fns:
            needs_env.add("main")

        def _expr_uses_env(e: Expr) -> bool:
            if isinstance(e, (RegionExpr, ParallelExpr, ClosureExpr, VarArrayNewExpr, VarArrayLitExpr, ChanNewExpr)):
                return True
            if isinstance(e, ArrayLitExpr) and isinstance(self.tc.type_of(e), VarArrayTy):
                return True
            if isinstance(e, IdentExpr):
                if e.name in self.tc.fns and id(e) not in self.tc.ident_ctors:
                    return True
                ctor = self.tc.ident_ctors.get(id(e))
                if ctor is not None and ctor.enum_name in self.fbip_enums:
                    return True
                return False
            if isinstance(e, PathExpr):
                if e.qualifier in self.fbip_enums:
                    return True
                return False
            if isinstance(e, CallExpr):
                ct = self.tc.call_targets.get(id(e))
                if ct is not None:
                    if ct.kind in ("closure", "local"):
                        return True
                    if ct.kind == "ctor" and ct.enum_name in self.fbip_enums:
                        return True
                elif not isinstance(e.callee, IdentExpr):
                    if _expr_uses_env(e.callee):
                        return True
                return any(_expr_uses_env(a) for a in e.args)
            if isinstance(e, MatchExpr):
                scrut_ty = self.tc.type_of(e.scrutinee)
                if isinstance(scrut_ty, EnumTy) and scrut_ty.name in self.fbip_enums:
                    return True
                return _expr_uses_env(e.scrutinee) or any(_expr_uses_env(a.body) for a in e.arms)
            if isinstance(e, Block):
                return any(_stmt_uses_env(s) for s in e.stmts) or (
                    e.tail_expr is not None and _expr_uses_env(e.tail_expr)
                )
            if isinstance(e, RawBlockExpr):
                return _expr_uses_env(e.body)
            if isinstance(e, ParReduceExpr):
                return _expr_uses_env(e.start) or _expr_uses_env(e.end) or _expr_uses_env(e.body)
            if isinstance(e, ChainedCmpExpr):
                return any(_expr_uses_env(opnd) for opnd in e.operands)
            if isinstance(e, TernaryExpr):
                return _expr_uses_env(e.cond) or _expr_uses_env(e.then_expr) or _expr_uses_env(e.else_expr)
            if isinstance(e, StructLitExpr):
                return any(_expr_uses_env(fe) for _, fe in e.fields)
            if isinstance(e, TryExpr):
                return _expr_uses_env(e.expr)
            if isinstance(e, IfExpr):
                return (
                    any(_expr_uses_env(ci.init) for ci in e.cond_inits)
                    or _expr_uses_env(e.cond)
                    or _expr_uses_env(e.then_block)
                    or (e.else_branch is not None and _expr_uses_env(e.else_branch))
                )
            if isinstance(e, (BinExpr, IndexExpr)):
                l = e.left if isinstance(e, BinExpr) else e.target
                r = e.right if isinstance(e, BinExpr) else e.index
                return _expr_uses_env(l) or _expr_uses_env(r)
            if isinstance(e, SubSliceExpr):
                return _expr_uses_env(e.target) or _expr_uses_env(e.start) or _expr_uses_env(e.end)
            if isinstance(e, (UnaryExpr, FieldExpr, TupleIndexExpr, CastExpr)):
                sub = e.operand if isinstance(e, UnaryExpr) else (e.expr if isinstance(e, CastExpr) else e.target)
                return _expr_uses_env(sub)
            if isinstance(e, (TupleExpr, ArrayLitExpr)):
                return any(_expr_uses_env(el) for el in e.elems)
            if isinstance(e, ArrayRepeatExpr):
                return _expr_uses_env(e.value)
            if isinstance(e, ArrayFillExpr):
                return (
                    any(_expr_uses_env(el) for el in e.prefix)
                    or any(
                        _expr_uses_env(ent.start)
                        or (ent.end is not None and _expr_uses_env(ent.end))
                        or _expr_uses_env(ent.value)
                        for ent in e.entries
                    )
                    or (e.fill is not None and _expr_uses_env(e.fill))
                )
            if isinstance(e, RangeExpr):
                return _expr_uses_env(e.start) or _expr_uses_env(e.end)
            return False

        def _stmt_uses_env(s: Stmt) -> bool:
            if isinstance(s, LetStmt):
                return s.init is not None and _expr_uses_env(s.init)
            if isinstance(s, AssignStmt):
                return _expr_uses_env(s.target) or _expr_uses_env(s.value)
            if isinstance(s, WhileStmt):
                return (
                    any(_expr_uses_env(ci.init) for ci in s.cond_inits)
                    or _expr_uses_env(s.cond)
                    or _expr_uses_env(s.body)
                )
            if isinstance(s, (ForStmt, ParForStmt)):
                return _expr_uses_env(s.start) or _expr_uses_env(s.end) or _expr_uses_env(s.body)
            if isinstance(s, ReturnStmt):
                return s.value is not None and _expr_uses_env(s.value)
            if isinstance(s, BlockYieldStmt):
                return s.value is not None and _expr_uses_env(s.value)
            if isinstance(s, ExprStmt):
                return _expr_uses_env(s.expr)
            return False

        for item in self.prog.items:
            if isinstance(item, FnDef):
                fn_qr = self.qr.functions.get(item.name)
                fn_sc = self.sc.functions.get(item.name)
                if fn_qr is not None and fn_sc is not None:
                    if self._fn_needs_local_region(item, fn_qr, fn_sc):
                        needs_env.add(item.name)
                    param_ast_ids = {id(p) for p in item.params}
                    param_var_ids = {
                        iv.var_id for iv in fn_qr.intervals if iv.ast_node_id in param_ast_ids
                    }
                    if any(
                        d.var_id not in param_var_ids
                        and d.storage_class
                        in (
                            StorageClass.BIPOLAR,
                            StorageClass.BIPOLAR_LANE,
                            StorageClass.PACKED_COMPACT,
                            StorageClass.VM_LANE,
                            StorageClass.FBIP_SLAB,
                            StorageClass.CLOSURE_ARENA,
                        )
                        for d in fn_sc.decisions.values()
                    ):
                        needs_env.add(item.name)
                if _expr_uses_env(item.body):
                    needs_env.add(item.name)

        changed = True
        while changed:
            changed = False
            for caller, callees in call_graph.items():
                if caller not in needs_env and any(c in needs_env for c in callees):
                    needs_env.add(caller)
                    changed = True

        self._fns_needing_env = needs_env

    def _collect_pat_var_names(self, pat: Pattern, out: Set[str]) -> None:
        if isinstance(pat, VarPat) and id(pat) not in self.tc.varpat_ctors:
            out.add(pat.name)
        elif isinstance(pat, TuplePat):
            for sp in pat.elems:
                self._collect_pat_var_names(sp, out)
        elif isinstance(pat, CtorPat):
            for sp in pat.args:
                self._collect_pat_var_names(sp, out)

    def _analyze_unboxed_fn_params(self) -> None:
        """Identify `shared` / `shared mut` `VarArray<T>` params eligible for unboxed contiguous views."""
        first_class_fns = self._first_class_fns
        # Collect direct calls with lexical kind of each argument:
        #   arg_kind is ("param", cpidx) | ("native_contig", 0) | ("other", 0)
        direct_calls: List[Tuple[str, str, List[Tuple[str, int]]]] = []

        def _bind_names(b: LetBind, out: Set[str]) -> None:
            if isinstance(b, IdentBind):
                out.add(b.name)
            elif isinstance(b, TupleBind):
                for sb in b.elems:
                    _bind_names(sb, out)

        def _scan_calls_e(
            caller: str,
            e: Expr,
            var_kinds: Dict[str, Tuple[str, int]],
            ast_to_dec: Dict[Tuple[int, str], VarStorageDecision],
        ) -> None:
            if isinstance(e, CallExpr):
                ct = self.tc.call_targets.get(id(e))
                if ct is not None and ct.kind == "fn":
                    akinds: List[Tuple[str, int]] = []
                    for a in e.args:
                        if isinstance(a, IdentExpr) and a.name in var_kinds:
                            akinds.append(var_kinds[a.name])
                        else:
                            akinds.append(("other", 0))
                    direct_calls.append((caller, ct.name, akinds))
                else:
                    _scan_calls_e(caller, e.callee, var_kinds, ast_to_dec)
                for a in e.args:
                    _scan_calls_e(caller, a, var_kinds, ast_to_dec)
            elif isinstance(e, Block):
                nk = dict(var_kinds)
                for st in e.stmts:
                    _scan_calls_s(caller, st, nk, ast_to_dec)
                if e.tail_expr is not None:
                    _scan_calls_e(caller, e.tail_expr, nk, ast_to_dec)
            elif isinstance(e, (RegionExpr, RawBlockExpr)):
                _scan_calls_e(caller, e.body, var_kinds, ast_to_dec)
            elif isinstance(e, IfExpr):
                nk = dict(var_kinds)
                for ci in e.cond_inits:
                    _scan_calls_e(caller, ci.init, nk, ast_to_dec)
                    nk[ci.name] = ("other", 0)
                _scan_calls_e(caller, e.cond, nk, ast_to_dec)
                _scan_calls_e(caller, e.then_block, nk, ast_to_dec)
                if e.else_branch is not None:
                    _scan_calls_e(caller, e.else_branch, nk, ast_to_dec)
            elif isinstance(e, ChainedCmpExpr):
                for opnd in e.operands:
                    _scan_calls_e(caller, opnd, var_kinds, ast_to_dec)
            elif isinstance(e, TernaryExpr):
                _scan_calls_e(caller, e.cond, var_kinds, ast_to_dec)
                _scan_calls_e(caller, e.then_expr, var_kinds, ast_to_dec)
                _scan_calls_e(caller, e.else_expr, var_kinds, ast_to_dec)
            elif isinstance(e, MatchExpr):
                _scan_calls_e(caller, e.scrutinee, var_kinds, ast_to_dec)
                for arm in e.arms:
                    nk = dict(var_kinds)
                    pnames: Set[str] = set()
                    self._collect_pat_var_names(arm.pattern, pnames)
                    for pn in pnames:
                        nk[pn] = ("other", 0)
                    _scan_calls_e(caller, arm.body, nk, ast_to_dec)
            elif isinstance(e, ParallelExpr):
                _scan_calls_e(caller, e.shared, var_kinds, ast_to_dec)
                _scan_calls_e(caller, e.left, var_kinds, ast_to_dec)
                _scan_calls_e(caller, e.right, var_kinds, ast_to_dec)
            elif isinstance(e, ParReduceExpr):
                _scan_calls_e(caller, e.start, var_kinds, ast_to_dec)
                _scan_calls_e(caller, e.end, var_kinds, ast_to_dec)
                nk = dict(var_kinds)
                nk[e.var] = ("other", 0)
                _scan_calls_e(caller, e.body, nk, ast_to_dec)
            elif isinstance(e, ClosureExpr):
                nk = dict(var_kinds)
                # Inside closures, captured VarArrays are lowered as ZcRtAnyArray and params are ZcRtAnyArray
                for k_name in list(nk.keys()):
                    nk[k_name] = ("other", 0)
                for cp in e.params:
                    nk[cp.name] = ("other", 0)
                _scan_calls_e(caller, e.body, nk, ast_to_dec)
            elif isinstance(e, (BinExpr, IndexExpr)):
                l = e.left if isinstance(e, BinExpr) else e.target
                r = e.right if isinstance(e, BinExpr) else e.index
                _scan_calls_e(caller, l, var_kinds, ast_to_dec)
                _scan_calls_e(caller, r, var_kinds, ast_to_dec)
            elif isinstance(e, SubSliceExpr):
                _scan_calls_e(caller, e.target, var_kinds, ast_to_dec)
                _scan_calls_e(caller, e.start, var_kinds, ast_to_dec)
                _scan_calls_e(caller, e.end, var_kinds, ast_to_dec)
            elif isinstance(e, (UnaryExpr, FieldExpr, TupleIndexExpr, CastExpr)):
                sub = e.operand if isinstance(e, UnaryExpr) else (e.expr if isinstance(e, CastExpr) else e.target)
                _scan_calls_e(caller, sub, var_kinds, ast_to_dec)
            elif isinstance(e, (TupleExpr, VarArrayLitExpr, ArrayLitExpr)):
                for el in e.elems:
                    _scan_calls_e(caller, el, var_kinds, ast_to_dec)
            elif isinstance(e, VarArrayNewExpr):
                _scan_calls_e(caller, e.cap, var_kinds, ast_to_dec)
            elif isinstance(e, ArrayRepeatExpr):
                _scan_calls_e(caller, e.value, var_kinds, ast_to_dec)
            elif isinstance(e, ArrayFillExpr):
                for el in e.prefix:
                    _scan_calls_e(caller, el, var_kinds, ast_to_dec)
                for ent in e.entries:
                    _scan_calls_e(caller, ent.start, var_kinds, ast_to_dec)
                    if ent.end is not None:
                        _scan_calls_e(caller, ent.end, var_kinds, ast_to_dec)
                    _scan_calls_e(caller, ent.value, var_kinds, ast_to_dec)
                if e.fill is not None:
                    _scan_calls_e(caller, e.fill, var_kinds, ast_to_dec)
            elif isinstance(e, RangeExpr):
                _scan_calls_e(caller, e.start, var_kinds, ast_to_dec)
                _scan_calls_e(caller, e.end, var_kinds, ast_to_dec)
            elif isinstance(e, ChanNewExpr):
                if e.producers is not None:
                    _scan_calls_e(caller, e.producers, var_kinds, ast_to_dec)
                _scan_calls_e(caller, e.cap, var_kinds, ast_to_dec)

        def _scan_calls_s(
            caller: str,
            s: Stmt,
            var_kinds: Dict[str, Tuple[str, int]],
            ast_to_dec: Dict[Tuple[int, str], VarStorageDecision],
        ) -> None:
            if isinstance(s, LetStmt):
                if s.init is not None:
                    _scan_calls_e(caller, s.init, var_kinds, ast_to_dec)
                if isinstance(s.bind, IdentBind):
                    init_ty = self.tc.bind_types.get(id(s.bind), self.tc.type_of(s.init) if s.init is not None else UNIT_TY)
                    if s.init is not None and isinstance(s.init, (VarArrayNewExpr, VarArrayLitExpr, ArrayLitExpr)) and isinstance(init_ty, VarArrayTy):
                        dec = ast_to_dec.get((id(s), s.bind.name))
                        sc_cls = dec.storage_class if dec is not None else StorageClass.LIFO
                        if sc_cls in (StorageClass.LIFO, StorageClass.BIPOLAR, StorageClass.BIPOLAR_LANE, StorageClass.VM_LANE):
                            var_kinds[s.bind.name] = ("native_contig", 0)
                        else:
                            var_kinds[s.bind.name] = ("other", 0)
                    else:
                        var_kinds[s.bind.name] = ("other", 0)
                else:
                    bnames: Set[str] = set()
                    _bind_names(s.bind, bnames)
                    for bn in bnames:
                        var_kinds[bn] = ("other", 0)
            elif isinstance(s, AssignStmt):
                _scan_calls_e(caller, s.target, var_kinds, ast_to_dec)
                _scan_calls_e(caller, s.value, var_kinds, ast_to_dec)
            elif isinstance(s, WhileStmt):
                nk = dict(var_kinds)
                for ci in s.cond_inits:
                    _scan_calls_e(caller, ci.init, nk, ast_to_dec)
                    nk[ci.name] = ("other", 0)
                _scan_calls_e(caller, s.cond, nk, ast_to_dec)
                _scan_calls_e(caller, s.body, nk, ast_to_dec)
            elif isinstance(s, (ForStmt, ParForStmt)):
                _scan_calls_e(caller, s.start, var_kinds, ast_to_dec)
                _scan_calls_e(caller, s.end, var_kinds, ast_to_dec)
                nk = dict(var_kinds)
                nk[s.var] = ("other", 0)
                _scan_calls_e(caller, s.body, nk, ast_to_dec)
            elif isinstance(s, ReturnStmt) and s.value is not None:
                _scan_calls_e(caller, s.value, var_kinds, ast_to_dec)
            elif isinstance(s, BlockYieldStmt) and s.value is not None:
                _scan_calls_e(caller, s.value, var_kinds, ast_to_dec)
            elif isinstance(s, ExprStmt):
                _scan_calls_e(caller, s.expr, var_kinds, ast_to_dec)

        for item in self.prog.items:
            if isinstance(item, FnDef):
                finfo = self.tc.fns[item.name]
                fn_qr = self.qr.functions.get(item.name)
                fn_sc = self.sc.functions.get(item.name)
                ast_to_dec: Dict[Tuple[int, str], VarStorageDecision] = {}
                if fn_qr is not None and fn_sc is not None:
                    by_vid = {d.var_id: d for d in fn_sc.decisions.values()}
                    for iv in fn_qr.intervals:
                        if iv.var_id in by_vid:
                            ast_to_dec[(iv.ast_node_id, iv.name)] = by_vid[iv.var_id]
                init_kinds: Dict[str, Tuple[str, int]] = {
                    p.name: ("param", pidx) for pidx, p in enumerate(finfo.params)
                }
                _scan_calls_e(item.name, item.body, init_kinds, ast_to_dec)

        # 2. Check each function's shared VarArray<T> params for view-only usage
        candidates: Dict[Tuple[str, int], str] = {}
        for item in self.prog.items:
            if not isinstance(item, FnDef) or item.name in first_class_fns:
                continue
            finfo = self.tc.fns[item.name]
            for pidx, p in enumerate(finfo.params):
                if isinstance(p.ty, VarArrayTy) and p.mult != Mult.ONE:
                    if self._param_is_view_only(item.body, p.name, p.is_mut):
                        candidates[(item.name, pidx)] = "rw" if p.is_mut else "ro"

        # 3. Fixed-point filter: ensure every call site passes a guaranteed contiguous native VarArray or compatible view
        changed = True
        while changed:
            changed = False
            for caller, callee, akinds in direct_calls:
                for pidx, (akind, cpidx) in enumerate(akinds):
                    key = (callee, pidx)
                    if key not in candidates:
                        continue
                    mode = candidates[key]
                    ok = False
                    if akind == "native_contig":
                        ok = True
                    elif akind == "param":
                        cmode = candidates.get((caller, cpidx))
                        if cmode == "rw" or (cmode == "ro" and mode == "ro"):
                            ok = True
                    if not ok:
                        del candidates[key]
                        changed = True

        self._fn_param_views = candidates

    @staticmethod
    def _is_ptr_like_param(p: Any) -> bool:
        return bool(p.by_ref or isinstance(p.ty, (FixedArrayTy, VarArrayTy, SliceTy)))

    @staticmethod
    def _can_use_typed_tbaa_ptr(elem_ty: Type) -> bool:
        """True iff `elem_ty` can safely be accessed via a typed `T * ZC_RESTRICT` pointer (TBAA + UBSan safe).

        Allowed for scalar primitives (`i8..i64`, `u8..u64`, `f32`, `f64`, `bool`);
        kept on `uint8_t *` + `memcpy` for packed structs, byte buffers, and complex aggregates.
        """
        return isinstance(elem_ty, PrimTy) and (
            is_int_type(elem_ty) or is_float_type(elem_ty) or elem_ty == BOOL_TY
        )

    @classmethod
    def _slice_has_typed_field(cls, elem_ty: Type) -> bool:
        """True iff `Slice<elem_ty>` carries a dual-representation `T *typed` TBAA view pointer."""
        return cls._can_use_typed_tbaa_ptr(elem_ty) and elem_ty != U8_TY

    def _fixed_array_param_uses_byte_ptr(self, fn_name: str, ty: FixedArrayTy) -> bool:
        """True iff a `FixedArrayTy` param must use `uint8_t *` (when backed by non-static `rstack` buffer)."""
        p_bytes = c_size_estimate(ty, self.tc.enums, self.tc.structs)
        if p_bytes < _NONSTATIC_RSTACK_THRESHOLD or ty.elem == U8_TY:
            return False
        if not self._can_use_typed_tbaa_ptr(ty.elem):
            return True
        if fn_name in self._exported_fns or fn_name in self._first_class_fns:
            return True
        # Check if any non-static (recursive/parallel/exported) function allocates a `>= 16 KiB` array of `ty`
        return ty in self._nonstatic_rstack_fixed_tys

    def _collect_nonstatic_rstack_fixed_tys(self) -> Set[FixedArrayTy]:
        out: Set[FixedArrayTy] = set()
        for item in self.prog.items:
            if not isinstance(item, FnDef):
                continue
            can_static = (
                item.name not in self._recursive_fns
                and item.name not in self._fns_in_parallel
                and item.name not in self._exported_fns
            )
            if can_static:
                continue
            # Any FixedArrayTy local >= 16 KiB in this function uses rstack uint8_t*
            fn_qr = self.qr.functions.get(item.name)
            if fn_qr is not None:
                for iv in fn_qr.intervals:
                    if isinstance(iv.ty, FixedArrayTy) and self._soa_struct_of(iv.ty) is None:
                        if c_size_estimate(iv.ty, self.tc.enums, self.tc.structs) >= _NONSTATIC_RSTACK_THRESHOLD:
                            out.add(iv.ty)
        return out

    def _compute_guaranteed_typed_slice_params(self) -> Set[Tuple[str, int]]:
        """Whole-program greatest-fixed-point: `(fn_name, pidx)` where `SliceTy` arg is
        100% statically guaranteed to carry a non-NULL `.typed` TBAA pointer at every call site."""
        candidates: Set[Tuple[str, int]] = set()
        call_sites: Dict[str, List[Tuple[str, CallExpr]]] = {}

        for item in self.prog.items:
            if not isinstance(item, FnDef):
                continue
            if item.name in self._exported_fns or item.name in self._first_class_fns:
                continue
            finfo = self.tc.fns.get(item.name)
            if finfo is None:
                continue
            for pidx, p in enumerate(finfo.params):
                if isinstance(p.ty, SliceTy) and self._slice_has_typed_field(p.ty.elem):
                    candidates.add((item.name, pidx))

        if not candidates:
            return set()

        def _scan_expr(caller: str, e: Optional[Expr]) -> None:
            if e is None:
                return
            if isinstance(e, CallExpr):
                ct = self.tc.call_targets.get(id(e))
                if ct is not None and ct.kind == "fn":
                    call_sites.setdefault(ct.name, []).append((caller, e))
                _scan_expr(caller, e.callee)
                for a in e.args:
                    _scan_expr(caller, a)
            elif isinstance(e, Block):
                for st in e.stmts:
                    _scan_stmt(caller, st)
                _scan_expr(caller, e.tail_expr)
            elif isinstance(e, (RegionExpr, RawBlockExpr)):
                _scan_expr(caller, e.body)
            elif isinstance(e, IfExpr):
                for ci in e.cond_inits:
                    _scan_expr(caller, ci.init)
                _scan_expr(caller, e.cond)
                _scan_expr(caller, e.then_block)
                _scan_expr(caller, e.else_branch)
            elif isinstance(e, TernaryExpr):
                _scan_expr(caller, e.cond)
                _scan_expr(caller, e.then_expr)
                _scan_expr(caller, e.else_expr)
            elif isinstance(e, MatchExpr):
                _scan_expr(caller, e.scrutinee)
                for arm in e.arms:
                    _scan_expr(caller, arm.body)
            elif isinstance(e, ParallelExpr):
                _scan_expr(caller, e.shared)
                _scan_expr(caller, e.left)
                _scan_expr(caller, e.right)
            elif isinstance(e, ParReduceExpr):
                _scan_expr(caller, e.start)
                _scan_expr(caller, e.end)
                _scan_expr(caller, e.body)
            elif isinstance(e, ClosureExpr):
                _scan_expr(caller, e.body)
            elif isinstance(e, BinExpr):
                _scan_expr(caller, e.left)
                _scan_expr(caller, e.right)
            elif isinstance(e, ChainedCmpExpr):
                for opnd in e.operands:
                    _scan_expr(caller, opnd)
            elif isinstance(e, UnaryExpr):
                _scan_expr(caller, e.operand)
            elif isinstance(e, CastExpr):
                _scan_expr(caller, e.expr)
            elif isinstance(e, IndexExpr):
                _scan_expr(caller, e.target)
                _scan_expr(caller, e.index)
            elif isinstance(e, SubSliceExpr):
                _scan_expr(caller, e.target)
                _scan_expr(caller, e.start)
                _scan_expr(caller, e.end)
            elif isinstance(e, (FieldExpr, TupleIndexExpr)):
                _scan_expr(caller, e.target)
            elif isinstance(e, (TupleExpr, ArrayLitExpr, VarArrayLitExpr)):
                for el in e.elems:
                    _scan_expr(caller, el)
            elif isinstance(e, StructLitExpr):
                for _, fe in e.fields:
                    _scan_expr(caller, fe)
            elif isinstance(e, TryExpr):
                _scan_expr(caller, e.expr)

        def _scan_stmt(caller: str, st: Stmt) -> None:
            if isinstance(st, LetStmt):
                _scan_expr(caller, st.init)
            elif isinstance(st, AssignStmt):
                _scan_expr(caller, st.target)
                _scan_expr(caller, st.value)
            elif isinstance(st, ReturnStmt):
                _scan_expr(caller, st.value)
            elif isinstance(st, BlockYieldStmt):
                _scan_expr(caller, st.value)
            elif isinstance(st, ExprStmt):
                _scan_expr(caller, st.expr)
            elif isinstance(st, WhileStmt):
                for ci in st.cond_inits:
                    _scan_expr(caller, ci.init)
                _scan_expr(caller, st.cond)
                _scan_expr(caller, st.body)
            elif isinstance(st, (ForStmt, ParForStmt)):
                _scan_expr(caller, st.start)
                _scan_expr(caller, st.end)
                _scan_expr(caller, st.body)

        for item in self.prog.items:
            if isinstance(item, FnDef):
                _scan_expr(item.name, item.body)

        # Require at least one call site
        candidates = {k for k in candidates if call_sites.get(k[0])}

        def _arg_is_guaranteed_typed(caller: str, arg: Expr, cur_ok: Set[Tuple[str, int]]) -> bool:
            aty = self.tc.type_of(arg)
            if isinstance(aty, FixedArrayTy):
                if not self._slice_has_typed_field(aty.elem):
                    return False
                if aty in self._nonstatic_rstack_fixed_tys:
                    return False
                if self._fixed_array_param_uses_byte_ptr(caller, aty):
                    return False
                return True
            if isinstance(arg, SubSliceExpr):
                return _arg_is_guaranteed_typed(caller, arg.target, cur_ok)
            if isinstance(arg, IdentExpr) and isinstance(aty, SliceTy):
                cinfo = self.tc.fns.get(caller)
                if cinfo is not None:
                    for cp_idx, cp in enumerate(cinfo.params):
                        if cp.name == arg.name:
                            return (caller, cp_idx) in cur_ok
            return False

        changed = True
        while changed:
            changed = False
            to_drop: Set[Tuple[str, int]] = set()
            for fn_name, pidx in candidates:
                for caller, call in call_sites.get(fn_name, ()):
                    if pidx >= len(call.args) or not _arg_is_guaranteed_typed(caller, call.args[pidx], candidates):
                        to_drop.add((fn_name, pidx))
                        break
            if to_drop:
                candidates -= to_drop
                changed = True

        return candidates

    @staticmethod
    def _sub_range_bound_le(
        b1: Optional[Tuple[Optional[str], int]],
        b2: Optional[Tuple[Optional[str], int]],
    ) -> bool:
        """Return True iff symbolic bound `b1 <= b2` (`(var_or_None, const_off)`)."""
        if b1 is None or b2 is None:
            return False
        if b1[0] is None and b2[0] is None:
            return b1[1] <= b2[1]
        if b1[0] is not None and b1[0] == b2[0]:
            return b1[1] <= b2[1]
        return False

    @classmethod
    def _disjoint_paths(cls, p1: Tuple[Any, ...], p2: Tuple[Any, ...]) -> bool:
        """Return True iff two selector paths on the same root are provably disjoint."""
        for s1, s2 in zip(p1, p2):
            if s1 == s2:
                continue
            if s1[0] == "idyn" or s2[0] == "idyn":
                return False
            if s1[0] == "sub" and s2[0] == "sub":
                # ("sub", lo_desc, hi_desc): disjoint iff hi1 <= lo2 or hi2 <= lo1
                if cls._sub_range_bound_le(s1[2], s2[1]) or cls._sub_range_bound_le(s2[2], s1[1]):
                    return True
                return False
            if s1[0] == "sub" or s2[0] == "sub":
                return False
            return True
        return False

    def _analyze_param_disjointness(self) -> None:
        """Whole-program fixed-point proof of non-aliasing pointer/array parameter pairs `(fn, i, j)` (`i < j`)."""
        direct_calls: List[Tuple[str, str, Tuple[Tuple[str, int, Tuple[Any, ...]], ...]]] = []

        def _bind_names(b: LetBind, out: Set[str]) -> None:
            if isinstance(b, IdentBind):
                out.add(b.name)
            elif isinstance(b, TupleBind):
                for sb in b.elems:
                    _bind_names(sb, out)

        def _extract_sub_bound(e: Expr) -> Optional[Tuple[Optional[str], int]]:
            if isinstance(e, LitExpr) and e.kind in ("int", "byte") and isinstance(e.value, int):
                return (None, int(e.value))
            if isinstance(e, IdentExpr):
                cinfo = self.tc.consts.get(e.name)
                if cinfo is not None and cinfo.const_int is not None:
                    return (None, int(cinfo.const_int))
                return (e.name, 0)
            if isinstance(e, CastExpr):
                return _extract_sub_bound(e.expr)
            if isinstance(e, UnaryExpr) and e.op == "-":
                sub = _extract_sub_bound(e.operand)
                if sub is not None and sub[0] is None:
                    return (None, -sub[1])
                return None
            if isinstance(e, BinExpr) and e.op in ("+", "-", "+%", "-%"):
                lb = _extract_sub_bound(e.left)
                rb = _extract_sub_bound(e.right)
                if lb is None or rb is None:
                    return None
                sgn = 1 if e.op in ("+", "+%") else -1
                if lb[0] is None and rb[0] is None:
                    return (None, lb[1] + sgn * rb[1])
                if lb[0] is None and sgn == 1:
                    return (rb[0], lb[1] + rb[1])
                if rb[0] is None:
                    return (lb[0], lb[1] + sgn * rb[1])
            return None

        def _invalidate_sub_deps(
            var_name: str,
            env_map: Dict[str, Tuple[str, int, Tuple[Any, ...]]],
        ) -> None:
            for k, (bk, bid, bp) in list(env_map.items()):
                if any(
                    step[0] == "sub"
                    and (
                        (step[1] is not None and step[1][0] == var_name)
                        or (step[2] is not None and step[2][0] == var_name)
                    )
                    for step in bp
                ):
                    new_bp = tuple(step for step in bp if step[0] != "sub")
                    env_map[k] = (bk, bid, new_bp)

        def _classify_arg(
            a: Expr,
            env_map: Dict[str, Tuple[str, int, Tuple[Any, ...]]],
            arg_pos: int,
        ) -> Tuple[str, int, Tuple[Any, ...]]:
            if isinstance(a, UnaryExpr) and a.op == "&":
                return _classify_arg(a.operand, env_map, arg_pos)
            if isinstance(a, (ArrayRepeatExpr, ArrayLitExpr, ArrayFillExpr, VarArrayNewExpr, VarArrayLitExpr, BytesLitExpr)):
                return ("lit", arg_pos, ())
            if isinstance(a, SubSliceExpr):
                bk, bid, bp = _classify_arg(a.target, env_map, arg_pos)
                if bk in ("local_alloc", "param"):
                    lo_b = _extract_sub_bound(a.start)
                    hi_b = _extract_sub_bound(a.end)
                    if hi_b is not None and a.inclusive:
                        hi_b = (hi_b[0], hi_b[1] + 1)
                    if lo_b is not None or hi_b is not None:
                        return (bk, bid, bp + (("sub", lo_b, hi_b),))
                return (bk, bid, bp)
            if isinstance(a, CallExpr):
                ct = self.tc.call_targets.get(id(a))
                if ct is not None and ct.kind == "builtin" and ct.name in ("slice", "mut_slice") and a.args:
                    bk, bid, bp = _classify_arg(a.args[0], env_map, arg_pos)
                    if bk in ("local_alloc", "param") and len(a.args) == 3:
                        lo_b = _extract_sub_bound(a.args[1])
                        len_b = _extract_sub_bound(a.args[2])
                        hi_b: Optional[Tuple[Optional[str], int]] = None
                        if lo_b is not None and len_b is not None:
                            if lo_b[0] is None and len_b[0] is None:
                                hi_b = (None, lo_b[1] + len_b[1])
                            elif lo_b[0] is None:
                                hi_b = (len_b[0], lo_b[1] + len_b[1])
                            elif len_b[0] is None:
                                hi_b = (lo_b[0], lo_b[1] + len_b[1])
                        if lo_b is not None or hi_b is not None:
                            return (bk, bid, bp + (("sub", lo_b, hi_b),))
                    return (bk, bid, bp)
            if isinstance(a, IdentExpr) and a.name in env_map:
                return env_map[a.name]
            if isinstance(a, FieldExpr):
                fty = self.tc.expr_types.get(id(a))
                if isinstance(fty, (SliceTy, PtrTy)):
                    return ("unknown", 0, ())
                bk, bid, bp = _classify_arg(a.target, env_map, arg_pos)
                if bk in ("local_alloc", "param"):
                    return (bk, bid, bp + (("f", a.field),))
                return ("unknown", 0, ())
            if isinstance(a, TupleIndexExpr):
                fty = self.tc.expr_types.get(id(a))
                if isinstance(fty, (SliceTy, PtrTy)):
                    return ("unknown", 0, ())
                bk, bid, bp = _classify_arg(a.target, env_map, arg_pos)
                if bk in ("local_alloc", "param"):
                    return (bk, bid, bp + (("t", a.index),))
                return ("unknown", 0, ())
            if isinstance(a, IndexExpr):
                fty = self.tc.expr_types.get(id(a))
                if isinstance(fty, (SliceTy, PtrTy)):
                    return ("unknown", 0, ())
                bk, bid, bp = _classify_arg(a.target, env_map, arg_pos)
                if bk in ("local_alloc", "param"):
                    if isinstance(a.index, LitExpr) and a.index.kind in ("int", "byte"):
                        return (bk, bid, bp + (("ic", a.index.value),))
                    return (bk, bid, bp + (("idyn", None),))
                return ("unknown", 0, ())
            return ("unknown", 0, ())

        def _collect_assigned_outer(node: object, shadowed: Set[str], out: Set[str]) -> None:
            if isinstance(node, Block):
                ns = set(shadowed)
                for st in node.stmts:
                    _collect_assigned_outer(st, ns, out)
                if node.tail_expr is not None:
                    _collect_assigned_outer(node.tail_expr, ns, out)
            elif isinstance(node, LetStmt):
                if node.init is not None:
                    _collect_assigned_outer(node.init, shadowed, out)
                _bind_names(node.bind, shadowed)
            elif isinstance(node, AssignStmt):
                if isinstance(node.target, IdentExpr) and node.target.name not in shadowed:
                    out.add(node.target.name)
                else:
                    _collect_assigned_outer(node.target, shadowed, out)
                _collect_assigned_outer(node.value, shadowed, out)
            elif isinstance(node, WhileStmt):
                ns_w = set(shadowed)
                for ci in node.cond_inits:
                    _collect_assigned_outer(ci.init, ns_w, out)
                    if ci.is_decl:
                        ns_w.add(ci.name)
                    elif ci.name not in ns_w:
                        out.add(ci.name)
                _collect_assigned_outer(node.cond, ns_w, out)
                _collect_assigned_outer(node.body, ns_w, out)
            elif isinstance(node, (ForStmt, ParForStmt, ParReduceExpr)):
                _collect_assigned_outer(node.start, shadowed, out)
                _collect_assigned_outer(node.end, shadowed, out)
                ns = set(shadowed)
                ns.add(node.var)
                _collect_assigned_outer(node.body, ns, out)
            elif isinstance(node, ReturnStmt) and node.value is not None:
                _collect_assigned_outer(node.value, shadowed, out)
            elif isinstance(node, BlockYieldStmt) and node.value is not None:
                _collect_assigned_outer(node.value, shadowed, out)
            elif isinstance(node, ExprStmt):
                _collect_assigned_outer(node.expr, shadowed, out)
            elif isinstance(node, (RegionExpr, RawBlockExpr)):
                _collect_assigned_outer(node.body, shadowed, out)
            elif isinstance(node, IfExpr):
                ns_i = set(shadowed)
                for ci in node.cond_inits:
                    _collect_assigned_outer(ci.init, ns_i, out)
                    if ci.is_decl:
                        ns_i.add(ci.name)
                    elif ci.name not in ns_i:
                        out.add(ci.name)
                _collect_assigned_outer(node.cond, ns_i, out)
                _collect_assigned_outer(node.then_block, ns_i, out)
                if node.else_branch is not None:
                    _collect_assigned_outer(node.else_branch, ns_i, out)
            elif isinstance(node, ChainedCmpExpr):
                for opnd in node.operands:
                    _collect_assigned_outer(opnd, shadowed, out)
            elif isinstance(node, TernaryExpr):
                _collect_assigned_outer(node.cond, shadowed, out)
                _collect_assigned_outer(node.then_expr, shadowed, out)
                _collect_assigned_outer(node.else_expr, shadowed, out)
            elif isinstance(node, MatchExpr):
                _collect_assigned_outer(node.scrutinee, shadowed, out)
                for arm in node.arms:
                    ns = set(shadowed)
                    self._collect_pat_var_names(arm.pattern, ns)
                    _collect_assigned_outer(arm.body, ns, out)
            elif isinstance(node, ParallelExpr):
                _collect_assigned_outer(node.shared, shadowed, out)
                _collect_assigned_outer(node.left, shadowed, out)
                _collect_assigned_outer(node.right, shadowed, out)
            elif isinstance(node, CallExpr):
                _collect_assigned_outer(node.callee, shadowed, out)
                for a in node.args:
                    _collect_assigned_outer(a, shadowed, out)
            elif isinstance(node, (BinExpr, IndexExpr)):
                _collect_assigned_outer(node.left if isinstance(node, BinExpr) else node.target, shadowed, out)
                _collect_assigned_outer(node.right if isinstance(node, BinExpr) else node.index, shadowed, out)
            elif isinstance(node, SubSliceExpr):
                _collect_assigned_outer(node.target, shadowed, out)
                _collect_assigned_outer(node.start, shadowed, out)
                _collect_assigned_outer(node.end, shadowed, out)
            elif isinstance(node, (UnaryExpr, FieldExpr, TupleIndexExpr, CastExpr)):
                sub = node.operand if isinstance(node, UnaryExpr) else (node.expr if isinstance(node, CastExpr) else node.target)
                _collect_assigned_outer(sub, shadowed, out)
            elif isinstance(node, (TupleExpr, VarArrayLitExpr, ArrayLitExpr)):
                for el in node.elems:
                    _collect_assigned_outer(el, shadowed, out)
            elif isinstance(node, VarArrayNewExpr):
                _collect_assigned_outer(node.cap, shadowed, out)
            elif isinstance(node, ArrayRepeatExpr):
                _collect_assigned_outer(node.value, shadowed, out)
            elif isinstance(node, ArrayFillExpr):
                for el in node.prefix:
                    _collect_assigned_outer(el, shadowed, out)
                for ent in node.entries:
                    _collect_assigned_outer(ent.start, shadowed, out)
                    if ent.end is not None:
                        _collect_assigned_outer(ent.end, shadowed, out)
                    _collect_assigned_outer(ent.value, shadowed, out)
                if node.fill is not None:
                    _collect_assigned_outer(node.fill, shadowed, out)
            elif isinstance(node, RangeExpr):
                _collect_assigned_outer(node.start, shadowed, out)
                _collect_assigned_outer(node.end, shadowed, out)
            elif isinstance(node, ChanNewExpr):
                if node.producers is not None:
                    _collect_assigned_outer(node.producers, shadowed, out)
                _collect_assigned_outer(node.cap, shadowed, out)

        def _walk_e(caller: str, e: Expr, env_map: Dict[str, Tuple[str, int, Tuple[Any, ...]]]) -> None:
            if isinstance(e, CallExpr):
                ct = self.tc.call_targets.get(id(e))
                if ct is not None and ct.kind == "fn":
                    tags = tuple(_classify_arg(a, env_map, idx) for idx, a in enumerate(e.args))
                    direct_calls.append((caller, ct.name, tags))
                elif not isinstance(e.callee, IdentExpr):
                    _walk_e(caller, e.callee, env_map)
                for a in e.args:
                    _walk_e(caller, a, env_map)
                return
            if isinstance(e, Block):
                nm = dict(env_map)
                for st in e.stmts:
                    _walk_s(caller, st, nm)
                if e.tail_expr is not None:
                    _walk_e(caller, e.tail_expr, nm)
                muts: Set[str] = set()
                _collect_assigned_outer(e, set(), muts)
                for mn in muts:
                    if mn in env_map:
                        env_map[mn] = ("unknown", 0, ())
            elif isinstance(e, (RegionExpr, RawBlockExpr)):
                _walk_e(caller, e.body, env_map)
            elif isinstance(e, IfExpr):
                c_env = dict(env_map)
                for ci in e.cond_inits:
                    _walk_e(caller, ci.init, c_env)
                    c_env[ci.name] = ("unknown", 0, ())
                _walk_e(caller, e.cond, c_env)
                t_env = dict(c_env)
                _walk_e(caller, e.then_block, t_env)
                if e.else_branch is not None:
                    el_env = dict(c_env)
                    _walk_e(caller, e.else_branch, el_env)
                muts_if: Set[str] = set()
                _collect_assigned_outer(e, set(), muts_if)
                for mn in muts_if:
                    if mn in env_map:
                        env_map[mn] = ("unknown", 0, ())
            elif isinstance(e, ChainedCmpExpr):
                for opnd in e.operands:
                    _walk_e(caller, opnd, env_map)
            elif isinstance(e, TernaryExpr):
                _walk_e(caller, e.cond, env_map)
                _walk_e(caller, e.then_expr, env_map)
                _walk_e(caller, e.else_expr, env_map)
            elif isinstance(e, MatchExpr):
                _walk_e(caller, e.scrutinee, env_map)
                muts_m: Set[str] = set()
                for arm in e.arms:
                    pnames: Set[str] = set()
                    self._collect_pat_var_names(arm.pattern, pnames)
                    nm = dict(env_map)
                    for pn in pnames:
                        nm[pn] = ("unknown", 0, ())
                    _walk_e(caller, arm.body, nm)
                    _collect_assigned_outer(arm.body, set(pnames), muts_m)
                for mn in muts_m:
                    if mn in env_map:
                        env_map[mn] = ("unknown", 0, ())
            elif isinstance(e, ParallelExpr):
                _walk_e(caller, e.shared, env_map)
                _walk_e(caller, e.left, env_map)
                _walk_e(caller, e.right, env_map)
            elif isinstance(e, ParReduceExpr):
                _walk_e(caller, e.start, env_map)
                _walk_e(caller, e.end, env_map)
                nm = dict(env_map)
                nm[e.var] = ("unknown", 0, ())
                _walk_e(caller, e.body, nm)
            elif isinstance(e, ClosureExpr):
                nm = dict(env_map)
                for cp in e.params:
                    nm[cp.name] = ("unknown", 0, ())
                _walk_e(caller, e.body, nm)
            elif isinstance(e, (BinExpr, IndexExpr)):
                _walk_e(caller, e.left if isinstance(e, BinExpr) else e.target, env_map)
                _walk_e(caller, e.right if isinstance(e, BinExpr) else e.index, env_map)
            elif isinstance(e, SubSliceExpr):
                _walk_e(caller, e.target, env_map)
                _walk_e(caller, e.start, env_map)
                _walk_e(caller, e.end, env_map)
            elif isinstance(e, (UnaryExpr, FieldExpr, TupleIndexExpr, CastExpr)):
                sub = e.operand if isinstance(e, UnaryExpr) else (e.expr if isinstance(e, CastExpr) else e.target)
                _walk_e(caller, sub, env_map)
            elif isinstance(e, (TupleExpr, VarArrayLitExpr, ArrayLitExpr)):
                for el in e.elems:
                    _walk_e(caller, el, env_map)
            elif isinstance(e, VarArrayNewExpr):
                _walk_e(caller, e.cap, env_map)
            elif isinstance(e, ArrayRepeatExpr):
                _walk_e(caller, e.value, env_map)
            elif isinstance(e, ArrayFillExpr):
                for el in e.prefix:
                    _walk_e(caller, el, env_map)
                for ent in e.entries:
                    _walk_e(caller, ent.start, env_map)
                    if ent.end is not None:
                        _walk_e(caller, ent.end, env_map)
                    _walk_e(caller, ent.value, env_map)
                if e.fill is not None:
                    _walk_e(caller, e.fill, env_map)
            elif isinstance(e, RangeExpr):
                _walk_e(caller, e.start, env_map)
                _walk_e(caller, e.end, env_map)
            elif isinstance(e, ChanNewExpr):
                if e.producers is not None:
                    _walk_e(caller, e.producers, env_map)
                _walk_e(caller, e.cap, env_map)

        def _walk_s(caller: str, s: Stmt, env_map: Dict[str, Tuple[str, int, Tuple[Any, ...]]]) -> None:
            if isinstance(s, LetStmt):
                if s.init is not None:
                    _walk_e(caller, s.init, env_map)
                if isinstance(s.bind, IdentBind):
                    bty = self.tc.bind_types.get(id(s.bind), self.tc.type_of(s.init) if s.init is not None else UNIT_TY)
                    if s.init is not None and isinstance(s.init, (ArrayRepeatExpr, ArrayLitExpr, ArrayFillExpr, VarArrayNewExpr, VarArrayLitExpr)):
                        env_map[s.bind.name] = ("local_alloc", id(s), ())
                    elif isinstance(bty, (StructTy, FixedArrayTy, EnumTy, TupleTy)) or (is_scalar(bty) and not isinstance(bty, PtrTy)):
                        env_map[s.bind.name] = ("local_alloc", id(s), ())
                    elif isinstance(bty, SliceTy) and s.init is not None:
                        sl_tag = _classify_arg(s.init, env_map, 0)
                        env_map[s.bind.name] = ("local_alloc", id(s), ()) if sl_tag[0] == "lit" else sl_tag
                    else:
                        env_map[s.bind.name] = ("unknown", 0, ())
                else:
                    bnames: Set[str] = set()
                    _bind_names(s.bind, bnames)
                    for bn in bnames:
                        env_map[bn] = ("unknown", 0, ())
            elif isinstance(s, AssignStmt):
                _walk_e(caller, s.target, env_map)
                _walk_e(caller, s.value, env_map)
                if isinstance(s.target, IdentExpr):
                    _invalidate_sub_deps(s.target.name, env_map)
                    tgt_ty = self.tc.expr_types.get(id(s.target))
                    # Value-copied locals keep their distinct stack address on reassignment
                    if not (isinstance(tgt_ty, (StructTy, EnumTy, TupleTy)) or (tgt_ty is not None and is_scalar(tgt_ty) and not isinstance(tgt_ty, PtrTy))):
                        env_map[s.target.name] = ("unknown", 0, ())
            elif isinstance(s, WhileStmt):
                loop_muts: Set[str] = set()
                _collect_assigned_outer(s.cond, set(), loop_muts)
                _collect_assigned_outer(s.body, set(), loop_muts)
                for mn in loop_muts:
                    _invalidate_sub_deps(mn, env_map)
                    if mn in env_map:
                        env_map[mn] = ("unknown", 0, ())
                _walk_e(caller, s.cond, env_map)
                _walk_e(caller, s.body, env_map)
            elif isinstance(s, (ForStmt, ParForStmt)):
                _walk_e(caller, s.start, env_map)
                _walk_e(caller, s.end, env_map)
                loop_muts_f: Set[str] = set()
                _collect_assigned_outer(s.body, {s.var}, loop_muts_f)
                for mn in loop_muts_f:
                    _invalidate_sub_deps(mn, env_map)
                    if mn in env_map:
                        env_map[mn] = ("unknown", 0, ())
                nm = dict(env_map)
                nm[s.var] = ("unknown", 0, ())
                _walk_e(caller, s.body, nm)
            elif isinstance(s, ReturnStmt) and s.value is not None:
                _walk_e(caller, s.value, env_map)
            elif isinstance(s, BlockYieldStmt) and s.value is not None:
                _walk_e(caller, s.value, env_map)
            elif isinstance(s, ExprStmt):
                _walk_e(caller, s.expr, env_map)

        disjoint: Set[Tuple[str, int, int]] = set()
        all_fn_defs: List[FnDef] = []
        for item in self.prog.items:
            if isinstance(item, FnDef):
                all_fn_defs.append(item)
            elif isinstance(item, ImplBlock):
                for m in item.methods:
                    if m.name in self.tc.fns:
                        all_fn_defs.append(m)
        for item in all_fn_defs:
            finfo = self.tc.fns[item.name]
            init_env: Dict[str, Tuple[str, int, Tuple[Any, ...]]] = {
                p.name: ("param", pidx, ()) for pidx, p in enumerate(finfo.params)
            }
            _walk_e(item.name, item.body, init_env)
            has_raw_ptr_param = any(isinstance(p.ty, PtrTy) for p in finfo.params)
            if (
                item.name not in self._first_class_fns
                and item.name != "main"
                and item.name not in self._exported_fns
                and not has_raw_ptr_param
            ):
                for i in range(len(finfo.params)):
                    if not self._is_ptr_like_param(finfo.params[i]):
                        continue
                    for j in range(i + 1, len(finfo.params)):
                        if not self._is_ptr_like_param(finfo.params[j]):
                            continue
                        disjoint.add((item.name, i, j))

        changed = True
        while changed:
            changed = False
            for caller, callee, tags in direct_calls:
                n = len(tags)
                for i in range(n):
                    for j in range(i + 1, n):
                        key = (callee, i, j)
                        if key not in disjoint:
                            continue
                        ti, tj = tags[i], tags[j]
                        ok = False
                        if (ti[0] == "lit" or tj[0] == "lit") and ti[:2] != tj[:2]:
                            ok = True
                        elif ti[0] == "local_alloc" and tj[0] == "local_alloc":
                            ok = (ti[1] != tj[1]) or self._disjoint_paths(ti[2], tj[2])
                        elif (ti[0] == "local_alloc" and tj[0] == "param") or (ti[0] == "param" and tj[0] == "local_alloc"):
                            ok = True
                        elif ti[0] == "param" and tj[0] == "param":
                            if ti[1] == tj[1]:
                                ok = self._disjoint_paths(ti[2], tj[2])
                            else:
                                pa, pb = (ti[1], tj[1]) if ti[1] < tj[1] else (tj[1], ti[1])
                                if (caller, pa, pb) in disjoint:
                                    ok = True
                        if not ok:
                            disjoint.remove(key)
                            changed = True

        self._fn_param_disjoint = disjoint

    def _param_is_view_only(self, body: Block, pname: str, is_mut: bool) -> bool:
        """Return True iff `pname` is only indexed, read/written, or len()-queried in `body`."""
        ok = True

        def _expr_uses_free(e: Expr, bound: Set[str]) -> bool:
            if isinstance(e, IdentExpr):
                return e.name == pname and pname not in bound and id(e) not in self.tc.ident_ctors
            if isinstance(e, Block):
                nb = set(bound)
                for st in e.stmts:
                    if _stmt_uses_free(st, nb):
                        return True
                return e.tail_expr is not None and _expr_uses_free(e.tail_expr, nb)
            if isinstance(e, (RegionExpr, RawBlockExpr)):
                return _expr_uses_free(e.body, bound)
            if isinstance(e, IfExpr):
                nb_if = set(bound)
                for ci in e.cond_inits:
                    if _expr_uses_free(ci.init, nb_if):
                        return True
                    if ci.is_decl:
                        nb_if.add(ci.name)
                return (
                    _expr_uses_free(e.cond, nb_if)
                    or _expr_uses_free(e.then_block, nb_if)
                    or (e.else_branch is not None and _expr_uses_free(e.else_branch, nb_if))
                )
            if isinstance(e, ChainedCmpExpr):
                return any(_expr_uses_free(opnd, bound) for opnd in e.operands)
            if isinstance(e, TernaryExpr):
                return (
                    _expr_uses_free(e.cond, bound)
                    or _expr_uses_free(e.then_expr, bound)
                    or _expr_uses_free(e.else_expr, bound)
                )
            if isinstance(e, MatchExpr):
                if _expr_uses_free(e.scrutinee, bound):
                    return True
                for arm in e.arms:
                    nb = set(bound)
                    self._collect_pat_var_names(arm.pattern, nb)
                    if _expr_uses_free(arm.body, nb):
                        return True
                return False
            if isinstance(e, ParallelExpr):
                return (
                    _expr_uses_free(e.shared, bound)
                    or _expr_uses_free(e.left, bound)
                    or _expr_uses_free(e.right, bound)
                )
            if isinstance(e, ParReduceExpr):
                if _expr_uses_free(e.start, bound) or _expr_uses_free(e.end, bound):
                    return True
                nb = set(bound)
                nb.add(e.var)
                return _expr_uses_free(e.body, nb)
            if isinstance(e, ClosureExpr):
                nb = set(bound)
                for cp in e.params:
                    nb.add(cp.name)
                return _expr_uses_free(e.body, nb)
            if isinstance(e, CallExpr):
                ct = self.tc.call_targets.get(id(e))
                if ct is None or ct.kind not in ("fn", "extern", "builtin", "ctor", "struct_ctor", "option_some", "result_ok", "result_err", "flags_ctor"):
                    if _expr_uses_free(e.callee, bound):
                        return True
                return any(_expr_uses_free(a, bound) for a in e.args)
            if isinstance(e, StructLitExpr):
                return any(_expr_uses_free(fe, bound) for _, fe in e.fields)
            if isinstance(e, TryExpr):
                return _expr_uses_free(e.expr, bound)
            if isinstance(e, (BinExpr, IndexExpr)):
                l = e.left if isinstance(e, BinExpr) else e.target
                r = e.right if isinstance(e, BinExpr) else e.index
                return _expr_uses_free(l, bound) or _expr_uses_free(r, bound)
            if isinstance(e, SubSliceExpr):
                return (
                    _expr_uses_free(e.target, bound)
                    or _expr_uses_free(e.start, bound)
                    or _expr_uses_free(e.end, bound)
                )
            if isinstance(e, (UnaryExpr, FieldExpr, TupleIndexExpr, CastExpr)):
                sub = e.operand if isinstance(e, UnaryExpr) else (e.expr if isinstance(e, CastExpr) else e.target)
                return _expr_uses_free(sub, bound)
            if isinstance(e, (TupleExpr, VarArrayLitExpr, ArrayLitExpr)):
                return any(_expr_uses_free(el, bound) for el in e.elems)
            if isinstance(e, VarArrayNewExpr):
                return _expr_uses_free(e.cap, bound)
            if isinstance(e, ArrayRepeatExpr):
                return _expr_uses_free(e.value, bound)
            if isinstance(e, ArrayFillExpr):
                return (
                    any(_expr_uses_free(el, bound) for el in e.prefix)
                    or any(
                        _expr_uses_free(ent.start, bound)
                        or (ent.end is not None and _expr_uses_free(ent.end, bound))
                        or _expr_uses_free(ent.value, bound)
                        for ent in e.entries
                    )
                    or (e.fill is not None and _expr_uses_free(e.fill, bound))
                )
            if isinstance(e, RangeExpr):
                return _expr_uses_free(e.start, bound) or _expr_uses_free(e.end, bound)
            if isinstance(e, ChanNewExpr):
                return (e.producers is not None and _expr_uses_free(e.producers, bound)) or _expr_uses_free(e.cap, bound)
            return False

        def _stmt_uses_free(s: Stmt, bound: Set[str]) -> bool:
            if isinstance(s, LetStmt):
                if s.init is not None and _expr_uses_free(s.init, bound):
                    return True
                if isinstance(s.bind, IdentBind):
                    bound.add(s.bind.name)
                elif isinstance(s.bind, TupleBind):
                    def _add_tb(tb: LetBind) -> None:
                        if isinstance(tb, IdentBind):
                            bound.add(tb.name)
                        elif isinstance(tb, TupleBind):
                            for sb in tb.elems:
                                _add_tb(sb)
                    _add_tb(s.bind)
                return False
            if isinstance(s, AssignStmt):
                return _expr_uses_free(s.target, bound) or _expr_uses_free(s.value, bound)
            if isinstance(s, WhileStmt):
                return _expr_uses_free(s.cond, bound) or _expr_uses_free(s.body, bound)
            if isinstance(s, (ForStmt, ParForStmt)):
                if _expr_uses_free(s.start, bound) or _expr_uses_free(s.end, bound):
                    return True
                nb = set(bound)
                nb.add(s.var)
                return _expr_uses_free(s.body, nb)
            if isinstance(s, ReturnStmt):
                return s.value is not None and _expr_uses_free(s.value, bound)
            if isinstance(s, BlockYieldStmt):
                return s.value is not None and _expr_uses_free(s.value, bound)
            if isinstance(s, ExprStmt):
                return _expr_uses_free(s.expr, bound)
            return False

        def _walk_e(e: Expr, shadowed: bool) -> None:
            nonlocal ok
            if not ok or shadowed:
                return
            if isinstance(e, IdentExpr):
                if e.name == pname:
                    # Bare escape (return, let-copy, closure capture, fn arg, etc.)
                    ok = False
                return
            if isinstance(e, IndexExpr):
                if isinstance(e.target, IdentExpr) and e.target.name == pname:
                    _walk_e(e.index, shadowed)
                    return
                _walk_e(e.target, shadowed)
                _walk_e(e.index, shadowed)
                return
            if isinstance(e, SubSliceExpr):
                if isinstance(e.target, IdentExpr) and e.target.name == pname and (not e.is_mut or is_mut):
                    _walk_e(e.start, shadowed)
                    _walk_e(e.end, shadowed)
                    return
                _walk_e(e.target, shadowed)
                _walk_e(e.start, shadowed)
                _walk_e(e.end, shadowed)
                return
            if isinstance(e, CallExpr):
                ct = self.tc.call_targets.get(id(e))
                if ct is not None and ct.kind == "method" and ct.name == "len":
                    if isinstance(e.callee, FieldExpr) and isinstance(e.callee.target, IdentExpr) and e.callee.target.name == pname:
                        return
                if ct is not None and ct.kind == "builtin":
                    if ct.name == "len" and len(e.args) == 1 and isinstance(e.args[0], IdentExpr) and e.args[0].name == pname:
                        return
                    if ct.name in ("get", *_SIMD_LOAD_INFO.keys(), *_WIRE_READ_INFO.keys()) and len(e.args) == 2 and isinstance(e.args[0], IdentExpr) and e.args[0].name == pname:
                        _walk_e(e.args[1], shadowed)
                        return
                    if ct.name in ("set", *_SIMD_STORE_INFO.keys(), *_WIRE_WRITE_INFO.keys()) and is_mut and len(e.args) == 3 and isinstance(e.args[0], IdentExpr) and e.args[0].name == pname:
                        _walk_e(e.args[1], shadowed)
                        _walk_e(e.args[2], shadowed)
                        return
                    if ct.name == "as_bytes_ptr" and len(e.args) == 1 and isinstance(e.args[0], IdentExpr) and e.args[0].name == pname:
                        return
                    if ct.name == "as_mut_bytes_ptr" and is_mut and len(e.args) == 1 and isinstance(e.args[0], IdentExpr) and e.args[0].name == pname:
                        return
                    if ct.name == "slice" and len(e.args) == 3 and isinstance(e.args[0], IdentExpr) and e.args[0].name == pname:
                        _walk_e(e.args[1], shadowed)
                        _walk_e(e.args[2], shadowed)
                        return
                    if ct.name == "mut_slice" and is_mut and len(e.args) == 3 and isinstance(e.args[0], IdentExpr) and e.args[0].name == pname:
                        _walk_e(e.args[1], shadowed)
                        _walk_e(e.args[2], shadowed)
                        return
                if ct is not None and ct.kind == "fn":
                    callee_info = self.tc.fns.get(ct.name)
                    if callee_info is not None:
                        for a, p in zip(e.args, callee_info.params):
                            if isinstance(a, IdentExpr) and a.name == pname and isinstance(p.ty, SliceTy):
                                if not p.ty.is_mut or is_mut:
                                    continue
                            _walk_e(a, shadowed)
                        return
                if ct is None or ct.kind not in ("fn", "extern", "builtin", "ctor", "struct_ctor", "option_some", "result_ok", "result_err", "method", "flags_ctor"):
                    _walk_e(e.callee, shadowed)
                for a in e.args:
                    _walk_e(a, shadowed)
                return
            if isinstance(e, StructLitExpr):
                for _, fe in e.fields:
                    _walk_e(fe, shadowed)
                return
            if isinstance(e, TryExpr):
                _walk_e(e.expr, shadowed)
                return
            if isinstance(e, Block):
                sh = shadowed
                for st in e.stmts:
                    sh = _walk_s(st, sh)
                if e.tail_expr is not None:
                    _walk_e(e.tail_expr, sh)
                return
            if isinstance(e, (RegionExpr, RawBlockExpr)):
                _walk_e(e.body, shadowed)
            elif isinstance(e, IfExpr):
                sh_if = shadowed
                for ci in e.cond_inits:
                    _walk_e(ci.init, sh_if)
                    if ci.is_decl and ci.name == pname:
                        sh_if = True
                _walk_e(e.cond, sh_if)
                _walk_e(e.then_block, sh_if)
                if e.else_branch is not None:
                    _walk_e(e.else_branch, sh_if)
            elif isinstance(e, ChainedCmpExpr):
                for opnd in e.operands:
                    _walk_e(opnd, shadowed)
            elif isinstance(e, TernaryExpr):
                _walk_e(e.cond, shadowed)
                _walk_e(e.then_expr, shadowed)
                _walk_e(e.else_expr, shadowed)
            elif isinstance(e, MatchExpr):
                _walk_e(e.scrutinee, shadowed)
                for arm in e.arms:
                    pnames: Set[str] = set()
                    self._collect_pat_var_names(arm.pattern, pnames)
                    _walk_e(arm.body, shadowed or (pname in pnames))
            elif isinstance(e, (ParallelExpr, ParReduceExpr)):
                # Views cannot be captured by parallel branches (which expect native/any VarArray handles)
                if _expr_uses_free(e, set()):
                    ok = False
            elif isinstance(e, ClosureExpr):
                # Views cannot be captured into closure env structs
                if _expr_uses_free(e, set()):
                    ok = False
            elif isinstance(e, BinExpr):
                _walk_e(e.left, shadowed)
                _walk_e(e.right, shadowed)
            elif isinstance(e, FieldExpr) and e.field == "len" and isinstance(e.target, IdentExpr) and e.target.name == pname:
                return
            elif isinstance(e, (UnaryExpr, FieldExpr, TupleIndexExpr, CastExpr)):
                sub = e.operand if isinstance(e, UnaryExpr) else (e.expr if isinstance(e, CastExpr) else e.target)
                _walk_e(sub, shadowed)
            elif isinstance(e, (TupleExpr, VarArrayLitExpr, ArrayLitExpr)):
                for el in e.elems:
                    _walk_e(el, shadowed)
            elif isinstance(e, VarArrayNewExpr):
                _walk_e(e.cap, shadowed)
            elif isinstance(e, ArrayRepeatExpr):
                _walk_e(e.value, shadowed)
            elif isinstance(e, ArrayFillExpr):
                for el in e.prefix:
                    _walk_e(el, shadowed)
                for ent in e.entries:
                    _walk_e(ent.start, shadowed)
                    if ent.end is not None:
                        _walk_e(ent.end, shadowed)
                    _walk_e(ent.value, shadowed)
                if e.fill is not None:
                    _walk_e(e.fill, shadowed)
            elif isinstance(e, RangeExpr):
                _walk_e(e.start, shadowed)
                _walk_e(e.end, shadowed)
            elif isinstance(e, ChanNewExpr):
                if e.producers is not None:
                    _walk_e(e.producers, shadowed)
                _walk_e(e.cap, shadowed)

        def _bind_shadows(b: LetBind) -> bool:
            if isinstance(b, IdentBind):
                return b.name == pname
            if isinstance(b, TupleBind):
                return any(_bind_shadows(sb) for sb in b.elems)
            return False

        def _walk_s(s: Stmt, shadowed: bool) -> bool:
            nonlocal ok
            if not ok or shadowed:
                return shadowed
            if isinstance(s, LetStmt):
                if s.init is not None:
                    _walk_e(s.init, shadowed)
                return shadowed or _bind_shadows(s.bind)
            if isinstance(s, AssignStmt):
                if isinstance(s.target, IndexExpr) and isinstance(s.target.target, IdentExpr) and s.target.target.name == pname:
                    if not is_mut:
                        ok = False
                        return shadowed
                    _walk_e(s.target.index, shadowed)
                    _walk_e(s.value, shadowed)
                    return shadowed
                _walk_e(s.target, shadowed)
                _walk_e(s.value, shadowed)
            elif isinstance(s, WhileStmt):
                sh_w = shadowed
                for ci in s.cond_inits:
                    _walk_e(ci.init, sh_w)
                    if ci.is_decl and ci.name == pname:
                        sh_w = True
                _walk_e(s.cond, sh_w)
                _walk_e(s.body, sh_w)
            elif isinstance(s, ForStmt):
                _walk_e(s.start, shadowed)
                _walk_e(s.end, shadowed)
                _walk_e(s.body, shadowed or (s.var == pname))
            elif isinstance(s, ParForStmt):
                if _stmt_uses_free(s, set()):
                    ok = False
            elif isinstance(s, ReturnStmt) and s.value is not None:
                _walk_e(s.value, shadowed)
            elif isinstance(s, BlockYieldStmt) and s.value is not None:
                _walk_e(s.value, shadowed)
            elif isinstance(s, ExprStmt):
                _walk_e(s.expr, shadowed)
            return shadowed

        _walk_e(body, False)
        return ok

    def _detect_uses_parallel(self) -> bool:
        for fn_qr in self.qr.functions.values():
            if fn_qr.parallel_checks:
                return True
        return False

    def _compute_fbip_layouts(self) -> None:
        max_aux = 4
        for ename in sorted(self.fbip_enums):
            einfo = self.tc.enums[ename]
            vmap: Dict[str, Dict[str, Any]] = {}
            for v in einfo.variants:
                child_indices: List[int] = []
                scalar_indices: List[int] = []
                for idx, pt in enumerate(v.payload_types):
                    if isinstance(pt, EnumTy) and pt.name in self.fbip_enums:
                        child_indices.append(idx)
                    else:
                        scalar_indices.append(idx)
                needs_aux = len(scalar_indices) > 1 or len(child_indices) > 2
                aux_indices: List[int] = []
                if needs_aux:
                    aux_indices = child_indices[2:] + scalar_indices
                    self.uses_fbip_aux_tuples = True
                    if len(aux_indices) > max_aux:
                        max_aux = len(aux_indices)
                vmap[v.name] = {
                    "tag": v.tag,
                    "child_indices": child_indices,
                    "scalar_indices": scalar_indices,
                    "needs_aux": needs_aux,
                    "aux_indices": aux_indices,
                }
            self.fbip_variant_layouts[ename] = vmap
        self.max_fbip_aux_fields = max_aux

    # ------------------------------------------------------------------
    # Naming & Type Mapping
    # ------------------------------------------------------------------

    def _fresh_tmp(self, prefix: str = "t") -> str:
        self._tmp_id += 1
        return f"zc_{prefix}_{self._tmp_id}"

    def _fresh_c_var(self, zc_name: str) -> str:
        base = f"zv_{_mangle_ident(zc_name)}"
        cand = base
        idx = 2
        while cand in self._c_names_in_fn:
            cand = f"{base}_{idx}"
            idx += 1
        self._c_names_in_fn.add(cand)
        return cand

    def _lookup_var(self, name: str) -> Optional[_VarBinding]:
        for scope in reversed(self._scopes):
            if name in scope:
                return scope[name]
        return self._const_bindings.get(name)

    def _bind_var(self, vb: _VarBinding) -> None:
        self._scopes[-1][vb.zc_name] = vb

    def _push_scope(self) -> None:
        self._scopes.append({})
        self._cleanup_stack.append([])

    def _pop_scope(self, emit_cleanup: bool = True) -> None:
        cleanups = self._cleanup_stack.pop()
        self._scopes.pop()
        if emit_cleanup:
            self._emit_cleanup_list(cleanups)

    def _emit_line(self, line: str) -> None:
        self._stmts.append(("    " * self._indent) + line)

    def _emit_cleanup_list(self, cleanups: List[_ScopeCleanup]) -> None:
        for cl in reversed(cleanups):
            if cl.kind == "lifo":
                self._emit_line(f"if ({cl.c_expr}.cur.active) {{ zc_rt_lifo_seal(&{cl.c_expr}, NULL); }}")
            elif cl.kind == "aux_rstack":
                self._emit_line(f"zc_rt_aux_rstack_seal(&{cl.c_expr});")
            elif cl.kind in ("ring_cursor", "chan_cursor"):
                self._emit_line(
                    f"if ({cl.c_expr}.active) {{ ZcPackedSlice zc_sl_tmp = {{0}}; (void)zc_dps_seal(zc_env->rs, &{cl.c_expr}, &zc_sl_tmp); }}"
                )
            elif cl.kind == "bip":
                self._emit_line(f"if ({cl.c_expr}.live) {{ zc_rt_bip_free_side(&{cl.c_expr}); }}")
            elif cl.kind == "mb":
                self._emit_line(f"if ({cl.c_expr}.live) {{ zc_rt_mb_free(&{cl.c_expr}); }}")
            elif cl.kind == "pack":
                self._emit_line(f"zc_rt_pack_delete(&{cl.c_expr});")
            elif cl.kind == "vm":
                self._emit_line(f"zc_rt_vm_free(&{cl.c_expr});")
            elif cl.kind == "any_arr":
                self._emit_line(f"zc_rt_any_cleanup(&{cl.c_expr});")
            elif cl.kind == "opt_any_arr":
                self._emit_line(
                    f"if ({cl.c_expr}.is_some) {{ zc_rt_any_cleanup(&{cl.c_expr}.val); {cl.c_expr}.is_some = false; }}"
                )
            elif cl.kind == "res_ok_any_arr":
                self._emit_line(f"if ({cl.c_expr}.is_ok) {{ zc_rt_any_cleanup(&{cl.c_expr}.u.ok); }}")
            elif cl.kind == "res_err_any_arr":
                self._emit_line(f"if (!{cl.c_expr}.is_ok) {{ zc_rt_any_cleanup(&{cl.c_expr}.u.err); }}")
            elif cl.kind == "raw_stmt":
                self._emit_line(cl.c_expr)
            elif cl.kind == "region":
                self._emit_line(
                    f"zc_rt_assert(zc_rstack_pop(zc_env->rs, {cl.c_expr}) == ZC_RD_OK, \"region pop\");"
                )
                if cl.extra:
                    self._emit_line(f"zc_env->cur_region = {cl.extra};")

    def _emit_all_cleanups_to_fn_root(self) -> None:
        for frame in reversed(self._cleanup_stack):
            self._emit_cleanup_list(frame)

    def _emit_cleanups_down_to(self, target_depth: int) -> None:
        """Unwind active inner scopes/regions down to `target_depth` (used by `break`/`continue`)."""
        for idx in range(len(self._cleanup_stack) - 1, target_depth - 1, -1):
            self._emit_cleanup_list(self._cleanup_stack[idx])

    def _type_key(self, ty: Type) -> str:
        if isinstance(ty, PrimTy):
            return f"P_{ty.name}"
        if isinstance(ty, EnumTy):
            return f"E_{_mangle_ident(ty.name)}"
        if isinstance(ty, FlagsTy):
            return f"FL_{_mangle_ident(ty.name)}"
        if isinstance(ty, RangeTy):
            return f"{'RNGI' if ty.inclusive else 'RNG'}_{self._type_key(ty.elem)}"
        if isinstance(ty, StructTy):
            return f"S_{_mangle_ident(ty.name)}"
        if isinstance(ty, VarArrayTy):
            return f"VA_{self._type_key(ty.elem)}"
        if isinstance(ty, SliceTy):
            return f"{'SLRW' if ty.is_mut else 'SLRO'}_{self._type_key(ty.elem)}"
        if isinstance(ty, FixedArrayTy):
            return f"ARR_{self._type_key(ty.elem)}_{ty.size}"
        if isinstance(ty, ChanTy):
            return f"CH_{self._type_key(ty.elem)}"
        if isinstance(ty, OptionTy):
            return f"OPT_{self._type_key(ty.elem)}"
        if isinstance(ty, ResultTy):
            return f"RES_{self._type_key(ty.ok)}_{self._type_key(ty.err)}"
        if isinstance(ty, PtrTy):
            return f"{'PTRC' if ty.is_const else 'PTR'}_{self._type_key(ty.elem)}"
        if isinstance(ty, OpaqueTy):
            return f"OQ_{_mangle_ident(ty.name)}"
        if isinstance(ty, TupleTy):
            return "TUP_" + "_".join(self._type_key(e) for e in ty.elems)
        if isinstance(ty, FnTy):
            ps = "_".join(self._type_key(p) for p in ty.params) or "void"
            return f"FN_{ps}_R_{self._type_key(ty.return_type)}"
        return "UNK"

    def _c_val_type(self, ty: Type) -> str:
        """C11 value type (replaces `unit`/`void` with `uint8_t` for fields/vars)."""
        if is_unit_or_void(ty):
            return "uint8_t"
        return self._c_type(ty)

    def _c_type(self, ty: Type) -> str:
        if isinstance(ty, PrimTy):
            int_info = parse_int_prim_name(ty.name)
            if int_info is not None:
                signed, width = int_info
                nbytes = int_backing_bytes(width)
                prefix = "int" if signed else "uint"
                return f"{prefix}{nbytes * 8}_t"
            if ty.name == "f32":
                return "float"
            if ty.name == "f64":
                return "double"
            if ty.name == "u8x16":
                return "zc_u8x16"
            if ty.name == "i32x4":
                return "zc_i32x4"
            if ty.name == "u32x4":
                return "zc_u32x4"
            if ty.name == "f32x4":
                return "zc_f32x4"
            if ty.name == "u8x32":
                return "zc_u8x32"
            if ty.name == "i32x8":
                return "zc_i32x8"
            if ty.name == "u32x8":
                return "zc_u32x8"
            if ty.name == "f32x8":
                return "zc_f32x8"
            if ty.name == "bool":
                return "bool"
            if ty.name in ("unit", "void"):
                return "void"
            if ty.name == "cstr":
                return "const char *"
        if isinstance(ty, OpaqueTy):
            return f"ZcOpaque_{_mangle_ident(ty.name)}"
        if isinstance(ty, PtrTy):
            qual = "const " if ty.is_const else ""
            if is_unit_or_void(ty.elem):
                return f"{qual}void *"
            return f"{qual}{self._c_type(ty.elem)} *"
        if isinstance(ty, EnumTy):
            if ty.name in self.fbip_enums:
                return "uint32_t"
            return f"ZcEnum_{_mangle_ident(ty.name)}"
        if isinstance(ty, FlagsTy):
            return f"ZcFlags_{_mangle_ident(ty.name)}"
        if isinstance(ty, RowHandleTy):
            return "ZcRowHandle"
        if isinstance(ty, RowViewTy):
            return "ZcRowView"
        if isinstance(ty, TableRefTy):
            return "ZcStateTable *"
        if isinstance(ty, TableSnapshotTy):
            return "ZcTableSnapshot *"
        if isinstance(ty, TablePatchTy):
            return "ZcTablePatch *"
        if isinstance(ty, (ViewRefTy, PhaseRefTy, StateTransitionTy)):
            return "uint8_t"
        if isinstance(ty, RangeTy):
            key = self._type_key(ty)
            if key not in self._registered_type_keys:
                self._register_range_type(ty, key)
            return self._type_names[key]
        if isinstance(ty, StructTy):
            return f"ZcStruct_{_mangle_ident(ty.name)}"
        if isinstance(ty, VarArrayTy):
            return "ZcRtAnyArray"
        if isinstance(ty, SliceTy):
            return self._c_slice_type(ty.elem, ty.is_mut, is_restrict=False)
        if isinstance(ty, FixedArrayTy):
            key = self._type_key(ty)
            if key not in self._registered_type_keys:
                self._register_fixed_array_type(ty, key)
            return self._type_names[key]
        if isinstance(ty, TupleTy):
            key = self._type_key(ty)
            if key not in self._registered_type_keys:
                self._register_tuple_type(ty, key)
            return self._type_names[key]
        if isinstance(ty, OptionTy):
            key = self._type_key(ty)
            if key not in self._registered_type_keys:
                self._register_option_type(ty, key)
            return self._type_names[key]
        if isinstance(ty, ResultTy):
            key = self._type_key(ty)
            if key not in self._registered_type_keys:
                self._register_result_type(ty, key)
            return self._type_names[key]
        if isinstance(ty, FnTy):
            key = self._type_key(ty)
            if key not in self._registered_type_keys:
                self._register_fn_type(ty, key)
            return self._type_names[key]
        if isinstance(ty, ChanTy):
            key = self._type_key(ty)
            if key not in self._registered_type_keys:
                self._register_chan_type(ty, key)
            return self._type_names[key]
        return "int64_t"

    def _soa_struct_of(self, ty: Type) -> Optional[StructDefInfo]:
        """Return `StructDefInfo` iff `ty` is a `FixedArrayTy` of a `soa struct`."""
        if (
            isinstance(ty, FixedArrayTy)
            and isinstance(ty.elem, StructTy)
            and ty.elem.name in self.tc.structs
            and self.tc.structs[ty.elem.name].layout == "soa"
        ):
            return self.tc.structs[ty.elem.name]
        return None

    def _register_fixed_array_type(self, ty: FixedArrayTy, key: str) -> None:
        self._registered_type_keys.add(key)
        cname = f"Zc_{key}"
        self._type_names[key] = cname
        soa_sinfo = self._soa_struct_of(ty)
        if soa_sinfo is not None:
            field_lines: List[str] = []
            for f in soa_sinfo.fields:
                fc = self._c_val_type(f.ty)
                fm = _mangle_ident(f.name)
                fsz = max(1, c_size_estimate(f.ty, self.tc.enums, self.tc.structs))
                stride_bytes = soa_conflict_free_stride_bytes(ty.size * fsz, 128)
                stride_elems = max(ty.size, stride_bytes // fsz)
                field_lines.append(f"    _Alignas(128) {fc} {fm}[{stride_elems}u];")
            self._type_defs.append(
                f"typedef struct {{\n" + "\n".join(field_lines) + f"\n}} {cname};"
            )
            return
        elem_c = self._c_val_type(ty.elem)
        self._type_defs.append(
            f"typedef struct {{\n    {elem_c} data[{ty.size}u];\n}} {cname};"
        )

    def _param_is_all_disjoint(self, fn_name: str, pidx: int) -> bool:
        """Return True iff pointer/array param `pidx` of `fn_name` is statically disjoint from every other pointer/array param."""
        if fn_name in self._first_class_fns or fn_name == "main" or fn_name in self._exported_fns:
            return False
        finfo = self.tc.fns.get(fn_name)
        if finfo is None:
            return False
        if any(isinstance(qp.ty, PtrTy) for qp in finfo.params):
            return False
        p = finfo.params[pidx]
        if not self._is_ptr_like_param(p):
            return False
        other_ptr_count = 0
        for qidx, qp in enumerate(finfo.params):
            if qidx == pidx or not self._is_ptr_like_param(qp):
                continue
            other_ptr_count += 1
            pa, pb = (pidx, qidx) if pidx < qidx else (qidx, pidx)
            if (fn_name, pa, pb) not in self._fn_param_disjoint:
                return False
        # For `by_ref` (`mut` struct) parameters, require >= 2 pointer-like parameters
        if p.by_ref and other_ptr_count == 0:
            return False
        # Soundness: if this function accesses module const/table/raw state that could alias
        # a single slice parameter, never blindly emit ZC_RESTRICT on it!
        if other_ptr_count == 0 and (self.tc.consts or self.tc.tables):
            fnode = finfo.ast_node
            const_names = set(self.tc.consts.keys()) | set(self.tc.tables.keys())
            def _touches_global_or_raw(n: object) -> bool:
                if n is None:
                    return False
                if isinstance(n, RawBlockExpr):
                    return True
                if isinstance(n, IdentExpr):
                    return n.name in const_names
                if isinstance(n, Block):
                    return any(_touches_global_or_raw(s) for s in n.stmts) or _touches_global_or_raw(n.tail_expr)
                if isinstance(n, LetStmt):
                    return _touches_global_or_raw(n.init)
                if isinstance(n, AssignStmt):
                    return _touches_global_or_raw(n.target) or _touches_global_or_raw(n.value)
                if isinstance(n, ReturnStmt):
                    return _touches_global_or_raw(n.value)
                if isinstance(n, ExprStmt):
                    return _touches_global_or_raw(n.expr)
                if isinstance(n, BinExpr):
                    return _touches_global_or_raw(n.left) or _touches_global_or_raw(n.right)
                if isinstance(n, UnaryExpr):
                    return _touches_global_or_raw(n.operand)
                if isinstance(n, IndexExpr):
                    return _touches_global_or_raw(n.target) or _touches_global_or_raw(n.index)
                if isinstance(n, FieldExpr):
                    return _touches_global_or_raw(n.target)
                if isinstance(n, CallExpr):
                    return _touches_global_or_raw(n.callee) or any(_touches_global_or_raw(a) for a in n.args)
                if isinstance(n, IfExpr):
                    return _touches_global_or_raw(n.cond) or _touches_global_or_raw(n.then_block) or _touches_global_or_raw(n.else_branch)
                if isinstance(n, (WhileStmt, ForStmt, ParForStmt)):
                    return _touches_global_or_raw(n.body)
                return False
            if _touches_global_or_raw(fnode.body):
                return False
        return True

    def _c_slice_type(self, elem_ty: Type, is_mut: bool, *, is_restrict: bool = False) -> str:
        """Register and return unboxed dual-representation bounded slice typedef (`Zc_SLRO_*` / `Zc_SLRW_*`)."""
        prefix = ("SLRW_R_" if is_restrict else "SLRW_") if is_mut else ("SLRO_R_" if is_restrict else "SLRO_")
        key = prefix + self._type_key(elem_ty)
        if key not in self._registered_type_keys:
            self._registered_type_keys.add(key)
            cname = f"Zc_{key}"
            self._type_names[key] = cname
            restr = " ZC_RESTRICT " if is_restrict else " "
            has_typed = self._slice_has_typed_field(elem_ty)
            # Never mark both `.data` and `.typed` as `restrict` in the same struct (C11 6.7.3.1:
            # they alias the same backing buffer!). Loop hoisting adds `ZC_RESTRICT` on local `zc_hp_*`.
            ptr_c = (
                (f"uint8_t * data;" if has_typed else f"uint8_t *{restr}data;")
                if is_mut
                else (f"const uint8_t * data;" if has_typed else f"const uint8_t *{restr}data;")
            )
            if has_typed:
                elem_c = self._c_val_type(elem_ty)
                tptr_c = f"{elem_c} * typed;" if is_mut else f"const {elem_c} * typed;"
                self._type_defs.append(
                    f"typedef struct {{\n    {ptr_c}\n    {tptr_c}\n    uint32_t len;\n}} {cname};"
                )
            else:
                self._type_defs.append(
                    f"typedef struct {{\n    {ptr_c}\n    uint32_t len;\n}} {cname};"
                )
        return self._type_names[key]

    def _c_view_type(self, elem_ty: Type, mode: str, *, is_restrict: bool = False) -> str:
        """Register and return unboxed contiguous view typedef (`Zc_VWRO_*` / `Zc_VWRW_*`)."""
        prefix = ("VWRW_R_" if is_restrict else "VWRW_") if mode == "rw" else ("VWRO_R_" if is_restrict else "VWRO_")
        key = prefix + self._type_key(elem_ty)
        if key not in self._registered_type_keys:
            self._registered_type_keys.add(key)
            cname = f"Zc_{key}"
            self._type_names[key] = cname
            restr = " ZC_RESTRICT " if is_restrict else " "
            ptr_c = f"uint8_t *{restr}data;" if mode == "rw" else f"const uint8_t *{restr}data;"
            self._type_defs.append(
                f"typedef struct {{\n    {ptr_c}\n    uint32_t len;\n}} {cname};"
            )
        return self._type_names[key]

    def _enum_is_int_backed(self, ename: str) -> bool:
        einfo = self.tc.enums.get(ename)
        return einfo is not None and einfo.underlying_type is not None and ename not in self.fbip_enums

    def _register_range_type(self, ty: RangeTy, key: str) -> None:
        self._registered_type_keys.add(key)
        cname = f"Zc_{key}"
        self._type_names[key] = cname
        ec = self._c_val_type(ty.elem)
        self._type_defs.append(
            f"typedef struct {{\n    {ec} start;\n    {ec} end;\n}} {cname};"
        )

    def _register_tuple_type(self, ty: TupleTy, key: str) -> None:
        self._registered_type_keys.add(key)
        cname = f"Zc_{key}"
        self._type_names[key] = cname
        fields = [f"    {self._c_val_type(e)} f{i};" for i, e in enumerate(ty.elems)]
        self._type_defs.append(
            f"typedef struct {{\n" + "\n".join(fields) + f"\n}} {cname};"
        )

    def _register_option_type(self, ty: OptionTy, key: str) -> None:
        self._registered_type_keys.add(key)
        cname = f"Zc_{key}"
        self._type_names[key] = cname
        val_c = self._c_val_type(ty.elem)
        self._type_defs.append(
            f"typedef struct {{\n    bool is_some;\n    {val_c} val;\n}} {cname};"
        )

    def _register_result_type(self, ty: ResultTy, key: str) -> None:
        self._registered_type_keys.add(key)
        cname = f"Zc_{key}"
        self._type_names[key] = cname
        ok_c = self._c_val_type(ty.ok)
        err_c = self._c_val_type(ty.err)
        self._type_defs.append(
            f"typedef struct {{\n    bool is_ok;\n    union {{\n        {ok_c} ok;\n        {err_c} err;\n    }} u;\n}} {cname};"
        )

    def _register_fn_type(self, ty: FnTy, key: str) -> None:
        self._registered_type_keys.add(key)
        cname = f"Zc_{key}"
        self._type_names[key] = cname
        ret_c = self._c_type(ty.return_type)
        p_types = ["ZcRtEnv *", "const void *"] + [self._c_val_type(p) for p in ty.params]
        p_str = ", ".join(p_types)
        env_sz = self._closure_env_bytes
        self._type_defs.append(
            f"typedef struct {{\n"
            f"    {ret_c} (*call)({p_str});\n"
            f"    _Alignas(16) uint8_t env[{env_sz}];\n"
            f"}} {cname};"
        )

    def _register_chan_type(self, ty: ChanTy, key: str) -> None:
        self._registered_type_keys.add(key)
        cname = f"Zc_{key}"
        self._type_names[key] = cname
        self._type_defs.append(
            f"typedef struct {{\n"
            f"    bool is_mpsc;\n"
            f"    bool is_scalar;\n"
            f"    uint32_t elem_size;\n"
            f"    ZcSpscChan *spsc;\n"
            f"    ZcMpscWfChan *mpsc;\n"
            f"    ZcPingPongPool *pool;\n"
            f"}} {cname};"
        )

    # ------------------------------------------------------------------
    # Top-level Generation
    # ------------------------------------------------------------------

    def _ordered_struct_names(self) -> List[str]:
        """Return struct names in topological dependency order (field deps before enclosing struct)."""
        ordered: List[str] = []
        visited: Set[str] = set()

        def _visit_ty(ty: Type) -> None:
            if isinstance(ty, StructTy) and ty.name in self.tc.structs:
                _visit_struct(ty.name)
            elif isinstance(ty, FixedArrayTy):
                _visit_ty(ty.elem)
            elif isinstance(ty, TupleTy):
                for el in ty.elems:
                    _visit_ty(el)

        def _visit_struct(sname: str) -> None:
            if sname in visited:
                return
            visited.add(sname)
            for f in self.tc.structs[sname].fields:
                _visit_ty(f.ty)
            ordered.append(sname)

        for sname in self.tc.structs:
            _visit_struct(sname)
        return ordered

    def _intern_bytes_literal(self, data: bytes) -> str:
        """Intern a `b\"...\"` byte string literal into a file-scope `static const uint8_t[]`."""
        existing = self._bytes_literals.get(data)
        if existing is not None:
            return existing
        cname = f"__zc_bytes_{len(self._bytes_literals)}"
        self._bytes_literals[data] = cname
        if not data:
            self._bytes_defs.append(f"static const uint8_t {cname}[1] = {{ 0u }};")
        else:
            elems = ", ".join(f"{b}u" for b in data)
            self._bytes_defs.append(f"static const uint8_t {cname}[{len(data)}] = {{ {elems} }};")
        return cname

    def _const_scalar_lit_c(self, expr: Expr, expected_ty: Type) -> Optional[str]:
        """Return C11 constant initializer expression for a pure scalar literal, or None."""
        if isinstance(expr, LitExpr):
            if expr.kind in ("int", "byte") and isinstance(expr.value, int):
                return self._emit_int_lit_c(expr.value, expected_ty)
            if expr.kind == "bool":
                return "true" if expr.value else "false"
            if expr.kind == "float" and isinstance(expr.value, str):
                return f"{expr.value}f" if expected_ty == F32_TY else expr.value
            if expr.kind == "str" and isinstance(expr.value, str):
                return _c_string_literal(expr.value)
            return None
        if isinstance(expr, UnaryExpr) and expr.op == "-" and isinstance(expr.operand, LitExpr):
            if expr.operand.kind in ("int", "byte") and isinstance(expr.operand.value, int):
                return self._emit_int_lit_c(-expr.operand.value, expected_ty)
            if expr.operand.kind == "float" and isinstance(expr.operand.value, str):
                return f"(-{expr.operand.value}f)" if expected_ty == F32_TY else f"(-{expr.operand.value})"
        if isinstance(expr, IdentExpr) and expr.name in self.tc.consts:
            ci = self.tc.consts[expr.name]
            if ci.const_int is not None:
                return self._emit_int_lit_c(ci.const_int, expected_ty)
        fref = self.tc.flags_member_refs.get(id(expr))
        if fref is not None:
            fname, _, fval = fref
            finfo = self.tc.flags.get(fname)
            if finfo is not None:
                return f"((ZcFlags_{_mangle_ident(fname)}){self._emit_int_lit_c(fval, finfo.underlying)})"
        ic = self.tc.ident_ctors.get(id(expr))
        if ic is not None and not ic.is_option and self._enum_is_int_backed(ic.enum_name):
            return f"ZC_TAG_{_mangle_ident(ic.enum_name)}_{_mangle_ident(ic.ctor_name)}"
        return None

    def _const_fixed_array_init_c(self, init_expr: Expr, ty: FixedArrayTy) -> Optional[str]:
        """Return C11 static-const initializer `{ .data = { ... } }` if `init_expr` is purely constant."""
        if not (is_scalar(ty.elem) or isinstance(ty.elem, FixedArrayTy)):
            return None
        if isinstance(init_expr, BytesLitExpr) and ty.elem == U8_TY:
            if not init_expr.value:
                return "{ { 0 } }"
            return "{ .data = { " + ", ".join(f"{b}u" for b in init_expr.value) + " } }"
        if isinstance(init_expr, ArrayLitExpr):
            elems_c: List[str] = []
            for el in init_expr.elems:
                if isinstance(ty.elem, FixedArrayTy):
                    ec = self._const_fixed_array_init_c(el, ty.elem)
                else:
                    ec = self._const_scalar_lit_c(el, ty.elem)
                if ec is None:
                    return None
                elems_c.append(ec)
            if not elems_c:
                return "{ { 0 } }"
            return "{ .data = { " + ", ".join(elems_c) + " } }"
        if isinstance(init_expr, ArrayRepeatExpr):
            if is_scalar(ty.elem) and self._is_zero_lit_expr(init_expr.value):
                return "{ { 0 } }"
            if isinstance(ty.elem, FixedArrayTy):
                ec = self._const_fixed_array_init_c(init_expr.value, ty.elem)
            else:
                ec = self._const_scalar_lit_c(init_expr.value, ty.elem)
            if ec is not None and ty.size <= 256:
                return "{ .data = { " + ", ".join([ec] * ty.size) + " } }"
        if isinstance(init_expr, ArrayFillExpr):
            plan = self.tc.array_init_plans.get(id(init_expr))
            if plan is None:
                return None
            if (
                not plan.prefix
                and not plan.entries
                and plan.fill is not None
                and is_scalar(ty.elem)
                and self._is_zero_lit_expr(plan.fill)
            ):
                return "{ { 0 } }"
            if ty.size <= 256:
                def _const_el(e: Expr) -> Optional[str]:
                    if isinstance(ty.elem, FixedArrayTy):
                        return self._const_fixed_array_init_c(e, ty.elem)
                    return self._const_scalar_lit_c(e, ty.elem)
                if plan.fill is not None:
                    fc = _const_el(plan.fill)
                    if fc is None:
                        return None
                    arr = [fc] * ty.size
                else:
                    arr = ["0"] * ty.size
                for idx_e, el in enumerate(plan.prefix):
                    ec = _const_el(el)
                    if ec is None:
                        return None
                    arr[idx_e] = ec
                for ent in plan.entries:
                    ec = _const_el(ent.value)
                    if ec is None:
                        return None
                    for idx_r in range(ent.start, ent.end):
                        arr[idx_r] = ec
                if not arr:
                    return "{ { 0 } }"
                return "{ .data = { " + ", ".join(arr) + " } }"
        return None

    def _is_cimport_raw_array_field(self, expr: Expr) -> bool:
        if not isinstance(self.tc.type_of(expr), FixedArrayTy):
            return False
        if isinstance(expr, FieldExpr):
            rty = self.tc.type_of(expr.target)
            return (
                isinstance(rty, StructTy)
                and rty.name in self.tc.structs
                and self.tc.structs[rty.name].cimport_header is not None
            )
        if isinstance(expr, IndexExpr):
            return self._is_cimport_raw_array_field(expr.target)
        return False

    def generate(self) -> str:
        for finfo in self.tc.flags.values():
            self._emit_flags_def(finfo)
        for einfo in self.tc.enums.values():
            if einfo.underlying_type is not None:
                self._emit_enum_def(einfo)
        for sname in self._ordered_struct_names():
            self._emit_struct_def(self.tc.structs[sname])
        for einfo in self.tc.enums.values():
            if einfo.underlying_type is None:
                self._emit_enum_def(einfo)

        # Emit top-level `const` fixed arrays and byte slices as file-scope `static const` data (0 ns runtime init)
        for cname, cinfo in self.tc.consts.items():
            if isinstance(cinfo.ty, FixedArrayTy):
                init_c = self._const_fixed_array_init_c(cinfo.ast_node.init, cinfo.ty)
                if init_c is not None:
                    c_ty = self._c_val_type(cinfo.ty)
                    total_bytes = c_size_estimate(cinfo.ty, self.tc.enums, self.tc.structs)
                    align_prefix = "_Alignas(32) " if total_bytes >= 32 else ("_Alignas(16) " if total_bytes >= 16 else "")
                    c_var = f"zc_const_{_mangle_ident(cname)}"
                    self._const_defs.append(
                        f"static const ZC_MAYBE_UNUSED {align_prefix}{c_ty} {c_var} = {init_c};"
                    )
                    self._const_bindings[cname] = _VarBinding(
                        zc_name=cname,
                        c_name=c_var,
                        ty=cinfo.ty,
                        mult=Mult.MANY,
                        storage=None,
                        is_mut=False,
                        is_fixed_array_ptr=False,
                        is_fixed_array_const=True,
                        is_fixed_array_byte_ptr=False,
                    )
            elif isinstance(cinfo.ty, SliceTy) and isinstance(cinfo.ast_node.init, BytesLitExpr):
                bname = self._intern_bytes_literal(cinfo.ast_node.init.value)
                c_ty = self._c_type(cinfo.ty)
                typed_init = f", .typed = {bname}" if self._slice_has_typed_field(U8_TY) else ""
                c_var = f"zc_const_{_mangle_ident(cname)}"
                self._const_defs.append(
                    f"static const ZC_MAYBE_UNUSED {c_ty} {c_var} = {{ .data = {bname}{typed_init}, .len = {len(cinfo.ast_node.init.value)}u }};"
                )
                self._const_bindings[cname] = _VarBinding(
                    zc_name=cname,
                    c_name=c_var,
                    ty=cinfo.ty,
                    mult=Mult.MANY,
                    storage=None,
                    is_mut=False,
                    slice_c_type=c_ty,
                )

        extern_protos: List[str] = []
        for ext in self.tc.extern_fns.values():
            if ext.cimport_header is not None:
                continue
            ret_c = self._c_type(ext.return_type)
            if not ext.params:
                p_str = "void"
            else:
                p_str = ", ".join(
                    f"{self._c_type(p.ty)} zv_{_mangle_ident(p.name)}"
                    for p in ext.params
                )
            extern_protos.append(f"extern {ret_c} {ext.name}({p_str});")

        for item in self.prog.items:
            if isinstance(item, FnDef):
                self._emit_fn(item)

        if self.uses_zc20_tables or self.uses_zc20_dbsp or self.uses_zc20_phases:
            self._emit_zc20_definitions()

        lines: List[str] = [
            "/* Generated by zclang (Certified C11 Backend) */",
            "#if !defined(_WIN32)",
            "#  if defined(__APPLE__) && !defined(_DARWIN_C_SOURCE)",
            "#    define _DARWIN_C_SOURCE 1",
            "#  endif",
            "#  ifndef _DEFAULT_SOURCE",
            "#    define _DEFAULT_SOURCE",
            "#  endif",
            "#  ifndef _POSIX_C_SOURCE",
            "#    define _POSIX_C_SOURCE 200809L",
            "#  endif",
            "#endif",
            "#if defined(__GNUC__) || defined(__clang__)",
            "#  define ZC_MAYBE_UNUSED __attribute__((unused))",
            "#  define ZC_COLD_NOINLINE __attribute__((cold, noinline))",
            "#  define ZC_NOINLINE __attribute__((noinline))",
            "#elif defined(_MSC_VER)",
            "#  define ZC_MAYBE_UNUSED",
            "#  define ZC_COLD_NOINLINE __declspec(noinline)",
            "#  define ZC_NOINLINE __declspec(noinline)",
            "#else",
            "#  define ZC_MAYBE_UNUSED",
            "#  define ZC_COLD_NOINLINE",
            "#  define ZC_NOINLINE",
            "#endif",
            "#if defined(__STDC_VERSION__) && __STDC_VERSION__ >= 199901L && !defined(__cplusplus)",
            "#  define ZC_RESTRICT restrict",
            "#elif defined(__GNUC__) || defined(__clang__) || defined(_MSC_VER)",
            "#  define ZC_RESTRICT __restrict",
            "#else",
            "#  define ZC_RESTRICT",
            "#endif",
            "",
        ]
        if self.backend == "compcert":
            lines.append("#define ZC_BACKEND_COMPCERT 1")
        lines.extend(
            [
                "#if defined(ZC_BACKEND_COMPCERT)",
                "#  define ZC_ASSUME(cond) ((void)(cond))",
                "#elif defined(__clang__)",
                "#  define ZC_ASSUME(cond) __builtin_assume(cond)",
                "#elif defined(__GNUC__)",
                "#  define ZC_ASSUME(cond) do { if (!(cond)) __builtin_unreachable(); } while (0)",
                "#elif defined(_MSC_VER)",
                "#  define ZC_ASSUME(cond) __assume(cond)",
                "#else",
                "#  define ZC_ASSUME(cond) ((void)(cond))",
                "#endif",
            ]
        )
        if self.uses_packed_compact:
            lines.append("#define ZCLANG_USE_PACKED_COMPACT 1")
        if self.uses_vm_graph:
            lines.append("#define ZCLANG_USE_VM_GRAPH 1")
        lines.append('#include "zclang_rt.h"')
        if self.uses_dag_wire_validator:
            lines.append('#include "zcvid_zerocopy_validator_gen.h"')
        if self.uses_gpu_runtime:
            lines.append('#include "zcvid_gpu_runtime.h"')
        if self.uses_zc20_tables:
            lines.append('#include "zcvid_table_state.h"')
        if self.uses_zc20_dbsp:
            lines.append('#include "zcvid_dbsp.h"')
        for chdr in self.prog.cimport_headers:
            lines.append(f'#include "{chdr}"')
        lines.append("")

        env_fields = [
            "    ZcRegionStack *rs;",
            "    uint32_t cur_region;",
        ]
        if self.uses_bipolar:
            env_fields.append("    ZcBipolarStack *bs;")
        if self.uses_multi_bipolar:
            env_fields.append("    ZcMultiBipolarArena *mb_arena;")
        if self.uses_fbip_slab:
            env_fields.append("    ZcFbipSlab *fbip_slab;")
        if self.uses_fbip_aux_tuples:
            env_fields.append("    ZcRtAuxRstackPool *fbip_aux;")
        if self.uses_packed_compact:
            env_fields.append("    ZcPackBuffer *pack_buf;")
        if self.uses_vm_graph:
            env_fields.append("    ZcVmGraph *vm_graph;")
        if self.uses_parallel:
            env_fields.append("    ZcFjPool *fj_pool;")
        lines.append("typedef struct ZcRtEnv {")
        lines.extend(env_fields)
        lines.append("} ZcRtEnv;")
        lines.append("")

        opaque_defs: List[str] = []
        for oinfo in self.tc.opaques.values():
            if oinfo.cimport_header is not None:
                if oinfo.cimport_is_ptr_typedef:
                    opaque_defs.append(
                        f"typedef {oinfo.name} ZcOpaque_{_mangle_ident(oinfo.name)};"
                    )
                else:
                    opaque_defs.append(
                        f"typedef {oinfo.name} *ZcOpaque_{_mangle_ident(oinfo.name)};"
                    )
            else:
                opaque_defs.append(
                    f"typedef void *ZcOpaque_{_mangle_ident(oinfo.name)};"
                )
        if opaque_defs:
            lines.extend(opaque_defs)
            lines.append("")
        if self._type_defs:
            lines.extend(self._type_defs)
            lines.append("")
        if self._bytes_defs:
            lines.extend(self._bytes_defs)
            lines.append("")
        if self._const_defs:
            lines.extend(self._const_defs)
            lines.append("")
        ram_overlay_lines = self._emit_ram_budget_overlay_c11()
        if ram_overlay_lines:
            lines.extend(ram_overlay_lines)
            lines.append("")
        if extern_protos:
            lines.extend(extern_protos)
            lines.append("")
        if self._helper_defs:
            lines.extend(self._helper_defs)
            lines.append("")
        if self._zc20_defs:
            lines.extend(self._zc20_defs)
            lines.append("")
        if self._zc20_phase_protos:
            lines.extend(self._zc20_phase_protos)
            lines.append("")
        if self._fn_protos:
            lines.extend(self._fn_protos)
            lines.append("")
        if self._closure_defs:
            lines.extend(self._closure_defs)
            lines.append("")
        if self._parallel_defs:
            if self.uses_bipolar:
                lines.append("/* Per-worker-thread scratch ZcBipolarStack for parallel(...) branches */")
                lines.append("static _Thread_local _Alignas(128) uint8_t zc_par_tls_bs_buf[131072u];")
                lines.append("static _Thread_local _Alignas(128) ZcBipolarStack zc_par_tls_bs;")
                lines.append("static _Thread_local uint32_t zc_par_tls_bs_depth = 0u;")
                lines.append("")
            if self.uses_multi_bipolar:
                mb_lanes = max(1, min(8, self.mb_num_lanes))
                mb_bytes = mb_lanes * 65536
                lines.append("/* Per-worker-thread scratch ZcMultiBipolarArena for parallel(...) branches */")
                lines.append(f"static _Thread_local _Alignas(128) uint8_t zc_par_tls_mb_buf[{mb_bytes}u];")
                lines.append("static _Thread_local _Alignas(128) ZcMultiBipolarArena zc_par_tls_mb_arena;")
                lines.append("static _Thread_local uint32_t zc_par_tls_mb_depth = 0u;")
                lines.append("")
            lines.extend(self._parallel_defs)
            lines.append("")

        if self._par_loop_defs or self._zc20_needs_par_preamble:
            lines.extend(self._par_loop_preamble_lines())
            if self._par_loop_defs:
                lines.extend(self._par_loop_defs)
            lines.append("")

        if self._zc20_wave_defs:
            lines.extend(self._zc20_wave_defs)
            lines.append("")

        if self._zc20_phase_defs:
            lines.extend(self._zc20_phase_defs)
            lines.append("")

        if self._apa_helpers_needed:
            lines.extend(emit_apa_c11_helpers(frozenset(self._apa_helpers_needed)))

        lines.extend(self._fn_defs)
        lines.append("")

        if self._exported_fns:
            lines.extend(self._emit_exported_c_abi_wrappers())
            lines.append("")

        if "main" in self.tc.fns and not self.lib_mode:
            lines.extend(self._emit_c_main())

        return "\n".join(lines) + "\n"

    def _pub_slice_typedef_name(self, elem_ty: Type, is_mut: bool) -> str:
        prefix = "ZcMutSlice_" if is_mut else "ZcSlice_"
        if isinstance(elem_ty, PrimTy):
            return f"{prefix}{elem_ty.name}"
        if isinstance(elem_ty, StructTy):
            return f"{prefix}{_mangle_ident(elem_ty.name)}"
        return f"{prefix}{self._type_key(elem_ty)}"

    def _pub_c_type(self, ty: Type, *, for_header: bool = False) -> str:
        if isinstance(ty, PrimTy):
            int_info = parse_int_prim_name(ty.name)
            if int_info is not None:
                signed, width = int_info
                nbytes = int_backing_bytes(width)
                prefix = "int" if signed else "uint"
                return f"{prefix}{nbytes * 8}_t"
            if ty.name == "f32":
                return "float"
            if ty.name == "f64":
                return "double"
            if ty.name == "bool":
                return "bool"
            if ty.name in ("unit", "void"):
                return "void"
            if ty.name == "cstr":
                return "const char *"
        if isinstance(ty, OpaqueTy):
            if for_header:
                oinfo = self.tc.opaques.get(ty.name)
                if (
                    oinfo is not None
                    and oinfo.cimport_header is not None
                    and not oinfo.cimport_is_ptr_typedef
                ):
                    return f"{ty.name} *"
                return ty.name
            return f"ZcOpaque_{_mangle_ident(ty.name)}"
        if isinstance(ty, PtrTy):
            qual = "const " if ty.is_const else ""
            if is_unit_or_void(ty.elem):
                return f"{qual}void *"
            return f"{qual}{self._pub_c_type(ty.elem, for_header=for_header)} *"
        if isinstance(ty, FlagsTy):
            return self._pub_c_type(ty.underlying, for_header=for_header) if for_header else f"ZcFlags_{_mangle_ident(ty.name)}"
        if isinstance(ty, EnumTy) and self._enum_is_int_backed(ty.name):
            u_ty = self.tc.enums[ty.name].underlying_type
            assert u_ty is not None
            return self._pub_c_type(u_ty, for_header=for_header) if for_header else f"ZcEnum_{_mangle_ident(ty.name)}"
        if isinstance(ty, StructTy):
            return ty.name if for_header else f"ZcStruct_{_mangle_ident(ty.name)}"
        if isinstance(ty, SliceTy):
            return self._pub_slice_typedef_name(ty.elem, ty.is_mut)
        return self._c_type(ty)

    def _collect_exported_slice_types(self) -> List[SliceTy]:
        seen: Set[Tuple[str, bool]] = set()
        out: List[SliceTy] = []
        for item in self.prog.items:
            if not isinstance(item, FnDef) or item.extern_abi != "C":
                continue
            finfo = self.tc.fns[item.name]
            all_tys = [p.ty for p in finfo.params] + [finfo.return_type]
            for ty in all_tys:
                if isinstance(ty, SliceTy):
                    key = (self._pub_slice_typedef_name(ty.elem, ty.is_mut), ty.is_mut)
                    if key not in seen:
                        seen.add(key)
                        out.append(ty)
        return out

    def _emit_exported_c_abi_wrappers(self) -> List[str]:
        lines: List[str] = ["/* === Exported C-ABI Public Symbols (`pub extern \"C\" fn`) === */"]
        for sty in self._collect_exported_slice_types():
            sname = self._pub_slice_typedef_name(sty.elem, sty.is_mut)
            elem_pub = self._pub_c_type(sty.elem, for_header=False)
            ptr_decl = f"{elem_pub} *data;" if sty.is_mut else f"const {elem_pub} *data;"
            lines.append(f"#ifndef ZC_PUB_{sname}_DEFINED")
            lines.append(f"#define ZC_PUB_{sname}_DEFINED")
            lines.append(f"typedef struct {sname} {{")
            lines.append(f"    {ptr_decl}")
            lines.append("    uint32_t len;")
            lines.append(f"}} {sname};")
            lines.append("#endif")
            lines.append("")

        any_exported_needs_env = any(
            fn in self._fns_needing_env for fn in self._exported_fns
        )
        if any_exported_needs_env:
            max_hwm = 0
            for cert in self.aara.functions.values():
                if cert.hwm_bytes_const > max_hwm:
                    max_hwm = cert.hwm_bytes_const
            aux_bytes = 512 * self.max_fbip_aux_fields * 8 if self.uses_fbip_aux_tuples else 0
            rs_cap = max(262144, max_hwm * 16 + aux_bytes + 65536)
            rs_cap = min(rs_cap, 1048576)
            rs_cap = (rs_cap + 31) & ~31
            root_cap = min(rs_cap // 4, max(65536, aux_bytes + 32768))
            root_cap = (root_cap + 31) & ~31

            lines.append("/* Thread-local non-heap runtime arena for non-leaf exported C-ABI functions */")
            lines.append(f"static _Thread_local _Alignas(128) uint8_t zc_tls_rs_buf[{rs_cap}u];")
            lines.append("static _Thread_local _Alignas(128) ZcRegionStack zc_tls_rs;")
            lines.append("static _Thread_local uint32_t zc_tls_root_reg = 0u;")
            lines.append("static _Thread_local uint32_t zc_tls_depth = 0u;")
            if self.uses_bipolar:
                lines.append("static _Thread_local _Alignas(128) uint8_t zc_tls_bs_buf[131072u];")
                lines.append("static _Thread_local _Alignas(128) ZcBipolarStack zc_tls_bs;")
            if self.uses_multi_bipolar:
                mb_lanes = max(1, min(8, self.mb_num_lanes))
                mb_bytes = mb_lanes * 65536
                lines.append(f"static _Thread_local _Alignas(128) uint8_t zc_tls_mb_buf[{mb_bytes}u];")
                lines.append("static _Thread_local _Alignas(128) ZcMultiBipolarArena zc_tls_mb_arena;")
            if self.uses_fbip_slab:
                lines.append("static _Thread_local _Alignas(128) uint8_t zc_tls_fbip_buf[4096u * ZC_IM_CELL_BYTES];")
                lines.append("static _Thread_local _Alignas(128) ZcFbipSlab zc_tls_fbip_slab;")
            if self.uses_fbip_aux_tuples:
                lines.append("static _Thread_local _Alignas(128) ZcRtAuxRstackPool zc_tls_fbip_aux;")
            if self.uses_packed_compact:
                lines.append("static _Thread_local _Alignas(128) uint8_t zc_tls_pack_arena[262144u];")
                lines.append("static _Thread_local _Alignas(128) ZcPackBuffer zc_tls_pack_buf;")
            if self.uses_vm_graph:
                lines.append("static _Thread_local _Alignas(128) ZcVmGraph zc_tls_vm_graph;")
            if self.uses_parallel:
                lines.append("static _Thread_local _Alignas(128) ZcFjPool zc_tls_fj_pool;")
            lines.append("")
            lines.append("static inline ZC_RT_UNUSED void zc_rt_tls_enter(ZcRtEnv *out_env) {")
            lines.append("    memset(out_env, 0, sizeof(*out_env));")
            lines.append("    if (zc_tls_depth == 0u) {")
            lines.append("        zc_rt_assert(zc_rstack_init(&zc_tls_rs, zc_tls_rs_buf, (uint32_t)sizeof(zc_tls_rs_buf)) == ZC_RD_OK, \"tls rstack_init\");")
            lines.append(f"        zc_rt_assert(zc_rstack_push(&zc_tls_rs, {root_cap}u, &zc_tls_root_reg) == ZC_RD_OK, \"tls rstack_push root\");")
            if self.uses_bipolar:
                lines.append("        zc_rt_assert(zc_bip_init(&zc_tls_bs, zc_tls_bs_buf, (uint32_t)sizeof(zc_tls_bs_buf)) == ZC_B6_OK, \"tls bip_init\");")
            if self.uses_multi_bipolar:
                mb_lanes = max(1, min(8, self.mb_num_lanes))
                lines.append(
                    f"        zc_rt_assert(zc_mb_init(&zc_tls_mb_arena, zc_tls_mb_buf, sizeof(zc_tls_mb_buf), {mb_lanes}u, NULL) == ZC_MB_OK, \"tls mb_init\");"
                )
            if self.uses_fbip_slab:
                lines.append("        zc_rt_assert(zc_fbip_slab_init(&zc_tls_fbip_slab, zc_tls_fbip_buf, sizeof(zc_tls_fbip_buf), 4096u) == ZC_IM_OK, \"tls fbip_init\");")
            if self.uses_fbip_aux_tuples:
                lines.append(f"        zc_rt_aux_rstack_init(&zc_tls_fbip_aux, &zc_tls_rs, zc_tls_root_reg, 512u, {self.max_fbip_aux_fields}u);")
            if self.uses_packed_compact:
                lines.append("        ZcPackConfig zc_pack_cfg = zc_pack_default_config();")
                lines.append("        zc_pack_cfg.capacity_bytes = (uint32_t)sizeof(zc_tls_pack_arena);")
                lines.append("        zc_pack_cfg.max_slots = 1024u;")
                lines.append("        zc_pack_cfg.max_edges = 1024u;")
                lines.append("        zc_rt_assert(zc_pack_init(&zc_tls_pack_buf, &zc_pack_cfg, zc_tls_pack_arena), \"tls pack_init\");")
            if self.uses_vm_graph:
                lines.append("        ZcVmGraphConfig zc_vm_cfg = zc_vm_graph_default_config();")
                lines.append("        zc_vm_cfg.max_nodes = 256u;")
                lines.append("        zc_vm_cfg.tier0_va_bytes = 256u * 1024u;")
                lines.append("        zc_vm_cfg.max_tier1_lanes = 64u;")
                lines.append("        zc_vm_cfg.tier1_lane_va_bytes = 512u * 1024u;")
                lines.append("        zc_rt_assert(zc_vm_graph_init(&zc_tls_vm_graph, &zc_vm_cfg), \"tls vm_init\");")
            if self.uses_parallel:
                lines.append("        zc_rt_fj_pool_init(&zc_tls_fj_pool, 2u);")
            lines.append("    }")
            lines.append("    zc_tls_depth++;")
            lines.append("    out_env->rs = &zc_tls_rs;")
            lines.append("    out_env->cur_region = zc_tls_root_reg;")
            if self.uses_bipolar:
                lines.append("    out_env->bs = &zc_tls_bs;")
            if self.uses_multi_bipolar:
                lines.append("    out_env->mb_arena = &zc_tls_mb_arena;")
            if self.uses_fbip_slab:
                lines.append("    out_env->fbip_slab = &zc_tls_fbip_slab;")
            if self.uses_fbip_aux_tuples:
                lines.append("    out_env->fbip_aux = &zc_tls_fbip_aux;")
            if self.uses_packed_compact:
                lines.append("    out_env->pack_buf = &zc_tls_pack_buf;")
            if self.uses_vm_graph:
                lines.append("    out_env->vm_graph = &zc_tls_vm_graph;")
            if self.uses_parallel:
                lines.append("    out_env->fj_pool = &zc_tls_fj_pool;")
            lines.append("}")
            lines.append("")
            lines.append("static inline ZC_RT_UNUSED void zc_rt_tls_exit(void) {")
            lines.append("    zc_rt_assert(zc_tls_depth > 0u, \"tls depth underflow\");")
            lines.append("    zc_tls_depth--;")
            lines.append("    if (zc_tls_depth == 0u) {")
            if self.uses_parallel:
                lines.append("        zc_rt_fj_pool_destroy(&zc_tls_fj_pool);")
            if self.uses_vm_graph:
                lines.append("        zc_vm_graph_destroy(&zc_tls_vm_graph);")
            if self.uses_packed_compact:
                lines.append("        zc_pack_destroy(&zc_tls_pack_buf);")
            if self.uses_fbip_aux_tuples:
                lines.append("        zc_rt_aux_rstack_seal(&zc_tls_fbip_aux);")
            lines.append("        zc_rt_assert(zc_rstack_pop(&zc_tls_rs, zc_tls_root_reg) == ZC_RD_OK, \"tls rstack_pop root\");")
            lines.append("    }")
            lines.append("}")
            lines.append("")

        lines.extend([
            "#ifndef ZC_LIB_EXPORT",
            "#  ifdef _WIN32",
            "#    define ZC_LIB_EXPORT __declspec(dllexport)",
            "#  elif defined(__GNUC__) || defined(__clang__)",
            '#    define ZC_LIB_EXPORT __attribute__((visibility("default")))',
            "#  else",
            "#    define ZC_LIB_EXPORT",
            "#  endif",
            "#endif",
            "",
        ])
        for item in self.prog.items:
            if not isinstance(item, FnDef) or item.extern_abi != "C":
                continue
            finfo = self.tc.fns[item.name]
            fn_needs_env = item.name in self._fns_needing_env
            ret_pub = self._pub_c_type(finfo.return_type, for_header=False)
            c_params: List[str] = []
            conv_lines: List[str] = []
            fwd_args: List[str] = ["&zc_env"] if fn_needs_env else []
            for pidx, p in enumerate(finfo.params):
                pname = f"zc_arg_{pidx}"
                pt_pub = self._pub_c_type(p.ty, for_header=False)
                if p.by_ref:
                    c_params.append(f"{pt_pub} *{pname}")
                    fwd_args.append(pname)
                else:
                    c_params.append(f"{pt_pub} {pname}")
                    if isinstance(p.ty, SliceTy):
                        sl_internal = self._c_slice_type(p.ty.elem, p.ty.is_mut, is_restrict=False)
                        ptr_cast = "uint8_t *" if p.ty.is_mut else "const uint8_t *"
                        conv_lines.append(
                            f"    {sl_internal} zc_sl_{pidx} = {{ .data = ({ptr_cast}){pname}.data, .len = {pname}.len }};"
                        )
                        fwd_args.append(f"zc_sl_{pidx}")
                    else:
                        fwd_args.append(pname)
            p_str = ", ".join(c_params) if c_params else "void"
            lines.append(f"ZC_LIB_EXPORT {ret_pub} {item.name}({p_str}) {{")
            if fn_needs_env:
                lines.append("    ZcRtEnv zc_env;")
                lines.append("    zc_rt_tls_enter(&zc_env);")
            lines.extend(conv_lines)
            call_expr = f"zc_fn_{_mangle_ident(item.name)}({', '.join(fwd_args)})"
            if is_unit_or_void(finfo.return_type):
                lines.append(f"    {call_expr};")
                if fn_needs_env:
                    lines.append("    zc_rt_tls_exit();")
            elif isinstance(finfo.return_type, SliceTy):
                int_ret_c = self._c_type(finfo.return_type)
                lines.append(f"    {int_ret_c} zc_raw_ret = {call_expr};")
                if fn_needs_env:
                    lines.append("    zc_rt_tls_exit();")
                elem_pub = self._pub_c_type(finfo.return_type.elem, for_header=False)
                if finfo.return_type.elem == U8_TY:
                    data_expr = "zc_raw_ret.data"
                elif finfo.return_type.is_mut:
                    data_expr = f"({elem_pub} *)(void *)zc_raw_ret.data"
                else:
                    data_expr = f"(const {elem_pub} *)(const void *)zc_raw_ret.data"
                lines.append(
                    f"    {ret_pub} zc_pub_ret = {{ .data = {data_expr}, .len = zc_raw_ret.len }};"
                )
                lines.append("    return zc_pub_ret;")
            else:
                if fn_needs_env:
                    lines.append(f"    {ret_pub} zc_ret = {call_expr};")
                    lines.append("    zc_rt_tls_exit();")
                    lines.append("    return zc_ret;")
                else:
                    lines.append(f"    return {call_expr};")
            lines.append("}")
            lines.append("")
        return lines

    def generate_header(self, *, header_guard: str = "ZCLANG_LIB_H") -> str:
        """Emit standalone ISO C11 public header `.h` for `pub extern \"C\" fn` exports."""
        guard = "".join(ch.upper() if ch.isalnum() else "_" for ch in header_guard)
        if not guard or guard[0].isdigit():
            guard = "ZC_" + guard

        # Collect structs, opaques, and slice types needed by public API (in dependency order)
        needed_structs: List[str] = []
        seen_structs: Set[str] = set()
        needed_opaques: List[str] = []
        seen_opaques: Set[str] = set()

        def _collect_ty(ty: Type) -> None:
            if isinstance(ty, OpaqueTy):
                if ty.name not in seen_opaques:
                    seen_opaques.add(ty.name)
                    needed_opaques.append(ty.name)
            elif isinstance(ty, PtrTy):
                _collect_ty(ty.elem)
            elif isinstance(ty, SliceTy):
                _collect_ty(ty.elem)
            elif isinstance(ty, FixedArrayTy):
                _collect_ty(ty.elem)
            elif isinstance(ty, StructTy) and ty.name in self.tc.structs:
                if ty.name in seen_structs:
                    return
                seen_structs.add(ty.name)
                for f in self.tc.structs[ty.name].fields:
                    _collect_ty(f.ty)
                needed_structs.append(ty.name)

        for item in self.prog.items:
            if isinstance(item, FnDef) and item.extern_abi == "C":
                finfo = self.tc.fns[item.name]
                for p in finfo.params:
                    _collect_ty(p.ty)
                _collect_ty(finfo.return_type)

        for oinfo in self.tc.opaques.values():
            if oinfo.ast_node.is_pub and oinfo.name not in seen_opaques:
                seen_opaques.add(oinfo.name)
                needed_opaques.append(oinfo.name)

        for sinfo in self.tc.structs.values():
            if sinfo.ast_node.is_pub and sinfo.name not in seen_structs:
                _collect_ty(StructTy(sinfo.name))

        lines: List[str] = [
            f"/* Generated by zclang --emit-lib (Certified ISO C11 Public Header) */",
            f"#ifndef {guard}",
            f"#define {guard}",
            "",
            "#include <stdbool.h>",
            "#include <stddef.h>",
            "#include <stdint.h>",
        ]
        for chdr in self.prog.cimport_headers:
            lines.append(f'#include "{chdr}"')
        lines.extend([
            "",
            "#ifndef ZC_LIB_EXPORT",
            "#  ifdef _WIN32",
            "#    ifdef ZC_LIB_BUILDING",
            "#      define ZC_LIB_EXPORT __declspec(dllexport)",
            "#    else",
            "#      define ZC_LIB_EXPORT",
            "#    endif",
            "#  elif defined(__GNUC__) || defined(__clang__)",
            '#    define ZC_LIB_EXPORT __attribute__((visibility("default")))',
            "#  else",
            "#    define ZC_LIB_EXPORT",
            "#  endif",
            "#endif",
            "",
            "#ifdef __cplusplus",
            'extern "C" {',
            "#endif",
            "",
        ])

        if needed_opaques:
            emitted_op = False
            for oname in needed_opaques:
                oinfo = self.tc.opaques.get(oname)
                if oinfo is not None and oinfo.cimport_header is not None:
                    continue
                lines.append(f"typedef void *{oname};")
                emitted_op = True
            if emitted_op:
                lines.append("")

        def _fmt_pub_field_decl(ty: Type, fname: str) -> str:
            dims: List[str] = []
            cur = ty
            while isinstance(cur, FixedArrayTy):
                dims.append(f"[{cur.size}]")
                cur = cur.elem
            base_c = self._pub_c_type(cur, for_header=True)
            return f"{base_c} {fname}{''.join(dims)}"

        if needed_structs:
            for sname in needed_structs:
                sinfo = self.tc.structs[sname]
                if sinfo.cimport_header is not None:
                    continue
                cname = f"ZcStruct_{_mangle_ident(sname)}"
                lines.append(f"typedef struct {cname} {{")
                if sinfo.layout == "packed":
                    nbytes = max(1, (sinfo.total_bits + 7) // 8)
                    lines.append(f"    uint8_t bytes[{nbytes}u];")
                elif not sinfo.emitted_fields:
                    lines.append("    uint8_t _dummy;")
                else:
                    for f in sinfo.emitted_fields:
                        lines.append(
                            f"    {_fmt_pub_field_decl(f.ty, _mangle_ident(f.name))};"
                        )
                lines.append(f"}} {cname};")
                if sname != cname:
                    lines.append(f"typedef {cname} {sname};")
                lines.append("")

        pub_slices = self._collect_exported_slice_types()
        if pub_slices:
            for sty in pub_slices:
                sname = self._pub_slice_typedef_name(sty.elem, sty.is_mut)
                elem_pub = self._pub_c_type(sty.elem, for_header=True)
                ptr_decl = f"{elem_pub} *data;" if sty.is_mut else f"const {elem_pub} *data;"
                lines.append(f"#ifndef ZC_PUB_{sname}_DEFINED")
                lines.append(f"#define ZC_PUB_{sname}_DEFINED")
                lines.append(f"typedef struct {sname} {{")
                lines.append(f"    {ptr_decl}")
                lines.append("    uint32_t len;")
                lines.append(f"}} {sname};")
                lines.append("#endif")
                lines.append("")

        for item in self.prog.items:
            if not isinstance(item, FnDef) or item.extern_abi != "C":
                continue
            finfo = self.tc.fns[item.name]
            cert = self.aara.functions.get(item.name)
            if cert is not None:
                lines.append(
                    f"/* AARA CERTIFIED: {cert.lp_status}, dual_verified={cert.dual_verified}, "
                    f"hwm_const={cert.hwm_bytes_const} B, poly={cert.hwm_expr_desc} */"
                )
            ret_pub = self._pub_c_type(finfo.return_type, for_header=True)
            if not finfo.params:
                p_str = "void"
            else:
                p_str = ", ".join(
                    (
                        f"{self._pub_c_type(p.ty, for_header=True)} *{_mangle_ident(p.name)}"
                        if p.by_ref
                        else f"{self._pub_c_type(p.ty, for_header=True)} {_mangle_ident(p.name)}"
                    )
                    for p in finfo.params
                )
            lines.append(f"ZC_LIB_EXPORT {ret_pub} {item.name}({p_str});")
            lines.append("")

        lines.append("#ifdef __cplusplus")
        lines.append("}")
        lines.append("#endif")
        lines.append("")
        lines.append(f"#endif /* {guard} */")
        return "\n".join(lines) + "\n"

    def _emit_struct_def(self, sinfo: StructDefInfo) -> None:
        sm = _mangle_ident(sinfo.name)
        cname = f"ZcStruct_{sm}"
        if sinfo.cimport_header is not None:
            self._type_defs.append(f"typedef {sinfo.name} {cname};")
            return
        if sinfo.layout == "packed":
            nbytes = max(1, (sinfo.total_bits + 7) // 8)
            self._type_defs.append(
                f"typedef struct {cname} {{\n    uint8_t bytes[{nbytes}u];\n}} {cname};"
            )
            for f in sinfo.fields:
                fm = _mangle_ident(f.name)
                fc = self._c_val_type(f.ty)
                bw = f.bit_width
                bo = f.bit_offset
                if (
                    isinstance(f.ty, StructTy)
                    and f.ty.name in self.tc.structs
                    and self.tc.structs[f.ty.name].layout == "packed"
                ):
                    self._helper_defs.append(
                        f"static inline ZC_RT_UNUSED {fc} zc_pget_{sm}_{fm}(const {cname} *p) {{\n"
                        f"    {fc} out;\n"
                        f"    memset(&out, 0, sizeof(out));\n"
                        f"    zc_rt_bits_copy(out.bytes, 0u, p->bytes, {bo}u, {bw}u);\n"
                        f"    return out;\n"
                        f"}}"
                    )
                    self._helper_defs.append(
                        f"static inline ZC_RT_UNUSED void zc_pset_{sm}_{fm}({cname} *p, {fc} v) {{\n"
                        f"    zc_rt_bits_copy(p->bytes, {bo}u, v.bytes, 0u, {bw}u);\n"
                        f"}}"
                    )
                    continue
                if isinstance(f.ty, PrimTy) and f.ty.name == "bool":
                    get_ret = "(raw != 0ULL)"
                    set_arg = "(v ? 1ULL : 0ULL)"
                elif is_signed_int_type(f.ty):
                    get_ret = f"({fc})zc_rt_sext_i64(raw, {bw}u)"
                    set_arg = "(uint64_t)(int64_t)v"
                else:
                    get_ret = f"({fc})raw"
                    set_arg = "(uint64_t)v"
                self._helper_defs.append(
                    f"static inline ZC_RT_UNUSED {fc} zc_pget_{sm}_{fm}(const {cname} *p) {{\n"
                    f"    uint64_t raw = zc_rt_bits_get_u64(p->bytes, {bo}u, {bw}u);\n"
                    f"    return {get_ret};\n"
                    f"}}"
                )
                self._helper_defs.append(
                    f"static inline ZC_RT_UNUSED void zc_pset_{sm}_{fm}({cname} *p, {fc} v) {{\n"
                    f"    zc_rt_bits_set_u64(p->bytes, {bo}u, {bw}u, {set_arg});\n"
                    f"}}"
                )
            return

        emit_fields = sinfo.emitted_fields if sinfo.emitted_fields else sinfo.fields
        fields = [
            f"    {self._c_val_type(f.ty)} {_mangle_ident(f.name)};"
            for f in emit_fields
        ]
        if not fields:
            fields.append("    uint8_t _dummy;")
        self._type_defs.append(
            f"typedef struct {cname} {{\n" + "\n".join(fields) + f"\n}} {cname};"
        )

    def _emit_flags_def(self, finfo: FlagsDefInfo) -> None:
        fname_m = _mangle_ident(finfo.name)
        cname = f"ZcFlags_{fname_m}"
        u_c = self._c_type(finfo.underlying)
        self._type_defs.append(f"typedef {u_c} {cname};")
        for m in finfo.members:
            mname_m = _mangle_ident(m.name)
            lit_c = self._emit_int_lit_c(m.value, finfo.underlying)
            self._type_defs.append(
                f"static const ZC_MAYBE_UNUSED {cname} ZC_FLAG_{fname_m}_{mname_m} = ({cname}){lit_c};"
            )

    def _emit_enum_def(self, einfo: EnumDefInfo) -> None:
        ename_m = _mangle_ident(einfo.name)
        if einfo.underlying_type is not None and einfo.name not in self.fbip_enums:
            cname = f"ZcEnum_{ename_m}"
            u_c = self._c_type(einfo.underlying_type)
            self._type_defs.append(f"typedef {u_c} {cname};")
            for v in einfo.variants:
                vname_m = _mangle_ident(v.name)
                lit_c = self._emit_int_lit_c(v.tag, einfo.underlying_type)
                self._type_defs.append(f"#define ZC_TAG_{ename_m}_{vname_m} (({cname}){lit_c})")
            return

        tag_consts = [
            f"    ZC_TAG_{ename_m}_{_mangle_ident(v.name)} = {v.tag}u"
            for v in einfo.variants
        ]
        self._type_defs.append("enum {\n" + ",\n".join(tag_consts) + "\n};")

        if einfo.name in self.fbip_enums:
            return

        cname = f"ZcEnum_{ename_m}"
        has_payload = any(len(v.payload_types) > 0 for v in einfo.variants)
        if not has_payload:
            self._type_defs.append(
                f"typedef struct {cname} {{\n    uint32_t tag;\n}} {cname};"
            )
            for v in einfo.variants:
                self._helper_defs.append(
                    f"static inline ZC_RT_UNUSED {cname} zc_mk_{ename_m}_{_mangle_ident(v.name)}(void) {{\n"
                    f"    {cname} r; memset(&r, 0, sizeof(r)); r.tag = ZC_TAG_{ename_m}_{_mangle_ident(v.name)}; return r;\n"
                    f"}}"
                )
            return

        union_variants: List[str] = []
        for v in einfo.variants:
            if not v.payload_types:
                continue
            vfields = [
                f"            {self._c_val_type(pt)} f{i};"
                for i, pt in enumerate(v.payload_types)
            ]
            union_variants.append(
                f"        struct {{\n"
                + "\n".join(vfields)
                + f"\n        }} v_{_mangle_ident(v.name)};"
            )
        self._type_defs.append(
            f"typedef struct {cname} {{\n"
            f"    uint32_t tag;\n"
            f"    union {{\n"
            + "\n".join(union_variants)
            + f"\n    }} u;\n"
            f"}} {cname};"
        )
        for v in einfo.variants:
            vname_m = _mangle_ident(v.name)
            if not v.payload_types:
                self._helper_defs.append(
                    f"static inline ZC_RT_UNUSED {cname} zc_mk_{ename_m}_{vname_m}(void) {{\n"
                    f"    {cname} r; memset(&r, 0, sizeof(r)); r.tag = ZC_TAG_{ename_m}_{vname_m}; return r;\n"
                    f"}}"
                )
            else:
                params = ", ".join(
                    f"{self._c_val_type(pt)} f{i}"
                    for i, pt in enumerate(v.payload_types)
                )
                assigns = "\n".join(
                    f"    r.u.v_{vname_m}.f{i} = f{i};"
                    for i in range(len(v.payload_types))
                )
                self._helper_defs.append(
                    f"static inline ZC_RT_UNUSED {cname} zc_mk_{ename_m}_{vname_m}({params}) {{\n"
                    f"    {cname} r;\n"
                    f"    memset(&r, 0, sizeof(r));\n"
                    f"    r.tag = ZC_TAG_{ename_m}_{vname_m};\n"
                    f"{assigns}\n"
                    f"    return r;\n"
                    f"}}"
                )

    def _emit_c_main(self) -> List[str]:
        main_info = self.tc.fns["main"]
        ret_c = self._c_type(main_info.return_type)

        max_hwm = 0
        for cert in self.aara.functions.values():
            if cert.hwm_bytes_const > max_hwm:
                max_hwm = cert.hwm_bytes_const

        aux_bytes = 512 * self.max_fbip_aux_fields * 8 if self.uses_fbip_aux_tuples else 0
        rs_cap = max(1048576, max_hwm * 16 + aux_bytes + 65536)
        rs_cap = min(rs_cap, 2097152)
        rs_cap = (rs_cap + 31) & ~31

        main_root_cap = min(rs_cap // 4, max(65536, aux_bytes + 32768))
        main_root_cap = (main_root_cap + 31) & ~31

        uses_std_env = (
            "zc_std_env_args_count" in self.tc.extern_fns
            or "zc_std_env_arg_copy" in self.tc.extern_fns
        )
        lines: List[str] = []
        if uses_std_env:
            lines.append("extern void zc_std_env_init(int argc, char **argv);")
            lines.append("int main(int argc, char **argv) {")
            lines.append("    zc_std_env_init(argc, argv);")
        else:
            lines.append("int main(void) {")

        for fname, cert in sorted(self.aara.functions.items()):
            lines.append(
                f"    /* AARA [{fname}]: lp={cert.lp_status} dual={cert.dual_verified} "
                f"hwm_const={cert.hwm_bytes_const} B, poly={cert.hwm_expr_desc} */"
            )
            if cert.degree >= 1 and cert.denom > 0 and cert.coeffs_int.get("H", 0) == 0 and cert.coeffs_int.get("B", 0) == 0:
                p_vals = [str(cert.coeffs_int.get("n", 0))]
                for k in range(2, cert.degree + 1):
                    p_vals.append(str(cert.coeffs_int.get(f"C{k}", 0)))
                while len(p_vals) < 8:
                    p_vals.append("0")
                lines.append("    {")
                lines.append("        ZcAaraPoly zc_ap = {0};")
                lines.append(f"        zc_ap.degree = {min(cert.degree, 8)}u;")
                lines.append(f"        zc_ap.D = {cert.denom}LL;")
                lines.append(f"        zc_ap.q0 = {cert.coeffs_int.get('1', 0)}LL;")
                for idx_p, pv in enumerate(p_vals[: min(cert.degree, 8)]):
                    lines.append(f"        zc_ap.p[{idx_p}] = {pv}LL;")
                lines.append("        uint64_t zc_res_b = 0u;")
                lines.append(
                    f"        zc_rt_assert(zc_aara_poly_reserve_bytes(&zc_ap, 16u, &zc_res_b) == ZC_AARA_OK, \"aara poly {fname}\");"
                )
                lines.append("    }")
            elif cert.degree >= 1 and cert.denom > 0:
                c0 = max(0, cert.coeffs_int.get("1", 0))
                c1 = max(0, cert.coeffs_int.get("n", 0))
                cH = max(0, cert.coeffs_int.get("H", 0))
                cB = max(0, cert.coeffs_int.get("B", 0))
                lines.append("    {")
                lines.append("        uint64_t zc_phi = 0u;")
                lines.append(
                    f"        zc_rt_assert(zc_logaara_phi({c0}ULL, {c1}ULL, {cH}ULL, {cB}ULL, 16ULL, &zc_phi), \"logaara phi {fname}\");"
                )
                lines.append("    }")

        lines.append(f"    static _Alignas(128) uint8_t zc_rs_buf[{rs_cap}u];")
        lines.append("    static _Alignas(128) ZcRegionStack zc_rs;")
        lines.append(
            "    zc_rt_assert(zc_rstack_init(&zc_rs, zc_rs_buf, (uint32_t)sizeof(zc_rs_buf)) == ZC_RD_OK, \"rstack_init\");"
        )
        lines.append("    uint32_t zc_root_reg = 0u;")
        lines.append(
            f"    zc_rt_assert(zc_rstack_push(&zc_rs, {main_root_cap}u, &zc_root_reg) == ZC_RD_OK, \"rstack_push root\");"
        )

        lines.append("    ZcRtEnv zc_env = {0};")
        lines.append("    zc_env.rs = &zc_rs;")
        lines.append("    zc_env.cur_region = zc_root_reg;")
        if self.uses_zc20_tables or self.uses_zc20_dbsp:
            lines.append("    zc_zc20_init_all();")

        if self.uses_bipolar:
            lines.append("    static _Alignas(128) uint8_t zc_bs_buf[131072u];")
            lines.append("    static _Alignas(128) ZcBipolarStack zc_bs;")
            lines.append(
                "    zc_rt_assert(zc_bip_init(&zc_bs, zc_bs_buf, (uint32_t)sizeof(zc_bs_buf)) == ZC_B6_OK, \"bip_init\");"
            )
            lines.append("    zc_env.bs = &zc_bs;")

        if self.uses_multi_bipolar:
            mb_lanes = max(1, min(8, self.mb_num_lanes))
            mb_bytes = mb_lanes * 65536
            lines.append(f"    static _Alignas(128) uint8_t zc_mb_buf[{mb_bytes}u];")
            lines.append("    static _Alignas(128) ZcMultiBipolarArena zc_mb_arena;")
            lines.append(
                f"    zc_rt_assert(zc_mb_init(&zc_mb_arena, zc_mb_buf, sizeof(zc_mb_buf), {mb_lanes}u, NULL) == ZC_MB_OK, \"mb_init\");"
            )
            lines.append("    zc_env.mb_arena = &zc_mb_arena;")

        if self.uses_fbip_slab:
            lines.append("    static _Alignas(128) uint8_t zc_fbip_buf[4096u * ZC_IM_CELL_BYTES];")
            lines.append("    static _Alignas(128) ZcFbipSlab zc_fbip_slab;")
            lines.append(
                "    zc_rt_assert(zc_fbip_slab_init(&zc_fbip_slab, zc_fbip_buf, sizeof(zc_fbip_buf), 4096u) == ZC_IM_OK, \"fbip_slab_init\");"
            )
            lines.append("    zc_env.fbip_slab = &zc_fbip_slab;")

        if self.uses_fbip_aux_tuples:
            lines.append("    static _Alignas(128) ZcRtAuxRstackPool zc_fbip_aux;")
            lines.append(
                f"    zc_rt_aux_rstack_init(&zc_fbip_aux, &zc_rs, zc_root_reg, 512u, {self.max_fbip_aux_fields}u);"
            )
            lines.append("    zc_env.fbip_aux = &zc_fbip_aux;")

        if self.uses_packed_compact:
            lines.append("    static _Alignas(128) uint8_t zc_pack_arena[262144u];")
            lines.append("    static _Alignas(128) ZcPackBuffer zc_pack_buf;")
            lines.append("    ZcPackConfig zc_pack_cfg = zc_pack_default_config();")
            lines.append("    zc_pack_cfg.capacity_bytes = (uint32_t)sizeof(zc_pack_arena);")
            lines.append("    zc_pack_cfg.max_slots = 1024u;")
            lines.append("    zc_pack_cfg.max_edges = 1024u;")
            lines.append(
                "    zc_rt_assert(zc_pack_init(&zc_pack_buf, &zc_pack_cfg, zc_pack_arena), \"pack_init\");"
            )
            lines.append("    zc_env.pack_buf = &zc_pack_buf;")

        if self.uses_vm_graph:
            lines.append("    ZcVmGraphConfig zc_vm_cfg = zc_vm_graph_default_config();")
            lines.append("    zc_vm_cfg.max_nodes = 256u;")
            lines.append("    zc_vm_cfg.tier0_va_bytes = 256u * 1024u;")
            lines.append("    zc_vm_cfg.max_tier1_lanes = 64u;")
            lines.append("    zc_vm_cfg.tier1_lane_va_bytes = 512u * 1024u;")
            lines.append("    static _Alignas(128) ZcVmGraph zc_vm_graph;")
            lines.append("    zc_rt_assert(zc_vm_graph_init(&zc_vm_graph, &zc_vm_cfg), \"vm_graph_init\");")
            lines.append("    zc_env.vm_graph = &zc_vm_graph;")

        if self.uses_parallel:
            lines.append("    static _Alignas(128) ZcFjPool zc_fj_pool;")
            lines.append("    zc_rt_fj_pool_init(&zc_fj_pool, 2u);")
            lines.append("    zc_env.fj_pool = &zc_fj_pool;")

        if ret_c == "void":
            lines.append("    zc_fn_main(&zc_env);")
            exit_expr = "0"
        else:
            lines.append(f"    {ret_c} zc_main_ret = zc_fn_main(&zc_env);")
            exit_expr = "(int)zc_main_ret"

        if self.uses_parallel:
            lines.append("    zc_rt_fj_pool_destroy(&zc_fj_pool);")
        if self.uses_vm_graph:
            lines.append("    zc_vm_graph_destroy(&zc_vm_graph);")
        if self.uses_packed_compact:
            lines.append("    zc_pack_destroy(&zc_pack_buf);")
        if self.uses_fbip_aux_tuples:
            lines.append("    zc_rt_aux_rstack_seal(&zc_fbip_aux);")
        lines.append("    zc_rt_assert(zc_rstack_pop(&zc_rs, zc_root_reg) == ZC_RD_OK, \"rstack_pop root\");")
        lines.append(f"    return {exit_expr};")
        lines.append("}")
        return lines

    # ------------------------------------------------------------------
    # Function Emission & Region Sizing
    # ------------------------------------------------------------------

    def _fn_is_recursive(self, fdef: FnDef) -> bool:
        return fdef.name in self._recursive_fns

    def _fn_nonstatic_large_fixed_bytes(self, fdef: FnDef) -> int:
        if self._fn_can_use_static_storage(fdef.name):
            return 0
        total = 0

        def _walk_e(e: Expr) -> None:
            nonlocal total
            if isinstance(e, Block):
                for s in e.stmts:
                    _walk_s(s)
                if e.tail_expr is not None:
                    _walk_e(e.tail_expr)
            elif isinstance(e, RegionExpr):
                _walk_e(e.body)
            elif isinstance(e, IfExpr):
                _walk_e(e.cond)
                _walk_e(e.then_block)
                if e.else_branch is not None:
                    _walk_e(e.else_branch)
            elif isinstance(e, MatchExpr):
                _walk_e(e.scrutinee)
                for a in e.arms:
                    _walk_e(a.body)
            elif isinstance(e, (BinExpr, IndexExpr)):
                _walk_e(e.left if isinstance(e, BinExpr) else e.target)
                _walk_e(e.right if isinstance(e, BinExpr) else e.index)
            elif isinstance(e, SubSliceExpr):
                _walk_e(e.target)
                _walk_e(e.start)
                _walk_e(e.end)
            elif isinstance(e, (UnaryExpr, FieldExpr, TupleIndexExpr, CastExpr)):
                _walk_e(e.operand if isinstance(e, UnaryExpr) else (e.expr if isinstance(e, CastExpr) else e.target))
            elif isinstance(e, CallExpr):
                for a in e.args:
                    _walk_e(a)
            elif isinstance(e, (TupleExpr, VarArrayLitExpr, ArrayLitExpr)):
                for el in e.elems:
                    _walk_e(el)
            elif isinstance(e, ArrayRepeatExpr):
                _walk_e(e.value)
            elif isinstance(e, ArrayFillExpr):
                for el in e.prefix:
                    _walk_e(el)
                for ent in e.entries:
                    _walk_e(ent.start)
                    if ent.end is not None:
                        _walk_e(ent.end)
                    _walk_e(ent.value)
                if e.fill is not None:
                    _walk_e(e.fill)
            elif isinstance(e, RangeExpr):
                _walk_e(e.start)
                _walk_e(e.end)
            elif isinstance(e, VarArrayNewExpr):
                _walk_e(e.cap)

        def _walk_s(s: Stmt) -> None:
            nonlocal total
            if isinstance(s, LetStmt):
                ty = self.tc.bind_types.get(id(s.bind), self.tc.type_of(s.init) if s.init is not None else UNIT_TY)
                if isinstance(s.bind, IdentBind) and isinstance(ty, FixedArrayTy):
                    sz = c_size_estimate(ty, self.tc.enums, self.tc.structs)
                    if sz >= _NONSTATIC_RSTACK_THRESHOLD:
                        total += sz + 64
                if s.init is not None:
                    _walk_e(s.init)
            elif isinstance(s, AssignStmt):
                _walk_e(s.target)
                _walk_e(s.value)
            elif isinstance(s, WhileStmt):
                _walk_e(s.cond)
                _walk_e(s.body)
            elif isinstance(s, (ForStmt, ParForStmt)):
                _walk_e(s.start)
                _walk_e(s.end)
                _walk_e(s.body)
            elif isinstance(s, ReturnStmt) and s.value is not None:
                _walk_e(s.value)
            elif isinstance(s, BlockYieldStmt) and s.value is not None:
                _walk_e(s.value)
            elif isinstance(s, ExprStmt):
                _walk_e(s.expr)

        _walk_e(fdef.body)
        return total

    def _fn_needs_local_region(self, fdef: FnDef, fn_qr: FnQttRegionInfo, fn_sc: FnStorageReport) -> bool:
        if self._fn_nonstatic_large_fixed_bytes(fdef) > 0:
            return True
        param_ast_ids = {id(p) for p in fdef.params}
        for iv in fn_qr.intervals:
            if iv.ast_node_id in param_ast_ids:
                continue
            dec = fn_sc.decisions.get(iv.name) or self._find_dec_by_var_id(fn_sc, iv.var_id)
            if dec is not None and dec.storage_class == StorageClass.LIFO and not dec.hoisted_to_caller:
                return True

        def _has_reg(e: Expr) -> bool:
            if isinstance(e, (RegionExpr, ParallelExpr, VarArrayNewExpr, VarArrayLitExpr, ChanNewExpr)):
                return True
            if isinstance(e, ArrayLitExpr) and isinstance(self.tc.type_of(e), VarArrayTy):
                return True
            if isinstance(e, Block):
                return any(_has_reg_stmt(s) for s in e.stmts) or (e.tail_expr is not None and _has_reg(e.tail_expr))
            if isinstance(e, IfExpr):
                return _has_reg(e.cond) or _has_reg(e.then_block) or (e.else_branch is not None and _has_reg(e.else_branch))
            if isinstance(e, MatchExpr):
                return _has_reg(e.scrutinee) or any(_has_reg(a.body) for a in e.arms)
            if isinstance(e, (BinExpr, IndexExpr)):
                l = e.left if isinstance(e, BinExpr) else e.target
                r = e.right if isinstance(e, BinExpr) else e.index
                return _has_reg(l) or _has_reg(r)
            if isinstance(e, SubSliceExpr):
                return _has_reg(e.target) or _has_reg(e.start) or _has_reg(e.end)
            if isinstance(e, (UnaryExpr, FieldExpr, TupleIndexExpr, CastExpr)):
                sub = e.operand if isinstance(e, UnaryExpr) else (e.expr if isinstance(e, CastExpr) else e.target)
                return _has_reg(sub)
            if isinstance(e, CallExpr):
                ct = self.tc.call_targets.get(id(e))
                if ct is not None and ct.kind == "fn" and ct.name in self.tc.fns:
                    if self._type_contains_vararray(self.tc.fns[ct.name].return_type):
                        return True
                return any(_has_reg(a) for a in e.args)
            if isinstance(e, (TupleExpr, ArrayLitExpr)):
                return any(_has_reg(el) for el in e.elems)
            if isinstance(e, ArrayRepeatExpr):
                return _has_reg(e.value)
            if isinstance(e, ArrayFillExpr):
                return (
                    any(_has_reg(el) for el in e.prefix)
                    or any(
                        _has_reg(ent.start)
                        or (ent.end is not None and _has_reg(ent.end))
                        or _has_reg(ent.value)
                        for ent in e.entries
                    )
                    or (e.fill is not None and _has_reg(e.fill))
                )
            if isinstance(e, RangeExpr):
                return _has_reg(e.start) or _has_reg(e.end)
            return False

        def _has_reg_stmt(s: Stmt) -> bool:
            if isinstance(s, LetStmt):
                return s.init is not None and _has_reg(s.init)
            if isinstance(s, AssignStmt):
                return _has_reg(s.target) or _has_reg(s.value)
            if isinstance(s, WhileStmt):
                return _has_reg(s.cond) or _has_reg(s.body)
            if isinstance(s, (ForStmt, ParForStmt)):
                return _has_reg(s.start) or _has_reg(s.end) or _has_reg(s.body)
            if isinstance(s, ReturnStmt):
                return s.value is not None and _has_reg(s.value)
            if isinstance(s, BlockYieldStmt):
                return s.value is not None and _has_reg(s.value)
            if isinstance(s, ExprStmt):
                return _has_reg(s.expr)
            return False

        return _has_reg(fdef.body)

    def _fn_static_lifo_bytes(self, fdef: FnDef, fn_sc: FnStorageReport) -> int:
        total = 64 + self._fn_nonstatic_large_fixed_bytes(fdef)
        for dec in fn_sc.decisions.values():
            if dec.storage_class == StorageClass.LIFO and not dec.hoisted_to_caller:
                cap = dec.static_cap if dec.static_cap is not None else 16
                raw_b = cap * max(1, dec.elem_c_size)
                aligned_b = ((raw_b + 31) // 32) * 32
                total += max(32, aligned_b + 32)
        return ((total + 31) // 32) * 32

    @staticmethod
    def _find_dec_by_var_id(fn_sc: FnStorageReport, var_id: int) -> Optional[VarStorageDecision]:
        for dec in fn_sc.decisions.values():
            if dec.var_id == var_id:
                return dec
        return None

    def _format_line_directive(self, span: Optional[SourceSpan]) -> Optional[str]:
        """Format a strict ISO C11 `#line <N> \"<escaped>\"` directive for a valid user span."""
        if not self.emit_line_directives or span is None:
            return None
        if span.start_line <= 0 or not span.file or span.file == "<unknown>":
            return None
        return f"#line {span.start_line} {_c_string_literal(span.file)}"

    def _emit_line_directive(self, span: Optional[SourceSpan]) -> None:
        """Emit a deduplicated column-0 `#line` directive into `self._stmts` when enabled."""
        directive = self._format_line_directive(span)
        if directive is None or span is None:
            return
        key = (span.file, span.start_line)
        if key == self._last_line_directive:
            return
        self._last_line_directive = key
        self._stmts.append(directive)

    def _emit_fn(self, fdef: FnDef) -> None:
        finfo = self.tc.fns[fdef.name]
        fn_qr = self.qr.functions[fdef.name]
        fn_sc = self.sc.functions[fdef.name]

        self._cur_fn = fdef
        self._cur_ret_type = finfo.return_type
        self._cur_is_recursive = self._fn_is_recursive(fdef)
        self._cur_fn_qr = fn_qr
        self._cur_fn_sc = fn_sc
        self._c_names_in_fn = set()
        self._scopes = []
        self._cleanup_stack = []
        self._stmts = []
        self._indent = 1
        self._last_line_directive = None
        fn_line_dir = self._format_line_directive(fdef.span)
        if fn_line_dir is not None and fdef.span is not None:
            self._last_line_directive = (fdef.span.file, fdef.span.start_line)
        self._hoisted_arrays = {}
        self._hoisted_soa_fields = {}
        self._loop_var_ranges = {}
        self._dynamic_hoist_depth = 0
        self._guard_state = _GuardState()
        self._mutated_c_names_stack = []
        self._loop_frames = []
        self._block_frames = []
        self._cur_memo_ctx = None
        self._cur_tce_ctx = None
        self._fn_hoisted_slices = {}
        self._fn_mutated_var_names = self._collect_mutated_var_names(fdef.body)

        self._var_dec_by_var_id = {d.var_id: d for d in fn_sc.decisions.values()}
        self._var_dec_by_ast_id = {}
        self._intervals_by_ast_id = {}
        for iv in fn_qr.intervals:
            self._intervals_by_ast_id[(iv.ast_node_id, iv.name)] = iv
            if iv.var_id in self._var_dec_by_var_id:
                self._var_dec_by_ast_id[(iv.ast_node_id, iv.name)] = self._var_dec_by_var_id[iv.var_id]

        ret_c = self._c_type(finfo.return_type)
        fn_needs_env = fdef.name in self._fns_needing_env
        c_params: List[str] = ["ZcRtEnv *zc_env"] if fn_needs_env else []
        param_vbs: List[_VarBinding] = []
        for pidx, p in enumerate(finfo.params):
            pc_name = self._fresh_c_var(p.name)
            dec = self._var_dec_by_ast_id.get((id(p.ast_node), p.name))
            view_mode = self._fn_param_views.get((fdef.name, pidx))
            if isinstance(p.ty, FixedArrayTy):
                soa_sinfo = self._soa_struct_of(p.ty)
                p_restr = "ZC_RESTRICT " if self._param_is_all_disjoint(fdef.name, pidx) else ""
                param_writable = p.by_ref or p.is_mut or p.mult == Mult.ONE
                if soa_sinfo is not None:
                    soa_c_ty = self._c_val_type(p.ty)
                    if param_writable:
                        c_params.append(f"{soa_c_ty} * {p_restr}{pc_name}")
                    else:
                        c_params.append(f"const {soa_c_ty} * {p_restr}{pc_name}")
                    param_vbs.append(
                        _VarBinding(
                            zc_name=p.name,
                            c_name=pc_name,
                            ty=p.ty,
                            mult=p.mult,
                            storage=dec,
                            is_mut=param_writable,
                            is_fixed_array_ptr=True,
                            is_fixed_array_const=not param_writable,
                            is_fixed_array_byte_ptr=False,
                            fn_param_idx=pidx,
                        )
                    )
                    continue
                elem_c = self._c_val_type(p.ty.elem)
                use_byte_ptr = self._fixed_array_param_uses_byte_ptr(fdef.name, p.ty)
                ptr_elem_c = "uint8_t" if use_byte_ptr else elem_c
                if param_writable:
                    c_params.append(f"{ptr_elem_c} * {p_restr}{pc_name}")
                else:
                    c_params.append(f"const {ptr_elem_c} * {p_restr}{pc_name}")
                param_vbs.append(
                    _VarBinding(
                        zc_name=p.name,
                        c_name=pc_name,
                        ty=p.ty,
                        mult=p.mult,
                        storage=dec,
                        is_mut=param_writable,
                        is_fixed_array_ptr=True,
                        is_fixed_array_const=not param_writable,
                        is_fixed_array_byte_ptr=use_byte_ptr,
                        fn_param_idx=pidx,
                    )
                )
            elif p.by_ref:
                pc_type = self._c_val_type(p.ty)
                p_restr = " ZC_RESTRICT " if self._param_is_all_disjoint(fdef.name, pidx) else ""
                c_params.append(f"{pc_type} *{p_restr}{pc_name}")
                param_vbs.append(
                    _VarBinding(
                        zc_name=p.name,
                        c_name=pc_name,
                        ty=p.ty,
                        mult=p.mult,
                        storage=dec,
                        is_any_array=isinstance(p.ty, VarArrayTy),
                        is_mut=True,
                        is_pointer_param=True,
                        fn_param_idx=pidx,
                    )
                )
            elif isinstance(p.ty, SliceTy):
                is_restr_sl = self._param_is_all_disjoint(fdef.name, pidx)
                sl_c = self._c_slice_type(p.ty.elem, p.ty.is_mut, is_restrict=is_restr_sl)
                c_params.append(f"{sl_c} {pc_name}")
                param_vbs.append(
                    _VarBinding(
                        zc_name=p.name,
                        c_name=pc_name,
                        ty=p.ty,
                        mult=p.mult,
                        storage=dec,
                        is_any_array=False,
                        is_mut=p.is_mut,
                        slice_c_type=sl_c,
                        fn_param_idx=pidx,
                    )
                )
            elif isinstance(p.ty, VarArrayTy) and view_mode is not None:
                is_restr_view = self._param_is_all_disjoint(fdef.name, pidx)
                view_c = self._c_view_type(p.ty.elem, view_mode, is_restrict=is_restr_view)
                c_params.append(f"{view_c} {pc_name}")
                param_vbs.append(
                    _VarBinding(
                        zc_name=p.name,
                        c_name=pc_name,
                        ty=p.ty,
                        mult=p.mult,
                        storage=dec,
                        is_any_array=False,
                        is_mut=p.is_mut,
                        unboxed_view_mode=view_mode,
                        unboxed_view_c_type=view_c,
                        fn_param_idx=pidx,
                    )
                )
            elif self._param_is_const_ref(fdef.name, p):
                pc_type = self._c_val_type(p.ty)
                p_restr = " ZC_RESTRICT " if self._param_is_all_disjoint(fdef.name, pidx) else ""
                c_params.append(f"const {pc_type} *{p_restr}{pc_name}")
                param_vbs.append(
                    _VarBinding(
                        zc_name=p.name,
                        c_name=pc_name,
                        ty=p.ty,
                        mult=p.mult,
                        storage=dec,
                        is_any_array=False,
                        is_mut=False,
                        is_pointer_param=True,
                        fn_param_idx=pidx,
                    )
                )
            else:
                pc_type = self._c_val_type(p.ty)
                c_params.append(f"{pc_type} {pc_name}")
                param_vbs.append(
                    _VarBinding(
                        zc_name=p.name,
                        c_name=pc_name,
                        ty=p.ty,
                        mult=p.mult,
                        storage=dec,
                        is_any_array=isinstance(p.ty, VarArrayTy),
                        is_mut=p.is_mut,
                        fn_param_idx=pidx,
                    )
                )

        param_list_str = ", ".join(c_params) if c_params else "void"
        use_inline = (
            not self._cur_is_recursive
            and fdef.name != "main"
            and fdef.extern_abi is None
            and fdef.name not in self._first_class_fns
            and (
                (not fn_needs_env and len(fdef.body.stmts) <= 24)
                or (not self._fn_needs_local_region(fdef, fn_qr, fn_sc) and len(fdef.body.stmts) <= 8)
            )
        )
        inline_kw = "inline " if use_inline else ""
        noinline_kw = (
            "ZC_NOINLINE "
            if (fdef.name == "main" and not self.lib_mode and self.backend != "compcert")
            else ""
        )
        sig = f"ZC_MAYBE_UNUSED static {noinline_kw}{inline_kw}{ret_c} zc_fn_{_mangle_ident(fdef.name)}({param_list_str})"
        self._fn_protos.append(sig + ";")

        self._push_scope()
        if fn_needs_env:
            self._emit_line("(void)zc_env;")
        for vb in param_vbs:
            self._bind_var(vb)
            self._emit_line(f"(void){vb.c_name};")
            if isinstance(vb.ty, VarArrayTy) and vb.mult == Mult.ONE and vb.unboxed_view_mode is None and not vb.is_pointer_param:
                self._cleanup_stack[0].append(_ScopeCleanup(kind="any_arr", c_expr=vb.c_name))

        needs_reg = self._fn_needs_local_region(fdef, fn_qr, fn_sc)
        self._fn_caller_reg_var = None
        self._fn_region_var = None
        if needs_reg and fdef.name != "main":
            caller_var = self._fresh_tmp("caller_reg")
            fn_reg_var = self._fresh_tmp("fn_reg")
            self._fn_caller_reg_var = caller_var
            self._fn_region_var = fn_reg_var
            min_need = self._fn_static_lifo_bytes(fdef, fn_sc)
            div = 8 if self._cur_is_recursive else 2
            self._emit_line(f"uint32_t {caller_var} = zc_env->cur_region;")
            self._emit_line(f"uint32_t {fn_reg_var} = 0u;")
            self._emit_line(
                "{ uint32_t zc_avail = zc_env->rs->total_cap - zc_env->rs->reserved_bytes; "
                f"uint32_t zc_share = (zc_avail / {div}u) & ~31u; "
                f"uint32_t zc_min = {min_need}u; "
                "uint32_t zc_req = (zc_share >= zc_min) ? zc_share : ((zc_avail >= zc_min) ? zc_min : (zc_avail & ~31u)); "
                "zc_req = (zc_req + 31u) & ~31u; "
                "if (zc_req > zc_avail) zc_req = zc_avail & ~31u; "
                f"zc_rt_assert(zc_rstack_push(zc_env->rs, zc_req, &{fn_reg_var}) == ZC_RD_OK, \"fn region push\"); }}"
            )
            self._emit_line(f"zc_env->cur_region = {fn_reg_var};")
            self._cleanup_stack[0].append(
                _ScopeCleanup(kind="region", c_expr=fn_reg_var, extra=caller_var)
            )

        # Detect TCE/TRMC early so function-scope slice hoisting never pins reassigned params
        tce_ctx = self._analyze_fn_tce_trmc(fdef, finfo, param_vbs, needs_reg)

        # GCC <-> LLVM Gap Killer: hoist non-aliasing SliceTy params (guaranteed by E2012)
        # into function-scope `T * ZC_RESTRICT` pointer locals & `const int64_t` length locals
        # so GCC `tree-ssa-structalias` and Clang LLVM AA emit identical vectorized code!
        if tce_ctx is None:
            for pidx, vb in enumerate(param_vbs):
                if (
                    isinstance(vb.ty, SliceTy)
                    and vb.zc_name not in self._fn_mutated_var_names
                    and self._slice_has_typed_field(vb.ty.elem)
                    and self._param_is_all_disjoint(fdef.name, pidx)
                ):
                    elem_c = self._c_val_type(vb.ty.elem)
                    fp_ptr = self._fresh_tmp(f"sp_{_mangle_ident(vb.zc_name)}")
                    fl_len = self._fresh_tmp(f"sl_{_mangle_ident(vb.zc_name)}")
                    if vb.ty.is_mut:
                        self._emit_line(f"{elem_c} * ZC_RESTRICT {fp_ptr} = {vb.c_name}.typed;")
                    else:
                        self._emit_line(f"const {elem_c} * ZC_RESTRICT {fp_ptr} = {vb.c_name}.typed;")
                    self._emit_line(f"const int64_t {fl_len} = (int64_t){vb.c_name}.len;")
                    self._emit_line(f"(void){fp_ptr}; (void){fl_len};")
                    self._fn_hoisted_slices[vb.c_name] = (
                        fp_ptr,
                        fl_len,
                        elem_c,
                        vb.ty.is_mut,
                        id(self._scopes[0]),
                    )

        self._emit_fn_requires_contracts(fdef)

        # Static zero-malloc memoization (`#[memo(N)]` / `#[memo_ring(K)]`)
        memo_info = self._get_fn_memo_attr(fdef)
        if memo_info is not None and len(param_vbs) == 1:
            memo_kind, memo_cap = memo_info
            p0 = param_vbs[0]
            p0_c_ty = self._c_type(p0.ty)
            arg_c = self._fresh_tmp("memo_arg")
            val_tbl = self._fresh_tmp("memo_val")
            vis_tbl = self._fresh_tmp("memo_vis")
            p0_unsigned = is_unsigned_int_type(p0.ty)
            self._emit_line(f"const {p0_c_ty} {arg_c} = {p0.c_name};")
            if memo_kind == "memo":
                self._emit_line(f"static {ret_c} {val_tbl}[{memo_cap}];")
                self._emit_line(f"static uint8_t {vis_tbl}[{memo_cap}];")
                cond_guard = (
                    f"((uint64_t){arg_c} < UINT64_C({memo_cap}))"
                    if p0_unsigned
                    else f"({arg_c} >= 0 && (uint64_t){arg_c} < UINT64_C({memo_cap}))"
                )
                self._emit_line(f"if ({cond_guard} && {vis_tbl}[(size_t){arg_c}]) {{")
                self._indent += 1
                self._emit_all_cleanups_to_fn_root()
                self._emit_line(f"return {val_tbl}[(size_t){arg_c}];")
                self._indent -= 1
                self._emit_line("}")
                self._cur_memo_ctx = {
                    "kind": "memo",
                    "cap": memo_cap,
                    "arg_c": arg_c,
                    "cond_guard": cond_guard,
                    "val_tbl": val_tbl,
                    "vis_tbl": vis_tbl,
                    "root_scope_id": id(self._scopes[0]),
                }
            else:
                key_tbl = self._fresh_tmp("memo_key")
                slot_c = self._fresh_tmp("memo_slot")
                self._emit_line(f"static {p0_c_ty} {key_tbl}[{memo_cap}];")
                self._emit_line(f"static {ret_c} {val_tbl}[{memo_cap}];")
                self._emit_line(f"static uint8_t {vis_tbl}[{memo_cap}];")
                if (memo_cap & (memo_cap - 1)) == 0:
                    slot_expr = f"(size_t)((uint64_t){arg_c} & UINT64_C({memo_cap - 1}))"
                else:
                    slot_expr = f"(size_t)((uint64_t){arg_c} % UINT64_C({memo_cap}))"
                self._emit_line(f"size_t {slot_c} = {slot_expr};")
                self._emit_line(
                    f"if ({vis_tbl}[{slot_c}] && {key_tbl}[{slot_c}] == {arg_c}) {{"
                )
                self._indent += 1
                self._emit_all_cleanups_to_fn_root()
                self._emit_line(f"return {val_tbl}[{slot_c}];")
                self._indent -= 1
                self._emit_line("}")
                self._cur_memo_ctx = {
                    "kind": "memo_ring",
                    "cap": memo_cap,
                    "arg_c": arg_c,
                    "slot_c": slot_c,
                    "key_tbl": key_tbl,
                    "val_tbl": val_tbl,
                    "vis_tbl": vis_tbl,
                    "root_scope_id": id(self._scopes[0]),
                }

        # Certified Algebraic Recursion Lifting (Wave 6 Pillar 1 APA):
        # Unipotent O(1), 2-adic & F_p Chebyshev, Standard/Tropical M^n, Carleman, Riccati PGL_2, Rank-1 Monoid
        apa_plan = None
        if (
            memo_info is None
            and not needs_reg
            and not fdef.ensures
            and fdef.name != "main"
            and not self._block_has_vararray_or_region(fdef.body)
        ):
            apa_plan = analyze_fn_apa(
                fdef=fdef,
                finfo=finfo,
                param_c_names=[vb.c_name for vb in param_vbs],
                param_types=[vb.ty for vb in param_vbs],
                ret_ty=finfo.return_type,
                program_fns=self._all_fn_defs_by_name,
                tce_ctx=tce_ctx,
            )

        # Guaranteed O(1)-stack Tail-Call Elimination (TCE) & Tail-Recursion Modulo Associative Op (TRMC)
        if apa_plan is not None:
            self._apa_certs[fdef.name] = apa_plan.cert
            self._apa_helpers_needed.update(apa_plan.required_helpers)
            for apa_line in apa_plan.c_body_lines:
                self._emit_line(apa_line)
        elif tce_ctx is not None:
            tce_ctx["root_scope_id"] = id(self._scopes[0])
            self._cur_tce_ctx = tce_ctx
            if tce_ctx["mode"] == "trmc":
                acc_var = tce_ctx["acc_var"]
                init_val = "0" if tce_ctx["op"] == "+" else "1"
                self._emit_line(f"{ret_c} {acc_var} = ({ret_c}){init_val};")
                self._emit_line(f"/* [ZC TRMC] O(1)-stack accumulator loop (op: {tce_ctx['op']}) */")
            else:
                self._emit_line("/* [ZC TCE] O(1)-stack tail-call loop */")
            self._emit_line("for (;;) {")
            self._indent += 1
            self._emit_line(f"{tce_ctx['loop_label']}:;")
            self._emit_tce_tail_block(fdef.body, is_root=True)
            self._indent -= 1
            self._emit_line("}")
            self._cur_tce_ctx = None
        else:
            body_val = self._emit_block_expr(
                fdef.body,
                expect_unit=is_unit_or_void(finfo.return_type),
                return_target_ty=finfo.return_type if not is_unit_or_void(finfo.return_type) else None,
            )
            if not self._block_definitely_returns(fdef.body):
                if is_unit_or_void(finfo.return_type):
                    self._emit_fn_ensures_contracts(fdef, None, UNIT_TY)
                    self._emit_all_cleanups_to_fn_root()
                    self._emit_line("return;")
                else:
                    ret_tmp = self._fresh_tmp("ret")
                    self._emit_line(f"{ret_c} {ret_tmp} = {body_val};")
                    self._emit_fn_ensures_contracts(fdef, ret_tmp, finfo.return_type)
                    self._emit_memo_store(ret_tmp)
                    self._emit_all_cleanups_to_fn_root()
                    self._emit_line(f"return {ret_tmp};")

        self._cur_memo_ctx = None
        self._pop_scope(emit_cleanup=False)
        fn_def_c = sig + " {\n" + "\n".join(self._stmts) + "\n}"
        self._fn_defs.append(f"{fn_line_dir}\n{fn_def_c}" if fn_line_dir else fn_def_c)

    @staticmethod
    def _get_fn_memo_attr(fdef: FnDef) -> Optional[Tuple[str, int]]:
        for a in fdef.attrs:
            if a.name in ("memo", "memo_ring") and len(a.args) == 1 and isinstance(a.args[0].value, int):
                return (a.name, a.args[0].value)
        return None

    def _get_fn_hoisted_slice(self, c_name: str) -> Optional[Tuple[str, str, str, bool]]:
        entry = self._fn_hoisted_slices.get(c_name)
        if entry is None or not self._scopes or id(self._scopes[0]) != entry[4]:
            return None
        return (entry[0], entry[1], entry[2], entry[3])

    def _active_tce_ctx(self) -> Optional[Dict[str, Any]]:
        tce = self._cur_tce_ctx
        if tce is None or not self._scopes or id(self._scopes[0]) != tce.get("root_scope_id"):
            return None
        return tce

    def _emit_memo_store(self, ret_tmp: str) -> None:
        m = self._cur_memo_ctx
        if m is None or not self._scopes or id(self._scopes[0]) != m.get("root_scope_id"):
            return
        if m["kind"] == "memo":
            self._emit_line(f"if ({_strip_outer_parens(m['cond_guard'])}) {{")
            self._indent += 1
            self._emit_line(f"{m['val_tbl']}[(size_t){m['arg_c']}] = {ret_tmp};")
            self._emit_line(f"{m['vis_tbl']}[(size_t){m['arg_c']}] = 1u;")
            self._indent -= 1
            self._emit_line("}")
        else:
            self._emit_line(f"{m['key_tbl']}[{m['slot_c']}] = {m['arg_c']};")
            self._emit_line(f"{m['val_tbl']}[{m['slot_c']}] = {ret_tmp};")
            self._emit_line(f"{m['vis_tbl']}[{m['slot_c']}] = 1u;")

    def _is_self_call_expr(self, expr: Optional[Expr], fn_name: str) -> bool:
        if not isinstance(expr, CallExpr):
            return False
        ct = self.tc.call_targets.get(id(expr))
        return ct is not None and ct.kind == "fn" and ct.name == fn_name

    def _expr_has_self_call(self, expr: Optional[Expr], fn_name: str) -> bool:
        if expr is None:
            return False
        if self._is_self_call_expr(expr, fn_name):
            return True
        if isinstance(expr, CallExpr):
            return self._expr_has_self_call(expr.callee, fn_name) or any(
                self._expr_has_self_call(a, fn_name) for a in expr.args
            )
        if isinstance(expr, Block):
            return any(self._stmt_has_self_call(s, fn_name) for s in expr.stmts) or self._expr_has_self_call(
                expr.tail_expr, fn_name
            )
        if isinstance(expr, (RegionExpr, RawBlockExpr)):
            return self._expr_has_self_call(expr.body, fn_name)
        if isinstance(expr, IfExpr):
            return (
                any(self._expr_has_self_call(ci.init, fn_name) for ci in expr.cond_inits)
                or self._expr_has_self_call(expr.cond, fn_name)
                or self._expr_has_self_call(expr.then_block, fn_name)
                or self._expr_has_self_call(expr.else_branch, fn_name)
            )
        if isinstance(expr, TernaryExpr):
            return (
                self._expr_has_self_call(expr.cond, fn_name)
                or self._expr_has_self_call(expr.then_expr, fn_name)
                or self._expr_has_self_call(expr.else_expr, fn_name)
            )
        if isinstance(expr, MatchExpr):
            return self._expr_has_self_call(expr.scrutinee, fn_name) or any(
                self._expr_has_self_call(a.body, fn_name) for a in expr.arms
            )
        if isinstance(expr, BinExpr):
            return self._expr_has_self_call(expr.left, fn_name) or self._expr_has_self_call(expr.right, fn_name)
        if isinstance(expr, ChainedCmpExpr):
            return any(self._expr_has_self_call(opnd, fn_name) for opnd in expr.operands)
        if isinstance(expr, UnaryExpr):
            return self._expr_has_self_call(expr.operand, fn_name)
        if isinstance(expr, CastExpr):
            return self._expr_has_self_call(expr.expr, fn_name)
        if isinstance(expr, IndexExpr):
            return self._expr_has_self_call(expr.target, fn_name) or self._expr_has_self_call(expr.index, fn_name)
        if isinstance(expr, SubSliceExpr):
            return (
                self._expr_has_self_call(expr.target, fn_name)
                or self._expr_has_self_call(expr.start, fn_name)
                or self._expr_has_self_call(expr.end, fn_name)
            )
        if isinstance(expr, (FieldExpr, TupleIndexExpr)):
            return self._expr_has_self_call(expr.target, fn_name)
        if isinstance(expr, (TupleExpr, ArrayLitExpr, VarArrayLitExpr)):
            return any(self._expr_has_self_call(el, fn_name) for el in expr.elems)
        if isinstance(expr, StructLitExpr):
            return any(self._expr_has_self_call(fe, fn_name) for _, fe in expr.fields)
        if isinstance(expr, TryExpr):
            return self._expr_has_self_call(expr.expr, fn_name)
        return False

    def _stmt_has_self_call(self, st: Stmt, fn_name: str) -> bool:
        if isinstance(st, LetStmt):
            return self._expr_has_self_call(st.init, fn_name)
        if isinstance(st, AssignStmt):
            return self._expr_has_self_call(st.target, fn_name) or self._expr_has_self_call(st.value, fn_name)
        if isinstance(st, ReturnStmt):
            return self._expr_has_self_call(st.value, fn_name)
        if isinstance(st, BlockYieldStmt):
            return self._expr_has_self_call(st.value, fn_name)
        if isinstance(st, ExprStmt):
            return self._expr_has_self_call(st.expr, fn_name)
        if isinstance(st, WhileStmt):
            return (
                any(self._expr_has_self_call(ci.init, fn_name) for ci in st.cond_inits)
                or self._expr_has_self_call(st.cond, fn_name)
                or self._expr_has_self_call(st.body, fn_name)
            )
        if isinstance(st, (ForStmt, ParForStmt)):
            return (
                self._expr_has_self_call(st.start, fn_name)
                or self._expr_has_self_call(st.end, fn_name)
                or self._expr_has_self_call(st.body, fn_name)
            )
        return False

    def _expr_is_trmc_pure(self, expr: Expr, fn_name: str, *, allow_index: bool = True) -> bool:
        """True iff `expr` is side-effect-free and contains no self-call (safe to hoist before recursive step)."""
        if isinstance(expr, (LitExpr, IdentExpr, SizeofExpr)):
            return True
        if isinstance(expr, CastExpr):
            return self._expr_is_trmc_pure(expr.expr, fn_name, allow_index=allow_index)
        if isinstance(expr, UnaryExpr):
            return self._expr_is_trmc_pure(expr.operand, fn_name, allow_index=allow_index)
        if isinstance(expr, BinExpr):
            return self._expr_is_trmc_pure(expr.left, fn_name, allow_index=allow_index) and self._expr_is_trmc_pure(
                expr.right, fn_name, allow_index=allow_index
            )
        if isinstance(expr, (FieldExpr, TupleIndexExpr)):
            if not allow_index:
                return False
            return self._expr_is_trmc_pure(expr.target, fn_name, allow_index=allow_index)
        if isinstance(expr, IndexExpr):
            if not allow_index:
                return False
            return self._expr_is_trmc_pure(expr.target, fn_name, allow_index=allow_index) and self._expr_is_trmc_pure(
                expr.index, fn_name, allow_index=allow_index
            )
        if isinstance(expr, TernaryExpr):
            return (
                self._expr_is_trmc_pure(expr.cond, fn_name, allow_index=allow_index)
                and self._expr_is_trmc_pure(expr.then_expr, fn_name, allow_index=allow_index)
                and self._expr_is_trmc_pure(expr.else_expr, fn_name, allow_index=allow_index)
            )
        return False

    def _block_has_vararray_or_region(self, node: object) -> bool:
        if isinstance(node, (VarArrayNewExpr, VarArrayLitExpr, RegionExpr)):
            return True
        if isinstance(node, Block):
            return any(self._block_has_vararray_or_region(s) for s in node.stmts) or (
                node.tail_expr is not None and self._block_has_vararray_or_region(node.tail_expr)
            )
        if isinstance(node, LetStmt):
            return node.init is not None and self._block_has_vararray_or_region(node.init)
        if isinstance(node, AssignStmt):
            return self._block_has_vararray_or_region(node.value)
        if isinstance(node, ReturnStmt):
            return node.value is not None and self._block_has_vararray_or_region(node.value)
        if isinstance(node, ExprStmt):
            return self._block_has_vararray_or_region(node.expr)
        if isinstance(node, IfExpr):
            return (
                self._block_has_vararray_or_region(node.then_block)
                or (node.else_branch is not None and self._block_has_vararray_or_region(node.else_branch))
            )
        if isinstance(node, MatchExpr):
            return any(self._block_has_vararray_or_region(a.body) for a in node.arms)
        if isinstance(node, (WhileStmt, ForStmt, ParForStmt)):
            return self._block_has_vararray_or_region(node.body)
        return False

    def _analyze_fn_tce_trmc(
        self,
        fdef: FnDef,
        finfo: FnTypeInfo,
        param_vbs: List[_VarBinding],
        needs_reg: bool,
    ) -> Optional[Dict[str, Any]]:
        """Detect guaranteed O(1)-stack TCE or associative-op TRMC eligibility."""
        if (
            not self._cur_is_recursive
            or self._get_fn_memo_attr(fdef) is not None
            or needs_reg
            or fdef.ensures
            or fdef.name == "main"
            or self._block_has_vararray_or_region(fdef.body)
        ):
            return None

        fn_name = fdef.name
        ret_ty = finfo.return_type
        ret_is_void = is_unit_or_void(ret_ty)
        ret_is_int = is_int_type(ret_ty)

        tail_calls: List[CallExpr] = []
        tail_call_ids: Set[int] = set()
        tail_stmt_ids: Set[int] = set()
        trmc_map: Dict[int, Tuple[str, Expr, CallExpr]] = {}
        trmc_ops: Set[str] = set()
        has_nontail_self_call = False
        has_match_in_tail = False

        # TRMC hoists the step operand BEFORE the recursive call: disallow `IndexExpr`/`FieldExpr`
        # if the function has mutable reference/slice/pointer parameters that the recursive call can mutate!
        trmc_allow_index = not any(
            p.by_ref or p.is_mut or isinstance(p.ty, PtrTy) or (isinstance(p.ty, SliceTy) and p.ty.is_mut)
            for p in finfo.params
        )

        def _check_tail_expr(e: Expr) -> None:
            nonlocal has_nontail_self_call, has_match_in_tail
            if self._is_self_call_expr(e, fn_name):
                assert isinstance(e, CallExpr)
                if any(self._expr_has_self_call(a, fn_name) for a in e.args):
                    has_nontail_self_call = True
                    return
                tail_calls.append(e)
                tail_call_ids.add(id(e))
                return
            if ret_is_int and isinstance(e, BinExpr) and e.op in ("+", "*"):
                if (
                    self._is_self_call_expr(e.right, fn_name)
                    and self._expr_is_trmc_pure(e.left, fn_name, allow_index=trmc_allow_index)
                    and not any(self._expr_has_self_call(a, fn_name) for a in e.right.args)  # type: ignore[union-attr]
                ):
                    trmc_map[id(e)] = (e.op, e.left, e.right)  # type: ignore[assignment]
                    trmc_ops.add(e.op)
                    tail_calls.append(e.right)  # type: ignore[arg-type]
                    return
                if (
                    self._is_self_call_expr(e.left, fn_name)
                    and self._expr_is_trmc_pure(e.right, fn_name, allow_index=trmc_allow_index)
                    and not any(self._expr_has_self_call(a, fn_name) for a in e.left.args)  # type: ignore[union-attr]
                ):
                    trmc_map[id(e)] = (e.op, e.right, e.left)  # type: ignore[assignment]
                    trmc_ops.add(e.op)
                    tail_calls.append(e.left)  # type: ignore[arg-type]
                    return
            if isinstance(e, IfExpr):
                if any(self._expr_has_self_call(ci.init, fn_name) for ci in e.cond_inits) or self._expr_has_self_call(
                    e.cond, fn_name
                ):
                    has_nontail_self_call = True
                    return
                _check_block(e.then_block, in_tail=True)
                if isinstance(e.else_branch, Block):
                    _check_block(e.else_branch, in_tail=True)
                elif e.else_branch is not None:
                    _check_tail_expr(e.else_branch)
                return
            if isinstance(e, TernaryExpr):
                if self._expr_has_self_call(e.cond, fn_name):
                    has_nontail_self_call = True
                    return
                _check_tail_expr(e.then_expr)
                _check_tail_expr(e.else_expr)
                return
            if isinstance(e, Block):
                _check_block(e, in_tail=True)
                return
            if isinstance(e, MatchExpr):
                has_match_in_tail = True
                if self._expr_has_self_call(e.scrutinee, fn_name):
                    has_nontail_self_call = True
                    return
                for arm in e.arms:
                    if isinstance(arm.body, Block):
                        _check_block(arm.body, in_tail=True)
                    else:
                        _check_tail_expr(arm.body)
                return
            if self._expr_has_self_call(e, fn_name):
                has_nontail_self_call = True

        def _check_stmt(st: Stmt, *, is_last_in_tail_block: bool) -> None:
            nonlocal has_nontail_self_call
            if isinstance(st, ReturnStmt):
                if st.value is not None:
                    _check_tail_expr(st.value)
                return
            if isinstance(st, ExprStmt):
                if is_last_in_tail_block and ret_is_void and self._is_self_call_expr(st.expr, fn_name):
                    assert isinstance(st.expr, CallExpr)
                    if any(self._expr_has_self_call(a, fn_name) for a in st.expr.args):
                        has_nontail_self_call = True
                        return
                    tail_calls.append(st.expr)
                    tail_call_ids.add(id(st.expr))
                    tail_stmt_ids.add(id(st))
                    return
                if isinstance(st.expr, IfExpr):
                    if any(self._expr_has_self_call(ci.init, fn_name) for ci in st.expr.cond_inits) or self._expr_has_self_call(
                        st.expr.cond, fn_name
                    ):
                        has_nontail_self_call = True
                        return
                    branch_tail = is_last_in_tail_block and ret_is_void
                    _check_block(st.expr.then_block, in_tail=branch_tail)
                    if isinstance(st.expr.else_branch, Block):
                        _check_block(st.expr.else_branch, in_tail=branch_tail)
                    elif st.expr.else_branch is not None:
                        _check_stmt(ExprStmt(st.expr.else_branch, st.expr.else_branch.span), is_last_in_tail_block=branch_tail)
                    return
                if isinstance(st.expr, Block):
                    _check_block(st.expr, in_tail=(is_last_in_tail_block and ret_is_void))
                    return
                if isinstance(st.expr, MatchExpr):
                    if self._expr_has_self_call(st.expr.scrutinee, fn_name):
                        has_nontail_self_call = True
                        return
                    branch_tail = is_last_in_tail_block and ret_is_void
                    for arm in st.expr.arms:
                        if isinstance(arm.body, Block):
                            _check_block(arm.body, in_tail=branch_tail)
                        elif branch_tail and self._is_self_call_expr(arm.body, fn_name):
                            has_nontail_self_call = True
                        elif self._expr_has_self_call(arm.body, fn_name):
                            has_nontail_self_call = True
                    return
                if self._expr_has_self_call(st.expr, fn_name):
                    has_nontail_self_call = True
                return
            if isinstance(st, (WhileStmt, ForStmt, ParForStmt)):
                # Return statements inside loops are still in tail position!
                if isinstance(st, WhileStmt) and (
                    any(self._expr_has_self_call(ci.init, fn_name) for ci in st.cond_inits)
                    or self._expr_has_self_call(st.cond, fn_name)
                ):
                    has_nontail_self_call = True
                    return
                if isinstance(st, (ForStmt, ParForStmt)) and (
                    self._expr_has_self_call(st.start, fn_name) or self._expr_has_self_call(st.end, fn_name)
                ):
                    has_nontail_self_call = True
                    return
                _check_block(st.body, in_tail=False)
                return
            if self._stmt_has_self_call(st, fn_name):
                has_nontail_self_call = True

        def _check_block(blk: Block, *, in_tail: bool) -> None:
            n = len(blk.stmts)
            for idx, st in enumerate(blk.stmts):
                is_last = in_tail and blk.tail_expr is None and (idx == n - 1)
                _check_stmt(st, is_last_in_tail_block=is_last)
            if blk.tail_expr is not None:
                if in_tail:
                    _check_tail_expr(blk.tail_expr)
                elif isinstance(blk.tail_expr, (IfExpr, Block, MatchExpr)):
                    _check_stmt(
                        ExprStmt(blk.tail_expr, blk.tail_expr.span),
                        is_last_in_tail_block=False,
                    )
                elif self._expr_has_self_call(blk.tail_expr, fn_name):
                    nonlocal has_nontail_self_call
                    has_nontail_self_call = True

        _check_block(fdef.body, in_tail=True)

        if not tail_calls:
            return None
        # Avoid expression-style MatchExpr tail rewriting unless it uses explicit returns
        if has_match_in_tail and fdef.body.tail_expr is not None:
            return None

        # Collect local `let` names that shadow any parameter so eligibility matches codegen!
        shadowed_param_names: Set[str] = set()
        def _collect_shadows(node: object) -> None:
            if isinstance(node, Block):
                for s in node.stmts:
                    _collect_shadows(s)
                if node.tail_expr is not None:
                    _collect_shadows(node.tail_expr)
            elif isinstance(node, LetStmt):
                if isinstance(node.bind, IdentBind):
                    shadowed_param_names.add(node.bind.name)
            elif isinstance(node, IfExpr):
                _collect_shadows(node.then_block)
                if node.else_branch is not None:
                    _collect_shadows(node.else_branch)
            elif isinstance(node, (WhileStmt, ForStmt, ParForStmt)):
                _collect_shadows(node.body)
        _collect_shadows(fdef.body)

        # Verify every parameter modified across tail calls is safely reassignable in C
        for tc_call in tail_calls:
            if len(tc_call.args) != len(param_vbs):
                return None
            for vb, arg in zip(param_vbs, tc_call.args):
                if isinstance(arg, IdentExpr) and arg.name == vb.zc_name and vb.zc_name not in shadowed_param_names:
                    continue  # Invariant unshadowed param: zero reassignment needed!
                if (
                    vb.is_fixed_array_ptr
                    or vb.is_pointer_param
                    or vb.is_any_array
                    or vb.unboxed_view_mode is not None
                    or isinstance(vb.ty, (VarArrayTy, FixedArrayTy))
                    or self._type_contains_vararray(vb.ty)
                ):
                    return None

        # Determine mode: pure TCE vs TRMC vs partial TCE
        if not trmc_map:
            # Pure TCE or partial TCE (e.g. qsort tail branch) — both sound!
            return {
                "mode": "tce",
                "op": None,
                "acc_var": None,
                "loop_label": self._fresh_tmp("zc_tce_loop"),
                "param_vbs": param_vbs,
                "tail_call_ids": tail_call_ids,
                "tail_stmt_ids": tail_stmt_ids,
                "trmc_map": {},
            }

        if not has_nontail_self_call and len(trmc_ops) == 1 and ret_is_int:
            op = next(iter(trmc_ops))
            return {
                "mode": "trmc",
                "op": op,
                "acc_var": self._fresh_tmp("trmc_acc"),
                "loop_label": self._fresh_tmp("zc_tce_loop"),
                "param_vbs": param_vbs,
                "tail_call_ids": tail_call_ids,
                "tail_stmt_ids": tail_stmt_ids,
                "trmc_map": trmc_map,
            }

        return None

    def _emit_tce_param_update_and_jump(
        self, call_expr: CallExpr, *, trmc_step: Optional[Tuple[str, Expr]] = None
    ) -> None:
        tce = self._cur_tce_ctx
        assert tce is not None
        param_vbs: List[_VarBinding] = tce["param_vbs"]
        ret_c = self._c_type(self._cur_ret_type)

        step_tmp: Optional[str] = None
        if trmc_step is not None:
            op, step_expr = trmc_step
            step_val = self._emit_expr(step_expr)
            step_tmp = self._fresh_tmp("trmc_step")
            self._emit_line(f"{ret_c} {step_tmp} = {step_val};")

        # Evaluate all changed arguments into temporaries first (parallel assignment semantics!)
        updates: List[Tuple[str, str]] = []
        for vb, arg in zip(param_vbs, call_expr.args):
            if isinstance(arg, IdentExpr) and arg.name == vb.zc_name:
                # Ensure `vb.zc_name` isn't shadowed by an inner local
                cur_vb = self._lookup_var(arg.name)
                if cur_vb is not None and cur_vb.c_name == vb.c_name:
                    continue
            if isinstance(vb.ty, SliceTy):
                arg_c = self._emit_buf_as_slice(arg, vb.ty, target_c_type=vb.slice_c_type)
                arg_ty_c = vb.slice_c_type if vb.slice_c_type is not None else self._c_type(vb.ty)
            else:
                arg_c = self._emit_expr(arg)
                arg_ty_c = self._c_val_type(vb.ty)
            ntmp = self._fresh_tmp("tce_arg")
            self._emit_line(f"{arg_ty_c} {ntmp} = {arg_c};")
            updates.append((vb.c_name, ntmp))

        if trmc_step is not None and step_tmp is not None:
            op, _ = trmc_step
            acc_var = tce["acc_var"]
            self._emit_line(f"{acc_var} = ({ret_c})({acc_var} {op} {step_tmp});")

        for p_c_name, ntmp in updates:
            self._emit_line(f"{p_c_name} = {ntmp};")

        self._emit_cleanups_down_to(1)
        self._emit_line(f"goto {tce['loop_label']};")

    def _emit_tce_tail_expr(self, expr: Expr) -> None:
        tce = self._cur_tce_ctx
        assert tce is not None
        ret_ty = self._cur_ret_type
        ret_c = self._c_type(ret_ty)
        if id(expr) in tce["tail_call_ids"]:
            assert isinstance(expr, CallExpr)
            self._emit_tce_param_update_and_jump(expr)
            return
        if id(expr) in tce["trmc_map"]:
            op, step_expr, call_expr = tce["trmc_map"][id(expr)]
            self._emit_tce_param_update_and_jump(call_expr, trmc_step=(op, step_expr))
            return
        if isinstance(expr, Block):
            self._emit_tce_tail_block(expr, is_root=False)
            return
        if isinstance(expr, IfExpr):
            self._push_scope()
            for ci in expr.cond_inits:
                self._emit_cond_init(ci)
            cond_c = self._emit_expr(expr.cond)
            self._emit_line(f"if ({_strip_outer_parens(cond_c)}) {{")
            self._indent += 1
            self._emit_tce_tail_block(expr.then_block, is_root=False)
            self._indent -= 1
            if expr.else_branch is not None:
                self._emit_line("} else {")
                self._indent += 1
                if isinstance(expr.else_branch, Block):
                    self._emit_tce_tail_block(expr.else_branch, is_root=False)
                else:
                    self._emit_tce_tail_expr(expr.else_branch)
                self._indent -= 1
            self._emit_line("}")
            self._pop_scope(emit_cleanup=True)
            return
        if isinstance(expr, TernaryExpr):
            cond_c = self._emit_expr(expr.cond)
            self._emit_line(f"if ({_strip_outer_parens(cond_c)}) {{")
            self._indent += 1
            self._emit_tce_tail_expr(expr.then_expr)
            self._indent -= 1
            self._emit_line("} else {")
            self._indent += 1
            self._emit_tce_tail_expr(expr.else_expr)
            self._indent -= 1
            self._emit_line("}")
            return
        # Base-case expression return
        if is_unit_or_void(ret_ty):
            v = self._emit_expr(expr)
            if v != "0u":
                self._emit_line(f"(void)({v});")
            self._emit_all_cleanups_to_fn_root()
            self._emit_line("return;")
            return
        if isinstance(ret_ty, SliceTy):
            val = self._emit_buf_as_slice(expr, ret_ty)
        elif isinstance(ret_ty, FixedArrayTy):
            val = self._emit_fixed_array_value(expr, ret_ty)
        else:
            val = self._emit_expr(expr)
        ret_tmp = self._fresh_tmp("ret")
        self._emit_line(f"{ret_c} {ret_tmp} = {val};")
        if tce["mode"] == "trmc":
            self._emit_line(f"{ret_tmp} = ({ret_c})({tce['acc_var']} {tce['op']} {ret_tmp});")
        self._emit_all_cleanups_to_fn_root()
        self._emit_line(f"return {ret_tmp};")

    def _emit_tce_tail_block(self, block: Block, *, is_root: bool) -> None:
        self._push_scope()
        for st in block.stmts:
            self._emit_stmt(st)
        if block.tail_expr is not None:
            self._emit_tce_tail_expr(block.tail_expr)
            self._pop_scope(emit_cleanup=False)
        else:
            self._pop_scope(emit_cleanup=not self._block_exits_beyond(block, set()))
        if is_root and is_unit_or_void(self._cur_ret_type) and not self._block_definitely_returns(block):
            self._emit_all_cleanups_to_fn_root()
            self._emit_line("return;")

    @staticmethod
    def _block_definitely_returns(block: Block) -> bool:
        for st in block.stmts:
            if isinstance(st, ReturnStmt):
                return True
        if block.tail_expr is not None:
            if isinstance(block.tail_expr, Block):
                return _C11Codegen._block_definitely_returns(block.tail_expr)
            if isinstance(block.tail_expr, (RegionExpr, RawBlockExpr)):
                return _C11Codegen._block_definitely_returns(block.tail_expr.body)
            if isinstance(block.tail_expr, IfExpr) and block.tail_expr.else_branch is not None:
                if isinstance(block.tail_expr.else_branch, Block):
                    return _C11Codegen._block_definitely_returns(
                        block.tail_expr.then_block
                    ) and _C11Codegen._block_definitely_returns(block.tail_expr.else_branch)
        return False

    def _block_exits_beyond(self, block: Block, internal_blocks: Set[int]) -> bool:
        """True iff `block` unconditionally transfers control outside all blocks in `internal_blocks`."""
        for st in block.stmts:
            if isinstance(st, (ReturnStmt, BreakStmt, ContinueStmt)):
                return True
            if isinstance(st, BlockYieldStmt):
                tid = self.tc.block_yield_targets.get(id(st))
                if tid is None or tid not in internal_blocks:
                    return True
            elif isinstance(st, ExprStmt):
                if self._expr_exits_beyond(st.expr, internal_blocks):
                    return True
        if block.tail_expr is not None:
            return self._expr_exits_beyond(block.tail_expr, internal_blocks)
        return False

    def _expr_exits_beyond(self, expr: Expr, internal_blocks: Set[int]) -> bool:
        if isinstance(expr, Block):
            return self._block_exits_beyond(expr, internal_blocks | {id(expr)})
        if isinstance(expr, (RegionExpr, RawBlockExpr)):
            return self._block_exits_beyond(expr.body, internal_blocks | {id(expr.body)})
        if isinstance(expr, IfExpr) and expr.else_branch is not None:
            t_exits = self._block_exits_beyond(expr.then_block, internal_blocks | {id(expr.then_block)})
            e_exits = self._expr_exits_beyond(expr.else_branch, internal_blocks)
            return t_exits and e_exits
        return False

    def _block_definitely_exits(self, block: Block) -> bool:
        """True if `block` unconditionally terminates past `block` via `return`, `break`, `continue`, or outer `=> :lbl`."""
        return self._block_exits_beyond(block, {id(block)})

    # ------------------------------------------------------------------
    # VarArray Conversion & Move Helpers
    # ------------------------------------------------------------------

    @classmethod
    def _type_contains_vararray(cls, ty: Type) -> bool:
        if isinstance(ty, VarArrayTy):
            return True
        if isinstance(ty, OptionTy):
            return cls._type_contains_vararray(ty.elem)
        if isinstance(ty, ResultTy):
            return cls._type_contains_vararray(ty.ok) or cls._type_contains_vararray(ty.err)
        return False

    def _emit_invalidate_opt_res_vararray(self, expr: Expr, ty: Type) -> None:
        if not isinstance(expr, IdentExpr):
            return
        vb = self._lookup_var(expr.name)
        if vb is None or vb.is_pointer_param:
            return
        if isinstance(ty, OptionTy) and isinstance(ty.elem, VarArrayTy):
            self._emit_line(f"{vb.c_name}.is_some = false;")
        elif isinstance(ty, ResultTy):
            if isinstance(ty.ok, VarArrayTy):
                self._emit_line(f"if ({vb.c_name}.is_ok) {{ {vb.c_name}.u.ok.kind = ZC_RT_ARR_NONE; }}")
            if isinstance(ty.err, VarArrayTy):
                self._emit_line(f"if (!{vb.c_name}.is_ok) {{ {vb.c_name}.u.err.kind = ZC_RT_ARR_NONE; }}")

    def _emit_vararray_as_any(self, expr: Expr, *, invalidate_src: bool) -> str:
        """Convert any `VarArray<T>` expression into a `ZcRtAnyArray` value."""
        if isinstance(expr, (VarArrayNewExpr, VarArrayLitExpr)) or (
            isinstance(expr, ArrayLitExpr) and isinstance(self.tc.type_of(expr), VarArrayTy)
        ):
            va_ty = self.tc.type_of(expr)
            assert isinstance(va_ty, VarArrayTy)
            elem_c = self._c_val_type(va_ty.elem)
            lifo_tmp = self._fresh_tmp("lifo_any")
            if (
                self._fn_caller_reg_var is not None
                and self._fn_region_var is not None
                and self._cur_ret_type is not None
                and self._type_contains_vararray(self._cur_ret_type)
            ):
                reg_expr = (
                    f"((zc_env->cur_region == {self._fn_region_var}) "
                    f"? {self._fn_caller_reg_var} : zc_env->cur_region)"
                )
            else:
                reg_expr = "zc_env->cur_region"
            if isinstance(expr, VarArrayNewExpr):
                cap_val = self._emit_expr(expr.cap)
                init_elems: List[str] = []
            else:
                init_elems = [self._emit_expr(e) for e in expr.elems]
                cap_val = str(len(init_elems))
            self._emit_line(f"ZcRtLifoArray {lifo_tmp} = {{0}};")
            self._emit_line(
                f"zc_rt_lifo_init(&{lifo_tmp}, zc_env->rs, {reg_expr}, (uint32_t)({cap_val}), (uint32_t)sizeof({elem_c}));"
            )
            for el in init_elems:
                etmp = self._fresh_tmp("el")
                self._emit_line(f"{elem_c} {etmp} = {el};")
                self._emit_line(f"zc_rt_lifo_push(&{lifo_tmp}, &{etmp});")
            tmp = self._fresh_tmp("any")
            self._emit_line(f"ZcRtAnyArray {tmp} = zc_rt_any_from_lifo({lifo_tmp});")
            return tmp

        if isinstance(expr, IdentExpr):
            vb = self._lookup_var(expr.name)
            if vb is not None and isinstance(vb.ty, VarArrayTy):
                if vb.is_any_array:
                    tmp = self._fresh_tmp("any")
                    src_expr = f"(*{vb.c_name})" if vb.is_pointer_param else vb.c_name
                    self._emit_line(f"ZcRtAnyArray {tmp} = {src_expr};")
                    if invalidate_src and not vb.is_pointer_param:
                        self._emit_line(f"{vb.c_name}.kind = ZC_RT_ARR_NONE;")
                    return tmp

                sc_cls = vb.storage.storage_class if vb.storage else StorageClass.LIFO
                src_expr = f"(*{vb.c_name})" if vb.is_pointer_param else vb.c_name
                tmp = self._fresh_tmp("any")
                conv_fn = {
                    StorageClass.LIFO: "zc_rt_any_from_lifo",
                    StorageClass.BIPOLAR: "zc_rt_any_from_bip",
                    StorageClass.BIPOLAR_LANE: "zc_rt_any_from_mb",
                    StorageClass.RING: "zc_rt_any_from_ring",
                    StorageClass.PACKED_COMPACT: "zc_rt_any_from_pack",
                    StorageClass.VM_LANE: "zc_rt_any_from_vm",
                }[sc_cls]
                self._emit_line(f"ZcRtAnyArray {tmp} = {conv_fn}({src_expr});")
                if invalidate_src and not vb.is_pointer_param:
                    self._emit_invalidate_native_vararray(vb)
                return tmp

        return self._emit_expr(expr)

    def _emit_invalidate_native_vararray(self, vb: _VarBinding) -> None:
        sc_cls = vb.storage.storage_class if vb.storage else StorageClass.LIFO
        if sc_cls == StorageClass.LIFO:
            self._emit_line(f"{vb.c_name}.cur.active = 0u;")
        elif sc_cls in (StorageClass.BIPOLAR, StorageClass.BIPOLAR_LANE):
            self._emit_line(f"{vb.c_name}.live = false;")
        elif sc_cls == StorageClass.PACKED_COMPACT:
            self._emit_line(f"{vb.c_name}.h = zc_pack_handle_null();")
        elif sc_cls == StorageClass.VM_LANE:
            self._emit_line(f"{vb.c_name}.node_ref = zc_vm_ref_null();")

    def _emit_buf_as_slice(
        self,
        expr: Expr,
        target_ty: SliceTy,
        target_c_type: Optional[str] = None,
    ) -> str:
        """Convert `[T; N]`, contiguous `VarArray<T>`, or `Slice<T>`/`MutSlice<T>` into an unboxed slice."""
        c_ty = target_c_type if target_c_type is not None else self._c_type(target_ty)
        src_ty = self.tc.type_of(expr)
        ptr_cast = "uint8_t *" if target_ty.is_mut else "const uint8_t *"

        has_typed_f = self._slice_has_typed_field(target_ty.elem)
        if isinstance(expr, BytesLitExpr):
            bname = self._intern_bytes_literal(expr.value)
            tmp = self._fresh_tmp("bsl")
            typed_init = f", .typed = {bname}" if has_typed_f else ""
            self._emit_line(
                f"{c_ty} {tmp} = {{ .data = {bname}{typed_init}, .len = {len(expr.value)}u }};"
            )
            return tmp
        if isinstance(src_ty, SliceTy):
            if isinstance(expr, IdentExpr):
                vb = self._lookup_var(expr.name)
                assert vb is not None
                src_ref = f"(*{vb.c_name})" if vb.is_pointer_param else vb.c_name
                src_c_ty = vb.slice_c_type if vb.slice_c_type is not None else self._c_type(src_ty)
                if src_c_ty == c_ty and src_ty.is_mut == target_ty.is_mut:
                    return src_ref
                tmp = self._fresh_tmp("sl")
                typed_init = f", .typed = {src_ref}.typed" if has_typed_f else ""
                self._emit_line(
                    f"{c_ty} {tmp} = {{ .data = {src_ref}.data{typed_init}, .len = {src_ref}.len }};"
                )
                return tmp
            s_val = self._emit_expr(expr)
            if src_ty == target_ty and c_ty == self._c_type(target_ty):
                return s_val
            stmp = self._fresh_tmp("slsrc")
            self._emit_line(f"{self._c_type(src_ty)} {stmp} = {s_val};")
            tmp = self._fresh_tmp("sl")
            typed_init = f", .typed = {stmp}.typed" if has_typed_f else ""
            self._emit_line(
                f"{c_ty} {tmp} = {{ .data = {stmp}.data{typed_init}, .len = {stmp}.len }};"
            )
            return tmp

        if isinstance(src_ty, FixedArrayTy):
            fa_is_bptr = False
            if isinstance(expr, IdentExpr):
                vb = self._lookup_var(expr.name)
                assert vb is not None
                h = self._hoisted_arrays.get(expr.name)
                if h is not None and h.var_c_name == vb.c_name and (not target_ty.is_mut or h.is_writable):
                    data_expr = h.ptr_c
                    fa_is_bptr = h.is_byte_ptr
                else:
                    data_expr = vb.c_name if vb.is_fixed_array_ptr else f"{vb.c_name}.data"
                    fa_is_bptr = vb.is_fixed_array_byte_ptr
            elif self._is_cimport_raw_array_field(expr):
                base_lv = self._emit_lvalue(expr)
                data_expr = f"({base_lv})"
            elif isinstance(expr, (FieldExpr, IndexExpr)):
                base_lv = self._emit_lvalue(expr)
                data_expr = f"({base_lv}).data"
            else:
                fa_val = self._emit_fixed_array_value(expr, src_ty)
                fa_tmp = self._fresh_tmp("slfa")
                fa_bytes = c_size_estimate(src_ty, self.tc.enums, self.tc.structs)
                st_prefix = (
                    "static _Alignas(128) "
                    if (fa_bytes >= _STATIC_BUF_THRESHOLD and self._can_use_static_storage())
                    else ("_Alignas(32) " if fa_bytes >= 32 else ("_Alignas(16) " if fa_bytes >= 16 else ""))
                )
                self._emit_line(f"{st_prefix}{self._c_val_type(src_ty)} {fa_tmp};")
                self._emit_line(f"{fa_tmp} = {fa_val};")
                data_expr = f"{fa_tmp}.data"
            tmp = self._fresh_tmp("sl")
            typed_init = (f", .typed = ({data_expr})" if not fa_is_bptr else ", .typed = NULL") if has_typed_f else ""
            self._emit_line(
                f"{c_ty} {tmp} = {{ .data = ({ptr_cast})({data_expr}){typed_init}, .len = {src_ty.size}u }};"
            )
            return tmp

        assert isinstance(src_ty, VarArrayTy)
        avb = self._resolve_var_binding(expr)
        mode_suf = "rw" if target_ty.is_mut else "ro"
        hoisted_h = self._hoisted_arrays.get(expr.name) if isinstance(expr, IdentExpr) else None
        if (
            hoisted_h is not None
            and hoisted_h.var_c_name == avb.c_name
            and (not target_ty.is_mut or hoisted_h.is_writable)
        ):
            tmp = self._fresh_tmp("sl")
            sl_ptr_c = (
                hoisted_h.ptr_c
                if hoisted_h.is_byte_ptr
                else f"({ptr_cast})({'(void *)' if target_ty.is_mut else '(const void *)'}{hoisted_h.ptr_c})"
            )
            self._emit_line(
                f"{c_ty} {tmp} = {{ .data = {sl_ptr_c}, .len = {hoisted_h.len_c} }};"
            )
            return tmp
        if avb.unboxed_view_mode is not None:
            tmp = self._fresh_tmp("sl")
            self._emit_line(
                f"{c_ty} {tmp} = {{ .data = {avb.c_name}.data, .len = {avb.c_name}.len }};"
            )
            return tmp
        arr_ptr = self._var_ptr_expr(avb)
        rt_view_ty = "ZcRtContigView" if target_ty.is_mut else "ZcRtConstContigView"
        req_fn = "zc_rt_require_view_rw" if target_ty.is_mut else "zc_rt_require_view_ro"
        rvtmp = self._fresh_tmp("rtv")
        tmp = self._fresh_tmp("sl")
        if avb.is_any_array:
            self._emit_line(
                f"{rt_view_ty} {rvtmp} = {req_fn}(zc_rt_any_view_{mode_suf}({arr_ptr}));"
            )
        else:
            sc_cls = avb.storage.storage_class if avb.storage else StorageClass.LIFO
            if sc_cls == StorageClass.RING:
                raise ZcError.single(
                    code="E2006",
                    message="cannot borrow contiguous `Slice`/`MutSlice` of circular `RING` buffer",
                    span=expr.span,
                )
            if sc_cls == StorageClass.PACKED_COMPACT:
                raise ZcError.single(
                    code="E2006",
                    message="cannot borrow contiguous `Slice`/`MutSlice` of relocatable `PACKED_COMPACT` buffer",
                    span=expr.span,
                    hint="`PACKED_COMPACT` buffers can relocate on compaction/resize; use `LIFO`, `BIPOLAR`, or `VM_LANE` storage for slices",
                )
            fn_map = {
                StorageClass.LIFO: f"zc_rt_lifo_view_{mode_suf}",
                StorageClass.BIPOLAR: f"zc_rt_bip_view_{mode_suf}",
                StorageClass.BIPOLAR_LANE: f"zc_rt_mb_view_{mode_suf}",
                StorageClass.VM_LANE: f"zc_rt_vm_view_{mode_suf}",
            }
            self._emit_line(f"{rt_view_ty} {rvtmp} = {req_fn}({fn_map[sc_cls]}({arr_ptr}));")
        self._emit_line(
            f"{c_ty} {tmp} = {{ .data = {rvtmp}.data, .len = {rvtmp}.len }};"
        )
        return tmp

    # ------------------------------------------------------------------
    # Statements & Blocks
    # ------------------------------------------------------------------

    def _emit_block_expr(
        self,
        block: Block,
        *,
        expect_unit: bool = False,
        is_region: bool = False,
        fbip_reuse: Optional[Tuple[str, str]] = None,
        return_target_ty: Optional[Type] = None,
    ) -> str:
        blk_ty = self.tc.type_of(block)
        eff_blk_ty = return_target_ty if (return_target_ty is not None and isinstance(return_target_ty, SliceTy)) else blk_ty
        has_yields = id(block) in self.tc.block_has_yields
        blk_frame: Optional[_BlockFrame] = None
        res_tmp: Optional[str] = None
        if has_yields:
            if not expect_unit and not is_unit_or_void(eff_blk_ty):
                res_tmp = self._fresh_tmp("blk")
                self._emit_line(f"{self._c_val_type(eff_blk_ty)} {res_tmp};")
                self._emit_line(f"memset(&{res_tmp}, 0, sizeof({res_tmp}));")

        self._push_scope()
        blk_cleanup_depth = len(self._cleanup_stack) - 1
        if has_yields:
            blk_frame = _BlockFrame(
                block_id=id(block),
                label=block.label,
                cleanup_depth=blk_cleanup_depth,
                res_var=res_tmp,
                res_ty=eff_blk_ty,
                end_label=self._fresh_tmp("_zc_blk_end"),
                expect_unit=expect_unit or is_unit_or_void(eff_blk_ty),
            )
            self._block_frames.append(blk_frame)
        if is_region:
            prev_reg = self._fresh_tmp("prev_reg")
            new_reg = self._fresh_tmp("reg")
            div = 4 if self._cur_is_recursive else 2
            self._emit_line(f"uint32_t {prev_reg} = zc_env->cur_region;")
            self._emit_line(f"uint32_t {new_reg} = 0u;")
            self._emit_line(
                "{ uint32_t zc_avail = zc_env->rs->total_cap - zc_env->rs->reserved_bytes; "
                f"uint32_t zc_req = (zc_avail >= 4096u) ? ((zc_avail / {div}u) & ~31u) : (zc_avail & ~31u); "
                "if (zc_req == 0u) zc_req = zc_avail & ~31u; "
                f"zc_rt_assert(zc_rstack_push(zc_env->rs, zc_req, &{new_reg}) == ZC_RD_OK, \"region push\"); }}"
            )
            self._emit_line(f"zc_env->cur_region = {new_reg};")
            self._cleanup_stack[-1].append(
                _ScopeCleanup(kind="region", c_expr=new_reg, extra=prev_reg)
            )

        res = res_tmp if res_tmp is not None else "0u"
        try:
            blk_groups = self._fusion_groups_by_block.get(id(block), {})
            st_idx = 0
            n_stmts = len(block.stmts)
            while st_idx < n_stmts:
                st = block.stmts[st_idx]
                if id(st) in self._fusion_elided_let_ids:
                    if isinstance(st, LetStmt) and isinstance(st.bind, IdentBind):
                        self._emit_line(
                            f"/* [ZC FUSION] contracted dead temp `{st.bind.name}` -> register scalar (0 B DRAM) */"
                        )
                    st_idx += 1
                    continue
                if st_idx in blk_groups:
                    fgrp = blk_groups[st_idx]
                    self._emit_fused_loop_group(fgrp)
                    st_idx = fgrp.end_stmt_idx
                    continue
                self._emit_stmt(st)
                st_idx += 1

            if block.tail_expr is not None:
                self._emit_line_directive(block.tail_expr.span)
                tail_ty = eff_blk_ty if isinstance(eff_blk_ty, SliceTy) else self.tc.type_of(block.tail_expr)
                if isinstance(tail_ty, VarArrayTy) and not expect_unit:
                    val = self._emit_vararray_as_any(block.tail_expr, invalidate_src=True)
                elif isinstance(tail_ty, FixedArrayTy) and not expect_unit:
                    val = self._emit_fixed_array_value(block.tail_expr, tail_ty)
                elif isinstance(tail_ty, SliceTy) and not expect_unit:
                    val = self._emit_buf_as_slice(block.tail_expr, tail_ty)
                else:
                    val = self._emit_expr(block.tail_expr, fbip_reuse=fbip_reuse)
                if not expect_unit and not is_unit_or_void(tail_ty):
                    if res_tmp is not None:
                        self._emit_line(f"{res_tmp} = {val};")
                    else:
                        res_tmp = self._fresh_tmp("blk")
                        self._emit_line(f"{self._c_val_type(tail_ty)} {res_tmp} = {val};")
                    if self._type_contains_vararray(tail_ty) and not isinstance(tail_ty, VarArrayTy):
                        self._emit_invalidate_opt_res_vararray(block.tail_expr, tail_ty)
                    res = res_tmp
        finally:
            if blk_frame is not None:
                self._block_frames.pop()
        self._pop_scope(emit_cleanup=not self._block_exits_beyond(block, set()))
        if blk_frame is not None and blk_frame.end_used:
            self._emit_line(f"{blk_frame.end_label}: ;")
        return res

    def _emit_stmt(self, stmt: Stmt) -> None:
        self._emit_line_directive(stmt.span)
        if isinstance(stmt, LetStmt):
            self._emit_let_stmt(stmt)
            return

        if isinstance(stmt, AssignStmt):
            self._emit_assign_stmt(stmt)
            return

        if isinstance(stmt, WhileStmt):
            self._emit_while_stmt(stmt)
            return

        if isinstance(stmt, ForEachStmt):
            self._emit_for_each_stmt(stmt)
            return

        if isinstance(stmt, ForStmt):
            self._emit_for_stmt(stmt)
            return

        if isinstance(stmt, ParForStmt):
            self._emit_par_for_stmt(stmt)
            return

        if isinstance(stmt, BreakStmt):
            if stmt.label is not None:
                target_frame = None
                for fr in reversed(self._loop_frames):
                    if fr.label == stmt.label:
                        target_frame = fr
                        break
                assert target_frame is not None, f"unresolved loop label `{stmt.label}`"
                self._emit_cleanups_down_to(target_frame.cleanup_depth)
                target_frame.brk_used = True
                self._emit_line(f"goto {target_frame.brk_label};")
                return
            if self._loop_frames:
                self._emit_cleanups_down_to(self._loop_frames[-1].cleanup_depth)
            self._emit_line("break;")
            return

        if isinstance(stmt, ContinueStmt):
            if stmt.label is not None:
                target_frame = None
                for fr in reversed(self._loop_frames):
                    if fr.label == stmt.label:
                        target_frame = fr
                        break
                assert target_frame is not None, f"unresolved loop label `{stmt.label}`"
                self._emit_cleanups_down_to(target_frame.cleanup_depth)
                target_frame.cont_used = True
                self._emit_line(f"goto {target_frame.cont_label};")
                return
            if self._loop_frames:
                self._emit_cleanups_down_to(self._loop_frames[-1].cleanup_depth)
            self._emit_line("continue;")
            return

        if isinstance(stmt, BlockYieldStmt):
            target_id = self.tc.block_yield_targets.get(id(stmt))
            target_frame: Optional[_BlockFrame] = None
            for fr in reversed(self._block_frames):
                if target_id is not None and fr.block_id == target_id:
                    target_frame = fr
                    break
                if target_id is None and (stmt.label is None or fr.label == stmt.label):
                    target_frame = fr
                    break
            assert target_frame is not None, f"unresolved block yield target (label={stmt.label!r})"
            if stmt.value is not None:
                if target_frame.expect_unit or target_frame.res_var is None:
                    v = self._emit_expr(stmt.value)
                    if v != "0u":
                        self._emit_line(f"(void)({v});")
                else:
                    y_ty = target_frame.res_ty
                    if isinstance(y_ty, VarArrayTy):
                        val = self._emit_vararray_as_any(stmt.value, invalidate_src=True)
                    elif isinstance(y_ty, FixedArrayTy):
                        val = self._emit_fixed_array_value(stmt.value, y_ty)
                    elif isinstance(y_ty, SliceTy):
                        val = self._emit_buf_as_slice(stmt.value, y_ty)
                    else:
                        val = self._emit_expr(stmt.value)
                    self._emit_line(f"{target_frame.res_var} = {val};")
                    if self._type_contains_vararray(y_ty) and not isinstance(y_ty, VarArrayTy):
                        self._emit_invalidate_opt_res_vararray(stmt.value, y_ty)
            self._emit_cleanups_down_to(target_frame.cleanup_depth)
            target_frame.end_used = True
            self._emit_line(f"goto {target_frame.end_label};")
            return

        if isinstance(stmt, ReturnStmt):
            ret_ty = self._cur_ret_type
            tce = self._active_tce_ctx()
            if tce is not None and stmt.value is not None:
                if id(stmt.value) in tce["tail_call_ids"]:
                    assert isinstance(stmt.value, CallExpr)
                    self._emit_tce_param_update_and_jump(stmt.value)
                    return
                if id(stmt.value) in tce["trmc_map"]:
                    op, step_expr, call_expr = tce["trmc_map"][id(stmt.value)]
                    self._emit_tce_param_update_and_jump(call_expr, trmc_step=(op, step_expr))
                    return
            if stmt.value is None or is_unit_or_void(ret_ty):
                if stmt.value is not None:
                    v = self._emit_expr(stmt.value)
                    if v != "0u":
                        self._emit_line(f"(void)({v});")
                self._emit_all_cleanups_to_fn_root()
                self._emit_line("return;")
            else:
                if isinstance(ret_ty, VarArrayTy):
                    val = self._emit_vararray_as_any(stmt.value, invalidate_src=True)
                elif isinstance(ret_ty, FixedArrayTy):
                    val = self._emit_fixed_array_value(stmt.value, ret_ty)
                elif isinstance(ret_ty, SliceTy):
                    val = self._emit_buf_as_slice(stmt.value, ret_ty)
                else:
                    val = self._emit_expr(stmt.value)
                ret_c = self._c_type(ret_ty)
                ret_tmp = self._fresh_tmp("ret")
                self._emit_line(f"{ret_c} {ret_tmp} = {val};")
                if tce is not None and tce["mode"] == "trmc":
                    self._emit_line(f"{ret_tmp} = ({ret_c})({tce['acc_var']} {tce['op']} {ret_tmp});")
                if self._cur_fn is not None:
                    self._emit_fn_ensures_contracts(self._cur_fn, ret_tmp, ret_ty)
                if self._type_contains_vararray(ret_ty) and not isinstance(ret_ty, VarArrayTy):
                    self._emit_invalidate_opt_res_vararray(stmt.value, ret_ty)
                self._emit_memo_store(ret_tmp)
                self._emit_all_cleanups_to_fn_root()
                self._emit_line(f"return {ret_tmp};")
            return

        if isinstance(stmt, ExprStmt):
            tce = self._active_tce_ctx()
            if tce is not None and id(stmt) in tce["tail_stmt_ids"]:
                assert isinstance(stmt.expr, CallExpr)
                self._emit_tce_param_update_and_jump(stmt.expr)
                return
            expr_ty = self.tc.type_of(stmt.expr)
            v = self._emit_expr(stmt.expr)
            if v != "0u" and not is_unit_or_void(expr_ty):
                if self._type_contains_vararray(expr_ty) and not isinstance(stmt.expr, IdentExpr):
                    dtmp = self._fresh_tmp("drop")
                    self._emit_line(f"{self._c_val_type(expr_ty)} {dtmp} = {v};")
                    if isinstance(expr_ty, VarArrayTy):
                        self._emit_line(f"zc_rt_any_cleanup(&{dtmp});")
                    elif isinstance(expr_ty, OptionTy) and isinstance(expr_ty.elem, VarArrayTy):
                        self._emit_line(f"if ({dtmp}.is_some) {{ zc_rt_any_cleanup(&{dtmp}.val); }}")
                    elif isinstance(expr_ty, ResultTy):
                        if isinstance(expr_ty.ok, VarArrayTy):
                            self._emit_line(f"if ({dtmp}.is_ok) {{ zc_rt_any_cleanup(&{dtmp}.u.ok); }}")
                        if isinstance(expr_ty.err, VarArrayTy):
                            self._emit_line(f"if (!{dtmp}.is_ok) {{ zc_rt_any_cleanup(&{dtmp}.u.err); }}")
                else:
                    self._emit_line(f"(void)({v});")
            return

    def _emit_let_stmt(self, stmt: LetStmt) -> None:
        is_uninit_decl = stmt.init is None or stmt.is_uninit or isinstance(stmt.init, UninitExpr)
        if is_uninit_decl:
            ty = self.tc.bind_types[id(stmt.bind)]
        else:
            assert stmt.init is not None
            ty = self.tc.bind_types.get(id(stmt.bind), self.tc.type_of(stmt.init))
        if isinstance(stmt.bind, IdentBind):
            dec = self._var_dec_by_ast_id.get((id(stmt), stmt.bind.name))
            iv = self._intervals_by_ast_id.get((id(stmt), stmt.bind.name))
            mult = iv.mult if iv is not None else Mult.MANY
            if stmt.bind.mult == "erased" or mult == Mult.ZERO:
                c_name = self._fresh_c_var(stmt.bind.name)
                self._bind_var(
                    _VarBinding(
                        zc_name=stmt.bind.name,
                        c_name=c_name,
                        ty=ty,
                        mult=Mult.ZERO,
                        storage=dec,
                    )
                )
                return

            if is_uninit_decl:
                if isinstance(ty, FixedArrayTy):
                    self._emit_fixed_array_let(
                        stmt.bind, ty, None, dec, mult, is_const=stmt.is_const
                    )
                    return
                c_name = self._fresh_c_var(stmt.bind.name)
                c_ty = self._c_val_type(ty)
                self._emit_line(f"ZC_MAYBE_UNUSED {c_ty} {c_name};")
                is_any = isinstance(ty, VarArrayTy)
                self._bind_var(
                    _VarBinding(
                        zc_name=stmt.bind.name,
                        c_name=c_name,
                        ty=ty,
                        mult=mult,
                        storage=dec,
                        is_any_array=is_any,
                        is_mut=stmt.bind.is_mut,
                        slice_c_type=(c_ty if isinstance(ty, SliceTy) else None),
                    )
                )
                return

            assert stmt.init is not None
            if isinstance(stmt.init, (VarArrayNewExpr, VarArrayLitExpr, ArrayLitExpr)) and isinstance(ty, VarArrayTy):
                self._emit_vararray_let(stmt.bind, ty, stmt.init, dec, mult)
                return

            if isinstance(ty, FixedArrayTy):
                self._emit_fixed_array_let(
                    stmt.bind, ty, stmt.init, dec, mult, is_const=stmt.is_const
                )
                return

            if isinstance(stmt.init, ChanNewExpr) and isinstance(ty, ChanTy):
                self._emit_chan_let(stmt.bind, ty, stmt.init, dec, mult)
                return

            is_any = False
            if isinstance(ty, VarArrayTy):
                val_expr = self._emit_vararray_as_any(stmt.init, invalidate_src=True)
                is_any = True
            elif isinstance(ty, SliceTy):
                val_expr = self._emit_buf_as_slice(stmt.init, ty)
            else:
                val_expr = self._emit_expr(stmt.init)

            c_name = self._fresh_c_var(stmt.bind.name)
            c_ty = self._c_val_type(ty)
            self._emit_line(f"{c_ty} {c_name} = {val_expr};")
            self._emit_line(f"(void){c_name};")

            if is_any:
                self._cleanup_stack[-1].append(_ScopeCleanup(kind="any_arr", c_expr=c_name))
            elif isinstance(ty, OptionTy) and isinstance(ty.elem, VarArrayTy):
                self._emit_invalidate_opt_res_vararray(stmt.init, ty)
                self._cleanup_stack[-1].append(_ScopeCleanup(kind="opt_any_arr", c_expr=c_name))
            elif isinstance(ty, ResultTy) and (
                isinstance(ty.ok, VarArrayTy) or isinstance(ty.err, VarArrayTy)
            ):
                self._emit_invalidate_opt_res_vararray(stmt.init, ty)
                if isinstance(ty.ok, VarArrayTy):
                    self._cleanup_stack[-1].append(_ScopeCleanup(kind="res_ok_any_arr", c_expr=c_name))
                if isinstance(ty.err, VarArrayTy):
                    self._cleanup_stack[-1].append(_ScopeCleanup(kind="res_err_any_arr", c_expr=c_name))

            if isinstance(ty, EnumTy) and ty.name in self.fbip_enums and mult == Mult.MANY:
                if isinstance(stmt.init, IdentExpr):
                    self._emit_line(f"zc_rt_fbip_inc_rc(zc_env->fbip_slab, {c_name});")

            nibble_proven = (
                (not stmt.bind.is_mut or stmt.bind.name not in self._fn_mutated_var_names)
                and isinstance(ty, PrimTy)
                and ty.name in ("u8x16", "u8x32")
                and self._is_nibble_proven_simd(stmt.init)
            )
            self._bind_var(
                _VarBinding(
                    zc_name=stmt.bind.name,
                    c_name=c_name,
                    ty=ty,
                    mult=mult,
                    storage=dec,
                    is_any_array=is_any,
                    is_mut=stmt.bind.is_mut,
                    slice_c_type=(c_ty if isinstance(ty, SliceTy) else None),
                    nibble_proven=nibble_proven,
                )
            )
            # Record guard facts for newly bound integer / length-alias / slice bindings
            if is_int_type(ty):
                init_range = self._eval_guarded_const_range(stmt.init)
                if init_range is not None:
                    self._guard_state.refine_bound(c_name, init_range[0], init_range[1])
                init_aff = self._extract_affine(stmt.init)
                if init_aff is not None:
                    am, ac = init_aff
                    # Record exact equality: c_name == sum(am) + ac
                    c_le = dict(am)
                    c_le[c_name] = c_le.get(c_name, 0) - 1
                    self._guard_state.add_poly_le(c_le, -ac)
                    c_ge = {k: -v for k, v in am.items()}
                    c_ge[c_name] = c_ge.get(c_name, 0) + 1
                    self._guard_state.add_poly_le(c_ge, ac)
                elif isinstance(stmt.init, CallExpr):
                    ct_m = self.tc.call_targets.get(id(stmt.init))
                    if ct_m is not None and ct_m.kind == "builtin" and ct_m.name == "min" and len(stmt.init.args) == 2:
                        a0 = self._extract_affine(stmt.init.args[0])
                        a1 = self._extract_affine(stmt.init.args[1])
                        for aa in (a0, a1):
                            if aa is not None:
                                # c_name <= aa -> c_name - aa <= 0
                                cm = {k: -v for k, v in aa[0].items()}
                                cm[c_name] = cm.get(c_name, 0) + 1
                                self._guard_state.add_poly_le(cm, aa[1])
                        r0 = self._eval_guarded_const_range(stmt.init.args[0])
                        r1 = self._eval_guarded_const_range(stmt.init.args[1])
                        if r0 is not None and r1 is not None:
                            lo_m = min(r0[0], r1[0])
                            hi_m = min(r0[1], r1[1]) if (r0[1] is not None and r1[1] is not None) else None
                            self._guard_state.refine_bound(c_name, lo_m, hi_m)
                            if lo_m >= 0:
                                self._guard_state.add_poly_le({c_name: -1}, -lo_m)
                elif isinstance(stmt.init, BinExpr) and stmt.init.op in ("/", ">>"):
                    # Integer floor division / right-shift fact: for lhs >= 0 and const k > 0, 0 <= q and k * q <= lhs
                    k_div: Optional[int] = None
                    if stmt.init.op == "/":
                        kd = self._const_int_expr(stmt.init.right)
                        if kd is not None and kd > 0:
                            k_div = kd
                    else:
                        sh = self._const_int_expr(stmt.init.right)
                        if sh is not None and 0 <= sh <= 30:
                            k_div = 1 << sh
                    if k_div is not None:
                        lhs_rng = self._eval_guarded_const_range(stmt.init.left)
                        lhs_aff = self._extract_affine(stmt.init.left)
                        lhs_nonneg = (lhs_rng is not None and lhs_rng[0] >= 0) or (
                            lhs_aff is not None
                            and self._farkas_try_upper_const(
                                ({k: -v for k, v in lhs_aff[0].items()}, -lhs_aff[1]), 0
                            )
                        )
                        if lhs_nonneg:
                            hi_q = (
                                (lhs_rng[1] // k_div)
                                if (lhs_rng is not None and lhs_rng[1] is not None)
                                else None
                            )
                            self._guard_state.refine_bound(c_name, 0, hi_q)
                            self._guard_state.add_poly_le({c_name: -1}, 0)
                            if lhs_aff is not None:
                                cm = {k: -v for k, v in lhs_aff[0].items()}
                                cm[c_name] = cm.get(c_name, 0) + k_div
                                self._guard_state.add_poly_le(cm, lhs_aff[1])
                len_arr = self._match_arr_len_minus_k(stmt.init)
                if len_arr is not None and len_arr[1] == 0:
                    self._guard_state.len_aliases[c_name] = len_arr[0]
            elif isinstance(ty, SliceTy):
                if isinstance(stmt.init, SubSliceExpr):
                    c_start = self._const_int_expr(stmt.init.start)
                    c_end = self._const_int_expr(stmt.init.end)
                    const_sub_len: Optional[int] = None
                    if c_start is not None and c_end is not None and 0 <= c_start <= c_end:
                        const_sub_len = c_end - c_start
                    else:
                        lo_aff = self._extract_affine(stmt.init.start)
                        hi_aff = self._extract_affine(stmt.init.end)
                        if lo_aff is not None and hi_aff is not None:
                            span_m, span_c = self._aff_add(hi_aff, lo_aff, -1)
                            if not span_m and span_c >= 0:
                                const_sub_len = span_c
                    if const_sub_len is not None:
                        self._guard_state.add_min_len(c_name, const_sub_len)
                        self._guard_state.add_poly_le({f"__len:{c_name}": 1}, const_sub_len)
                        self._guard_state.add_poly_le({f"__len:{c_name}": -1}, -const_sub_len)
                    self._poly_record_subslice_binding(
                        c_name, stmt.init.target, stmt.init.start, stmt.init.end
                    )
                elif isinstance(stmt.init, CallExpr):
                    ct_sl = self.tc.call_targets.get(id(stmt.init))
                    if ct_sl is not None and ct_sl.kind == "builtin" and ct_sl.name in ("slice", "mut_slice") and len(stmt.init.args) == 3:
                        clen = self._const_int_expr(stmt.init.args[2])
                        if clen is not None and clen >= 0:
                            self._guard_state.add_min_len(c_name, clen)
                            self._guard_state.add_poly_le({f"__len:{c_name}": 1}, clen)
                            self._guard_state.add_poly_le({f"__len:{c_name}": -1}, -clen)
                        # Also record affine range [off, off + len) for Farkas disjointness
                        off_aff = self._extract_affine(stmt.init.args[1])
                        len_aff = self._extract_affine(stmt.init.args[2])
                        if off_aff is not None and len_aff is not None:
                            hi_map = dict(off_aff[0])
                            for k, v in len_aff[0].items():
                                hi_map[k] = hi_map.get(k, 0) + v
                            self._poly_record_subslice_aff(
                                c_name, stmt.init.args[0], off_aff, (hi_map, off_aff[1] + len_aff[1])
                            )
                elif isinstance(stmt.init, BytesLitExpr):
                    blen = len(stmt.init.value)
                    self._guard_state.add_min_len(c_name, blen)
                    self._guard_state.add_poly_le({f"__len:{c_name}": 1}, blen)
                    self._guard_state.add_poly_le({f"__len:{c_name}": -1}, -blen)
                elif isinstance(self.tc.type_of(stmt.init), FixedArrayTy):
                    f_ty = self.tc.type_of(stmt.init)
                    assert isinstance(f_ty, FixedArrayTy)
                    self._guard_state.add_min_len(c_name, f_ty.size)
                    self._guard_state.add_poly_le({f"__len:{c_name}": 1}, f_ty.size)
                    self._guard_state.add_poly_le({f"__len:{c_name}": -1}, -f_ty.size)
            return

        if isinstance(stmt.bind, TupleBind):
            val_expr = self._emit_expr(stmt.init)
            tmp = self._fresh_tmp("tup")
            self._emit_line(f"{self._c_val_type(ty)} {tmp} = {val_expr};")
            assert isinstance(ty, TupleTy)
            self._bind_tuple_destructure(stmt.bind, ty, tmp, id(stmt))

    def _bind_tuple_destructure(self, bind: TupleBind, ty: TupleTy, src_expr: str, let_id: int) -> None:
        for i, (sub_b, sub_t) in enumerate(zip(bind.elems, ty.elems)):
            field_expr = f"{src_expr}.f{i}"
            if isinstance(sub_b, IdentBind):
                dec = self._var_dec_by_ast_id.get((let_id, sub_b.name))
                iv = self._intervals_by_ast_id.get((let_id, sub_b.name))
                mult = iv.mult if iv is not None else Mult.MANY
                c_name = self._fresh_c_var(sub_b.name)
                self._emit_line(f"{self._c_val_type(sub_t)} {c_name} = {field_expr};")
                self._emit_line(f"(void){c_name};")
                is_any = isinstance(sub_t, VarArrayTy)
                if is_any and not (dec is not None and dec.hoisted_to_caller):
                    self._cleanup_stack[-1].append(_ScopeCleanup(kind="any_arr", c_expr=c_name))
                self._bind_var(
                    _VarBinding(
                        zc_name=sub_b.name,
                        c_name=c_name,
                        ty=sub_t,
                        mult=mult,
                        storage=dec,
                        is_any_array=is_any,
                    )
                )
            elif isinstance(sub_b, TupleBind) and isinstance(sub_t, TupleTy):
                self._bind_tuple_destructure(sub_b, sub_t, field_expr, let_id)

    def _emit_vararray_let(
        self,
        bind: IdentBind,
        ty: VarArrayTy,
        init_expr: Expr,
        dec: Optional[VarStorageDecision],
        mult: Mult,
    ) -> None:
        sc_cls = dec.storage_class if dec is not None else StorageClass.LIFO
        elem_c = self._c_val_type(ty.elem)
        c_name = self._fresh_c_var(bind.name)

        if isinstance(init_expr, VarArrayNewExpr):
            cap_val = self._emit_expr(init_expr.cap)
            init_elems: List[str] = []
            const_cap = (
                init_expr.cap.value
                if isinstance(init_expr.cap, LitExpr) and isinstance(init_expr.cap.value, int)
                else None
            )
        else:
            assert isinstance(init_expr, (VarArrayLitExpr, ArrayLitExpr))
            init_elems = [self._emit_expr(e) for e in init_expr.elems]
            cap_val = str(len(init_elems))
            const_cap = len(init_elems)

        if sc_cls == StorageClass.LIFO:
            reg_expr = (
                self._fn_caller_reg_var
                if (dec is not None and dec.hoisted_to_caller and self._fn_caller_reg_var is not None)
                else "zc_env->cur_region"
            )
            self._emit_line(f"ZcRtLifoArray {c_name} = {{0}};")
            self._emit_line(
                f"zc_rt_lifo_init(&{c_name}, zc_env->rs, {reg_expr}, (uint32_t)({cap_val}), (uint32_t)sizeof({elem_c}));"
            )
            for el in init_elems:
                etmp = self._fresh_tmp("el")
                self._emit_line(f"{elem_c} {etmp} = {el};")
                self._emit_line(f"zc_rt_lifo_push(&{c_name}, &{etmp});")
            self._cleanup_stack[-1].append(_ScopeCleanup(kind="lifo", c_expr=c_name))

        elif sc_cls == StorageClass.BIPOLAR:
            side = dec.bipolar_side if (dec is not None and dec.bipolar_side is not None) else 0
            birth = dec.birth if dec is not None else 0
            death = dec.death if dec is not None else 1
            vid = dec.var_id if dec is not None else 1
            init_fn = "zc_rt_bip_init_left" if side == 0 else "zc_rt_bip_init_right"
            self._emit_line(f"ZcRtBipolarArray {c_name} = {{0}};")
            self._emit_line(
                f"{init_fn}(&{c_name}, zc_env->bs, {vid}u, (uint32_t)({cap_val}), (uint32_t)sizeof({elem_c}), {birth}u, {death}u);"
            )
            for el in init_elems:
                etmp = self._fresh_tmp("el")
                self._emit_line(f"{elem_c} {etmp} = {el};")
                self._emit_line(f"zc_rt_bip_push(&{c_name}, &{etmp});")
            self._cleanup_stack[-1].append(_ScopeCleanup(kind="bip", c_expr=c_name))

        elif sc_cls == StorageClass.BIPOLAR_LANE:
            lane_idx = dec.bipolar_lane if (dec is not None and dec.bipolar_lane is not None) else 0
            side = dec.bipolar_side if (dec is not None and dec.bipolar_side is not None) else 0
            side_c = "ZC_MB_LEFT" if side == 0 else "ZC_MB_RIGHT"
            self._emit_line(f"ZcRtMbLaneArray {c_name} = {{0}};")
            self._emit_line(
                f"zc_rt_mb_init(&{c_name}, zc_env->mb_arena, {lane_idx}u, {side_c}, (uint32_t)({cap_val}), (uint32_t)sizeof({elem_c}));"
            )
            for el in init_elems:
                etmp = self._fresh_tmp("el")
                self._emit_line(f"{elem_c} {etmp} = {el};")
                self._emit_line(f"zc_rt_mb_push(&{c_name}, &{etmp});")
            self._cleanup_stack[-1].append(_ScopeCleanup(kind="mb", c_expr=c_name))

        elif sc_cls == StorageClass.RING:
            buf_name = self._fresh_tmp("ring_buf")
            self._emit_line(f"ZcRtRingArray {c_name} = {{0}};")
            elem_sz_est = max(1, c_size_estimate(ty.elem, self.tc.enums, self.tc.structs))
            use_const_buf = const_cap is not None and (
                (max(1, const_cap) * elem_sz_est < _STATIC_BUF_THRESHOLD)
                or self._can_use_static_storage()
            )
            if use_const_buf:
                assert const_cap is not None
                c_cap = max(1, const_cap)
                ring_bytes = c_cap * elem_sz_est
                if ring_bytes >= _STATIC_BUF_THRESHOLD:
                    self._emit_line(
                        f"static _Alignas(128) uint8_t {buf_name}[{c_cap}u * sizeof({elem_c})];"
                    )
                else:
                    self._emit_line(
                        f"_Alignas(32) uint8_t {buf_name}[{c_cap}u * sizeof({elem_c})];"
                    )
                self._emit_line(
                    f"zc_rt_ring_init(&{c_name}, {buf_name}, (uint32_t)({c_cap}u), (uint32_t)sizeof({elem_c}));"
                )
            else:
                cur_name = self._fresh_tmp("ring_cur")
                rcap_var = self._fresh_tmp("rcap")
                rbytes_var = self._fresh_tmp("rbytes")
                self._emit_line(f"int64_t {rcap_var} = (int64_t)({cap_val});")
                self._emit_line(
                    f"zc_rt_assert({rcap_var} > 0 && (uint64_t){rcap_var} <= ((uint64_t)UINT32_MAX - 31ULL) / (uint64_t)sizeof({elem_c}), \"ring cap\");"
                )
                self._emit_line(f"uint32_t {rbytes_var} = (uint32_t)zc_rt_align32_u64((uint64_t){rcap_var} * (uint64_t)sizeof({elem_c}));")
                self._emit_line(f"ZcDpsCursor {cur_name} = {{0}};")
                self._emit_line(
                    f"zc_rt_assert(zc_rstack_alloc_cursor(zc_env->rs, zc_env->cur_region, {rbytes_var}, &{cur_name}) == ZC_RD_OK, \"ring cursor\");"
                )
                self._emit_line(
                    f"uint8_t *{buf_name} = zc_env->rs->buf + (size_t)zc_env->rs->frames[{cur_name}.region].base_off + (size_t){cur_name}.start_off;"
                )
                self._emit_line(
                    f"zc_rt_ring_init(&{c_name}, {buf_name}, (uint32_t){rcap_var}, (uint32_t)sizeof({elem_c}));"
                )
                self._cleanup_stack[-1].append(_ScopeCleanup(kind="ring_cursor", c_expr=cur_name))
            for el in init_elems:
                etmp = self._fresh_tmp("el")
                self._emit_line(f"{elem_c} {etmp} = {el};")
                self._emit_line(f"zc_rt_ring_push_back(&{c_name}, &{etmp});")

        elif sc_cls == StorageClass.PACKED_COMPACT:
            self._emit_line(f"ZcRtPackArray {c_name} = {{0}};")
            self._emit_line(
                f"zc_rt_pack_init(&{c_name}, zc_env->pack_buf, 1u, (uint32_t)({cap_val}), (uint32_t)sizeof({elem_c}));"
            )
            for el in init_elems:
                etmp = self._fresh_tmp("el")
                self._emit_line(f"{elem_c} {etmp} = {el};")
                self._emit_line(f"zc_rt_pack_push(&{c_name}, &{etmp});")
            if not (dec is not None and dec.hoisted_to_caller):
                self._cleanup_stack[-1].append(_ScopeCleanup(kind="pack", c_expr=c_name))

        elif sc_cls == StorageClass.VM_LANE:
            vid = dec.var_id if dec is not None else 1
            self._emit_line(f"ZcRtVmArray {c_name} = {{0}};")
            self._emit_line(
                f"zc_rt_vm_init(&{c_name}, zc_env->vm_graph, {vid}u, (uint32_t)({cap_val}), (uint32_t)sizeof({elem_c}));"
            )
            for el in init_elems:
                etmp = self._fresh_tmp("el")
                self._emit_line(f"{elem_c} {etmp} = {el};")
                self._emit_line(f"zc_rt_vm_push(&{c_name}, &{etmp});")
            if not (dec is not None and dec.hoisted_to_caller):
                self._cleanup_stack[-1].append(_ScopeCleanup(kind="vm", c_expr=c_name))
        else:
            raise ZcError.single(
                code="E6001",
                message=f"unsupported storage class {sc_cls} for VarArray `{bind.name}`",
                span=bind.span,
            )

        self._emit_line(f"(void){c_name};")
        self._bind_var(
            _VarBinding(
                zc_name=bind.name,
                c_name=c_name,
                ty=ty,
                mult=mult,
                storage=dec,
                is_any_array=False,
                is_mut=bind.is_mut,
            )
        )

    @staticmethod
    def _is_zero_lit_expr(expr: Expr) -> bool:
        if isinstance(expr, LitExpr):
            if expr.kind in ("int", "byte") and expr.value == 0:
                return True
            if expr.kind == "bool" and expr.value is False:
                return True
            if expr.kind == "float" and isinstance(expr.value, str):
                try:
                    return all(c in "0." for c in expr.value.split("e")[0].split("E")[0])
                except Exception:
                    return False
        if isinstance(expr, CastExpr):
            return _C11Codegen._is_zero_lit_expr(expr.expr)
        return False

    def _emit_array_fill_into(
        self,
        plan: ArrayInitPlan,
        data_expr: str,
        ty: FixedArrayTy,
        *,
        is_byte_ptr: bool = False,
        soa_sinfo: Optional[StructDefInfo] = None,
        c_name: str = "",
    ) -> None:
        elem_c = self._c_val_type(ty.elem)
        if soa_sinfo is not None:
            if plan.fill is not None:
                if (
                    isinstance(plan.fill, StructLitExpr)
                    and all(self._is_zero_lit_expr(fe) for _, fe in plan.fill.fields)
                ) or self._is_zero_lit_expr(plan.fill):
                    self._emit_line(f"memset(&{c_name}, 0, sizeof({c_name}));")
                else:
                    val = self._emit_expr(plan.fill)
                    vtmp = self._fresh_tmp("rval")
                    ri = self._fresh_tmp("ri")
                    self._emit_line(f"{elem_c} {vtmp} = {val};")
                    assigns = " ".join(
                        f"{c_name}.{_mangle_ident(f.name)}[{ri}] = {vtmp}.{_mangle_ident(f.name)};"
                        for f in soa_sinfo.fields
                    )
                    self._emit_line(f"for (size_t {ri} = 0u; {ri} < {ty.size}u; ++{ri}) {{ {assigns} }}")
            else:
                self._emit_line(f"memset(&{c_name}, 0, sizeof({c_name}));")
            for idx_e, el in enumerate(plan.prefix):
                ev = self._emit_expr(el)
                etmp = self._fresh_tmp("soael")
                self._emit_line(f"{elem_c} {etmp} = {ev};")
                for f in soa_sinfo.fields:
                    fm = _mangle_ident(f.name)
                    self._emit_line(f"{c_name}.{fm}[{idx_e}u] = {etmp}.{fm};")
            for ent in plan.entries:
                if ent.end <= ent.start:
                    continue
                ev = self._emit_expr(ent.value)
                etmp = self._fresh_tmp("soael")
                self._emit_line(f"{elem_c} {etmp} = {ev};")
                if ent.end - ent.start == 1:
                    for f in soa_sinfo.fields:
                        fm = _mangle_ident(f.name)
                        self._emit_line(f"{c_name}.{fm}[{ent.start}u] = {etmp}.{fm};")
                else:
                    ri = self._fresh_tmp("ri")
                    assigns = " ".join(
                        f"{c_name}.{_mangle_ident(f.name)}[{ri}] = {etmp}.{_mangle_ident(f.name)};"
                        for f in soa_sinfo.fields
                    )
                    self._emit_line(
                        f"for (size_t {ri} = {ent.start}u; {ri} < {ent.end}u; ++{ri}) {{ {assigns} }}"
                    )
            return

        # 1. Background fill
        if plan.fill is not None:
            if self._is_zero_lit_expr(plan.fill):
                self._emit_line(f"memset({data_expr}, 0, (size_t){ty.size}u * sizeof({elem_c}));")
            elif ty.elem == U8_TY and not is_byte_ptr:
                fval = self._emit_expr(plan.fill)
                ftmp = self._fresh_tmp("fbyte")
                self._emit_line(f"uint8_t {ftmp} = {fval};")
                self._emit_line(f"memset({data_expr}, (int){ftmp}, (size_t){ty.size}u);")
            else:
                fval = self._emit_expr(plan.fill)
                vtmp = self._fresh_tmp("rval")
                ri = self._fresh_tmp("ri")
                start_fill = len(plan.prefix) if not plan.entries else 0
                self._emit_line(f"{elem_c} {vtmp} = {fval};")
                if start_fill < ty.size:
                    if is_byte_ptr:
                        self._emit_line(
                            f"for (size_t {ri} = {start_fill}u; {ri} < {ty.size}u; ++{ri}) {{ "
                            f"memcpy({data_expr} + {ri} * sizeof({elem_c}), &{vtmp}, sizeof({elem_c})); }}"
                        )
                    else:
                        self._emit_line(
                            f"for (size_t {ri} = {start_fill}u; {ri} < {ty.size}u; ++{ri}) {{ {data_expr}[{ri}] = {vtmp}; }}"
                        )

        # 2. Explicit prefix elements
        for idx_e, el in enumerate(plan.prefix):
            ev = self._emit_expr(el)
            if is_byte_ptr:
                etmp = self._fresh_tmp("ael")
                self._emit_line(f"{elem_c} {etmp} = {ev};")
                self._emit_line(
                    f"memcpy({data_expr} + (size_t){idx_e}u * sizeof({elem_c}), &{etmp}, sizeof({elem_c}));"
                )
            else:
                self._emit_line(f"{data_expr}[{idx_e}u] = {ev};")

        # 3. Indexed and range entries (normalized exclusive [start, end))
        for ent in plan.entries:
            if ent.end <= ent.start:
                continue
            ev = self._emit_expr(ent.value)
            if ent.end - ent.start == 1:
                if is_byte_ptr:
                    etmp = self._fresh_tmp("ael")
                    self._emit_line(f"{elem_c} {etmp} = {ev};")
                    self._emit_line(
                        f"memcpy({data_expr} + (size_t){ent.start}u * sizeof({elem_c}), &{etmp}, sizeof({elem_c}));"
                    )
                else:
                    self._emit_line(f"{data_expr}[{ent.start}u] = {ev};")
            elif ty.elem == U8_TY and not is_byte_ptr:
                ftmp = self._fresh_tmp("rbyte")
                self._emit_line(f"uint8_t {ftmp} = {ev};")
                self._emit_line(
                    f"memset({data_expr} + {ent.start}u, (int){ftmp}, (size_t){ent.end - ent.start}u);"
                )
            else:
                vtmp = self._fresh_tmp("rval")
                ri = self._fresh_tmp("ri")
                self._emit_line(f"{elem_c} {vtmp} = {ev};")
                if is_byte_ptr:
                    self._emit_line(
                        f"for (size_t {ri} = {ent.start}u; {ri} < {ent.end}u; ++{ri}) {{ "
                        f"memcpy({data_expr} + {ri} * sizeof({elem_c}), &{vtmp}, sizeof({elem_c})); }}"
                    )
                else:
                    self._emit_line(
                        f"for (size_t {ri} = {ent.start}u; {ri} < {ent.end}u; ++{ri}) {{ {data_expr}[{ri}] = {vtmp}; }}"
                    )

    def _emit_fixed_array_let(
        self,
        bind: IdentBind,
        ty: FixedArrayTy,
        init_expr: Optional[Expr],
        dec: Optional[VarStorageDecision],
        mult: Mult,
        *,
        is_const: bool = False,
    ) -> None:
        c_name = self._fresh_c_var(bind.name)
        c_ty = self._c_val_type(ty)
        elem_c = self._c_val_type(ty.elem)
        total_bytes = c_size_estimate(ty, self.tc.enums, self.tc.structs)
        is_uninit = init_expr is None or isinstance(init_expr, UninitExpr)

        soa_sinfo = self._soa_struct_of(ty)
        if soa_sinfo is not None:
            if total_bytes >= _STATIC_BUF_THRESHOLD and self._can_use_static_storage():
                self._emit_line(f"static ZC_MAYBE_UNUSED _Alignas(128) {c_ty} {c_name};")
            else:
                self._emit_line(f"ZC_MAYBE_UNUSED _Alignas(128) {c_ty} {c_name};")
            if is_uninit:
                pass
            elif isinstance(init_expr, ArrayRepeatExpr):
                if isinstance(init_expr.value, StructLitExpr) and all(
                    self._is_zero_lit_expr(fe) for _, fe in init_expr.value.fields
                ):
                    self._emit_line(f"memset(&{c_name}, 0, sizeof({c_name}));")
                elif self._is_zero_lit_expr(init_expr.value):
                    self._emit_line(f"memset(&{c_name}, 0, sizeof({c_name}));")
                else:
                    val = self._emit_expr(init_expr.value)
                    vtmp = self._fresh_tmp("rval")
                    ri = self._fresh_tmp("ri")
                    self._emit_line(f"{elem_c} {vtmp} = {val};")
                    assigns = " ".join(
                        f"{c_name}.{_mangle_ident(f.name)}[{ri}] = {vtmp}.{_mangle_ident(f.name)};"
                        for f in soa_sinfo.fields
                    )
                    self._emit_line(f"for (size_t {ri} = 0u; {ri} < {ty.size}u; ++{ri}) {{ {assigns} }}")
            elif isinstance(init_expr, ArrayFillExpr):
                plan = self.tc.array_init_plans[id(init_expr)]
                self._emit_array_fill_into(plan, f"{c_name}", ty, soa_sinfo=soa_sinfo, c_name=c_name)
            elif isinstance(init_expr, ArrayLitExpr):
                self._emit_line(f"memset(&{c_name}, 0, sizeof({c_name}));")
                for idx_e, el in enumerate(init_expr.elems):
                    ev = self._emit_expr(el)
                    etmp = self._fresh_tmp("soael")
                    self._emit_line(f"{elem_c} {etmp} = {ev};")
                    for f in soa_sinfo.fields:
                        fm = _mangle_ident(f.name)
                        self._emit_line(f"{c_name}.{fm}[{idx_e}u] = {etmp}.{fm};")
            else:
                assert init_expr is not None
                val_expr = self._emit_fixed_array_value(init_expr, ty)
                self._emit_line(f"{c_name} = {val_expr};")
            if not is_uninit:
                self._emit_line(f"(void){c_name};")
            self._bind_var(
                _VarBinding(
                    zc_name=bind.name,
                    c_name=c_name,
                    ty=ty,
                    mult=mult,
                    storage=dec,
                    is_mut=bind.is_mut,
                    is_fixed_array_ptr=False,
                    is_fixed_array_const=False,
                    is_fixed_array_byte_ptr=False,
                )
            )
            return

        if is_const and not is_uninit and init_expr is not None:
            const_init_c = self._const_fixed_array_init_c(init_expr, ty)
            if const_init_c is not None:
                align_prefix = (
                    "_Alignas(32) "
                    if total_bytes >= 32
                    else ("_Alignas(16) " if total_bytes >= 16 else "")
                )
                self._emit_line(
                    f"static const ZC_MAYBE_UNUSED {align_prefix}{c_ty} {c_name} = {const_init_c};"
                )
                self._emit_line(f"(void){c_name};")
                self._bind_var(
                    _VarBinding(
                        zc_name=bind.name,
                        c_name=c_name,
                        ty=ty,
                        mult=mult,
                        storage=dec,
                        is_mut=False,
                        is_fixed_array_ptr=False,
                        is_fixed_array_const=True,
                        is_fixed_array_byte_ptr=False,
                    )
                )
                return

        is_ptr = False
        is_byte_ptr = False
        maybe_unused = "ZC_MAYBE_UNUSED " if is_uninit else ""
        if total_bytes >= _STATIC_BUF_THRESHOLD:
            if self._can_use_static_storage():
                self._emit_line(f"static {maybe_unused}_Alignas(128) {c_ty} {c_name};")
                data_expr = f"{c_name}.data"
            elif total_bytes < _NONSTATIC_RSTACK_THRESHOLD:
                # Safe bounded stack frame (< 16 KB) inside recursive / parallel-reachable functions:
                # 100% thread-safe, re-entrant, strict-aliasing safe, and never overflows 4 KB parallel scratch.
                self._emit_line(f"{maybe_unused}_Alignas(32) {c_ty} {c_name};")
                data_expr = f"{c_name}.data"
            else:
                # Very large (>= 16 KB) non-static array: allocate off-stack in region stack as
                # strict-aliasing-safe 32-byte-aligned `uint8_t *` (zero raw typed pointer casts!).
                cur_name = self._fresh_tmp("farr_cur")
                raw_name = self._fresh_tmp("farr_raw")
                self._emit_line(f"ZcDpsCursor {cur_name} = {{0}};")
                self._emit_line(
                    f"zc_rt_assert(zc_rstack_alloc_cursor(zc_env->rs, zc_env->cur_region, "
                    f"(uint32_t)zc_rt_align32_u64((uint64_t)sizeof({c_ty}) + 32ULL), &{cur_name}) == ZC_RD_OK, \"fixed array rstack\");"
                )
                self._emit_line(
                    f"uint8_t *{raw_name} = zc_env->rs->buf + "
                    f"(size_t)zc_env->rs->frames[{cur_name}.region].base_off + (size_t){cur_name}.start_off;"
                )
                self._emit_line(
                    f"{maybe_unused}uint8_t *{c_name} = {raw_name} + ((32u - ((uintptr_t){raw_name} & 31u)) & 31u);"
                )
                is_byte_ptr = ty.elem != U8_TY
                self._cleanup_stack[-1].append(_ScopeCleanup(kind="ring_cursor", c_expr=cur_name))
                data_expr = c_name
                is_ptr = True
        else:
            if total_bytes >= 64:
                align_prefix = "_Alignas(64) "
            elif total_bytes >= 16:
                align_prefix = "_Alignas(16) "
            else:
                align_prefix = ""
            self._emit_line(f"{maybe_unused}{align_prefix}{c_ty} {c_name};")
            data_expr = f"{c_name}.data"

        if is_uninit:
            pass
        elif isinstance(init_expr, ArrayRepeatExpr):
            if self._is_zero_lit_expr(init_expr.value):
                self._emit_line(f"memset({data_expr}, 0, (size_t){ty.size}u * sizeof({elem_c}));")
            elif ty.elem == U8_TY and not is_byte_ptr:
                val = self._emit_expr(init_expr.value)
                vtmp = self._fresh_tmp("rbyte")
                self._emit_line(f"uint8_t {vtmp} = {val};")
                self._emit_line(f"memset({data_expr}, (int){vtmp}, (size_t){ty.size}u);")
            else:
                val = self._emit_expr(init_expr.value)
                vtmp = self._fresh_tmp("rval")
                ri = self._fresh_tmp("ri")
                self._emit_line(f"{elem_c} {vtmp} = {val};")
                if is_byte_ptr:
                    self._emit_line(
                        f"for (size_t {ri} = 0u; {ri} < {ty.size}u; ++{ri}) {{ "
                        f"memcpy({data_expr} + {ri} * sizeof({elem_c}), &{vtmp}, sizeof({elem_c})); }}"
                    )
                else:
                    self._emit_line(f"for (size_t {ri} = 0u; {ri} < {ty.size}u; ++{ri}) {{ {data_expr}[{ri}] = {vtmp}; }}")
        elif isinstance(init_expr, ArrayFillExpr):
            plan = self.tc.array_init_plans[id(init_expr)]
            self._emit_array_fill_into(plan, data_expr, ty, is_byte_ptr=is_byte_ptr)
        elif isinstance(init_expr, BytesLitExpr):
            bname = self._intern_bytes_literal(init_expr.value)
            if len(init_expr.value) > 0:
                self._emit_line(f"memcpy({data_expr}, {bname}, (size_t){len(init_expr.value)}u);")
        elif isinstance(init_expr, ArrayLitExpr):
            for idx_e, el in enumerate(init_expr.elems):
                ev = self._emit_expr(el)
                if is_byte_ptr:
                    etmp = self._fresh_tmp("ael")
                    self._emit_line(f"{elem_c} {etmp} = {ev};")
                    self._emit_line(
                        f"memcpy({data_expr} + (size_t){idx_e}u * sizeof({elem_c}), &{etmp}, sizeof({elem_c}));"
                    )
                else:
                    self._emit_line(f"{data_expr}[{idx_e}u] = {ev};")
        else:
            assert init_expr is not None
            val_expr = self._emit_fixed_array_value(init_expr, ty)
            if is_ptr:
                self._emit_line(f"memcpy({data_expr}, {val_expr}.data, (size_t){ty.size}u * sizeof({elem_c}));")
            else:
                self._emit_line(f"{c_name} = {val_expr};")

        if not is_uninit:
            self._emit_line(f"(void){c_name};")
        self._bind_var(
            _VarBinding(
                zc_name=bind.name,
                c_name=c_name,
                ty=ty,
                mult=mult,
                storage=dec,
                is_mut=bind.is_mut,
                is_fixed_array_ptr=is_ptr,
                is_fixed_array_const=False,
                is_fixed_array_byte_ptr=is_byte_ptr,
            )
        )

    def _emit_fixed_array_value(self, expr: Expr, ty: FixedArrayTy) -> str:
        """Emit a `FixedArrayTy` expression as a `Zc_ARR_...` struct value."""
        c_ty = self._c_val_type(ty)
        elem_c = self._c_val_type(ty.elem)
        if isinstance(expr, IdentExpr):
            vb = self._lookup_var(expr.name)
            if vb is not None and isinstance(vb.ty, FixedArrayTy):
                if vb.is_fixed_array_ptr:
                    if self._soa_struct_of(vb.ty) is not None:
                        return f"(*{vb.c_name})"
                    tmp = self._fresh_tmp("fval")
                    self._emit_line(f"{c_ty} {tmp};")
                    self._emit_line(
                        f"memcpy({tmp}.data, {vb.c_name}, (size_t){ty.size}u * sizeof({elem_c}));"
                    )
                    return tmp
                return vb.c_name
        return self._emit_expr(expr)

    def _emit_chan_let(
        self,
        bind: IdentBind,
        ty: ChanTy,
        init_expr: ChanNewExpr,
        dec: Optional[VarStorageDecision],
        mult: Mult,
    ) -> None:
        c_name = self._fresh_c_var(bind.name)
        ch_ty_c = self._c_type(ty)
        elem_c = self._c_val_type(ty.elem)
        elem_sz = max(1, c_size_estimate(ty.elem, self.tc.enums, self.tc.structs))
        is_scalar_fast = is_scalar(ty.elem) and elem_sz <= 8
        is_mpsc = init_expr.producers is not None

        cap_is_lit = isinstance(init_expr.cap, LitExpr) and isinstance(init_expr.cap.value, int)
        prod_is_lit = init_expr.producers is None or (
            isinstance(init_expr.producers, LitExpr) and isinstance(init_expr.producers.value, int)
        )

        if cap_is_lit:
            assert isinstance(init_expr.cap, LitExpr) and isinstance(init_expr.cap.value, int)
            pow2_cap_expr = f"{_next_pow2(init_expr.cap.value)}u"
            pow2_cap_const: Optional[int] = _next_pow2(init_expr.cap.value)
        else:
            cap_val = self._emit_expr(init_expr.cap)
            cap_var = self._fresh_tmp("chcap")
            self._emit_line(f"uint32_t {cap_var} = 2u;")
            self._emit_line(
                f"{{ int64_t zc_reqc = (int64_t)({cap_val}); "
                "zc_rt_assert(zc_reqc > 0 && zc_reqc <= (int64_t)ZC_CONC_MAX_CAP, \"chan cap\"); "
                f"while ({cap_var} < (uint32_t)zc_reqc) {{ {cap_var} <<= 1u; }} }}"
            )
            pow2_cap_expr = cap_var
            pow2_cap_const = None

        if not is_mpsc:
            prod_expr = "1u"
            prod_const: Optional[int] = 1
        elif prod_is_lit:
            assert isinstance(init_expr.producers, LitExpr) and isinstance(init_expr.producers.value, int)
            p_val = max(1, min(16, init_expr.producers.value))
            prod_expr = f"{p_val}u"
            prod_const = p_val
        else:
            assert init_expr.producers is not None
            pv = self._emit_expr(init_expr.producers)
            p_var = self._fresh_tmp("chprod")
            self._emit_line(f"uint32_t {p_var} = (uint32_t)({pv});")
            self._emit_line(f"zc_rt_assert({p_var} >= 1u && {p_var} <= ZC_MPSC_MAX_P, \"mpsc producers\");")
            prod_expr = p_var
            prod_const = None

        pp_var = "NULL"
        use_static_chan = self._can_use_static_storage()
        if not is_scalar_fast:
            if pow2_cap_const is not None and prod_const is not None and use_static_chan:
                pages_per_prod = min(64, max(2, pow2_cap_const))
                ret_cap = _next_pow2(pages_per_prod)
                pp_pages = self._fresh_tmp("pp_pages")
                pp_ret = self._fresh_tmp("pp_ret")
                pp_obj = self._fresh_tmp("pp")
                self._emit_line(
                    f"static _Alignas(ZC_CACHELINE_ALIGN) uint8_t {pp_pages}[{prod_const}u * {pages_per_prod}u * ZCRUDP_PAGE_SIZE];"
                )
                self._emit_line(
                    f"static _Alignas(ZC_CACHELINE_ALIGN) uint8_t {pp_ret}[{prod_const}u * ZC_CONC_LANE_STRIDE_BYTES({ret_cap}u)];"
                )
                self._emit_line(f"static _Alignas(ZC_CACHELINE_ALIGN) ZcPingPongPool {pp_obj};")
                self._emit_line(
                    f"zc_rt_assert(zc_pp_init(&{pp_obj}, {pp_pages}, {pp_ret}, {prod_const}u, {pages_per_prod}u, {ret_cap}u) == ZC_CONC_OK, \"pp_init\");"
                )
                pp_var = f"&{pp_obj}"
            else:
                pp_pages_cur = self._fresh_tmp("pp_pcur")
                pp_ret_cur = self._fresh_tmp("pp_rcur")
                pp_obj_cur = self._fresh_tmp("pp_ocur")
                pp_pages_ptr = self._fresh_tmp("pp_pptr")
                pp_ret_ptr = self._fresh_tmp("pp_rptr")
                pp_obj_ptr = self._fresh_tmp("pp_optr")
                ppp = self._fresh_tmp("ppp")
                rc = self._fresh_tmp("rc")
                self._emit_line(f"uint32_t {ppp} = ({pow2_cap_expr} > 64u) ? 64u : (({pow2_cap_expr} < 2u) ? 2u : {pow2_cap_expr});")
                self._emit_line(f"uint32_t {rc} = 2u; while ({rc} < {ppp}) {{ {rc} <<= 1u; }}")
                self._emit_line(f"ZcDpsCursor {pp_pages_cur} = {{0}}, {pp_ret_cur} = {{0}}, {pp_obj_cur} = {{0}};")
                self._emit_line(
                    f"zc_rt_assert(zc_rstack_alloc_cursor(zc_env->rs, zc_env->cur_region, (uint32_t)zc_rt_align32_u64((uint64_t){prod_expr} * (uint64_t){ppp} * (uint64_t)ZCRUDP_PAGE_SIZE + (uint64_t)ZC_CACHELINE_ALIGN), &{pp_pages_cur}) == ZC_RD_OK, \"pp pages cur\");"
                )
                self._emit_line(
                    f"zc_rt_assert(zc_rstack_alloc_cursor(zc_env->rs, zc_env->cur_region, (uint32_t)zc_rt_align32_u64((uint64_t){prod_expr} * (uint64_t)ZC_CONC_LANE_STRIDE_BYTES({rc}) + (uint64_t)ZC_CACHELINE_ALIGN), &{pp_ret_cur}) == ZC_RD_OK, \"pp ret cur\");"
                )
                self._emit_line(
                    f"zc_rt_assert(zc_rstack_alloc_cursor(zc_env->rs, zc_env->cur_region, (uint32_t)zc_rt_align32_u64((uint64_t)sizeof(ZcPingPongPool) + (uint64_t)ZC_CACHELINE_ALIGN), &{pp_obj_cur}) == ZC_RD_OK, \"pp obj cur\");"
                )
                self._emit_line(
                    f"uint8_t *{pp_pages_ptr} = (uint8_t *)((((uintptr_t)(zc_env->rs->buf + zc_env->rs->frames[{pp_pages_cur}.region].base_off + {pp_pages_cur}.start_off) + ZC_CACHELINE_ALIGN - 1u) & ~(uintptr_t)(ZC_CACHELINE_ALIGN - 1u)));"
                )
                self._emit_line(
                    f"uint8_t *{pp_ret_ptr} = (uint8_t *)((((uintptr_t)(zc_env->rs->buf + zc_env->rs->frames[{pp_ret_cur}.region].base_off + {pp_ret_cur}.start_off) + ZC_CACHELINE_ALIGN - 1u) & ~(uintptr_t)(ZC_CACHELINE_ALIGN - 1u)));"
                )
                self._emit_line(
                    f"ZcPingPongPool *{pp_obj_ptr} = (ZcPingPongPool *)((((uintptr_t)(zc_env->rs->buf + zc_env->rs->frames[{pp_obj_cur}.region].base_off + {pp_obj_cur}.start_off) + ZC_CACHELINE_ALIGN - 1u) & ~(uintptr_t)(ZC_CACHELINE_ALIGN - 1u)));"
                )
                self._emit_line(
                    f"zc_rt_assert(zc_pp_init({pp_obj_ptr}, {pp_pages_ptr}, {pp_ret_ptr}, {prod_expr}, {ppp}, {rc}) == ZC_CONC_OK, \"pp_init\");"
                )
                self._cleanup_stack[-1].append(_ScopeCleanup(kind="chan_cursor", c_expr=pp_pages_cur))
                self._cleanup_stack[-1].append(_ScopeCleanup(kind="chan_cursor", c_expr=pp_ret_cur))
                self._cleanup_stack[-1].append(_ScopeCleanup(kind="chan_cursor", c_expr=pp_obj_cur))
                pp_var = pp_obj_ptr

        if not is_mpsc:
            spsc_obj = self._fresh_tmp("spsc")
            if pow2_cap_const is not None and (pow2_cap_const * 8 < _STATIC_BUF_THRESHOLD or use_static_chan):
                slots_buf = self._fresh_tmp("spsc_slots")
                st_kw = "static " if (pow2_cap_const * 8 >= _STATIC_BUF_THRESHOLD and use_static_chan) else ""
                self._emit_line(
                    f"{st_kw}_Alignas(ZC_CACHELINE_ALIGN) uint8_t {slots_buf}[{pow2_cap_const}u * sizeof(uint64_t)];"
                )
                slots_ptr = slots_buf
            else:
                scur = self._fresh_tmp("spsc_cur")
                sptr = self._fresh_tmp("spsc_ptr")
                self._emit_line(f"ZcDpsCursor {scur} = {{0}};")
                self._emit_line(
                    f"zc_rt_assert(zc_rstack_alloc_cursor(zc_env->rs, zc_env->cur_region, (uint32_t)zc_rt_align32_u64((uint64_t){pow2_cap_expr} * (uint64_t)sizeof(uint64_t) + (uint64_t)ZC_CACHELINE_ALIGN), &{scur}) == ZC_RD_OK, \"spsc slots cur\");"
                )
                self._emit_line(
                    f"uint8_t *{sptr} = (uint8_t *)((((uintptr_t)(zc_env->rs->buf + zc_env->rs->frames[{scur}.region].base_off + {scur}.start_off) + ZC_CACHELINE_ALIGN - 1u) & ~(uintptr_t)(ZC_CACHELINE_ALIGN - 1u)));"
                )
                self._cleanup_stack[-1].append(_ScopeCleanup(kind="chan_cursor", c_expr=scur))
                slots_ptr = sptr
            spsc_st_kw = "static _Alignas(ZC_CACHELINE_ALIGN) " if use_static_chan else ""
            self._emit_line(f"{spsc_st_kw}ZcSpscChan {spsc_obj};")
            self._emit_line(
                f"zc_rt_assert(zc_spsc_init(&{spsc_obj}, {slots_ptr}, {pow2_cap_expr}) == ZC_CONC_OK, \"spsc_init\");"
            )
            self._emit_line(
                f"{ch_ty_c} {c_name} = {{ .is_mpsc = false, .is_scalar = {'true' if is_scalar_fast else 'false'}, "
                f".elem_size = (uint32_t)sizeof({elem_c}), .spsc = &{spsc_obj}, .mpsc = NULL, .pool = {pp_var} }};"
            )
        else:
            mpsc_obj = self._fresh_tmp("mpsc")
            if pow2_cap_const is not None and prod_const is not None and use_static_chan:
                slots_buf = self._fresh_tmp("mpsc_slots")
                self._emit_line(
                    f"static _Alignas(ZC_CACHELINE_ALIGN) uint8_t {slots_buf}[{prod_const}u * ZC_CONC_LANE_STRIDE_BYTES({pow2_cap_const}u)];"
                )
                slots_ptr = slots_buf
            else:
                mcur = self._fresh_tmp("mpsc_cur")
                mptr = self._fresh_tmp("mpsc_ptr")
                self._emit_line(f"ZcDpsCursor {mcur} = {{0}};")
                self._emit_line(
                    f"zc_rt_assert(zc_rstack_alloc_cursor(zc_env->rs, zc_env->cur_region, (uint32_t)zc_rt_align32_u64((uint64_t){prod_expr} * (uint64_t)ZC_CONC_LANE_STRIDE_BYTES({pow2_cap_expr}) + (uint64_t)ZC_CACHELINE_ALIGN), &{mcur}) == ZC_RD_OK, \"mpsc slots cur\");"
                )
                self._emit_line(
                    f"uint8_t *{mptr} = (uint8_t *)((((uintptr_t)(zc_env->rs->buf + zc_env->rs->frames[{mcur}.region].base_off + {mcur}.start_off) + ZC_CACHELINE_ALIGN - 1u) & ~(uintptr_t)(ZC_CACHELINE_ALIGN - 1u)));"
                )
                self._cleanup_stack[-1].append(_ScopeCleanup(kind="chan_cursor", c_expr=mcur))
                slots_ptr = mptr
            if use_static_chan:
                self._emit_line(f"static _Alignas(ZC_CACHELINE_ALIGN) ZcMpscWfChan {mpsc_obj};")
                mpsc_ptr_expr = f"&{mpsc_obj}"
            else:
                mobj_cur = self._fresh_tmp("mpsc_ocur")
                self._emit_line(f"ZcDpsCursor {mobj_cur} = {{0}};")
                self._emit_line(
                    f"zc_rt_assert(zc_rstack_alloc_cursor(zc_env->rs, zc_env->cur_region, (uint32_t)zc_rt_align32_u64((uint64_t)sizeof(ZcMpscWfChan) + (uint64_t)ZC_CACHELINE_ALIGN), &{mobj_cur}) == ZC_RD_OK, \"mpsc obj cur\");"
                )
                self._emit_line(
                    f"ZcMpscWfChan *{mpsc_obj} = (ZcMpscWfChan *)((((uintptr_t)(zc_env->rs->buf + zc_env->rs->frames[{mobj_cur}.region].base_off + {mobj_cur}.start_off) + ZC_CACHELINE_ALIGN - 1u) & ~(uintptr_t)(ZC_CACHELINE_ALIGN - 1u)));"
                )
                self._cleanup_stack[-1].append(_ScopeCleanup(kind="chan_cursor", c_expr=mobj_cur))
                mpsc_ptr_expr = mpsc_obj
            self._emit_line(
                f"zc_rt_assert(zc_mpsc_wf_init({mpsc_ptr_expr}, {prod_expr}, {slots_ptr}, {pow2_cap_expr}) == ZC_CONC_OK, \"mpsc_init\");"
            )
            self._emit_line(
                f"{ch_ty_c} {c_name} = {{ .is_mpsc = true, .is_scalar = {'true' if is_scalar_fast else 'false'}, "
                f".elem_size = (uint32_t)sizeof({elem_c}), .spsc = NULL, .mpsc = {mpsc_ptr_expr}, .pool = {pp_var} }};"
            )

        self._emit_line(f"(void){c_name};")
        self._bind_var(
            _VarBinding(
                zc_name=bind.name,
                c_name=c_name,
                ty=ty,
                mult=mult,
                storage=dec,
                is_chan_scalar=is_scalar_fast,
                is_chan_mpsc=is_mpsc,
            )
        )

    # ------------------------------------------------------------------
    # Guard-Dominated & Mask-Bounded Bounds-Check Elimination
    # ------------------------------------------------------------------

    def _record_var_mutation(self, c_name: str) -> None:
        self._guard_state.invalidate_var(c_name)
        for ms in self._mutated_c_names_stack:
            ms.add(c_name)

    def _strip_widening_casts(self, expr: Expr) -> Expr:
        cur = expr
        while isinstance(cur, CastExpr):
            src_ty = self.tc.type_of(cur.expr)
            dst_ty = self.tc.type_of(cur)
            if self._is_lossless_widening_cast(src_ty, dst_ty):
                cur = cur.expr
            else:
                break
        return cur

    def _eval_guarded_const_range(
        self, expr: Expr, _depth: int = 0
    ) -> Optional[Tuple[int, Optional[int]]]:
        ety = self.tc.type_of(expr)
        if not is_int_type(ety):
            return None
        assert isinstance(ety, PrimTy)
        t_lo, t_hi = _INT_TYPE_BOUNDS[ety.name]
        if _depth > 8:
            return (t_lo, t_hi)

        cv = self._const_int_expr(expr)
        if cv is not None and t_lo <= cv <= t_hi:
            return (cv, cv)

        if isinstance(expr, IdentExpr):
            vb = self._lookup_var(expr.name)
            if vb is None or not is_int_type(vb.ty):
                return (t_lo, t_hi)
            g = self._guard_state.var_bounds.get(vb.c_name)
            if g is None:
                return (t_lo, t_hi)
            lo = max(t_lo, g[0])
            hi = min(t_hi, g[1]) if g[1] is not None else t_hi
            return (lo, hi)

        if isinstance(expr, CastExpr):
            src_ty = self.tc.type_of(expr.expr)
            if not is_int_type(src_ty):
                return (t_lo, t_hi)
            ir = self._eval_guarded_const_range(expr.expr, _depth + 1)
            if ir is not None:
                if self._is_lossless_widening_cast(src_ty, ety):
                    return ir
                if ir[1] is not None and t_lo <= ir[0] and ir[1] <= t_hi:
                    return ir
            return (t_lo, t_hi)

        if isinstance(expr, BinExpr):
            if expr.op == "&":
                rm = self._const_int_expr(expr.right)
                if rm is not None and 0 <= rm <= (1 << 31) - 1:
                    return (0, min(rm, t_hi))
                lm = self._const_int_expr(expr.left)
                if lm is not None and 0 <= lm <= (1 << 31) - 1:
                    return (0, min(lm, t_hi))
                return (t_lo, t_hi)
            if expr.op == "%":
                rm = self._const_int_expr(expr.right)
                if rm is not None and 1 <= rm <= (1 << 31) - 1:
                    lr = self._eval_guarded_const_range(expr.left, _depth + 1)
                    if is_unsigned_int_type(self.tc.type_of(expr.left)) or (lr is not None and lr[0] >= 0):
                        return (0, min(rm - 1, t_hi))
                return (t_lo, t_hi)
            if expr.op == "/":
                rm = self._const_int_expr(expr.right)
                if rm is not None and rm >= 1:
                    lr = self._eval_guarded_const_range(expr.left, _depth + 1)
                    if is_unsigned_int_type(self.tc.type_of(expr.left)) or (lr is not None and lr[0] >= 0):
                        lo_q = (lr[0] // rm) if (lr is not None and lr[0] >= 0) else 0
                        hi_q = (lr[1] // rm) if (lr is not None and lr[1] is not None) else t_hi
                        return (max(t_lo, lo_q), min(t_hi, hi_q))
                return (t_lo, t_hi)
            if expr.op == ">>":
                l_ty = self.tc.type_of(expr.left)
                sh = self._const_int_expr(expr.right)
                if is_unsigned_int_type(l_ty) and sh is not None and 0 <= sh < 64:
                    lr = self._eval_guarded_const_range(expr.left, _depth + 1)
                    if lr is not None and lr[0] >= 0 and lr[1] is not None:
                        return (lr[0] >> sh, lr[1] >> sh)
                return (t_lo, t_hi)
            if expr.op in ("+", "-"):
                lr = self._eval_guarded_const_range(expr.left, _depth + 1)
                rr = self._eval_guarded_const_range(expr.right, _depth + 1)
                if lr is not None and rr is not None and lr[1] is not None and rr[1] is not None:
                    if expr.op == "+":
                        nlo, nhi = lr[0] + rr[0], lr[1] + rr[1]
                    else:
                        nlo, nhi = lr[0] - rr[1], lr[1] - rr[0]
                    if t_lo <= nlo and nhi <= t_hi:
                        return (nlo, nhi)
                return (t_lo, t_hi)
            if expr.op == "*":
                lr = self._eval_guarded_const_range(expr.left, _depth + 1)
                rr = self._eval_guarded_const_range(expr.right, _depth + 1)
                if lr is not None and rr is not None and lr[1] is not None and rr[1] is not None:
                    prods = (lr[0] * rr[0], lr[0] * rr[1], lr[1] * rr[0], lr[1] * rr[1])
                    nlo, nhi = min(prods), max(prods)
                    if t_lo <= nlo and nhi <= t_hi:
                        return (nlo, nhi)
                return (t_lo, t_hi)
        return (t_lo, t_hi)

    def _match_arr_len_minus_k(self, expr: Expr) -> Optional[Tuple[str, int]]:
        """Recognize `arr.len()`, `len(arr)`, alias `n`, `(arr.len() as u32|u64)`, or `arr.len() - K` (`K >= 0`)."""
        if isinstance(expr, CastExpr):
            dst_ty = self.tc.type_of(expr)
            if dst_ty in (U32_TY, U64_TY, I64_TY):
                sub = self._match_arr_len_minus_k(expr.expr)
                if sub is not None and sub[1] == 0:
                    return sub
            return None
        if isinstance(expr, IdentExpr):
            vb = self._lookup_var(expr.name)
            if vb is not None and vb.c_name in self._guard_state.len_aliases:
                return (self._guard_state.len_aliases[vb.c_name], 0)
            return None
        if isinstance(expr, FieldExpr) and expr.field == "len":
            if isinstance(expr.target, IdentExpr):
                avb = self._lookup_var(expr.target.name)
                if avb is not None and isinstance(avb.ty, (FixedArrayTy, VarArrayTy, SliceTy)):
                    return (avb.c_name, 0)
            return None
        if isinstance(expr, CallExpr):
            ct = self.tc.call_targets.get(id(expr))
            if ct is not None and ct.kind == "method" and ct.name == "len":
                if isinstance(expr.callee, FieldExpr) and isinstance(expr.callee.target, IdentExpr):
                    avb = self._lookup_var(expr.callee.target.name)
                    if avb is not None and isinstance(avb.ty, (FixedArrayTy, VarArrayTy, SliceTy)):
                        return (avb.c_name, 0)
            if ct is not None and ct.kind == "builtin" and ct.name == "len" and len(expr.args) == 1:
                if isinstance(expr.args[0], IdentExpr):
                    avb = self._lookup_var(expr.args[0].name)
                    if avb is not None and isinstance(avb.ty, (FixedArrayTy, VarArrayTy, SliceTy)):
                        return (avb.c_name, 0)
            return None
        if isinstance(expr, BinExpr) and expr.op == "-" and self.tc.type_of(expr) == I64_TY:
            base = self._match_arr_len_minus_k(expr.left)
            k = self._const_int_expr(expr.right)
            if base is not None and base[1] == 0 and k is not None and 0 <= k <= (1 << 30):
                return (base[0], k)
        return None

    def _canon_add_atom(self, expr: Expr) -> Optional[Tuple[Any, FrozenSet[str]]]:
        cv = self._const_int_expr(expr)
        if cv is not None:
            return (("c", cv), frozenset())
        core = self._strip_widening_casts(expr)
        if isinstance(core, IdentExpr):
            vb = self._lookup_var(core.name)
            if vb is not None and is_int_type(vb.ty):
                return (("v", vb.c_name), frozenset({vb.c_name}))
        return None

    def _canon_add_key(self, expr: Expr) -> Optional[Tuple[Any, FrozenSet[str]]]:
        core = self._strip_widening_casts(expr)
        if isinstance(core, BinExpr) and core.op == "+":
            al = self._canon_add_atom(core.left)
            ar = self._canon_add_atom(core.right)
            if al is not None and ar is not None:
                k1, d1 = al
                k2, d2 = ar
                pair = (k1, k2) if str(k1) <= str(k2) else (k2, k1)
                return (("add", pair), d1 | d2)
        return None

    def _is_nonneg_nonoverflowing_add(self, expr: Expr) -> bool:
        core = self._strip_widening_casts(expr)
        if not (isinstance(core, BinExpr) and core.op == "+"):
            return False
        ety = self.tc.type_of(core)
        if not isinstance(ety, PrimTy) or ety.name not in _INT_TYPE_BOUNDS:
            return False
        _, t_hi = _INT_TYPE_BOUNDS[ety.name]
        lr = self._eval_guarded_const_range(core.left)
        rr = self._eval_guarded_const_range(core.right)
        if lr is None or rr is None or lr[1] is None or rr[1] is None:
            return False
        return lr[0] >= 0 and rr[0] >= 0 and (lr[1] + rr[1] <= t_hi)

    def _extract_cond_facts(self, cond: Expr, positive: bool, gs: _GuardState) -> None:
        if isinstance(cond, ChainedCmpExpr):
            if positive:
                for k, op in enumerate(cond.ops):
                    synth = BinExpr(
                        op=op,
                        left=cond.operands[k],
                        right=cond.operands[k + 1],
                        span=cond.span,
                    )
                    self._extract_cond_facts(synth, True, gs)
            return
        if isinstance(cond, UnaryExpr) and cond.op == "!":
            self._extract_cond_facts(cond.operand, not positive, gs)
            return
        if isinstance(cond, BinExpr):
            if cond.op == "&&" and positive:
                self._extract_cond_facts(cond.left, True, gs)
                rhs_muts, _ = self._collect_mutated_in_expr(cond.right)
                for nm in rhs_muts:
                    vb_m = self._lookup_var(nm)
                    if vb_m is not None:
                        gs.invalidate_var(vb_m.c_name)
                self._extract_cond_facts(cond.right, True, gs)
                return
            if cond.op == "||" and not positive:
                self._extract_cond_facts(cond.left, False, gs)
                rhs_muts, _ = self._collect_mutated_in_expr(cond.right)
                for nm in rhs_muts:
                    vb_m = self._lookup_var(nm)
                    if vb_m is not None:
                        gs.invalidate_var(vb_m.c_name)
                self._extract_cond_facts(cond.right, False, gs)
                return
            if cond.op in ("<", "<=", ">", ">=", "==", "!="):
                cmp_muts, _ = self._collect_mutated_in_expr(cond)
                if cmp_muts:
                    return
                op = cond.op
                if not positive:
                    flip = {
                        "<": ">=",
                        "<=": ">",
                        ">": "<=",
                        ">=": "<",
                        "==": "!=",
                        "!=": "==",
                    }
                    op = flip[op]
                if op == "!=":
                    return
                lhs, rhs = cond.left, cond.right
                if op in (">", ">="):
                    lhs, rhs = rhs, lhs
                    op = "<" if op == ">" else "<="

                # 0. Brique 9: Record exact-integer polyhedral constraint / 2D product guard
                self._poly_record_cmp(lhs, op, rhs, gs)

                # 1. Constant comparisons: lhs {<, <=, ==} rhs
                c_rhs = self._const_int_expr(rhs)
                c_lhs = self._const_int_expr(lhs)
                lhs_core = self._strip_widening_casts(lhs)
                rhs_core = self._strip_widening_casts(rhs)
                if isinstance(lhs_core, IdentExpr) and c_rhs is not None:
                    vb = self._lookup_var(lhs_core.name)
                    if vb is not None and is_int_type(vb.ty):
                        if op == "<":
                            gs.refine_bound(vb.c_name, None, c_rhs - 1)
                        elif op == "<=":
                            gs.refine_bound(vb.c_name, None, c_rhs)
                        else:
                            gs.refine_bound(vb.c_name, c_rhs, c_rhs)
                if isinstance(rhs_core, IdentExpr) and c_lhs is not None:
                    vb = self._lookup_var(rhs_core.name)
                    if vb is not None and is_int_type(vb.ty):
                        if op == "<":
                            gs.refine_bound(vb.c_name, c_lhs + 1, None)
                        elif op == "<=":
                            gs.refine_bound(vb.c_name, c_lhs, None)
                        else:
                            gs.refine_bound(vb.c_name, c_lhs, c_lhs)

                # 2. Array length lower bound: C {<, <=, ==} arr.len()
                rhs_len = self._match_arr_len_minus_k(rhs)
                if rhs_len is not None and rhs_len[1] == 0 and c_lhs is not None and c_lhs >= 0:
                    gs.add_min_len(rhs_len[0], c_lhs + 1 if op == "<" else c_lhs)

                # 3. Variable or additive expression < / <= arr.len() - k
                if rhs_len is not None and op in ("<", "<=", "=="):
                    arr_c, k = rhs_len
                    if op == "==":
                        if k == 0 and isinstance(lhs_core, IdentExpr):
                            vb = self._lookup_var(lhs_core.name)
                            if vb is not None and is_int_type(vb.ty):
                                gs.add_le_len(vb.c_name, arr_c)
                    else:
                        margin = (k + 1) if op == "<" else k
                        if margin == 0 and isinstance(lhs_core, IdentExpr):
                            vb = self._lookup_var(lhs_core.name)
                            if vb is not None and is_int_type(vb.ty):
                                gs.add_le_len(vb.c_name, arr_c)
                        elif margin >= 1:
                            if isinstance(lhs_core, IdentExpr):
                                vb = self._lookup_var(lhs_core.name)
                                if vb is not None and is_int_type(vb.ty):
                                    gs.add_margin(vb.c_name, arr_c, margin)
                            elif isinstance(lhs_core, BinExpr) and lhs_core.op == "+":
                                # Temporarily inspect nonneg/nonoverflow under gs
                                saved_gs = self._guard_state
                                self._guard_state = gs
                                try:
                                    safe_add = self._is_nonneg_nonoverflowing_add(lhs_core)
                                    lr_add = self._eval_guarded_const_range(lhs_core.left)
                                    rr_add = self._eval_guarded_const_range(lhs_core.right)
                                finally:
                                    self._guard_state = saved_gs
                                add_ty = self.tc.type_of(lhs_core)
                                # Exact overflow-free uint64_t comparison is emitted in BinExpr for
                                # `i64 + i64` when both operands are statically proven `>= 0`!
                                overflow_free_i64_add = (
                                    lhs is lhs_core
                                    and add_ty == I64_TY
                                    and self.tc.type_of(rhs) == I64_TY
                                    and lr_add is not None
                                    and rr_add is not None
                                    and lr_add[0] >= 0
                                    and rr_add[0] >= 0
                                )
                                ck_deps = self._canon_add_key(lhs_core)
                                if safe_add or overflow_free_i64_add:
                                    if ck_deps is not None:
                                        gs.add_expr_margin(ck_deps[0], arr_c, margin, ck_deps[1])
                                    # Also check `base + const_c < / <= arr.len()` -> margin for `base`
                                    for b_e, c_e in ((lhs_core.left, lhs_core.right), (lhs_core.right, lhs_core.left)):
                                        cc = self._const_int_expr(c_e)
                                        bc = self._strip_widening_casts(b_e)
                                        if cc is not None and cc >= 0 and isinstance(bc, IdentExpr):
                                            bvb = self._lookup_var(bc.name)
                                            if bvb is not None and is_int_type(bvb.ty):
                                                gs.add_margin(bvb.c_name, arr_c, margin + cc)
                                elif is_unsigned_int_type(add_ty) and margin == 1 and ck_deps is not None:
                                    # Wrapping unsigned `(base + s) < arr.len()` ONLY proves the exact same
                                    # arithmetic width (never a widened `(base as i64) + (s as i64)`!).
                                    assert isinstance(add_ty, PrimTy)
                                    wrap_key = ("add_wrap", add_ty.name, ck_deps[0])
                                    gs.add_expr_margin(wrap_key, arr_c, 1, ck_deps[1])
                        elif margin == 0 and isinstance(lhs_core, BinExpr) and lhs_core.op == "+":
                            # `base + K <= arr.len()` (`op == "<="`, `k == 0`, so `margin == 0` for `base + K`,
                            # which gives `margin = K` for `base` when `base + K` is non-overflowing!)
                            saved_gs = self._guard_state
                            self._guard_state = gs
                            try:
                                safe_add = self._is_nonneg_nonoverflowing_add(lhs_core)
                                lr_add = self._eval_guarded_const_range(lhs_core.left)
                                rr_add = self._eval_guarded_const_range(lhs_core.right)
                            finally:
                                self._guard_state = saved_gs
                            add_ty = self.tc.type_of(lhs_core)
                            overflow_free_i64_add = (
                                lhs is lhs_core
                                and add_ty == I64_TY
                                and self.tc.type_of(rhs) == I64_TY
                                and lr_add is not None
                                and rr_add is not None
                                and lr_add[0] >= 0
                                and rr_add[0] >= 0
                            )
                            if safe_add or overflow_free_i64_add:
                                for b_e, c_e in ((lhs_core.left, lhs_core.right), (lhs_core.right, lhs_core.left)):
                                    cc = self._const_int_expr(c_e)
                                    bc = self._strip_widening_casts(b_e)
                                    if cc is not None and cc >= 1 and isinstance(bc, IdentExpr):
                                        bvb = self._lookup_var(bc.name)
                                        if bvb is not None and is_int_type(bvb.ty):
                                            gs.add_margin(bvb.c_name, arr_c, cc)

    # ------------------------------------------------------------------
    # Brique 9: Polyhedral Farkas Certificate Synthesis (Exact Integer)
    # ------------------------------------------------------------------

    @staticmethod
    def _aff_add(
        a: Tuple[Dict[str, int], int], b: Tuple[Dict[str, int], int], sign: int = 1
    ) -> Tuple[Dict[str, int], int]:
        m = dict(a[0])
        for k, v in b[0].items():
            nv = m.get(k, 0) + sign * v
            if nv == 0:
                m.pop(k, None)
            else:
                m[k] = nv
        return m, a[1] + sign * b[1]

    @staticmethod
    def _aff_scale(a: Tuple[Dict[str, int], int], k: int) -> Tuple[Dict[str, int], int]:
        if k == 0:
            return {}, 0
        return ({v: c * k for v, c in a[0].items()}, a[1] * k)

    def _is_nonwrapping_arith(
        self, expr: Expr, gs: Optional[_GuardState] = None
    ) -> bool:
        """Return True iff integer UnaryExpr/BinExpr `expr` cannot wrap modulo 2^W in C11."""
        ety = self.tc.type_of(expr)
        if not isinstance(ety, PrimTy):
            return False
        ii = parse_int_prim_name(ety.name)
        if ii is None:
            return False
        signed, width = ii
        # Native C11 signed 32/64-bit arithmetic never silently wraps (overflow is UB/trapped).
        if signed and width in (32, 64):
            return True
        if ety.name in _INT_TYPE_BOUNDS:
            t_lo, t_hi = _INT_TYPE_BOUNDS[ety.name]
        elif signed:
            t_lo, t_hi = -(1 << (width - 1)), (1 << (width - 1)) - 1
        else:
            t_lo, t_hi = 0, (1 << width) - 1
        saved_gs = self._guard_state
        if gs is not None:
            self._guard_state = gs
        try:
            if isinstance(expr, UnaryExpr) and expr.op == "-":
                r = self._eval_guarded_const_range(expr.operand)
                return r is not None and r[1] is not None and t_lo <= -r[1] and -r[0] <= t_hi
            if isinstance(expr, BinExpr) and expr.op in ("+", "-", "*"):
                lr = self._eval_guarded_const_range(expr.left)
                rr = self._eval_guarded_const_range(expr.right)
                if lr is None or rr is None or lr[1] is None or rr[1] is None:
                    return False
                if expr.op == "+":
                    return t_lo <= lr[0] + rr[0] and lr[1] + rr[1] <= t_hi
                if expr.op == "-":
                    return t_lo <= lr[0] - rr[1] and lr[1] - rr[0] <= t_hi
                prods = (lr[0] * rr[0], lr[0] * rr[1], lr[1] * rr[0], lr[1] * rr[1])
                return t_lo <= min(prods) and max(prods) <= t_hi
            return False
        finally:
            self._guard_state = saved_gs

    def _extract_affine(
        self,
        expr: Expr,
        extra_var_map: Optional[Dict[str, str]] = None,
        gs: Optional[_GuardState] = None,
    ) -> Optional[Tuple[Dict[str, int], int]]:
        """Extract exact integer affine form `(coeffs_map, const)` from `expr`, or None."""
        c_val = self._const_int_expr(expr)
        if c_val is not None:
            return {}, c_val
        core = self._strip_widening_casts(expr)
        if isinstance(core, LitExpr) and core.kind in ("int", "byte") and isinstance(core.value, int):
            return {}, core.value
        if isinstance(core, IdentExpr):
            if extra_var_map is not None and core.name in extra_var_map:
                return {extra_var_map[core.name]: 1}, 0
            if core.name in self.tc.consts and self.tc.consts[core.name].const_int is not None:
                return {}, int(self.tc.consts[core.name].const_int)
            vb = self._lookup_var(core.name)
            if vb is not None and is_int_type(vb.ty):
                return {vb.c_name: 1}, 0
            return None
        # `arr.len` or `len(arr)`
        if isinstance(core, FieldExpr) and core.field == "len":
            t_ty = self.tc.type_of(core.target)
            if isinstance(t_ty, FixedArrayTy):
                return {}, t_ty.size
            if isinstance(core.target, IdentExpr) and isinstance(t_ty, (SliceTy, VarArrayTy)):
                vb = self._lookup_var(core.target.name)
                if vb is not None:
                    return {f"__len:{vb.c_name}": 1}, 0
            return None
        if isinstance(core, CallExpr):
            ct = self.tc.call_targets.get(id(core))
            if ct is not None and ct.kind == "builtin" and ct.name == "len" and len(core.args) == 1:
                t_ty = self.tc.type_of(core.args[0])
                if isinstance(t_ty, FixedArrayTy):
                    return {}, t_ty.size
                if isinstance(core.args[0], IdentExpr) and isinstance(t_ty, (SliceTy, VarArrayTy)):
                    vb = self._lookup_var(core.args[0].name)
                    if vb is not None:
                        return {f"__len:{vb.c_name}": 1}, 0
            return None
        if isinstance(core, UnaryExpr) and core.op == "-":
            if not self._is_nonwrapping_arith(core, gs=gs):
                return None
            sub = self._extract_affine(core.operand, extra_var_map, gs=gs)
            return self._aff_scale(sub, -1) if sub is not None else None
        if isinstance(core, BinExpr):
            if core.op not in ("+", "-", "*"):
                return None
            if not self._is_nonwrapping_arith(core, gs=gs):
                return None
            if core.op == "+":
                la = self._extract_affine(core.left, extra_var_map, gs=gs)
                ra = self._extract_affine(core.right, extra_var_map, gs=gs)
                if la is not None and ra is not None:
                    return self._aff_add(la, ra, 1)
                return None
            if core.op == "-":
                la = self._extract_affine(core.left, extra_var_map, gs=gs)
                ra = self._extract_affine(core.right, extra_var_map, gs=gs)
                if la is not None and ra is not None:
                    return self._aff_add(la, ra, -1)
                return None
            if core.op == "*":
                la = self._extract_affine(core.left, extra_var_map, gs=gs)
                ra = self._extract_affine(core.right, extra_var_map, gs=gs)
                if la is not None and ra is not None:
                    if not la[0]:
                        return self._aff_scale(ra, la[1])
                    if not ra[0]:
                        return self._aff_scale(la, ra[1])
                return None
        return None

    def _extract_2d_stencil_index(
        self,
        expr: Expr,
        extra_var_map: Optional[Dict[str, str]] = None,
        gs: Optional[_GuardState] = None,
    ) -> Optional[Tuple[Tuple[Dict[str, int], int], Tuple[Dict[str, int], int], Tuple[Dict[str, int], int]]]:
        """Match `row * W + col` (or `col + row * W` / `row * W - col` / `row * W`) -> `(row_aff, W_aff, col_aff)`."""
        core = self._strip_widening_casts(expr)

        def _split_mul(e: Expr) -> Optional[Tuple[Tuple[Dict[str, int], int], Tuple[Dict[str, int], int]]]:
            ec = self._strip_widening_casts(e)
            if isinstance(ec, BinExpr) and ec.op == "*" and self._is_nonwrapping_arith(ec, gs=gs):
                a1 = self._extract_affine(ec.left, extra_var_map, gs=gs)
                a2 = self._extract_affine(ec.right, extra_var_map, gs=gs)
                if a1 is not None and a2 is not None:
                    return (a1, a2)
            return None

        if isinstance(core, BinExpr) and core.op in ("+", "-") and self._is_nonwrapping_arith(core, gs=gs):
            m_left = _split_mul(core.left)
            if m_left is not None:
                col_a = self._extract_affine(core.right, extra_var_map, gs=gs)
                if col_a is not None:
                    if core.op == "-":
                        col_a = self._aff_scale(col_a, -1)
                    return (m_left[0], m_left[1], col_a)
            if core.op == "+":
                m_right = _split_mul(core.right)
                if m_right is not None:
                    col_a = self._extract_affine(core.left, extra_var_map, gs=gs)
                    if col_a is not None:
                        return (m_right[0], m_right[1], col_a)
        m_only = _split_mul(core)
        if m_only is not None:
            return (m_only[0], m_only[1], ({}, 0))
        return None

    def _match_arr_len_ident(self, expr: Expr) -> Optional[str]:
        core = self._strip_widening_casts(expr)
        if isinstance(core, FieldExpr) and core.field == "len" and isinstance(core.target, IdentExpr):
            vb = self._lookup_var(core.target.name)
            if vb is not None and isinstance(vb.ty, (SliceTy, VarArrayTy, FixedArrayTy)):
                return vb.c_name
        if isinstance(core, CallExpr):
            ct = self.tc.call_targets.get(id(core))
            if ct is not None and ct.kind == "builtin" and ct.name == "len" and len(core.args) == 1:
                if isinstance(core.args[0], IdentExpr):
                    vb = self._lookup_var(core.args[0].name)
                    if vb is not None and isinstance(vb.ty, (SliceTy, VarArrayTy, FixedArrayTy)):
                        return vb.c_name
        return None

    def _poly_record_cmp(self, lhs: Expr, op: str, rhs: Expr, gs: _GuardState) -> None:
        """Record exact linear inequality or 2D product bound (`H * W <= arr.len`) into `gs`."""
        la = self._extract_affine(lhs, gs=gs)
        ra = self._extract_affine(rhs, gs=gs)
        if la is not None and ra is not None:
            diff_m, diff_c = self._aff_add(la, ra, -1)
            if op == "<":
                gs.add_poly_le(diff_m, -1 - diff_c)
            elif op == "<=":
                gs.add_poly_le(diff_m, -diff_c)
            elif op == "==":
                gs.add_poly_le(diff_m, -diff_c)
                gs.add_poly_le({k: -v for k, v in diff_m.items()}, diff_c)
            return

        # 2D product bound: `H * W <= arr.len` or `H * W == arr.len` (non-wrapping multiply only!)
        if op in ("<=", "=="):
            lhs_c = self._strip_widening_casts(lhs)
            rhs_arr = self._match_arr_len_ident(rhs)
            if rhs_arr is not None and isinstance(lhs_c, BinExpr) and lhs_c.op == "*" and self._is_nonwrapping_arith(lhs_c, gs=gs):
                ha = self._extract_affine(lhs_c.left, gs=gs)
                wa = self._extract_affine(lhs_c.right, gs=gs)
                if ha is not None and wa is not None:
                    gs.len_products.append((rhs_arr, ha, wa))
            if op == "==":
                rhs_c = self._strip_widening_casts(rhs)
                lhs_arr = self._match_arr_len_ident(lhs)
                if lhs_arr is not None and isinstance(rhs_c, BinExpr) and rhs_c.op == "*" and self._is_nonwrapping_arith(rhs_c, gs=gs):
                    ha = self._extract_affine(rhs_c.left, gs=gs)
                    wa = self._extract_affine(rhs_c.right, gs=gs)
                    if ha is not None and wa is not None:
                        gs.len_products.append((lhs_arr, ha, wa))

    def _poly_record_subslice_aff(
        self,
        slice_c: str,
        target_expr: Expr,
        lo_aff: Tuple[Dict[str, int], int],
        hi_aff: Tuple[Dict[str, int], int],
    ) -> None:
        if not isinstance(target_expr, IdentExpr):
            return
        bvb = self._lookup_var(target_expr.name)
        if bvb is None:
            return
        base_c = bvb.c_name
        # Record `len(slice_c) == hi_aff - lo_aff`
        span_m, span_c = self._aff_add(hi_aff, lo_aff, -1)
        len_key = f"__len:{slice_c}"
        c_le = dict(span_m)
        c_le[len_key] = c_le.get(len_key, 0) - 1
        self._guard_state.add_poly_le(c_le, -span_c)
        c_ge = {k: -v for k, v in span_m.items()}
        c_ge[len_key] = c_ge.get(len_key, 0) + 1
        self._guard_state.add_poly_le(c_ge, span_c)
        # Also record validated subslice facts: 0 <= lo_aff <= hi_aff <= base_len
        self._guard_state.add_poly_le({k: -v for k, v in lo_aff[0].items()}, lo_aff[1])
        lo_m_hi, lo_c_hi = self._aff_add(lo_aff, hi_aff, -1)
        self._guard_state.add_poly_le(lo_m_hi, -lo_c_hi)
        if isinstance(bvb.ty, FixedArrayTy):
            self._guard_state.add_poly_le(hi_aff[0], bvb.ty.size - hi_aff[1])
        else:
            hi_m_len = dict(hi_aff[0])
            hi_m_len[f"__len:{base_c}"] = hi_m_len.get(f"__len:{base_c}", 0) - 1
            self._guard_state.add_poly_le(hi_m_len, -hi_aff[1])

        self._guard_state.slice_ranges[slice_c] = (base_c, lo_aff, hi_aff)
        # Immediately check Farkas disjointness against existing sibling slices of `base_c`
        for other_c, (other_base, _, _) in list(self._guard_state.slice_ranges.items()):
            if other_c != slice_c and other_base == base_c:
                self._farkas_check_disjoint_slices(other_c, slice_c)

    def _poly_record_subslice_binding(
        self, slice_c: str, target_expr: Expr, start_expr: Expr, end_expr: Expr
    ) -> None:
        lo_aff = self._extract_affine(start_expr)
        hi_aff = self._extract_affine(end_expr)
        if lo_aff is not None and hi_aff is not None:
            self._poly_record_subslice_aff(slice_c, target_expr, lo_aff, hi_aff)

    def _build_poly_matrix(
        self, gs: _GuardState, extra_vars: Sequence[str] = ()
    ) -> Tuple[List[str], List[List[int]], List[int]]:
        """Assemble dense exact-integer polyhedron `A x <= b` over active variables."""
        rows_map: List[Tuple[Dict[str, int], int]] = list(gs.poly_constraints)
        vars_set: Set[str] = set(extra_vars)
        for cm, _ in rows_map:
            vars_set.update(cm.keys())
        # Include var_bounds for referenced variables
        for v in list(vars_set):
            if v.startswith("__len:"):
                arr_c = v[len("__len:"):]
                rows_map.append(({v: -1}, 0))
                min_l = gs.arr_min_len.get(arr_c, 0)
                if min_l > 0:
                    rows_map.append(({v: -1}, -min_l))
            else:
                if v in gs.var_bounds:
                    lo, hi = gs.var_bounds[v]
                    if lo > -(1 << 60):
                        rows_map.append(({v: -1}, -lo))
                    if hi is not None and hi < (1 << 60):
                        rows_map.append(({v: 1}, hi))
                # Unsigned variable lower bound
                for scope in reversed(self._scopes):
                    found_u = False
                    for vb in scope.values():
                        if vb.c_name == v and is_unsigned_int_type(vb.ty):
                            rows_map.append(({v: -1}, 0))
                            ii = parse_int_prim_name(vb.ty.name) if isinstance(vb.ty, PrimTy) else None
                            if ii is not None and ii[1] <= 16:
                                rows_map.append(({v: 1}, (1 << ii[1]) - 1))
                            found_u = True
                            break
                    if found_u:
                        break
        vars_list = sorted(vars_set)
        vidx = {v: i for i, v in enumerate(vars_list)}
        d = len(vars_list)
        A: List[List[int]] = []
        b: List[int] = []
        seen_rows: Set[Tuple[Tuple[int, ...], int]] = set()
        for cm, rhs in rows_map:
            row = [0] * d
            nonzero = False
            for k, val in cm.items():
                if k in vidx and val != 0:
                    row[vidx[k]] = val
                    nonzero = True
            if not nonzero:
                continue
            key = (tuple(row), rhs)
            if key not in seen_rows:
                seen_rows.add(key)
                A.append(row)
                b.append(rhs)
        return vars_list, A, b

    @staticmethod
    def _aff_to_vec(aff: Tuple[Dict[str, int], int], vars_list: List[str]) -> Tuple[List[int], int]:
        m, c0 = aff
        return [m.get(v, 0) for v in vars_list], c0

    def _record_farkas_cert(
        self,
        site: str,
        vars_list: List[str],
        bundle: Dict[str, Any],
    ) -> None:
        if self._cert_sink is None:
            return
        if not _FARKAS_MOD.verify_cert_bundle(bundle):
            return
        fn_name = self._cur_fn.name if self._cur_fn is not None else "<module>"
        dedup_key = f"{fn_name}|{bundle.get('kind')}|{site}|{bundle.get('idx') or bundle.get('row') or bundle.get('r1')}|{bundle.get('col')}|{bundle.get('len') or bundle.get('H') or bundle.get('r2')}|{bundle.get('W')}"
        if dedup_key in self._farkas_seen_keys:
            return
        self._farkas_seen_keys.add(dedup_key)
        entry = dict(bundle)
        entry["fn_name"] = fn_name
        entry["site"] = site
        entry["vars"] = list(vars_list)
        entry["poly"] = {"A": bundle["A"], "b": bundle["b"]}
        self._cert_sink.append(entry)

    def _farkas_try_upper_const(
        self, aff: Tuple[Dict[str, int], int], upper_val: int, gs: Optional[_GuardState] = None
    ) -> bool:
        use_gs = self._guard_state if gs is None else gs
        vars_list, A, b = self._build_poly_matrix(use_gs, extra_vars=list(aff[0].keys()))
        c_vec, c0 = self._aff_to_vec(aff, vars_list)
        cert, _ = _FARKAS_MOD.solve_farkas_upper(A, b, c_vec, c0, upper_val)
        return cert is not None

    def _farkas_record_for_loop_bce(self, stmt: ForStmt, arr_name: str, arr_size: int) -> None:
        if self._cert_sink is None:
            return
        loop_gs = self._guard_state.copy()
        iv_key = f"__soa_{stmt.var}"
        sa = self._extract_affine(stmt.start)
        ea = self._extract_affine(stmt.end)
        if sa is None or ea is None:
            return
        # sa <= iv_key <= ea - 1
        c_lo = dict(sa[0])
        c_lo[iv_key] = c_lo.get(iv_key, 0) - 1
        loop_gs.add_poly_le(c_lo, -sa[1])
        c_hi = {k: -v for k, v in ea[0].items()}
        c_hi[iv_key] = c_hi.get(iv_key, 0) + 1
        loop_gs.add_poly_le(c_hi, ea[1] - 1)
        vars_list, A, b = self._build_poly_matrix(loop_gs, extra_vars=[iv_key])
        idx_c, idx_c0 = self._aff_to_vec(({iv_key: 1}, 0), vars_list)
        bundle, _ = _FARKAS_MOD.generate_bce_bundle(A, b, idx_c, idx_c0, arr_size)
        if bundle is not None:
            self._record_farkas_cert(f"{arr_name}[{stmt.var}] (soa-simd)", vars_list, bundle)

    def _farkas_check_disjoint_slices(self, c1: str, c2: str) -> bool:
        pair = (c1, c2) if c1 <= c2 else (c2, c1)
        if pair in self._guard_state.disjoint_pairs:
            return True
        r1_info = self._guard_state.slice_ranges.get(c1)
        r2_info = self._guard_state.slice_ranges.get(c2)
        if r1_info is None or r2_info is None:
            return False
        base1, lo1, hi1 = r1_info
        base2, lo2, hi2 = r2_info
        if base1 != base2:
            return False
        extra = set(lo1[0].keys()) | set(hi1[0].keys()) | set(lo2[0].keys()) | set(hi2[0].keys())
        vars_list, A, b = self._build_poly_matrix(self._guard_state, extra_vars=list(extra))
        r1_lo_c, r1_lo_c0 = self._aff_to_vec(lo1, vars_list)
        r1_hi_c, r1_hi_c0 = self._aff_to_vec(hi1, vars_list)
        r2_lo_c, r2_lo_c0 = self._aff_to_vec(lo2, vars_list)
        r2_hi_c, r2_hi_c0 = self._aff_to_vec(hi2, vars_list)
        r1_spec = {"lo": {"c": r1_lo_c, "c0": r1_lo_c0}, "hi": {"c": r1_hi_c, "c0": r1_hi_c0}}
        r2_spec = {"lo": {"c": r2_lo_c, "c0": r2_lo_c0}, "hi": {"c": r2_hi_c, "c0": r2_hi_c0}}
        bundle, _ = _FARKAS_MOD.generate_disjoint_bundle(A, b, r1_spec, r2_spec)
        if bundle is not None and _FARKAS_MOD.verify_cert_bundle(bundle):
            self._guard_state.disjoint_pairs.add(pair)
            self._record_farkas_cert(f"disjoint({c1}, {c2})", vars_list, bundle)
            return True
        return False

    def _farkas_try_subslice_bounds(self, target_expr: Expr, start_expr: Expr, end_expr: Expr) -> bool:
        lo_aff = self._extract_affine(start_expr)
        hi_aff = self._extract_affine(end_expr)
        if lo_aff is None or hi_aff is None:
            return False
        arr_ty = self.tc.type_of(target_expr)
        if isinstance(arr_ty, FixedArrayTy):
            len_aff: Tuple[Dict[str, int], int] = ({}, arr_ty.size)
            arr_label = target_expr.name if isinstance(target_expr, IdentExpr) else "arr"
        elif isinstance(target_expr, IdentExpr) and isinstance(arr_ty, (SliceTy, VarArrayTy)):
            vb = self._lookup_var(target_expr.name)
            if vb is None:
                return False
            len_aff = ({f"__len:{vb.c_name}": 1}, 0)
            arr_label = target_expr.name
        else:
            return False
        extra = set(lo_aff[0].keys()) | set(hi_aff[0].keys()) | set(len_aff[0].keys())
        vars_list, A, b = self._build_poly_matrix(self._guard_state, extra_vars=list(extra))
        lo_c, lo_c0 = self._aff_to_vec(lo_aff, vars_list)
        hi_c, hi_c0 = self._aff_to_vec(hi_aff, vars_list)
        len_c, len_c0 = self._aff_to_vec(len_aff, vars_list)
        c1, _ = _FARKAS_MOD.solve_farkas_lower(A, b, lo_c, lo_c0, 0)
        if c1 is None:
            return False
        diff_lh = [lo_c[k] - hi_c[k] for k in range(len(vars_list))]
        c2, _ = _FARKAS_MOD.solve_farkas_upper(A, b, diff_lh, lo_c0 - hi_c0, 0)
        if c2 is None:
            return False
        diff_hl = [hi_c[k] - len_c[k] for k in range(len(vars_list))]
        c3, _ = _FARKAS_MOD.solve_farkas_upper(A, b, diff_hl, hi_c0 - len_c0, 0)
        if c3 is None:
            return False
        # Emit certified upper bundle proving hi <= len
        bundle = {
            "kind": "upper",
            "A": A,
            "b": b,
            "expr": {"c": diff_hl, "c0": hi_c0 - len_c0},
            "U": 0,
            "cert": {"p": c3[0], "q": c3[1]},
        }
        self._record_farkas_cert(f"subslice({arr_label})", vars_list, bundle)
        return True

    def _farkas_try_bce(
        self,
        arr_expr: Expr,
        idx_expr: Expr,
        width: int = 1,
        *,
        gs_override: Optional[_GuardState] = None,
        extra_var_map: Optional[Dict[str, str]] = None,
    ) -> bool:
        """Synthesize & verify a Brique 9 Farkas BCE or 2D-stencil certificate for `arr_expr[idx_expr]`."""
        if width <= 0:
            return False
        use_gs = self._guard_state if gs_override is None else gs_override
        arr_ty = self.tc.type_of(arr_expr)
        if not isinstance(arr_ty, (FixedArrayTy, SliceTy, VarArrayTy)):
            return False
        arr_c_name: Optional[str] = None
        arr_label = arr_expr.name if isinstance(arr_expr, IdentExpr) else "arr"
        if isinstance(arr_expr, IdentExpr):
            avb = self._lookup_var(arr_expr.name)
            if avb is not None:
                arr_c_name = avb.c_name

        idx_ty = self.tc.type_of(idx_expr)
        # Overflow safety: allow 64-bit integers and unsigned <= 32-bit integers (or constant-bounded)
        idx_safe_no_overflow = idx_ty in (I64_TY, U64_TY) or is_unsigned_int_type(idx_ty)

        # 1. Try 2D Stencil Lifting: `row * W + col` with `0 <= row < H`, `0 <= col < W`, `H * W <= arr.len`
        if width == 1 and idx_safe_no_overflow:
            st_match = self._extract_2d_stencil_index(idx_expr, extra_var_map, gs=use_gs)
            if st_match is not None:
                row_a, w_a, col_a = st_match
                candidates_hw: List[Tuple[Tuple[Dict[str, int], int], Tuple[Dict[str, int], int], Tuple[Dict[str, int], int], Tuple[Dict[str, int], int]]] = []
                # Case A: FixedArrayTy with constant W
                if isinstance(arr_ty, FixedArrayTy):
                    if not w_a[0] and w_a[1] > 0:
                        h_val = arr_ty.size // w_a[1]
                        if h_val >= 1 and h_val * w_a[1] <= arr_ty.size:
                            candidates_hw.append((row_a, col_a, ({}, h_val), w_a))
                    if not row_a[0] and row_a[1] > 0:
                        h_val = arr_ty.size // row_a[1]
                        if h_val >= 1 and h_val * row_a[1] <= arr_ty.size:
                            candidates_hw.append((w_a, col_a, ({}, h_val), row_a))
                # Case B: Symbolic H * W <= arr.len guard
                if arr_c_name is not None:
                    for ac, h_prod, w_prod in use_gs.len_products:
                        if ac != arr_c_name:
                            continue
                        if w_a == w_prod:
                            candidates_hw.append((row_a, col_a, h_prod, w_prod))
                        if row_a == w_prod:
                            candidates_hw.append((w_a, col_a, h_prod, w_prod))
                        if w_a == h_prod:
                            candidates_hw.append((row_a, col_a, w_prod, h_prod))
                        if row_a == h_prod:
                            candidates_hw.append((w_a, col_a, w_prod, h_prod))

                for r_aff, c_aff, h_aff, ww_aff in candidates_hw:
                    extra_v = (
                        set(r_aff[0].keys())
                        | set(c_aff[0].keys())
                        | set(h_aff[0].keys())
                        | set(ww_aff[0].keys())
                    )
                    vars_list, A, b = self._build_poly_matrix(use_gs, extra_vars=list(extra_v))
                    rc, rc0 = self._aff_to_vec(r_aff, vars_list)
                    cc, cc0 = self._aff_to_vec(c_aff, vars_list)
                    h_spec: Any = h_aff[1] if not h_aff[0] else {"c": self._aff_to_vec(h_aff, vars_list)[0], "c0": h_aff[1]}
                    w_spec: Any = ww_aff[1] if not ww_aff[0] else {"c": self._aff_to_vec(ww_aff, vars_list)[0], "c0": ww_aff[1]}
                    bundle, _ = _FARKAS_MOD.generate_2d_stencil_bundle(
                        A, b, {"c": rc, "c0": rc0}, {"c": cc, "c0": cc0}, h_spec, w_spec
                    )
                    if bundle is not None and _FARKAS_MOD.verify_cert_bundle(bundle):
                        self._record_farkas_cert(f"{arr_label}[2d_stencil]", vars_list, bundle)
                        return True

        # 2. Try 1D Affine BCE: `0 <= idx` and `idx + (width - 1) < arr.len`
        if not idx_safe_no_overflow:
            # Allow i32/smaller signed only if simple IdentExpr or constant
            core_i = self._strip_widening_casts(idx_expr)
            if not isinstance(core_i, (IdentExpr, LitExpr)):
                return False
        idx_aff = self._extract_affine(idx_expr, extra_var_map, gs=use_gs)
        if idx_aff is None:
            return False
        extra_v = set(idx_aff[0].keys())
        if isinstance(arr_ty, FixedArrayTy):
            len_is_const = True
            len_const_val = arr_ty.size
        elif arr_c_name is not None:
            len_is_const = False
            len_var = f"__len:{arr_c_name}"
            extra_v.add(len_var)
        else:
            return False

        vars_list, A, b = self._build_poly_matrix(use_gs, extra_vars=list(extra_v))
        idx_c, idx_c0 = self._aff_to_vec(idx_aff, vars_list)
        if len_is_const:
            len_spec: Any = len_const_val
        else:
            len_spec = {"c": [1 if v == len_var else 0 for v in vars_list], "c0": 0}

        if width == 1:
            bundle, _ = _FARKAS_MOD.generate_bce_bundle(A, b, idx_c, idx_c0, len_spec)
            if bundle is not None and _FARKAS_MOD.verify_cert_bundle(bundle):
                self._record_farkas_cert(f"{arr_label}[affine]", vars_list, bundle)
                return True
        else:
            cert_lo, _ = _FARKAS_MOD.solve_farkas_lower(A, b, idx_c, idx_c0, 0)
            if cert_lo is not None:
                bundle, _ = _FARKAS_MOD.generate_bce_bundle(A, b, idx_c, idx_c0 + width - 1, len_spec)
                if bundle is not None and _FARKAS_MOD.verify_cert_bundle(bundle):
                    self._record_farkas_cert(f"{arr_label}[affine+{width}]", vars_list, bundle)
                    return True
        return False

    def _can_elide_bounds_check(self, arr_expr: Expr, idx_expr: Expr, width: int = 1) -> bool:
        """Soundly prove `0 <= idx` and `idx + width <= arr.len()` with zero overflow."""
        if width <= 0:
            return False
        if self._cert_sink is not None:
            if self._farkas_try_bce(arr_expr, idx_expr, width=width):
                return True
        arr_ty = self.tc.type_of(arr_expr)
        arr_min_len = arr_ty.size if isinstance(arr_ty, FixedArrayTy) else 0
        arr_c_name: Optional[str] = None
        if isinstance(arr_expr, IdentExpr):
            avb = self._lookup_var(arr_expr.name)
            if avb is not None:
                arr_c_name = avb.c_name
                arr_min_len = max(arr_min_len, self._guard_state.arr_min_len.get(arr_c_name, 0))
        elif isinstance(arr_expr, SubSliceExpr):
            c_st = self._const_int_expr(arr_expr.start)
            c_en = self._const_int_expr(arr_expr.end)
            if c_st is not None and c_en is not None and 0 <= c_st <= c_en:
                arr_min_len = max(arr_min_len, c_en - c_st)
            else:
                lo_aff = self._extract_affine(arr_expr.start)
                hi_aff = self._extract_affine(arr_expr.end)
                if lo_aff is not None and hi_aff is not None:
                    span_m, span_c = self._aff_add(hi_aff, lo_aff, -1)
                    if not span_m and span_c >= 0:
                        arr_min_len = max(arr_min_len, span_c)
        elif isinstance(arr_expr, CallExpr):
            ct_sl = self.tc.call_targets.get(id(arr_expr))
            if ct_sl is not None and ct_sl.kind == "builtin" and ct_sl.name in ("slice", "mut_slice") and len(arr_expr.args) == 3:
                clen = self._const_int_expr(arr_expr.args[2])
                if clen is not None and clen >= 0:
                    arr_min_len = max(arr_min_len, clen)

        # 1. Constant-interval proof (covers u8 on len>=256, idx & mask, out[17+k], etc.)
        ir = self._eval_guarded_const_range(idx_expr)
        if ir is not None and ir[0] >= 0 and ir[1] is not None and (ir[1] + width) <= arr_min_len:
            return True

        if arr_c_name is None:
            return False

        core_idx = self._strip_widening_casts(idx_expr)

        # 2. Guard-dominated variable proof (`if pos < arr.len()`, `while pos < arr.len()`)
        if isinstance(core_idx, IdentExpr):
            ivb = self._lookup_var(core_idx.name)
            if ivb is not None and is_int_type(ivb.ty):
                ir_v = self._eval_guarded_const_range(core_idx)
                if ir_v is not None and ir_v[0] >= 0:
                    if self._guard_state.var_margin.get((ivb.c_name, arr_c_name), 0) >= width:
                        return True

        # 3. Guard-dominated additive proof (`if base + s < arr.len()` or `base <= arr.len() - S`)
        if isinstance(core_idx, BinExpr) and core_idx.op == "+":
            sum_ty = self.tc.type_of(core_idx)
            ck_deps = self._canon_add_key(core_idx)
            if ck_deps is not None:
                em = self._guard_state.expr_margin.get((ck_deps[0], arr_c_name))
                if em is not None and em[0] >= width:
                    return True
                if isinstance(sum_ty, PrimTy):
                    wrap_key = ("add_wrap", sum_ty.name, ck_deps[0])
                    em_w = self._guard_state.expr_margin.get((wrap_key, arr_c_name))
                    if em_w is not None and em_w[0] >= width:
                        return True
            if sum_ty in (I64_TY, U64_TY, U32_TY):
                for b_e, o_e in ((core_idx.left, core_idx.right), (core_idx.right, core_idx.left)):
                    b_core = self._strip_widening_casts(b_e)
                    if isinstance(b_core, IdentExpr):
                        bvb = self._lookup_var(b_core.name)
                        if bvb is not None and is_int_type(bvb.ty):
                            br = self._eval_guarded_const_range(b_core)
                            orng = self._eval_guarded_const_range(o_e)
                            if (
                                br is not None
                                and br[0] >= 0
                                and orng is not None
                                and orng[0] >= 0
                                and orng[1] is not None
                            ):
                                m = self._guard_state.var_margin.get((bvb.c_name, arr_c_name), 0)
                                if m >= orng[1] + width:
                                    return True

        # 4. Brique 9 Polyhedral Farkas BCE & 2D-stencil lifting
        if self._cert_sink is None:
            if self._farkas_try_bce(arr_expr, idx_expr, width=width):
                return True

        return False

    def _collect_mutated_in_expr(self, expr: Expr) -> Tuple[Set[str], Dict[str, List[Optional[int]]]]:
        """Collect outer `zc_name`s mutated or shrunk inside `expr` plus additive step increments."""
        mutated: Set[str] = set()
        inc_steps: Dict[str, List[Optional[int]]] = {}

        def _bind_names(b: LetBind, out: Set[str]) -> None:
            if isinstance(b, IdentBind):
                out.add(b.name)
            elif isinstance(b, TupleBind):
                for sb in b.elems:
                    _bind_names(sb, out)

        def _walk_e(e: Expr, shadowed: Set[str]) -> None:
            if isinstance(e, Block):
                ns = set(shadowed)
                for st in e.stmts:
                    _walk_s(st, ns)
                if e.tail_expr is not None:
                    _walk_e(e.tail_expr, ns)
            elif isinstance(e, (RegionExpr, RawBlockExpr)):
                _walk_e(e.body, shadowed)
            elif isinstance(e, IfExpr):
                ns_if = set(shadowed)
                for ci in e.cond_inits:
                    _walk_e(ci.init, ns_if)
                    if ci.is_decl:
                        ns_if.add(ci.name)
                    elif ci.name not in ns_if:
                        mutated.add(ci.name)
                        inc_steps.setdefault(ci.name, []).append(None)
                _walk_e(e.cond, ns_if)
                _walk_e(e.then_block, ns_if)
                if e.else_branch is not None:
                    _walk_e(e.else_branch, ns_if)
            elif isinstance(e, ChainedCmpExpr):
                for opnd in e.operands:
                    _walk_e(opnd, shadowed)
            elif isinstance(e, TernaryExpr):
                _walk_e(e.cond, shadowed)
                _walk_e(e.then_expr, shadowed)
                _walk_e(e.else_expr, shadowed)
            elif isinstance(e, MatchExpr):
                _walk_e(e.scrutinee, shadowed)
                for arm in e.arms:
                    ns = set(shadowed)
                    self._collect_pat_var_names(arm.pattern, ns)
                    _walk_e(arm.body, ns)
            elif isinstance(e, CallExpr):
                ct = self.tc.call_targets.get(id(e))
                if ct is not None and ct.kind == "builtin" and ct.name in ("pop", "push") and e.args:
                    if isinstance(e.args[0], IdentExpr) and e.args[0].name not in shadowed:
                        mutated.add(e.args[0].name)
                        inc_steps.setdefault(e.args[0].name, []).append(None)
                elif ct is not None and ct.kind == "fn":
                    callee_info = self.tc.fns.get(ct.name)
                    if callee_info is not None:
                        for a, p in zip(e.args, callee_info.params):
                            if (
                                isinstance(a, IdentExpr)
                                and a.name not in shadowed
                                and (
                                    p.by_ref
                                    or (
                                        isinstance(p.ty, VarArrayTy)
                                        and (p.is_mut or p.mult == Mult.ONE)
                                    )
                                )
                            ):
                                mutated.add(a.name)
                                inc_steps.setdefault(a.name, []).append(None)
                            elif p.by_ref:
                                cur_lv: Expr = a
                                while isinstance(cur_lv, (FieldExpr, IndexExpr)):
                                    cur_lv = cur_lv.target
                                if isinstance(cur_lv, IdentExpr) and cur_lv.name not in shadowed:
                                    mutated.add(cur_lv.name)
                                    inc_steps.setdefault(cur_lv.name, []).append(None)
                for a in e.args:
                    _walk_e(a, shadowed)
            elif isinstance(e, StructLitExpr):
                for _, fe in e.fields:
                    _walk_e(fe, shadowed)
            elif isinstance(e, TryExpr):
                _walk_e(e.expr, shadowed)
            elif isinstance(e, (BinExpr, IndexExpr)):
                _walk_e(e.left if isinstance(e, BinExpr) else e.target, shadowed)
                _walk_e(e.right if isinstance(e, BinExpr) else e.index, shadowed)
            elif isinstance(e, SubSliceExpr):
                _walk_e(e.target, shadowed)
                _walk_e(e.start, shadowed)
                _walk_e(e.end, shadowed)
            elif isinstance(e, (UnaryExpr, FieldExpr, TupleIndexExpr, CastExpr)):
                sub = e.operand if isinstance(e, UnaryExpr) else (e.expr if isinstance(e, CastExpr) else e.target)
                _walk_e(sub, shadowed)
            elif isinstance(e, (TupleExpr, VarArrayLitExpr, ArrayLitExpr)):
                for el in e.elems:
                    _walk_e(el, shadowed)
            elif isinstance(e, ArrayRepeatExpr):
                _walk_e(e.value, shadowed)
            elif isinstance(e, ArrayFillExpr):
                for el in e.prefix:
                    _walk_e(el, shadowed)
                for ent in e.entries:
                    _walk_e(ent.start, shadowed)
                    if ent.end is not None:
                        _walk_e(ent.end, shadowed)
                    _walk_e(ent.value, shadowed)
                if e.fill is not None:
                    _walk_e(e.fill, shadowed)
            elif isinstance(e, RangeExpr):
                _walk_e(e.start, shadowed)
                _walk_e(e.end, shadowed)
            elif isinstance(e, VarArrayNewExpr):
                _walk_e(e.cap, shadowed)

        def _walk_s(s: Stmt, shadowed: Set[str]) -> None:
            if isinstance(s, LetStmt):
                if s.init is not None:
                    _walk_e(s.init, shadowed)
                _bind_names(s.bind, shadowed)
            elif isinstance(s, AssignStmt):
                if isinstance(s.target, IdentExpr) and s.target.name not in shadowed:
                    nm = s.target.name
                    mutated.add(nm)
                    step_k: Optional[int] = None
                    if s.op == "+":
                        k = self._const_int_expr(s.value)
                        if k is not None and 0 <= k <= 1000000:
                            step_k = k
                    elif s.op is None and isinstance(s.value, BinExpr) and s.value.op == "+":
                        if isinstance(s.value.left, IdentExpr) and s.value.left.name == nm:
                            k = self._const_int_expr(s.value.right)
                            if k is not None and 0 <= k <= 1000000:
                                step_k = k
                        elif isinstance(s.value.right, IdentExpr) and s.value.right.name == nm:
                            k = self._const_int_expr(s.value.left)
                            if k is not None and 0 <= k <= 1000000:
                                step_k = k
                    inc_steps.setdefault(nm, []).append(step_k)
                else:
                    _walk_e(s.target, shadowed)
                _walk_e(s.value, shadowed)
            elif isinstance(s, WhileStmt):
                ns_w = set(shadowed)
                for ci in s.cond_inits:
                    _walk_e(ci.init, ns_w)
                    if ci.is_decl:
                        ns_w.add(ci.name)
                    elif ci.name not in ns_w:
                        mutated.add(ci.name)
                        inc_steps.setdefault(ci.name, []).append(None)
                _walk_e(s.cond, ns_w)
                _walk_e(s.body, ns_w)
            elif isinstance(s, (ForStmt, ParForStmt)):
                _walk_e(s.start, shadowed)
                _walk_e(s.end, shadowed)
                ns = set(shadowed)
                ns.add(s.var)
                _walk_e(s.body, ns)
            elif isinstance(s, ReturnStmt) and s.value is not None:
                _walk_e(s.value, shadowed)
            elif isinstance(s, BlockYieldStmt) and s.value is not None:
                _walk_e(s.value, shadowed)
            elif isinstance(s, ExprStmt):
                _walk_e(s.expr, shadowed)

        _walk_e(expr, set())
        return mutated, inc_steps

    def _collect_mutated_in_block(self, block: Block) -> Tuple[Set[str], Dict[str, List[Optional[int]]]]:
        """Collect outer `zc_name`s mutated or shrunk inside `block` plus additive step increments."""
        return self._collect_mutated_in_expr(block)

    def _cond_bounds_var_to_len(self, cond: Expr, var_c: str, var_name: str) -> bool:
        """Return True iff `cond` being true implies `var < some_arr.len()` or `var + K <= some_arr.len()`."""
        probe = _GuardState()
        probe.refine_bound(var_c, 0, 0xFFFFFFFF + 1000000)
        self._extract_cond_facts(cond, True, probe)
        return any(idx_c == var_c for (idx_c, _) in probe.var_margin)

    def _is_pure_const_expr(self, expr: Expr) -> bool:
        """Return True iff `expr` is strictly side-effect-free (no calls/mutations)."""
        if isinstance(expr, (LitExpr, IdentExpr)):
            return True
        if isinstance(expr, UnaryExpr):
            return self._is_pure_const_expr(expr.operand)
        if isinstance(expr, CastExpr):
            return self._is_pure_const_expr(expr.expr)
        if isinstance(expr, BinExpr):
            return self._is_pure_const_expr(expr.left) and self._is_pure_const_expr(expr.right)
        return False

    def _is_expr_nonneg_for_divmod(self, expr: Expr, _depth: int = 0) -> bool:
        """Return True iff `expr` is statically proven `>= 0` (via `var_bounds` or loop `nonneg_invariants`).

        Used ONLY by `_try_emit_nonneg_pow2_divmod` (strictly isolated from BCE `var_bounds`).
        """
        if _depth > 8:
            return False
        lr = self._eval_guarded_const_range(expr)
        if lr is not None and lr[0] >= 0:
            return True
        if isinstance(expr, IdentExpr):
            vb = self._lookup_var(expr.name)
            return vb is not None and vb.c_name in self._guard_state.nonneg_invariants
        if isinstance(expr, CastExpr):
            src_ty = self.tc.type_of(expr.expr)
            dst_ty = self.tc.type_of(expr)
            if is_int_type(src_ty) and is_int_type(dst_ty) and self._is_lossless_widening_cast(src_ty, dst_ty):
                return self._is_expr_nonneg_for_divmod(expr.expr, _depth + 1)
            return False
        if isinstance(expr, BinExpr):
            if expr.op in ("+", "*", "|", "^"):
                return self._is_expr_nonneg_for_divmod(expr.left, _depth + 1) and self._is_expr_nonneg_for_divmod(
                    expr.right, _depth + 1
                )
            if expr.op in ("/", "%"):
                k = self._const_int_expr(expr.right)
                return k is not None and k >= 1 and self._is_expr_nonneg_for_divmod(expr.left, _depth + 1)
            if expr.op == ">>":
                sh = self._const_int_expr(expr.right)
                return sh is not None and 0 <= sh < 64 and self._is_expr_nonneg_for_divmod(expr.left, _depth + 1)
        return False

    def _try_emit_nonneg_pow2_divmod(
        self,
        op: str,
        left_expr: Expr,
        right_expr: Expr,
        res_ty: Type,
        *,
        lhs_c_override: Optional[str] = None,
    ) -> Optional[str]:
        """Sound strength reduction for signed `x / 2^k` and `x % 2^k` when `x >= 0` is statically proven.

        Strictly fail-closed: requires `res_ty` in `{i32, i64}`, `right_expr` a pure constant power of 2
        with `2 <= P <= 2^(W-2)`, and `_is_expr_nonneg_for_divmod(left_expr)`.
        """
        if op not in ("/", "%") or res_ty not in (I32_TY, I64_TY):
            return None
        if not self._is_pure_const_expr(right_expr):
            return None
        p = self._const_int_expr(right_expr)
        if p is None or p < 2 or (p & (p - 1)) != 0:
            return None
        width = 64 if res_ty == I64_TY else 32
        shift = p.bit_length() - 1
        if shift < 1 or shift > width - 2:
            return None
        if not self._is_expr_nonneg_for_divmod(left_expr):
            return None
        lhs_c = lhs_c_override if lhs_c_override is not None else self._emit_expr(left_expr)
        pl = _paren_operand(lhs_c)
        if width == 64:
            if op == "%":
                return f"((int64_t)((uint64_t){pl} & UINT64_C({p - 1})))"
            return f"((int64_t)((uint64_t){pl} >> {shift}u))"
        if op == "%":
            return f"((int32_t)((uint32_t){pl} & UINT32_C({p - 1})))"
        return f"((int32_t)((uint32_t){pl} >> {shift}u))"

    def _var_preserves_nonneg_in_loop(
        self,
        body: Block,
        var_name: str,
        pre_gs: _GuardState,
        loop_mut_names: Set[str],
        width: int,
    ) -> bool:
        """Return True iff every mutation/use of `var_name` in `body` preserves `var_name >= 0`.

        Strictly fail-closed on any address-taking, `mut` call argument, closure capture,
        wrapping arithmetic (`+%`, `-%`, `*%`), subtraction/negation, or unrecognized AST node.
        """
        max_pos_mask = (1 << (width - 1)) - 1
        ok = True

        def _bind_names(b: LetBind, out: Set[str]) -> None:
            if isinstance(b, IdentBind):
                out.add(b.name)
            elif isinstance(b, TupleBind):
                for sb in b.elems:
                    _bind_names(sb, out)

        def _is_nonneg_rhs(e: Expr, shadowed: Set[str], depth: int = 0) -> bool:
            if depth > 12:
                return False
            c = self._const_int_expr(e)
            if c is not None and c >= 0:
                return True
            if isinstance(e, IdentExpr):
                if e.name in shadowed:
                    return False
                if e.name == var_name:
                    return True
                vb_o = self._lookup_var(e.name)
                if vb_o is None or not is_int_type(vb_o.ty):
                    return False
                if is_unsigned_int_type(vb_o.ty):
                    return True
                if e.name in loop_mut_names:
                    return False
                gb = pre_gs.var_bounds.get(vb_o.c_name)
                return (gb is not None and gb[0] >= 0) or (vb_o.c_name in pre_gs.nonneg_invariants)
            if isinstance(e, CastExpr):
                src_ty = self.tc.type_of(e.expr)
                dst_ty = self.tc.type_of(e)
                if is_int_type(src_ty) and is_int_type(dst_ty) and self._is_lossless_widening_cast(src_ty, dst_ty):
                    return _is_nonneg_rhs(e.expr, shadowed, depth + 1)
                return False
            if isinstance(e, BinExpr):
                if e.op in ("+", "*", "|", "^"):
                    return _is_nonneg_rhs(e.left, shadowed, depth + 1) and _is_nonneg_rhs(
                        e.right, shadowed, depth + 1
                    )
                if e.op in ("/", "%"):
                    k = self._const_int_expr(e.right)
                    if k is not None and k >= 1:
                        return _is_nonneg_rhs(e.left, shadowed, depth + 1)
                    return False
                if e.op == ">>":
                    sh = self._const_int_expr(e.right)
                    if sh is not None and 0 <= sh < width:
                        return _is_nonneg_rhs(e.left, shadowed, depth + 1)
                    return False
                if e.op == "&":
                    rm = self._const_int_expr(e.right)
                    if rm is not None and 0 <= rm <= max_pos_mask:
                        return True
                    lm = self._const_int_expr(e.left)
                    if lm is not None and 0 <= lm <= max_pos_mask:
                        return True
                    return _is_nonneg_rhs(e.left, shadowed, depth + 1) and _is_nonneg_rhs(
                        e.right, shadowed, depth + 1
                    )
                return False
            if isinstance(e, TernaryExpr):
                return _is_nonneg_rhs(e.then_expr, shadowed, depth + 1) and _is_nonneg_rhs(
                    e.else_expr, shadowed, depth + 1
                )
            return False

        def _is_target_var(t: Expr, shadowed: Set[str]) -> bool:
            return isinstance(t, IdentExpr) and t.name == var_name and var_name not in shadowed

        def _walk_e(e: Expr, shadowed: Set[str]) -> None:
            nonlocal ok
            if not ok:
                return
            if isinstance(e, (LitExpr, IdentExpr, SizeofExpr, UninitExpr)):
                return
            if isinstance(e, Block):
                ns = set(shadowed)
                for st in e.stmts:
                    _walk_s(st, ns)
                    if not ok:
                        return
                if e.tail_expr is not None:
                    _walk_e(e.tail_expr, ns)
                return
            if isinstance(e, RegionExpr):
                _walk_e(e.body, shadowed)
                return
            if isinstance(e, IfExpr):
                ns = set(shadowed)
                for ci in getattr(e, "cond_inits", ()):
                    _walk_e(ci.init, ns)
                    if ci.is_decl:
                        ns.add(ci.name)
                    elif ci.name == var_name and var_name not in ns:
                        ok = False
                        return
                _walk_e(e.cond, ns)
                _walk_e(e.then_block, ns)
                if e.else_branch is not None:
                    _walk_e(e.else_branch, shadowed)
                return
            if isinstance(e, MatchExpr):
                _walk_e(e.scrutinee, shadowed)
                for arm in e.arms:
                    ns = set(shadowed)
                    self._collect_pat_var_names(arm.pattern, ns)
                    _walk_e(arm.body, ns)
                return
            if isinstance(e, TernaryExpr):
                _walk_e(e.cond, shadowed)
                _walk_e(e.then_expr, shadowed)
                _walk_e(e.else_expr, shadowed)
                return
            if isinstance(e, ChainedCmpExpr):
                for opnd in e.operands:
                    _walk_e(opnd, shadowed)
                return
            if isinstance(e, BinExpr):
                _walk_e(e.left, shadowed)
                _walk_e(e.right, shadowed)
                return
            if isinstance(e, UnaryExpr):
                if e.op in ("&", "&mut"):
                    if _is_target_var(e.operand, shadowed):
                        ok = False
                        return
                _walk_e(e.operand, shadowed)
                return
            if isinstance(e, CallExpr):
                _walk_e(e.callee, shadowed)
                ct = self.tc.call_targets.get(id(e))
                fn_info = self.tc.fns.get(ct.name) if (ct is not None and ct.kind in ("fn", "method")) else None
                for a_idx, arg in enumerate(e.args):
                    if _is_target_var(arg, shadowed):
                        # Fail closed unless callee is a known ZC fn taking a non-mut value param
                        if fn_info is None:
                            ok = False
                            return
                        p_idx = a_idx + (1 if ct is not None and ct.kind == "method" else 0)
                        if (
                            p_idx >= len(fn_info.params)
                            or fn_info.params[p_idx].is_mut
                            or fn_info.params[p_idx].by_ref
                        ):
                            ok = False
                            return
                    _walk_e(arg, shadowed)
                return
            if isinstance(e, IndexExpr):
                _walk_e(e.target, shadowed)
                _walk_e(e.index, shadowed)
                return
            if isinstance(e, SubSliceExpr):
                _walk_e(e.target, shadowed)
                _walk_e(e.start, shadowed)
                _walk_e(e.end, shadowed)
                return
            if isinstance(e, (FieldExpr, TupleIndexExpr, TryExpr)):
                _walk_e(e.target if not isinstance(e, TryExpr) else e.expr, shadowed)
                return
            if isinstance(e, CastExpr):
                _walk_e(e.expr, shadowed)
                return
            if isinstance(e, (TupleExpr, VarArrayLitExpr, ArrayLitExpr)):
                for el in e.elems:
                    _walk_e(el, shadowed)
                return
            if isinstance(e, ArrayRepeatExpr):
                _walk_e(e.value, shadowed)
                return
            if isinstance(e, RangeExpr):
                _walk_e(e.start, shadowed)
                _walk_e(e.end, shadowed)
                return
            if isinstance(e, StructLitExpr):
                for _, fe in e.fields:
                    _walk_e(fe, shadowed)
                return
            if isinstance(e, VarArrayNewExpr):
                _walk_e(e.cap, shadowed)
                return
            # Fail closed on ClosureExpr, RawBlockExpr, ParallelExpr, ParReduceExpr, or unknown exprs
            ok = False

        def _walk_s(st: Stmt, shadowed: Set[str]) -> None:
            nonlocal ok
            if not ok:
                return
            if isinstance(st, LetStmt):
                if st.init is not None:
                    _walk_e(st.init, shadowed)
                _bind_names(st.bind, shadowed)
                return
            if isinstance(st, AssignStmt):
                _walk_e(st.value, shadowed)
                if not ok:
                    return
                if _is_target_var(st.target, shadowed):
                    if st.op is None:
                        if not _is_nonneg_rhs(st.value, shadowed):
                            ok = False
                    elif st.op in ("+", "*", "|", "^"):
                        if not _is_nonneg_rhs(st.value, shadowed):
                            ok = False
                    elif st.op in ("/", "%"):
                        k = self._const_int_expr(st.value)
                        if k is None or k < 1:
                            ok = False
                    elif st.op == ">>":
                        sh = self._const_int_expr(st.value)
                        if sh is None or not (0 <= sh < width):
                            ok = False
                    elif st.op == "&":
                        pass  # sign bit of var is already 0, so (var & anything) >= 0
                    else:
                        ok = False
                    return
                _walk_e(st.target, shadowed)
                return
            if isinstance(st, ExprStmt):
                _walk_e(st.expr, shadowed)
                return
            if isinstance(st, ReturnStmt):
                if st.value is not None:
                    _walk_e(st.value, shadowed)
                return
            if isinstance(st, (BreakStmt, ContinueStmt)):
                return
            if isinstance(st, ForStmt):
                _walk_e(st.start, shadowed)
                _walk_e(st.end, shadowed)
                ns = set(shadowed)
                ns.add(st.var)
                _walk_e(st.body, ns)
                return
            if isinstance(st, WhileStmt):
                ns = set(shadowed)
                for ci in getattr(st, "cond_inits", ()):
                    _walk_e(ci.init, ns)
                    if ci.is_decl:
                        ns.add(ci.name)
                    elif ci.name == var_name and var_name not in ns:
                        ok = False
                        return
                _walk_e(st.cond, ns)
                _walk_e(st.body, ns)
                return
            # Fail closed on any other statement kind
            ok = False

        _walk_e(body, set())
        return ok

    def _var_all_mutations_guarded_monotone(
        self,
        expr: Expr,
        var_name: str,
        var_c: str,
        *,
        initial_guarded: bool = False,
    ) -> bool:
        """Return True iff every mutation of `var_name` in `expr` is `var = var + k` (`0 <= k <= 1e6`)
        whose cumulative increment since the dominating `< arr.len()` guard never exceeds `1_000_000`
        (and never runs unguarded inside a nested `for`/`while` loop).

        Inductive invariant: if `0 <= var <= UINT32_MAX + 1_000_000` at entry, it remains so everywhere!"""
        _STEP_BUDGET = 1000000
        saw_mut = False
        ok = True

        def _bind_names(b: LetBind, out: Set[str]) -> None:
            if isinstance(b, IdentBind):
                out.add(b.name)
            elif isinstance(b, TupleBind):
                for sb in b.elems:
                    _bind_names(sb, out)

        def _step_of_rhs(rhs: Expr) -> Optional[int]:
            if isinstance(rhs, BinExpr) and rhs.op == "+":
                if isinstance(rhs.left, IdentExpr) and rhs.left.name == var_name:
                    k = self._const_int_expr(rhs.right)
                    if k is not None and 0 <= k <= _STEP_BUDGET:
                        return k
                if isinstance(rhs.right, IdentExpr) and rhs.right.name == var_name:
                    k = self._const_int_expr(rhs.left)
                    if k is not None and 0 <= k <= _STEP_BUDGET:
                        return k
            return None

        def _walk_e(e: Expr, shadowed: Set[str], budget_rem: int) -> Tuple[bool, int]:
            """Return `(mutated_var, remaining_budget_after_e)`."""
            nonlocal ok
            if not ok:
                return False, -1
            if isinstance(e, Block):
                ns = set(shadowed)
                cur_b = budget_rem
                mut_any = False
                for st in e.stmts:
                    m_st, cur_b = _walk_s(st, ns, cur_b)
                    mut_any = mut_any or m_st
                    if isinstance(st, (ReturnStmt, BreakStmt, ContinueStmt)):
                        return mut_any, cur_b
                if e.tail_expr is not None:
                    m_t, cur_b = _walk_e(e.tail_expr, ns, cur_b)
                    mut_any = mut_any or m_t
                return mut_any, cur_b
            if isinstance(e, RegionExpr):
                return _walk_e(e.body, shadowed, budget_rem)
            if isinstance(e, IfExpr):
                m_c, _ = _walk_e(e.cond, shadowed, -1)
                eff_b = -1 if m_c else budget_rem
                then_b = (
                    _STEP_BUDGET
                    if (
                        var_name not in shadowed
                        and not m_c
                        and self._cond_bounds_var_to_len(e.cond, var_c, var_name)
                    )
                    else eff_b
                )
                m_t, rem_t = _walk_e(e.then_block, shadowed, then_b)
                if e.else_branch is not None:
                    m_el, rem_el = _walk_e(e.else_branch, shadowed, eff_b)
                else:
                    m_el, rem_el = False, eff_b
                return (m_c or m_t or m_el), min(rem_t, rem_el)
            if isinstance(e, MatchExpr):
                m_s, _ = _walk_e(e.scrutinee, shadowed, -1)
                eff_b = -1 if m_s else budget_rem
                mut_any = m_s
                min_rem = eff_b
                for arm in e.arms:
                    ns = set(shadowed)
                    self._collect_pat_var_names(arm.pattern, ns)
                    m_a, rem_a = _walk_e(arm.body, ns, eff_b)
                    mut_any = mut_any or m_a
                    if rem_a < min_rem:
                        min_rem = rem_a
                return mut_any, min_rem
            if isinstance(e, CallExpr):
                mut_any = False
                for a in e.args:
                    m_a, _ = _walk_e(a, shadowed, -1)
                    mut_any = mut_any or m_a
                return mut_any, (-1 if mut_any else budget_rem)
            if isinstance(e, (BinExpr, IndexExpr)):
                m1, _ = _walk_e(e.left if isinstance(e, BinExpr) else e.target, shadowed, -1)
                m2, _ = _walk_e(e.right if isinstance(e, BinExpr) else e.index, shadowed, -1)
                mut_any = m1 or m2
                return mut_any, (-1 if mut_any else budget_rem)
            if isinstance(e, SubSliceExpr):
                m1, _ = _walk_e(e.target, shadowed, -1)
                m2, _ = _walk_e(e.start, shadowed, -1)
                m3, _ = _walk_e(e.end, shadowed, -1)
                mut_any = m1 or m2 or m3
                return mut_any, (-1 if mut_any else budget_rem)
            if isinstance(e, (UnaryExpr, FieldExpr, TupleIndexExpr, CastExpr)):
                sub = e.operand if isinstance(e, UnaryExpr) else (e.expr if isinstance(e, CastExpr) else e.target)
                m1, _ = _walk_e(sub, shadowed, -1)
                return m1, (-1 if m1 else budget_rem)
            if isinstance(e, (TupleExpr, VarArrayLitExpr, ArrayLitExpr)):
                mut_any = False
                for el in e.elems:
                    m_el, _ = _walk_e(el, shadowed, -1)
                    mut_any = mut_any or m_el
                return mut_any, (-1 if mut_any else budget_rem)
            if isinstance(e, ArrayRepeatExpr):
                m1, _ = _walk_e(e.value, shadowed, -1)
                return m1, (-1 if m1 else budget_rem)
            if isinstance(e, ArrayFillExpr):
                mut_any = False
                for el in e.prefix:
                    m_el, _ = _walk_e(el, shadowed, -1)
                    mut_any = mut_any or m_el
                for ent in e.entries:
                    m1, _ = _walk_e(ent.start, shadowed, -1)
                    m2 = _walk_e(ent.end, shadowed, -1)[0] if ent.end is not None else False
                    m3, _ = _walk_e(ent.value, shadowed, -1)
                    mut_any = mut_any or m1 or m2 or m3
                if e.fill is not None:
                    m_f, _ = _walk_e(e.fill, shadowed, -1)
                    mut_any = mut_any or m_f
                return mut_any, (-1 if mut_any else budget_rem)
            if isinstance(e, RangeExpr):
                m1, _ = _walk_e(e.start, shadowed, -1)
                m2, _ = _walk_e(e.end, shadowed, -1)
                mut_any = m1 or m2
                return mut_any, (-1 if mut_any else budget_rem)
            if isinstance(e, VarArrayNewExpr):
                m1, _ = _walk_e(e.cap, shadowed, -1)
                return m1, (-1 if m1 else budget_rem)
            if isinstance(e, StructLitExpr):
                mut_any = False
                for _, fe in e.fields:
                    m_fe, _ = _walk_e(fe, shadowed, -1)
                    mut_any = mut_any or m_fe
                return mut_any, (-1 if mut_any else budget_rem)
            if isinstance(e, TryExpr):
                m1, _ = _walk_e(e.expr, shadowed, -1)
                return m1, (-1 if m1 else budget_rem)
            return False, budget_rem

        def _walk_s(s: Stmt, shadowed: Set[str], budget_rem: int) -> Tuple[bool, int]:
            nonlocal saw_mut, ok
            if not ok:
                return False, -1
            if isinstance(s, LetStmt):
                m1 = _walk_e(s.init, shadowed, -1)[0] if s.init is not None else False
                _bind_names(s.bind, shadowed)
                return m1, (-1 if m1 else budget_rem)
            if isinstance(s, AssignStmt):
                if isinstance(s.target, IdentExpr) and s.target.name == var_name and var_name not in shadowed:
                    saw_mut = True
                    m_v, _ = _walk_e(s.value, shadowed, -1)
                    if s.op == "+":
                        k_tmp = self._const_int_expr(s.value)
                        k = k_tmp if (k_tmp is not None and 0 <= k_tmp <= _STEP_BUDGET) else None
                    elif s.op is None:
                        k = _step_of_rhs(s.value)
                    else:
                        k = None
                    if m_v or k is None or budget_rem < k:
                        ok = False
                        return True, -1
                    return True, budget_rem - k
                m1, _ = _walk_e(s.target, shadowed, -1)
                m2, _ = _walk_e(s.value, shadowed, -1)
                mut_any = m1 or m2
                return mut_any, (-1 if mut_any else budget_rem)
            if isinstance(s, WhileStmt):
                m_c, _ = _walk_e(s.cond, shadowed, -1)
                inner_b = (
                    _STEP_BUDGET
                    if (
                        var_name not in shadowed
                        and not m_c
                        and self._cond_bounds_var_to_len(s.cond, var_c, var_name)
                    )
                    else -1
                )
                m_body, _ = _walk_e(s.body, shadowed, inner_b)
                mut_any = m_c or m_body
                return mut_any, (-1 if mut_any else budget_rem)
            if isinstance(s, (ForStmt, ParForStmt)):
                m1, _ = _walk_e(s.start, shadowed, -1)
                m2, _ = _walk_e(s.end, shadowed, -1)
                ns = set(shadowed)
                ns.add(s.var)
                m_body, _ = _walk_e(s.body, ns, -1)
                mut_any = m1 or m2 or m_body
                return mut_any, (-1 if mut_any else budget_rem)
            if isinstance(s, ReturnStmt) and s.value is not None:
                m1, _ = _walk_e(s.value, shadowed, -1)
                return m1, (-1 if m1 else budget_rem)
            if isinstance(s, BlockYieldStmt) and s.value is not None:
                m1, _ = _walk_e(s.value, shadowed, -1)
                return m1, (-1 if m1 else budget_rem)
            if isinstance(s, ExprStmt):
                return _walk_e(s.expr, shadowed, budget_rem)
            return False, budget_rem

        _walk_e(expr, set(), _STEP_BUDGET if initial_guarded else -1)
        return ok and saw_mut

    def _emit_cond_init_bind(self, ci: CondInit) -> None:
        ty = self.tc.bind_types.get(id(ci), self.tc.type_of(ci.init))
        if ci.is_decl:
            is_any = False
            if isinstance(ty, VarArrayTy):
                val_expr = self._emit_vararray_as_any(ci.init, invalidate_src=True)
                is_any = True
            elif isinstance(ty, SliceTy):
                val_expr = self._emit_buf_as_slice(ci.init, ty)
            else:
                val_expr = self._emit_expr(ci.init)
            c_name = self._fresh_c_var(ci.name)
            c_ty = self._c_val_type(ty)
            self._emit_line(f"{c_ty} {c_name} = {val_expr};")
            self._emit_line(f"(void){c_name};")
            if is_any:
                self._cleanup_stack[-1].append(_ScopeCleanup(kind="any_arr", c_expr=c_name))
            self._bind_var(
                _VarBinding(
                    zc_name=ci.name,
                    c_name=c_name,
                    ty=ty,
                    mult=Mult.MANY,
                    storage=None,
                    is_any_array=is_any,
                    is_mut=ci.is_mut,
                    slice_c_type=(c_ty if isinstance(ty, SliceTy) else None),
                )
            )
            if is_int_type(ty):
                init_range = self._eval_guarded_const_range(ci.init)
                if init_range is not None:
                    self._guard_state.refine_bound(c_name, init_range[0], init_range[1])
        else:
            vb = self._lookup_var(ci.name)
            assert vb is not None
            if isinstance(vb.ty, SliceTy):
                rhs_val = self._emit_buf_as_slice(ci.init, vb.ty, target_c_type=vb.slice_c_type)
            else:
                rhs_val = self._emit_expr(ci.init)
            new_rng = self._eval_guarded_const_range(ci.init) if is_int_type(vb.ty) else None
            self._record_var_mutation(vb.c_name)
            if new_rng is not None:
                self._guard_state.refine_bound(vb.c_name, new_rng[0], new_rng[1])
            lhs_ref = f"(*{vb.c_name})" if vb.is_pointer_param else vb.c_name
            self._emit_line(f"{lhs_ref} = {rhs_val};")

    def _match_monotone_while_induction(
        self,
        stmt: WhileStmt,
        mut_names: Set[str],
        inc_steps: Dict[str, List[Optional[int]]],
    ) -> Optional[Tuple[str, _VarBinding, Expr]]:
        """Recognize monotonic `while i < end { ... i += k }` loops safe for pointer hoisting + BCE (#16).

        Requires `i` to be incremented strictly positively (`1 <= k <= 1000000`), `end` to be
        loop-invariant, and all mutations of `i` in `stmt.body` to occur strictly AFTER all
        array/slice accesses so `w_lo <= i < w_hi` holds at every access site.
        """
        if stmt.cond_inits or not isinstance(stmt.cond, BinExpr) or stmt.cond.op != "<":
            return None
        if not isinstance(stmt.cond.left, IdentExpr):
            return None
        iv_name = stmt.cond.left.name
        iv_vb = self._lookup_var(iv_name)
        if iv_vb is None or not is_int_type(iv_vb.ty) or iv_vb.is_pointer_param:
            return None
        steps = inc_steps.get(iv_name, [])
        if not steps or not all(k is not None and 1 <= k <= 1000000 for k in steps):
            return None
        end_expr = stmt.cond.right

        def _mentions_any(e: object, names: Set[str]) -> bool:
            if isinstance(e, IdentExpr):
                return e.name in names
            if isinstance(e, BinExpr):
                return _mentions_any(e.left, names) or _mentions_any(e.right, names)
            if isinstance(e, UnaryExpr):
                return _mentions_any(e.operand, names)
            if isinstance(e, CastExpr):
                return _mentions_any(e.expr, names)
            if isinstance(e, FieldExpr):
                return _mentions_any(e.target, names)
            if isinstance(e, IndexExpr):
                return _mentions_any(e.target, names) or _mentions_any(e.index, names)
            if isinstance(e, CallExpr):
                return any(_mentions_any(a, names) for a in e.args)
            return False

        if _mentions_any(end_expr, mut_names):
            return None

        # Verify every mutation of `iv_name` is a top-level trailing AssignStmt in `stmt.body.stmts`
        # with no array access or nested mutation of `iv_name` after it.
        stmts_b = stmt.body.stmts
        if not stmts_b or stmt.body.tail_expr is not None:
            return None
        saw_iv_mut = False
        for st in stmts_b:
            st_muts, _ = self._collect_mutated_in_block(Block(stmts=(st,), tail_expr=None, span=st.span))
            if iv_name in st_muts:
                if not (isinstance(st, AssignStmt) and isinstance(st.target, IdentExpr) and st.target.name == iv_name):
                    return None
                saw_iv_mut = True
            else:
                if saw_iv_mut:
                    return None
        if not saw_iv_mut:
            return None
        return iv_name, iv_vb, end_expr

    def _emit_while_body_raw(
        self,
        stmt: WhileStmt,
        loop_entry_gs: _GuardState,
    ) -> None:
        frame = _LoopFrame(
            label=stmt.label,
            cleanup_depth=len(self._cleanup_stack),
            brk_label=self._fresh_tmp("lbrk"),
            cont_label=self._fresh_tmp("lcont"),
        )
        has_inits = bool(stmt.cond_inits)
        opt_unwrap_name = self.tc.cond_opt_unwraps.get(id(stmt))
        saved_gs = self._guard_state
        self._guard_state = loop_entry_gs.copy()
        def _is_pure_while_cond(e: Expr) -> bool:
            if isinstance(e, (LitExpr, IdentExpr)):
                return True
            if isinstance(e, UnaryExpr):
                return _is_pure_while_cond(e.operand)
            if isinstance(e, CastExpr):
                return _is_pure_while_cond(e.expr)
            if isinstance(e, BinExpr) and e.op != "??":
                return _is_pure_while_cond(e.left) and _is_pure_while_cond(e.right)
            if isinstance(e, ChainedCmpExpr):
                return all(_is_pure_while_cond(opnd) for opnd in e.operands)
            return False

        emitted_native_while = False
        if not has_inits and opt_unwrap_name is None and _is_pure_while_cond(stmt.cond):
            pre_len = len(self._stmts)
            c_cond = self._emit_expr(stmt.cond)
            if len(self._stmts) == pre_len:
                self._emit_line(f"while ({_strip_outer_parens(c_cond)}) {{")
                self._indent += 1
                self._extract_cond_facts(stmt.cond, True, self._guard_state)
                emitted_native_while = True
            else:
                del self._stmts[pre_len:]
                self._guard_state = loop_entry_gs.copy()
        if not emitted_native_while:
            self._emit_line("for (;;) {")
            self._indent += 1
            if has_inits:
                self._push_scope()
            if opt_unwrap_name is not None:
                ci = stmt.cond_inits[0]
                opt_ty = self.tc.type_of(ci.init)
                assert isinstance(opt_ty, OptionTy)
                opt_val = self._emit_expr(ci.init)
                opt_tmp = self._fresh_tmp("wopt")
                self._emit_line(f"{self._c_val_type(opt_ty)} {opt_tmp} = {opt_val};")
                self._emit_line(f"if (!{opt_tmp}.is_some) {{")
                self._indent += 1
                if has_inits:
                    self._emit_cleanup_list(self._cleanup_stack[-1])
                self._emit_line("break;")
                self._indent -= 1
                self._emit_line("}")
                c_name = self._fresh_c_var(ci.name)
                elem_c = self._c_val_type(opt_ty.elem)
                self._emit_line(f"{elem_c} {c_name} = {opt_tmp}.val;")
                self._emit_line(f"(void){c_name};")
                is_any = isinstance(opt_ty.elem, VarArrayTy)
                if is_any:
                    self._cleanup_stack[-1].append(_ScopeCleanup(kind="any_arr", c_expr=c_name))
                self._bind_var(
                    _VarBinding(
                        zc_name=ci.name,
                        c_name=c_name,
                        ty=opt_ty.elem,
                        mult=Mult.MANY,
                        storage=None,
                        is_any_array=is_any,
                        is_mut=ci.is_mut,
                        slice_c_type=(elem_c if isinstance(opt_ty.elem, SliceTy) else None),
                    )
                )
            else:
                for ci in stmt.cond_inits:
                    self._emit_cond_init_bind(ci)
                c_cond = self._emit_expr(stmt.cond)
                wc_tmp = self._fresh_tmp("wc")
                self._emit_line(f"bool {wc_tmp} = {_strip_outer_parens(c_cond)};")
                if has_inits and self._cleanup_stack[-1]:
                    self._emit_line(f"if (!{wc_tmp}) {{")
                    self._indent += 1
                    self._emit_cleanup_list(self._cleanup_stack[-1])
                    self._emit_line("break;")
                    self._indent -= 1
                    self._emit_line("}")
                else:
                    self._emit_line(f"if (!{wc_tmp}) {{ break; }}")
                # At the start of each iteration body, `stmt.cond` is guaranteed true
                self._extract_cond_facts(stmt.cond, True, self._guard_state)

        self._loop_frames.append(frame)
        try:
            self._emit_block_expr(stmt.body, expect_unit=True)
        finally:
            self._loop_frames.pop()
        if has_inits:
            self._pop_scope(emit_cleanup=True)
        if frame.cont_used:
            self._emit_line(f"{frame.cont_label}: ;")
        self._guard_state = saved_gs
        self._indent -= 1
        self._emit_line("}")
        if frame.brk_used:
            self._emit_line(f"{frame.brk_label}: ;")

    def _emit_while_stmt(self, stmt: WhileStmt) -> None:
        mut_names, inc_steps = self._collect_mutated_in_block(stmt.body)
        for ci in stmt.cond_inits:
            ci_muts, _ = self._collect_mutated_in_expr(ci.init)
            for nm in ci_muts:
                mut_names.add(nm)
                inc_steps.setdefault(nm, []).append(None)
            if not ci.is_decl:
                mut_names.add(ci.name)
                inc_steps.setdefault(ci.name, []).append(None)
        cond_muts, _ = self._collect_mutated_in_expr(stmt.cond)
        for nm in cond_muts:
            mut_names.add(nm)
            inc_steps.setdefault(nm, []).append(None)
        # Snapshot pre-loop non-negativity & upper bound for i64/u64 counters before invalidating mutated vars
        pre_bounded_c: Dict[str, Tuple[int, Optional[int]]] = {}
        pre_nonneg_signed: Dict[str, Tuple[_VarBinding, int]] = {}
        for nm in mut_names:
            vb = self._lookup_var(nm)
            if vb is None:
                continue
            g_prev = self._guard_state.var_bounds.get(vb.c_name)
            if vb.ty in (I64_TY, U64_TY):
                if g_prev is not None and g_prev[0] >= 0 and (g_prev[1] is not None and g_prev[1] <= 0xFFFFFFFF + 1000000):
                    pre_bounded_c[vb.c_name] = g_prev
                elif g_prev is not None and g_prev[0] >= 0 and vb.ty == I64_TY:
                    pre_bounded_c[vb.c_name] = g_prev
            if (
                vb.ty in (I32_TY, I64_TY)
                and not vb.is_pointer_param
                and (
                    (g_prev is not None and g_prev[0] >= 0)
                    or vb.c_name in self._guard_state.nonneg_invariants
                )
            ):
                pre_nonneg_signed[nm] = (vb, 64 if vb.ty == I64_TY else 32)

        pre_while_gs = self._guard_state.copy()

        # Invalidate mutated variables from outer guard state before entering loop
        for nm in mut_names:
            vb = self._lookup_var(nm)
            if vb is not None:
                self._record_var_mutation(vb.c_name)

        # Check which mutated i64/u64 vars are strictly monotone-increasing from [0, UINT32_MAX] under an array-length bound
        preserve_bounded_c: Set[str] = set()
        preserve_nonneg_c: Set[str] = set()
        preserve_inductive_nonneg_c: Set[str] = set()
        for nm in mut_names:
            vb = self._lookup_var(nm)
            if vb is None or vb.c_name not in pre_bounded_c:
                continue
            g_prev = pre_bounded_c[vb.c_name]
            steps = inc_steps.get(nm, [])
            if steps and all(k is not None and 0 <= k <= 1000000 for k in steps):
                cond_bounds = self._cond_bounds_var_to_len(stmt.cond, vb.c_name, nm)
                if self._var_all_mutations_guarded_monotone(
                    stmt.body, nm, vb.c_name, initial_guarded=cond_bounds
                ):
                    if g_prev[1] is not None and g_prev[1] <= 0xFFFFFFFF + 1000000:
                        preserve_bounded_c.add(vb.c_name)
                    elif cond_bounds:
                        preserve_nonneg_c.add(vb.c_name)

        cond_and_init_muts: Set[str] = set(cond_muts)
        for ci in stmt.cond_inits:
            ci_m, _ = self._collect_mutated_in_expr(ci.init)
            cond_and_init_muts.update(ci_m)
            if not ci.is_decl:
                cond_and_init_muts.add(ci.name)
        for nm, (vb_s, w_s) in pre_nonneg_signed.items():
            if nm in cond_and_init_muts:
                continue
            if self._var_preserves_nonneg_in_loop(stmt.body, nm, pre_while_gs, mut_names, w_s):
                preserve_inductive_nonneg_c.add(vb_s.c_name)

        loop_entry_gs = self._guard_state.copy()
        for cn in preserve_nonneg_c:
            loop_entry_gs.refine_bound(cn, 0, None)
        for cn in preserve_bounded_c:
            loop_entry_gs.refine_bound(cn, 0, 0xFFFFFFFF + 1000000)
        for cn in preserve_inductive_nonneg_c:
            loop_entry_gs.nonneg_invariants.add(cn)

        # Wave 2 (#16): Monotonic `while i < end { ... i += k }` induction pointer hoisting + BCE
        ind = self._match_monotone_while_induction(stmt, mut_names, inc_steps)
        if ind is not None and self._dynamic_hoist_depth < 2:
            iv_name, iv_vb, end_expr = ind
            idx_c_ty = self._c_val_type(iv_vb.ty)
            w_lo_tmp = self._fresh_tmp("wlo")
            w_hi_tmp = self._fresh_tmp("whi")
            end_c = self._emit_expr(end_expr)
            self._emit_line(f"{idx_c_ty} {w_lo_tmp} = {iv_vb.c_name};")
            self._emit_line(f"{idx_c_ty} {w_hi_tmp} = {end_c};")
            self._emit_line(f"(void){w_lo_tmp}; (void){w_hi_tmp};")

            pre_iv_b = pre_while_gs.var_bounds.get(iv_vb.c_name)
            const_lo = pre_iv_b[0] if (pre_iv_b is not None and pre_iv_b[0] == pre_iv_b[1]) else None
            const_hi = self._const_int_expr(end_expr)
            while_ranges = dict(self._loop_var_ranges)
            while_ranges[iv_name] = (const_lo, const_hi, w_lo_tmp, w_hi_tmp, iv_vb.ty, ())
            can_hoist, accesses_by_arr, disqualified, call_used, external_arr_uses, scan_muts, has_pack_reloc_risk = (
                self._scan_loop_for_hoisting(stmt.body, while_ranges)
            )
            eff_muts = scan_muts - {iv_name}
            w_cands: List[Tuple[str, _VarBinding, bool, bool, List[Any]]] = []
            if can_hoist:
                for arr_name, acc_list in sorted(accesses_by_arr.items()):
                    if arr_name in disqualified:
                        continue
                    vb = self._lookup_var(arr_name)
                    if vb is None or not isinstance(vb.ty, (FixedArrayTy, VarArrayTy, SliceTy)):
                        continue
                    if self._soa_struct_of(vb.ty) is not None:
                        continue
                    if arr_name in self._hoisted_arrays and self._hoisted_arrays[arr_name].var_c_name == vb.c_name:
                        continue
                    if isinstance(vb.ty, VarArrayTy):
                        sc_cls = vb.storage.storage_class if vb.storage else StorageClass.LIFO
                        if has_pack_reloc_risk and (vb.is_any_array or sc_cls == StorageClass.PACKED_COMPACT):
                            continue
                    needs_w = any(is_w for _, _, is_w, _, _, _, _ in acc_list)
                    w_cands.append((arr_name, vb, needs_w, arr_name in call_used, acc_list))

            if w_cands:
                w_plans: List[Dict[str, Any]] = []
                for arr_name, vb, needs_w, is_cu, acc_list in w_cands:
                    is_fixed = isinstance(vb.ty, FixedArrayTy)
                    elem_ty = vb.ty.elem
                    elem_c = self._c_val_type(elem_ty)
                    fixed_n = vb.ty.size if isinstance(vb.ty, FixedArrayTy) else None
                    is_dual_slice = (
                        isinstance(vb.ty, SliceTy)
                        and self._slice_has_typed_field(elem_ty)
                        and (not is_cu)
                    )
                    is_byte_ptr = (
                        vb.is_fixed_array_byte_ptr
                        if is_fixed
                        else (not is_dual_slice)
                    )
                    unchecked_ids: Set[int] = set()
                    dyn_checks: List[str] = []
                    seen_b: Set[str] = set()
                    for node_id, idx_e, _, width, acc_b, acc_r, acc_l in acc_list:
                        if idx_e is None or width <= 0:
                            continue
                        # Ensure iv_name range is available inside acc_r
                        acc_r_eff = dict(acc_r)
                        acc_r_eff[iv_name] = while_ranges[iv_name]
                        b = self._analyze_index_bounds(idx_e, acc_r_eff, eff_muts, acc_b, acc_l)
                        if b is None:
                            continue
                        irange_c, cmin, cmax = b
                        span_extra = width - 1
                        if cmin is not None and cmax is not None:
                            cmax_w = cmax + span_extra
                            if not self._fits_int_type(cmax_w, I64_TY):
                                continue
                            if fixed_n is not None:
                                if 0 <= cmin and cmax_w < fixed_n:
                                    unchecked_ids.add(node_id)
                                continue
                            if cmin < 0:
                                continue
                            unchecked_ids.add(node_id)
                            ir_s = f"zc_rt_irange_span(INT64_C({cmin}), INT64_C({cmax_w}))"
                            if ir_s not in seen_b:
                                seen_b.add(ir_s)
                                dyn_checks.append(ir_s)
                            continue
                        if span_extra > 0:
                            irange_c = f"zc_rt_irange_add({irange_c}, zc_rt_irange_span(INT64_C(0), INT64_C({span_extra})))"
                        unchecked_ids.add(node_id)
                        if irange_c not in seen_b:
                            seen_b.add(irange_c)
                            dyn_checks.append(irange_c)
                    if unchecked_ids:
                        w_plans.append(
                            {
                                "arr_name": arr_name,
                                "vb": vb,
                                "is_fixed": is_fixed,
                                "is_byte_ptr": is_byte_ptr,
                                "is_dual_slice": is_dual_slice,
                                "fixed_n": fixed_n,
                                "elem_ty": elem_ty,
                                "elem_c": elem_c,
                                "needs_write": needs_w,
                                "is_call_used": is_cu,
                                "unchecked_ids": unchecked_ids,
                                "dyn_bound_checks": dyn_checks,
                            }
                        )
                if w_plans:
                    # Disjointness check among while-hoisted candidates
                    def _w_disjoint(vb1: _VarBinding, vb2: _VarBinding) -> bool:
                        if vb1.c_name == vb2.c_name:
                            return False
                        lfa1 = isinstance(vb1.ty, FixedArrayTy) and not vb1.is_fixed_array_ptr
                        lfa2 = isinstance(vb2.ty, FixedArrayTy) and not vb2.is_fixed_array_ptr
                        if lfa1 and (not isinstance(vb2.ty, SliceTy) or vb2.fn_param_idx is not None):
                            return True
                        if lfa2 and (not isinstance(vb1.ty, SliceTy) or vb1.fn_param_idx is not None):
                            return True
                        p1, p2 = vb1.fn_param_idx, vb2.fn_param_idx
                        if self._cur_fn is not None and p1 is not None and p2 is not None and p1 != p2:
                            pa, pb = (p1, p2) if p1 < p2 else (p2, p1)
                            if (self._cur_fn.name, pa, pb) in self._fn_param_disjoint:
                                return True
                        return self._farkas_check_disjoint_slices(vb1.c_name, vb2.c_name)

                    for pl in w_plans:
                        ar = not pl["is_call_used"]
                        if ar:
                            for ext_n, ext_m in external_arr_uses.items():
                                if not pl["needs_write"] and not ext_m:
                                    continue
                                evb = self._lookup_var(ext_n)
                                if evb is None or not _w_disjoint(pl["vb"], evb):
                                    ar = False
                                    break
                        pl["allow_restrict"] = ar

                    w_disj_pairs: List[Tuple[int, int]] = []
                    for i_p in range(len(w_plans)):
                        pi = w_plans[i_p]
                        if not pi["needs_write"]:
                            continue
                        for j_p in range(len(w_plans)):
                            if i_p == j_p:
                                continue
                            pj = w_plans[j_p]
                            if not pi["allow_restrict"] and not pj["allow_restrict"]:
                                continue
                            if _w_disjoint(pi["vb"], pj["vb"]):
                                continue
                            if i_p < j_p or not pj["needs_write"]:
                                w_disj_pairs.append((i_p, j_p))

                    self._emit_line(f"if ({w_lo_tmp} < {w_hi_tmp}) {{")
                    self._indent += 1
                    w_fast_conds: List[str] = []
                    for pl in w_plans:
                        vb = pl["vb"]
                        if pl["is_fixed"]:
                            pl["raw_ptr_c"] = vb.c_name if vb.is_fixed_array_ptr else f"{vb.c_name}.data"
                            pl["len_c"] = f"{pl['fixed_n']}u"
                        elif vb.unboxed_view_mode is not None or isinstance(vb.ty, SliceTy):
                            pl["raw_ptr_c"] = f"{vb.c_name}.data"
                            pl["len_c"] = f"{vb.c_name}.len"
                        else:
                            vtmp = self._fresh_tmp("whv")
                            arr_ptr = self._var_ptr_expr(vb)
                            mode_suf = "rw" if pl["needs_write"] else "ro"
                            view_c_ty = "ZcRtContigView" if pl["needs_write"] else "ZcRtConstContigView"
                            if vb.is_any_array:
                                self._emit_line(f"{view_c_ty} {vtmp} = zc_rt_any_view_{mode_suf}({arr_ptr});")
                            else:
                                sc_cls = vb.storage.storage_class if vb.storage else StorageClass.LIFO
                                fn_map = {
                                    StorageClass.LIFO: f"zc_rt_lifo_view_{mode_suf}",
                                    StorageClass.BIPOLAR: f"zc_rt_bip_view_{mode_suf}",
                                    StorageClass.BIPOLAR_LANE: f"zc_rt_mb_view_{mode_suf}",
                                    StorageClass.RING: f"zc_rt_ring_view_{mode_suf}",
                                    StorageClass.PACKED_COMPACT: f"zc_rt_pack_view_{mode_suf}",
                                    StorageClass.VM_LANE: f"zc_rt_vm_view_{mode_suf}",
                                }
                                self._emit_line(f"{view_c_ty} {vtmp} = {fn_map[sc_cls]}({arr_ptr});")
                            pl["raw_ptr_c"] = f"{vtmp}.data"
                            pl["len_c"] = f"{vtmp}.len"
                            w_fast_conds.append(f"{vtmp}.valid")
                        if pl["is_dual_slice"]:
                            fh_w = self._get_fn_hoisted_slice(pl["vb"].c_name)
                            if fh_w is not None:
                                pl["len_c"] = fh_w[1]
                                w_fast_conds.append(f"({fh_w[0]} != NULL)")
                            else:
                                w_fast_conds.append(f"({pl['vb'].c_name}.typed != NULL)")
                        for ir_c in pl["dyn_bound_checks"]:
                            w_fast_conds.append(f"zc_rt_irange_in_bounds({ir_c}, (uint64_t){pl['len_c']})")
                    for i_p, j_p in w_disj_pairs:
                        pi, pj = w_plans[i_p], w_plans[j_p]
                        w_fast_conds.append(
                            f"zc_rt_disjoint_ranges({pi['raw_ptr_c']}, (size_t){pi['len_c']} * sizeof({pi['elem_c']}), "
                            f"{pj['raw_ptr_c']}, (size_t){pj['len_c']} * sizeof({pj['elem_c']}))"
                        )
                    w_cond_s = " && ".join(w_fast_conds) if w_fast_conds else "true"
                    if w_fast_conds:
                        self._emit_line(f"if (ZC_RT_LIKELY({_strip_outer_parens(w_cond_s)})) {{")
                        self._indent += 1
                    saved_h_w = dict(self._hoisted_arrays)
                    for pl in w_plans:
                        elem_c = pl["elem_c"]
                        fh_w = self._get_fn_hoisted_slice(pl["vb"].c_name) if pl["is_dual_slice"] else None
                        if fh_w is not None and not pl["is_byte_ptr"]:
                            ptr_tmp = fh_w[0]
                        else:
                            ptr_tmp = self._fresh_tmp("hp")
                            restr = "ZC_RESTRICT " if pl["allow_restrict"] else ""
                            ptr_base_c = "uint8_t" if pl["is_byte_ptr"] else elem_c
                            if pl["is_dual_slice"]:
                                cast_p = f"{pl['vb'].c_name}.typed"
                            else:
                                cast_p = pl["raw_ptr_c"]
                            if pl["needs_write"]:
                                self._emit_line(f"{ptr_base_c} * {restr}{ptr_tmp} = {cast_p};")
                            else:
                                self._emit_line(f"const {ptr_base_c} * {restr}{ptr_tmp} = {cast_p};")
                        self._hoisted_arrays[pl["arr_name"]] = _HoistedArrayInfo(
                            zc_name=pl["arr_name"],
                            var_c_name=pl["vb"].c_name,
                            elem_ty=pl["elem_ty"],
                            elem_c=elem_c,
                            ptr_c=ptr_tmp,
                            len_c=pl["len_c"],
                            is_fixed_array=pl["is_fixed"],
                            is_writable=pl["needs_write"],
                            unchecked_node_ids=pl["unchecked_ids"],
                            is_byte_ptr=pl["is_byte_ptr"],
                        )
                    self._dynamic_hoist_depth += 1
                    self._emit_while_body_raw(stmt, loop_entry_gs)
                    self._dynamic_hoist_depth -= 1
                    self._hoisted_arrays = saved_h_w
                    if w_fast_conds:
                        self._indent -= 1
                        self._emit_line("} else {")
                        self._indent += 1
                        self._dynamic_hoist_depth += 1
                        self._emit_while_body_raw(stmt, loop_entry_gs)
                        self._dynamic_hoist_depth -= 1
                        self._indent -= 1
                        self._emit_line("}")
                    self._indent -= 1
                    self._emit_line("}")
                    return

        self._emit_while_body_raw(stmt, loop_entry_gs)

    # ------------------------------------------------------------------
    # Loop-Invariant Validation & Bounds Hoisting for `ForStmt`
    # ------------------------------------------------------------------

    def _emit_hoisted_load(
        self, h: _HoistedArrayInfo, idx_val: str, node_id: int, *, elide_check: bool = False
    ) -> str:
        if node_id not in h.unchecked_node_ids and not elide_check:
            self._emit_line(
                f"zc_rt_check_idx((uint64_t)({idx_val}), (uint64_t){h.len_c}, \"array index OOB\");"
            )
        if (not h.is_byte_ptr) or h.elem_ty == U8_TY:
            return f"{h.ptr_c}[(size_t)({idx_val})]"
        out = self._fresh_tmp("el")
        self._emit_line(f"{h.elem_c} {out};")
        self._emit_line(
            f"memcpy(&{out}, {h.ptr_c} + (size_t)({idx_val}) * sizeof({h.elem_c}), sizeof({h.elem_c}));"
        )
        return out

    def _emit_hoisted_store(
        self, h: _HoistedArrayInfo, idx_val: str, rhs_val: str, node_id: int, *, elide_check: bool = False
    ) -> None:
        if node_id not in h.unchecked_node_ids and not elide_check:
            self._emit_line(
                f"zc_rt_check_idx((uint64_t)({idx_val}), (uint64_t){h.len_c}, \"array index OOB\");"
            )
        if (not h.is_byte_ptr) or h.elem_ty == U8_TY:
            self._emit_line(f"{h.ptr_c}[(size_t)({idx_val})] = {rhs_val};")
            return
        etmp = self._fresh_tmp("setv")
        self._emit_line(f"{h.elem_c} {etmp} = {rhs_val};")
        self._emit_line(
            f"memcpy({h.ptr_c} + (size_t)({idx_val}) * sizeof({h.elem_c}), &{etmp}, sizeof({h.elem_c}));"
        )

    def _emit_unboxed_view_load(
        self, vb: _VarBinding, elem_ty: Type, idx_val: str, *, elide_check: bool = False
    ) -> str:
        elem_c = self._c_val_type(elem_ty)
        if not elide_check:
            self._emit_line(
                f"zc_rt_check_idx((uint64_t)({idx_val}), (uint64_t){vb.c_name}.len, \"view index OOB\");"
            )
        if elem_ty == U8_TY:
            return f"{vb.c_name}.data[(size_t)({idx_val})]"
        out = self._fresh_tmp("el")
        self._emit_line(f"{elem_c} {out};")
        self._emit_line(
            f"memcpy(&{out}, {vb.c_name}.data + (size_t)({idx_val}) * sizeof({elem_c}), sizeof({elem_c}));"
        )
        return out

    def _emit_unboxed_view_store(
        self, vb: _VarBinding, elem_ty: Type, idx_val: str, rhs_val: str, *, elide_check: bool = False
    ) -> None:
        elem_c = self._c_val_type(elem_ty)
        if not elide_check:
            self._emit_line(
                f"zc_rt_check_idx((uint64_t)({idx_val}), (uint64_t){vb.c_name}.len, \"view index OOB\");"
            )
        if elem_ty == U8_TY:
            self._emit_line(f"{vb.c_name}.data[(size_t)({idx_val})] = {rhs_val};")
            return
        etmp = self._fresh_tmp("setv")
        self._emit_line(f"{elem_c} {etmp} = {rhs_val};")
        self._emit_line(
            f"memcpy({vb.c_name}.data + (size_t)({idx_val}) * sizeof({elem_c}), &{etmp}, sizeof({elem_c}));"
        )

    @staticmethod
    def _fits_int_type(val: int, ty: Type) -> bool:
        if isinstance(ty, PrimTy) and ty.name in _INT_TYPE_BOUNDS:
            lo, hi = _INT_TYPE_BOUNDS[ty.name]
            return lo <= val <= hi
        return False

    @staticmethod
    def _is_lossless_widening_cast(src_ty: Type, dst_ty: Type) -> bool:
        if not isinstance(src_ty, PrimTy) or not isinstance(dst_ty, PrimTy):
            return False
        if src_ty.name not in _INT_TYPE_BOUNDS or dst_ty.name not in _INT_TYPE_BOUNDS:
            return False
        s_lo, s_hi = _INT_TYPE_BOUNDS[src_ty.name]
        d_lo, d_hi = _INT_TYPE_BOUNDS[dst_ty.name]
        return d_lo <= s_lo and s_hi <= d_hi

    def _const_int_expr(self, expr: Expr) -> Optional[int]:
        if isinstance(expr, LitExpr) and expr.kind in ("int", "byte") and isinstance(expr.value, int):
            ty = self.tc.type_of(expr)
            return expr.value if self._fits_int_type(expr.value, ty) else None
        if isinstance(expr, IdentExpr):
            if self._lookup_var(expr.name) is None and expr.name in self.tc.consts:
                cinfo = self.tc.consts[expr.name]
                if cinfo.const_int is not None:
                    return cinfo.const_int
        if isinstance(expr, UnaryExpr) and expr.op == "-":
            inner = self._const_int_expr(expr.operand)
            if inner is None:
                return None
            ty = self.tc.type_of(expr)
            return -inner if self._fits_int_type(-inner, ty) else None
        if isinstance(expr, CastExpr):
            inner = self._const_int_expr(expr.expr)
            if inner is None:
                return None
            dst_ty = self.tc.type_of(expr)
            return inner if self._fits_int_type(inner, dst_ty) else None
        if isinstance(expr, FieldExpr) and expr.field == "len":
            aty = self.tc.type_of(expr.target)
            if isinstance(aty, FixedArrayTy):
                return aty.size
        if isinstance(expr, CallExpr):
            ct = self.tc.call_targets.get(id(expr))
            if ct is not None and ct.kind == "builtin" and ct.name in ("len", "cap") and expr.args:
                aty = self.tc.type_of(expr.args[0])
                if isinstance(aty, FixedArrayTy):
                    return aty.size
            if ct is not None and ct.kind == "method" and ct.name in ("len", "cap"):
                if isinstance(expr.callee, FieldExpr):
                    aty = self.tc.type_of(expr.callee.target)
                    if isinstance(aty, FixedArrayTy):
                        return aty.size
        return None

    def _try_loop_inv_bound_c(
        self, expr: Expr, local_bound: Set[str]
    ) -> Optional[Tuple[Optional[int], str, Tuple[str, ...]]]:
        """Try to represent a loop-invariant inner `for` bound expression as `(const_val, c_expr, dep_vars)`."""
        cv = self._const_int_expr(expr)
        if cv is not None and self._fits_int_type(cv, I64_TY):
            c_lit = "INT64_MIN" if cv == -(1 << 63) else f"INT64_C({cv})"
            return (cv, c_lit, ())
        if isinstance(expr, IdentExpr) and expr.name not in local_bound:
            vb = self._lookup_var(expr.name)
            if vb is not None and is_int_type(vb.ty) and vb.ty != U64_TY:
                c_ref = f"(*{vb.c_name})" if vb.is_pointer_param else vb.c_name
                return (None, f"((int64_t)({c_ref}))", (expr.name,))
        return None

    def _analyze_index_bounds(
        self,
        idx_expr: Expr,
        loop_ranges: Dict[str, Tuple[Optional[int], Optional[int], str, str, Type, Tuple[str, ...]]],
        mutated_vars: Set[str],
        local_bound: Set[str],
        local_lets: Optional[Dict[str, Tuple[Expr, Set[str], Dict[str, Tuple[Optional[int], Optional[int], str, str, Type, Tuple[str, ...]]], Dict[str, Any]]]] = None,
        _depth: int = 0,
    ) -> Optional[Tuple[str, Optional[int], Optional[int]]]:
        """Derive overflow-safe loop-invariant `(irange_c, const_min, const_max)` for `idx_expr`."""
        if _depth > 8:
            return None
        cv = self._const_int_expr(idx_expr)
        if cv is not None and self._fits_int_type(cv, I64_TY):
            c_lit = "INT64_MIN" if cv == -(1 << 63) else f"INT64_C({cv})"
            return (f"zc_rt_irange_const({c_lit})", cv, cv)

        if isinstance(idx_expr, IdentExpr):
            if local_lets is not None and idx_expr.name in local_lets:
                l_expr, l_bound, l_ranges, l_lets = local_lets[idx_expr.name]
                return self._analyze_index_bounds(
                    l_expr,
                    l_ranges,
                    mutated_vars,
                    l_bound,
                    l_lets,
                    _depth + 1,
                )
            if idx_expr.name in loop_ranges:
                clo, chi, lo_c, hi_c, l_ty, deps = loop_ranges[idx_expr.name]
                if any(d in mutated_vars for d in deps):
                    return None
                cmax = (chi - 1) if chi is not None else None
                if clo is not None and cmax is not None and self._fits_int_type(clo, I64_TY) and self._fits_int_type(cmax, I64_TY):
                    lo_lit = "INT64_MIN" if clo == -(1 << 63) else f"INT64_C({clo})"
                    hi_lit = "INT64_MIN" if cmax == -(1 << 63) else f"INT64_C({cmax})"
                    return (f"zc_rt_irange_span({lo_lit}, {hi_lit})", clo, cmax)
                if l_ty == U64_TY:
                    return (f"zc_rt_irange_u64_span((uint64_t)({lo_c}), (uint64_t)({hi_c}))", None, None)
                return (
                    f"zc_rt_irange_span((int64_t)({lo_c}), (int64_t)({hi_c}) - 1)",
                    None,
                    None,
                )
            # Shadowed local variable (e.g. `let mut j = ...` or `match Some(k)`) must NEVER resolve to outer var
            if idx_expr.name in local_bound:
                return None
            if idx_expr.name not in mutated_vars:
                vb = self._lookup_var(idx_expr.name)
                if vb is not None and is_int_type(vb.ty):
                    c_ref = f"(*{vb.c_name})" if vb.is_pointer_param else vb.c_name
                    if vb.ty == U8_TY:
                        return ("zc_rt_irange_span(INT64_C(0), INT64_C(255))", 0, 255)
                    if vb.ty == U64_TY:
                        return None
                    return (f"zc_rt_irange_const((int64_t)({c_ref}))", None, None)
            return None

        if isinstance(idx_expr, CastExpr):
            src_ty = self.tc.type_of(idx_expr.expr)
            dst_ty = self.tc.type_of(idx_expr)
            if not is_int_type(src_ty) or not is_int_type(dst_ty):
                return None
            if src_ty == U8_TY and self._is_lossless_widening_cast(src_ty, dst_ty):
                return ("zc_rt_irange_span(INT64_C(0), INT64_C(255))", 0, 255)
            inner = self._analyze_index_bounds(
                idx_expr.expr, loop_ranges, mutated_vars, local_bound, local_lets, _depth + 1
            )
            if inner is None:
                return None
            if self._is_lossless_widening_cast(src_ty, dst_ty):
                return inner
            if (
                inner[1] is not None
                and inner[2] is not None
                and self._fits_int_type(inner[1], dst_ty)
                and self._fits_int_type(inner[2], dst_ty)
            ):
                return inner
            return None

        if isinstance(idx_expr, BinExpr):
            expr_ty = self.tc.type_of(idx_expr)
            if idx_expr.op == "&":
                rm = self._const_int_expr(idx_expr.right)
                if rm is not None and 0 <= rm <= (1 << 31) - 1:
                    return (f"zc_rt_irange_span(INT64_C(0), INT64_C({rm}))", 0, rm)
                lm = self._const_int_expr(idx_expr.left)
                if lm is not None and 0 <= lm <= (1 << 31) - 1:
                    return (f"zc_rt_irange_span(INT64_C(0), INT64_C({lm}))", 0, lm)
                return None
            if idx_expr.op == ">>":
                src_ty = self.tc.type_of(idx_expr.left)
                sh = self._const_int_expr(idx_expr.right)
                if src_ty == U8_TY and sh is not None and 0 <= sh < 8:
                    mx = 255 >> sh
                    return (f"zc_rt_irange_span(INT64_C(0), INT64_C({mx}))", 0, mx)
                return None
            if idx_expr.op in ("+", "-"):
                bl = self._analyze_index_bounds(
                    idx_expr.left, loop_ranges, mutated_vars, local_bound, local_lets, _depth + 1
                )
                br = self._analyze_index_bounds(
                    idx_expr.right, loop_ranges, mutated_vars, local_bound, local_lets, _depth + 1
                )
                if bl is None or br is None:
                    return None
                if idx_expr.op == "+":
                    cmin = (bl[1] + br[1]) if (bl[1] is not None and br[1] is not None) else None
                    cmax = (bl[2] + br[2]) if (bl[2] is not None and br[2] is not None) else None
                    c_expr = f"zc_rt_irange_add({bl[0]}, {br[0]})"
                else:
                    cmin = (bl[1] - br[2]) if (bl[1] is not None and br[2] is not None) else None
                    cmax = (bl[2] - br[1]) if (bl[2] is not None and br[1] is not None) else None
                    c_expr = f"zc_rt_irange_sub({bl[0]}, {br[0]})"
                # Modular wraparound safety: non-i64 arithmetic is ONLY sound to hoist when
                # statically proven not to wrap/overflow the operand type!
                if expr_ty != I64_TY:
                    if cmin is None or cmax is None:
                        return None
                    if not (self._fits_int_type(cmin, expr_ty) and self._fits_int_type(cmax, expr_ty)):
                        return None
                if cmin is not None and cmax is not None:
                    if not (self._fits_int_type(cmin, I64_TY) and self._fits_int_type(cmax, I64_TY)):
                        return None
                return (c_expr, cmin, cmax)
            if idx_expr.op == "*":
                rc = self._const_int_expr(idx_expr.right)
                lc = self._const_int_expr(idx_expr.left)
                if rc is not None and rc > 0 and self._fits_int_type(rc, I64_TY):
                    sub = self._analyze_index_bounds(
                        idx_expr.left, loop_ranges, mutated_vars, local_bound, local_lets, _depth + 1
                    )
                    k = rc
                    if sub is None:
                        return None
                    cmin = sub[1] * k if sub[1] is not None else None
                    cmax = sub[2] * k if sub[2] is not None else None
                    if expr_ty != I64_TY:
                        if cmin is None or cmax is None:
                            return None
                        if not (self._fits_int_type(cmin, expr_ty) and self._fits_int_type(cmax, expr_ty)):
                            return None
                    if cmin is not None and cmax is not None:
                        if not (self._fits_int_type(cmin, I64_TY) and self._fits_int_type(cmax, I64_TY)):
                            return None
                    return (f"zc_rt_irange_mul_pos({sub[0]}, INT64_C({k}))", cmin, cmax)
                if lc is not None and lc > 0 and self._fits_int_type(lc, I64_TY):
                    sub = self._analyze_index_bounds(
                        idx_expr.right, loop_ranges, mutated_vars, local_bound, local_lets, _depth + 1
                    )
                    k = lc
                    if sub is None:
                        return None
                    cmin = sub[1] * k if sub[1] is not None else None
                    cmax = sub[2] * k if sub[2] is not None else None
                    if expr_ty != I64_TY:
                        if cmin is None or cmax is None:
                            return None
                        if not (self._fits_int_type(cmin, expr_ty) and self._fits_int_type(cmax, expr_ty)):
                            return None
                    if cmin is not None and cmax is not None:
                        if not (self._fits_int_type(cmin, I64_TY) and self._fits_int_type(cmax, I64_TY)):
                            return None
                    return (f"zc_rt_irange_mul_pos({sub[0]}, INT64_C({k}))", cmin, cmax)
                # General loop-invariant 2D stride multiplication (`r * cols`) for i64
                if expr_ty != I64_TY:
                    return None
                bl = self._analyze_index_bounds(
                    idx_expr.left, loop_ranges, mutated_vars, local_bound, local_lets, _depth + 1
                )
                br = self._analyze_index_bounds(
                    idx_expr.right, loop_ranges, mutated_vars, local_bound, local_lets, _depth + 1
                )
                if bl is None or br is None:
                    return None
                cmin = None
                cmax = None
                if bl[1] is not None and bl[2] is not None and br[1] is not None and br[2] is not None:
                    prods = (bl[1] * br[1], bl[1] * br[2], bl[2] * br[1], bl[2] * br[2])
                    cmin, cmax = min(prods), max(prods)
                    if not (self._fits_int_type(cmin, I64_TY) and self._fits_int_type(cmax, I64_TY)):
                        return None
                return (f"zc_rt_irange_mul({bl[0]}, {br[0]})", cmin, cmax)
        # Compact unsigned integer expressions (`lut[src[i]]`, `u1..u16` values)
        idx_ty = self.tc.type_of(idx_expr)
        if isinstance(idx_ty, PrimTy):
            ii = parse_int_prim_name(idx_ty.name)
            if ii is not None and (not ii[0]) and ii[1] <= 16:
                mx = (1 << ii[1]) - 1
                return (f"zc_rt_irange_span(INT64_C(0), INT64_C({mx}))", 0, mx)
        return None

    def _scan_loop_for_hoisting(
        self,
        body: Block,
        outer_loop_ranges: Dict[str, Tuple[Optional[int], Optional[int], str, str, Type, Tuple[str, ...]]],
    ) -> Tuple[
        bool,
        Dict[
            str,
            List[
                Tuple[
                    int,
                    Optional[Expr],
                    bool,
                    int,
                    Set[str],
                    Dict[str, Tuple[Optional[int], Optional[int], str, str, Type, Tuple[str, ...]]],
                    Dict[str, Tuple[Expr, Set[str], Dict[str, Tuple[Optional[int], Optional[int], str, str, Type, Tuple[str, ...]]], Dict[str, Any]]],
                ]
            ],
        ],
        Set[str],
        Set[str],
        Dict[str, bool],
        Set[str],
        bool,
    ]:
        """Scan `for` body for hoistable array accesses (scalar, SIMD, wire I/O, and pure-view calls).

        Returns `(can_hoist_loop, accesses_by_arr, disqualified_arrs, call_used_arrs, external_arr_uses, mutated_vars, has_pack_reloc_risk)`.
        """
        can_hoist = True
        accesses: Dict[
            str,
            List[
                Tuple[
                    int,
                    Optional[Expr],
                    bool,
                    int,
                    Set[str],
                    Dict[str, Tuple[Optional[int], Optional[int], str, str, Type, Tuple[str, ...]]],
                    Dict[str, Tuple[Expr, Set[str], Dict[str, Tuple[Optional[int], Optional[int], str, str, Type, Tuple[str, ...]]], Dict[str, Any]]],
                ]
            ],
        ] = {}
        disqualified: Set[str] = set()
        call_used: Set[str] = set()
        external_arr_uses: Dict[str, bool] = {}  # arr_name -> may_be_mutated_by_call
        mutated_vars: Set[str] = set()
        has_pack_reloc_risk = False

        # Pre-collect every variable name mutated anywhere inside `body` so effectively-immutable
        # canonical `:=` bindings (`off := blk * 32`) are safely eligible for `cur_lets` expansion.
        body_assigned_names: Set[str] = set()

        def _collect_assigned_e(e: Expr) -> None:
            if isinstance(e, Block):
                for st in e.stmts:
                    _collect_assigned_s(st)
                if e.tail_expr is not None:
                    _collect_assigned_e(e.tail_expr)
            elif isinstance(e, (RegionExpr, RawBlockExpr)):
                _collect_assigned_e(e.body)
            elif isinstance(e, IfExpr):
                for ci in e.cond_inits:
                    _collect_assigned_e(ci.init)
                    if not ci.is_decl:
                        body_assigned_names.add(ci.name)
                _collect_assigned_e(e.cond)
                _collect_assigned_e(e.then_block)
                if e.else_branch is not None:
                    _collect_assigned_e(e.else_branch)
            elif isinstance(e, MatchExpr):
                _collect_assigned_e(e.scrutinee)
                for arm in e.arms:
                    _collect_assigned_e(arm.body)
            elif isinstance(e, CallExpr):
                ct_a = self.tc.call_targets.get(id(e))
                if ct_a is not None and ct_a.kind == "fn" and ct_a.name in self.tc.fns:
                    for a_e, p_i in zip(e.args, self.tc.fns[ct_a.name].params):
                        if p_i.by_ref or p_i.is_mut:
                            lv = a_e
                            while isinstance(lv, (FieldExpr, IndexExpr)):
                                lv = lv.target
                            if isinstance(lv, IdentExpr):
                                body_assigned_names.add(lv.name)
                for a_e in e.args:
                    _collect_assigned_e(a_e)
            elif isinstance(e, BinExpr):
                _collect_assigned_e(e.left)
                _collect_assigned_e(e.right)
            elif isinstance(e, (UnaryExpr, FieldExpr, TupleIndexExpr, CastExpr, TryExpr)):
                sub = e.operand if isinstance(e, UnaryExpr) else (e.expr if isinstance(e, (CastExpr, TryExpr)) else e.target)
                _collect_assigned_e(sub)
            elif isinstance(e, IndexExpr):
                _collect_assigned_e(e.target)
                _collect_assigned_e(e.index)
            elif isinstance(e, SubSliceExpr):
                _collect_assigned_e(e.target)
                _collect_assigned_e(e.start)
                _collect_assigned_e(e.end)
            elif isinstance(e, TernaryExpr):
                _collect_assigned_e(e.cond)
                _collect_assigned_e(e.then_expr)
                _collect_assigned_e(e.else_expr)
            elif isinstance(e, (TupleExpr, ArrayLitExpr, VarArrayLitExpr)):
                for el in e.elems:
                    _collect_assigned_e(el)
            elif isinstance(e, ArrayRepeatExpr):
                _collect_assigned_e(e.value)
            elif isinstance(e, ArrayFillExpr):
                for el in e.prefix:
                    _collect_assigned_e(el)
                for ent in e.entries:
                    _collect_assigned_e(ent.start)
                    if ent.end is not None:
                        _collect_assigned_e(ent.end)
                    _collect_assigned_e(ent.value)
                if e.fill is not None:
                    _collect_assigned_e(e.fill)
            elif isinstance(e, RangeExpr):
                _collect_assigned_e(e.start)
                _collect_assigned_e(e.end)
            elif isinstance(e, StructLitExpr):
                for _, fe in e.fields:
                    _collect_assigned_e(fe)

        def _collect_assigned_s(s: Stmt) -> None:
            if isinstance(s, LetStmt):
                if s.init is not None:
                    _collect_assigned_e(s.init)
            elif isinstance(s, AssignStmt):
                lv = s.target
                while isinstance(lv, (FieldExpr, IndexExpr)):
                    lv = lv.target
                if isinstance(lv, IdentExpr):
                    body_assigned_names.add(lv.name)
                _collect_assigned_e(s.target)
                _collect_assigned_e(s.value)
            elif isinstance(s, ExprStmt):
                _collect_assigned_e(s.expr)
            elif isinstance(s, ReturnStmt) and s.value is not None:
                _collect_assigned_e(s.value)
            elif isinstance(s, BlockYieldStmt) and s.value is not None:
                _collect_assigned_e(s.value)
            elif isinstance(s, WhileStmt):
                for ci in s.cond_inits:
                    _collect_assigned_e(ci.init)
                    if not ci.is_decl:
                        body_assigned_names.add(ci.name)
                _collect_assigned_e(s.cond)
                _collect_assigned_e(s.body)
            elif isinstance(s, (ForStmt, ParForStmt)):
                _collect_assigned_e(s.start)
                _collect_assigned_e(s.end)
                _collect_assigned_e(s.body)

        def _expr_mentions_any(e: Expr, names: Set[str]) -> bool:
            if not names:
                return False
            if isinstance(e, IdentExpr):
                return e.name in names
            if isinstance(e, BinExpr):
                return _expr_mentions_any(e.left, names) or _expr_mentions_any(e.right, names)
            if isinstance(e, (UnaryExpr, FieldExpr, TupleIndexExpr, CastExpr, TryExpr)):
                sub = e.operand if isinstance(e, UnaryExpr) else (e.expr if isinstance(e, (CastExpr, TryExpr)) else e.target)
                return _expr_mentions_any(sub, names)
            if isinstance(e, IndexExpr):
                return _expr_mentions_any(e.target, names) or _expr_mentions_any(e.index, names)
            if isinstance(e, CallExpr):
                return any(_expr_mentions_any(a, names) for a in e.args)
            return False

        _collect_assigned_e(body)

        def _bind_names(b: LetBind, s: Set[str]) -> None:
            if isinstance(b, IdentBind):
                s.add(b.name)
            elif isinstance(b, TupleBind):
                for sb in b.elems:
                    _bind_names(sb, s)

        def _walk_e(
            e: Expr,
            local_bound: Set[str],
            cur_ranges: Dict[str, Tuple[Optional[int], Optional[int], str, str, Type, Tuple[str, ...]]],
            cur_lets: Dict[str, Tuple[Expr, Set[str], Dict[str, Tuple[Optional[int], Optional[int], str, str, Type, Tuple[str, ...]]], Dict[str, Any]]],
        ) -> None:
            nonlocal can_hoist, has_pack_reloc_risk
            if not can_hoist:
                return
            if isinstance(e, (ClosureExpr, ParallelExpr, ChanNewExpr)):
                can_hoist = False
                return
            if isinstance(e, (VarArrayNewExpr, VarArrayLitExpr)) or (
                isinstance(e, ArrayLitExpr) and isinstance(self.tc.type_of(e), VarArrayTy)
            ):
                has_pack_reloc_risk = True
                if isinstance(e, VarArrayNewExpr):
                    _walk_e(e.cap, local_bound, cur_ranges, cur_lets)
                else:
                    for el in e.elems:
                        _walk_e(el, local_bound, cur_ranges, cur_lets)
                return
            if isinstance(e, IndexExpr):
                if isinstance(e.target, IdentExpr) and e.target.name not in local_bound:
                    vb = self._lookup_var(e.target.name)
                    if vb is not None and isinstance(vb.ty, (FixedArrayTy, VarArrayTy, SliceTy)):
                        accesses.setdefault(e.target.name, []).append(
                            (id(e), e.index, False, 1, set(local_bound), dict(cur_ranges), dict(cur_lets))
                        )
                        _walk_e(e.index, local_bound, cur_ranges, cur_lets)
                        return
                _walk_e(e.target, local_bound, cur_ranges, cur_lets)
                _walk_e(e.index, local_bound, cur_ranges, cur_lets)
                return
            if isinstance(e, SubSliceExpr):
                if isinstance(e.target, IdentExpr) and e.target.name not in local_bound:
                    vb = self._lookup_var(e.target.name)
                    if vb is not None and isinstance(vb.ty, (FixedArrayTy, VarArrayTy, SliceTy)):
                        call_used.add(e.target.name)
                        external_arr_uses[e.target.name] = external_arr_uses.get(e.target.name, False) or e.is_mut
                        if isinstance(vb.ty, VarArrayTy) and vb.unboxed_view_mode is None:
                            accesses.setdefault(e.target.name, []).append(
                                (id(e), None, e.is_mut, 0, set(local_bound), dict(cur_ranges), dict(cur_lets))
                            )
                _walk_e(e.start, local_bound, cur_ranges, cur_lets)
                _walk_e(e.end, local_bound, cur_ranges, cur_lets)
                return
            if isinstance(e, CallExpr):
                ct = self.tc.call_targets.get(id(e))
                if ct is not None and ct.kind == "builtin":
                    if ct.name == "get" and len(e.args) == 2 and isinstance(e.args[0], IdentExpr) and e.args[0].name not in local_bound:
                        vb = self._lookup_var(e.args[0].name)
                        if vb is not None and isinstance(vb.ty, VarArrayTy):
                            accesses.setdefault(e.args[0].name, []).append(
                                (id(e), e.args[1], False, 1, set(local_bound), dict(cur_ranges), dict(cur_lets))
                            )
                            _walk_e(e.args[1], local_bound, cur_ranges, cur_lets)
                            return
                    if ct.name == "set" and len(e.args) == 3 and isinstance(e.args[0], IdentExpr) and e.args[0].name not in local_bound:
                        vb = self._lookup_var(e.args[0].name)
                        if vb is not None and isinstance(vb.ty, VarArrayTy):
                            accesses.setdefault(e.args[0].name, []).append(
                                (id(e), e.args[1], True, 1, set(local_bound), dict(cur_ranges), dict(cur_lets))
                            )
                            _walk_e(e.args[1], local_bound, cur_ranges, cur_lets)
                            _walk_e(e.args[2], local_bound, cur_ranges, cur_lets)
                            return
                    if ct.name in _SIMD_LOAD_INFO and len(e.args) == 2 and isinstance(e.args[0], IdentExpr) and e.args[0].name not in local_bound:
                        vb = self._lookup_var(e.args[0].name)
                        if vb is not None and isinstance(vb.ty, (FixedArrayTy, VarArrayTy, SliceTy)):
                            width = _SIMD_LOAD_INFO[ct.name][2]
                            accesses.setdefault(e.args[0].name, []).append(
                                (id(e), e.args[1], False, width, set(local_bound), dict(cur_ranges), dict(cur_lets))
                            )
                            _walk_e(e.args[1], local_bound, cur_ranges, cur_lets)
                            return
                    if ct.name in _SIMD_STORE_INFO and len(e.args) == 3 and isinstance(e.args[0], IdentExpr) and e.args[0].name not in local_bound:
                        vb = self._lookup_var(e.args[0].name)
                        if vb is not None and isinstance(vb.ty, (FixedArrayTy, VarArrayTy, SliceTy)):
                            width = _SIMD_STORE_INFO[ct.name][2]
                            accesses.setdefault(e.args[0].name, []).append(
                                (id(e), e.args[1], True, width, set(local_bound), dict(cur_ranges), dict(cur_lets))
                            )
                            _walk_e(e.args[1], local_bound, cur_ranges, cur_lets)
                            _walk_e(e.args[2], local_bound, cur_ranges, cur_lets)
                            return
                    if ct.name in _WIRE_READ_INFO and len(e.args) == 2 and isinstance(e.args[0], IdentExpr) and e.args[0].name not in local_bound:
                        vb = self._lookup_var(e.args[0].name)
                        if vb is not None and isinstance(vb.ty, (FixedArrayTy, VarArrayTy, SliceTy)):
                            width = _WIRE_READ_INFO[ct.name][2]
                            accesses.setdefault(e.args[0].name, []).append(
                                (id(e), e.args[1], False, width, set(local_bound), dict(cur_ranges), dict(cur_lets))
                            )
                            _walk_e(e.args[1], local_bound, cur_ranges, cur_lets)
                            return
                    if ct.name in _WIRE_WRITE_INFO and len(e.args) == 3 and isinstance(e.args[0], IdentExpr) and e.args[0].name not in local_bound:
                        vb = self._lookup_var(e.args[0].name)
                        if vb is not None and isinstance(vb.ty, (FixedArrayTy, VarArrayTy, SliceTy)):
                            width = _WIRE_WRITE_INFO[ct.name][2]
                            accesses.setdefault(e.args[0].name, []).append(
                                (id(e), e.args[1], True, width, set(local_bound), dict(cur_ranges), dict(cur_lets))
                            )
                            _walk_e(e.args[1], local_bound, cur_ranges, cur_lets)
                            _walk_e(e.args[2], local_bound, cur_ranges, cur_lets)
                            return
                    if ct.name in ("slice", "mut_slice") and len(e.args) == 3:
                        if isinstance(e.args[0], IdentExpr) and e.args[0].name not in local_bound:
                            vb = self._lookup_var(e.args[0].name)
                            if vb is not None and isinstance(vb.ty, (FixedArrayTy, VarArrayTy, SliceTy)):
                                call_used.add(e.args[0].name)
                                external_arr_uses[e.args[0].name] = external_arr_uses.get(e.args[0].name, False) or (ct.name == "mut_slice")
                                if isinstance(vb.ty, VarArrayTy) and vb.unboxed_view_mode is None:
                                    accesses.setdefault(e.args[0].name, []).append(
                                        (id(e), None, ct.name == "mut_slice", 0, set(local_bound), dict(cur_ranges), dict(cur_lets))
                                    )
                        for a in e.args[1:]:
                            _walk_e(a, local_bound, cur_ranges, cur_lets)
                        return
                    if ct.name in ("push", "pop", "as_ptr", "as_bytes_ptr", "as_mut_bytes_ptr") and e.args:
                        has_pack_reloc_risk = True
                        if isinstance(e.args[0], IdentExpr) and e.args[0].name not in local_bound:
                            disqualified.add(e.args[0].name)
                    for a in e.args:
                        _walk_e(a, local_bound, cur_ranges, cur_lets)
                    return
                if ct is not None and ct.kind == "method":
                    assert isinstance(e.callee, FieldExpr)
                    _walk_e(e.callee.target, local_bound, cur_ranges, cur_lets)
                    return
                if ct is not None and ct.kind == "fn" and ct.name not in self._fns_needing_env:
                    # Pure leaf function: cannot allocate, resize, seal, or relocate any VarArray!
                    callee_info = self.tc.fns[ct.name]
                    for pidx, (a, p) in enumerate(zip(e.args, callee_info.params)):
                        if p.by_ref:
                            cur_lv: Expr = a
                            while isinstance(cur_lv, (FieldExpr, IndexExpr)):
                                cur_lv = cur_lv.target
                            if isinstance(cur_lv, IdentExpr) and cur_lv.name not in local_bound:
                                disqualified.add(cur_lv.name)
                                vb_r = self._lookup_var(cur_lv.name)
                                if vb_r is not None and isinstance(vb_r.ty, (FixedArrayTy, VarArrayTy, SliceTy)):
                                    external_arr_uses[cur_lv.name] = True
                        if isinstance(a, IdentExpr) and a.name not in local_bound:
                            vb = self._lookup_var(a.name)
                            view_mode = self._fn_param_views.get((ct.name, pidx))
                            p_writes = p.by_ref or p.is_mut or (isinstance(p.ty, FixedArrayTy) and p.mult == Mult.ONE) or (isinstance(p.ty, SliceTy) and p.ty.is_mut)
                            if vb is not None and isinstance(vb.ty, VarArrayTy) and (view_mode is not None or isinstance(p.ty, SliceTy)):
                                call_used.add(a.name)
                                is_w_call = (view_mode == "rw") or (isinstance(p.ty, SliceTy) and p.ty.is_mut)
                                external_arr_uses[a.name] = external_arr_uses.get(a.name, False) or is_w_call
                                if vb.unboxed_view_mode is None:
                                    accesses.setdefault(a.name, []).append(
                                        (id(e), None, is_w_call, 0, set(local_bound), dict(cur_ranges), dict(cur_lets))
                                    )
                            elif vb is not None and isinstance(vb.ty, (FixedArrayTy, SliceTy)):
                                call_used.add(a.name)
                                external_arr_uses[a.name] = external_arr_uses.get(a.name, False) or p_writes
                            else:
                                disqualified.add(a.name)
                                if vb is not None and isinstance(vb.ty, (FixedArrayTy, VarArrayTy, SliceTy)):
                                    external_arr_uses[a.name] = True
                        _walk_e(a, local_bound, cur_ranges, cur_lets)
                    return
                if ct is not None and ct.kind in ("fn", "extern", "closure", "local"):
                    has_pack_reloc_risk = True
                    for a in e.args:
                        cur_lv2: Expr = a
                        while isinstance(cur_lv2, (FieldExpr, IndexExpr)):
                            cur_lv2 = cur_lv2.target
                        if isinstance(cur_lv2, IdentExpr) and cur_lv2.name not in local_bound:
                            disqualified.add(cur_lv2.name)
                            vb = self._lookup_var(cur_lv2.name)
                            if vb is not None and isinstance(vb.ty, (FixedArrayTy, VarArrayTy, SliceTy)):
                                external_arr_uses[cur_lv2.name] = True
                        _walk_e(a, local_bound, cur_ranges, cur_lets)
                    if ct.kind in ("closure", "local"):
                        _walk_e(e.callee, local_bound, cur_ranges, cur_lets)
                    return
                for a in e.args:
                    _walk_e(a, local_bound, cur_ranges, cur_lets)
                return
            if isinstance(e, Block):
                nb = set(local_bound)
                nr = dict(cur_ranges)
                nl = dict(cur_lets)
                for st in e.stmts:
                    _walk_s(st, nb, nr, nl)
                if e.tail_expr is not None:
                    _walk_e(e.tail_expr, nb, nr, nl)
                return
            if isinstance(e, (RegionExpr, RawBlockExpr)):
                _walk_e(e.body, local_bound, cur_ranges, cur_lets)
            elif isinstance(e, IfExpr):
                nb_if = set(local_bound)
                nr_if = dict(cur_ranges)
                nl_if = dict(cur_lets)
                for ci in e.cond_inits:
                    _walk_e(ci.init, nb_if, nr_if, nl_if)
                    if ci.is_decl:
                        nb_if.add(ci.name)
                        nr_if.pop(ci.name, None)
                        nl_if.pop(ci.name, None)
                    elif ci.name not in nb_if:
                        mutated_vars.add(ci.name)
                        disqualified.add(ci.name)
                _walk_e(e.cond, nb_if, nr_if, nl_if)
                _walk_e(e.then_block, nb_if, nr_if, nl_if)
                if e.else_branch is not None:
                    _walk_e(e.else_branch, nb_if, nr_if, nl_if)
            elif isinstance(e, ChainedCmpExpr):
                for opnd in e.operands:
                    _walk_e(opnd, local_bound, cur_ranges, cur_lets)
            elif isinstance(e, TernaryExpr):
                _walk_e(e.cond, local_bound, cur_ranges, cur_lets)
                _walk_e(e.then_expr, local_bound, cur_ranges, cur_lets)
                _walk_e(e.else_expr, local_bound, cur_ranges, cur_lets)
            elif isinstance(e, MatchExpr):
                _walk_e(e.scrutinee, local_bound, cur_ranges, cur_lets)
                for arm in e.arms:
                    pnames: Set[str] = set()
                    self._collect_pat_var_names(arm.pattern, pnames)
                    nb = set(local_bound) | pnames
                    nr = dict(cur_ranges)
                    nl = dict(cur_lets)
                    for pn in pnames:
                        nr.pop(pn, None)
                        nl.pop(pn, None)
                    _walk_e(arm.body, nb, nr, nl)
            elif isinstance(e, BinExpr):
                _walk_e(e.left, local_bound, cur_ranges, cur_lets)
                _walk_e(e.right, local_bound, cur_ranges, cur_lets)
            elif isinstance(e, (UnaryExpr, FieldExpr, TupleIndexExpr, CastExpr)):
                sub = e.operand if isinstance(e, UnaryExpr) else (e.expr if isinstance(e, CastExpr) else e.target)
                _walk_e(sub, local_bound, cur_ranges, cur_lets)
            elif isinstance(e, (TupleExpr, ArrayLitExpr)):
                for el in e.elems:
                    _walk_e(el, local_bound, cur_ranges, cur_lets)
            elif isinstance(e, ArrayRepeatExpr):
                _walk_e(e.value, local_bound, cur_ranges, cur_lets)
            elif isinstance(e, ArrayFillExpr):
                for el in e.prefix:
                    _walk_e(el, local_bound, cur_ranges, cur_lets)
                for ent in e.entries:
                    _walk_e(ent.start, local_bound, cur_ranges, cur_lets)
                    if ent.end is not None:
                        _walk_e(ent.end, local_bound, cur_ranges, cur_lets)
                    _walk_e(ent.value, local_bound, cur_ranges, cur_lets)
                if e.fill is not None:
                    _walk_e(e.fill, local_bound, cur_ranges, cur_lets)
            elif isinstance(e, RangeExpr):
                _walk_e(e.start, local_bound, cur_ranges, cur_lets)
                _walk_e(e.end, local_bound, cur_ranges, cur_lets)
            elif isinstance(e, StructLitExpr):
                for _, fe in e.fields:
                    _walk_e(fe, local_bound, cur_ranges, cur_lets)
            elif isinstance(e, TryExpr):
                _walk_e(e.expr, local_bound, cur_ranges, cur_lets)

        def _walk_s(
            s: Stmt,
            local_bound: Set[str],
            cur_ranges: Dict[str, Tuple[Optional[int], Optional[int], str, str, Type, Tuple[str, ...]]],
            cur_lets: Dict[str, Tuple[Expr, Set[str], Dict[str, Tuple[Optional[int], Optional[int], str, str, Type, Tuple[str, ...]]], Dict[str, Any]]],
        ) -> None:
            if not can_hoist:
                return
            if isinstance(s, LetStmt):
                if s.init is not None:
                    _walk_e(s.init, local_bound, cur_ranges, cur_lets)
                prev_bound = set(local_bound)
                prev_ranges = dict(cur_ranges)
                prev_lets = dict(cur_lets)
                new_names: Set[str] = set()
                _bind_names(s.bind, new_names)
                local_bound.update(new_names)
                for nm in new_names:
                    cur_ranges.pop(nm, None)
                    cur_lets.pop(nm, None)
                if s.init is not None and not isinstance(s.init, UninitExpr) and isinstance(s.bind, IdentBind) and (
                    (not s.bind.is_mut)
                    or (
                        s.bind.name not in body_assigned_names
                        and not _expr_mentions_any(s.init, body_assigned_names)
                    )
                ):
                    cur_lets[s.bind.name] = (s.init, prev_bound, prev_ranges, prev_lets)
            elif isinstance(s, AssignStmt):
                if isinstance(s.target, IdentExpr):
                    cur_lets.pop(s.target.name, None)
                    cur_ranges.pop(s.target.name, None)
                    if s.target.name not in local_bound:
                        mutated_vars.add(s.target.name)
                        disqualified.add(s.target.name)
                elif isinstance(s.target, IndexExpr):
                    if isinstance(s.target.target, IdentExpr) and s.target.target.name not in local_bound:
                        vb = self._lookup_var(s.target.target.name)
                        if vb is not None and isinstance(vb.ty, (FixedArrayTy, VarArrayTy, SliceTy)):
                            accesses.setdefault(s.target.target.name, []).append(
                                (id(s.target), s.target.index, True, 1, set(local_bound), dict(cur_ranges), dict(cur_lets))
                            )
                            _walk_e(s.target.index, local_bound, cur_ranges, cur_lets)
                            _walk_e(s.value, local_bound, cur_ranges, cur_lets)
                            return
                    cur_lv_i: Expr = s.target
                    while isinstance(cur_lv_i, (FieldExpr, IndexExpr)):
                        cur_lv_i = cur_lv_i.target
                    if isinstance(cur_lv_i, IdentExpr) and cur_lv_i.name not in local_bound:
                        disqualified.add(cur_lv_i.name)
                        vb_i = self._lookup_var(cur_lv_i.name)
                        if vb_i is not None and isinstance(vb_i.ty, (FixedArrayTy, VarArrayTy, SliceTy)):
                            external_arr_uses[cur_lv_i.name] = True
                    _walk_e(s.target, local_bound, cur_ranges, cur_lets)
                else:
                    cur_lv_f: Expr = s.target
                    while isinstance(cur_lv_f, (FieldExpr, IndexExpr)):
                        cur_lv_f = cur_lv_f.target
                    if isinstance(cur_lv_f, IdentExpr) and cur_lv_f.name not in local_bound:
                        disqualified.add(cur_lv_f.name)
                        vb_f = self._lookup_var(cur_lv_f.name)
                        if vb_f is not None and isinstance(vb_f.ty, (FixedArrayTy, VarArrayTy, SliceTy)):
                            external_arr_uses[cur_lv_f.name] = True
                    _walk_e(s.target, local_bound, cur_ranges, cur_lets)
                _walk_e(s.value, local_bound, cur_ranges, cur_lets)
            elif isinstance(s, WhileStmt):
                nb_w = set(local_bound)
                nr_w = dict(cur_ranges)
                nl_w = dict(cur_lets)
                for ci in s.cond_inits:
                    _walk_e(ci.init, nb_w, nr_w, nl_w)
                    if ci.is_decl:
                        nb_w.add(ci.name)
                        nr_w.pop(ci.name, None)
                        nl_w.pop(ci.name, None)
                    elif ci.name not in nb_w:
                        mutated_vars.add(ci.name)
                        disqualified.add(ci.name)
                _walk_e(s.cond, nb_w, nr_w, nl_w)
                _walk_e(s.body, nb_w, nr_w, nl_w)
            elif isinstance(s, ForStmt):
                _walk_e(s.start, local_bound, cur_ranges, cur_lets)
                _walk_e(s.end, local_bound, cur_ranges, cur_lets)
                nb = set(local_bound)
                nb.add(s.var)
                inner_ranges = dict(cur_ranges)
                inner_ranges.pop(s.var, None)
                sty = self.tc.type_of(s.start)
                lo_info = self._try_loop_inv_bound_c(s.start, local_bound)
                hi_info = self._try_loop_inv_bound_c(s.end, local_bound)
                if not s.inclusive and lo_info is not None and hi_info is not None:
                    clo, lo_c, lo_deps = lo_info
                    chi, hi_c, hi_deps = hi_info
                    if not (clo is not None and chi is not None and clo >= chi):
                        inner_ranges[s.var] = (
                            clo,
                            chi,
                            lo_c,
                            hi_c,
                            sty if is_int_type(sty) else I64_TY,
                            lo_deps + hi_deps,
                        )
                inner_lets = dict(cur_lets)
                inner_lets.pop(s.var, None)
                _walk_e(s.body, nb, inner_ranges, inner_lets)
            elif isinstance(s, ReturnStmt) and s.value is not None:
                _walk_e(s.value, local_bound, cur_ranges, cur_lets)
            elif isinstance(s, BlockYieldStmt) and s.value is not None:
                _walk_e(s.value, local_bound, cur_ranges, cur_lets)
            elif isinstance(s, ExprStmt):
                _walk_e(s.expr, local_bound, cur_ranges, cur_lets)

        _walk_e(body, set(), outer_loop_ranges, {})
        return can_hoist, accesses, disqualified, call_used, external_arr_uses, mutated_vars, has_pack_reloc_risk

    def _is_exact_affine_index(
        self,
        idx_expr: Expr,
        loop_ranges: Dict[str, Tuple[Optional[int], Optional[int], str, str, Type, Tuple[str, ...]]],
        mutated_vars: Set[str],
        local_bound: Set[str],
        local_lets: Optional[Dict[str, Tuple[Expr, Set[str], Dict[str, Tuple[Optional[int], Optional[int], str, str, Type, Tuple[str, ...]]], Dict[str, Any]]]] = None,
        _depth: int = 0,
    ) -> Optional[Set[str]]:
        """Return set of loop vars used iff `idx_expr` attains BOTH endpoints of `_analyze_index_bounds`, else None."""
        if _depth > 8:
            return None
        cv = self._const_int_expr(idx_expr)
        if cv is not None and self._fits_int_type(cv, I64_TY):
            return set()
        if isinstance(idx_expr, IdentExpr):
            if local_lets is not None and idx_expr.name in local_lets:
                l_expr, l_bound, l_ranges, l_lets = local_lets[idx_expr.name]
                return self._is_exact_affine_index(
                    l_expr, l_ranges, mutated_vars, l_bound, l_lets, _depth + 1
                )
            if idx_expr.name in loop_ranges:
                _, _, _, _, _, deps = loop_ranges[idx_expr.name]
                if any(d in mutated_vars for d in deps):
                    return None
                return {idx_expr.name}
            if idx_expr.name in local_bound:
                return None
            if idx_expr.name not in mutated_vars:
                vb = self._lookup_var(idx_expr.name)
                if vb is not None and is_int_type(vb.ty) and vb.ty not in (U8_TY, U64_TY):
                    return set()
            return None
        if isinstance(idx_expr, BinExpr):
            if idx_expr.op == "+":
                vl = self._is_exact_affine_index(
                    idx_expr.left, loop_ranges, mutated_vars, local_bound, local_lets, _depth + 1
                )
                vr = self._is_exact_affine_index(
                    idx_expr.right, loop_ranges, mutated_vars, local_bound, local_lets, _depth + 1
                )
                if vl is not None and vr is not None and vl.isdisjoint(vr):
                    return vl | vr
                return None
            if idx_expr.op == "-":
                vl = self._is_exact_affine_index(
                    idx_expr.left, loop_ranges, mutated_vars, local_bound, local_lets, _depth + 1
                )
                rc = self._const_int_expr(idx_expr.right)
                if vl is not None and rc is not None:
                    return vl
                return None
            if idx_expr.op == "*":
                rc = self._const_int_expr(idx_expr.right)
                if rc is not None and rc > 0:
                    return self._is_exact_affine_index(
                        idx_expr.left, loop_ranges, mutated_vars, local_bound, local_lets, _depth + 1
                    )
                lc = self._const_int_expr(idx_expr.left)
                if lc is not None and lc > 0:
                    return self._is_exact_affine_index(
                        idx_expr.right, loop_ranges, mutated_vars, local_bound, local_lets, _depth + 1
                    )
                return None
        return None

    def _body_is_unconditional_straight_line(self, block: Block) -> bool:
        """Return True iff every statement/expression in `block` executes unconditionally without side-effecting calls."""

        def _ok_e(e: Expr) -> bool:
            if isinstance(e, (IfExpr, MatchExpr, ClosureExpr, ParallelExpr, ParReduceExpr, TryExpr)):
                return False
            if isinstance(e, Block):
                return all(_ok_s(s) for s in e.stmts) and (e.tail_expr is None or _ok_e(e.tail_expr))
            if isinstance(e, RegionExpr):
                return _ok_e(e.body)
            if isinstance(e, CallExpr):
                ct = self.tc.call_targets.get(id(e))
                if ct is None or ct.kind in ("fn", "extern", "closure", "local"):
                    return False
                return all(_ok_e(a) for a in e.args)
            if isinstance(e, StructLitExpr):
                return all(_ok_e(fe) for _, fe in e.fields)
            if isinstance(e, (BinExpr, IndexExpr)):
                l = e.left if isinstance(e, BinExpr) else e.target
                r = e.right if isinstance(e, BinExpr) else e.index
                return _ok_e(l) and _ok_e(r)
            if isinstance(e, SubSliceExpr):
                return _ok_e(e.target) and _ok_e(e.start) and _ok_e(e.end)
            if isinstance(e, (UnaryExpr, FieldExpr, TupleIndexExpr, CastExpr)):
                sub = e.operand if isinstance(e, UnaryExpr) else (e.expr if isinstance(e, CastExpr) else e.target)
                return _ok_e(sub)
            if isinstance(e, (TupleExpr, ArrayLitExpr, VarArrayLitExpr)):
                return all(_ok_e(el) for el in e.elems)
            if isinstance(e, ArrayRepeatExpr):
                return _ok_e(e.value)
            if isinstance(e, ArrayFillExpr):
                return (
                    all(_ok_e(el) for el in e.prefix)
                    and all(
                        _ok_e(ent.start)
                        and (ent.end is None or _ok_e(ent.end))
                        and _ok_e(ent.value)
                        for ent in e.entries
                    )
                    and (e.fill is None or _ok_e(e.fill))
                )
            if isinstance(e, RangeExpr):
                return _ok_e(e.start) and _ok_e(e.end)
            if isinstance(e, VarArrayNewExpr):
                return _ok_e(e.cap)
            return True

        def _ok_s(s: Stmt) -> bool:
            if isinstance(s, (WhileStmt, ParForStmt, ReturnStmt, BreakStmt, ContinueStmt, BlockYieldStmt)):
                return False
            if isinstance(s, ForStmt):
                clo = self._const_int_expr(s.start)
                chi = self._const_int_expr(s.end)
                if clo is None or chi is None:
                    return False
                if (clo > chi) if s.inclusive else (clo >= chi):
                    return False
                return _ok_e(s.body)
            if isinstance(s, LetStmt):
                return s.init is None or _ok_e(s.init)
            if isinstance(s, AssignStmt):
                return _ok_e(s.target) and _ok_e(s.value)
            if isinstance(s, ExprStmt):
                return _ok_e(s.expr)
            return False

        return _ok_e(block)

    def _try_emit_soa_simd_for_loop(
        self,
        stmt: ForStmt,
        const_lo: Optional[int],
        const_hi: Optional[int],
        start_tmp: str,
        end_tmp: str,
    ) -> bool:
        """Brique 8 Auto-SIMD FMA vectorizer for pure elementwise `soa struct` `f32` loops.

        Detects loops of the form `for i in 0..N { bodies[i].f += ... }` over `soa struct`
        `f32` fields and emits an 8-wide SIMD FMA tile loop (`zc_rt_f32x8_fma`, dual-NEON /
        AVX2 / scalar fallback) + exact scalar `fmaf` epilogue with `restrict` field pointers.
        """
        if stmt.inclusive or const_lo != 0 or stmt.body.tail_expr is not None or not stmt.body.stmts:
            return False
        iv = stmt.var

        soa_arrs: Dict[str, Tuple[_VarBinding, FixedArrayTy, StructDefInfo]] = {}
        touched_fields: List[Tuple[str, str, bool]] = []
        written_fields_set: Set[Tuple[str, str]] = set()
        seen_fields_set: Set[Tuple[str, str]] = set()

        def _match_soa_field_at_iv(e: Expr) -> Optional[Tuple[str, str]]:
            if not (isinstance(e, FieldExpr) and isinstance(e.target, IndexExpr)):
                return None
            idx_e = e.target.index
            if not (isinstance(idx_e, IdentExpr) and idx_e.name == iv):
                return None
            arr_e = e.target.target
            if not isinstance(arr_e, IdentExpr):
                return None
            vb = self._lookup_var(arr_e.name)
            if vb is None:
                return None
            sinfo = self._soa_struct_of(vb.ty)
            if sinfo is None:
                return None
            assert isinstance(vb.ty, FixedArrayTy)
            finfo = sinfo.field_map.get(e.field)
            if finfo is None or finfo.ty != F32_TY:
                return None
            soa_arrs[arr_e.name] = (vb, vb.ty, sinfo)
            return (arr_e.name, e.field)

        def _mentions_iv_or_arr(e: Expr) -> bool:
            if isinstance(e, IdentExpr):
                if e.name == iv or e.name in soa_arrs:
                    return True
                vb = self._lookup_var(e.name)
                if vb is not None and self._soa_struct_of(vb.ty) is not None:
                    return True
                return False
            if isinstance(e, LitExpr):
                return False
            if isinstance(e, UnaryExpr):
                return _mentions_iv_or_arr(e.operand)
            if isinstance(e, BinExpr):
                return _mentions_iv_or_arr(e.left) or _mentions_iv_or_arr(e.right)
            if isinstance(e, CastExpr):
                return _mentions_iv_or_arr(e.expr)
            if isinstance(e, FieldExpr):
                return _mentions_iv_or_arr(e.target)
            return True

        def _validate_rhs_f32(e: Expr) -> bool:
            if self.tc.type_of(e) != F32_TY:
                return False
            mf = _match_soa_field_at_iv(e)
            if mf is not None:
                if mf not in seen_fields_set:
                    seen_fields_set.add(mf)
                    touched_fields.append((mf[0], mf[1], False))
                return True
            if isinstance(e, BinExpr) and e.op in ("+", "-", "*"):
                return _validate_rhs_f32(e.left) and _validate_rhs_f32(e.right)
            if isinstance(e, UnaryExpr) and e.op == "-":
                return _validate_rhs_f32(e.operand)
            if not _mentions_iv_or_arr(e):
                return True
            return False

        parsed_stmts: List[Tuple[str, str, Optional[str], Expr]] = []
        for s in stmt.body.stmts:
            if not isinstance(s, AssignStmt):
                return False
            if s.op not in (None, "+", "-", "*"):
                return False
            lhs_mf = _match_soa_field_at_iv(s.target)
            if lhs_mf is None:
                return False
            if not _validate_rhs_f32(s.value):
                return False
            written_fields_set.add(lhs_mf)
            if lhs_mf not in seen_fields_set:
                seen_fields_set.add(lhs_mf)
                touched_fields.append((lhs_mf[0], lhs_mf[1], True))
            parsed_stmts.append((lhs_mf[0], lhs_mf[1], s.op, s.value))

        if not soa_arrs:
            return False

        arr_names = sorted(soa_arrs.keys())
        allow_restrict = True
        if len(arr_names) > 1:
            for i_a in range(len(arr_names)):
                vb1 = soa_arrs[arr_names[i_a]][0]
                for j_a in range(i_a + 1, len(arr_names)):
                    vb2 = soa_arrs[arr_names[j_a]][0]
                    if vb1.c_name == vb2.c_name:
                        allow_restrict = False
                    elif vb1.is_fixed_array_ptr and vb2.is_fixed_array_ptr:
                        p1, p2 = vb1.fn_param_idx, vb2.fn_param_idx
                        if not (
                            self._cur_fn is not None
                            and p1 is not None
                            and p2 is not None
                            and (self._cur_fn.name, min(p1, p2), max(p1, p2)) in self._fn_param_disjoint
                        ):
                            allow_restrict = False

        min_cap = min(ty.size for _, ty, _ in soa_arrs.values())
        bounds_proved = const_hi is not None and 0 <= const_hi <= min_cap
        if not bounds_proved:
            end_aff = self._extract_affine(stmt.end)
            if end_aff is not None and self._farkas_try_upper_const(end_aff, min_cap):
                bounds_proved = True

        if bounds_proved and self._cert_sink is not None:
            for aname, (_, aty, _) in soa_arrs.items():
                self._farkas_record_for_loop_bce(stmt, aname, aty.size)

        self._emit_line("/* Brique 8: Conflict-Free SoA Auto-SIMD FMA Loop (8-wide + exact scalar fmaf epilogue) */")
        self._emit_line("{")
        self._indent += 1
        self._emit_line(f"if ({start_tmp} < {end_tmp}) {{")
        self._indent += 1
        n_var = self._fresh_tmp("soa_n")
        self._emit_line(f"const size_t {n_var} = (size_t)({end_tmp});")
        if not bounds_proved:
            self._emit_line(
                f"if (ZC_RT_UNLIKELY({n_var} > (size_t){min_cap}u)) {{ zc_rt_trap(\"soa auto-simd loop OOB\", (uint64_t){n_var}, {min_cap}u); }}"
            )

        ptr_map: Dict[Tuple[str, str], str] = {}
        restr_q = "ZC_RESTRICT " if allow_restrict else ""
        for aname, fname, _ in touched_fields:
            key = (aname, fname)
            if key in ptr_map:
                continue
            avb, _, _ = soa_arrs[aname]
            fm = _mangle_ident(fname)
            acc = f"{avb.c_name}->{fm}" if avb.is_fixed_array_ptr else f"{avb.c_name}.{fm}"
            pvar = self._fresh_tmp(f"sp_{fname}")
            if key in written_fields_set:
                self._emit_line(f"float * {restr_q}{pvar} = {acc};")
            else:
                self._emit_line(f"const float * {restr_q}{pvar} = {acc};")
            ptr_map[key] = pvar

        inv_scalar_c: Dict[int, str] = {}
        inv_splat_c: Dict[int, str] = {}

        def _hoist_invariants(e: Expr, *, split_top_mul: bool = False) -> None:
            if _match_soa_field_at_iv(e) is not None:
                return
            if split_top_mul and isinstance(e, BinExpr) and e.op == "*":
                _hoist_invariants(e.left)
                _hoist_invariants(e.right)
                return
            if isinstance(e, BinExpr) and e.op in ("+", "-", "*") and _mentions_iv_or_arr(e):
                if e.op in ("+", "-"):
                    _hoist_invariants(e.left, split_top_mul=(e.op == "+"))
                    _hoist_invariants(e.right, split_top_mul=True)
                else:
                    _hoist_invariants(e.left)
                    _hoist_invariants(e.right)
                return
            if isinstance(e, UnaryExpr) and e.op == "-" and _mentions_iv_or_arr(e):
                _hoist_invariants(e.operand)
                return
            if id(e) not in inv_scalar_c:
                sval = self._emit_expr(e)
                stmp = self._fresh_tmp("sf")
                vtmp = self._fresh_tmp("vsf")
                self._emit_line(f"const float {stmp} = {sval};")
                self._emit_line(f"const zc_f32x8 {vtmp} = zc_rt_f32x8_splat({stmp});")
                inv_scalar_c[id(e)] = stmp
                inv_splat_c[id(e)] = vtmp

        for _, _, op_s, rhs_e in parsed_stmts:
            _hoist_invariants(rhs_e, split_top_mul=(op_s in ("+", "-")))

        idx_v = self._fresh_tmp("si")
        vend_v = self._fresh_tmp("svend")
        self._emit_line(f"size_t {idx_v} = 0u;")
        self._emit_line(f"const size_t {vend_v} = ({n_var} / 8u) * 8u;")

        def _emit_simd_expr(e: Expr, reg_cache: Dict[Tuple[str, str], str]) -> str:
            mf = _match_soa_field_at_iv(e)
            if mf is not None:
                if mf in reg_cache:
                    return reg_cache[mf]
                tmp = self._fresh_tmp("vl")
                self._emit_line(f"zc_f32x8 {tmp} = zc_rt_f32x8_load_f32({ptr_map[mf]} + {idx_v});")
                reg_cache[mf] = tmp
                return tmp
            if id(e) in inv_splat_c:
                return inv_splat_c[id(e)]
            if isinstance(e, UnaryExpr) and e.op == "-":
                ov = _emit_simd_expr(e.operand, reg_cache)
                return f"zc_rt_f32x8_neg({ov})"
            if isinstance(e, BinExpr):
                if e.op == "+":
                    if isinstance(e.left, BinExpr) and e.left.op == "*":
                        va = _emit_simd_expr(e.left.left, reg_cache)
                        vb = _emit_simd_expr(e.left.right, reg_cache)
                        vc = _emit_simd_expr(e.right, reg_cache)
                        return f"zc_rt_f32x8_fma({va}, {vb}, {vc})"
                    if isinstance(e.right, BinExpr) and e.right.op == "*":
                        va = _emit_simd_expr(e.right.left, reg_cache)
                        vb = _emit_simd_expr(e.right.right, reg_cache)
                        vc = _emit_simd_expr(e.left, reg_cache)
                        return f"zc_rt_f32x8_fma({va}, {vb}, {vc})"
                    return f"zc_rt_f32x8_add({_emit_simd_expr(e.left, reg_cache)}, {_emit_simd_expr(e.right, reg_cache)})"
                if e.op == "-":
                    if isinstance(e.right, BinExpr) and e.right.op == "*":
                        va = _emit_simd_expr(e.right.left, reg_cache)
                        vb = _emit_simd_expr(e.right.right, reg_cache)
                        vc = _emit_simd_expr(e.left, reg_cache)
                        return f"zc_rt_f32x8_fma(zc_rt_f32x8_neg({va}), {vb}, {vc})"
                    return f"zc_rt_f32x8_sub({_emit_simd_expr(e.left, reg_cache)}, {_emit_simd_expr(e.right, reg_cache)})"
                if e.op == "*":
                    return f"zc_rt_f32x8_mul({_emit_simd_expr(e.left, reg_cache)}, {_emit_simd_expr(e.right, reg_cache)})"
            raise AssertionError("unreachable in validated SoA SIMD expr")

        def _emit_scalar_expr(e: Expr, reg_cache: Dict[Tuple[str, str], str]) -> str:
            mf = _match_soa_field_at_iv(e)
            if mf is not None:
                if mf in reg_cache:
                    return reg_cache[mf]
                return f"{ptr_map[mf]}[{idx_v}]"
            if id(e) in inv_scalar_c:
                return inv_scalar_c[id(e)]
            if isinstance(e, UnaryExpr) and e.op == "-":
                return f"(-({_emit_scalar_expr(e.operand, reg_cache)}))"
            if isinstance(e, BinExpr):
                if e.op == "+":
                    if isinstance(e.left, BinExpr) and e.left.op == "*":
                        a = _emit_scalar_expr(e.left.left, reg_cache)
                        b = _emit_scalar_expr(e.left.right, reg_cache)
                        c = _emit_scalar_expr(e.right, reg_cache)
                        return f"fmaf({a}, {b}, {c})"
                    if isinstance(e.right, BinExpr) and e.right.op == "*":
                        a = _emit_scalar_expr(e.right.left, reg_cache)
                        b = _emit_scalar_expr(e.right.right, reg_cache)
                        c = _emit_scalar_expr(e.left, reg_cache)
                        return f"fmaf({a}, {b}, {c})"
                    return f"({_emit_scalar_expr(e.left, reg_cache)} + {_emit_scalar_expr(e.right, reg_cache)})"
                if e.op == "-":
                    if isinstance(e.right, BinExpr) and e.right.op == "*":
                        a = _emit_scalar_expr(e.right.left, reg_cache)
                        b = _emit_scalar_expr(e.right.right, reg_cache)
                        c = _emit_scalar_expr(e.left, reg_cache)
                        return f"fmaf(-({a}), {b}, {c})"
                    return f"({_emit_scalar_expr(e.left, reg_cache)} - {_emit_scalar_expr(e.right, reg_cache)})"
                if e.op == "*":
                    return f"({_emit_scalar_expr(e.left, reg_cache)} * {_emit_scalar_expr(e.right, reg_cache)})"
            raise AssertionError("unreachable in validated SoA scalar expr")

        self._emit_line(f"for (; {idx_v} < {vend_v}; {idx_v} += 8u) {{")
        self._indent += 1
        simd_regs: Dict[Tuple[str, str], str] = {}
        for aname, fname, op, rhs_e in parsed_stmts:
            key = (aname, fname)
            if op is None:
                res_c = _emit_simd_expr(rhs_e, simd_regs)
            else:
                if key in simd_regs:
                    old_v = simd_regs[key]
                else:
                    old_v = self._fresh_tmp("vl")
                    self._emit_line(f"zc_f32x8 {old_v} = zc_rt_f32x8_load_f32({ptr_map[key]} + {idx_v});")
                    simd_regs[key] = old_v
                if op == "+" and isinstance(rhs_e, BinExpr) and rhs_e.op == "*":
                    va = _emit_simd_expr(rhs_e.left, simd_regs)
                    vb = _emit_simd_expr(rhs_e.right, simd_regs)
                    res_c = f"zc_rt_f32x8_fma({va}, {vb}, {old_v})"
                elif op == "-" and isinstance(rhs_e, BinExpr) and rhs_e.op == "*":
                    va = _emit_simd_expr(rhs_e.left, simd_regs)
                    vb = _emit_simd_expr(rhs_e.right, simd_regs)
                    res_c = f"zc_rt_f32x8_fma(zc_rt_f32x8_neg({va}), {vb}, {old_v})"
                elif op == "+":
                    res_c = f"zc_rt_f32x8_add({old_v}, {_emit_simd_expr(rhs_e, simd_regs)})"
                elif op == "-":
                    res_c = f"zc_rt_f32x8_sub({old_v}, {_emit_simd_expr(rhs_e, simd_regs)})"
                else:
                    res_c = f"zc_rt_f32x8_mul({old_v}, {_emit_simd_expr(rhs_e, simd_regs)})"
            nv = self._fresh_tmp("vr")
            self._emit_line(f"zc_f32x8 {nv} = {res_c};")
            self._emit_line(f"zc_rt_f32x8_store_f32({ptr_map[key]} + {idx_v}, {nv});")
            if not allow_restrict:
                for ck in [k for k in simd_regs if k[1] == fname and k[0] != aname]:
                    del simd_regs[ck]
            simd_regs[key] = nv
        self._indent -= 1
        self._emit_line("}")

        self._emit_line(f"for (; {idx_v} < {n_var}; ++{idx_v}) {{")
        self._indent += 1
        sc_regs: Dict[Tuple[str, str], str] = {}
        for aname, fname, op, rhs_e in parsed_stmts:
            key = (aname, fname)
            if op is None:
                res_s = _emit_scalar_expr(rhs_e, sc_regs)
            else:
                old_s = sc_regs.get(key, f"{ptr_map[key]}[{idx_v}]")
                if op == "+" and isinstance(rhs_e, BinExpr) and rhs_e.op == "*":
                    a = _emit_scalar_expr(rhs_e.left, sc_regs)
                    b = _emit_scalar_expr(rhs_e.right, sc_regs)
                    res_s = f"fmaf({a}, {b}, {old_s})"
                elif op == "-" and isinstance(rhs_e, BinExpr) and rhs_e.op == "*":
                    a = _emit_scalar_expr(rhs_e.left, sc_regs)
                    b = _emit_scalar_expr(rhs_e.right, sc_regs)
                    res_s = f"fmaf(-({a}), {b}, {old_s})"
                elif op == "+":
                    res_s = f"({old_s} + {_emit_scalar_expr(rhs_e, sc_regs)})"
                elif op == "-":
                    res_s = f"({old_s} - {_emit_scalar_expr(rhs_e, sc_regs)})"
                else:
                    res_s = f"({old_s} * {_emit_scalar_expr(rhs_e, sc_regs)})"
            ns = self._fresh_tmp("sr")
            self._emit_line(f"const float {ns} = {res_s};")
            self._emit_line(f"{ptr_map[key]}[{idx_v}] = {ns};")
            if not allow_restrict:
                for ck in [k for k in sc_regs if k[1] == fname and k[0] != aname]:
                    del sc_regs[ck]
            sc_regs[key] = ns
        self._indent -= 1
        self._emit_line("}")

        self._indent -= 1
        self._emit_line("}")
        self._indent -= 1
        self._emit_line("}")
        return True

    def _scan_soa_field_accesses(
        self,
        body: Block,
        outer_ranges: Dict[str, Tuple[Optional[int], Optional[int], str, str, Type, Tuple[str, ...]]],
    ) -> Tuple[
        Dict[Tuple[str, str], List[Tuple[int, Expr, bool, Set[str], Dict[str, Tuple[Optional[int], Optional[int], str, str, Type, Tuple[str, ...]]]]]],
        Set[str],
    ]:
        """Collect all `s[idx].field` accesses on `soa struct` fixed arrays inside a `for` loop (#22)."""
        soa_acc: Dict[Tuple[str, str], List[Tuple[int, Expr, bool, Set[str], Dict[str, Any]]]] = {}
        disq_soa: Set[str] = set()

        def _bind_names(b: LetBind, s: Set[str]) -> None:
            if isinstance(b, IdentBind):
                s.add(b.name)
            elif isinstance(b, TupleBind):
                for sb in b.elems:
                    _bind_names(sb, s)

        def _walk_e(e: Expr, bound: Set[str], ranges: Dict[str, Any]) -> None:
            if isinstance(e, FieldExpr):
                if isinstance(e.target, IndexExpr) and isinstance(e.target.target, IdentExpr):
                    aname = e.target.target.name
                    if aname not in bound:
                        vb = self._lookup_var(aname)
                        if vb is not None and self._soa_struct_of(vb.ty) is not None:
                            soa_acc.setdefault((aname, e.field), []).append(
                                (id(e.target), e.target.index, False, set(bound), dict(ranges))
                            )
                            _walk_e(e.target.index, bound, ranges)
                            return
                _walk_e(e.target, bound, ranges)
                return
            if isinstance(e, IndexExpr):
                if isinstance(e.target, IdentExpr) and e.target.name not in bound:
                    vb = self._lookup_var(e.target.name)
                    if vb is not None and self._soa_struct_of(vb.ty) is not None:
                        # Whole-struct AoS access `s[i]` disqualifies independent field hoisting
                        disq_soa.add(e.target.name)
                _walk_e(e.target, bound, ranges)
                _walk_e(e.index, bound, ranges)
                return
            if isinstance(e, IdentExpr) and e.name not in bound:
                vb = self._lookup_var(e.name)
                if vb is not None and self._soa_struct_of(vb.ty) is not None:
                    disq_soa.add(e.name)
                return
            if isinstance(e, Block):
                nb, nr = set(bound), dict(ranges)
                for st in e.stmts:
                    _walk_s(st, nb, nr)
                if e.tail_expr is not None:
                    _walk_e(e.tail_expr, nb, nr)
            elif isinstance(e, (RegionExpr, RawBlockExpr)):
                _walk_e(e.body, bound, ranges)
            elif isinstance(e, IfExpr):
                nb, nr = set(bound), dict(ranges)
                for ci in e.cond_inits:
                    _walk_e(ci.init, nb, nr)
                    if ci.is_decl:
                        nb.add(ci.name)
                        nr.pop(ci.name, None)
                _walk_e(e.cond, nb, nr)
                _walk_e(e.then_block, nb, nr)
                if e.else_branch is not None:
                    _walk_e(e.else_branch, nb, nr)
            elif isinstance(e, TernaryExpr):
                _walk_e(e.cond, bound, ranges)
                _walk_e(e.then_expr, bound, ranges)
                _walk_e(e.else_expr, bound, ranges)
            elif isinstance(e, ChainedCmpExpr):
                for opnd in e.operands:
                    _walk_e(opnd, bound, ranges)
            elif isinstance(e, BinExpr):
                _walk_e(e.left, bound, ranges)
                _walk_e(e.right, bound, ranges)
            elif isinstance(e, UnaryExpr):
                _walk_e(e.operand, bound, ranges)
            elif isinstance(e, CastExpr):
                _walk_e(e.expr, bound, ranges)
            elif isinstance(e, CallExpr):
                ct = self.tc.call_targets.get(id(e))
                if ct is None or ct.kind not in ("fn", "extern", "builtin", "ctor", "struct_ctor", "option_some", "result_ok", "result_err", "flags_ctor"):
                    _walk_e(e.callee, bound, ranges)
                for a in e.args:
                    _walk_e(a, bound, ranges)
            elif isinstance(e, MatchExpr):
                _walk_e(e.scrutinee, bound, ranges)
                for arm in e.arms:
                    pns: Set[str] = set()
                    self._collect_pat_var_names(arm.pattern, pns)
                    nb = set(bound) | pns
                    nr = dict(ranges)
                    for pn in pns:
                        nr.pop(pn, None)
                    _walk_e(arm.body, nb, nr)
            elif isinstance(e, TupleIndexExpr):
                _walk_e(e.target, bound, ranges)
            elif isinstance(e, (TupleExpr, ArrayLitExpr, VarArrayLitExpr)):
                for el in e.elems:
                    _walk_e(el, bound, ranges)
            elif isinstance(e, StructLitExpr):
                for _, fe in e.fields:
                    _walk_e(fe, bound, ranges)
            elif isinstance(e, TryExpr):
                _walk_e(e.expr, bound, ranges)

        def _walk_s(s: Stmt, bound: Set[str], ranges: Dict[str, Any]) -> None:
            if isinstance(s, LetStmt):
                if s.init is not None:
                    _walk_e(s.init, bound, ranges)
                nns: Set[str] = set()
                _bind_names(s.bind, nns)
                bound.update(nns)
                for nm in nns:
                    ranges.pop(nm, None)
            elif isinstance(s, AssignStmt):
                if (
                    isinstance(s.target, FieldExpr)
                    and isinstance(s.target.target, IndexExpr)
                    and isinstance(s.target.target.target, IdentExpr)
                ):
                    aname = s.target.target.target.name
                    if aname not in bound:
                        vb = self._lookup_var(aname)
                        if vb is not None and self._soa_struct_of(vb.ty) is not None:
                            soa_acc.setdefault((aname, s.target.field), []).append(
                                (id(s.target.target), s.target.target.index, True, set(bound), dict(ranges))
                            )
                            _walk_e(s.target.target.index, bound, ranges)
                            _walk_e(s.value, bound, ranges)
                            return
                _walk_e(s.target, bound, ranges)
                _walk_e(s.value, bound, ranges)
            elif isinstance(s, ForStmt):
                _walk_e(s.start, bound, ranges)
                _walk_e(s.end, bound, ranges)
                nb = set(bound) | {s.var}
                nr = dict(ranges)
                nr.pop(s.var, None)
                sty = self.tc.type_of(s.start)
                lo_info = self._try_loop_inv_bound_c(s.start, bound)
                hi_info = self._try_loop_inv_bound_c(s.end, bound)
                if not s.inclusive and lo_info is not None and hi_info is not None:
                    clo, lo_c, lo_deps = lo_info
                    chi, hi_c, hi_deps = hi_info
                    if not (clo is not None and chi is not None and clo >= chi):
                        nr[s.var] = (clo, chi, lo_c, hi_c, sty if is_int_type(sty) else I64_TY, lo_deps + hi_deps)
                _walk_e(s.body, nb, nr)
            elif isinstance(s, WhileStmt):
                nb, nr = set(bound), dict(ranges)
                for ci in s.cond_inits:
                    _walk_e(ci.init, nb, nr)
                    if ci.is_decl:
                        nb.add(ci.name)
                        nr.pop(ci.name, None)
                _walk_e(s.cond, nb, nr)
                _walk_e(s.body, nb, nr)
            elif isinstance(s, ExprStmt):
                _walk_e(s.expr, bound, ranges)
            elif isinstance(s, ReturnStmt) and s.value is not None:
                _walk_e(s.value, bound, ranges)
            elif isinstance(s, BlockYieldStmt) and s.value is not None:
                _walk_e(s.value, bound, ranges)

        _walk_e(body, set(), outer_ranges)
        return soa_acc, disq_soa

    def _emit_for_stmt(self, stmt: ForStmt) -> None:
        idx_ty = self.tc.type_of(stmt.start)
        eff_idx_ty = idx_ty if is_int_type(idx_ty) else I64_TY
        idx_c_ty = self._c_val_type(eff_idx_ty)
        s_val = self._emit_expr(stmt.start)
        e_val = self._emit_expr(stmt.end)
        start_tmp = self._fresh_tmp("start")
        end_tmp = self._fresh_tmp("end")
        self._emit_line(f"{idx_c_ty} {start_tmp} = {s_val};")
        self._emit_line(f"{idx_c_ty} {end_tmp} = {e_val};")

        const_lo = self._const_int_expr(stmt.start)
        const_hi = self._const_int_expr(stmt.end)

        if stmt.inclusive:
            self._emit_plain_for_loop(stmt, eff_idx_ty, idx_c_ty, start_tmp, end_tmp, dict(self._loop_var_ranges))
            return

        if self._try_emit_soa_simd_for_loop(stmt, const_lo, const_hi, start_tmp, end_tmp):
            return

        next_ranges = dict(self._loop_var_ranges)
        next_ranges[stmt.var] = (const_lo, const_hi, start_tmp, end_tmp, eff_idx_ty, ())

        can_hoist, accesses_by_arr, disqualified, call_used, external_arr_uses, mutated_vars, has_pack_reloc_risk = (
            self._scan_loop_for_hoisting(stmt.body, next_ranges)
        )

        # Filter hoist candidates to outer arrays not already hoisted and not disqualified
        candidates: List[
            Tuple[
                str,
                _VarBinding,
                bool,
                bool,
                List[
                    Tuple[
                        int,
                        Optional[Expr],
                        bool,
                        int,
                        Set[str],
                        Dict[str, Tuple[Optional[int], Optional[int], str, str, Type, Tuple[str, ...]]],
                        Dict[str, Tuple[Expr, Set[str], Dict[str, Tuple[Optional[int], Optional[int], str, str, Type, Tuple[str, ...]]], Dict[str, Any]]],
                    ]
                ],
            ]
        ] = []
        if can_hoist:
            for arr_name, acc_list in sorted(accesses_by_arr.items()):
                if arr_name in disqualified:
                    continue
                vb = self._lookup_var(arr_name)
                if vb is None or not isinstance(vb.ty, (FixedArrayTy, VarArrayTy, SliceTy)):
                    continue
                if self._soa_struct_of(vb.ty) is not None:
                    continue
                if arr_name in self._hoisted_arrays and self._hoisted_arrays[arr_name].var_c_name == vb.c_name:
                    continue
                if isinstance(vb.ty, VarArrayTy):
                    sc_cls = vb.storage.storage_class if vb.storage else StorageClass.LIFO
                    if has_pack_reloc_risk and (vb.is_any_array or sc_cls == StorageClass.PACKED_COMPACT):
                        continue
                needs_write = any(is_w for _, _, is_w, _, _, _, _ in acc_list)
                is_call_used = arr_name in call_used
                candidates.append((arr_name, vb, needs_write, is_call_used, acc_list))

        # Wave 2 (#22): Generalized `soa struct` independent field-pointer hoisting
        soa_plans: List[Dict[str, Any]] = []
        if can_hoist:
            soa_acc_map, soa_disq = self._scan_soa_field_accesses(stmt.body, next_ranges)
            for (arr_name, fld_name), faccs in sorted(soa_acc_map.items()):
                if arr_name in soa_disq:
                    continue
                vb = self._lookup_var(arr_name)
                if vb is None or not isinstance(vb.ty, FixedArrayTy):
                    continue
                soa_sinfo = self._soa_struct_of(vb.ty)
                if soa_sinfo is None or fld_name not in soa_sinfo.field_map:
                    continue
                if (arr_name, fld_name) in self._hoisted_soa_fields and self._hoisted_soa_fields[(arr_name, fld_name)].var_c_name == vb.c_name:
                    continue
                finfo_s = soa_sinfo.field_map[fld_name]
                f_c = self._c_val_type(finfo_s.ty)
                fixed_n = vb.ty.size
                needs_w = any(is_w for _, _, is_w, _, _ in faccs)
                unchecked_ids_s: Set[int] = set()
                dyn_checks_s: List[str] = []
                seen_bs: Set[str] = set()
                all_exact_s = True
                farkas_soa_gs = self._guard_state.copy()
                f_iv_key = f"__loop_{stmt.var}"
                f_vmap = {stmt.var: f_iv_key}
                sa_s = self._extract_affine(stmt.start)
                ea_s = self._extract_affine(stmt.end)
                if sa_s is not None:
                    clo_s = dict(sa_s[0])
                    clo_s[f_iv_key] = clo_s.get(f_iv_key, 0) - 1
                    farkas_soa_gs.add_poly_le(clo_s, -sa_s[1])
                if ea_s is not None:
                    chi_s = {k: -v for k, v in ea_s[0].items()}
                    chi_s[f_iv_key] = chi_s.get(f_iv_key, 0) + 1
                    farkas_soa_gs.add_poly_le(chi_s, ea_s[1] - 1)
                for mn in mutated_vars:
                    mvb = self._lookup_var(mn)
                    if mvb is not None:
                        farkas_soa_gs.invalidate_var(mvb.c_name)
                arr_synth_s = IdentExpr(name=arr_name, span=stmt.span)
                self.tc.expr_types[id(arr_synth_s)] = vb.ty
                try:
                    for nid, idx_e, _, acc_b, acc_r in faccs:
                        if not acc_b and self._farkas_try_bce(
                            arr_synth_s, idx_e, width=1, gs_override=farkas_soa_gs, extra_var_map=f_vmap
                        ):
                            unchecked_ids_s.add(nid)
                            continue
                        b_s = self._analyze_index_bounds(idx_e, acc_r, mutated_vars, acc_b, {})
                        if b_s is None:
                            all_exact_s = False
                            continue
                        ir_c, cmin_s, cmax_s = b_s
                        if cmin_s is not None and cmax_s is not None:
                            if 0 <= cmin_s and cmax_s < fixed_n:
                                unchecked_ids_s.add(nid)
                            else:
                                all_exact_s = False
                            continue
                        if self._is_exact_affine_index(idx_e, acc_r, mutated_vars, acc_b, {}) is None:
                            all_exact_s = False
                        unchecked_ids_s.add(nid)
                        if ir_c not in seen_bs:
                            seen_bs.add(ir_c)
                            dyn_checks_s.append(ir_c)
                finally:
                    self.tc.expr_types.pop(id(arr_synth_s), None)
                soa_plans.append(
                    {
                        "arr_name": arr_name,
                        "fld_name": fld_name,
                        "fm": _mangle_ident(fld_name),
                        "vb": vb,
                        "fixed_n": fixed_n,
                        "elem_ty": finfo_s.ty,
                        "elem_c": f_c,
                        "needs_write": needs_w,
                        "unchecked_ids": unchecked_ids_s,
                        "dyn_bound_checks": dyn_checks_s,
                        "all_bounds_exact": all_exact_s,
                    }
                )

        if not candidates and not soa_plans:
            self._emit_plain_for_loop(stmt, eff_idx_ty, idx_c_ty, start_tmp, end_tmp, next_ranges)
            return

        # Compute bounds checks for each candidate
        cand_plans: List[Dict[str, Any]] = []
        needs_runtime_guard = False

        for arr_name, vb, needs_write, is_call_used, acc_list in candidates:
            is_fixed = isinstance(vb.ty, FixedArrayTy)
            elem_ty = vb.ty.elem
            elem_c = self._c_val_type(elem_ty)
            fixed_n = vb.ty.size if isinstance(vb.ty, FixedArrayTy) else None
            # Wave 2 (#15): Dual-representation TBAA typed views for aligned Slice<T> (0 casts from uint8_t[]!)
            is_dual_slice = (
                isinstance(vb.ty, SliceTy)
                and self._slice_has_typed_field(elem_ty)
                and (not is_call_used)
            )
            is_byte_ptr = vb.is_fixed_array_byte_ptr if is_fixed else (not is_dual_slice)
            slice_param_guaranteed_typed = (
                is_dual_slice
                and vb.fn_param_idx is not None
                and self._cur_fn is not None
                and (self._cur_fn.name, vb.fn_param_idx) in self._guaranteed_typed_slice_params
            )
            needs_align_guard = is_dual_slice and not slice_param_guaranteed_typed
            if needs_align_guard:
                needs_runtime_guard = True

            unchecked_ids: Set[int] = set()
            dyn_bound_checks: List[str] = []  # ZcRtIdxRange expressions
            seen_bounds: Set[str] = set()
            const_min_agg: Optional[int] = None
            const_max_agg: Optional[int] = None
            all_bounds_exact = True

            # Build synthetic loop polyhedral state with `stmt.start <= stmt.var < stmt.end`
            pre_loop_gs = self._guard_state.copy()
            farkas_loop_gs = self._guard_state.copy()
            farkas_iv_key = f"__loop_{stmt.var}"
            farkas_var_map = {stmt.var: farkas_iv_key}
            sa_f = self._extract_affine(stmt.start)
            ea_f = self._extract_affine(stmt.end)
            if sa_f is not None:
                c_lo_f = dict(sa_f[0])
                c_lo_f[farkas_iv_key] = c_lo_f.get(farkas_iv_key, 0) - 1
                farkas_loop_gs.add_poly_le(c_lo_f, -sa_f[1])
            if ea_f is not None:
                c_hi_f = {k: -v for k, v in ea_f[0].items()}
                c_hi_f[farkas_iv_key] = c_hi_f.get(farkas_iv_key, 0) + 1
                farkas_loop_gs.add_poly_le(c_hi_f, ea_f[1] - 1)
            mut_c_set: Set[str] = set()
            for mn in mutated_vars:
                mvb = self._lookup_var(mn)
                if mvb is not None:
                    mut_c_set.add(mvb.c_name)
                    farkas_loop_gs.invalidate_var(mvb.c_name)
            # Sub-induction variable invariant: if a mutated i64 var `v` only increments by 0..1
            # up to `max_inc` times per iteration (e.g. stream compaction / Lomuto partition),
            # preserve `v >= 0` and `v <= v_init + max_inc * (iv - start) + slack` for Farkas BCE.
            if sa_f is not None and all(k not in mut_c_set for k in sa_f[0]):
                for mn in mutated_vars:
                    mvb = self._lookup_var(mn)
                    if mvb is None or mvb.ty != I64_TY or mvb.is_pointer_param:
                        continue
                    sub_info = self._analyze_sub_induction_var(stmt.body, mn)
                    if sub_info is None:
                        continue
                    max_inc, slack = sub_info
                    if self._farkas_try_upper_const(({mvb.c_name: -1}, 0), 0, gs=pre_loop_gs):
                        farkas_loop_gs.add_poly_le({mvb.c_name: -1}, 0)
                    for p_coeffs, p_rhs in pre_loop_gs.poly_constraints:
                        if p_coeffs.get(mvb.c_name) == 1 and all(
                            (u == mvb.c_name or u not in mut_c_set) for u in p_coeffs
                        ):
                            new_c = dict(p_coeffs)
                            new_c[farkas_iv_key] = new_c.get(farkas_iv_key, 0) - max_inc
                            for sk, sv in sa_f[0].items():
                                new_c[sk] = new_c.get(sk, 0) + max_inc * sv
                            farkas_loop_gs.add_poly_le(new_c, p_rhs - max_inc * sa_f[1] + slack)
            arr_ident_synth = IdentExpr(name=arr_name, span=stmt.span)
            self.tc.expr_types[id(arr_ident_synth)] = vb.ty
            def _expand_lets_for_farkas(
                e: Expr,
                lets_map: Dict[str, Tuple[Expr, Set[str], Dict[str, Any], Dict[str, Any]]],
                bound_set: Set[str],
                _d: int = 0,
            ) -> Optional[Expr]:
                if _d > 8:
                    return None
                if isinstance(e, IdentExpr):
                    if e.name in lets_map:
                        le, lb, _lr, ll = lets_map[e.name]
                        return _expand_lets_for_farkas(le, ll, lb, _d + 1)
                    if e.name in bound_set and e.name != stmt.var:
                        return None
                    return e
                if isinstance(e, LitExpr):
                    return e
                if isinstance(e, CastExpr):
                    sub = _expand_lets_for_farkas(e.expr, lets_map, bound_set, _d + 1)
                    if sub is None:
                        return None
                    if sub is e.expr:
                        return e
                    ce = CastExpr(expr=sub, target_type=e.target_type, span=e.span)
                    self.tc.expr_types[id(ce)] = self.tc.type_of(e)
                    return ce
                if isinstance(e, UnaryExpr):
                    sub = _expand_lets_for_farkas(e.operand, lets_map, bound_set, _d + 1)
                    if sub is None:
                        return None
                    if sub is e.operand:
                        return e
                    ue = UnaryExpr(op=e.op, operand=sub, span=e.span)
                    self.tc.expr_types[id(ue)] = self.tc.type_of(e)
                    return ue
                if isinstance(e, BinExpr):
                    l2 = _expand_lets_for_farkas(e.left, lets_map, bound_set, _d + 1)
                    r2 = _expand_lets_for_farkas(e.right, lets_map, bound_set, _d + 1)
                    if l2 is None or r2 is None:
                        return None
                    if l2 is e.left and r2 is e.right:
                        return e
                    be = BinExpr(op=e.op, left=l2, right=r2, span=e.span)
                    self.tc.expr_types[id(be)] = self.tc.type_of(e)
                    return be
                return e if not bound_set else None

            try:
                for node_id, idx_expr, _, width, acc_bound, acc_ranges, acc_lets in acc_list:
                    if idx_expr is None or width <= 0:
                        continue
                    farkas_idx = (
                        idx_expr
                        if not acc_bound
                        else _expand_lets_for_farkas(idx_expr, acc_lets, acc_bound)
                    )
                    if farkas_idx is not None and self._farkas_try_bce(
                        arr_ident_synth,
                        farkas_idx,
                        width=width,
                        gs_override=farkas_loop_gs,
                        extra_var_map=farkas_var_map,
                    ):
                        unchecked_ids.add(node_id)
                        continue
                    b = self._analyze_index_bounds(idx_expr, acc_ranges, mutated_vars, acc_bound, acc_lets)
                    if b is None:
                        continue
                    irange_c, cmin, cmax = b
                    span_extra = width - 1
                    if cmin is not None and cmax is not None:
                        cmax_w = cmax + span_extra
                        if not self._fits_int_type(cmax_w, I64_TY):
                            continue
                        if fixed_n is not None:
                            if 0 <= cmin and cmax_w < fixed_n:
                                unchecked_ids.add(node_id)
                                continue
                            # Statically out-of-bounds: do NOT mark unchecked so runtime traps cleanly!
                            all_bounds_exact = False
                            continue
                        if cmin < 0:
                            all_bounds_exact = False
                            continue
                        if self._is_exact_affine_index(idx_expr, acc_ranges, mutated_vars, acc_bound, acc_lets) is None:
                            all_bounds_exact = False
                        unchecked_ids.add(node_id)
                        const_min_agg = cmin if const_min_agg is None else min(const_min_agg, cmin)
                        const_max_agg = cmax_w if const_max_agg is None else max(const_max_agg, cmax_w)
                        continue
                    if self._is_exact_affine_index(idx_expr, acc_ranges, mutated_vars, acc_bound, acc_lets) is None:
                        all_bounds_exact = False
                    if span_extra > 0:
                        irange_c = f"zc_rt_irange_add({irange_c}, zc_rt_irange_span(INT64_C(0), INT64_C({span_extra})))"
                    unchecked_ids.add(node_id)
                    if irange_c not in seen_bounds:
                        seen_bounds.add(irange_c)
                        dyn_bound_checks.append(irange_c)
            finally:
                self.tc.expr_types.pop(id(arr_ident_synth), None)

            if const_min_agg is not None and const_max_agg is not None:
                dyn_bound_checks.append(
                    f"zc_rt_irange_span(INT64_C({const_min_agg}), INT64_C({const_max_agg}))"
                )

            if not is_fixed and vb.unboxed_view_mode is None and not isinstance(vb.ty, SliceTy):
                needs_runtime_guard = True
            if dyn_bound_checks:
                needs_runtime_guard = True

            cand_plans.append(
                {
                    "arr_name": arr_name,
                    "vb": vb,
                    "is_fixed": is_fixed,
                    "is_byte_ptr": is_byte_ptr,
                    "is_dual_slice": is_dual_slice,
                    "needs_align_guard": needs_align_guard,
                    "fixed_n": fixed_n,
                    "elem_ty": elem_ty,
                    "elem_c": elem_c,
                    "needs_write": needs_write,
                    "is_call_used": is_call_used,
                    "unchecked_ids": unchecked_ids,
                    "dyn_bound_checks": dyn_bound_checks,
                    "all_bounds_exact": all_bounds_exact,
                }
            )

        # Check if disjointness guard is needed for `restrict` soundness.
        def _vbs_statically_disjoint(vb1: _VarBinding, vb2: _VarBinding) -> bool:
            if vb1.c_name == vb2.c_name:
                return False
            # A local FixedArrayTy is statically disjoint from other FixedArrays, VarArrays,
            # and function parameters (including SliceTy params created before this function),
            # but NOT from local SliceTy/MutSliceTy bindings that may borrow from it!
            is_local_fa1 = isinstance(vb1.ty, FixedArrayTy) and not vb1.is_fixed_array_ptr
            is_local_fa2 = isinstance(vb2.ty, FixedArrayTy) and not vb2.is_fixed_array_ptr
            if is_local_fa1:
                if not isinstance(vb2.ty, SliceTy) or vb2.fn_param_idx is not None:
                    return True
            if is_local_fa2:
                if not isinstance(vb1.ty, SliceTy) or vb1.fn_param_idx is not None:
                    return True
            p1, p2 = vb1.fn_param_idx, vb2.fn_param_idx
            if self._cur_fn is not None and p1 is not None and p2 is not None and p1 != p2:
                pa, pb = (p1, p2) if p1 < p2 else (p2, p1)
                if (self._cur_fn.name, pa, pb) in self._fn_param_disjoint:
                    return True
            if self._farkas_check_disjoint_slices(vb1.c_name, vb2.c_name):
                return True
            return False

        # An array can safely carry `restrict` on its hoisted loop pointer iff:
        # 1) it is not itself passed into a call inside the loop (`is_call_used`), AND
        # 2) it is statically proven disjoint from every array passed to any call inside the loop
        #    whenever either this array or that call-used array is written.
        for plan in cand_plans:
            allow_r = not plan["is_call_used"]
            if allow_r:
                for ext_name, ext_mut in external_arr_uses.items():
                    if not plan["needs_write"] and not ext_mut:
                        continue
                    ext_vb = self._lookup_var(ext_name)
                    if ext_vb is None or not _vbs_statically_disjoint(plan["vb"], ext_vb):
                        allow_r = False
                        break
            plan["allow_restrict"] = allow_r

        disjoint_pairs: List[Tuple[int, int]] = []
        for i in range(len(cand_plans)):
            pi = cand_plans[i]
            if not pi["needs_write"]:
                continue
            for j in range(len(cand_plans)):
                if i == j:
                    continue
                pj = cand_plans[j]
                if not pi["allow_restrict"] and not pj["allow_restrict"]:
                    continue
                if _vbs_statically_disjoint(pi["vb"], pj["vb"]):
                    continue
                if i < j or not pj["needs_write"]:
                    disjoint_pairs.append((i, j))
        if disjoint_pairs:
            needs_runtime_guard = True
        for sp in soa_plans:
            if sp["dyn_bound_checks"]:
                needs_runtime_guard = True
            # Distinct fields of the same `soa struct` never alias; across distinct `soa struct`
            # variables, require static disjointness when either writes the same field.
            soa_allow_r = True
            for sp2 in soa_plans:
                if sp is sp2:
                    continue
                if sp["vb"].c_name == sp2["vb"].c_name:
                    continue  # Distinct struct fields are guaranteed disjoint
                if sp["fld_name"] == sp2["fld_name"] and (sp["needs_write"] or sp2["needs_write"]):
                    if not _vbs_statically_disjoint(sp["vb"], sp2["vb"]):
                        soa_allow_r = False
                        break
            sp["allow_restrict"] = soa_allow_r

        # Exact unconditional bounds-only guard (ZERO loop duplication at ANY nesting depth! #16)
        has_any_align_guard = any(p["needs_align_guard"] for p in cand_plans)
        can_trap_elide_else = (
            not disjoint_pairs
            and not has_any_align_guard
            and all(p["all_bounds_exact"] for p in cand_plans)
            and all(sp["all_bounds_exact"] for sp in soa_plans)
            and all(
                p["is_fixed"]
                or p["vb"].unboxed_view_mode is not None
                or isinstance(p["vb"].ty, SliceTy)
                or (
                    not p["vb"].is_any_array
                    and (p["vb"].storage is None or p["vb"].storage.storage_class != StorageClass.RING)
                )
                for p in cand_plans
            )
            and self._body_is_unconditional_straight_line(stmt.body)
        )

        # Avoid exponential code duplication only on deeply nested dynamic if/else splits (#16: lifted from >= 1 to >= 2, and never blocks trap-elided or static hoists!)
        if needs_runtime_guard and not can_trap_elide_else and self._dynamic_hoist_depth >= 2:
            self._emit_plain_for_loop(stmt, eff_idx_ty, idx_c_ty, start_tmp, end_tmp, next_ranges)
            return

        def _emit_hoist_soa_ptrs() -> None:
            for sp in soa_plans:
                vb_s = sp["vb"]
                sep = "->" if vb_s.is_fixed_array_ptr else "."
                ptr_tmp_s = self._fresh_tmp(f"hps_{sp['fld_name']}")
                restr_s = "ZC_RESTRICT " if sp["allow_restrict"] else ""
                if sp["needs_write"]:
                    self._emit_line(f"{sp['elem_c']} * {restr_s}{ptr_tmp_s} = {vb_s.c_name}{sep}{sp['fm']};")
                else:
                    self._emit_line(f"const {sp['elem_c']} * {restr_s}{ptr_tmp_s} = {vb_s.c_name}{sep}{sp['fm']};")
                self._hoisted_soa_fields[(sp["arr_name"], sp["fld_name"])] = _HoistedArrayInfo(
                    zc_name=sp["arr_name"],
                    var_c_name=vb_s.c_name,
                    elem_ty=sp["elem_ty"],
                    elem_c=sp["elem_c"],
                    ptr_c=ptr_tmp_s,
                    len_c=f"{sp['fixed_n']}u",
                    is_fixed_array=True,
                    is_writable=sp["needs_write"],
                    unchecked_node_ids=sp["unchecked_ids"],
                    is_byte_ptr=False,
                )

        # Fast path when 100% statically proven (ZERO branching, ZERO else fallback!)
        if not needs_runtime_guard:
            self._emit_line("{")
            self._indent += 1
            saved_hoisted = dict(self._hoisted_arrays)
            saved_soa_hoisted = dict(self._hoisted_soa_fields)
            for plan in cand_plans:
                vb = plan["vb"]
                elem_c = plan["elem_c"]
                restr = "ZC_RESTRICT " if plan["allow_restrict"] else ""
                already_restr_param = (
                    vb.fn_param_idx is not None
                    and self._cur_fn is not None
                    and self._param_is_all_disjoint(self._cur_fn.name, vb.fn_param_idx)
                )
                if plan["is_fixed"]:
                    src_ptr = vb.c_name if vb.is_fixed_array_ptr else f"{vb.c_name}.data"
                    len_c = f"{plan['fixed_n']}u"
                    if already_restr_param and vb.is_fixed_array_ptr:
                        ptr_tmp = vb.c_name
                    else:
                        ptr_tmp = self._fresh_tmp("hp")
                        ptr_base_c = "uint8_t" if plan["is_byte_ptr"] else elem_c
                        if plan["needs_write"]:
                            self._emit_line(f"{ptr_base_c} * {restr}{ptr_tmp} = {src_ptr};")
                        else:
                            self._emit_line(f"const {ptr_base_c} * {restr}{ptr_tmp} = {src_ptr};")
                elif plan["is_dual_slice"] and not plan["is_byte_ptr"]:
                    fh_static = self._get_fn_hoisted_slice(vb.c_name)
                    if fh_static is not None:
                        ptr_tmp = fh_static[0]
                        len_c = fh_static[1]
                    else:
                        len_c = f"{vb.c_name}.len"
                        ptr_tmp = self._fresh_tmp("hp")
                        loc_restr = "ZC_RESTRICT " if (already_restr_param or restr) else ""
                        if plan["needs_write"]:
                            self._emit_line(f"{elem_c} * {loc_restr}{ptr_tmp} = {vb.c_name}.typed;")
                        else:
                            self._emit_line(f"const {elem_c} * {loc_restr}{ptr_tmp} = {vb.c_name}.typed;")
                else:
                    # Unboxed view / byte slice — hoist into local ZC_RESTRICT pointer (0 raw casts from uint8_t[]!)
                    len_c = f"{vb.c_name}.len"
                    ptr_tmp = self._fresh_tmp("hp")
                    loc_restr = "ZC_RESTRICT " if (already_restr_param or restr) else ""
                    if plan["needs_write"]:
                        self._emit_line(f"uint8_t * {loc_restr}{ptr_tmp} = {vb.c_name}.data;")
                    else:
                        self._emit_line(f"const uint8_t * {loc_restr}{ptr_tmp} = {vb.c_name}.data;")
                self._hoisted_arrays[plan["arr_name"]] = _HoistedArrayInfo(
                    zc_name=plan["arr_name"],
                    var_c_name=vb.c_name,
                    elem_ty=plan["elem_ty"],
                    elem_c=elem_c,
                    ptr_c=ptr_tmp,
                    len_c=len_c,
                    is_fixed_array=plan["is_fixed"],
                    is_writable=plan["needs_write"],
                    unchecked_node_ids=plan["unchecked_ids"],
                    is_byte_ptr=plan["is_byte_ptr"],
                )
            _emit_hoist_soa_ptrs()
            self._emit_plain_for_loop(stmt, eff_idx_ty, idx_c_ty, start_tmp, end_tmp, next_ranges)
            self._hoisted_arrays = saved_hoisted
            self._hoisted_soa_fields = saved_soa_hoisted
            self._indent -= 1
            self._emit_line("}")
            return

        # Dynamic hoist guard with safe fallback branch
        self._emit_line(f"if ({start_tmp} < {end_tmp}) {{")
        self._indent += 1
        fast_conds: List[str] = []

        for plan in cand_plans:
            vb = plan["vb"]
            if plan["is_fixed"]:
                plan["raw_ptr_c"] = vb.c_name if vb.is_fixed_array_ptr else f"{vb.c_name}.data"
                plan["len_c"] = f"{plan['fixed_n']}u"
            elif vb.unboxed_view_mode is not None or isinstance(vb.ty, SliceTy):
                plan["raw_ptr_c"] = f"{vb.c_name}.data"
                fh = self._get_fn_hoisted_slice(vb.c_name)
                plan["len_c"] = fh[1] if fh is not None else f"{vb.c_name}.len"
            else:
                vtmp = self._fresh_tmp("hv")
                arr_ptr = self._var_ptr_expr(vb)
                mode_suf = "rw" if plan["needs_write"] else "ro"
                view_c_ty = "ZcRtContigView" if plan["needs_write"] else "ZcRtConstContigView"
                if vb.is_any_array:
                    self._emit_line(f"{view_c_ty} {vtmp} = zc_rt_any_view_{mode_suf}({arr_ptr});")
                else:
                    sc_cls = vb.storage.storage_class if vb.storage else StorageClass.LIFO
                    fn_map = {
                        StorageClass.LIFO: f"zc_rt_lifo_view_{mode_suf}",
                        StorageClass.BIPOLAR: f"zc_rt_bip_view_{mode_suf}",
                        StorageClass.BIPOLAR_LANE: f"zc_rt_mb_view_{mode_suf}",
                        StorageClass.RING: f"zc_rt_ring_view_{mode_suf}",
                        StorageClass.PACKED_COMPACT: f"zc_rt_pack_view_{mode_suf}",
                        StorageClass.VM_LANE: f"zc_rt_vm_view_{mode_suf}",
                    }
                    self._emit_line(f"{view_c_ty} {vtmp} = {fn_map[sc_cls]}({arr_ptr});")
                plan["raw_ptr_c"] = f"{vtmp}.data"
                plan["len_c"] = f"{vtmp}.len"
                fast_conds.append(f"{vtmp}.valid")

            if plan["needs_align_guard"]:
                fh_ag = self._get_fn_hoisted_slice(vb.c_name)
                if fh_ag is not None:
                    fast_conds.append(f"({fh_ag[0]} != NULL)")
                else:
                    fast_conds.append(f"({vb.c_name}.typed != NULL)")

            for irange_c in plan["dyn_bound_checks"]:
                fast_conds.append(
                    f"zc_rt_irange_in_bounds({irange_c}, (uint64_t){plan['len_c']})"
                )

        for sp in soa_plans:
            for irange_c in sp["dyn_bound_checks"]:
                fast_conds.append(
                    f"zc_rt_irange_in_bounds({irange_c}, (uint64_t){sp['fixed_n']}u)"
                )

        for i, j in disjoint_pairs:
            pi = cand_plans[i]
            pj = cand_plans[j]
            fast_conds.append(
                f"zc_rt_disjoint_ranges({pi['raw_ptr_c']}, (size_t){pi['len_c']} * sizeof({pi['elem_c']}), "
                f"{pj['raw_ptr_c']}, (size_t){pj['len_c']} * sizeof({pj['elem_c']}))"
            )

        cond_expr = " && ".join(fast_conds) if fast_conds else "true"

        if can_trap_elide_else:
            self._emit_line(
                f"if (ZC_RT_UNLIKELY(!({_strip_outer_parens(cond_expr)}))) {{ "
                "zc_rt_trap(\"hoisted loop bounds OOB\", 0u, 0u); }"
            )
            saved_hoisted = dict(self._hoisted_arrays)
            saved_soa_hoisted = dict(self._hoisted_soa_fields)
            for plan in cand_plans:
                elem_c = plan["elem_c"]
                fh_f = self._get_fn_hoisted_slice(plan["vb"].c_name) if plan["is_dual_slice"] else None
                if fh_f is not None and not plan["is_byte_ptr"]:
                    ptr_tmp = fh_f[0]
                else:
                    ptr_tmp = self._fresh_tmp("hp")
                    restr = "ZC_RESTRICT " if plan["allow_restrict"] else ""
                    ptr_base_c = "uint8_t" if plan["is_byte_ptr"] else elem_c
                    src_p_c = f"{plan['vb'].c_name}.typed" if plan["is_dual_slice"] else plan["raw_ptr_c"]
                    if plan["needs_write"]:
                        self._emit_line(f"{ptr_base_c} * {restr}{ptr_tmp} = {src_p_c};")
                    else:
                        self._emit_line(f"const {ptr_base_c} * {restr}{ptr_tmp} = {src_p_c};")
                self._hoisted_arrays[plan["arr_name"]] = _HoistedArrayInfo(
                    zc_name=plan["arr_name"],
                    var_c_name=plan["vb"].c_name,
                    elem_ty=plan["elem_ty"],
                    elem_c=elem_c,
                    ptr_c=ptr_tmp,
                    len_c=plan["len_c"],
                    is_fixed_array=plan["is_fixed"],
                    is_writable=plan["needs_write"],
                    unchecked_node_ids=plan["unchecked_ids"],
                    is_byte_ptr=plan["is_byte_ptr"],
                )
            _emit_hoist_soa_ptrs()
            self._emit_plain_for_loop(stmt, eff_idx_ty, idx_c_ty, start_tmp, end_tmp, next_ranges)
            self._hoisted_arrays = saved_hoisted
            self._hoisted_soa_fields = saved_soa_hoisted
            self._indent -= 1
            self._emit_line("}")
            return

        self._emit_line(f"if (ZC_RT_LIKELY({_strip_outer_parens(cond_expr)})) {{")
        self._indent += 1
        saved_hoisted = dict(self._hoisted_arrays)
        saved_soa_hoisted = dict(self._hoisted_soa_fields)
        for plan in cand_plans:
            elem_c = plan["elem_c"]
            fh_f2 = self._get_fn_hoisted_slice(plan["vb"].c_name) if plan["is_dual_slice"] else None
            if fh_f2 is not None and not plan["is_byte_ptr"]:
                ptr_tmp = fh_f2[0]
            else:
                ptr_tmp = self._fresh_tmp("hp")
                restr = "ZC_RESTRICT " if plan["allow_restrict"] else ""
                ptr_base_c = "uint8_t" if plan["is_byte_ptr"] else elem_c
                src_p_c = f"{plan['vb'].c_name}.typed" if plan["is_dual_slice"] else plan["raw_ptr_c"]
                if plan["needs_write"]:
                    self._emit_line(f"{ptr_base_c} * {restr}{ptr_tmp} = {src_p_c};")
                else:
                    self._emit_line(f"const {ptr_base_c} * {restr}{ptr_tmp} = {src_p_c};")
            self._hoisted_arrays[plan["arr_name"]] = _HoistedArrayInfo(
                zc_name=plan["arr_name"],
                var_c_name=plan["vb"].c_name,
                elem_ty=plan["elem_ty"],
                elem_c=elem_c,
                ptr_c=ptr_tmp,
                len_c=plan["len_c"],
                is_fixed_array=plan["is_fixed"],
                is_writable=plan["needs_write"],
                unchecked_node_ids=plan["unchecked_ids"],
                is_byte_ptr=plan["is_byte_ptr"],
            )
        _emit_hoist_soa_ptrs()

        pre_hoist_gs = self._guard_state.copy()
        self._dynamic_hoist_depth += 1
        self._emit_plain_for_loop(stmt, eff_idx_ty, idx_c_ty, start_tmp, end_tmp, next_ranges)
        self._dynamic_hoist_depth -= 1
        self._hoisted_arrays = saved_hoisted
        self._hoisted_soa_fields = saved_soa_hoisted
        self._indent -= 1
        self._emit_line("} else {")
        self._indent += 1
        self._guard_state = pre_hoist_gs
        # In the fallback branch, statically proven fixed-array bounds (no dyn_bound_checks)
        # remain 100% sound without `restrict`, avoiding bloated OOB-check fallback code!
        fallback_hoisted = dict(saved_hoisted)
        for plan in cand_plans:
            if plan["is_fixed"] and not plan["dyn_bound_checks"] and plan["unchecked_ids"]:
                fallback_hoisted[plan["arr_name"]] = _HoistedArrayInfo(
                    zc_name=plan["arr_name"],
                    var_c_name=plan["vb"].c_name,
                    elem_ty=plan["elem_ty"],
                    elem_c=plan["elem_c"],
                    ptr_c=plan["raw_ptr_c"],
                    len_c=plan["len_c"],
                    is_fixed_array=True,
                    is_writable=plan["needs_write"],
                    unchecked_node_ids=plan["unchecked_ids"],
                    is_byte_ptr=plan["is_byte_ptr"],
                )
        self._hoisted_arrays = fallback_hoisted
        self._hoisted_soa_fields = saved_soa_hoisted
        self._dynamic_hoist_depth += 1
        self._emit_plain_for_loop(stmt, eff_idx_ty, idx_c_ty, start_tmp, end_tmp, next_ranges)
        self._dynamic_hoist_depth -= 1
        self._hoisted_arrays = saved_hoisted
        self._hoisted_soa_fields = saved_soa_hoisted
        self._indent -= 1
        self._emit_line("}")
        self._indent -= 1
        self._emit_line("}")

    def _emit_plain_for_loop(
        self,
        stmt: ForStmt,
        idx_ty: Type,
        idx_c_ty: str,
        start_tmp: str,
        end_tmp: str,
        next_ranges: Dict[str, Tuple[Optional[int], Optional[int], str, str, Type, Tuple[str, ...]]],
    ) -> None:
        mut_names, inc_steps = self._collect_mutated_in_block(stmt.body)
        pre_for_gs = self._guard_state.copy()
        pre_for_bounded: Dict[str, Tuple[int, Optional[int]]] = {}
        pre_for_nonneg_signed: Dict[str, Tuple[_VarBinding, int]] = {}
        for nm in mut_names:
            vb_p = self._lookup_var(nm)
            if vb_p is None:
                continue
            g_p = self._guard_state.var_bounds.get(vb_p.c_name)
            if vb_p.ty in (I64_TY, U64_TY):
                if g_p is not None and g_p[0] >= 0 and g_p[1] is not None and g_p[1] <= 0xFFFFFFFF + 1000000:
                    pre_for_bounded[vb_p.c_name] = g_p
            if (
                vb_p.ty in (I32_TY, I64_TY)
                and not vb_p.is_pointer_param
                and (
                    (g_p is not None and g_p[0] >= 0)
                    or vb_p.c_name in self._guard_state.nonneg_invariants
                )
            ):
                pre_for_nonneg_signed[nm] = (vb_p, 64 if vb_p.ty == I64_TY else 32)

        mut_c_names: Set[str] = set()
        for nm in mut_names:
            vb_m = self._lookup_var(nm)
            if vb_m is not None:
                mut_c_names.add(vb_m.c_name)
                self._record_var_mutation(vb_m.c_name)

        preserve_for_bounded: Set[str] = set()
        for nm in mut_names:
            vb_p = self._lookup_var(nm)
            if vb_p is None or vb_p.c_name not in pre_for_bounded:
                continue
            steps = inc_steps.get(nm, [])
            if steps and all(k is not None and 0 <= k <= 1000000 for k in steps):
                if self._var_all_mutations_guarded_monotone(stmt.body, nm, vb_p.c_name):
                    preserve_for_bounded.add(vb_p.c_name)

        preserve_for_inductive_nonneg: Set[str] = set()
        for nm, (vb_s, w_s) in pre_for_nonneg_signed.items():
            if nm == stmt.var:
                continue
            if self._var_preserves_nonneg_in_loop(stmt.body, nm, pre_for_gs, mut_names, w_s):
                preserve_for_inductive_nonneg.add(vb_s.c_name)

        saved_ranges = self._loop_var_ranges
        saved_gs = self._guard_state
        self._loop_var_ranges = next_ranges
        self._guard_state = saved_gs.copy()
        for cn in preserve_for_bounded:
            self._guard_state.refine_bound(cn, 0, 0xFFFFFFFF + 1000000)
        for cn in preserve_for_inductive_nonneg:
            self._guard_state.nonneg_invariants.add(cn)
        self._push_scope()
        c_var = self._fresh_c_var(stmt.var)
        eff_var_ty = idx_ty if is_int_type(idx_ty) else I64_TY
        self._bind_var(
            _VarBinding(
                zc_name=stmt.var,
                c_name=c_var,
                ty=eff_var_ty,
                mult=Mult.MANY,
                storage=None,
            )
        )
        const_lo = self._const_int_expr(stmt.start)
        const_hi = self._const_int_expr(stmt.end)
        if const_lo is not None or const_hi is not None:
            self._guard_state.refine_bound(
                c_var,
                const_lo,
                (const_hi if stmt.inclusive else const_hi - 1) if const_hi is not None else None,
            )
        # Brique 9: Add exact affine loop bounds `start <= c_var <= end - 1` (or `<= end` if inclusive)
        s_aff = self._extract_affine(stmt.start)
        e_aff = self._extract_affine(stmt.end)
        if s_aff is not None:
            c_lo = dict(s_aff[0])
            c_lo[c_var] = c_lo.get(c_var, 0) - 1
            self._guard_state.add_poly_le(c_lo, -s_aff[1])
        if e_aff is not None:
            c_hi = {k: -v for k, v in e_aff[0].items()}
            c_hi[c_var] = c_hi.get(c_var, 0) + 1
            self._guard_state.add_poly_le(c_hi, e_aff[1] if stmt.inclusive else (e_aff[1] - 1))
        end_len = self._match_arr_len_minus_k(stmt.end)
        if end_len is not None:
            arr_c, k = end_len
            if arr_c not in mut_c_names:
                margin = k if stmt.inclusive else (k + 1)
                if margin > 0:
                    self._guard_state.add_margin(c_var, arr_c, margin)
        elif not stmt.inclusive:
            end_core = self._strip_widening_casts(stmt.end)
            if isinstance(end_core, IdentExpr):
                evb = self._lookup_var(end_core.name)
                if evb is not None:
                    for (le_v, arr_c) in list(self._guard_state.var_le_len):
                        if le_v == evb.c_name and arr_c not in mut_c_names:
                            self._guard_state.add_margin(c_var, arr_c, 1)

        frame = _LoopFrame(
            label=stmt.label,
            cleanup_depth=len(self._cleanup_stack),
            brk_label=self._fresh_tmp("lbrk"),
            cont_label=self._fresh_tmp("lcont"),
        )
        if stmt.inclusive:
            done_var = self._fresh_tmp("idone")
            self._emit_line(f"if ({start_tmp} <= {end_tmp}) {{")
            self._indent += 1
            self._emit_line(f"bool {done_var} = false;")
            self._emit_line(
                f"for ({idx_c_ty} {c_var} = {start_tmp}; !{done_var}; "
                f"({c_var} == {end_tmp}) ? (void)({done_var} = true) : (void)(++{c_var})) {{"
            )
            self._indent += 1
            self._loop_frames.append(frame)
            try:
                self._emit_block_expr(stmt.body, expect_unit=True)
            finally:
                self._loop_frames.pop()
            if frame.cont_used:
                self._emit_line(f"{frame.cont_label}: ;")
            self._indent -= 1
            self._emit_line("}")
            self._indent -= 1
            self._emit_line("}")
        else:
            if not self._try_emit_pairwise_i64_reduction(
                stmt, eff_var_ty, idx_c_ty, c_var, start_tmp, end_tmp
            ):
                self._emit_line(f"for ({idx_c_ty} {c_var} = {start_tmp}; {c_var} < {end_tmp}; ++{c_var}) {{")
                self._indent += 1
                self._loop_frames.append(frame)
                try:
                    self._emit_block_expr(stmt.body, expect_unit=True)
                finally:
                    self._loop_frames.pop()
                if frame.cont_used:
                    self._emit_line(f"{frame.cont_label}: ;")
                self._indent -= 1
                self._emit_line("}")
        if frame.brk_used:
            self._emit_line(f"{frame.brk_label}: ;")
        self._pop_scope(emit_cleanup=True)
        self._loop_var_ranges = saved_ranges
        self._guard_state = saved_gs

    def _try_emit_pairwise_i64_reduction(
        self,
        stmt: ForStmt,
        eff_var_ty: Type,
        idx_c_ty: str,
        c_var: str,
        start_tmp: str,
        end_tmp: str,
    ) -> bool:
        """Unroll hoisted 64-bit integer multiply-accumulate reductions 4x with pairwise accumulators.

        ARMv8 NEON and x86-64 AVX2 lack 64-bit integer vector multiply (`vpmullq`), so C compilers
        emit a single-accumulator scalar `madd`/`imul+add` chain bottlenecked by loop-carried
        dependency / single-pipe `madd` throughput. Pairwise 4x unrolling (`(t0+t1)` + `(t2+t3)`)
        with `uint64_t` modulo-2^64 accumulators exposes 2-wide multiply ILP with zero UB.
        """
        if stmt.inclusive or eff_var_ty not in (I64_TY, U64_TY):
            return False
        if stmt.body.tail_expr is not None or len(stmt.body.stmts) != 1:
            return False
        asgn = stmt.body.stmts[0]
        if not isinstance(asgn, AssignStmt) or not isinstance(asgn.target, IdentExpr):
            return False
        acc_name = asgn.target.name
        if acc_name == stmt.var:
            return False
        acc_vb = self._lookup_var(acc_name)
        if (
            acc_vb is None
            or acc_vb.ty not in (I64_TY, U64_TY)
            or acc_vb.is_pointer_param
            or acc_vb.is_fixed_array_ptr
            or acc_vb.is_chan_scalar
            or acc_vb.is_chan_mpsc
        ):
            return False

        is_sub = False
        rhs: Optional[Expr] = None
        if asgn.op == "+":
            rhs = asgn.value
        elif asgn.op == "-":
            rhs = asgn.value
            is_sub = True
        elif asgn.op is None and isinstance(asgn.value, BinExpr) and asgn.value.op in ("+", "-"):
            if isinstance(asgn.value.left, IdentExpr) and asgn.value.left.name == acc_name:
                rhs = asgn.value.right
                is_sub = asgn.value.op == "-"
            elif (
                asgn.value.op == "+"
                and isinstance(asgn.value.right, IdentExpr)
                and asgn.value.right.name == acc_name
            ):
                rhs = asgn.value.left
        if rhs is None:
            return False
        if self.tc.type_of(rhs) != acc_vb.ty:
            return False

        has_hoisted_idx = False
        has_i64_mul = False
        uses_iv = False

        def _check_pure_rhs(e: Expr) -> bool:
            nonlocal has_hoisted_idx, has_i64_mul, uses_iv
            if isinstance(e, LitExpr):
                return True
            if isinstance(e, IdentExpr):
                if e.name == acc_name:
                    return False
                if e.name == stmt.var:
                    uses_iv = True
                return True
            if isinstance(e, IndexExpr):
                if not isinstance(e.target, IdentExpr):
                    return False
                h = self._hoisted_arrays.get(e.target.name)
                if h is None or h.is_byte_ptr or id(e) not in h.unchecked_node_ids:
                    return False
                vb_t = self._lookup_var(e.target.name)
                if vb_t is None or vb_t.c_name != h.var_c_name:
                    return False
                has_hoisted_idx = True
                return _check_pure_rhs(e.index)
            if isinstance(e, UnaryExpr):
                return e.op in ("-", "+", "~") and _check_pure_rhs(e.operand)
            if isinstance(e, BinExpr):
                if e.op not in ("+", "-", "*", "&", "|", "^"):
                    return False
                if e.op == "*" and self.tc.type_of(e) in (I64_TY, U64_TY):
                    has_i64_mul = True
                return _check_pure_rhs(e.left) and _check_pure_rhs(e.right)
            if isinstance(e, CastExpr):
                return (
                    is_int_type(self.tc.type_of(e))
                    and is_int_type(self.tc.type_of(e.expr))
                    and _check_pure_rhs(e.expr)
                )
            return False

        if not _check_pure_rhs(rhs) or not (has_hoisted_idx and has_i64_mul and uses_iv):
            return False

        iv_vb = self._lookup_var(stmt.var)
        if iv_vb is None or iv_vb.c_name != c_var:
            return False

        lit_macro = "INT64_C" if eff_var_ty == I64_TY else "UINT64_C"
        rn_tmp = self._fresh_tmp("rn")
        end4_tmp = self._fresh_tmp("end4")
        ra0_tmp = self._fresh_tmp("ra0")
        ra1_tmp = self._fresh_tmp("ra1")
        rt_tmps = [self._fresh_tmp(f"rt{k}") for k in range(4)]

        self._emit_line(f"{idx_c_ty} {c_var} = {start_tmp};")
        self._emit_line(f"if ({start_tmp} < {end_tmp}) {{")
        self._indent += 1
        self._emit_line(f"uint64_t {rn_tmp} = (uint64_t){end_tmp} - (uint64_t){start_tmp};")
        self._emit_line(f"if ({rn_tmp} >= UINT64_C(4)) {{")
        self._indent += 1
        self._emit_line(
            f"{idx_c_ty} {end4_tmp} = ({idx_c_ty})((uint64_t){start_tmp} + ({rn_tmp} & ~UINT64_C(3)));"
        )
        self._emit_line(f"uint64_t {ra0_tmp} = UINT64_C(0);")
        self._emit_line(f"uint64_t {ra1_tmp} = UINT64_C(0);")
        self._emit_line(f"for (; {c_var} < {end4_tmp}; {c_var} += {lit_macro}(4)) {{")
        self._indent += 1
        try:
            for k in range(4):
                iv_vb.c_name = c_var if k == 0 else f"({c_var} + {lit_macro}({k}))"
                ek = self._emit_expr(rhs)
                self._emit_line(f"uint64_t {rt_tmps[k]} = (uint64_t)({ek});")
        finally:
            iv_vb.c_name = c_var
        self._emit_line(f"{ra0_tmp} += ({rt_tmps[0]} + {rt_tmps[1]});")
        self._emit_line(f"{ra1_tmp} += ({rt_tmps[2]} + {rt_tmps[3]});")
        self._indent -= 1
        self._emit_line("}")
        comb_op = "-" if is_sub else "+"
        if acc_vb.ty == I64_TY:
            self._emit_line(
                f"{acc_vb.c_name} = (int64_t)((uint64_t){acc_vb.c_name} {comb_op} ({ra0_tmp} + {ra1_tmp}));"
            )
        else:
            self._emit_line(f"{acc_vb.c_name} {comb_op}= ({ra0_tmp} + {ra1_tmp});")
        self._indent -= 1
        self._emit_line("}")
        self._emit_line(f"for (; {c_var} < {end_tmp}; ++{c_var}) {{")
        self._indent += 1
        e_tail = self._emit_expr(rhs)
        tail_expr = self._emit_bin_c_expr(comb_op, acc_vb.c_name, e_tail, acc_vb.ty)
        self._emit_line(f"{acc_vb.c_name} = {tail_expr};")
        self._indent -= 1
        self._emit_line("}")
        self._indent -= 1
        self._emit_line("}")
        return True

    def _analyze_sub_induction_var(self, body: Block, var_name: str) -> Optional[Tuple[int, int]]:
        """Detect a monotone 0/1-incrementing sub-induction variable inside a `for` loop body.

        Returns `(max_inc, slack)` iff every mutation of `var_name` in `body` (outside nested loops
        and never address-taken) adds 0 or 1, with at most `max_inc >= 1` such increments per
        iteration and at most `slack` increments possibly preceding any array index use of `var_name`.
        """

        def _is_01_step(e: Expr) -> bool:
            c = self._const_int_expr(e)
            if c is not None:
                return c in (0, 1)
            if isinstance(e, TernaryExpr):
                c1 = self._const_int_expr(e.then_expr)
                c2 = self._const_int_expr(e.else_expr)
                return c1 is not None and c2 is not None and c1 in (0, 1) and c2 in (0, 1)
            return False

        def _expr_has_addr_or_mut_of(e: Optional[Expr], forbid_index: bool = False) -> bool:
            if e is None:
                return False
            if isinstance(e, (LitExpr, IdentExpr, BytesLitExpr, PathExpr, SizeofExpr)):
                return False
            if isinstance(e, UnaryExpr):
                if e.op not in ("!", "-", "+", "~"):
                    return True
                return _expr_has_addr_or_mut_of(e.operand, forbid_index)
            if isinstance(e, IndexExpr):
                if forbid_index and _expr_mentions_var(e.index):
                    return True
                return _expr_has_addr_or_mut_of(e.target, forbid_index) or _expr_has_addr_or_mut_of(
                    e.index, forbid_index
                )
            if isinstance(e, BinExpr):
                return _expr_has_addr_or_mut_of(e.left, forbid_index) or _expr_has_addr_or_mut_of(
                    e.right, forbid_index
                )
            if isinstance(e, TernaryExpr):
                return (
                    _expr_has_addr_or_mut_of(e.cond, forbid_index)
                    or _expr_has_addr_or_mut_of(e.then_expr, forbid_index)
                    or _expr_has_addr_or_mut_of(e.else_expr, forbid_index)
                )
            if isinstance(e, CastExpr):
                return _expr_has_addr_or_mut_of(e.expr, forbid_index)
            if isinstance(e, (FieldExpr, TupleIndexExpr)):
                return _expr_has_addr_or_mut_of(e.target, forbid_index)
            # Strictly fail-closed on calls, match/switch, blocks, raw/region/closure, etc.
            return True

        def _expr_mentions_var(e: Optional[Expr]) -> bool:
            if e is None:
                return False
            if isinstance(e, (LitExpr, BytesLitExpr, PathExpr, SizeofExpr)):
                return False
            if isinstance(e, IdentExpr):
                return e.name == var_name
            if isinstance(e, UnaryExpr):
                return _expr_mentions_var(e.operand)
            if isinstance(e, BinExpr):
                return _expr_mentions_var(e.left) or _expr_mentions_var(e.right)
            if isinstance(e, IndexExpr):
                return _expr_mentions_var(e.target) or _expr_mentions_var(e.index)
            if isinstance(e, TernaryExpr):
                return (
                    _expr_mentions_var(e.cond)
                    or _expr_mentions_var(e.then_expr)
                    or _expr_mentions_var(e.else_expr)
                )
            if isinstance(e, CastExpr):
                return _expr_mentions_var(e.expr)
            if isinstance(e, (FieldExpr, TupleIndexExpr)):
                return _expr_mentions_var(e.target)
            if isinstance(e, CallExpr):
                return _expr_mentions_var(e.callee) or any(_expr_mentions_var(a) for a in e.args)
            return True

        def _cond_inits_unsafe(cis: Tuple[CondInit, ...]) -> bool:
            return any(ci.name == var_name or _expr_has_addr_or_mut_of(ci.init) for ci in cis)

        def _is_valid_inc_stmt(st: Stmt) -> bool:
            if not isinstance(st, AssignStmt) or not isinstance(st.target, IdentExpr):
                return False
            if st.target.name != var_name:
                return False
            if st.op == "+":
                return _is_01_step(st.value) and not _expr_has_addr_or_mut_of(st.value)
            if st.op is None and isinstance(st.value, BinExpr) and st.value.op == "+":
                if isinstance(st.value.left, IdentExpr) and st.value.left.name == var_name:
                    return _is_01_step(st.value.right) and not _expr_has_addr_or_mut_of(st.value.right)
                if isinstance(st.value.right, IdentExpr) and st.value.right.name == var_name:
                    return _is_01_step(st.value.left) and not _expr_has_addr_or_mut_of(st.value.left)
            return False

        def _bind_mentions_var(b: LetBind) -> bool:
            if isinstance(b, IdentBind):
                return b.name == var_name
            if isinstance(b, TupleBind):
                return any(_bind_mentions_var(el) for el in b.elems)
            return True

        def _count_block(blk: Block, in_nested_loop: bool) -> Optional[int]:
            if blk.tail_expr is not None and _expr_has_addr_or_mut_of(blk.tail_expr):
                return None
            total = 0
            for st in blk.stmts:
                if isinstance(st, LetStmt):
                    if _bind_mentions_var(st.bind) or _expr_has_addr_or_mut_of(st.init):
                        return None
                elif isinstance(st, AssignStmt):
                    if isinstance(st.target, IdentExpr) and st.target.name == var_name:
                        if in_nested_loop or not _is_valid_inc_stmt(st):
                            return None
                        total += 1
                    else:
                        if _expr_has_addr_or_mut_of(st.target) or _expr_has_addr_or_mut_of(st.value):
                            return None
                elif isinstance(st, ExprStmt):
                    if isinstance(st.expr, IfExpr):
                        c_if = _count_if(st.expr, in_nested_loop)
                        if c_if is None:
                            return None
                        total += c_if
                    elif isinstance(st.expr, Block):
                        c_b = _count_block(st.expr, in_nested_loop)
                        if c_b is None:
                            return None
                        total += c_b
                    elif _expr_has_addr_or_mut_of(st.expr):
                        return None
                elif isinstance(st, ForStmt):
                    if (
                        st.var == var_name
                        or _expr_has_addr_or_mut_of(st.start)
                        or _expr_has_addr_or_mut_of(st.end)
                        or _count_block(st.body, True) is None
                    ):
                        return None
                elif isinstance(st, WhileStmt):
                    if (
                        _cond_inits_unsafe(st.cond_inits)
                        or _expr_has_addr_or_mut_of(st.cond)
                        or _count_block(st.body, True) is None
                    ):
                        return None
                elif isinstance(st, ForEachStmt):
                    if (
                        st.var == var_name
                        or _expr_has_addr_or_mut_of(st.iterable)
                        or _count_block(st.body, True) is None
                    ):
                        return None
                elif isinstance(st, ReturnStmt):
                    if _expr_has_addr_or_mut_of(st.value):
                        return None
                elif isinstance(st, (BreakStmt, ContinueStmt)):
                    pass
                else:
                    return None
            return total

        def _count_if(ie: IfExpr, in_nested_loop: bool) -> Optional[int]:
            if _cond_inits_unsafe(ie.cond_inits) or _expr_has_addr_or_mut_of(ie.cond):
                return None
            t_cnt = _count_block(ie.then_block, in_nested_loop)
            if t_cnt is None:
                return None
            if ie.else_branch is None:
                e_cnt = 0
            elif isinstance(ie.else_branch, Block):
                e_cnt_opt = _count_block(ie.else_branch, in_nested_loop)
                if e_cnt_opt is None:
                    return None
                e_cnt = e_cnt_opt
            elif isinstance(ie.else_branch, IfExpr):
                e_cnt_opt = _count_if(ie.else_branch, in_nested_loop)
                if e_cnt_opt is None:
                    return None
                e_cnt = e_cnt_opt
            else:
                return None
            return max(t_cnt, e_cnt)

        max_inc = _count_block(body, False)
        if max_inc is None or max_inc <= 0:
            return None
        slack = max_inc
        if (
            body.tail_expr is None
            and len(body.stmts) >= 1
            and _is_valid_inc_stmt(body.stmts[-1])
            and not _expr_has_addr_or_mut_of(body.stmts[-1].value, forbid_index=True)
        ):
            slack = max_inc - 1
        return (max_inc, slack)

    def _emit_idx_u32(self, idx_expr: Expr, idx_val: str) -> str:
        idx_ty = self.tc.type_of(idx_expr)
        if isinstance(idx_ty, PrimTy):
            ii = parse_int_prim_name(idx_ty.name)
            if ii is not None and (not ii[0]) and ii[1] <= 32:
                return f"((uint32_t)({idx_val}))"
        return f"zc_rt_idx_u32((uint64_t)({idx_val}))"

    def _normalize_int_c(self, expr_c: str, ty: Type) -> str:
        if isinstance(ty, PrimTy):
            ii = parse_int_prim_name(ty.name)
            if ii is not None:
                signed, width = ii
                if width not in (8, 16, 32, 64):
                    c_ty = self._c_type(ty)
                    if signed:
                        return f"(({c_ty})zc_rt_sext_i64((uint64_t)({expr_c}), {width}u))"
                    return f"(({c_ty})zc_rt_mask_u64((uint64_t)({expr_c}), {width}u))"
        return expr_c

    def _scalar_select_suffix(self, ty: Type) -> Optional[str]:
        if isinstance(ty, FlagsTy):
            return self._scalar_select_suffix(ty.underlying)
        if isinstance(ty, EnumTy) and self._enum_is_int_backed(ty.name):
            u_ty = self.tc.enums[ty.name].underlying_type
            assert u_ty is not None
            return self._scalar_select_suffix(u_ty)
        if not isinstance(ty, PrimTy):
            return None
        if ty.name == "bool":
            return "bool"
        if ty.name == "f32":
            return "f32"
        if ty.name == "f64":
            return "f64"
        ii = parse_int_prim_name(ty.name)
        if ii is not None:
            signed, width = ii
            bits = int_backing_bytes(width) * 8
            return f"{'i' if signed else 'u'}{bits}"
        return None

    def _emit_int_lit_c(self, value: int, ty: Type) -> str:
        if isinstance(ty, PrimTy):
            ii = parse_int_prim_name(ty.name)
            if ii is not None:
                signed, width = ii
                c_ty = self._c_type(ty)
                if not signed:
                    masked = value & ((1 << width) - 1)
                    if width <= 32:
                        return f"(({c_ty}){masked}u)"
                    return f"(({c_ty}){masked}ULL)"
                if width > 32:
                    return f"INT64_C({value})" if value != -(1 << 63) else "INT64_MIN"
                if width == 32:
                    return f"((int32_t){value})" if value != -(1 << 31) else "INT32_MIN"
                return f"(({c_ty}){value})"
        return f"INT64_C({value})" if value != -(1 << 63) else "INT64_MIN"

    @staticmethod
    def _emit_cmp_c_expr(op: str, lhs: str, lt: Type, rhs: str, rt: Type) -> str:
        pl = _paren_operand(lhs)
        pr = _paren_operand(rhs)
        if is_int_type(lt) and is_int_type(rt):
            ls = is_signed_int_type(lt)
            rs = is_signed_int_type(rt)
            cmp_map = {"==": "eq", "!=": "ne", "<": "lt", "<=": "le", ">": "gt", ">=": "ge"}
            if ls and not rs:
                return f"zc_rt_cmp_{cmp_map[op]}_su((int64_t){pl}, (uint64_t){pr})"
            if (not ls) and rs:
                return f"zc_rt_cmp_{cmp_map[op]}_us((uint64_t){pl}, (int64_t){pr})"
            if ls and rs and lt != rt:
                return f"((int64_t){pl} {op} (int64_t){pr})"
            if (not ls) and (not rs) and lt != rt:
                return f"((uint64_t){pl} {op} (uint64_t){pr})"
        return f"({pl} {op} {pr})"

    def _emit_bin_c_expr(self, op: str, lhs: str, rhs: str, res_ty: Type) -> str:
        pl = _paren_operand(lhs)
        pr = _paren_operand(rhs)
        if isinstance(res_ty, FlagsTy):
            c_ty = self._c_type(res_ty)
            ii = parse_int_prim_name(res_ty.underlying.name)
            assert ii is not None
            _, width = ii
            if op in ("&", "|", "^"):
                if width <= 32:
                    raw = f"((uint32_t){pl} {op} (uint32_t){pr})"
                else:
                    raw = f"((uint64_t){pl} {op} (uint64_t){pr})"
                if width not in (8, 16, 32, 64):
                    return f"(({c_ty})zc_rt_mask_u64((uint64_t){raw}, {width}u))"
                return f"(({c_ty}){raw})"
            return f"({pl} {op} {pr})"
        if isinstance(res_ty, PrimTy):
            ii = parse_int_prim_name(res_ty.name)
            if ii is not None:
                signed, width = ii
                c_ty = self._c_type(res_ty)
                if op in ("+%", "-%", "*%"):
                    raw_op = op[0]
                    if width == 32:
                        u_expr = f"((uint32_t){pl} {raw_op} (uint32_t){pr})"
                        return f"(({c_ty}){u_expr})"
                    if width == 64:
                        u_expr = f"((uint64_t){pl} {raw_op} (uint64_t){pr})"
                        return f"(({c_ty}){u_expr})"
                    u_expr = f"((uint64_t){pl} {raw_op} (uint64_t){pr})"
                    if signed:
                        return f"(({c_ty})zc_rt_sext_i64({u_expr}, {width}u))"
                    return f"(({c_ty})zc_rt_mask_u64({u_expr}, {width}u))"
                if op in ("+|", "-|"):
                    if signed:
                        fn = "zc_rt_sat_add_iW" if op == "+|" else "zc_rt_sat_sub_iW"
                        return f"(({c_ty}){fn}((int64_t){pl}, (int64_t){pr}, {width}u))"
                    if op == "+|":
                        return f"(({c_ty})zc_rt_sat_add_uW((uint64_t){pl}, (uint64_t){pr}, {width}u))"
                    return f"(({c_ty})zc_rt_sat_sub_uW((uint64_t){pl}, (uint64_t){pr}))"
                if op in ("<<", ">>"):
                    if not signed:
                        if width <= 32:
                            base = f"(({c_ty})((uint32_t){pl} {op} (uint32_t){pr}))"
                        else:
                            base = f"((uint64_t){pl} {op} (uint32_t){pr})"
                        return self._normalize_int_c(base, res_ty)
                    if op == "<<":
                        u_sh = f"((uint64_t)(int64_t){pl} << (uint32_t){pr})"
                        return f"(({c_ty})zc_rt_sext_i64({u_sh}, {width}u))"
                    if width < 32:
                        base = f"(({c_ty})((int32_t){pl} >> (uint32_t){pr}))"
                        return self._normalize_int_c(base, res_ty)
                    return self._normalize_int_c(f"({pl} >> {pr})", res_ty)
                if op in ("+", "-", "*", "/", "%", "&", "|", "^"):
                    if not signed:
                        if width <= 32:
                            base = f"(({c_ty})((uint32_t){pl} {op} (uint32_t){pr}))"
                        else:
                            base = f"((uint64_t){pl} {op} (uint64_t){pr})"
                        return self._normalize_int_c(base, res_ty)
                    if width < 32:
                        base = f"(({c_ty})((int32_t){pl} {op} (int32_t){pr}))"
                        return self._normalize_int_c(base, res_ty)
                    return self._normalize_int_c(f"({pl} {op} {pr})", res_ty)
        return f"({pl} {op} {pr})"

    def _acquire_lvalue_ptr(
        self, target: Expr
    ) -> Tuple[str, Optional[Callable[[], None]]]:
        """Return `(c_ptr_expr, commit_fn)` for any mutable lvalue, evaluating indices ONCE.

        For direct C11 objects (locals, struct fields, typed fixed arrays), returns
        `(direct_ptr, None)` with zero copying. For byte-backed containers (`MutSlice`,
        `VarArray`, byte-backed large `FixedArray`), emits strict-aliasing-safe `memcpy`
        or runtime `get` into an aligned local temporary and returns a `commit_fn` that
        writes the updated element back after mutation.
        """
        if isinstance(target, IdentExpr):
            vb = self._lookup_var(target.name)
            assert vb is not None
            return self._var_ptr_expr(vb), None

        if isinstance(target, FieldExpr):
            if isinstance(target.target, IndexExpr):
                arr_ty = self.tc.type_of(target.target.target)
                if self._soa_struct_of(arr_ty) is not None:
                    assert isinstance(arr_ty, FixedArrayTy)
                    idx_val = self._emit_expr(target.target.index)
                    idx_ty = self.tc.type_of(target.target.index)
                    idx_c_ty = self._c_val_type(idx_ty if is_int_type(idx_ty) else I64_TY)
                    idx_tmp = self._fresh_tmp("lvidx")
                    self._emit_line(f"{idx_c_ty} {idx_tmp} = {idx_val};")
                    elide = self._can_elide_bounds_check(target.target.target, target.target.index, width=1)
                    if isinstance(target.target.target, IdentExpr):
                        vb = self._lookup_var(target.target.target.name)
                        assert vb is not None
                        h_soa = self._hoisted_soa_fields.get((target.target.target.name, target.field))
                        if h_soa is not None and h_soa.var_c_name == vb.c_name and h_soa.is_writable:
                            if id(target.target) not in h_soa.unchecked_node_ids and not elide:
                                self._emit_line(
                                    f"zc_rt_check_idx((uint64_t)({idx_tmp}), {arr_ty.size}u, \"fixed array index OOB\");"
                                )
                            return f"(&{h_soa.ptr_c}[(size_t)({idx_tmp})])", None
                        if not elide:
                            self._emit_line(
                                f"zc_rt_check_idx((uint64_t)({idx_tmp}), {arr_ty.size}u, \"fixed array index OOB\");"
                            )
                        fm = _mangle_ident(target.field)
                        arr_acc = f"{vb.c_name}->{fm}" if vb.is_fixed_array_ptr else f"{vb.c_name}.{fm}"
                        return f"(&({arr_acc})[(size_t)({idx_tmp})])", None
                    if not elide:
                        self._emit_line(
                            f"zc_rt_check_idx((uint64_t)({idx_tmp}), {arr_ty.size}u, \"fixed array index OOB\");"
                        )
                    fm = _mangle_ident(target.field)
                    base_ptr, base_commit = self._acquire_lvalue_ptr(target.target.target)
                    return f"(&({base_ptr})->{fm}[(size_t)({idx_tmp})])", base_commit
            recv_ty = self.tc.type_of(target.target)
            if isinstance(recv_ty, StructTy) and self.tc.structs[recv_ty.name].layout == "packed":
                sm = _mangle_ident(recv_ty.name)
                fm = _mangle_ident(target.field)
                base_ptr, base_commit = self._acquire_lvalue_ptr(target.target)
                bptmp = self._fresh_tmp("lvpkp")
                self._emit_line(f"{self._c_val_type(recv_ty)} *{bptmp} = {base_ptr};")
                fld_ty = self.tc.type_of(target)
                fld_tmp = self._fresh_tmp("lvpkv")
                self._emit_line(f"{self._c_val_type(fld_ty)} {fld_tmp} = zc_pget_{sm}_{fm}({bptmp});")

                def _commit_packed(
                    _bp: str = bptmp,
                    _fv: str = fld_tmp,
                    _sm: str = sm,
                    _fm: str = fm,
                    _bc: Optional[Callable[[], None]] = base_commit,
                ) -> None:
                    self._emit_line(f"zc_pset_{_sm}_{_fm}({_bp}, {_fv});")
                    if _bc is not None:
                        _bc()

                return f"&{fld_tmp}", _commit_packed
            base_ptr, commit = self._acquire_lvalue_ptr(target.target)
            return f"(&({base_ptr})->{_mangle_ident(target.field)})", commit

        if isinstance(target, IndexExpr):
            arr_ty = self.tc.type_of(target.target)
            if isinstance(arr_ty, FixedArrayTy):
                if isinstance(target.target, IdentExpr):
                    vb = self._lookup_var(target.target.name)
                    assert vb is not None
                    idx_val = self._emit_expr(target.index)
                    idx_ty = self.tc.type_of(target.index)
                    idx_c_ty = self._c_val_type(idx_ty if is_int_type(idx_ty) else I64_TY)
                    idx_tmp = self._fresh_tmp("lvidx")
                    self._emit_line(f"{idx_c_ty} {idx_tmp} = {idx_val};")
                    elide = self._can_elide_bounds_check(target.target, target.index, width=1)
                    if not elide:
                        self._emit_line(
                            f"zc_rt_check_idx((uint64_t)({idx_tmp}), {arr_ty.size}u, \"fixed array index OOB\");"
                        )
                    if vb.is_fixed_array_byte_ptr:
                        elem_c = self._c_val_type(arr_ty.elem)
                        el_tmp = self._fresh_tmp("lvel")
                        data_c = vb.c_name
                        self._emit_line(f"{elem_c} {el_tmp};")
                        self._emit_line(
                            f"memcpy(&{el_tmp}, {data_c} + (size_t)({idx_tmp}) * sizeof({elem_c}), sizeof({elem_c}));"
                        )

                        def _commit_bptr(
                            _data: str = data_c, _idx: str = idx_tmp, _ec: str = elem_c, _el: str = el_tmp
                        ) -> None:
                            self._emit_line(
                                f"memcpy({_data} + (size_t)({_idx}) * sizeof({_ec}), &{_el}, sizeof({_ec}));"
                            )

                        return f"&{el_tmp}", _commit_bptr
                    data_expr = vb.c_name if vb.is_fixed_array_ptr else f"{vb.c_name}.data"
                    return f"(&({data_expr})[(size_t)({idx_tmp})])", None

                if self._is_cimport_raw_array_field(target.target):
                    base_ptr, base_commit = self._acquire_lvalue_ptr(target.target)
                    idx_val = self._emit_expr(target.index)
                    idx_ty = self.tc.type_of(target.index)
                    idx_c_ty = self._c_val_type(idx_ty if is_int_type(idx_ty) else I64_TY)
                    idx_tmp = self._fresh_tmp("lvidx")
                    self._emit_line(f"{idx_c_ty} {idx_tmp} = {idx_val};")
                    elide = self._can_elide_bounds_check(target.target, target.index, width=1)
                    if not elide:
                        self._emit_line(
                            f"zc_rt_check_idx((uint64_t)({idx_tmp}), {arr_ty.size}u, \"fixed array index OOB\");"
                        )
                    return f"(&(*({base_ptr}))[(size_t)({idx_tmp})])", base_commit

                base_ptr, base_commit = self._acquire_lvalue_ptr(target.target)
                bptmp = self._fresh_tmp("lvfa")
                self._emit_line(f"{self._c_val_type(arr_ty)} *{bptmp} = {base_ptr};")
                idx_val = self._emit_expr(target.index)
                idx_ty = self.tc.type_of(target.index)
                idx_c_ty = self._c_val_type(idx_ty if is_int_type(idx_ty) else I64_TY)
                idx_tmp = self._fresh_tmp("lvidx")
                self._emit_line(f"{idx_c_ty} {idx_tmp} = {idx_val};")
                elide = self._can_elide_bounds_check(target.target, target.index, width=1)
                if not elide:
                    self._emit_line(
                        f"zc_rt_check_idx((uint64_t)({idx_tmp}), {arr_ty.size}u, \"fixed array index OOB\");"
                    )
                return f"(&({bptmp}->data)[(size_t)({idx_tmp})])", base_commit

            if isinstance(arr_ty, SliceTy):
                if isinstance(target.target, IdentExpr):
                    svb = self._lookup_var(target.target.name)
                    assert svb is not None
                    stmp = f"(*{svb.c_name})" if svb.is_pointer_param else svb.c_name
                else:
                    s_val = self._emit_expr(target.target)
                    stmp = self._fresh_tmp("lvsl")
                    self._emit_line(f"{self._c_type(arr_ty)} {stmp} = {s_val};")
                idx_val = self._emit_expr(target.index)
                idx_ty = self.tc.type_of(target.index)
                idx_c_ty = self._c_val_type(idx_ty if is_int_type(idx_ty) else I64_TY)
                idx_tmp = self._fresh_tmp("lvidx")
                self._emit_line(f"{idx_c_ty} {idx_tmp} = {idx_val};")
                elide = self._can_elide_bounds_check(target.target, target.index, width=1)
                if not elide:
                    self._emit_line(
                        f"zc_rt_check_idx((uint64_t)({idx_tmp}), (uint64_t)({stmp}).len, \"slice index OOB\");"
                    )
                elem_c = self._c_val_type(arr_ty.elem)
                el_tmp = self._fresh_tmp("lvel")
                self._emit_line(f"{elem_c} {el_tmp};")
                self._emit_line(
                    f"memcpy(&{el_tmp}, ({stmp}).data + (size_t)({idx_tmp}) * sizeof({elem_c}), sizeof({elem_c}));"
                )

                def _commit_sl(
                    _s: str = stmp, _idx: str = idx_tmp, _ec: str = elem_c, _el: str = el_tmp
                ) -> None:
                    self._emit_line(
                        f"memcpy(({_s}).data + (size_t)({_idx}) * sizeof({_ec}), &{_el}, sizeof({_ec}));"
                    )

                return f"&{el_tmp}", _commit_sl

            if isinstance(arr_ty, VarArrayTy):
                arr_vb = self._resolve_var_binding(target.target)
                idx_val = self._emit_expr(target.index)
                idx_ty = self.tc.type_of(target.index)
                idx_c_ty = self._c_val_type(idx_ty if is_int_type(idx_ty) else I64_TY)
                idx_tmp = self._fresh_tmp("lvidx")
                self._emit_line(f"{idx_c_ty} {idx_tmp} = {idx_val};")
                elide = self._can_elide_bounds_check(target.target, target.index, width=1)
                elem_c = self._c_val_type(arr_ty.elem)
                el_tmp = self._fresh_tmp("lvel")
                if arr_vb.unboxed_view_mode is not None:
                    if not elide:
                        self._emit_line(
                            f"zc_rt_check_idx((uint64_t)({idx_tmp}), (uint64_t){arr_vb.c_name}.len, \"array index OOB\");"
                        )
                    self._emit_line(f"{elem_c} {el_tmp};")
                    self._emit_line(
                        f"memcpy(&{el_tmp}, {arr_vb.c_name}.data + (size_t)({idx_tmp}) * sizeof({elem_c}), sizeof({elem_c}));"
                    )

                    def _commit_uv(
                        _c: str = arr_vb.c_name, _idx: str = idx_tmp, _ec: str = elem_c, _el: str = el_tmp
                    ) -> None:
                        self._emit_line(
                            f"memcpy({_c}.data + (size_t)({_idx}) * sizeof({_ec}), &{_el}, sizeof({_ec}));"
                        )

                    return f"&{el_tmp}", _commit_uv

                arr_ptr = self._var_ptr_expr(arr_vb)
                idx_u32 = self._emit_idx_u32(target.index, idx_tmp)
                idx_u32_tmp = self._fresh_tmp("lvu32")
                self._emit_line(f"uint32_t {idx_u32_tmp} = {idx_u32};")
                self._emit_line(f"{elem_c} {el_tmp};")
                self._emit_line(f"memset(&{el_tmp}, 0, sizeof({el_tmp}));")
                if arr_vb.is_any_array:
                    gfn, sfn = "zc_rt_any_get", "zc_rt_any_set"
                else:
                    sc_cls = arr_vb.storage.storage_class if arr_vb.storage else StorageClass.LIFO
                    gfn, sfn = {
                        StorageClass.LIFO: ("zc_rt_lifo_get", "zc_rt_lifo_set"),
                        StorageClass.BIPOLAR: ("zc_rt_bip_get", "zc_rt_bip_set"),
                        StorageClass.BIPOLAR_LANE: ("zc_rt_mb_get", "zc_rt_mb_set"),
                        StorageClass.RING: ("zc_rt_ring_get_at", "zc_rt_ring_set_at"),
                        StorageClass.PACKED_COMPACT: ("zc_rt_pack_get", "zc_rt_pack_set"),
                        StorageClass.VM_LANE: ("zc_rt_vm_get", "zc_rt_vm_set"),
                    }[sc_cls]
                self._emit_line(f"{gfn}({arr_ptr}, {idx_u32_tmp}, &{el_tmp});")

                def _commit_va(
                    _sfn: str = sfn, _ap: str = arr_ptr, _iu: str = idx_u32_tmp, _el: str = el_tmp
                ) -> None:
                    self._emit_line(f"{_sfn}({_ap}, {_iu}, &{_el});")

                return f"&{el_tmp}", _commit_va

        raise ZcError.single(
            code="E6001",
            message="unsupported lvalue target in pointer emission",
            span=target.span,
        )

    def _emit_compound_assign_stmt(self, stmt: AssignStmt) -> None:
        """Emit `target op= value` with strict single evaluation of LHS base, index, and RHS."""
        assert stmt.op is not None
        op = stmt.op
        lhs_ty = self.tc.type_of(stmt.target)
        elem_c = self._c_val_type(lhs_ty)

        if isinstance(stmt.target, IndexExpr):
            arr_ty = self.tc.type_of(stmt.target.target)
            idx_val = self._emit_expr(stmt.target.index)
            idx_ty = self.tc.type_of(stmt.target.index)
            idx_c_ty = self._c_val_type(idx_ty if is_int_type(idx_ty) else I64_TY)
            idx_tmp = self._fresh_tmp("ca_idx")
            self._emit_line(f"{idx_c_ty} {idx_tmp} = {idx_val};")

            rhs_val = self._emit_expr(stmt.value)
            rhs_ty = self.tc.type_of(stmt.value)
            rhs_c_ty = self._c_val_type(rhs_ty)
            rhs_tmp = self._fresh_tmp("ca_rhs")
            self._emit_line(f"{rhs_c_ty} {rhs_tmp} = {rhs_val};")

            elide = self._can_elide_bounds_check(stmt.target.target, stmt.target.index, width=1)

            if isinstance(stmt.target.target, IdentExpr) and stmt.target.target.name in self._hoisted_arrays:
                h = self._hoisted_arrays[stmt.target.target.name]
                vb_chk = self._lookup_var(stmt.target.target.name)
                if vb_chk is not None and vb_chk.c_name == h.var_c_name and h.is_writable:
                    if id(stmt.target) not in h.unchecked_node_ids and not elide:
                        self._emit_line(
                            f"zc_rt_check_idx((uint64_t)({idx_tmp}), (uint64_t){h.len_c}, \"array index OOB\");"
                        )
                    old_tmp = self._fresh_tmp("ca_old")
                    new_tmp = self._fresh_tmp("ca_new")
                    if h.is_byte_ptr:
                        self._emit_line(f"{elem_c} {old_tmp};")
                        self._emit_line(
                            f"memcpy(&{old_tmp}, {h.ptr_c} + (size_t)({idx_tmp}) * sizeof({elem_c}), sizeof({elem_c}));"
                        )
                        expr_c = self._emit_bin_c_expr(op, old_tmp, rhs_tmp, lhs_ty)
                        self._emit_line(f"{elem_c} {new_tmp} = {expr_c};")
                        self._emit_line(
                            f"memcpy({h.ptr_c} + (size_t)({idx_tmp}) * sizeof({elem_c}), &{new_tmp}, sizeof({elem_c}));"
                        )
                    else:
                        self._emit_line(f"{elem_c} {old_tmp} = {h.ptr_c}[(size_t)({idx_tmp})];")
                        expr_c = self._emit_bin_c_expr(op, old_tmp, rhs_tmp, lhs_ty)
                        self._emit_line(f"{h.ptr_c}[(size_t)({idx_tmp})] = {expr_c};")
                    return

            if isinstance(arr_ty, FixedArrayTy):
                is_bptr = False
                fa_commit: Optional[Callable[[], None]] = None
                if isinstance(stmt.target.target, IdentExpr):
                    vb = self._lookup_var(stmt.target.target.name)
                    assert vb is not None
                    data_expr = vb.c_name if vb.is_fixed_array_ptr else f"{vb.c_name}.data"
                    is_bptr = vb.is_fixed_array_byte_ptr
                elif self._is_cimport_raw_array_field(stmt.target.target):
                    base_ptr, fa_commit = self._acquire_lvalue_ptr(stmt.target.target)
                    data_expr = f"(*({base_ptr}))"
                else:
                    base_ptr, fa_commit = self._acquire_lvalue_ptr(stmt.target.target)
                    bptmp = self._fresh_tmp("ca_fap")
                    self._emit_line(f"{self._c_val_type(arr_ty)} *{bptmp} = {base_ptr};")
                    data_expr = f"{bptmp}->data"
                if not elide:
                    self._emit_line(
                        f"zc_rt_check_idx((uint64_t)({idx_tmp}), {arr_ty.size}u, \"fixed array index OOB\");"
                    )
                if is_bptr:
                    old_tmp = self._fresh_tmp("ca_old")
                    new_tmp = self._fresh_tmp("ca_new")
                    self._emit_line(f"{elem_c} {old_tmp};")
                    self._emit_line(
                        f"memcpy(&{old_tmp}, {data_expr} + (size_t)({idx_tmp}) * sizeof({elem_c}), sizeof({elem_c}));"
                    )
                    expr_c = self._emit_bin_c_expr(op, old_tmp, rhs_tmp, lhs_ty)
                    self._emit_line(f"{elem_c} {new_tmp} = {expr_c};")
                    self._emit_line(
                        f"memcpy({data_expr} + (size_t)({idx_tmp}) * sizeof({elem_c}), &{new_tmp}, sizeof({elem_c}));"
                    )
                else:
                    old_tmp = self._fresh_tmp("ca_old")
                    self._emit_line(f"{elem_c} {old_tmp} = {data_expr}[(size_t)({idx_tmp})];")
                    expr_c = self._emit_bin_c_expr(op, old_tmp, rhs_tmp, lhs_ty)
                    self._emit_line(f"{data_expr}[(size_t)({idx_tmp})] = {expr_c};")
                if fa_commit is not None:
                    fa_commit()
                return

            if isinstance(arr_ty, SliceTy):
                if isinstance(stmt.target.target, IdentExpr):
                    svb = self._lookup_var(stmt.target.target.name)
                    assert svb is not None
                    s_ref = f"(*{svb.c_name})" if svb.is_pointer_param else svb.c_name
                    stmp = s_ref
                else:
                    s_val = self._emit_expr(stmt.target.target)
                    stmp = self._fresh_tmp("ca_sl")
                    self._emit_line(f"{self._c_type(arr_ty)} {stmp} = {s_val};")
                if not elide:
                    self._emit_line(
                        f"zc_rt_check_idx((uint64_t)({idx_tmp}), (uint64_t)({stmp}).len, \"slice index OOB\");"
                    )
                if arr_ty.elem == U8_TY:
                    old_tmp = self._fresh_tmp("ca_old")
                    self._emit_line(f"uint8_t {old_tmp} = ({stmp}).data[(size_t)({idx_tmp})];")
                    expr_c = self._emit_bin_c_expr(op, old_tmp, rhs_tmp, lhs_ty)
                    self._emit_line(f"({stmp}).data[(size_t)({idx_tmp})] = {expr_c};")
                else:
                    old_tmp = self._fresh_tmp("ca_old")
                    new_tmp = self._fresh_tmp("ca_new")
                    self._emit_line(f"{elem_c} {old_tmp};")
                    self._emit_line(
                        f"memcpy(&{old_tmp}, ({stmp}).data + (size_t)({idx_tmp}) * sizeof({elem_c}), sizeof({elem_c}));"
                    )
                    expr_c = self._emit_bin_c_expr(op, old_tmp, rhs_tmp, lhs_ty)
                    self._emit_line(f"{elem_c} {new_tmp} = {expr_c};")
                    self._emit_line(
                        f"memcpy(({stmp}).data + (size_t)({idx_tmp}) * sizeof({elem_c}), &{new_tmp}, sizeof({elem_c}));"
                    )
                return

            arr_vb = self._resolve_var_binding(stmt.target.target)
            assert isinstance(arr_ty, VarArrayTy)
            if arr_vb.unboxed_view_mode is not None:
                if not elide:
                    self._emit_line(
                        f"zc_rt_check_idx((uint64_t)({idx_tmp}), (uint64_t){arr_vb.c_name}.len, \"array index OOB\");"
                    )
                if arr_ty.elem == U8_TY:
                    old_tmp = self._fresh_tmp("ca_old")
                    self._emit_line(f"uint8_t {old_tmp} = {arr_vb.c_name}.data[(size_t)({idx_tmp})];")
                    expr_c = self._emit_bin_c_expr(op, old_tmp, rhs_tmp, lhs_ty)
                    self._emit_line(f"{arr_vb.c_name}.data[(size_t)({idx_tmp})] = {expr_c};")
                else:
                    old_tmp = self._fresh_tmp("ca_old")
                    new_tmp = self._fresh_tmp("ca_new")
                    self._emit_line(f"{elem_c} {old_tmp};")
                    self._emit_line(
                        f"memcpy(&{old_tmp}, {arr_vb.c_name}.data + (size_t)({idx_tmp}) * sizeof({elem_c}), sizeof({elem_c}));"
                    )
                    expr_c = self._emit_bin_c_expr(op, old_tmp, rhs_tmp, lhs_ty)
                    self._emit_line(f"{elem_c} {new_tmp} = {expr_c};")
                    self._emit_line(
                        f"memcpy({arr_vb.c_name}.data + (size_t)({idx_tmp}) * sizeof({elem_c}), &{new_tmp}, sizeof({elem_c}));"
                    )
                return

            arr_ptr = self._var_ptr_expr(arr_vb)
            idx_u32 = self._emit_idx_u32(stmt.target.index, idx_tmp)
            idx_u32_tmp = self._fresh_tmp("ca_u32")
            self._emit_line(f"uint32_t {idx_u32_tmp} = {idx_u32};")
            old_tmp = self._fresh_tmp("ca_old")
            new_tmp = self._fresh_tmp("ca_new")
            self._emit_line(f"{elem_c} {old_tmp};")
            self._emit_line(f"memset(&{old_tmp}, 0, sizeof({old_tmp}));")
            if arr_vb.is_any_array:
                self._emit_line(f"zc_rt_any_get({arr_ptr}, {idx_u32_tmp}, &{old_tmp});")
                expr_c = self._emit_bin_c_expr(op, old_tmp, rhs_tmp, lhs_ty)
                self._emit_line(f"{elem_c} {new_tmp} = {expr_c};")
                self._emit_line(f"zc_rt_any_set({arr_ptr}, {idx_u32_tmp}, &{new_tmp});")
                return
            sc_cls = arr_vb.storage.storage_class if arr_vb.storage else StorageClass.LIFO
            get_set = {
                StorageClass.LIFO: ("zc_rt_lifo_get", "zc_rt_lifo_set"),
                StorageClass.BIPOLAR: ("zc_rt_bip_get", "zc_rt_bip_set"),
                StorageClass.BIPOLAR_LANE: ("zc_rt_mb_get", "zc_rt_mb_set"),
                StorageClass.RING: ("zc_rt_ring_get_at", "zc_rt_ring_set_at"),
                StorageClass.PACKED_COMPACT: ("zc_rt_pack_get", "zc_rt_pack_set"),
                StorageClass.VM_LANE: ("zc_rt_vm_get", "zc_rt_vm_set"),
            }
            gfn, sfn = get_set[sc_cls]
            self._emit_line(f"{gfn}({arr_ptr}, {idx_u32_tmp}, &{old_tmp});")
            expr_c = self._emit_bin_c_expr(op, old_tmp, rhs_tmp, lhs_ty)
            self._emit_line(f"{elem_c} {new_tmp} = {expr_c};")
            self._emit_line(f"{sfn}({arr_ptr}, {idx_u32_tmp}, &{new_tmp});")
            return

        if isinstance(stmt.target, IdentExpr):
            lhs_lval = self._emit_lvalue(stmt.target)
            fast_divmod = self._try_emit_nonneg_pow2_divmod(
                op, stmt.target, stmt.value, lhs_ty, lhs_c_override=lhs_lval
            )
            rhs_val = "" if fast_divmod is not None else self._emit_expr(stmt.value)
            vb_lhs = self._lookup_var(stmt.target.name)
            if vb_lhs is not None:
                prev_rng = (
                    self._guard_state.var_bounds.get(vb_lhs.c_name)
                    if is_int_type(vb_lhs.ty)
                    else None
                )
                step_k = self._const_int_expr(stmt.value) if op == "+" else None
                self._record_var_mutation(vb_lhs.c_name)
                if (
                    prev_rng is not None
                    and prev_rng[0] is not None
                    and prev_rng[1] is not None
                    and step_k is not None
                    and 0 <= step_k <= 1000000
                ):
                    lo = prev_rng[0] + step_k
                    hi = prev_rng[1] + step_k
                    if self._fits_int_type(lo, vb_lhs.ty) and self._fits_int_type(hi, vb_lhs.ty):
                        self._guard_state.refine_bound(vb_lhs.c_name, lo, hi)
            expr_c = (
                fast_divmod
                if fast_divmod is not None
                else self._emit_bin_c_expr(op, lhs_lval, rhs_val, lhs_ty)
            )
            self._emit_line(f"{lhs_lval} = {expr_c};")
            return

        # FieldExpr (including packed struct bit-fields, nested `arr[side_effect()].field += rhs`, MutSlice, VarArray, byte-backed FixedArray)
        if isinstance(stmt.target, FieldExpr):
            recv_ty = self.tc.type_of(stmt.target.target)
            if isinstance(recv_ty, StructTy) and self.tc.structs[recv_ty.name].layout == "packed":
                sm = _mangle_ident(recv_ty.name)
                fm = _mangle_ident(stmt.target.field)
                base_ptr, commit_fn = self._acquire_lvalue_ptr(stmt.target.target)
                bptmp = self._fresh_tmp("ca_pkp")
                self._emit_line(f"{self._c_val_type(recv_ty)} *{bptmp} = {base_ptr};")
                rhs_val = self._emit_expr(stmt.value)
                old_tmp = self._fresh_tmp("ca_pkold")
                self._emit_line(f"{elem_c} {old_tmp} = zc_pget_{sm}_{fm}({bptmp});")
                expr_c = self._emit_bin_c_expr(op, old_tmp, rhs_val, lhs_ty)
                self._emit_line(f"zc_pset_{sm}_{fm}({bptmp}, {expr_c});")
                if commit_fn is not None:
                    commit_fn()
                return
        target_ptr, commit_fn = self._acquire_lvalue_ptr(stmt.target)
        ptmp = self._fresh_tmp("ca_fp")
        self._emit_line(f"{elem_c} *{ptmp} = {target_ptr};")
        rhs_val = self._emit_expr(stmt.value)
        expr_c = self._emit_bin_c_expr(op, f"(*{ptmp})", rhs_val, lhs_ty)
        self._emit_line(f"(*{ptmp}) = {expr_c};")
        if commit_fn is not None:
            commit_fn()

    def _emit_assign_stmt(self, stmt: AssignStmt) -> None:
        if isinstance(stmt.target, FieldExpr):
            base_ty = self.tc.type_of(stmt.target.target)
            if isinstance(base_ty, RowViewTy):
                self._emit_row_col_assign(stmt, stmt.target, base_ty)
                return
        if stmt.op is not None:
            self._emit_compound_assign_stmt(stmt)
            return
        lhs_ty = self.tc.type_of(stmt.target)
        if isinstance(stmt.target, IdentExpr) and isinstance(lhs_ty, FixedArrayTy) and isinstance(stmt.value, ArrayFillExpr):
            vb_lhs = self._lookup_var(stmt.target.name)
            if vb_lhs is not None:
                self._record_var_mutation(vb_lhs.c_name)
                plan = self.tc.array_init_plans[id(stmt.value)]
                soa_s = self._soa_struct_of(vb_lhs.ty)
                if soa_s is not None:
                    c_target = f"(*{vb_lhs.c_name})" if vb_lhs.is_fixed_array_ptr else vb_lhs.c_name
                    self._emit_array_fill_into(plan, c_target, vb_lhs.ty, soa_sinfo=soa_s, c_name=c_target)
                else:
                    data_e = vb_lhs.c_name if vb_lhs.is_fixed_array_ptr else f"{vb_lhs.c_name}.data"
                    self._emit_array_fill_into(plan, data_e, vb_lhs.ty, is_byte_ptr=vb_lhs.is_fixed_array_byte_ptr)
                return
        if isinstance(lhs_ty, SliceTy) and not isinstance(stmt.target, IndexExpr):
            target_slice_c_ty: Optional[str] = None
            if isinstance(stmt.target, IdentExpr):
                vb_pre = self._lookup_var(stmt.target.name)
                if vb_pre is not None and vb_pre.slice_c_type is not None:
                    target_slice_c_ty = vb_pre.slice_c_type
            rhs_val = self._emit_buf_as_slice(stmt.value, lhs_ty, target_c_type=target_slice_c_ty)
        else:
            rhs_val = self._emit_expr(stmt.value)
        if isinstance(stmt.target, IndexExpr):
            if (
                isinstance(stmt.target.target, IdentExpr)
                and stmt.target.target.name in self._contracted_temp_scalars
            ):
                c_sc = self._contracted_temp_scalars[stmt.target.target.name]
                self._emit_line(f"{c_sc} = {rhs_val};")
                return
            idx_val = self._emit_expr(stmt.target.index)
            arr_ty = self.tc.type_of(stmt.target.target)
            elide = self._can_elide_bounds_check(stmt.target.target, stmt.target.index, width=1)
            if isinstance(stmt.target.target, IdentExpr) and stmt.target.target.name in self._hoisted_arrays:
                h = self._hoisted_arrays[stmt.target.target.name]
                vb_chk = self._lookup_var(stmt.target.target.name)
                if vb_chk is not None and vb_chk.c_name == h.var_c_name and h.is_writable:
                    self._emit_hoisted_store(h, idx_val, rhs_val, id(stmt.target), elide_check=elide)
                    return
            if isinstance(arr_ty, FixedArrayTy):
                soa_sinfo = self._soa_struct_of(arr_ty)
                if soa_sinfo is not None:
                    if not elide:
                        self._emit_line(
                            f"zc_rt_check_idx((uint64_t)({idx_val}), {arr_ty.size}u, \"fixed array index OOB\");"
                        )
                    elem_c = self._c_val_type(arr_ty.elem)
                    etmp = self._fresh_tmp("soaw")
                    self._emit_line(f"{elem_c} {etmp} = {rhs_val};")
                    if isinstance(stmt.target.target, IdentExpr):
                        vb = self._lookup_var(stmt.target.target.name)
                        assert vb is not None
                        sep = "->" if vb.is_fixed_array_ptr else "."
                        for f in soa_sinfo.fields:
                            fm = _mangle_ident(f.name)
                            self._emit_line(f"{vb.c_name}{sep}{fm}[(size_t)({idx_val})] = {etmp}.{fm};")
                    else:
                        base_ptr, fa_commit = self._acquire_lvalue_ptr(stmt.target.target)
                        bptmp = self._fresh_tmp("as_soap")
                        self._emit_line(f"{self._c_val_type(arr_ty)} *{bptmp} = {base_ptr};")
                        for f in soa_sinfo.fields:
                            fm = _mangle_ident(f.name)
                            self._emit_line(f"{bptmp}->{fm}[(size_t)({idx_val})] = {etmp}.{fm};")
                        if fa_commit is not None:
                            fa_commit()
                    return
                is_bptr = False
                fa_assign_commit: Optional[Callable[[], None]] = None
                if isinstance(stmt.target.target, IdentExpr):
                    vb = self._lookup_var(stmt.target.target.name)
                    assert vb is not None
                    data_expr = vb.c_name if vb.is_fixed_array_ptr else f"{vb.c_name}.data"
                    is_bptr = vb.is_fixed_array_byte_ptr
                elif self._is_cimport_raw_array_field(stmt.target.target):
                    base_ptr, fa_assign_commit = self._acquire_lvalue_ptr(stmt.target.target)
                    data_expr = f"(*({base_ptr}))"
                else:
                    base_ptr, fa_assign_commit = self._acquire_lvalue_ptr(stmt.target.target)
                    bptmp = self._fresh_tmp("as_fap")
                    self._emit_line(f"{self._c_val_type(arr_ty)} *{bptmp} = {base_ptr};")
                    data_expr = f"{bptmp}->data"
                if not elide:
                    self._emit_line(
                        f"zc_rt_check_idx((uint64_t)({idx_val}), {arr_ty.size}u, \"fixed array index OOB\");"
                    )
                if is_bptr:
                    elem_c = self._c_val_type(arr_ty.elem)
                    etmp = self._fresh_tmp("setv")
                    self._emit_line(f"{elem_c} {etmp} = {rhs_val};")
                    self._emit_line(
                        f"memcpy({data_expr} + (size_t)({idx_val}) * sizeof({elem_c}), &{etmp}, sizeof({elem_c}));"
                    )
                else:
                    self._emit_line(f"{data_expr}[(size_t)({idx_val})] = {rhs_val};")
                if fa_assign_commit is not None:
                    fa_assign_commit()
                return
            if isinstance(arr_ty, SliceTy):
                if isinstance(stmt.target.target, IdentExpr):
                    svb = self._lookup_var(stmt.target.target.name)
                    assert svb is not None
                    self._emit_unboxed_view_store(svb, arr_ty.elem, idx_val, rhs_val, elide_check=elide)
                    return
                s_val = self._emit_expr(stmt.target.target)
                stmp = self._fresh_tmp("slw")
                self._emit_line(f"{self._c_type(arr_ty)} {stmp} = {s_val};")
                if not elide:
                    self._emit_line(
                        f"zc_rt_check_idx((uint64_t)({idx_val}), (uint64_t){stmp}.len, \"slice index OOB\");"
                    )
                if arr_ty.elem == U8_TY:
                    self._emit_line(f"{stmp}.data[(size_t)({idx_val})] = {rhs_val};")
                else:
                    elem_c = self._c_val_type(arr_ty.elem)
                    etmp = self._fresh_tmp("setv")
                    self._emit_line(f"{elem_c} {etmp} = {rhs_val};")
                    self._emit_line(
                        f"memcpy({stmp}.data + (size_t)({idx_val}) * sizeof({elem_c}), &{etmp}, sizeof({elem_c}));"
                    )
                return
            arr_vb = self._resolve_var_binding(stmt.target.target)
            assert isinstance(arr_ty, VarArrayTy)
            if arr_vb.unboxed_view_mode is not None:
                self._emit_unboxed_view_store(arr_vb, arr_ty.elem, idx_val, rhs_val, elide_check=elide)
                return
            elem_c = self._c_val_type(arr_ty.elem)
            etmp = self._fresh_tmp("setv")
            self._emit_line(f"{elem_c} {etmp} = {rhs_val};")
            arr_ptr = self._var_ptr_expr(arr_vb)
            idx_u32 = self._emit_idx_u32(stmt.target.index, idx_val)
            if arr_vb.is_any_array:
                self._emit_line(f"zc_rt_any_set({arr_ptr}, {idx_u32}, &{etmp});")
                return
            sc_cls = arr_vb.storage.storage_class if arr_vb.storage else StorageClass.LIFO
            if sc_cls == StorageClass.LIFO:
                self._emit_line(f"zc_rt_lifo_set({arr_ptr}, {idx_u32}, &{etmp});")
            elif sc_cls == StorageClass.BIPOLAR:
                self._emit_line(f"zc_rt_bip_set({arr_ptr}, {idx_u32}, &{etmp});")
            elif sc_cls == StorageClass.BIPOLAR_LANE:
                self._emit_line(f"zc_rt_mb_set({arr_ptr}, {idx_u32}, &{etmp});")
            elif sc_cls == StorageClass.RING:
                self._emit_line(f"zc_rt_ring_set_at({arr_ptr}, {idx_u32}, &{etmp});")
            elif sc_cls == StorageClass.PACKED_COMPACT:
                self._emit_line(f"zc_rt_pack_set({arr_ptr}, {idx_u32}, &{etmp});")
            elif sc_cls == StorageClass.VM_LANE:
                self._emit_line(f"zc_rt_vm_set({arr_ptr}, {idx_u32}, &{etmp});")
            return

        if isinstance(stmt.target, IdentExpr):
            vb_lhs = self._lookup_var(stmt.target.name)
            if vb_lhs is not None and isinstance(vb_lhs.ty, FixedArrayTy):
                self._record_var_mutation(vb_lhs.c_name)
                if vb_lhs.is_fixed_array_ptr:
                    elem_c = self._c_val_type(vb_lhs.ty.elem)
                    if self._soa_struct_of(vb_lhs.ty) is not None:
                        self._emit_line(f"(*{vb_lhs.c_name}) = {rhs_val};")
                    else:
                        self._emit_line(
                            f"memcpy({vb_lhs.c_name}, {rhs_val}.data, (size_t){vb_lhs.ty.size}u * sizeof({elem_c}));"
                        )
                    return
                self._emit_line(f"{vb_lhs.c_name} = {rhs_val};")
                return
            if vb_lhs is not None:
                new_rng = (
                    self._eval_guarded_const_range(stmt.value)
                    if is_int_type(vb_lhs.ty)
                    else None
                )
                self._record_var_mutation(vb_lhs.c_name)
                if new_rng is not None:
                    self._guard_state.refine_bound(vb_lhs.c_name, new_rng[0], new_rng[1])
                elif isinstance(vb_lhs.ty, SliceTy):
                    if isinstance(stmt.value, SubSliceExpr):
                        c_st = self._const_int_expr(stmt.value.start)
                        c_en = self._const_int_expr(stmt.value.end)
                        c_sub_l: Optional[int] = None
                        if c_st is not None and c_en is not None and 0 <= c_st <= c_en:
                            c_sub_l = c_en - c_st
                        else:
                            lo_a = self._extract_affine(stmt.value.start)
                            hi_a = self._extract_affine(stmt.value.end)
                            if lo_a is not None and hi_a is not None:
                                sm_a, sc_a = self._aff_add(hi_a, lo_a, -1)
                                if not sm_a and sc_a >= 0:
                                    c_sub_l = sc_a
                        if c_sub_l is not None:
                            self._guard_state.add_min_len(vb_lhs.c_name, c_sub_l)
                            self._guard_state.add_poly_le({f"__len:{vb_lhs.c_name}": 1}, c_sub_l)
                            self._guard_state.add_poly_le({f"__len:{vb_lhs.c_name}": -1}, -c_sub_l)
                    elif isinstance(stmt.value, CallExpr):
                        ct_sl = self.tc.call_targets.get(id(stmt.value))
                        if ct_sl is not None and ct_sl.kind == "builtin" and ct_sl.name in ("slice", "mut_slice") and len(stmt.value.args) == 3:
                            clen = self._const_int_expr(stmt.value.args[2])
                            if clen is not None and clen >= 0:
                                self._guard_state.add_min_len(vb_lhs.c_name, clen)
                                self._guard_state.add_poly_le({f"__len:{vb_lhs.c_name}": 1}, clen)
                                self._guard_state.add_poly_le({f"__len:{vb_lhs.c_name}": -1}, -clen)
            lhs_lval = self._emit_lvalue(stmt.target)
            self._emit_line(f"{lhs_lval} = {rhs_val};")
            return

        # FieldExpr (supports packed structs, direct structs, FixedArray, MutSlice, VarArray, byte-backed FixedArray)
        if isinstance(stmt.target, FieldExpr):
            recv_ty = self.tc.type_of(stmt.target.target)
            if isinstance(recv_ty, StructTy) and self.tc.structs[recv_ty.name].layout == "packed":
                sm = _mangle_ident(recv_ty.name)
                fm = _mangle_ident(stmt.target.field)
                base_ptr, commit_fn = self._acquire_lvalue_ptr(stmt.target.target)
                self._emit_line(f"zc_pset_{sm}_{fm}({base_ptr}, {rhs_val});")
                if commit_fn is not None:
                    commit_fn()
                return
        target_ptr, commit_fn = self._acquire_lvalue_ptr(stmt.target)
        self._emit_line(f"(*({target_ptr})) = {rhs_val};")
        if commit_fn is not None:
            commit_fn()

    def _is_direct_addressable_lvalue(self, expr: Expr) -> bool:
        """True if `expr` is an addressable lvalue path (no packed bitfields, no byte-ptr/VarArray)."""
        if isinstance(expr, IdentExpr):
            vb = self._lookup_var(expr.name)
            if vb is None:
                return False
            if vb.is_fixed_array_byte_ptr or vb.is_any_array or vb.unboxed_view_mode is not None:
                return False
            return True
        if isinstance(expr, FieldExpr):
            fref = self.tc.flags_member_refs.get(id(expr))
            if fref is not None:
                fname, mname, _ = fref
                return f"ZC_FLAG_{_mangle_ident(fname)}_{_mangle_ident(mname)}"
            ic_f = self.tc.ident_ctors.get(id(expr))
            if ic_f is not None:
                return self._emit_nullary_ctor(ic_f.enum_name, ic_f.ctor_name, ic_f.is_option, expr, fbip_reuse)
            recv_ty = self.tc.type_of(expr.target)
            if isinstance(recv_ty, StructTy):
                sinfo = self.tc.structs.get(recv_ty.name)
                if sinfo is not None and sinfo.layout == "packed":
                    return False
                return self._is_direct_addressable_lvalue(expr.target)
            return False
        if isinstance(expr, IndexExpr):
            arr_ty = self.tc.type_of(expr.target)
            if isinstance(arr_ty, FixedArrayTy) and self._soa_struct_of(arr_ty) is None:
                return self._is_direct_addressable_lvalue(expr.target)
            return False
        return False

    def _emit_lvalue(self, target: Expr) -> str:
        if isinstance(target, IdentExpr):
            vb = self._lookup_var(target.name)
            assert vb is not None
            return f"(*{vb.c_name})" if vb.is_pointer_param else vb.c_name
        if isinstance(target, FieldExpr):
            if isinstance(target.target, (IdentExpr, FieldExpr, IndexExpr)):
                base = self._emit_lvalue(target.target)
            else:
                base = self._emit_expr(target.target)
            return f"({base}).{_mangle_ident(target.field)}"
        if isinstance(target, IndexExpr):
            arr_ty = self.tc.type_of(target.target)
            if isinstance(arr_ty, FixedArrayTy):
                idx_val = self._emit_expr(target.index)
                elide = self._can_elide_bounds_check(target.target, target.index, width=1)
                if not elide:
                    self._emit_line(
                        f"zc_rt_check_idx((uint64_t)({idx_val}), {arr_ty.size}u, \"fixed array index OOB\");"
                    )
                if isinstance(target.target, IdentExpr):
                    vb = self._lookup_var(target.target.name)
                    assert vb is not None
                    data_expr = vb.c_name if vb.is_fixed_array_ptr else f"{vb.c_name}.data"
                elif self._is_cimport_raw_array_field(target.target):
                    data_expr = f"({self._emit_lvalue(target.target)})"
                else:
                    data_expr = f"({self._emit_lvalue(target.target)}).data"
                return f"({data_expr})[(size_t)({idx_val})]"
        raise ZcError.single(
            code="E6001",
            message="unsupported lvalue target in C11 emission",
            span=target.span,
        )

    def _resolve_var_binding(self, expr: Expr) -> _VarBinding:
        if isinstance(expr, IdentExpr):
            vb = self._lookup_var(expr.name)
            if vb is not None:
                return vb
        raise ZcError.single(
            code="E6001",
            message="VarArray operation target must be a bound variable",
            span=expr.span,
        )

    @staticmethod
    def _var_ptr_expr(vb: _VarBinding) -> str:
        return vb.c_name if vb.is_pointer_param else f"&{vb.c_name}"

    # ------------------------------------------------------------------
    # Expressions
    # ------------------------------------------------------------------

    def _emit_expr(
        self, expr: Expr, *, fbip_reuse: Optional[Tuple[str, str]] = None
    ) -> str:
        if isinstance(expr, LitExpr):
            if expr.kind in ("int", "byte"):
                assert isinstance(expr.value, int)
                ty = self.tc.type_of(expr)
                return self._emit_int_lit_c(expr.value, ty)
            if expr.kind == "float":
                assert isinstance(expr.value, str)
                ty = self.tc.type_of(expr)
                if ty == F32_TY:
                    return f"{expr.value}f"
                return expr.value
            if expr.kind == "bool":
                return "true" if expr.value else "false"
            if expr.kind == "str":
                assert isinstance(expr.value, str)
                return _c_string_literal(expr.value)
            if expr.kind == "unit":
                return "0u"

        if isinstance(expr, BytesLitExpr):
            ty = self.tc.type_of(expr)
            bname = self._intern_bytes_literal(expr.value)
            if isinstance(ty, FixedArrayTy):
                c_ty = self._c_val_type(ty)
                tmp = self._fresh_tmp("bfarr")
                self._emit_line(f"{c_ty} {tmp};")
                if len(expr.value) > 0:
                    self._emit_line(f"memcpy({tmp}.data, {bname}, (size_t){len(expr.value)}u);")
                return tmp
            assert isinstance(ty, SliceTy)
            c_ty = self._c_type(ty)
            typed_init = f", .typed = {bname}" if self._slice_has_typed_field(U8_TY) else ""
            tmp = self._fresh_tmp("bsl")
            self._emit_line(
                f"{c_ty} {tmp} = {{ .data = {bname}{typed_init}, .len = {len(expr.value)}u }};"
            )
            return tmp

        if isinstance(expr, StateTransitionExpr):
            return "0u"

        if isinstance(expr, IdentExpr):
            ic = self.tc.ident_ctors.get(id(expr))
            if ic is not None:
                return self._emit_nullary_ctor(ic.enum_name, ic.ctor_name, ic.is_option, expr, fbip_reuse)
            vb = self._lookup_var(expr.name)
            if vb is None:
                if expr.name in self.tc.consts:
                    cinfo = self.tc.consts[expr.name]
                    if cinfo.const_int is not None:
                        return self._emit_int_lit_c(cinfo.const_int, cinfo.ty)
                    return self._emit_expr(cinfo.ast_node.init)
                if expr.name in self.tc.tables:
                    return f"(&zc_tbl_{_mangle_ident(expr.name)})"
                if expr.name in self.tc.incremental_views or expr.name in self.tc.phases:
                    return "0u"
            assert vb is not None, f"unresolved var {expr.name}"
            if isinstance(vb.ty, FixedArrayTy) and vb.is_fixed_array_ptr:
                if self._soa_struct_of(vb.ty) is not None:
                    return f"(*{vb.c_name})"
                c_ty = self._c_val_type(vb.ty)
                elem_c = self._c_val_type(vb.ty.elem)
                tmp = self._fresh_tmp("fval")
                self._emit_line(f"{c_ty} {tmp};")
                self._emit_line(
                    f"memcpy({tmp}.data, {vb.c_name}, (size_t){vb.ty.size}u * sizeof({elem_c}));"
                )
                return tmp
            return f"(*{vb.c_name})" if vb.is_pointer_param else vb.c_name

        if isinstance(expr, PathExpr):
            fref = self.tc.flags_member_refs.get(id(expr))
            if fref is not None:
                fname, mname, _ = fref
                return f"ZC_FLAG_{_mangle_ident(fname)}_{_mangle_ident(mname)}"
            ic = self.tc.ident_ctors.get(id(expr))
            assert ic is not None
            return self._emit_nullary_ctor(ic.enum_name, ic.ctor_name, ic.is_option, expr, fbip_reuse)

        if isinstance(expr, Block):
            return self._emit_block_expr(
                expr,
                expect_unit=is_unit_or_void(self.tc.type_of(expr)),
                is_region=False,
                fbip_reuse=fbip_reuse,
            )

        if isinstance(expr, RegionExpr):
            return self._emit_block_expr(
                expr.body,
                expect_unit=is_unit_or_void(self.tc.type_of(expr)),
                is_region=True,
                fbip_reuse=fbip_reuse,
            )

        if isinstance(expr, RawBlockExpr):
            return self._emit_block_expr(
                expr.body,
                expect_unit=is_unit_or_void(self.tc.type_of(expr)),
                is_region=False,
                fbip_reuse=fbip_reuse,
            )

        if isinstance(expr, SizeofExpr):
            sz_ty = self.tc.sizeof_types[id(expr)]
            return f"((uint64_t)sizeof({self._c_val_type(sz_ty)}))"

        if isinstance(expr, ChainedCmpExpr):
            res_tmp = self._fresh_tmp("chcmp")
            self._emit_line(f"bool {res_tmp} = false;")
            prev_ty = self.tc.type_of(expr.operands[0])
            prev_val = self._emit_expr(expr.operands[0])
            prev_tmp = self._fresh_tmp("cho")
            self._emit_line(f"{self._c_val_type(prev_ty)} {prev_tmp} = {prev_val};")
            open_ifs = 0
            saved_gs: Optional[_GuardState] = None
            cond_mut_c: Set[str] = set()
            try:
                for k, op in enumerate(expr.ops):
                    if k > 0:
                        if saved_gs is None:
                            saved_gs = self._guard_state
                            self._guard_state = saved_gs.copy()
                            self._mutated_c_names_stack.append(cond_mut_c)
                        self._emit_line(f"if ({res_tmp}) {{")
                        self._indent += 1
                        open_ifs += 1
                    next_ty = self.tc.type_of(expr.operands[k + 1])
                    next_val = self._emit_expr(expr.operands[k + 1])
                    next_tmp = self._fresh_tmp("cho")
                    self._emit_line(f"{self._c_val_type(next_ty)} {next_tmp} = {next_val};")
                    cmp_c = self._emit_cmp_c_expr(op, prev_tmp, prev_ty, next_tmp, next_ty)
                    self._emit_line(f"{res_tmp} = {_strip_outer_parens(cmp_c)};")
                    prev_tmp = next_tmp
                    prev_ty = next_ty
            finally:
                if saved_gs is not None:
                    self._mutated_c_names_stack.pop()
                    self._guard_state = saved_gs
                    for mc in cond_mut_c:
                        self._record_var_mutation(mc)
            for _ in range(open_ifs):
                self._indent -= 1
                self._emit_line("}")
            return res_tmp

        if isinstance(expr, TernaryExpr):
            res_ty = self.tc.type_of(expr)
            res_c = self._c_val_type(res_ty)
            suf = self._scalar_select_suffix(res_ty)
            def _is_cheap_pure_branch(e: Expr) -> bool:
                if isinstance(e, (LitExpr, IdentExpr)):
                    return True
                if isinstance(e, UnaryExpr):
                    return _is_cheap_pure_branch(e.operand)
                if isinstance(e, CastExpr):
                    return _is_cheap_pure_branch(e.expr)
                if isinstance(e, BinExpr) and e.op not in ("/", "%", "&&", "||", "??"):
                    return _is_cheap_pure_branch(e.left) and _is_cheap_pure_branch(e.right)
                return False
            c_val = self._emit_expr(expr.cond)
            tc_tmp = self._fresh_tmp("terc")
            self._emit_line(f"bool {tc_tmp} = {_strip_outer_parens(c_val)};")
            if suf is not None and _is_cheap_pure_branch(expr.then_expr) and _is_cheap_pure_branch(expr.else_expr):
                t_val = self._emit_expr(expr.then_expr)
                e_val = self._emit_expr(expr.else_expr)
                ta_tmp = self._fresh_tmp("tera")
                tb_tmp = self._fresh_tmp("terb")
                self._emit_line(f"{res_c} {ta_tmp} = {t_val};")
                self._emit_line(f"{res_c} {tb_tmp} = {e_val};")
                return f"zc_rt_select_{suf}({tc_tmp}, {ta_tmp}, {tb_tmp})"
            res_tmp = self._fresh_tmp("ter")
            self._emit_line(f"{res_c} {res_tmp};")
            self._emit_line(f"if ({tc_tmp}) {{")
            self._indent += 1
            self._emit_line(f"{res_tmp} = {self._emit_expr(expr.then_expr)};")
            self._indent -= 1
            self._emit_line("} else {")
            self._indent += 1
            self._emit_line(f"{res_tmp} = {self._emit_expr(expr.else_expr)};")
            self._indent -= 1
            self._emit_line("}")
            return res_tmp

        if isinstance(expr, UnaryExpr):
            ty = self.tc.type_of(expr)
            if (
                expr.op == "-"
                and isinstance(expr.operand, LitExpr)
                and expr.operand.kind in ("int", "byte")
                and isinstance(expr.operand.value, int)
            ):
                return self._emit_int_lit_c(-expr.operand.value, ty)
            op_val = self._emit_expr(expr.operand)
            if expr.op == "-":
                if isinstance(ty, PrimTy):
                    ii = parse_int_prim_name(ty.name)
                    if ii is not None:
                        signed, width = ii
                        c_ty = self._c_type(ty)
                        if width == 32:
                            return f"(({c_ty})(0u - (uint32_t)({op_val})))"
                        if width == 64:
                            return f"(({c_ty})(0ULL - (uint64_t)({op_val})))"
                        u_neg = f"(0ULL - (uint64_t)({op_val}))"
                        if signed:
                            return f"(({c_ty})zc_rt_sext_i64({u_neg}, {width}u))"
                        return f"(({c_ty})zc_rt_mask_u64({u_neg}, {width}u))"
                if ty == F32_TY:
                    return f"(-((float)({op_val})))"
                if ty == F64_TY:
                    return f"(-((double)({op_val})))"
                return f"(-(int64_t)({op_val}))"
            if expr.op == "~":
                if isinstance(ty, FlagsTy):
                    c_ty = self._c_type(ty)
                    ii = parse_int_prim_name(ty.underlying.name)
                    assert ii is not None
                    _, width = ii
                    if width in (8, 16, 32):
                        return f"(({c_ty})(~(uint32_t)({op_val})))"
                    if width == 64:
                        return f"(({c_ty})(~(uint64_t)({op_val})))"
                    return f"(({c_ty})zc_rt_mask_u64(~(uint64_t)({op_val}), {width}u))"
                if isinstance(ty, PrimTy):
                    ii = parse_int_prim_name(ty.name)
                    if ii is not None:
                        signed, width = ii
                        c_ty = self._c_type(ty)
                        if width == 32:
                            return f"(({c_ty})(~(uint32_t)({op_val})))"
                        if width == 64:
                            return f"(({c_ty})(~(uint64_t)({op_val})))"
                        u_not = f"(~(uint64_t)({op_val}))"
                        if signed:
                            return f"(({c_ty})zc_rt_sext_i64({u_not}, {width}u))"
                        return f"(({c_ty})zc_rt_mask_u64({u_not}, {width}u))"
                return f"((int64_t)(~(uint64_t)({op_val})))"
            return f"(!{_paren_operand(op_val)})"

        if isinstance(expr, BinExpr):
            if expr.op == "??":
                opt_ty = self.tc.type_of(expr.left)
                res_ty = self.tc.type_of(expr)
                assert isinstance(opt_ty, OptionTy)
                opt_val = self._emit_expr(expr.left)
                opt_tmp = self._fresh_tmp("ncopt")
                self._emit_line(f"{self._c_val_type(opt_ty)} {opt_tmp} = {opt_val};")
                res_tmp = self._fresh_tmp("ncres")
                self._emit_line(f"{self._c_val_type(res_ty)} {res_tmp};")
                self._emit_line(f"if ({opt_tmp}.is_some) {{")
                self._indent += 1
                self._emit_line(f"{res_tmp} = {opt_tmp}.val;")
                self._indent -= 1
                self._emit_line("} else {")
                self._indent += 1
                saved_gs = self._guard_state
                self._guard_state = saved_gs.copy()
                self._mutated_c_names_stack.append(set())
                try:
                    rhs_val = self._emit_expr(expr.right)
                    self._emit_line(f"{res_tmp} = {rhs_val};")
                finally:
                    rhs_mut_c = self._mutated_c_names_stack.pop()
                    self._guard_state = saved_gs
                    for mc in rhs_mut_c:
                        self._record_var_mutation(mc)
                self._indent -= 1
                self._emit_line("}")
                return res_tmp
            if expr.op in ("&&", "||"):
                def _is_pure_simple_bool(e: Expr) -> bool:
                    if isinstance(e, (LitExpr, IdentExpr)):
                        return True
                    if isinstance(e, UnaryExpr):
                        return _is_pure_simple_bool(e.operand)
                    if isinstance(e, CastExpr):
                        return _is_pure_simple_bool(e.expr)
                    if isinstance(e, BinExpr) and e.op not in ("/", "%", "??"):
                        return _is_pure_simple_bool(e.left) and _is_pure_simple_bool(e.right)
                    return False
                if _is_pure_simple_bool(expr.right):
                    lhs = self._emit_expr(expr.left)
                    saved_gs = self._guard_state
                    rhs_gs = saved_gs.copy()
                    self._extract_cond_facts(expr.left, expr.op == "&&", rhs_gs)
                    self._guard_state = rhs_gs
                    try:
                        rhs = self._emit_expr(expr.right)
                    finally:
                        self._guard_state = saved_gs
                    return f"({_paren_operand(lhs)} {expr.op} {_paren_operand(rhs)})"
                res_tmp = self._fresh_tmp("sc")
                lhs = self._emit_expr(expr.left)
                self._emit_line(f"bool {res_tmp} = {_strip_outer_parens(lhs)};")
                if expr.op == "&&":
                    self._emit_line(f"if ({res_tmp}) {{")
                else:
                    self._emit_line(f"if (!{res_tmp}) {{")
                self._indent += 1
                saved_gs = self._guard_state
                rhs_gs = saved_gs.copy()
                self._extract_cond_facts(expr.left, expr.op == "&&", rhs_gs)
                self._guard_state = rhs_gs
                self._mutated_c_names_stack.append(set())
                try:
                    rhs = self._emit_expr(expr.right)
                    self._emit_line(f"{res_tmp} = {_strip_outer_parens(rhs)};")
                finally:
                    rhs_mut_c = self._mutated_c_names_stack.pop()
                    self._guard_state = saved_gs
                    for mc in rhs_mut_c:
                        self._record_var_mutation(mc)
                self._indent -= 1
                self._emit_line("}")
                return res_tmp
            if (
                expr.op in ("<", "<=", ">", ">=")
                and self.tc.type_of(expr.left) == I64_TY
                and self.tc.type_of(expr.right) == I64_TY
            ):
                add_side: Optional[str] = None
                if isinstance(expr.left, BinExpr) and expr.left.op == "+":
                    add_side = "left"
                elif isinstance(expr.right, BinExpr) and expr.right.op == "+":
                    add_side = "right"
                if add_side is not None:
                    add_e = expr.left if add_side == "left" else expr.right
                    other_e = expr.right if add_side == "left" else expr.left
                    assert isinstance(add_e, BinExpr)
                    lr = self._eval_guarded_const_range(add_e.left)
                    rr = self._eval_guarded_const_range(add_e.right)
                    if (
                        lr is not None
                        and rr is not None
                        and lr[0] >= 0
                        and rr[0] >= 0
                        and not self._is_nonneg_nonoverflowing_add(add_e)
                    ):
                        # Since 0 <= a, b <= INT64_MAX, (uint64_t)a + (uint64_t)b <= 2^64 - 2 (ZERO overflow/UB!)
                        other_ml = self._match_arr_len_minus_k(other_e)
                        orng = self._eval_guarded_const_range(other_e)
                        other_nonneg = (other_ml is not None and other_ml[1] == 0) or (
                            orng is not None and orng[0] >= 0
                        )
                        if add_side == "left":
                            a_val = self._emit_expr(add_e.left)
                            b_val = self._emit_expr(add_e.right)
                            r_val = self._emit_expr(other_e)
                            cmp_op = expr.op
                        else:
                            r_val = self._emit_expr(other_e)
                            a_val = self._emit_expr(add_e.left)
                            b_val = self._emit_expr(add_e.right)
                            cmp_op = {"<": ">", "<=": ">=", ">": "<", ">=": "<="}[expr.op]
                        sum_u = f"((uint64_t){_paren_operand(a_val)} + (uint64_t){_paren_operand(b_val)})"
                        if other_nonneg:
                            return f"({sum_u} {cmp_op} (uint64_t){_paren_operand(r_val)})"
                        rtmp = self._fresh_tmp("cmpr")
                        self._emit_line(f"int64_t {rtmp} = {r_val};")
                        if cmp_op in ("<", "<="):
                            return f"(({rtmp} >= INT64_C(0)) && ({sum_u} {cmp_op} (uint64_t){rtmp}))"
                        return f"(({rtmp} < INT64_C(0)) || ({sum_u} {cmp_op} (uint64_t){rtmp}))"
            res_ty = self.tc.type_of(expr)
            fast_divmod = self._try_emit_nonneg_pow2_divmod(
                expr.op, expr.left, expr.right, res_ty
            )
            if fast_divmod is not None:
                return fast_divmod
            lhs = self._emit_expr(expr.left)
            rhs = self._emit_expr(expr.right)
            if expr.op in ("==", "!=", "<", "<=", ">", ">="):
                return self._emit_cmp_c_expr(
                    expr.op, lhs, self.tc.type_of(expr.left), rhs, self.tc.type_of(expr.right)
                )
            return self._emit_bin_c_expr(expr.op, lhs, rhs, res_ty)

        if isinstance(expr, CastExpr):
            val = self._emit_expr(expr.expr)
            src_ty = self.tc.type_of(expr.expr)
            dst_ty = self.tc.type_of(expr)
            eff_src_ty = src_ty
            if isinstance(src_ty, FlagsTy):
                eff_src_ty = src_ty.underlying
            elif isinstance(src_ty, EnumTy) and self._enum_is_int_backed(src_ty.name):
                u_t = self.tc.enums[src_ty.name].underlying_type
                assert u_t is not None
                eff_src_ty = u_t
            c_t = self._c_type(dst_ty)
            if isinstance(dst_ty, FlagsTy):
                ii = parse_int_prim_name(dst_ty.underlying.name)
                assert ii is not None
                _, width = ii
                if width in (8, 16, 32, 64):
                    return f"(({c_t})({val}))"
                return f"(({c_t})zc_rt_mask_u64((uint64_t)({val}), {width}u))"
            if isinstance(dst_ty, EnumTy) and self._enum_is_int_backed(dst_ty.name):
                return f"(({c_t})({val}))"
            if isinstance(dst_ty, PrimTy) and dst_ty.name == "bool":
                return f"(({val}) != 0)"
            if is_int_type(dst_ty):
                assert isinstance(dst_ty, PrimTy)
                ii = parse_int_prim_name(dst_ty.name)
                assert ii is not None
                signed, width = ii
                if isinstance(eff_src_ty, PrimTy) and eff_src_ty.name == "bool":
                    if signed and width == 1:
                        return f"(({c_t})(({val}) ? -1 : 0))"
                    return f"(({c_t})(({val}) ? 1 : 0))"
                if is_float_type(eff_src_ty):
                    return self._normalize_int_c(f"(({c_t})({val}))", dst_ty)
                if is_int_type(eff_src_ty):
                    if width in (8, 16, 32, 64):
                        if signed and is_unsigned_int_type(eff_src_ty):
                            src_ii = parse_int_prim_name(eff_src_ty.name) if isinstance(eff_src_ty, PrimTy) else None
                            if src_ii is not None and src_ii[1] < width:
                                return f"(({c_t})({val}))"
                            return f"(({c_t})zc_rt_sext_i64((uint64_t)({val}), {width}u))"
                        return f"(({c_t})({val}))"
                    if signed:
                        return f"(({c_t})zc_rt_sext_i64((uint64_t)({val}), {width}u))"
                    return f"(({c_t})zc_rt_mask_u64((uint64_t)({val}), {width}u))"
            return f"(({c_t})({val}))"

        if isinstance(expr, TupleExpr):
            ty = self.tc.type_of(expr)
            c_ty = self._c_val_type(ty)
            assert isinstance(ty, TupleTy)
            elems = [
                self._emit_vararray_as_any(e, invalidate_src=True)
                if isinstance(et, VarArrayTy)
                else (
                    self._emit_buf_as_slice(e, et)
                    if isinstance(et, SliceTy)
                    else self._emit_expr(e)
                )
                for e, et in zip(expr.elems, ty.elems)
            ]
            tmp = self._fresh_tmp("tup")
            inits = ", ".join(f".f{i} = {v}" for i, v in enumerate(elems))
            self._emit_line(f"{c_ty} {tmp} = {{ {inits} }};")
            return tmp

        if isinstance(expr, TupleIndexExpr):
            tval = self._emit_expr(expr.target)
            return f"({tval}).f{expr.index}"

        if isinstance(expr, StructLitExpr):
            ty = self.tc.type_of(expr)
            assert isinstance(ty, StructTy)
            sinfo = self.tc.structs[ty.name]
            eval_map: Dict[str, str] = {}
            for fname, fexpr in expr.fields:
                fty = sinfo.field_map[fname].ty
                if isinstance(fty, VarArrayTy):
                    fval = self._emit_vararray_as_any(fexpr, invalidate_src=True)
                elif isinstance(fty, SliceTy):
                    fval = self._emit_buf_as_slice(fexpr, fty)
                else:
                    fval = self._emit_expr(fexpr)
                ftmp = self._fresh_tmp("sf")
                self._emit_line(f"{self._c_val_type(fty)} {ftmp} = {fval};")
                eval_map[fname] = ftmp
            sm = _mangle_ident(sinfo.name)
            cname = f"ZcStruct_{sm}"
            tmp = self._fresh_tmp("st")
            if sinfo.layout == "packed":
                self._emit_line(f"{cname} {tmp};")
                self._emit_line(f"memset(&{tmp}, 0, sizeof({tmp}));")
                for f in sinfo.fields:
                    self._emit_line(f"zc_pset_{sm}_{_mangle_ident(f.name)}(&{tmp}, {eval_map[f.name]});")
                return tmp
            inits = ", ".join(
                f".{_mangle_ident(f.name)} = {eval_map[f.name]}" for f in sinfo.fields
            )
            self._emit_line(f"{cname} {tmp} = {{ {inits} }};")
            return tmp

        if isinstance(expr, TryExpr):
            inner_ty = self.tc.type_of(expr.expr)
            inner_val = self._emit_expr(expr.expr)
            try_tmp = self._fresh_tmp("try")
            self._emit_line(f"{self._c_val_type(inner_ty)} {try_tmp} = {inner_val};")
            if self._type_contains_vararray(inner_ty) and not isinstance(inner_ty, VarArrayTy):
                self._emit_invalidate_opt_res_vararray(expr.expr, inner_ty)
            ret_c = self._c_type(self._cur_ret_type)
            if isinstance(inner_ty, ResultTy):
                self._emit_line(f"if (ZC_RT_UNLIKELY(!{try_tmp}.is_ok)) {{")
                self._indent += 1
                rtmp = self._fresh_tmp("try_err")
                self._emit_line(f"{ret_c} {rtmp};")
                self._emit_line(f"memset(&{rtmp}, 0, sizeof({rtmp}));")
                self._emit_line(f"{rtmp}.is_ok = false;")
                if not is_unit_or_void(inner_ty.err):
                    self._emit_line(f"{rtmp}.u.err = {try_tmp}.u.err;")
                self._emit_all_cleanups_to_fn_root()
                self._emit_line(f"return {rtmp};")
                self._indent -= 1
                self._emit_line("}")
                if is_unit_or_void(inner_ty.ok):
                    return "0u"
                return f"({try_tmp}).u.ok"
            assert isinstance(inner_ty, OptionTy)
            self._emit_line(f"if (ZC_RT_UNLIKELY(!{try_tmp}.is_some)) {{")
            self._indent += 1
            rtmp = self._fresh_tmp("try_none")
            self._emit_line(f"{ret_c} {rtmp};")
            self._emit_line(f"memset(&{rtmp}, 0, sizeof({rtmp}));")
            self._emit_line(f"{rtmp}.is_some = false;")
            self._emit_all_cleanups_to_fn_root()
            self._emit_line(f"return {rtmp};")
            self._indent -= 1
            self._emit_line("}")
            if is_unit_or_void(inner_ty.elem):
                return "0u"
            return f"({try_tmp}).val"

        if isinstance(expr, FieldExpr):
            fref = self.tc.flags_member_refs.get(id(expr))
            if fref is not None:
                fname, mname, _ = fref
                return f"ZC_FLAG_{_mangle_ident(fname)}_{_mangle_ident(mname)}"
            ic_f = self.tc.ident_ctors.get(id(expr))
            if ic_f is not None:
                return self._emit_nullary_ctor(ic_f.enum_name, ic_f.ctor_name, ic_f.is_option, expr, fbip_reuse)
            recv_ty = self.tc.type_of(expr.target)
            if isinstance(recv_ty, TableRefTy):
                return self._emit_expr(expr.target)
            if isinstance(recv_ty, RowViewTy):
                rv_val = self._emit_expr(expr.target)
                cid = self._table_col_ids[(recv_ty.table_name, recv_ty.state_name, expr.field)]
                tm = _mangle_ident(recv_ty.table_name)
                return f"zc_tbl_{tm}_get_col_{cid}(({rv_val}).tbl, ({rv_val}).state, ({rv_val}).dense_idx)"
            if expr.field == "len" and isinstance(recv_ty, (FixedArrayTy, SliceTy, VarArrayTy)):
                if isinstance(recv_ty, FixedArrayTy):
                    return f"INT64_C({recv_ty.size})"
                if isinstance(expr.target, BytesLitExpr):
                    return f"INT64_C({len(expr.target.value)})"
                if isinstance(recv_ty, SliceTy):
                    if isinstance(expr.target, IdentExpr):
                        vb_sl = self._lookup_var(expr.target.name)
                        fh_len = self._get_fn_hoisted_slice(vb_sl.c_name) if vb_sl is not None else None
                        if fh_len is not None:
                            return fh_len[1]
                    s_val = self._emit_expr(expr.target)
                    return f"((int64_t)({s_val}).len)"
                arr_vb = self._resolve_var_binding(expr.target)
                if arr_vb.unboxed_view_mode is not None:
                    return f"((int64_t){arr_vb.c_name}.len)"
                arr_ptr = self._var_ptr_expr(arr_vb)
                sc_cls = arr_vb.storage.storage_class if arr_vb.storage else StorageClass.LIFO
                if arr_vb.is_any_array:
                    return f"((int64_t)zc_rt_any_len({arr_ptr}))"
                fn_map = {
                    StorageClass.LIFO: "zc_rt_lifo_len",
                    StorageClass.BIPOLAR: "zc_rt_bip_len",
                    StorageClass.BIPOLAR_LANE: "zc_rt_mb_len",
                    StorageClass.RING: "zc_rt_ring_len",
                    StorageClass.PACKED_COMPACT: "zc_rt_pack_len",
                    StorageClass.VM_LANE: "zc_rt_vm_len",
                }
                return f"((int64_t){fn_map[sc_cls]}({arr_ptr}))"
            if isinstance(expr.target, IndexExpr):
                arr_ty = self.tc.type_of(expr.target.target)
                if self._soa_struct_of(arr_ty) is not None:
                    assert isinstance(arr_ty, FixedArrayTy)
                    idx_val = self._emit_expr(expr.target.index)
                    elide = self._can_elide_bounds_check(expr.target.target, expr.target.index, width=1)
                    if isinstance(expr.target.target, IdentExpr):
                        vb = self._lookup_var(expr.target.target.name)
                        assert vb is not None
                        h_soa = self._hoisted_soa_fields.get((expr.target.target.name, expr.field))
                        if h_soa is not None and h_soa.var_c_name == vb.c_name:
                            if id(expr.target) not in h_soa.unchecked_node_ids and not elide:
                                self._emit_line(
                                    f"zc_rt_check_idx((uint64_t)({idx_val}), {arr_ty.size}u, \"fixed array index OOB\");"
                                )
                            return f"{h_soa.ptr_c}[(size_t)({idx_val})]"
                        if not elide:
                            self._emit_line(
                                f"zc_rt_check_idx((uint64_t)({idx_val}), {arr_ty.size}u, \"fixed array index OOB\");"
                            )
                        fm = _mangle_ident(expr.field)
                        sep = "->" if vb.is_fixed_array_ptr else "."
                        return f"{vb.c_name}{sep}{fm}[(size_t)({idx_val})]"
                    if not elide:
                        self._emit_line(
                            f"zc_rt_check_idx((uint64_t)({idx_val}), {arr_ty.size}u, \"fixed array index OOB\");"
                        )
                    fm = _mangle_ident(expr.field)
                    tval = self._emit_expr(expr.target.target)
                    ttmp = self._fresh_tmp("soat")
                    self._emit_line(f"{self._c_val_type(arr_ty)} {ttmp} = {tval};")
                    return f"{ttmp}.{fm}[(size_t)({idx_val})]"
            if isinstance(recv_ty, StructTy) and self.tc.structs[recv_ty.name].layout == "packed":
                sm = _mangle_ident(recv_ty.name)
                fm = _mangle_ident(expr.field)
                if isinstance(expr.target, IdentExpr):
                    vb = self._lookup_var(expr.target.name)
                    if vb is not None:
                        return f"zc_pget_{sm}_{fm}({self._var_ptr_expr(vb)})"
                tval = self._emit_expr(expr.target)
                ttmp = self._fresh_tmp("pkr")
                self._emit_line(f"{self._c_val_type(recv_ty)} {ttmp} = {tval};")
                return f"zc_pget_{sm}_{fm}(&{ttmp})"
            if self._is_cimport_raw_array_field(expr):
                fty = self.tc.type_of(expr)
                assert isinstance(fty, FixedArrayTy)
                lv = self._emit_lvalue(expr)
                tmp = self._fresh_tmp("cfarr")
                self._emit_line(f"{self._c_val_type(fty)} {tmp};")
                self._emit_line(f"memcpy({tmp}.data, ({lv}), sizeof({tmp}.data));")
                return tmp
            tval = self._emit_expr(expr.target)
            return f"({tval}).{_mangle_ident(expr.field)}"

        if isinstance(expr, ArrayRepeatExpr):
            ty = self.tc.type_of(expr)
            assert isinstance(ty, FixedArrayTy)
            c_ty = self._c_val_type(ty)
            elem_c = self._c_val_type(ty.elem)
            tmp = self._fresh_tmp("farr")
            self._emit_line(f"{c_ty} {tmp};")
            soa_sinfo = self._soa_struct_of(ty)
            if soa_sinfo is not None:
                if (isinstance(expr.value, StructLitExpr) and all(self._is_zero_lit_expr(fe) for _, fe in expr.value.fields)) or self._is_zero_lit_expr(expr.value):
                    self._emit_line(f"memset(&{tmp}, 0, sizeof({tmp}));")
                else:
                    val = self._emit_expr(expr.value)
                    vtmp = self._fresh_tmp("rval")
                    ri = self._fresh_tmp("ri")
                    self._emit_line(f"{elem_c} {vtmp} = {val};")
                    assigns = " ".join(
                        f"{tmp}.{_mangle_ident(f.name)}[{ri}] = {vtmp}.{_mangle_ident(f.name)};"
                        for f in soa_sinfo.fields
                    )
                    self._emit_line(f"for (size_t {ri} = 0u; {ri} < {ty.size}u; ++{ri}) {{ {assigns} }}")
                return tmp
            if self._is_zero_lit_expr(expr.value):
                self._emit_line(f"memset({tmp}.data, 0, sizeof({tmp}.data));")
            else:
                val = self._emit_expr(expr.value)
                vtmp = self._fresh_tmp("rval")
                ri = self._fresh_tmp("ri")
                self._emit_line(f"{elem_c} {vtmp} = {val};")
                self._emit_line(
                    f"for (size_t {ri} = 0u; {ri} < {ty.size}u; ++{ri}) {{ {tmp}.data[{ri}] = {vtmp}; }}"
                )
            return tmp

        if isinstance(expr, ArrayFillExpr):
            ty = self.tc.type_of(expr)
            assert isinstance(ty, FixedArrayTy)
            plan = self.tc.array_init_plans[id(expr)]
            c_ty = self._c_val_type(ty)
            tmp = self._fresh_tmp("farr")
            self._emit_line(f"{c_ty} {tmp};")
            soa_sinfo = self._soa_struct_of(ty)
            if soa_sinfo is not None:
                self._emit_array_fill_into(plan, tmp, ty, soa_sinfo=soa_sinfo, c_name=tmp)
            else:
                self._emit_array_fill_into(plan, f"{tmp}.data", ty, is_byte_ptr=False)
            return tmp

        if isinstance(expr, RangeExpr):
            ty = self.tc.type_of(expr)
            c_ty = self._c_val_type(ty)
            sv = self._emit_expr(expr.start)
            ev = self._emit_expr(expr.end)
            tmp = self._fresh_tmp("rng")
            self._emit_line(f"{c_ty} {tmp} = {{ .start = {sv}, .end = {ev} }};")
            return tmp

        if isinstance(expr, VarArrayLitExpr):
            return self._emit_vararray_as_any(expr, invalidate_src=True)

        if isinstance(expr, ArrayLitExpr):
            ty = self.tc.type_of(expr)
            if isinstance(ty, VarArrayTy):
                return self._emit_vararray_as_any(expr, invalidate_src=True)
            assert isinstance(ty, FixedArrayTy)
            c_ty = self._c_val_type(ty)
            tmp = self._fresh_tmp("farr")
            soa_sinfo = self._soa_struct_of(ty)
            if soa_sinfo is not None:
                elem_c = self._c_val_type(ty.elem)
                self._emit_line(f"{c_ty} {tmp};")
                self._emit_line(f"memset(&{tmp}, 0, sizeof({tmp}));")
                for idx_e, el in enumerate(expr.elems):
                    ev = self._emit_expr(el)
                    etmp = self._fresh_tmp("soael")
                    self._emit_line(f"{elem_c} {etmp} = {ev};")
                    for f in soa_sinfo.fields:
                        fm = _mangle_ident(f.name)
                        self._emit_line(f"{tmp}.{fm}[{idx_e}u] = {etmp}.{fm};")
                return tmp
            ev_list = [self._emit_expr(el) for el in expr.elems]
            self._emit_line(f"{c_ty} {tmp} = {{ .data = {{ " + ", ".join(ev_list) + " } };")
            return tmp

        if isinstance(expr, IndexExpr):
            if (
                isinstance(expr.target, IdentExpr)
                and expr.target.name in self._contracted_temp_scalars
            ):
                return self._contracted_temp_scalars[expr.target.name]
            idx_val = self._emit_expr(expr.index)
            arr_ty = self.tc.type_of(expr.target)
            elide = self._can_elide_bounds_check(expr.target, expr.index, width=1)
            if isinstance(expr.target, IdentExpr) and expr.target.name in self._hoisted_arrays:
                h = self._hoisted_arrays[expr.target.name]
                vb_chk = self._lookup_var(expr.target.name)
                if vb_chk is not None and vb_chk.c_name == h.var_c_name:
                    return self._emit_hoisted_load(h, idx_val, id(expr), elide_check=elide)
            if isinstance(arr_ty, FixedArrayTy):
                soa_sinfo = self._soa_struct_of(arr_ty)
                if soa_sinfo is not None:
                    if not elide:
                        self._emit_line(
                            f"zc_rt_check_idx((uint64_t)({idx_val}), {arr_ty.size}u, \"fixed array index OOB\");"
                        )
                    elem_c = self._c_val_type(arr_ty.elem)
                    out = self._fresh_tmp("soar")
                    if isinstance(expr.target, IdentExpr):
                        vb = self._lookup_var(expr.target.name)
                        assert vb is not None
                        sep = "->" if vb.is_fixed_array_ptr else "."
                        inits = ", ".join(
                            f".{_mangle_ident(f.name)} = {vb.c_name}{sep}{_mangle_ident(f.name)}[(size_t)({idx_val})]"
                            for f in soa_sinfo.fields
                        )
                    else:
                        tval = self._emit_expr(expr.target)
                        ttmp = self._fresh_tmp("soat")
                        self._emit_line(f"{self._c_val_type(arr_ty)} {ttmp} = {tval};")
                        inits = ", ".join(
                            f".{_mangle_ident(f.name)} = {ttmp}.{_mangle_ident(f.name)}[(size_t)({idx_val})]"
                            for f in soa_sinfo.fields
                        )
                    self._emit_line(f"{elem_c} {out} = {{ {inits} }};")
                    return out
                is_bptr = False
                is_cimport_raw = False
                if isinstance(expr.target, IdentExpr):
                    vb = self._lookup_var(expr.target.name)
                    assert vb is not None
                    data_expr = vb.c_name if vb.is_fixed_array_ptr else f"{vb.c_name}.data"
                    is_bptr = vb.is_fixed_array_byte_ptr
                elif self._is_cimport_raw_array_field(expr.target):
                    data_expr = f"({self._emit_lvalue(expr.target)})"
                    is_cimport_raw = True
                elif self._is_direct_addressable_lvalue(expr.target):
                    # Zero-copy direct addressing on nested fixed arrays & struct fields
                    data_expr = f"({self._emit_lvalue(expr.target)}).data"
                else:
                    tval = self._emit_expr(expr.target)
                    ttmp = self._fresh_tmp("fat")
                    self._emit_line(f"{self._c_val_type(arr_ty)} {ttmp} = {tval};")
                    data_expr = f"{ttmp}.data"
                if not elide:
                    self._emit_line(
                        f"zc_rt_check_idx((uint64_t)({idx_val}), {arr_ty.size}u, \"fixed array index OOB\");"
                    )
                if is_bptr:
                    elem_c = self._c_val_type(arr_ty.elem)
                    out = self._fresh_tmp("el")
                    self._emit_line(f"{elem_c} {out};")
                    self._emit_line(
                        f"memcpy(&{out}, {data_expr} + (size_t)({idx_val}) * sizeof({elem_c}), sizeof({elem_c}));"
                    )
                    return out
                if is_cimport_raw and isinstance(arr_ty.elem, FixedArrayTy):
                    out = self._fresh_tmp("cfarr")
                    self._emit_line(f"{self._c_val_type(arr_ty.elem)} {out};")
                    self._emit_line(
                        f"memcpy({out}.data, {data_expr}[(size_t)({idx_val})], sizeof({out}.data));"
                    )
                    return out
                return f"{data_expr}[(size_t)({idx_val})]"
            if isinstance(arr_ty, SliceTy):
                if isinstance(expr.target, IdentExpr):
                    svb = self._lookup_var(expr.target.name)
                    assert svb is not None
                    return self._emit_unboxed_view_load(svb, arr_ty.elem, idx_val, elide_check=elide)
                s_val = self._emit_expr(expr.target)
                stmp = self._fresh_tmp("slr")
                self._emit_line(f"{self._c_type(arr_ty)} {stmp} = {s_val};")
                if not elide:
                    self._emit_line(
                        f"zc_rt_check_idx((uint64_t)({idx_val}), (uint64_t){stmp}.len, \"slice index OOB\");"
                    )
                if arr_ty.elem == U8_TY:
                    return f"{stmp}.data[(size_t)({idx_val})]"
                elem_c = self._c_val_type(arr_ty.elem)
                out = self._fresh_tmp("el")
                self._emit_line(f"{elem_c} {out};")
                self._emit_line(
                    f"memcpy(&{out}, {stmp}.data + (size_t)({idx_val}) * sizeof({elem_c}), sizeof({elem_c}));"
                )
                return out
            arr_vb = self._resolve_var_binding(expr.target)
            assert isinstance(arr_ty, VarArrayTy)
            if arr_vb.unboxed_view_mode is not None:
                return self._emit_unboxed_view_load(arr_vb, arr_ty.elem, idx_val, elide_check=elide)
            return self._emit_vararray_get(arr_vb, arr_ty, expr.index, idx_val)

        if isinstance(expr, SubSliceExpr):
            res_ty = self.tc.type_of(expr)
            assert isinstance(res_ty, SliceTy)
            c_ty = self._c_type(res_ty)
            elem_c = self._c_val_type(res_ty.elem)
            base_s = self._emit_buf_as_slice(expr.target, res_ty, target_c_type=c_ty)
            start_val = self._emit_expr(expr.start)
            end_val = self._emit_expr(expr.end)
            start_u = self._fresh_tmp("slst")
            end_u = self._fresh_tmp("slen")
            self._emit_line(f"uint64_t {start_u} = (uint64_t)({start_val});")
            self._emit_line(f"uint64_t {end_u} = (uint64_t)({end_val});")
            if expr.inclusive:
                self._emit_line(
                    f"if (ZC_RT_UNLIKELY({start_u} > {end_u} || {end_u} >= (uint64_t)({base_s}).len)) {{ "
                    "zc_rt_trap(\"subslice OOB\", 0u, 0u); }"
                )
            elif not self._farkas_try_subslice_bounds(expr.target, expr.start, expr.end):
                self._emit_line(
                    f"zc_rt_check_subslice({start_u}, {end_u}, (uint64_t)({base_s}).len, \"subslice OOB\");"
                )
            sub_s = self._fresh_tmp("subsl")
            base_nonnull = isinstance(self.tc.type_of(expr.target), FixedArrayTy) or isinstance(expr.target, BytesLitExpr)
            if res_ty.elem == U8_TY:
                data_off = (
                    f"(({base_s}).data + (size_t){start_u})"
                    if base_nonnull
                    else f"(({start_u} == 0u) ? ({base_s}).data : (({base_s}).data + (size_t){start_u}))"
                )
            else:
                data_off = (
                    f"(({base_s}).data + (size_t){start_u} * sizeof({elem_c}))"
                    if base_nonnull
                    else f"(({start_u} == 0u) ? ({base_s}).data : (({base_s}).data + (size_t){start_u} * sizeof({elem_c})))"
                )
            len_expr = f"(uint32_t)(({end_u} - {start_u}) + 1ULL)" if expr.inclusive else f"(uint32_t)({end_u} - {start_u})"
            typed_sub_init = ""
            if self._slice_has_typed_field(res_ty.elem):
                typed_sub_init = (
                    f", .typed = ((({base_s}).typed != NULL) ? (({base_s}).typed + (size_t){start_u}) : NULL)"
                )
            self._emit_line(
                f"{c_ty} {sub_s} = {{ .data = {data_off}{typed_sub_init}, .len = {len_expr} }};"
            )
            return sub_s

        if isinstance(expr, IfExpr):
            return self._emit_if_expr(expr, fbip_reuse=fbip_reuse)

        if isinstance(expr, MatchExpr):
            return self._emit_match_expr(expr, outer_fbip_reuse=fbip_reuse)

        if isinstance(expr, CallExpr):
            return self._emit_call_expr(expr, fbip_reuse=fbip_reuse)

        if isinstance(expr, ClosureExpr):
            return self._emit_closure_expr(expr)

        if isinstance(expr, ParallelExpr):
            return self._emit_parallel_expr(expr)

        if isinstance(expr, ParReduceExpr):
            return self._emit_par_reduce_expr(expr)

        raise ZcError.single(
            code="E6001",
            message=f"unsupported expression `{type(expr).__name__}` in C11 codegen",
            span=expr.span,
        )

    def _emit_vararray_get(self, arr_vb: _VarBinding, arr_ty: VarArrayTy, idx_expr: Expr, idx_val: str) -> str:
        elem_c = self._c_val_type(arr_ty.elem)
        out = self._fresh_tmp("el")
        self._emit_line(f"{elem_c} {out};")
        arr_ptr = self._var_ptr_expr(arr_vb)
        idx_u32 = self._emit_idx_u32(idx_expr, idx_val)
        if arr_vb.is_any_array:
            self._emit_line(f"zc_rt_any_get({arr_ptr}, {idx_u32}, &{out});")
            return out
        sc_cls = arr_vb.storage.storage_class if arr_vb.storage else StorageClass.LIFO
        if sc_cls == StorageClass.LIFO:
            self._emit_line(f"zc_rt_lifo_get({arr_ptr}, {idx_u32}, &{out});")
        elif sc_cls == StorageClass.BIPOLAR:
            self._emit_line(f"zc_rt_bip_get({arr_ptr}, {idx_u32}, &{out});")
        elif sc_cls == StorageClass.BIPOLAR_LANE:
            self._emit_line(f"zc_rt_mb_get({arr_ptr}, {idx_u32}, &{out});")
        elif sc_cls == StorageClass.RING:
            self._emit_line(f"zc_rt_ring_peek_at({arr_ptr}, {idx_u32}, &{out});")
        elif sc_cls == StorageClass.PACKED_COMPACT:
            self._emit_line(f"zc_rt_pack_get({arr_ptr}, {idx_u32}, &{out});")
        elif sc_cls == StorageClass.VM_LANE:
            self._emit_line(f"zc_rt_vm_get({arr_ptr}, {idx_u32}, &{out});")
        return out

    def _emit_nullary_ctor(
        self,
        enum_name: str,
        ctor_name: str,
        is_option: bool,
        expr: Expr,
        fbip_reuse: Optional[Tuple[str, str]],
    ) -> str:
        if is_option:
            ty = self.tc.type_of(expr)
            c_ty = self._c_val_type(ty)
            tmp = self._fresh_tmp("opt")
            self._emit_line(f"{c_ty} {tmp}; memset(&{tmp}, 0, sizeof({tmp})); {tmp}.is_some = false;")
            return tmp

        ename_m = _mangle_ident(enum_name)
        vname_m = _mangle_ident(ctor_name)
        if self._enum_is_int_backed(enum_name):
            return f"ZC_TAG_{ename_m}_{vname_m}"
        if enum_name in self.fbip_enums:
            tag_sym = f"ZC_TAG_{ename_m}_{vname_m}"
            return f"zc_rt_fbip_sentinel({tag_sym})"
        return f"zc_mk_{ename_m}_{vname_m}()"

    def _emit_if_expr(
        self, expr: IfExpr, *, fbip_reuse: Optional[Tuple[str, str]] = None
    ) -> str:
        ty = self.tc.type_of(expr)
        is_unit = is_unit_or_void(ty)
        res_tmp = "0u"
        if not is_unit:
            res_tmp = self._fresh_tmp("if")
            c_ty = self._c_val_type(ty)
            self._emit_line(f"{c_ty} {res_tmp};")
            self._emit_line(f"memset(&{res_tmp}, 0, sizeof({res_tmp}));")

        has_inits = bool(expr.cond_inits)
        if has_inits:
            self._emit_line("{")
            self._indent += 1
            self._push_scope()

        opt_unwrap_name = self.tc.cond_opt_unwraps.get(id(expr))
        opt_tmp: Optional[str] = None
        opt_ty: Optional[OptionTy] = None
        if opt_unwrap_name is not None:
            ci = expr.cond_inits[0]
            ot = self.tc.type_of(ci.init)
            assert isinstance(ot, OptionTy)
            opt_ty = ot
            opt_val = self._emit_expr(ci.init)
            opt_tmp = self._fresh_tmp("ifopt")
            self._emit_line(f"{self._c_val_type(opt_ty)} {opt_tmp} = {opt_val};")
            if isinstance(opt_ty.elem, VarArrayTy):
                self._emit_invalidate_opt_res_vararray(ci.init, opt_ty)
                self._cleanup_stack[-1].append(_ScopeCleanup(kind="opt_any_arr", c_expr=opt_tmp))
            cond_inner = f"{opt_tmp}.is_some"
        else:
            for ci in expr.cond_inits:
                self._emit_cond_init_bind(ci)
            cond_val = self._emit_expr(expr.cond)
            cond_inner = _strip_outer_parens(cond_val)

        if expr.branch_hint == "cold":
            cond_c = f"ZC_RT_UNLIKELY({cond_inner})"
        elif expr.branch_hint == "hot":
            cond_c = f"ZC_RT_LIKELY({cond_inner})"
        else:
            cond_c = cond_inner

        pre_gs = self._guard_state.copy()
        then_muts: Set[str] = set()
        else_muts: Set[str] = set()
        then_returns = self._block_definitely_exits(expr.then_block)

        self._emit_line(f"if ({cond_c}) {{")
        self._indent += 1
        self._guard_state = pre_gs.copy()
        if opt_unwrap_name is None:
            self._extract_cond_facts(expr.cond, True, self._guard_state)
        self._mutated_c_names_stack.append(then_muts)
        try:
            if opt_unwrap_name is not None:
                assert opt_tmp is not None and opt_ty is not None
                ci = expr.cond_inits[0]
                self._push_scope()
                c_name = self._fresh_c_var(ci.name)
                elem_c = self._c_val_type(opt_ty.elem)
                self._emit_line(f"{elem_c} {c_name} = {opt_tmp}.val;")
                self._emit_line(f"(void){c_name};")
                is_any = isinstance(opt_ty.elem, VarArrayTy)
                if is_any:
                    self._emit_line(f"{opt_tmp}.val.kind = ZC_RT_ARR_NONE;")
                    self._cleanup_stack[-1].append(_ScopeCleanup(kind="any_arr", c_expr=c_name))
                self._bind_var(
                    _VarBinding(
                        zc_name=ci.name,
                        c_name=c_name,
                        ty=opt_ty.elem,
                        mult=Mult.MANY,
                        storage=None,
                        is_any_array=is_any,
                        is_mut=ci.is_mut,
                        slice_c_type=(elem_c if isinstance(opt_ty.elem, SliceTy) else None),
                    )
                )
            t_val = self._emit_block_expr(
                expr.then_block,
                expect_unit=is_unit,
                fbip_reuse=fbip_reuse,
                return_target_ty=ty if isinstance(ty, SliceTy) else None,
            )
            if not is_unit and not then_returns:
                self._emit_line(f"{res_tmp} = {t_val};")
            if opt_unwrap_name is not None:
                self._pop_scope(emit_cleanup=not then_returns)
        finally:
            self._mutated_c_names_stack.pop()
        self._indent -= 1
        if expr.else_branch is not None:
            self._emit_line("} else {")
            self._indent += 1
            self._guard_state = pre_gs.copy()
            if opt_unwrap_name is None:
                self._extract_cond_facts(expr.cond, False, self._guard_state)
            self._mutated_c_names_stack.append(else_muts)
            try:
                if isinstance(expr.else_branch, Block):
                    e_val = self._emit_block_expr(
                        expr.else_branch,
                        expect_unit=is_unit,
                        fbip_reuse=fbip_reuse,
                        return_target_ty=ty if isinstance(ty, SliceTy) else None,
                    )
                    if not is_unit and not self._block_definitely_exits(expr.else_branch):
                        self._emit_line(f"{res_tmp} = {e_val};")
                else:
                    if isinstance(ty, VarArrayTy):
                        e_val = self._emit_vararray_as_any(expr.else_branch, invalidate_src=True)
                    elif isinstance(ty, SliceTy):
                        e_val = self._emit_buf_as_slice(expr.else_branch, ty)
                    else:
                        e_val = self._emit_expr(expr.else_branch, fbip_reuse=fbip_reuse)
                    if not is_unit:
                        self._emit_line(f"{res_tmp} = {e_val};")
                        if self._type_contains_vararray(ty) and not isinstance(ty, VarArrayTy):
                            self._emit_invalidate_opt_res_vararray(expr.else_branch, ty)
            finally:
                self._mutated_c_names_stack.pop()
            self._indent -= 1
        self._emit_line("}")

        if has_inits:
            self._pop_scope(emit_cleanup=True)
            self._indent -= 1
            self._emit_line("}")

        # Merge post-if guard state soundly
        self._guard_state = pre_gs
        if expr.else_branch is None and then_returns and opt_unwrap_name is None and not has_inits:
            # Early exit in `then`: negated condition holds after `if`!
            self._extract_cond_facts(expr.cond, False, self._guard_state)
        else:
            for cn in then_muts | else_muts:
                self._record_var_mutation(cn)
        return res_tmp

    # ------------------------------------------------------------------
    # Pattern Matching & FBIP
    # ------------------------------------------------------------------

    def _emit_match_expr(
        self,
        expr: MatchExpr,
        *,
        outer_fbip_reuse: Optional[Tuple[str, str]] = None,
    ) -> str:
        assert self._cur_fn_sc is not None
        scrut_ty = self.tc.type_of(expr.scrutinee)
        res_ty = self.tc.type_of(expr)
        is_unit = is_unit_or_void(res_ty)

        scrut_val = self._emit_expr(expr.scrutinee)
        scrut_tmp = self._fresh_tmp("scrut")
        self._emit_line(f"{self._c_val_type(scrut_ty)} {scrut_tmp} = {scrut_val};")
        scrut_has_opt_res_va = (
            (isinstance(scrut_ty, OptionTy) and isinstance(scrut_ty.elem, VarArrayTy))
            or (
                isinstance(scrut_ty, ResultTy)
                and (isinstance(scrut_ty.ok, VarArrayTy) or isinstance(scrut_ty.err, VarArrayTy))
            )
        )
        if scrut_has_opt_res_va:
            self._emit_invalidate_opt_res_vararray(expr.scrutinee, scrut_ty)

        res_tmp = "0u"
        if not is_unit:
            res_tmp = self._fresh_tmp("match")
            self._emit_line(f"{self._c_val_type(res_ty)} {res_tmp};")
            self._emit_line(f"memset(&{res_tmp}, 0, sizeof({res_tmp}));")

        if scrut_has_opt_res_va:
            self._push_scope()
            if isinstance(scrut_ty, OptionTy) and isinstance(scrut_ty.elem, VarArrayTy):
                self._cleanup_stack[-1].append(_ScopeCleanup(kind="opt_any_arr", c_expr=scrut_tmp))
            elif isinstance(scrut_ty, ResultTy):
                if isinstance(scrut_ty.ok, VarArrayTy):
                    self._cleanup_stack[-1].append(_ScopeCleanup(kind="res_ok_any_arr", c_expr=scrut_tmp))
                if isinstance(scrut_ty.err, VarArrayTy):
                    self._cleanup_stack[-1].append(_ScopeCleanup(kind="res_err_any_arr", c_expr=scrut_tmp))

        is_fbip_enum = isinstance(scrut_ty, EnumTy) and scrut_ty.name in self.fbip_enums
        fbip_arms: Optional[List[FbipArmDecision]] = self._cur_fn_sc.fbip_decisions.get(id(expr))
        is_unique_fbip = False
        if is_fbip_enum and self._cur_fn_qr is not None:
            for cand in self._cur_fn_qr.fbip_candidates:
                if cand.match_expr_id == id(expr):
                    is_unique_fbip = cand.is_unique
                    break

        num_arms = len(expr.arms)
        pre_match_gs = self._guard_state.copy()
        match_muts: Set[str] = set()

        # Fast-path: emit native C `switch (...)` (O(1) jump table) for dense integer
        # or non-FBIP enum matches with >= 3 arms (or >= 1 arm for integer-backed enums).
        is_int_backed_enum = isinstance(scrut_ty, EnumTy) and self._enum_is_int_backed(scrut_ty.name)
        can_c_switch = (
            (num_arms >= 1 if is_int_backed_enum else num_arms >= 3)
            and not is_fbip_enum
            and not scrut_has_opt_res_va
            and (is_int_type(scrut_ty) or isinstance(scrut_ty, EnumTy))
        )
        switch_cases: List[Optional[str]] = []
        if can_c_switch:
            seen_cases: Set[str] = set()
            for ai, arm in enumerate(expr.arms):
                pat = arm.pattern
                is_last_arm = ai == num_arms - 1
                if isinstance(pat, LitPat) and pat.kind in ("int", "byte") and isinstance(pat.value, int) and is_int_type(scrut_ty):
                    case_c = self._emit_int_lit_c(pat.value, scrut_ty)
                    if case_c in seen_cases:
                        can_c_switch = False
                        break
                    seen_cases.add(case_c)
                    switch_cases.append(case_c)
                elif isinstance(pat, CtorPat) and isinstance(scrut_ty, EnumTy):
                    ename_m = _mangle_ident(scrut_ty.name)
                    vname_m = _mangle_ident(pat.ctor_name)
                    tag_sym = f"ZC_TAG_{ename_m}_{vname_m}"
                    if tag_sym in seen_cases:
                        can_c_switch = False
                        break
                    seen_cases.add(tag_sym)
                    switch_cases.append(tag_sym)
                elif isinstance(pat, VarPat) and id(pat) in self.tc.varpat_ctors and isinstance(scrut_ty, EnumTy):
                    ename_m = _mangle_ident(scrut_ty.name)
                    vname_m = _mangle_ident(pat.name)
                    tag_sym = f"ZC_TAG_{ename_m}_{vname_m}"
                    if tag_sym in seen_cases:
                        can_c_switch = False
                        break
                    seen_cases.add(tag_sym)
                    switch_cases.append(tag_sym)
                elif is_last_arm and (isinstance(pat, WildcardPat) or (isinstance(pat, VarPat) and id(pat) not in self.tc.varpat_ctors)):
                    switch_cases.append(None)  # default:
                else:
                    can_c_switch = False
                    break

        if can_c_switch:
            sw_expr = (
                scrut_tmp
                if (not isinstance(scrut_ty, EnumTy) or is_int_backed_enum)
                else f"{scrut_tmp}.tag"
            )
            self._emit_line(f"switch ({sw_expr}) {{")
            self._indent += 1
            has_default = False
            for i, arm in enumerate(expr.arms):
                case_lbl = switch_cases[i]
                if case_lbl is None:
                    has_default = True
                    self._emit_line("default: {")
                else:
                    self._emit_line(f"case {case_lbl}: {{")
                self._indent += 1
                self._push_scope()
                self._guard_state = pre_match_gs.copy()
                arm_muts: Set[str] = set()
                self._mutated_c_names_stack.append(arm_muts)
                try:
                    self._emit_pattern_binds(arm.pattern, scrut_tmp, scrut_ty)
                    if isinstance(res_ty, VarArrayTy) and not is_unit:
                        aval = self._emit_vararray_as_any(arm.body, invalidate_src=True)
                    elif isinstance(res_ty, SliceTy) and not is_unit:
                        aval = self._emit_buf_as_slice(arm.body, res_ty)
                    else:
                        aval = self._emit_expr(arm.body, fbip_reuse=outer_fbip_reuse)
                    arm_returns = isinstance(arm.body, Block) and self._block_definitely_exits(arm.body)
                    if not is_unit and not arm_returns:
                        self._emit_line(f"{res_tmp} = {aval};")
                        if (
                            not isinstance(arm.body, Block)
                            and self._type_contains_vararray(res_ty)
                            and not isinstance(res_ty, VarArrayTy)
                        ):
                            self._emit_invalidate_opt_res_vararray(arm.body, res_ty)
                finally:
                    self._mutated_c_names_stack.pop()
                    match_muts.update(arm_muts)
                self._pop_scope(emit_cleanup=not arm_returns)
                self._emit_line("break;")
                self._indent -= 1
                self._emit_line("}")
            if not has_default:
                self._emit_line("default: break;")
            self._indent -= 1
            self._emit_line("}")
            self._guard_state = pre_match_gs
            for mc in match_muts:
                self._record_var_mutation(mc)
            return res_tmp

        for i, arm in enumerate(expr.arms):
            is_last = i == num_arms - 1
            cond = self._pattern_cond(arm.pattern, scrut_tmp, scrut_ty)
            if i == 0:
                if is_last and cond == "true":
                    self._emit_line("{")
                else:
                    self._emit_line(f"if ({_strip_outer_parens(cond)}) {{")
            elif is_last and cond == "true":
                self._emit_line("} else {")
            elif is_last:
                # Maranget exhaustiveness guarantees the final arm covers all remaining cases
                self._emit_line("} else {")
            else:
                self._emit_line(f"}} else if ({_strip_outer_parens(cond)}) {{")

            self._indent += 1
            self._push_scope()
            self._guard_state = pre_match_gs.copy()
            arm_muts: Set[str] = set()
            self._mutated_c_names_stack.append(arm_muts)
            try:
                self._emit_pattern_binds(arm.pattern, scrut_tmp, scrut_ty)

                arm_dec = fbip_arms[i] if (fbip_arms is not None and i < len(fbip_arms)) else None
                arm_fbip_reuse: Optional[Tuple[str, str]] = outer_fbip_reuse
                if is_fbip_enum and is_unique_fbip:
                    assert isinstance(scrut_ty, EnumTy)
                    binds_whole = isinstance(arm.pattern, VarPat) and id(arm.pattern) not in self.tc.varpat_ctors
                    if not binds_whole:
                        if arm_dec is not None and arm_dec.is_reuse:
                            tok_var = self._fresh_tmp("tok")
                            self._emit_line(f"ZcReuseTok {tok_var} = {{0}};")
                            self._emit_line(
                                f"(void)zc_rt_fbip_drop_or_reuse(zc_env->fbip_slab, {scrut_tmp}, &{tok_var});"
                            )
                            arm_fbip_reuse = (tok_var, scrut_ty.name)
                        else:
                            self._emit_line(
                                f"zc_rt_fbip_drop(zc_env->fbip_slab, {scrut_tmp});"
                            )

                if isinstance(res_ty, VarArrayTy) and not is_unit:
                    arm_val = self._emit_vararray_as_any(arm.body, invalidate_src=True)
                elif isinstance(res_ty, SliceTy) and not is_unit:
                    arm_val = self._emit_buf_as_slice(arm.body, res_ty)
                else:
                    arm_val = self._emit_expr(arm.body, fbip_reuse=arm_fbip_reuse)
                arm_returns = isinstance(arm.body, Block) and self._block_definitely_exits(arm.body)
                if not is_unit and not arm_returns:
                    self._emit_line(f"{res_tmp} = {arm_val};")
                    if (
                        not isinstance(arm.body, Block)
                        and self._type_contains_vararray(res_ty)
                        and not isinstance(res_ty, VarArrayTy)
                    ):
                        self._emit_invalidate_opt_res_vararray(arm.body, res_ty)
            finally:
                self._mutated_c_names_stack.pop()
                match_muts.update(arm_muts)
            self._pop_scope(emit_cleanup=not arm_returns)
            self._indent -= 1

        self._emit_line("}")
        if scrut_has_opt_res_va:
            self._pop_scope(emit_cleanup=True)
        self._guard_state = pre_match_gs
        for cn in match_muts:
            self._record_var_mutation(cn)
        return res_tmp

    def _fbip_field_expr(self, enum_name: str, ctor_name: str, scrut_expr: str, arg_idx: int) -> str:
        """Return a pure C11 expression reading field `arg_idx` of FBIP cell `scrut_expr`."""
        vinfo = self.tc.enums[enum_name].variant_map[ctor_name]
        pt = vinfo.payload_types[arg_idx]
        layout = self.fbip_variant_layouts[enum_name][ctor_name]
        child_idxs: List[int] = layout["child_indices"]
        scalar_idxs: List[int] = layout["scalar_indices"]
        needs_aux: bool = layout["needs_aux"]

        if arg_idx in child_idxs:
            c_pos = child_idxs.index(arg_idx)
            if c_pos == 0:
                return f"zc_slab_left(zc_env->fbip_slab, {scrut_expr})"
            if c_pos == 1:
                return f"zc_slab_right(zc_env->fbip_slab, {scrut_expr})"
        if not needs_aux and arg_idx in scalar_idxs:
            return f"(({self._c_val_type(pt)})zc_slab_val(zc_env->fbip_slab, {scrut_expr}))"

        aux_indices: List[int] = layout["aux_indices"]
        a_pos = aux_indices.index(arg_idx)
        return (
            f"(({self._c_val_type(pt)})zc_rt_aux_rstack_get("
            f"zc_env->fbip_aux, (uint32_t)zc_slab_val(zc_env->fbip_slab, {scrut_expr}), {a_pos}u))"
        )

    def _pattern_cond(self, pat: Pattern, scrut_expr: str, ty: Type) -> str:
        if isinstance(pat, WildcardPat):
            return "true"
        if isinstance(pat, VarPat):
            vc = self.tc.varpat_ctors.get(id(pat))
            if vc is not None:
                if vc.is_option:
                    return f"!({scrut_expr}).is_some"
                ename_m = _mangle_ident(vc.enum_name)
                vname_m = _mangle_ident(vc.ctor_name)
                if vc.enum_name in self.fbip_enums:
                    return (
                        f"(({scrut_expr}) != ZC_IM_NONE && "
                        f"zc_rt_fbip_tag(zc_env->fbip_slab, {scrut_expr}) == ZC_TAG_{ename_m}_{vname_m})"
                    )
                if self._enum_is_int_backed(vc.enum_name):
                    return f"(({scrut_expr}) == ZC_TAG_{ename_m}_{vname_m})"
                return f"(({scrut_expr}).tag == ZC_TAG_{ename_m}_{vname_m})"
            return "true"
        if isinstance(pat, RangePat):
            assert isinstance(pat.start.value, int) and isinstance(pat.end.value, int)
            lo_c = self._emit_int_lit_c(pat.start.value, ty)
            hi_c = self._emit_int_lit_c(pat.end.value, ty)
            hi_op = "<=" if pat.inclusive else "<"
            return f"(({scrut_expr}) >= {lo_c} && ({scrut_expr}) {hi_op} {hi_c})"
        if isinstance(pat, LitPat):
            if pat.kind == "bool":
                return f"(({scrut_expr}) == {'true' if pat.value else 'false'})"
            return f"(({scrut_expr}) == {pat.value})"
        if isinstance(pat, TuplePat):
            assert isinstance(ty, TupleTy)
            parts = [
                self._pattern_cond(sp, f"({scrut_expr}).f{idx}", st)
                for idx, (sp, st) in enumerate(zip(pat.elems, ty.elems))
            ]
            parts = [p for p in parts if p != "true"]
            return "(" + " && ".join(parts) + ")" if parts else "true"
        if isinstance(pat, CtorPat):
            if isinstance(ty, OptionTy):
                if pat.ctor_name == "None":
                    return f"!({scrut_expr}).is_some"
                sub_c = self._pattern_cond(pat.args[0], f"({scrut_expr}).val", ty.elem)
                if sub_c == "true":
                    return f"({scrut_expr}).is_some"
                return f"(({scrut_expr}).is_some && {sub_c})"
            if isinstance(ty, ResultTy):
                if pat.ctor_name == "Ok":
                    sub_c = self._pattern_cond(pat.args[0], f"({scrut_expr}).u.ok", ty.ok)
                    if sub_c == "true":
                        return f"({scrut_expr}).is_ok"
                    return f"(({scrut_expr}).is_ok && {sub_c})"
                sub_c = self._pattern_cond(pat.args[0], f"({scrut_expr}).u.err", ty.err)
                if sub_c == "true":
                    return f"!({scrut_expr}).is_ok"
                return f"(!({scrut_expr}).is_ok && {sub_c})"
            assert isinstance(ty, EnumTy)
            ename_m = _mangle_ident(ty.name)
            vname_m = _mangle_ident(pat.ctor_name)
            vinfo = self.tc.enums[ty.name].variant_map[pat.ctor_name]
            if ty.name in self.fbip_enums:
                head_c = (
                    f"(({scrut_expr}) != ZC_IM_NONE && "
                    f"zc_rt_fbip_tag(zc_env->fbip_slab, {scrut_expr}) == ZC_TAG_{ename_m}_{vname_m})"
                )
                sub_parts: List[str] = []
                for idx, (sp, pt) in enumerate(zip(pat.args, vinfo.payload_types)):
                    fld_expr = self._fbip_field_expr(ty.name, pat.ctor_name, scrut_expr, idx)
                    sc = self._pattern_cond(sp, fld_expr, pt)
                    if sc != "true":
                        sub_parts.append(sc)
                if not sub_parts:
                    return head_c
                return f"({head_c} && " + " && ".join(sub_parts) + ")"

            if self._enum_is_int_backed(ty.name):
                return f"(({scrut_expr}) == ZC_TAG_{ename_m}_{vname_m})"
            head_c = f"(({scrut_expr}).tag == ZC_TAG_{ename_m}_{vname_m})"
            sub_parts = [
                self._pattern_cond(sp, f"({scrut_expr}).u.v_{vname_m}.f{idx}", pt)
                for idx, (sp, pt) in enumerate(zip(pat.args, vinfo.payload_types))
            ]
            sub_parts = [p for p in sub_parts if p != "true"]
            if not sub_parts:
                return head_c
            return f"({head_c} && " + " && ".join(sub_parts) + ")"
        return "true"

    def _emit_pattern_binds(self, pat: Pattern, scrut_expr: str, ty: Type) -> None:
        if isinstance(pat, (WildcardPat, LitPat)):
            return
        if isinstance(pat, VarPat):
            if id(pat) in self.tc.varpat_ctors:
                return
            c_name = self._fresh_c_var(pat.name)
            mult = Mult.MANY
            dec = self._var_dec_by_ast_id.get((id(pat), pat.name))
            if dec is not None:
                iv = self._intervals_by_ast_id.get((id(pat), pat.name))
                if iv is not None:
                    mult = iv.mult
            self._emit_line(f"{self._c_val_type(ty)} {c_name} = {scrut_expr};")
            self._emit_line(f"(void){c_name};")
            is_any_pat = isinstance(ty, VarArrayTy)
            if is_any_pat:
                self._emit_line(f"({scrut_expr}).kind = ZC_RT_ARR_NONE;")
                self._cleanup_stack[-1].append(_ScopeCleanup(kind="any_arr", c_expr=c_name))
            self._bind_var(
                _VarBinding(
                    zc_name=pat.name,
                    c_name=c_name,
                    ty=ty,
                    mult=mult,
                    storage=dec,
                    is_any_array=is_any_pat,
                )
            )
            return
        if isinstance(pat, TuplePat):
            assert isinstance(ty, TupleTy)
            for idx, (sp, st) in enumerate(zip(pat.elems, ty.elems)):
                self._emit_pattern_binds(sp, f"({scrut_expr}).f{idx}", st)
            return
        if isinstance(pat, CtorPat):
            if isinstance(ty, OptionTy):
                if pat.ctor_name == "Some":
                    self._emit_pattern_binds(pat.args[0], f"({scrut_expr}).val", ty.elem)
                return
            if isinstance(ty, ResultTy):
                if pat.ctor_name == "Ok":
                    self._emit_pattern_binds(pat.args[0], f"({scrut_expr}).u.ok", ty.ok)
                else:
                    self._emit_pattern_binds(pat.args[0], f"({scrut_expr}).u.err", ty.err)
                return
            assert isinstance(ty, EnumTy)
            vinfo = self.tc.enums[ty.name].variant_map[pat.ctor_name]
            vname_m = _mangle_ident(pat.ctor_name)
            if ty.name in self.fbip_enums:
                for idx, (sp, pt) in enumerate(zip(pat.args, vinfo.payload_types)):
                    if isinstance(sp, WildcardPat):
                        continue
                    fld_expr = self._fbip_field_expr(ty.name, pat.ctor_name, scrut_expr, idx)
                    fld_tmp = self._fresh_tmp("pf")
                    self._emit_line(f"{self._c_val_type(pt)} {fld_tmp} = {fld_expr};")
                    self._emit_line(f"(void){fld_tmp};")
                    self._emit_pattern_binds(sp, fld_tmp, pt)
                return

            for idx, (sp, pt) in enumerate(zip(pat.args, vinfo.payload_types)):
                self._emit_pattern_binds(sp, f"({scrut_expr}).u.v_{vname_m}.f{idx}", pt)

    # ------------------------------------------------------------------
    # Calls & Built-ins
    # ------------------------------------------------------------------

    def _emit_call_expr(
        self, expr: CallExpr, *, fbip_reuse: Optional[Tuple[str, str]] = None
    ) -> str:
        ct = self.tc.call_targets.get(id(expr))
        assert ct is not None

        if ct.kind == "table_method":
            return self._emit_table_method_call(expr, ct)

        if ct.kind == "row_method":
            assert isinstance(expr.callee, FieldExpr)
            rv_val = self._emit_expr(expr.callee.target)
            if ct.name == "handle":
                return f"zc_table_dense_handle(({rv_val}).tbl, ({rv_val}).state, ({rv_val}).dense_idx)"
            raise ZcError.single(
                code="E6001",
                message=f"unsupported row method `{ct.name}` in C11 codegen",
                span=expr.span,
            )

        if ct.kind == "view_method":
            return self._emit_view_method_call(expr, ct)

        if ct.kind == "run_phases":
            return self._emit_run_phases_call(expr)

        if ct.kind == "flags_method":
            assert isinstance(expr.callee, FieldExpr)
            recv = expr.callee.target
            recv_ty = self.tc.type_of(recv)
            assert isinstance(recv_ty, FlagsTy)
            recv_val = self._emit_expr(recv)
            if ct.name == "bits":
                u_c = self._c_type(recv_ty.underlying)
                return f"(({u_c})({recv_val}))"
            arg_val = self._emit_expr(expr.args[0])
            c_ty = self._c_type(recv_ty)
            if ct.name == "has":
                if not _is_simple_c_atom(recv_val):
                    atmp = self._fresh_tmp("flga")
                    self._emit_line(f"{c_ty} {atmp} = {recv_val};")
                    recv_val = atmp
                if not _is_simple_c_atom(arg_val):
                    btmp = self._fresh_tmp("flgb")
                    self._emit_line(f"{c_ty} {btmp} = {arg_val};")
                    arg_val = btmp
                return f"((({recv_val}) & ({arg_val})) == ({arg_val}))"
            if ct.name == "any":
                return f"((({_paren_operand(recv_val)}) & ({_paren_operand(arg_val)})) != 0u)"
            raise ZcError.single(
                code="E6001",
                message=f"unsupported flags method `{ct.name}` in C11 codegen",
                span=expr.span,
            )

        if ct.kind == "wire_size":
            winfo = self.tc.wire_structs[ct.name]
            return f"UINT64_C({winfo.wire_size})"

        if ct.kind == "wire_validate":
            fn_c = self._ensure_wire_helpers(ct.name)
            buf_val = self._emit_buf_as_slice(expr.args[0], SliceTy(U8_TY, is_mut=False))
            return f"{fn_c}_validate({buf_val})"

        if ct.kind == "wire_encode":
            fn_c = self._ensure_wire_helpers(ct.name)
            v_val = self._emit_expr(expr.args[0])
            buf_val = self._emit_buf_as_slice(expr.args[1], SliceTy(U8_TY, is_mut=True))
            return f"{fn_c}_encode({v_val}, {buf_val})"

        if ct.kind == "flags_ctor":
            dst_ty = self.tc.type_of(expr)
            assert isinstance(dst_ty, FlagsTy)
            arg_val = self._emit_expr(expr.args[0])
            c_ty = self._c_type(dst_ty)
            ii = parse_int_prim_name(dst_ty.underlying.name)
            assert ii is not None
            _, width = ii
            if width in (8, 16, 32, 64):
                return f"(({c_ty})({arg_val}))"
            return f"(({c_ty})zc_rt_mask_u64((uint64_t)({arg_val}), {width}u))"

        if ct.kind == "method":
            assert isinstance(expr.callee, FieldExpr)
            recv = expr.callee.target
            recv_ty = self.tc.type_of(recv)
            if isinstance(recv_ty, FixedArrayTy):
                return f"INT64_C({recv_ty.size})"
            if isinstance(recv_ty, SliceTy):
                s_val = self._emit_expr(recv)
                return f"((int64_t)({s_val}).len)"
            assert isinstance(recv_ty, VarArrayTy)
            arr_vb = self._resolve_var_binding(recv)
            if arr_vb.unboxed_view_mode is not None:
                return f"((int64_t){arr_vb.c_name}.len)"
            arr_ptr = self._var_ptr_expr(arr_vb)
            sc_cls = arr_vb.storage.storage_class if arr_vb.storage else StorageClass.LIFO
            if ct.name == "len":
                if arr_vb.is_any_array:
                    return f"((int64_t)zc_rt_any_len({arr_ptr}))"
                fn_map = {
                    StorageClass.LIFO: "zc_rt_lifo_len",
                    StorageClass.BIPOLAR: "zc_rt_bip_len",
                    StorageClass.BIPOLAR_LANE: "zc_rt_mb_len",
                    StorageClass.RING: "zc_rt_ring_len",
                    StorageClass.PACKED_COMPACT: "zc_rt_pack_len",
                    StorageClass.VM_LANE: "zc_rt_vm_len",
                }
                return f"((int64_t){fn_map[sc_cls]}({arr_ptr}))"
            if arr_vb.is_any_array:
                return f"((int64_t)zc_rt_any_cap({arr_ptr}))"
            fn_map = {
                StorageClass.LIFO: "zc_rt_lifo_cap",
                StorageClass.BIPOLAR: "zc_rt_bip_cap",
                StorageClass.BIPOLAR_LANE: "zc_rt_mb_cap",
                StorageClass.RING: "zc_rt_ring_cap",
                StorageClass.PACKED_COMPACT: "zc_rt_pack_cap",
                StorageClass.VM_LANE: "zc_rt_vm_cap",
            }
            return f"((int64_t){fn_map[sc_cls]}({arr_ptr}))"

        if ct.kind == "builtin":
            return self._emit_builtin_call(ct.name, expr)

        if ct.kind == "option_some":
            opt_ty = self.tc.type_of(expr)
            assert isinstance(opt_ty, OptionTy)
            val = (
                self._emit_vararray_as_any(expr.args[0], invalidate_src=True)
                if isinstance(opt_ty.elem, VarArrayTy)
                else (
                    self._emit_buf_as_slice(expr.args[0], opt_ty.elem)
                    if isinstance(opt_ty.elem, SliceTy)
                    else self._emit_expr(expr.args[0])
                )
            )
            c_ty = self._c_val_type(opt_ty)
            tmp = self._fresh_tmp("some")
            self._emit_line(f"{c_ty} {tmp} = {{ .is_some = true, .val = {val} }};")
            return tmp

        if ct.kind in ("result_ok", "result_err"):
            res_ty = self.tc.type_of(expr)
            assert isinstance(res_ty, ResultTy)
            is_ok = ct.kind == "result_ok"
            payload_ty = res_ty.ok if is_ok else res_ty.err
            if is_unit_or_void(payload_ty):
                val = self._emit_expr(expr.args[0])
                if val != "0u":
                    self._emit_line(f"(void)({val});")
            elif isinstance(payload_ty, VarArrayTy):
                val = self._emit_vararray_as_any(expr.args[0], invalidate_src=True)
            elif isinstance(payload_ty, SliceTy):
                val = self._emit_buf_as_slice(expr.args[0], payload_ty)
            else:
                val = self._emit_expr(expr.args[0])
            c_ty = self._c_val_type(res_ty)
            tmp = self._fresh_tmp("ok" if is_ok else "err")
            self._emit_line(f"{c_ty} {tmp};")
            self._emit_line(f"memset(&{tmp}, 0, sizeof({tmp}));")
            self._emit_line(f"{tmp}.is_ok = {'true' if is_ok else 'false'};")
            if not is_unit_or_void(payload_ty):
                fld = "ok" if is_ok else "err"
                self._emit_line(f"{tmp}.u.{fld} = {val};")
            return tmp

        if ct.kind == "struct_ctor":
            sinfo = self.tc.structs[ct.name]
            arg_vals = [
                self._emit_vararray_as_any(a, invalidate_src=True)
                if isinstance(f.ty, VarArrayTy)
                else self._emit_expr(a)
                for a, f in zip(expr.args, sinfo.fields)
            ]
            sm = _mangle_ident(sinfo.name)
            cname = f"ZcStruct_{sm}"
            tmp = self._fresh_tmp("st")
            if sinfo.layout == "packed":
                self._emit_line(f"{cname} {tmp};")
                self._emit_line(f"memset(&{tmp}, 0, sizeof({tmp}));")
                for f, v in zip(sinfo.fields, arg_vals):
                    self._emit_line(f"zc_pset_{sm}_{_mangle_ident(f.name)}(&{tmp}, {v});")
                return tmp
            if sinfo.fields:
                inits = ", ".join(
                    f".{_mangle_ident(f.name)} = {v}"
                    for f, v in zip(sinfo.fields, arg_vals)
                )
                self._emit_line(f"{cname} {tmp} = {{ {inits} }};")
            else:
                self._emit_line(f"{cname} {tmp} = {{ ._dummy = 0u }};")
            return tmp

        if ct.kind == "ctor":
            assert ct.enum_name is not None
            ename_m = _mangle_ident(ct.enum_name)
            vname_m = _mangle_ident(ct.name)
            vinfo = self.tc.enums[ct.enum_name].variant_map[ct.name]
            arg_vals = [
                self._emit_vararray_as_any(a, invalidate_src=True)
                if isinstance(pt, VarArrayTy)
                else self._emit_expr(a)
                for a, pt in zip(expr.args, vinfo.payload_types)
            ]
            if ct.enum_name in self.fbip_enums:
                layout = self.fbip_variant_layouts[ct.enum_name][ct.name]
                tag_sym = f"ZC_TAG_{ename_m}_{vname_m}"
                child_idxs: List[int] = layout["child_indices"]
                scalar_idxs: List[int] = layout["scalar_indices"]
                needs_aux: bool = layout["needs_aux"]
                aux_indices: List[int] = layout["aux_indices"]
                left_expr = arg_vals[child_idxs[0]] if len(child_idxs) >= 1 else "ZC_IM_NONE"
                right_expr = arg_vals[child_idxs[1]] if len(child_idxs) >= 2 else "ZC_IM_NONE"

                if not needs_aux:
                    val_expr = f"(int64_t)({arg_vals[scalar_idxs[0]]})" if scalar_idxs else "0"
                else:
                    arr_tmp = self._fresh_tmp("auxarr")
                    s_init = ", ".join(f"(int64_t)({arg_vals[ai]})" for ai in aux_indices)
                    self._emit_line(f"int64_t {arr_tmp}[{len(aux_indices)}] = {{ {s_init} }};")
                    aux_id = self._fresh_tmp("auxid")
                    self._emit_line(
                        f"uint32_t {aux_id} = zc_rt_aux_rstack_alloc(zc_env->fbip_aux, {arr_tmp}, {len(aux_indices)}u);"
                    )
                    val_expr = f"(int64_t){aux_id}"

                if fbip_reuse is not None and fbip_reuse[1] == ct.enum_name:
                    tok_var = fbip_reuse[0]
                    return (
                        f"zc_rt_fbip_reuse_write(zc_env->fbip_slab, &{tok_var}, "
                        f"{tag_sym}, {val_expr}, {left_expr}, {right_expr})"
                    )
                return (
                    f"zc_rt_fbip_alloc(zc_env->fbip_slab, "
                    f"{tag_sym}, {val_expr}, {left_expr}, {right_expr})"
                )

            return f"zc_mk_{ename_m}_{vname_m}(" + ", ".join(arg_vals) + ")"

        if ct.kind == "extern":
            arg_vals = [self._emit_expr(a) for a in expr.args]
            ret_ty = self.tc.type_of(expr)
            call_str = f"{ct.name}(" + ", ".join(arg_vals) + ")"
            if is_unit_or_void(ret_ty):
                self._emit_line(call_str + ";")
                return "0u"
            tmp = self._fresh_tmp("ffi")
            self._emit_line(f"{self._c_type(ret_ty)} {tmp} = {call_str};")
            return tmp

        if ct.kind == "fn":
            finfo = self.tc.fns[ct.name]
            emit_args: List[str] = ["zc_env"] if ct.name in self._fns_needing_env else []
            post_call_commits: List[Callable[[], None]] = []
            for pidx, (a, p) in enumerate(zip(expr.args, finfo.params)):
                view_mode = self._fn_param_views.get((ct.name, pidx))
                a_unwrapped = a.operand if (isinstance(a, UnaryExpr) and a.op == "&") else a
                if isinstance(p.ty, FixedArrayTy):
                    a = a_unwrapped
                    soa_sinfo = self._soa_struct_of(p.ty)
                    p_bytes = c_size_estimate(p.ty, self.tc.enums, self.tc.structs)
                    param_writable = p.by_ref or p.is_mut or p.mult == Mult.ONE
                    if param_writable:
                        cur_lv_fa: Expr = a
                        while isinstance(cur_lv_fa, (FieldExpr, IndexExpr)):
                            cur_lv_fa = cur_lv_fa.target
                        if isinstance(cur_lv_fa, IdentExpr):
                            avb_fa_m = self._lookup_var(cur_lv_fa.name)
                            if avb_fa_m is not None:
                                self._record_var_mutation(avb_fa_m.c_name)
                    if p.by_ref and not isinstance(a, IdentExpr):
                        lv_ptr, lv_commit = self._acquire_lvalue_ptr(a)
                        if soa_sinfo is not None:
                            emit_args.append(lv_ptr)
                        else:
                            param_is_bptr = self._fixed_array_param_uses_byte_ptr(ct.name, p.ty)
                            raw_fa = f"({lv_ptr})->data"
                            emit_args.append(f"((uint8_t *){raw_fa})" if param_is_bptr else raw_fa)
                        if lv_commit is not None:
                            post_call_commits.append(lv_commit)
                        continue
                    if soa_sinfo is not None:
                        if isinstance(a, IdentExpr):
                            avb = self._lookup_var(a.name)
                            assert avb is not None
                            if param_writable:
                                if avb.is_fixed_array_ptr and not avb.is_fixed_array_const:
                                    emit_args.append(avb.c_name)
                                elif (not avb.is_fixed_array_ptr) and (avb.is_mut or avb.mult == Mult.ONE):
                                    emit_args.append(f"&{avb.c_name}")
                                else:
                                    tmp_fa = self._fresh_tmp("soa_arg")
                                    val_fa = self._emit_fixed_array_value(a, p.ty)
                                    st_prefix = (
                                        "static _Alignas(128) "
                                        if (p_bytes >= _STATIC_BUF_THRESHOLD and self._can_use_static_storage())
                                        else "_Alignas(128) "
                                    )
                                    self._emit_line(f"{st_prefix}{self._c_val_type(p.ty)} {tmp_fa};")
                                    self._emit_line(f"{tmp_fa} = {val_fa};")
                                    emit_args.append(f"&{tmp_fa}")
                            else:
                                if avb.is_fixed_array_ptr:
                                    emit_args.append(avb.c_name)
                                else:
                                    emit_args.append(f"&{avb.c_name}")
                        else:
                            tmp_fa = self._fresh_tmp("soa_arg")
                            val_fa = self._emit_fixed_array_value(a, p.ty)
                            st_prefix = (
                                "static _Alignas(128) "
                                if (p_bytes >= _STATIC_BUF_THRESHOLD and self._can_use_static_storage())
                                else "_Alignas(128) "
                            )
                            self._emit_line(f"{st_prefix}{self._c_val_type(p.ty)} {tmp_fa};")
                            self._emit_line(f"{tmp_fa} = {val_fa};")
                            emit_args.append(f"&{tmp_fa}")
                        continue
                    param_is_bptr = self._fixed_array_param_uses_byte_ptr(ct.name, p.ty)
                    if isinstance(a, IdentExpr):
                        avb = self._lookup_var(a.name)
                        assert avb is not None
                        if param_writable:
                            if avb.is_fixed_array_ptr and not avb.is_fixed_array_const:
                                raw_arg = avb.c_name
                                arg_is_bptr = avb.is_fixed_array_byte_ptr
                            elif (not avb.is_fixed_array_ptr) and (avb.is_mut or avb.mult == Mult.ONE):
                                raw_arg = f"{avb.c_name}.data"
                                arg_is_bptr = False
                            else:
                                tmp_fa = self._fresh_tmp("fa_arg")
                                val_fa = self._emit_fixed_array_value(a, p.ty)
                                st_prefix = (
                                    "static _Alignas(128) "
                                    if (p_bytes >= _STATIC_BUF_THRESHOLD and self._can_use_static_storage())
                                    else ("_Alignas(16) " if p_bytes >= 16 else "")
                                )
                                self._emit_line(f"{st_prefix}{self._c_val_type(p.ty)} {tmp_fa};")
                                self._emit_line(f"{tmp_fa} = {val_fa};")
                                raw_arg = f"{tmp_fa}.data"
                                arg_is_bptr = False
                            if param_is_bptr and not arg_is_bptr:
                                emit_args.append(f"((uint8_t *){raw_arg})")
                            else:
                                emit_args.append(raw_arg)
                        else:
                            if avb.is_fixed_array_ptr:
                                raw_arg = avb.c_name
                                arg_is_bptr = avb.is_fixed_array_byte_ptr
                            else:
                                raw_arg = f"{avb.c_name}.data"
                                arg_is_bptr = False
                            if param_is_bptr and not arg_is_bptr:
                                emit_args.append(f"((const uint8_t *){raw_arg})")
                            else:
                                emit_args.append(raw_arg)
                    else:
                        tmp_fa = self._fresh_tmp("fa_arg")
                        c_fa_ty = self._c_val_type(p.ty)
                        elem_fa_c = self._c_val_type(p.ty.elem)
                        fa_bytes = c_size_estimate(p.ty, self.tc.enums, self.tc.structs)
                        st_prefix = (
                            "static _Alignas(128) "
                            if (fa_bytes >= _STATIC_BUF_THRESHOLD and self._can_use_static_storage())
                            else ("_Alignas(16) " if fa_bytes >= 16 else "")
                        )
                        if isinstance(a, ArrayRepeatExpr):
                            self._emit_line(f"{st_prefix}{c_fa_ty} {tmp_fa};")
                            if self._is_zero_lit_expr(a.value):
                                self._emit_line(f"memset({tmp_fa}.data, 0, sizeof({tmp_fa}.data));")
                            else:
                                r_val = self._emit_expr(a.value)
                                vtmp = self._fresh_tmp("rval")
                                ri = self._fresh_tmp("ri")
                                self._emit_line(f"{elem_fa_c} {vtmp} = {r_val};")
                                self._emit_line(
                                    f"for (size_t {ri} = 0u; {ri} < {p.ty.size}u; ++{ri}) {{ {tmp_fa}.data[{ri}] = {vtmp}; }}"
                                )
                        elif isinstance(a, ArrayFillExpr):
                            self._emit_line(f"{st_prefix}{c_fa_ty} {tmp_fa};")
                            plan_a = self.tc.array_init_plans[id(a)]
                            self._emit_array_fill_into(plan_a, f"{tmp_fa}.data", p.ty, is_byte_ptr=False)
                        elif isinstance(a, ArrayLitExpr):
                            self._emit_line(f"{st_prefix}{c_fa_ty} {tmp_fa};")
                            for idx_e, el in enumerate(a.elems):
                                ev = self._emit_expr(el)
                                self._emit_line(f"{tmp_fa}.data[{idx_e}u] = {ev};")
                        else:
                            val_fa = self._emit_fixed_array_value(a, p.ty)
                            self._emit_line(f"{st_prefix}{c_fa_ty} {tmp_fa};")
                            self._emit_line(f"{tmp_fa} = {val_fa};")
                        if param_is_bptr:
                            cast_t = "uint8_t *" if param_writable else "const uint8_t *"
                            emit_args.append(f"(({cast_t}){tmp_fa}.data)")
                        else:
                            emit_args.append(f"{tmp_fa}.data")
                elif p.by_ref:
                    a = a_unwrapped
                    cur_lv: Expr = a
                    while isinstance(cur_lv, (FieldExpr, IndexExpr)):
                        cur_lv = cur_lv.target
                    if isinstance(cur_lv, IdentExpr):
                        avb_m = self._lookup_var(cur_lv.name)
                        if avb_m is not None:
                            self._record_var_mutation(avb_m.c_name)
                    if isinstance(p.ty, VarArrayTy) and isinstance(a, IdentExpr):
                        avb_va = self._lookup_var(a.name)
                        if avb_va is not None and not avb_va.is_any_array:
                            any_tmp = self._emit_vararray_as_any(a, invalidate_src=False)
                            sc_va = avb_va.storage.storage_class if avb_va.storage else StorageClass.LIFO
                            field_map = {
                                StorageClass.LIFO: "lifo",
                                StorageClass.BIPOLAR: "bip",
                                StorageClass.BIPOLAR_LANE: "mb",
                                StorageClass.RING: "ring",
                                StorageClass.PACKED_COMPACT: "pack",
                                StorageClass.VM_LANE: "vm",
                            }
                            ufld = field_map[sc_va]
                            target_c = avb_va.c_name

                            def _commit_va(_tc: str = target_c, _at: str = any_tmp, _uf: str = ufld) -> None:
                                self._emit_line(f"{_tc} = {_at}.u.{_uf};")

                            emit_args.append(f"&{any_tmp}")
                            post_call_commits.append(_commit_va)
                            continue
                    lv_ptr, lv_commit = self._acquire_lvalue_ptr(a)
                    emit_args.append(lv_ptr)
                    if lv_commit is not None:
                        post_call_commits.append(lv_commit)
                elif isinstance(p.ty, SliceTy):
                    is_restr_sl = self._param_is_all_disjoint(ct.name, pidx)
                    sl_c = self._c_slice_type(p.ty.elem, p.ty.is_mut, is_restrict=is_restr_sl)
                    emit_args.append(self._emit_buf_as_slice(a, p.ty, target_c_type=sl_c))
                elif isinstance(p.ty, VarArrayTy) and view_mode is not None:
                    assert isinstance(a, IdentExpr)
                    avb = self._lookup_var(a.name)
                    assert avb is not None
                    is_restr_view = self._param_is_all_disjoint(ct.name, pidx)
                    view_c = self._c_view_type(p.ty.elem, view_mode, is_restrict=is_restr_view)
                    hoisted_h = self._hoisted_arrays.get(a.name)
                    if (
                        hoisted_h is not None
                        and hoisted_h.var_c_name == avb.c_name
                        and (view_mode == "ro" or hoisted_h.is_writable)
                    ):
                        vtmp = self._fresh_tmp("vw")
                        vw_cast = "(uint8_t *)(void *)" if view_mode == "rw" else "(const uint8_t *)(const void *)"
                        vw_ptr = hoisted_h.ptr_c if hoisted_h.is_byte_ptr else f"({vw_cast}{hoisted_h.ptr_c})"
                        self._emit_line(
                            f"{view_c} {vtmp} = {{ .data = {vw_ptr}, .len = {hoisted_h.len_c} }};"
                        )
                        emit_args.append(vtmp)
                    elif avb.unboxed_view_mode is not None:
                        if avb.unboxed_view_c_type == view_c:
                            emit_args.append(avb.c_name)
                        else:
                            vtmp = self._fresh_tmp("vw")
                            self._emit_line(
                                f"{view_c} {vtmp} = {{ .data = {avb.c_name}.data, .len = {avb.c_name}.len }};"
                            )
                            emit_args.append(vtmp)
                    else:
                        arr_ptr = self._var_ptr_expr(avb)
                        rt_view_ty = "ZcRtContigView" if view_mode == "rw" else "ZcRtConstContigView"
                        req_fn = "zc_rt_require_view_rw" if view_mode == "rw" else "zc_rt_require_view_ro"
                        rvtmp = self._fresh_tmp("rtv")
                        vtmp = self._fresh_tmp("vw")
                        if avb.is_any_array:
                            self._emit_line(
                                f"{rt_view_ty} {rvtmp} = {req_fn}(zc_rt_any_view_{view_mode}({arr_ptr}));"
                            )
                        else:
                            sc_cls = avb.storage.storage_class if avb.storage else StorageClass.LIFO
                            fn_map = {
                                StorageClass.LIFO: f"zc_rt_lifo_view_{view_mode}",
                                StorageClass.BIPOLAR: f"zc_rt_bip_view_{view_mode}",
                                StorageClass.BIPOLAR_LANE: f"zc_rt_mb_view_{view_mode}",
                                StorageClass.VM_LANE: f"zc_rt_vm_view_{view_mode}",
                            }
                            self._emit_line(f"{rt_view_ty} {rvtmp} = {req_fn}({fn_map[sc_cls]}({arr_ptr}));")
                        self._emit_line(
                            f"{view_c} {vtmp} = {{ .data = {rvtmp}.data, .len = {rvtmp}.len }};"
                        )
                        emit_args.append(vtmp)
                elif isinstance(p.ty, VarArrayTy):
                    if isinstance(a, IdentExpr) and (p.is_mut or p.mult == Mult.ONE):
                        avb_m = self._lookup_var(a.name)
                        if avb_m is not None:
                            self._record_var_mutation(avb_m.c_name)
                    emit_args.append(
                        self._emit_vararray_as_any(a, invalidate_src=(p.mult == Mult.ONE))
                    )
                elif self._param_is_const_ref(ct.name, p):
                    if self._is_direct_addressable_lvalue(a):
                        emit_args.append(f"&({self._emit_lvalue(a)})")
                    else:
                        cr_tmp = self._fresh_tmp("cref")
                        cr_val = self._emit_expr(a)
                        self._emit_line(f"{self._c_val_type(p.ty)} {cr_tmp} = {cr_val};")
                        emit_args.append(f"&{cr_tmp}")
                else:
                    emit_args.append(self._emit_expr(a))
            ret_ty = self.tc.type_of(expr)
            call_str = f"zc_fn_{_mangle_ident(ct.name)}(" + ", ".join(emit_args) + ")"
            if is_unit_or_void(ret_ty):
                self._emit_line(call_str + ";")
                for cm in post_call_commits:
                    cm()
                return "0u"
            hoist_call_reg = (
                self._fn_caller_reg_var is not None
                and self._fn_region_var is not None
                and self._cur_ret_type is not None
                and self._type_contains_vararray(self._cur_ret_type)
                and self._type_contains_vararray(ret_ty)
            )
            saved_reg: Optional[str] = None
            if hoist_call_reg:
                saved_reg = self._fresh_tmp("svreg")
                self._emit_line(f"uint32_t {saved_reg} = zc_env->cur_region;")
                self._emit_line(
                    f"if (zc_env->cur_region == {self._fn_region_var}) {{ zc_env->cur_region = {self._fn_caller_reg_var}; }}"
                )
            tmp = self._fresh_tmp("call")
            self._emit_line(f"{self._c_type(ret_ty)} {tmp} = {call_str};")
            if saved_reg is not None:
                self._emit_line(f"zc_env->cur_region = {saved_reg};")
            for cm in post_call_commits:
                cm()
            return tmp

        # Closure / local callable invocation
        callee_val = self._emit_expr(expr.callee)
        callee_ty = self.tc.type_of(expr.callee)
        emit_args = ["zc_env", f"({callee_val}).env"]
        if isinstance(callee_ty, FnTy):
            for a, pt in zip(expr.args, callee_ty.params):
                if isinstance(pt, VarArrayTy):
                    emit_args.append(self._emit_vararray_as_any(a, invalidate_src=True))
                elif isinstance(pt, SliceTy):
                    emit_args.append(self._emit_buf_as_slice(a, pt))
                else:
                    emit_args.append(self._emit_expr(a))
        else:
            emit_args.extend(self._emit_expr(a) for a in expr.args)
        ret_ty = self.tc.type_of(expr)
        call_str = f"({callee_val}).call(" + ", ".join(emit_args) + ")"
        if is_unit_or_void(ret_ty):
            self._emit_line(call_str + ";")
            return "0u"
        tmp = self._fresh_tmp("clocall")
        self._emit_line(f"{self._c_type(ret_ty)} {tmp} = {call_str};")
        return tmp

    def _emit_slice_read(
        self,
        arr_expr: Expr,
        off_expr: Expr,
        width: int,
        ret_c: str,
        loader_c: str,
        node_id: int,
    ) -> str:
        off_val = self._emit_expr(off_expr)
        arr_ty = self.tc.type_of(arr_expr)
        elide = self._can_elide_bounds_check(arr_expr, off_expr, width=width)
        if isinstance(arr_expr, IdentExpr) and arr_expr.name in self._hoisted_arrays:
            h = self._hoisted_arrays[arr_expr.name]
            vb_chk = self._lookup_var(arr_expr.name)
            if vb_chk is not None and vb_chk.c_name == h.var_c_name:
                if node_id not in h.unchecked_node_ids and not elide:
                    self._emit_line(
                        f"zc_rt_check_slice((uint64_t)({off_val}), {width}u, (uint64_t){h.len_c}, \"slice read OOB\");"
                    )
                if h.is_byte_ptr:
                    if h.elem_ty == U8_TY:
                        ptr_expr = f"({h.ptr_c} + (size_t)({off_val}))"
                    else:
                        ptr_expr = f"({h.ptr_c} + (size_t)({off_val}) * sizeof({h.elem_c}))"
                else:
                    ptr_expr = f"((const uint8_t *)({h.ptr_c} + (size_t)({off_val})))"
                return f"{loader_c}({ptr_expr})"

        if isinstance(arr_ty, FixedArrayTy):
            elem_c = self._c_val_type(arr_ty.elem)
            is_bptr = False
            if isinstance(arr_expr, IdentExpr):
                vb = self._lookup_var(arr_expr.name)
                assert vb is not None
                data_expr = vb.c_name if vb.is_fixed_array_ptr else f"{vb.c_name}.data"
                is_bptr = vb.is_fixed_array_byte_ptr
            elif self._is_cimport_raw_array_field(arr_expr):
                data_expr = f"({self._emit_lvalue(arr_expr)})"
            elif self._is_direct_addressable_lvalue(arr_expr):
                data_expr = f"({self._emit_lvalue(arr_expr)}).data"
            else:
                tval = self._emit_expr(arr_expr)
                ttmp = self._fresh_tmp("fat")
                self._emit_line(f"{self._c_val_type(arr_ty)} {ttmp} = {tval};")
                data_expr = f"{ttmp}.data"
            if not elide:
                self._emit_line(
                    f"zc_rt_check_slice((uint64_t)({off_val}), {width}u, {arr_ty.size}u, \"fixed array slice read OOB\");"
                )
            if is_bptr:
                ptr_expr = f"({data_expr} + (size_t)({off_val}) * sizeof({elem_c}))"
            elif arr_ty.elem == U8_TY:
                ptr_expr = f"({data_expr} + (size_t)({off_val}))"
            else:
                ptr_expr = f"((const uint8_t *)({data_expr} + (size_t)({off_val})))"
            return f"{loader_c}({ptr_expr})"

        if isinstance(arr_ty, SliceTy):
            elem_c = self._c_val_type(arr_ty.elem)
            if isinstance(arr_expr, IdentExpr):
                svb = self._lookup_var(arr_expr.name)
                assert svb is not None
                s_ref = f"(*{svb.c_name})" if svb.is_pointer_param else svb.c_name
            else:
                s_val = self._emit_expr(arr_expr)
                stmp = self._fresh_tmp("slrd")
                self._emit_line(f"{self._c_type(arr_ty)} {stmp} = {s_val};")
                s_ref = stmp
            if not elide:
                self._emit_line(
                    f"zc_rt_check_slice((uint64_t)({off_val}), {width}u, (uint64_t){s_ref}.len, \"slice read OOB\");"
                )
            if arr_ty.elem == U8_TY:
                ptr_expr = f"({s_ref}.data + (size_t)({off_val}))"
            else:
                ptr_expr = f"({s_ref}.data + (size_t)({off_val}) * sizeof({elem_c}))"
            return f"{loader_c}({ptr_expr})"

        arr_vb = self._resolve_var_binding(arr_expr)
        assert isinstance(arr_ty, VarArrayTy)
        elem_c = self._c_val_type(arr_ty.elem)
        if arr_vb.unboxed_view_mode is not None:
            if not elide:
                self._emit_line(
                    f"zc_rt_check_slice((uint64_t)({off_val}), {width}u, (uint64_t){arr_vb.c_name}.len, \"view slice read OOB\");"
                )
            if arr_ty.elem == U8_TY:
                ptr_expr = f"({arr_vb.c_name}.data + (size_t)({off_val}))"
            else:
                ptr_expr = f"({arr_vb.c_name}.data + (size_t)({off_val}) * sizeof({elem_c}))"
            return f"{loader_c}({ptr_expr})"

        arr_ptr = self._var_ptr_expr(arr_vb)
        sc_cls = arr_vb.storage.storage_class if arr_vb.storage else StorageClass.LIFO
        if arr_vb.is_any_array or sc_cls == StorageClass.RING:
            sb = self._fresh_tmp("sb")
            self._emit_line(f"_Alignas(32) uint8_t {sb}[(size_t){width}u * sizeof({elem_c})];")
            fn_rd = "zc_rt_any_read_elems" if arr_vb.is_any_array else "zc_rt_ring_read_elems"
            self._emit_line(f"{fn_rd}({arr_ptr}, (uint64_t)({off_val}), {width}u, {sb});")
            return f"{loader_c}({sb})"

        fn_map = {
            StorageClass.LIFO: "zc_rt_lifo_view_ro",
            StorageClass.BIPOLAR: "zc_rt_bip_view_ro",
            StorageClass.BIPOLAR_LANE: "zc_rt_mb_view_ro",
            StorageClass.PACKED_COMPACT: "zc_rt_pack_view_ro",
            StorageClass.VM_LANE: "zc_rt_vm_view_ro",
        }
        vtmp = self._fresh_tmp("sv")
        self._emit_line(
            f"ZcRtConstContigView {vtmp} = zc_rt_require_view_ro({fn_map[sc_cls]}({arr_ptr}));"
        )
        self._emit_line(
            f"zc_rt_check_slice((uint64_t)({off_val}), {width}u, (uint64_t){vtmp}.len, \"vararray slice read OOB\");"
        )
        if arr_ty.elem == U8_TY:
            ptr_expr = f"({vtmp}.data + (size_t)({off_val}))"
        else:
            ptr_expr = f"({vtmp}.data + (size_t)({off_val}) * sizeof({elem_c}))"
        _ = ret_c
        return f"{loader_c}({ptr_expr})"

    def _emit_slice_write(
        self,
        arr_expr: Expr,
        off_expr: Expr,
        val_expr: Expr,
        width: int,
        val_c: str,
        storer_c: str,
        node_id: int,
    ) -> str:
        off_val = self._emit_expr(off_expr)
        rhs_val = self._emit_expr(val_expr)
        arr_ty = self.tc.type_of(arr_expr)
        elide = self._can_elide_bounds_check(arr_expr, off_expr, width=width)
        if isinstance(arr_expr, IdentExpr) and arr_expr.name in self._hoisted_arrays:
            h = self._hoisted_arrays[arr_expr.name]
            vb_chk = self._lookup_var(arr_expr.name)
            if vb_chk is not None and vb_chk.c_name == h.var_c_name and h.is_writable:
                if node_id not in h.unchecked_node_ids and not elide:
                    self._emit_line(
                        f"zc_rt_check_slice((uint64_t)({off_val}), {width}u, (uint64_t){h.len_c}, \"slice write OOB\");"
                    )
                if h.is_byte_ptr:
                    if h.elem_ty == U8_TY:
                        ptr_expr = f"({h.ptr_c} + (size_t)({off_val}))"
                    else:
                        ptr_expr = f"({h.ptr_c} + (size_t)({off_val}) * sizeof({h.elem_c}))"
                else:
                    ptr_expr = f"((uint8_t *)({h.ptr_c} + (size_t)({off_val})))"
                self._emit_line(f"{storer_c}({ptr_expr}, {rhs_val});")
                return "0u"

        if isinstance(arr_ty, FixedArrayTy):
            elem_c = self._c_val_type(arr_ty.elem)
            is_bptr = False
            if isinstance(arr_expr, IdentExpr):
                vb = self._lookup_var(arr_expr.name)
                assert vb is not None
                data_expr = vb.c_name if vb.is_fixed_array_ptr else f"{vb.c_name}.data"
                is_bptr = vb.is_fixed_array_byte_ptr
            elif self._is_cimport_raw_array_field(arr_expr):
                data_expr = f"({self._emit_lvalue(arr_expr)})"
            else:
                base_lv = self._emit_lvalue(arr_expr)
                data_expr = f"({base_lv}).data"
            if not elide:
                self._emit_line(
                    f"zc_rt_check_slice((uint64_t)({off_val}), {width}u, {arr_ty.size}u, \"fixed array slice write OOB\");"
                )
            if is_bptr:
                ptr_expr = f"({data_expr} + (size_t)({off_val}) * sizeof({elem_c}))"
            elif arr_ty.elem == U8_TY:
                ptr_expr = f"({data_expr} + (size_t)({off_val}))"
            else:
                ptr_expr = f"((uint8_t *)({data_expr} + (size_t)({off_val})))"
            self._emit_line(f"{storer_c}({ptr_expr}, {rhs_val});")
            return "0u"

        if isinstance(arr_ty, SliceTy):
            elem_c = self._c_val_type(arr_ty.elem)
            if isinstance(arr_expr, IdentExpr):
                svb = self._lookup_var(arr_expr.name)
                assert svb is not None
                s_ref = f"(*{svb.c_name})" if svb.is_pointer_param else svb.c_name
            else:
                s_val = self._emit_expr(arr_expr)
                stmp = self._fresh_tmp("slwr")
                self._emit_line(f"{self._c_type(arr_ty)} {stmp} = {s_val};")
                s_ref = stmp
            if not elide:
                self._emit_line(
                    f"zc_rt_check_slice((uint64_t)({off_val}), {width}u, (uint64_t){s_ref}.len, \"slice write OOB\");"
                )
            if arr_ty.elem == U8_TY:
                ptr_expr = f"({s_ref}.data + (size_t)({off_val}))"
            else:
                ptr_expr = f"({s_ref}.data + (size_t)({off_val}) * sizeof({elem_c}))"
            self._emit_line(f"{storer_c}({ptr_expr}, {rhs_val});")
            return "0u"

        arr_vb = self._resolve_var_binding(arr_expr)
        assert isinstance(arr_ty, VarArrayTy)
        elem_c = self._c_val_type(arr_ty.elem)
        if arr_vb.unboxed_view_mode is not None:
            if not elide:
                self._emit_line(
                    f"zc_rt_check_slice((uint64_t)({off_val}), {width}u, (uint64_t){arr_vb.c_name}.len, \"view slice write OOB\");"
                )
            if arr_ty.elem == U8_TY:
                ptr_expr = f"({arr_vb.c_name}.data + (size_t)({off_val}))"
            else:
                ptr_expr = f"({arr_vb.c_name}.data + (size_t)({off_val}) * sizeof({elem_c}))"
            self._emit_line(f"{storer_c}({ptr_expr}, {rhs_val});")
            return "0u"

        arr_ptr = self._var_ptr_expr(arr_vb)
        sc_cls = arr_vb.storage.storage_class if arr_vb.storage else StorageClass.LIFO
        if arr_vb.is_any_array or sc_cls == StorageClass.RING:
            sb = self._fresh_tmp("sb")
            self._emit_line(f"_Alignas(32) uint8_t {sb}[(size_t){width}u * sizeof({elem_c})];")
            self._emit_line(f"{storer_c}({sb}, {rhs_val});")
            fn_wr = "zc_rt_any_write_elems" if arr_vb.is_any_array else "zc_rt_ring_write_elems"
            self._emit_line(f"{fn_wr}({arr_ptr}, (uint64_t)({off_val}), {width}u, {sb});")
            _ = val_c
            return "0u"

        fn_map = {
            StorageClass.LIFO: "zc_rt_lifo_view_rw",
            StorageClass.BIPOLAR: "zc_rt_bip_view_rw",
            StorageClass.BIPOLAR_LANE: "zc_rt_mb_view_rw",
            StorageClass.PACKED_COMPACT: "zc_rt_pack_view_rw",
            StorageClass.VM_LANE: "zc_rt_vm_view_rw",
        }
        vtmp = self._fresh_tmp("sv")
        self._emit_line(
            f"ZcRtContigView {vtmp} = zc_rt_require_view_rw({fn_map[sc_cls]}({arr_ptr}));"
        )
        self._emit_line(
            f"zc_rt_check_slice((uint64_t)({off_val}), {width}u, (uint64_t){vtmp}.len, \"vararray slice write OOB\");"
        )
        if arr_ty.elem == U8_TY:
            ptr_expr = f"({vtmp}.data + (size_t)({off_val}))"
        else:
            ptr_expr = f"({vtmp}.data + (size_t)({off_val}) * sizeof({elem_c}))"
        self._emit_line(f"{storer_c}({ptr_expr}, {rhs_val});")
        _ = val_c
        return "0u"

    def _collect_mutated_var_names(self, node: object) -> Set[str]:
        """Conservatively collect all local variable names that may be mutated inside a function body."""
        out: Set[str] = set()

        def _walk(n: object) -> None:
            if n is None:
                return
            if isinstance(n, AssignStmt):
                if isinstance(n.target, IdentExpr):
                    out.add(n.target.name)
                _walk(n.target)
                _walk(n.value)
                return
            if isinstance(n, UnaryExpr) and n.op == "&" and isinstance(n.operand, IdentExpr):
                out.add(n.operand.name)
            if isinstance(n, CallExpr):
                ct = self.tc.call_targets.get(id(n))
                if ct is not None and ct.kind == "fn" and ct.name in self.tc.fns:
                    finfo = self.tc.fns[ct.name]
                    for pidx, arg in enumerate(n.args):
                        if pidx < len(finfo.params) and (finfo.params[pidx].is_mut or finfo.params[pidx].by_ref):
                            if isinstance(arg, IdentExpr):
                                out.add(arg.name)
            if isinstance(n, (WhileStmt, IfExpr)):
                for ci in n.cond_inits:
                    if not ci.is_decl:
                        out.add(ci.name)
            if hasattr(n, "__dict__"):
                for v in vars(n).values():
                    if isinstance(v, (list, tuple)):
                        for el in v:
                            _walk(el)
                    elif hasattr(v, "__dict__"):
                        _walk(v)

        _walk(node)
        return out

    def _is_nibble_proven_simd(self, expr: Expr) -> bool:
        """Return True iff every byte lane of `expr` (u8x16/u8x32) is statically proven in [0..15]."""
        if isinstance(expr, IdentExpr):
            vb = self._lookup_var(expr.name)
            return vb is not None and vb.nibble_proven
        if isinstance(expr, CallExpr):
            ct = self.tc.call_targets.get(id(expr))
            if ct is None or ct.kind != "builtin":
                return False
            if ct.name in ("u8x16_shr4", "u8x32_shr4"):
                return True
            if ct.name in ("u8x16_splat", "u8x32_splat") and len(expr.args) == 1:
                mv = self._const_int_expr(expr.args[0])
                return mv is not None and 0 <= mv <= 15
            if ct.name in ("u8x16_and", "u8x32_and") and len(expr.args) == 2:
                return self._is_nibble_proven_simd(expr.args[0]) or self._is_nibble_proven_simd(expr.args[1])
            if ct.name in ("u8x16_or", "u8x32_or") and len(expr.args) == 2:
                return self._is_nibble_proven_simd(expr.args[0]) and self._is_nibble_proven_simd(expr.args[1])
            if ct.name == "u8x16_select" and len(expr.args) == 3:
                return self._is_nibble_proven_simd(expr.args[1]) and self._is_nibble_proven_simd(expr.args[2])
        return False

    def _emit_builtin_call(self, bname: str, expr: CallExpr) -> str:
        if bname in ("magic_div_u32_buf", "magic_mod_u32_buf"):
            dst_e, src_e, d_e = expr.args[0], expr.args[1], expr.args[2]
            dst_ty = self.tc.type_of(dst_e)
            src_ty = self.tc.type_of(src_e)
            d_val = self._emit_expr(d_e)
            is_div = bname == "magic_div_u32_buf"
            # Fast zero-copy path when both buffers are typed [u32; N] (not byte-ptr)
            typed_dst: Optional[Tuple[str, int]] = None
            typed_src: Optional[Tuple[str, int]] = None
            if isinstance(dst_ty, FixedArrayTy) and isinstance(dst_e, IdentExpr):
                dvb = self._lookup_var(dst_e.name)
                if dvb is not None and not dvb.is_fixed_array_byte_ptr:
                    typed_dst = (dvb.c_name if dvb.is_fixed_array_ptr else f"{dvb.c_name}.data", dst_ty.size)
            if isinstance(src_ty, FixedArrayTy) and isinstance(src_e, IdentExpr):
                svb = self._lookup_var(src_e.name)
                if svb is not None and not svb.is_fixed_array_byte_ptr:
                    typed_src = (svb.c_name if svb.is_fixed_array_ptr else f"{svb.c_name}.data", src_ty.size)
            if typed_dst is not None and typed_src is not None:
                fn_c = "zc_rt_magic_div_u32_typed" if is_div else "zc_rt_magic_mod_u32_typed"
                self._emit_line(
                    f"{fn_c}({typed_dst[0]}, {typed_dst[1]}u, {typed_src[0]}, {typed_src[1]}u, (uint32_t)({d_val}));"
                )
            else:
                dst_sl = self._emit_buf_as_slice(dst_e, SliceTy(U32_TY, is_mut=True))
                src_sl = self._emit_buf_as_slice(src_e, SliceTy(U32_TY, is_mut=False))
                fn_c = "zc_rt_magic_div_u32_bytes" if is_div else "zc_rt_magic_mod_u32_bytes"
                self._emit_line(
                    f"{fn_c}(({dst_sl}).data, ({dst_sl}).len, ({src_sl}).data, ({src_sl}).len, (uint32_t)({d_val}));"
                )
            return "0u"

        if bname == "select":
            res_ty = self.tc.type_of(expr)
            c_val = self._emit_expr(expr.args[0])
            a_val = self._emit_expr(expr.args[1])
            b_val = self._emit_expr(expr.args[2])
            tc_tmp = self._fresh_tmp("selc")
            ta_tmp = self._fresh_tmp("sela")
            tb_tmp = self._fresh_tmp("selb")
            res_c = self._c_val_type(res_ty)
            self._emit_line(f"bool {tc_tmp} = {_strip_outer_parens(c_val)};")
            self._emit_line(f"{res_c} {ta_tmp} = {a_val};")
            self._emit_line(f"{res_c} {tb_tmp} = {b_val};")
            suf = self._scalar_select_suffix(res_ty)
            if suf is not None:
                return f"zc_rt_select_{suf}({tc_tmp}, {ta_tmp}, {tb_tmp})"
            return f"({tc_tmp} ? {ta_tmp} : {tb_tmp})"

        if bname in ("min", "max"):
            res_ty = self.tc.type_of(expr)
            a_val = self._emit_expr(expr.args[0])
            b_val = self._emit_expr(expr.args[1])
            ta_tmp = self._fresh_tmp("mna")
            tb_tmp = self._fresh_tmp("mnb")
            res_c = self._c_val_type(res_ty)
            self._emit_line(f"{res_c} {ta_tmp} = {a_val};")
            self._emit_line(f"{res_c} {tb_tmp} = {b_val};")
            op = "<" if bname == "min" else ">"
            suf = self._scalar_select_suffix(res_ty)
            if suf is not None:
                return f"zc_rt_select_{suf}({ta_tmp} {op} {tb_tmp}, {ta_tmp}, {tb_tmp})"
            return f"(({ta_tmp} {op} {tb_tmp}) ? {ta_tmp} : {tb_tmp})"

        if bname == "clamp":
            res_ty = self.tc.type_of(expr)
            x_val = self._emit_expr(expr.args[0])
            lo_val = self._emit_expr(expr.args[1])
            hi_val = self._emit_expr(expr.args[2])
            tx = self._fresh_tmp("clx")
            tlo = self._fresh_tmp("cllo")
            thi = self._fresh_tmp("clhi")
            tm = self._fresh_tmp("clm")
            res_c = self._c_val_type(res_ty)
            self._emit_line(f"{res_c} {tx} = {x_val};")
            self._emit_line(f"{res_c} {tlo} = {lo_val};")
            self._emit_line(f"{res_c} {thi} = {hi_val};")
            suf = self._scalar_select_suffix(res_ty)
            if suf is not None:
                self._emit_line(f"{res_c} {tm} = zc_rt_select_{suf}({tx} < {tlo}, {tlo}, {tx});")
                return f"zc_rt_select_{suf}({tm} > {thi}, {thi}, {tm})"
            self._emit_line(f"{res_c} {tm} = (({tx} < {tlo}) ? {tlo} : {tx});")
            return f"(({tm} > {thi}) ? {thi} : {tm})"

        if bname == "abs":
            res_ty = self.tc.type_of(expr)
            x_val = self._emit_expr(expr.args[0])
            tx = self._fresh_tmp("absx")
            res_c = self._c_val_type(res_ty)
            self._emit_line(f"{res_c} {tx} = {x_val};")
            if res_ty == F32_TY:
                return f"fabsf({tx})"
            if res_ty == F64_TY:
                return f"fabs({tx})"
            if is_signed_int_type(res_ty):
                assert isinstance(res_ty, PrimTy)
                ii = parse_int_prim_name(res_ty.name)
                assert ii is not None
                _, width = ii
                return f"(({res_c})zc_rt_sext_i64((uint64_t)zc_rt_abs_i64((int64_t){tx}), {width}u))"
            return tx

        if bname == "raw_read":
            p_val = self._emit_expr(expr.args[0])
            res_ty = self.tc.type_of(expr)
            res_c = self._c_val_type(res_ty)
            out = self._fresh_tmp("rread")
            self._emit_line(f"{res_c} {out};")
            self._emit_line(f"memcpy(&{out}, {p_val}, sizeof({res_c}));")
            return self._normalize_int_c(out, res_ty)

        if bname == "raw_write":
            p_val = self._emit_expr(expr.args[0])
            v_val = self._emit_expr(expr.args[1])
            val_ty = self.tc.type_of(expr.args[1])
            val_c = self._c_val_type(val_ty)
            vtmp = self._fresh_tmp("rwr")
            self._emit_line(f"{val_c} {vtmp} = {v_val};")
            self._emit_line(f"memcpy({p_val}, &{vtmp}, sizeof({val_c}));")
            return "0u"

        if bname == "ptr_add":
            p_ty = self.tc.type_of(expr.args[0])
            assert isinstance(p_ty, PtrTy)
            p_val = self._emit_expr(expr.args[0])
            off_val = self._emit_expr(expr.args[1])
            if is_unit_or_void(p_ty.elem):
                c_bptr = "const uint8_t *" if p_ty.is_const else "uint8_t *"
                c_rptr = "const void *" if p_ty.is_const else "void *"
                return f"(({c_rptr})(({c_bptr})({p_val}) + (ptrdiff_t)({off_val})))"
            return f"(({p_val}) + (ptrdiff_t)({off_val}))"

        if bname in _SIMD_PURE_C_FN:
            arg_vals = [self._emit_expr(a) for a in expr.args]
            c_fn = _SIMD_PURE_C_FN[bname]
            if bname in ("u8x16_tbl", "u8x32_tbl", "u8x32_tbl32") and len(expr.args) == 2:
                if self._is_nibble_proven_simd(expr.args[1]):
                    c_fn = f"{c_fn}_nibble"
            return f"{c_fn}(" + ", ".join(arg_vals) + ")"

        if bname in _SIMD_LOAD_INFO:
            ret_c, loader_c, width, _ = _SIMD_LOAD_INFO[bname]
            return self._emit_slice_read(expr.args[0], expr.args[1], width, ret_c, loader_c, id(expr))

        if bname in _SIMD_STORE_INFO:
            val_c, storer_c, width, _ = _SIMD_STORE_INFO[bname]
            return self._emit_slice_write(expr.args[0], expr.args[1], expr.args[2], width, val_c, storer_c, id(expr))

        if bname in _WIRE_READ_INFO:
            ret_c, loader_c, width = _WIRE_READ_INFO[bname]
            return self._emit_slice_read(expr.args[0], expr.args[1], width, ret_c, loader_c, id(expr))

        if bname in _WIRE_WRITE_INFO:
            val_c, storer_c, width = _WIRE_WRITE_INFO[bname]
            return self._emit_slice_write(expr.args[0], expr.args[1], expr.args[2], width, val_c, storer_c, id(expr))

        if bname in ("slice", "mut_slice"):
            res_ty = self.tc.type_of(expr)
            assert isinstance(res_ty, SliceTy)
            c_ty = self._c_type(res_ty)
            elem_c = self._c_val_type(res_ty.elem)
            base_s = self._emit_buf_as_slice(expr.args[0], res_ty, target_c_type=c_ty)
            off_val = self._emit_expr(expr.args[1])
            len_val = self._emit_expr(expr.args[2])
            off_u = self._fresh_tmp("sloff")
            len_u = self._fresh_tmp("sllen")
            self._emit_line(f"uint64_t {off_u} = (uint64_t)({off_val});")
            self._emit_line(f"uint64_t {len_u} = (uint64_t)({len_val});")
            self._emit_line(
                f"zc_rt_check_slice({off_u}, {len_u}, (uint64_t)({base_s}).len, \"subslice OOB\");"
            )
            sub_s = self._fresh_tmp("subsl")
            base_nonnull = isinstance(self.tc.type_of(expr.args[0]), FixedArrayTy)
            if res_ty.elem == U8_TY:
                data_off = (
                    f"(({base_s}).data + (size_t){off_u})"
                    if base_nonnull
                    else f"(({off_u} == 0u) ? ({base_s}).data : (({base_s}).data + (size_t){off_u}))"
                )
            else:
                data_off = (
                    f"(({base_s}).data + (size_t){off_u} * sizeof({elem_c}))"
                    if base_nonnull
                    else f"(({off_u} == 0u) ? ({base_s}).data : (({base_s}).data + (size_t){off_u} * sizeof({elem_c})))"
                )
            typed_sub_init = ""
            if self._slice_has_typed_field(res_ty.elem):
                typed_sub_init = (
                    f", .typed = ((({base_s}).typed != NULL) ? (({base_s}).typed + (size_t){off_u}) : NULL)"
                )
            self._emit_line(
                f"{c_ty} {sub_s} = {{ .data = {data_off}{typed_sub_init}, .len = (uint32_t){len_u} }};"
            )
            return sub_s

        if bname in ("as_bytes_ptr", "as_mut_bytes_ptr"):
            arr_ty = self.tc.type_of(expr.args[0])
            if isinstance(arr_ty, SliceTy):
                s_val = self._emit_expr(expr.args[0])
                if bname == "as_bytes_ptr":
                    return f"((uint8_t *)({s_val}).data)"
                return f"(({s_val}).data)"
            if isinstance(arr_ty, FixedArrayTy):
                if isinstance(expr.args[0], IdentExpr):
                    vb = self._resolve_var_binding(expr.args[0])
                    data_expr = vb.c_name if vb.is_fixed_array_ptr else f"{vb.c_name}.data"
                elif self._is_cimport_raw_array_field(expr.args[0]):
                    base_lv = self._emit_lvalue(expr.args[0])
                    data_expr = f"({base_lv})"
                elif isinstance(expr.args[0], (FieldExpr, IndexExpr)):
                    base_lv = self._emit_lvalue(expr.args[0])
                    data_expr = f"({base_lv}).data"
                else:
                    tval = self._emit_fixed_array_value(expr.args[0], arr_ty)
                    ttmp = self._fresh_tmp("fat")
                    self._emit_line(f"{self._c_val_type(arr_ty)} {ttmp} = {tval};")
                    data_expr = f"{ttmp}.data"
                if bname == "as_bytes_ptr":
                    return f"((uint8_t *){data_expr})"
                return f"({data_expr})"
            arr_vb = self._resolve_var_binding(expr.args[0])
            assert isinstance(arr_ty, VarArrayTy)
            if arr_vb.unboxed_view_mode is not None:
                if bname == "as_bytes_ptr":
                    return f"((uint8_t *){arr_vb.c_name}.data)"
                return f"({arr_vb.c_name}.data)"
            sc_cls = arr_vb.storage.storage_class if arr_vb.storage else StorageClass.LIFO
            arr_ptr = self._var_ptr_expr(arr_vb)
            if arr_vb.is_any_array:
                if bname == "as_bytes_ptr":
                    return f"((uint8_t *)zc_rt_require_view_ro(zc_rt_any_view_ro({arr_ptr})).data)"
                return f"(zc_rt_require_view_rw(zc_rt_any_view_rw({arr_ptr})).data)"
            if sc_cls == StorageClass.RING:
                raise ZcError.single(
                    code="E2006",
                    message=f"cannot take contiguous `{bname}` of circular `RING` buffer",
                    span=expr.span,
                )
            mode_suf = "ro" if bname == "as_bytes_ptr" else "rw"
            req_fn = "zc_rt_require_view_ro" if bname == "as_bytes_ptr" else "zc_rt_require_view_rw"
            fn_map = {
                StorageClass.LIFO: f"zc_rt_lifo_view_{mode_suf}",
                StorageClass.BIPOLAR: f"zc_rt_bip_view_{mode_suf}",
                StorageClass.BIPOLAR_LANE: f"zc_rt_mb_view_{mode_suf}",
                StorageClass.PACKED_COMPACT: f"zc_rt_pack_view_{mode_suf}",
                StorageClass.VM_LANE: f"zc_rt_vm_view_{mode_suf}",
            }
            if bname == "as_bytes_ptr":
                return f"((uint8_t *){req_fn}({fn_map[sc_cls]}({arr_ptr})).data)"
            return f"({req_fn}({fn_map[sc_cls]}({arr_ptr})).data)"

        if bname == "drop":
            arg_v = self._emit_expr(expr.args[0])
            if arg_v != "0u":
                self._emit_line(f"(void)({arg_v}); /* [ZC LINEAR] zero-cost consume */")
            return "0u"

        if bname == "zeroed":
            zty = self.tc.type_of(expr)
            zc_ty = self._c_val_type(zty)
            ztmp = self._fresh_tmp("zero")
            self._emit_line(f"{zc_ty} {ztmp};")
            self._emit_line(f"memset(&{ztmp}, 0, sizeof({ztmp}));")
            return ztmp

        if bname in ("len", "cap", "as_ptr", "push", "pop", "get", "set"):
            arr_ty = self.tc.type_of(expr.args[0])
            if bname == "as_ptr" and isinstance(arr_ty, (StructTy, PrimTy)):
                elem_c = self._c_val_type(arr_ty)
                res_p_ty = self.tc.type_of(expr)
                is_const_p = isinstance(res_p_ty, PtrTy) and res_p_ty.is_const
                p_qual = "const " if is_const_p else ""
                arg0 = expr.args[0]
                if isinstance(arg0, IdentExpr):
                    vb = self._resolve_var_binding(arg0)
                    if not is_const_p:
                        self._record_var_mutation(vb.c_name)
                    if vb.is_pointer_param:
                        return f"(({p_qual}{elem_c} *){vb.c_name})"
                    return f"(({p_qual}{elem_c} *)&{vb.c_name})"
                root_lv: Expr = arg0
                while isinstance(root_lv, (FieldExpr, IndexExpr)):
                    root_lv = root_lv.target
                if not is_const_p and isinstance(root_lv, IdentExpr):
                    rvb = self._lookup_var(root_lv.name)
                    if rvb is not None:
                        self._record_var_mutation(rvb.c_name)
                lv_c = self._emit_lvalue(arg0)
                return f"(({p_qual}{elem_c} *)&({lv_c}))"
            if isinstance(arr_ty, SliceTy):
                if bname == "len":
                    s_val = self._emit_expr(expr.args[0])
                    return f"((int64_t)({s_val}).len)"
                if bname == "as_ptr":
                    elem_c = self._c_val_type(arr_ty.elem)
                    res_p_ty = self.tc.type_of(expr)
                    p_qual = "const " if (isinstance(res_p_ty, PtrTy) and res_p_ty.is_const) else ""
                    s_val = self._emit_expr(expr.args[0])
                    return f"(({p_qual}{elem_c} *)({s_val}).data)"
            if isinstance(arr_ty, FixedArrayTy):
                if bname in ("len", "cap"):
                    return f"INT64_C({arr_ty.size})"
                if bname == "as_ptr":
                    elem_c = self._c_val_type(arr_ty.elem)
                    res_p_ty = self.tc.type_of(expr)
                    p_qual = "const " if (isinstance(res_p_ty, PtrTy) and res_p_ty.is_const) else ""
                    if isinstance(expr.args[0], IdentExpr):
                        vb = self._resolve_var_binding(expr.args[0])
                        data_expr = vb.c_name if vb.is_fixed_array_ptr else f"{vb.c_name}.data"
                    elif self._is_cimport_raw_array_field(expr.args[0]):
                        base_lv = self._emit_lvalue(expr.args[0])
                        data_expr = f"({base_lv})"
                    elif isinstance(expr.args[0], (FieldExpr, IndexExpr)):
                        base_lv = self._emit_lvalue(expr.args[0])
                        data_expr = f"({base_lv}).data"
                    else:
                        tval = self._emit_fixed_array_value(expr.args[0], arr_ty)
                        ttmp = self._fresh_tmp("fat")
                        self._emit_line(f"{self._c_val_type(arr_ty)} {ttmp} = {tval};")
                        data_expr = f"{ttmp}.data"
                    return f"(({p_qual}{elem_c} *){data_expr})"
            arr_vb = self._resolve_var_binding(expr.args[0])
            assert isinstance(arr_ty, VarArrayTy)
            sc_cls = arr_vb.storage.storage_class if arr_vb.storage else StorageClass.LIFO
            arr_ptr = self._var_ptr_expr(arr_vb)
            elem_c = self._c_val_type(arr_ty.elem)

            if bname == "len":
                if arr_vb.unboxed_view_mode is not None:
                    return f"((int64_t){arr_vb.c_name}.len)"
                if arr_vb.is_any_array:
                    return f"((int64_t)zc_rt_any_len({arr_ptr}))"
                fn_map = {
                    StorageClass.LIFO: "zc_rt_lifo_len",
                    StorageClass.BIPOLAR: "zc_rt_bip_len",
                    StorageClass.BIPOLAR_LANE: "zc_rt_mb_len",
                    StorageClass.RING: "zc_rt_ring_len",
                    StorageClass.PACKED_COMPACT: "zc_rt_pack_len",
                    StorageClass.VM_LANE: "zc_rt_vm_len",
                }
                return f"((int64_t){fn_map[sc_cls]}({arr_ptr}))"

            if bname == "cap":
                if arr_vb.is_any_array:
                    return f"((int64_t)zc_rt_any_cap({arr_ptr}))"
                fn_map = {
                    StorageClass.LIFO: "zc_rt_lifo_cap",
                    StorageClass.BIPOLAR: "zc_rt_bip_cap",
                    StorageClass.BIPOLAR_LANE: "zc_rt_mb_cap",
                    StorageClass.RING: "zc_rt_ring_cap",
                    StorageClass.PACKED_COMPACT: "zc_rt_pack_cap",
                    StorageClass.VM_LANE: "zc_rt_vm_cap",
                }
                return f"((int64_t){fn_map[sc_cls]}({arr_ptr}))"

            if bname == "as_ptr":
                if arr_vb.is_any_array:
                    return f"(({elem_c} *)zc_rt_any_raw_ptr({arr_ptr}))"
                if sc_cls == StorageClass.RING:
                    raise ZcError.single(
                        code="E2006",
                        message="cannot take contiguous `as_ptr` of circular `RING` buffer",
                        span=expr.span,
                    )
                if sc_cls == StorageClass.PACKED_COMPACT and c_align_of(
                    arr_ty.elem, self.tc.enums, self.tc.structs
                ) > 8:
                    raise ZcError.single(
                        code="E2006",
                        message=(
                            f"cannot take `as_ptr` of `PACKED_COMPACT` `VarArray<{arr_ty.elem.pretty()}>`: "
                            "element alignment exceeds 8-byte packed record alignment"
                        ),
                        span=expr.span,
                    )
                fn_map = {
                    StorageClass.LIFO: "zc_rt_lifo_raw_ptr",
                    StorageClass.BIPOLAR: "zc_rt_bip_raw_ptr",
                    StorageClass.BIPOLAR_LANE: "zc_rt_mb_raw_ptr",
                    StorageClass.PACKED_COMPACT: "zc_rt_pack_raw_ptr",
                    StorageClass.VM_LANE: "zc_rt_vm_raw_ptr",
                }
                return f"(({elem_c} *){fn_map[sc_cls]}({arr_ptr}))"

            if bname == "push":
                self._record_var_mutation(arr_vb.c_name)
                v_expr = self._emit_expr(expr.args[1])
                etmp = self._fresh_tmp("pv")
                self._emit_line(f"{elem_c} {etmp} = {v_expr};")
                if arr_vb.is_any_array:
                    self._emit_line(f"zc_rt_any_push({arr_ptr}, &{etmp});")
                    return "0u"
                fn_map = {
                    StorageClass.LIFO: "zc_rt_lifo_push",
                    StorageClass.BIPOLAR: "zc_rt_bip_push",
                    StorageClass.BIPOLAR_LANE: "zc_rt_mb_push",
                    StorageClass.RING: "zc_rt_ring_push_back",
                    StorageClass.PACKED_COMPACT: "zc_rt_pack_push",
                    StorageClass.VM_LANE: "zc_rt_vm_push",
                }
                self._emit_line(f"{fn_map[sc_cls]}({arr_ptr}, &{etmp});")
                return "0u"

            if bname == "pop":
                self._record_var_mutation(arr_vb.c_name)
                out = self._fresh_tmp("popv")
                self._emit_line(f"{elem_c} {out};")
                if arr_vb.is_any_array:
                    self._emit_line(f"zc_rt_any_pop({arr_ptr}, &{out});")
                    return out
                fn_map = {
                    StorageClass.LIFO: "zc_rt_lifo_pop",
                    StorageClass.BIPOLAR: "zc_rt_bip_pop",
                    StorageClass.BIPOLAR_LANE: "zc_rt_mb_pop",
                    StorageClass.RING: "zc_rt_ring_pop_front",
                    StorageClass.PACKED_COMPACT: "zc_rt_pack_pop",
                    StorageClass.VM_LANE: "zc_rt_vm_pop",
                }
                self._emit_line(f"{fn_map[sc_cls]}({arr_ptr}, &{out});")
                return out

            if bname == "get":
                idx_val = self._emit_expr(expr.args[1])
                elide = self._can_elide_bounds_check(expr.args[0], expr.args[1], width=1)
                if isinstance(expr.args[0], IdentExpr) and expr.args[0].name in self._hoisted_arrays:
                    h = self._hoisted_arrays[expr.args[0].name]
                    if arr_vb.c_name == h.var_c_name:
                        return self._emit_hoisted_load(h, idx_val, id(expr), elide_check=elide)
                if arr_vb.unboxed_view_mode is not None:
                    return self._emit_unboxed_view_load(arr_vb, arr_ty.elem, idx_val, elide_check=elide)
                return self._emit_vararray_get(arr_vb, arr_ty, expr.args[1], idx_val)

            if bname == "set":
                idx_val = self._emit_expr(expr.args[1])
                v_expr = self._emit_expr(expr.args[2])
                elide = self._can_elide_bounds_check(expr.args[0], expr.args[1], width=1)
                if isinstance(expr.args[0], IdentExpr) and expr.args[0].name in self._hoisted_arrays:
                    h = self._hoisted_arrays[expr.args[0].name]
                    if arr_vb.c_name == h.var_c_name and h.is_writable:
                        self._emit_hoisted_store(h, idx_val, v_expr, id(expr), elide_check=elide)
                        return "0u"
                if arr_vb.unboxed_view_mode is not None:
                    self._emit_unboxed_view_store(arr_vb, arr_ty.elem, idx_val, v_expr, elide_check=elide)
                    return "0u"
                etmp = self._fresh_tmp("sv")
                self._emit_line(f"{elem_c} {etmp} = {v_expr};")
                idx_u32 = self._emit_idx_u32(expr.args[1], idx_val)
                if arr_vb.is_any_array:
                    self._emit_line(f"zc_rt_any_set({arr_ptr}, {idx_u32}, &{etmp});")
                    return "0u"
                fn_map = {
                    StorageClass.LIFO: "zc_rt_lifo_set",
                    StorageClass.BIPOLAR: "zc_rt_bip_set",
                    StorageClass.BIPOLAR_LANE: "zc_rt_mb_set",
                    StorageClass.RING: "zc_rt_ring_set_at",
                    StorageClass.PACKED_COMPACT: "zc_rt_pack_set",
                    StorageClass.VM_LANE: "zc_rt_vm_set",
                }
                self._emit_line(f"{fn_map[sc_cls]}({arr_ptr}, {idx_u32}, &{etmp});")
                return "0u"

        if bname in ("send", "try_send"):
            ch_vb = self._resolve_var_binding(expr.args[0])
            ch_ty = self.tc.type_of(expr.args[0])
            assert isinstance(ch_ty, ChanTy)
            elem_c = self._c_val_type(ch_ty.elem)
            ch_ref = ch_vb.c_name if ch_vb.is_pointer_param else f"&{ch_vb.c_name}"

            if len(expr.args) == 2:
                val_expr = self._emit_expr(expr.args[1])
                pid_expr = None
            else:
                pid_expr = self._emit_expr(expr.args[1])
                val_expr = self._emit_expr(expr.args[2])

            vtmp = self._fresh_tmp("msg")
            self._emit_line(f"{elem_c} {vtmp} = {val_expr};")

            if ch_vb.is_chan_scalar:
                wtmp = self._fresh_tmp("w")
                self._emit_line(f"uint64_t {wtmp} = 0u; memcpy(&{wtmp}, &{vtmp}, sizeof({vtmp}));")
                if not ch_vb.is_chan_mpsc:
                    if bname == "send":
                        self._emit_line(f"zc_rt_spsc_send_u64(({ch_ref})->spsc, {wtmp});")
                        return "0u"
                    ok = self._fresh_tmp("ok")
                    self._emit_line(f"bool {ok} = zc_rt_spsc_try_send_u64(({ch_ref})->spsc, {wtmp});")
                    return ok
                else:
                    assert pid_expr is not None
                    if bname == "send":
                        self._emit_line(f"zc_rt_mpsc_send_u64(({ch_ref})->mpsc, (uint32_t)({pid_expr}), {wtmp});")
                        return "0u"
                    ok = self._fresh_tmp("ok")
                    self._emit_line(f"bool {ok} = zc_rt_mpsc_try_send_u64(({ch_ref})->mpsc, (uint32_t)({pid_expr}), {wtmp});")
                    return ok
            else:
                if not ch_vb.is_chan_mpsc:
                    if bname == "send":
                        self._emit_line(
                            f"zc_rt_spsc_send_bytes(({ch_ref})->spsc, ({ch_ref})->pool, &{vtmp}, (uint16_t)sizeof({vtmp}));"
                        )
                        return "0u"
                    ok = self._fresh_tmp("ok")
                    self._emit_line(
                        f"bool {ok} = zc_rt_spsc_try_send_bytes(({ch_ref})->spsc, ({ch_ref})->pool, &{vtmp}, (uint16_t)sizeof({vtmp}));"
                    )
                    return ok
                else:
                    assert pid_expr is not None
                    if bname == "send":
                        self._emit_line(
                            f"zc_rt_mpsc_send_bytes(({ch_ref})->mpsc, ({ch_ref})->pool, (uint32_t)({pid_expr}), &{vtmp}, (uint16_t)sizeof({vtmp}));"
                        )
                        return "0u"
                    ok = self._fresh_tmp("ok")
                    self._emit_line(
                        f"bool {ok} = zc_rt_mpsc_try_send_bytes(({ch_ref})->mpsc, ({ch_ref})->pool, (uint32_t)({pid_expr}), &{vtmp}, (uint16_t)sizeof({vtmp}));"
                    )
                    return ok

        if bname in ("recv", "try_recv"):
            ch_vb = self._resolve_var_binding(expr.args[0])
            ch_ty = self.tc.type_of(expr.args[0])
            assert isinstance(ch_ty, ChanTy)
            opt_ty = self.tc.type_of(expr)
            opt_c = self._c_val_type(opt_ty)
            elem_c = self._c_val_type(ch_ty.elem)
            ch_ref = ch_vb.c_name if ch_vb.is_pointer_param else f"&{ch_vb.c_name}"
            out_opt = self._fresh_tmp("ropt")
            self._emit_line(f"{opt_c} {out_opt}; memset(&{out_opt}, 0, sizeof({out_opt}));")

            if ch_vb.is_chan_scalar:
                wtmp = self._fresh_tmp("rw")
                if not ch_vb.is_chan_mpsc:
                    if bname == "recv":
                        self._emit_line(f"uint64_t {wtmp} = zc_rt_spsc_recv_u64(({ch_ref})->spsc);")
                        self._emit_line(f"{elem_c} zc_rv_{wtmp}; memcpy(&zc_rv_{wtmp}, &{wtmp}, sizeof(zc_rv_{wtmp}));")
                        self._emit_line(f"{out_opt}.is_some = true; {out_opt}.val = zc_rv_{wtmp};")
                    else:
                        self._emit_line(f"uint64_t {wtmp} = 0u;")
                        self._emit_line(f"if (zc_rt_spsc_try_recv_u64(({ch_ref})->spsc, &{wtmp})) {{")
                        self._emit_line(f"    {elem_c} zc_rv_{wtmp}; memcpy(&zc_rv_{wtmp}, &{wtmp}, sizeof(zc_rv_{wtmp}));")
                        self._emit_line(f"    {out_opt}.is_some = true; {out_opt}.val = zc_rv_{wtmp};")
                        self._emit_line("}")
                else:
                    if bname == "recv":
                        self._emit_line(f"uint64_t {wtmp} = zc_rt_mpsc_recv_u64(({ch_ref})->mpsc, NULL);")
                        self._emit_line(f"{elem_c} zc_rv_{wtmp}; memcpy(&zc_rv_{wtmp}, &{wtmp}, sizeof(zc_rv_{wtmp}));")
                        self._emit_line(f"{out_opt}.is_some = true; {out_opt}.val = zc_rv_{wtmp};")
                    else:
                        self._emit_line(f"uint64_t {wtmp} = 0u;")
                        self._emit_line(f"if (zc_rt_mpsc_try_recv_u64(({ch_ref})->mpsc, NULL, &{wtmp})) {{")
                        self._emit_line(f"    {elem_c} zc_rv_{wtmp}; memcpy(&zc_rv_{wtmp}, &{wtmp}, sizeof(zc_rv_{wtmp}));")
                        self._emit_line(f"    {out_opt}.is_some = true; {out_opt}.val = zc_rv_{wtmp};")
                        self._emit_line("}")
            else:
                vtmp = self._fresh_tmp("rbytes")
                self._emit_line(f"{elem_c} {vtmp}; memset(&{vtmp}, 0, sizeof({vtmp}));")
                if not ch_vb.is_chan_mpsc:
                    if bname == "recv":
                        self._emit_line(
                            f"(void)zc_rt_spsc_recv_bytes(({ch_ref})->spsc, ({ch_ref})->pool, &{vtmp}, (uint16_t)sizeof({vtmp}));"
                        )
                        self._emit_line(f"{out_opt}.is_some = true; {out_opt}.val = {vtmp};")
                    else:
                        self._emit_line(
                            f"if (zc_rt_spsc_try_recv_bytes(({ch_ref})->spsc, ({ch_ref})->pool, &{vtmp}, (uint16_t)sizeof({vtmp}), NULL)) {{"
                        )
                        self._emit_line(f"    {out_opt}.is_some = true; {out_opt}.val = {vtmp};")
                        self._emit_line("}")
                else:
                    if bname == "recv":
                        self._emit_line(
                            f"(void)zc_rt_mpsc_recv_bytes(({ch_ref})->mpsc, ({ch_ref})->pool, NULL, &{vtmp}, (uint16_t)sizeof({vtmp}));"
                        )
                        self._emit_line(f"{out_opt}.is_some = true; {out_opt}.val = {vtmp};")
                    else:
                        self._emit_line(
                            f"if (zc_rt_mpsc_try_recv_bytes(({ch_ref})->mpsc, ({ch_ref})->pool, NULL, &{vtmp}, (uint16_t)sizeof({vtmp}), NULL)) {{"
                        )
                        self._emit_line(f"    {out_opt}.is_some = true; {out_opt}.val = {vtmp};")
                        self._emit_line("}")
            return out_opt

        raise ZcError.single(
            code="E6001",
            message=f"unsupported builtin `{bname}`",
            span=expr.span,
        )

    # ------------------------------------------------------------------
    # Closures (ZcCloArena affine combinators + general defunctionalized)
    # ------------------------------------------------------------------

    @staticmethod
    def _try_match_affine_i64(expr: Expr, param_name: str, captures: Set[str]) -> Optional[List[Tuple[str, str]]]:
        """Recognize affine `i64 -> i64` combinators (`x * k + b`, `x + b`, `x * k`, `k - x`) for `ZcCloArena`."""
        def _is_cap_or_const(e: Expr) -> Optional[str]:
            if isinstance(e, LitExpr) and e.kind in ("int", "byte"):
                return f"INT64_C({e.value})"
            if isinstance(e, IdentExpr) and e.name in captures:
                return f"env.{_mangle_ident(e.name)}"
            return None

        if isinstance(expr, Block) and not expr.stmts and expr.tail_expr is not None:
            expr = expr.tail_expr

        if isinstance(expr, IdentExpr) and expr.name == param_name:
            return [("id", "0")]

        if isinstance(expr, BinExpr):
            if expr.op == "+":
                c_r = _is_cap_or_const(expr.right)
                if c_r is not None:
                    sub = _C11Codegen._try_match_affine_i64(expr.left, param_name, captures)
                    if sub is not None:
                        return sub + [("add_k", c_r)]
                c_l = _is_cap_or_const(expr.left)
                if c_l is not None:
                    sub = _C11Codegen._try_match_affine_i64(expr.right, param_name, captures)
                    if sub is not None:
                        return sub + [("add_k", c_l)]
            if expr.op == "*":
                c_r = _is_cap_or_const(expr.right)
                if c_r is not None:
                    sub = _C11Codegen._try_match_affine_i64(expr.left, param_name, captures)
                    if sub is not None:
                        return sub + [("mul_k", c_r)]
                c_l = _is_cap_or_const(expr.left)
                if c_l is not None:
                    sub = _C11Codegen._try_match_affine_i64(expr.right, param_name, captures)
                    if sub is not None:
                        return sub + [("mul_k", c_l)]
            if expr.op == "-":
                c_l = _is_cap_or_const(expr.left)
                if c_l is not None:
                    sub = _C11Codegen._try_match_affine_i64(expr.right, param_name, captures)
                    if sub is not None:
                        return sub + [("sub_from", c_l)]
        return None

    def _emit_closure_expr(self, expr: ClosureExpr) -> str:
        assert self._cur_fn_qr is not None
        fn_ty = self.tc.type_of(expr)
        assert isinstance(fn_ty, FnTy)
        clo_c_ty = self._c_type(fn_ty)

        self._clo_id += 1
        cid = self._clo_id
        captures_tuple = self._cur_fn_qr.closure_captures.get(id(expr), ())
        cap_bindings: List[_VarBinding] = []
        for cname in captures_tuple:
            vb = self._lookup_var(cname)
            if vb is not None:
                cap_bindings.append(vb)

        env_struct = f"ZcCloEnv_{cid}"
        trampoline = f"zc_clo_tramp_{cid}"

        if cap_bindings:
            efields = [
                f"    {self._c_val_type(vb.ty)} {_mangle_ident(vb.zc_name)};"
                for vb in cap_bindings
            ]
        else:
            efields = ["    uint8_t _empty;"]
        self._closure_defs.append(
            f"typedef struct {{\n" + "\n".join(efields) + f"\n}} {env_struct};"
        )

        # Save enclosing state
        saved_scopes = self._scopes
        saved_stmts = self._stmts
        saved_indent = self._indent
        saved_cleanups = self._cleanup_stack
        saved_ret_type = self._cur_ret_type
        saved_hoisted = self._hoisted_arrays
        saved_soa_hoisted = self._hoisted_soa_fields
        saved_ranges = self._loop_var_ranges
        saved_hdepth = self._dynamic_hoist_depth
        saved_gs = self._guard_state
        saved_muts = self._mutated_c_names_stack
        saved_loop_frames = self._loop_frames
        saved_block_frames = self._block_frames
        saved_last_line_dir = self._last_line_directive

        self._scopes = [{}]
        self._stmts = []
        self._indent = 1
        self._cleanup_stack = [[]]
        self._cur_ret_type = fn_ty.return_type
        self._hoisted_arrays = {}
        self._hoisted_soa_fields = {}
        self._loop_var_ranges = {}
        self._dynamic_hoist_depth = 0
        self._guard_state = _GuardState()
        self._mutated_c_names_stack = []
        self._loop_frames = []
        self._block_frames = []
        self._last_line_directive = None

        ret_c = self._c_type(fn_ty.return_type)
        p_decls = ["ZcRtEnv *zc_env", "const void *zc_raw_env"]
        param_names_c: List[str] = []
        for cp, pty in zip(expr.params, fn_ty.params):
            pc = self._fresh_c_var(cp.name)
            param_names_c.append(pc)
            p_decls.append(f"{self._c_val_type(pty)} {pc}")
            self._bind_var(
                _VarBinding(
                    zc_name=cp.name,
                    c_name=pc,
                    ty=pty,
                    mult=Mult.MANY,
                    storage=None,
                    is_any_array=isinstance(pty, VarArrayTy),
                )
            )

        sig = f"static ZC_RT_UNUSED {ret_c} {trampoline}(" + ", ".join(p_decls) + ")"

        affine_ops: Optional[List[Tuple[str, str]]] = None
        if len(expr.params) == 1 and fn_ty.params[0] == I64_TY and fn_ty.return_type == I64_TY:
            affine_ops = self._try_match_affine_i64(
                expr.body, expr.params[0].name, {vb.zc_name for vb in cap_bindings}
            )

        if affine_ops is not None:
            param_c = self._lookup_var(expr.params[0].name).c_name  # type: ignore[union-attr]
            self._emit_line("(void)zc_env;")
            if cap_bindings:
                self._emit_line(f"{env_struct} env; memcpy(&env, zc_raw_env, sizeof(env));")
            else:
                self._emit_line("(void)zc_raw_env;")
            # ZcCloArena-certified affine combinator fused at compile time to direct C11 arithmetic
            # (algebraically equivalent to zc_clo_eval over ZcCloArena, zero stack VM overhead).
            self._emit_line("/* ZcCloArena fused affine closure */")
            acc_expr = param_c
            for kind, imm in affine_ops:
                if kind == "id":
                    continue
                elif kind == "add_k":
                    acc_expr = f"((int64_t)((uint64_t)({acc_expr}) + (uint64_t)({imm})))"
                elif kind == "mul_k":
                    acc_expr = f"((int64_t)((uint64_t)({acc_expr}) * (uint64_t)({imm})))"
                elif kind == "sub_from":
                    acc_expr = f"((int64_t)((uint64_t)({imm}) - (uint64_t)({acc_expr})))"
            self._emit_line(f"return {acc_expr};")
        else:
            self._emit_line("(void)zc_env;")
            for pc in param_names_c:
                self._emit_line(f"(void){pc};")
            if cap_bindings:
                self._emit_line(f"{env_struct} zc_cenv; memcpy(&zc_cenv, zc_raw_env, sizeof(zc_cenv));")
                for vb in cap_bindings:
                    c_cap = self._fresh_c_var(vb.zc_name)
                    self._emit_line(
                        f"{self._c_val_type(vb.ty)} {c_cap} = zc_cenv.{_mangle_ident(vb.zc_name)};"
                    )
                    self._emit_line(f"(void){c_cap};")
                    is_any_cap = isinstance(vb.ty, VarArrayTy)
                    if is_any_cap and vb.mult == Mult.ONE:
                        self._cleanup_stack[0].append(_ScopeCleanup(kind="any_arr", c_expr=c_cap))
                    self._bind_var(
                        _VarBinding(
                            zc_name=vb.zc_name,
                            c_name=c_cap,
                            ty=vb.ty,
                            mult=vb.mult,
                            storage=vb.storage,
                            is_any_array=is_any_cap,
                        )
                    )
            else:
                self._emit_line("(void)zc_raw_env;")

            body_returns = isinstance(expr.body, Block) and self._block_definitely_returns(expr.body)
            if isinstance(fn_ty.return_type, VarArrayTy) and not is_unit_or_void(fn_ty.return_type):
                bval = self._emit_vararray_as_any(expr.body, invalidate_src=True)
            else:
                bval = self._emit_expr(expr.body)
            if not body_returns:
                if is_unit_or_void(fn_ty.return_type):
                    self._emit_all_cleanups_to_fn_root()
                    self._emit_line("return;")
                else:
                    rtmp = self._fresh_tmp("cret")
                    self._emit_line(f"{ret_c} {rtmp} = {bval};")
                    self._emit_all_cleanups_to_fn_root()
                    self._emit_line(f"return {rtmp};")

        self._closure_defs.append(sig + " {\n" + "\n".join(self._stmts) + "\n}")

        # Restore enclosing function state
        self._scopes = saved_scopes
        self._stmts = saved_stmts
        self._indent = saved_indent
        self._cleanup_stack = saved_cleanups
        self._cur_ret_type = saved_ret_type
        self._hoisted_arrays = saved_hoisted
        self._hoisted_soa_fields = saved_soa_hoisted
        self._loop_var_ranges = saved_ranges
        self._dynamic_hoist_depth = saved_hdepth
        self._guard_state = saved_gs
        self._mutated_c_names_stack = saved_muts
        self._loop_frames = saved_loop_frames
        self._block_frames = saved_block_frames
        self._last_line_directive = saved_last_line_dir

        clo_var = self._fresh_tmp("clo")
        self._emit_line(f"{clo_c_ty} {clo_var};")
        self._emit_line(f"memset(&{clo_var}, 0, sizeof({clo_var}));")
        self._emit_line(f"{clo_var}.call = {trampoline};")
        if cap_bindings:
            ev = self._fresh_tmp("cenv")
            self._emit_line(f"{env_struct} {ev};")
            for vb in cap_bindings:
                if isinstance(vb.ty, VarArrayTy):
                    cap_val = self._emit_vararray_as_any(
                        IdentExpr(name=vb.zc_name, span=expr.span),
                        invalidate_src=(vb.mult == Mult.ONE),
                    )
                    self._emit_line(f"{ev}.{_mangle_ident(vb.zc_name)} = {cap_val};")
                elif isinstance(vb.ty, FixedArrayTy) and vb.is_fixed_array_ptr:
                    self._emit_line(
                        f"memcpy({ev}.{_mangle_ident(vb.zc_name)}.data, {vb.c_name}, sizeof({ev}.{_mangle_ident(vb.zc_name)}.data));"
                    )
                elif isinstance(vb.ty, SliceTy):
                    typed_cp = (
                        f" {ev}.{_mangle_ident(vb.zc_name)}.typed = {vb.c_name}.typed;"
                        if self._slice_has_typed_field(vb.ty.elem)
                        else ""
                    )
                    self._emit_line(
                        f"{ev}.{_mangle_ident(vb.zc_name)}.data = {vb.c_name}.data;{typed_cp} "
                        f"{ev}.{_mangle_ident(vb.zc_name)}.len = {vb.c_name}.len;"
                    )
                else:
                    self._emit_line(f"{ev}.{_mangle_ident(vb.zc_name)} = {vb.c_name};")
            self._emit_line(
                f"zc_rt_assert(sizeof({ev}) <= sizeof({clo_var}.env), \"closure env size\");"
            )
            self._emit_line(f"memcpy({clo_var}.env, &{ev}, sizeof({ev}));")
        return clo_var

    # ------------------------------------------------------------------
    # Structured Concurrency: `parallel(a, b, shared)`
    # ------------------------------------------------------------------

    def _collect_free_vars(self, expr: Expr, bound: Set[str]) -> Set[str]:
        free: Set[str] = set()

        def _walk_pat(p: Pattern, local_b: Set[str]) -> None:
            if isinstance(p, VarPat) and id(p) not in self.tc.varpat_ctors:
                local_b.add(p.name)
            elif isinstance(p, TuplePat):
                for sp in p.elems:
                    _walk_pat(sp, local_b)
            elif isinstance(p, CtorPat):
                for sp in p.args:
                    _walk_pat(sp, local_b)

        def _walk_bind(b: LetBind, local_b: Set[str]) -> None:
            if isinstance(b, IdentBind):
                local_b.add(b.name)
            elif isinstance(b, TupleBind):
                for sb in b.elems:
                    _walk_bind(sb, local_b)

        def _walk(e: Expr, cur_b: Set[str]) -> None:
            if isinstance(e, IdentExpr):
                if id(e) not in self.tc.ident_ctors and e.name not in cur_b:
                    if self._lookup_var(e.name) is not None:
                        free.add(e.name)
            elif isinstance(e, Block):
                nb = set(cur_b)
                for st in e.stmts:
                    if isinstance(st, LetStmt):
                        if st.init is not None:
                            _walk(st.init, nb)
                        _walk_bind(st.bind, nb)
                    elif isinstance(st, AssignStmt):
                        _walk(st.target, nb)
                        _walk(st.value, nb)
                    elif isinstance(st, WhileStmt):
                        nb_w = set(nb)
                        for ci in st.cond_inits:
                            _walk(ci.init, nb_w)
                            if ci.is_decl:
                                nb_w.add(ci.name)
                        _walk(st.cond, nb_w)
                        _walk(st.body, nb_w)
                    elif isinstance(st, (ForStmt, ParForStmt)):
                        _walk(st.start, nb)
                        _walk(st.end, nb)
                        nb2 = set(nb)
                        nb2.add(st.var)
                        _walk(st.body, nb2)
                    elif isinstance(st, ReturnStmt) and st.value is not None:
                        _walk(st.value, nb)
                    elif isinstance(st, BlockYieldStmt) and st.value is not None:
                        _walk(st.value, nb)
                    elif isinstance(st, ExprStmt):
                        _walk(st.expr, nb)
                if e.tail_expr is not None:
                    _walk(e.tail_expr, nb)
            elif isinstance(e, (RegionExpr, RawBlockExpr)):
                _walk(e.body, cur_b)
            elif isinstance(e, IfExpr):
                nb_if = set(cur_b)
                for ci in e.cond_inits:
                    _walk(ci.init, nb_if)
                    if ci.is_decl:
                        nb_if.add(ci.name)
                _walk(e.cond, nb_if)
                _walk(e.then_block, nb_if)
                if e.else_branch is not None:
                    _walk(e.else_branch, nb_if)
            elif isinstance(e, ChainedCmpExpr):
                for opnd in e.operands:
                    _walk(opnd, cur_b)
            elif isinstance(e, TernaryExpr):
                _walk(e.cond, cur_b)
                _walk(e.then_expr, cur_b)
                _walk(e.else_expr, cur_b)
            elif isinstance(e, MatchExpr):
                _walk(e.scrutinee, cur_b)
                for arm in e.arms:
                    nb = set(cur_b)
                    _walk_pat(arm.pattern, nb)
                    _walk(arm.body, nb)
            elif isinstance(e, ParallelExpr):
                _walk(e.shared, cur_b)
                _walk(e.left, cur_b)
                _walk(e.right, cur_b)
            elif isinstance(e, ParReduceExpr):
                _walk(e.start, cur_b)
                _walk(e.end, cur_b)
                nb_pr = set(cur_b)
                nb_pr.add(e.var)
                _walk(e.body, nb_pr)
            elif isinstance(e, ClosureExpr):
                nb = set(cur_b)
                for cp in e.params:
                    nb.add(cp.name)
                _walk(e.body, nb)
            elif isinstance(e, CallExpr):
                ct = self.tc.call_targets.get(id(e))
                if ct is None or ct.kind not in ("fn", "extern", "builtin", "ctor", "struct_ctor", "option_some", "result_ok", "result_err", "flags_ctor"):
                    _walk(e.callee, cur_b)
                for a in e.args:
                    _walk(a, cur_b)
            elif isinstance(e, StructLitExpr):
                for _, fe in e.fields:
                    _walk(fe, cur_b)
            elif isinstance(e, TryExpr):
                _walk(e.expr, cur_b)
            elif isinstance(e, (BinExpr, IndexExpr)):
                l = e.left if isinstance(e, BinExpr) else e.target
                r = e.right if isinstance(e, BinExpr) else e.index
                _walk(l, cur_b)
                _walk(r, cur_b)
            elif isinstance(e, SubSliceExpr):
                _walk(e.target, cur_b)
                _walk(e.start, cur_b)
                _walk(e.end, cur_b)
            elif isinstance(e, (UnaryExpr, FieldExpr, TupleIndexExpr, CastExpr)):
                sub = e.operand if isinstance(e, UnaryExpr) else (e.expr if isinstance(e, CastExpr) else e.target)
                _walk(sub, cur_b)
            elif isinstance(e, VarArrayNewExpr):
                _walk(e.cap, cur_b)
            elif isinstance(e, VarArrayLitExpr):
                for el in e.elems:
                    _walk(el, cur_b)
            elif isinstance(e, ArrayRepeatExpr):
                _walk(e.value, cur_b)
            elif isinstance(e, ArrayFillExpr):
                for el in e.prefix:
                    _walk(el, cur_b)
                for ent in e.entries:
                    _walk(ent.start, cur_b)
                    if ent.end is not None:
                        _walk(ent.end, cur_b)
                    _walk(ent.value, cur_b)
                if e.fill is not None:
                    _walk(e.fill, cur_b)
            elif isinstance(e, RangeExpr):
                _walk(e.start, cur_b)
                _walk(e.end, cur_b)
            elif isinstance(e, ArrayLitExpr):
                for el in e.elems:
                    _walk(el, cur_b)
            elif isinstance(e, ChanNewExpr):
                if e.producers is not None:
                    _walk(e.producers, cur_b)
                _walk(e.cap, cur_b)
            elif isinstance(e, TupleExpr):
                for el in e.elems:
                    _walk(el, cur_b)

        _walk(expr, bound)
        return free

    def _native_vararray_c_type(self, vb: _VarBinding) -> str:
        if vb.is_any_array:
            return "ZcRtAnyArray"
        sc_cls = vb.storage.storage_class if vb.storage else StorageClass.LIFO
        return {
            StorageClass.LIFO: "ZcRtLifoArray",
            StorageClass.BIPOLAR: "ZcRtBipolarArray",
            StorageClass.BIPOLAR_LANE: "ZcRtMbLaneArray",
            StorageClass.RING: "ZcRtRingArray",
            StorageClass.PACKED_COMPACT: "ZcRtPackArray",
            StorageClass.VM_LANE: "ZcRtVmArray",
        }[sc_cls]

    def _emit_parallel_branch(
        self,
        branch_expr: Expr,
        branch_ty: Type,
        free_names: List[str],
        ctx_struct_name: str,
        fn_name: str,
    ) -> List[Tuple[str, _VarBinding]]:
        captures: List[Tuple[str, _VarBinding]] = []
        ctx_fields = ["    ZcRtEnv *parent_env;"]
        for fname in free_names:
            vb = self._lookup_var(fname)
            if vb is None:
                continue
            captures.append((fname, vb))
            if isinstance(vb.ty, VarArrayTy):
                c_ty = self._native_vararray_c_type(vb)
                ctx_fields.append(f"    {c_ty} *cap_{_mangle_ident(fname)};")
            elif isinstance(vb.ty, FixedArrayTy):
                if self._soa_struct_of(vb.ty) is not None:
                    ctx_fields.append(f"    const {self._c_val_type(vb.ty)} *cap_{_mangle_ident(fname)};")
                else:
                    ptr_elem_c = "uint8_t" if vb.is_fixed_array_byte_ptr else self._c_val_type(vb.ty.elem)
                    ctx_fields.append(f"    const {ptr_elem_c} *cap_{_mangle_ident(fname)};")
            elif isinstance(vb.ty, ChanTy) or vb.mult == Mult.ONE:
                c_ty = self._c_val_type(vb.ty)
                ctx_fields.append(f"    {c_ty} *cap_{_mangle_ident(fname)};")
            else:
                ctx_fields.append(f"    {self._c_val_type(vb.ty)} cap_{_mangle_ident(fname)};")

        ret_c = self._c_val_type(branch_ty)
        ctx_fields.append(f"    {ret_c} res;")

        self._parallel_defs.append(
            f"typedef struct {{\n" + "\n".join(ctx_fields) + f"\n}} {ctx_struct_name};"
        )

        saved_scopes = self._scopes
        saved_stmts = self._stmts
        saved_indent = self._indent
        saved_cleanups = self._cleanup_stack
        saved_ret_type = self._cur_ret_type
        saved_in_par = self._in_parallel_branch
        saved_par_depth = self._parallel_depth
        saved_hoisted = self._hoisted_arrays
        saved_soa_hoisted = self._hoisted_soa_fields
        saved_ranges = self._loop_var_ranges
        saved_hdepth = self._dynamic_hoist_depth
        saved_gs = self._guard_state
        saved_muts = self._mutated_c_names_stack
        saved_loop_frames = self._loop_frames
        saved_block_frames = self._block_frames
        saved_last_line_dir = self._last_line_directive

        self._scopes = [{}]
        self._stmts = []
        self._indent = 1
        self._cleanup_stack = [[]]
        self._cur_ret_type = branch_ty
        self._in_parallel_branch = True
        self._parallel_depth = saved_par_depth + 1
        self._hoisted_arrays = {}
        self._hoisted_soa_fields = {}
        self._loop_var_ranges = {}
        self._dynamic_hoist_depth = 0
        self._guard_state = _GuardState()
        self._mutated_c_names_stack = []
        self._loop_frames = []
        self._block_frames = []
        self._last_line_directive = None

        self._emit_line("(void)zc_wv; (void)zc_rv;")
        self._emit_line(f"{ctx_struct_name} *zc_ctx = ({ctx_struct_name} *)zc_uctx;")
        self._emit_line("ZcRtEnv zc_local_env = *zc_ctx->parent_env;")
        self._emit_line("ZcRtEnv *zc_env = &zc_local_env;")
        self._emit_line("zc_env->rs = zc_scratch_rs;")
        self._emit_line("uint32_t zc_par_reg = 0u;")
        self._emit_line(
            "zc_rt_assert(zc_rstack_push(zc_env->rs, 2048u, &zc_par_reg) == ZC_RD_OK, \"par scratch push\");"
        )
        self._emit_line("zc_env->cur_region = zc_par_reg;")
        self._cleanup_stack[0].append(_ScopeCleanup(kind="region", c_expr="zc_par_reg", extra=""))
        if self.uses_bipolar:
            self._emit_line(
                "if (zc_par_tls_bs_depth == 0u) { "
                "zc_rt_assert(zc_bip_init(&zc_par_tls_bs, zc_par_tls_bs_buf, (uint32_t)sizeof(zc_par_tls_bs_buf)) == ZC_B6_OK, \"par bip_init\"); }"
            )
            self._emit_line("zc_par_tls_bs_depth++;")
            self._emit_line("zc_env->bs = &zc_par_tls_bs;")
            self._cleanup_stack[0].append(_ScopeCleanup(kind="raw_stmt", c_expr="zc_par_tls_bs_depth--;"))
        if self.uses_multi_bipolar:
            mb_lanes = max(1, min(8, self.mb_num_lanes))
            self._emit_line(
                f"if (zc_par_tls_mb_depth == 0u) {{ "
                f"zc_rt_assert(zc_mb_init(&zc_par_tls_mb_arena, zc_par_tls_mb_buf, sizeof(zc_par_tls_mb_buf), {mb_lanes}u, NULL) == ZC_MB_OK, \"par mb_init\"); }}"
            )
            self._emit_line("zc_par_tls_mb_depth++;")
            self._emit_line("zc_env->mb_arena = &zc_par_tls_mb_arena;")
            self._cleanup_stack[0].append(_ScopeCleanup(kind="raw_stmt", c_expr="zc_par_tls_mb_depth--;"))

        for fname, vb in captures:
            c_cap = self._fresh_c_var(fname)
            is_ptr = isinstance(vb.ty, (ChanTy, VarArrayTy)) or vb.mult == Mult.ONE
            if isinstance(vb.ty, VarArrayTy):
                c_ty = self._native_vararray_c_type(vb)
                self._emit_line(f"{c_ty} *{c_cap} = zc_ctx->cap_{_mangle_ident(fname)};")
            elif isinstance(vb.ty, FixedArrayTy):
                if self._soa_struct_of(vb.ty) is not None:
                    self._emit_line(f"const {self._c_val_type(vb.ty)} *{c_cap} = zc_ctx->cap_{_mangle_ident(fname)};")
                else:
                    ptr_elem_c = "uint8_t" if vb.is_fixed_array_byte_ptr else self._c_val_type(vb.ty.elem)
                    self._emit_line(f"const {ptr_elem_c} *{c_cap} = zc_ctx->cap_{_mangle_ident(fname)};")
                is_ptr = False
            elif is_ptr:
                c_ty = self._c_val_type(vb.ty)
                self._emit_line(f"{c_ty} *{c_cap} = zc_ctx->cap_{_mangle_ident(fname)};")
            else:
                c_ty = self._c_val_type(vb.ty)
                self._emit_line(f"{c_ty} {c_cap} = zc_ctx->cap_{_mangle_ident(fname)};")
            self._bind_var(
                _VarBinding(
                    zc_name=fname,
                    c_name=c_cap,
                    ty=vb.ty,
                    mult=vb.mult,
                    storage=vb.storage,
                    is_any_array=vb.is_any_array,
                    is_chan_scalar=vb.is_chan_scalar,
                    is_chan_mpsc=vb.is_chan_mpsc,
                    is_pointer_param=is_ptr,
                    is_fixed_array_ptr=isinstance(vb.ty, FixedArrayTy),
                    is_fixed_array_const=isinstance(vb.ty, FixedArrayTy),
                    is_fixed_array_byte_ptr=vb.is_fixed_array_byte_ptr,
                    slice_c_type=(self._c_val_type(vb.ty) if isinstance(vb.ty, SliceTy) else None),
                )
            )

        if isinstance(branch_ty, SliceTy):
            bval = self._emit_buf_as_slice(branch_expr, branch_ty)
        else:
            bval = self._emit_expr(branch_expr)
        if not is_unit_or_void(branch_ty):
            self._emit_line(f"zc_ctx->res = {bval};")
        self._emit_all_cleanups_to_fn_root()
        self._emit_line("return ZC_CONC_OK;")

        self._parallel_defs.append(
            f"static ZC_RT_UNUSED ZcConcStatus {fn_name}(ZcParWriteView *zc_wv, const ZcParReadView *zc_rv, ZcRegionStack *zc_scratch_rs, void *zc_uctx) {{\n"
            + "\n".join(self._stmts)
            + "\n}"
        )

        self._scopes = saved_scopes
        self._stmts = saved_stmts
        self._indent = saved_indent
        self._cleanup_stack = saved_cleanups
        self._cur_ret_type = saved_ret_type
        self._in_parallel_branch = saved_in_par
        self._parallel_depth = saved_par_depth
        self._hoisted_arrays = saved_hoisted
        self._hoisted_soa_fields = saved_soa_hoisted
        self._loop_var_ranges = saved_ranges
        self._dynamic_hoist_depth = saved_hdepth
        self._guard_state = saved_gs
        self._mutated_c_names_stack = saved_muts
        self._loop_frames = saved_loop_frames
        self._block_frames = saved_block_frames
        self._last_line_directive = saved_last_line_dir

        return captures

    def _seal_shared_lifo_in_expr(self, expr: Expr, slice_var: str) -> bool:
        """Seal any owned LIFO VarArray referenced in `shared`; borrow slice directly if `shared` copy."""
        if isinstance(expr, IdentExpr):
            vb_sh = self._lookup_var(expr.name)
            if vb_sh is not None and isinstance(vb_sh.ty, VarArrayTy):
                sh_ptr = self._var_ptr_expr(vb_sh)
                if vb_sh.is_any_array:
                    if vb_sh.mult != Mult.ONE:
                        # Borrowed `shared` copy: do NOT mutate `active_cursors` via seal (caller owns cursor).
                        self._emit_line(
                            f"if (({sh_ptr})->kind == ZC_RT_ARR_LIFO) {{ "
                            f"{slice_var}.region = ({sh_ptr})->u.lifo.cur.region; {slice_var}.gen = ({sh_ptr})->u.lifo.cur.gen; "
                            f"{slice_var}.start_off = ({sh_ptr})->u.lifo.cur.start_off; "
                            f"{slice_var}.len_bytes = ({sh_ptr})->u.lifo.cur.cur_off - ({sh_ptr})->u.lifo.cur.start_off; }}"
                        )
                    else:
                        self._emit_line(
                            f"if (({sh_ptr})->kind == ZC_RT_ARR_LIFO) {{ "
                            f"if (({sh_ptr})->u.lifo.cur.active) {{ zc_rt_lifo_seal(&({sh_ptr})->u.lifo, &{slice_var}); }} "
                            f"else {{ {slice_var}.region = ({sh_ptr})->u.lifo.cur.region; {slice_var}.gen = ({sh_ptr})->u.lifo.cur.gen; "
                            f"{slice_var}.start_off = ({sh_ptr})->u.lifo.cur.start_off; {slice_var}.len_bytes = ({sh_ptr})->u.lifo.cur.cur_off - ({sh_ptr})->u.lifo.cur.start_off; }} }}"
                        )
                    return True
                sc_cls = vb_sh.storage.storage_class if vb_sh.storage else StorageClass.LIFO
                if sc_cls == StorageClass.LIFO:
                    self._emit_line(f"if (({sh_ptr})->cur.active) {{ zc_rt_lifo_seal({sh_ptr}, &{slice_var}); }}")
                    self._emit_line(
                        f"else {{ {slice_var}.region = ({sh_ptr})->cur.region; {slice_var}.gen = ({sh_ptr})->cur.gen; "
                        f"{slice_var}.start_off = ({sh_ptr})->cur.start_off; {slice_var}.len_bytes = ({sh_ptr})->cur.cur_off - ({sh_ptr})->cur.start_off; }}"
                    )
                    return True
            return False
        if isinstance(expr, TupleExpr):
            # Seal all LIFO members before running parallel
            for el in expr.elems:
                self._seal_shared_lifo_in_expr(el, slice_var)
            return False
        return False

    def _emit_parallel_expr(self, expr: ParallelExpr) -> str:
        self._par_id += 1
        pid = self._par_id

        tup_ty = self.tc.type_of(expr)
        assert isinstance(tup_ty, TupleTy) and len(tup_ty.elems) == 2
        ta, tb = tup_ty.elems[0], tup_ty.elems[1]

        has_shared_expr = "false"
        sh_slice_var = self._fresh_tmp("sh_sl")
        self._emit_line(f"ZcPackedSlice {sh_slice_var}; memset(&{sh_slice_var}, 0, sizeof({sh_slice_var}));")

        if not (isinstance(expr.shared, LitExpr) and expr.shared.kind == "unit"):
            sh_ty = self.tc.type_of(expr.shared)
            if self._seal_shared_lifo_in_expr(expr.shared, sh_slice_var):
                if isinstance(expr.shared, IdentExpr):
                    vb_sh = self._lookup_var(expr.shared.name)
                    if vb_sh is not None and not vb_sh.is_any_array:
                        has_shared_expr = "true"
                    elif vb_sh is not None and vb_sh.is_any_array:
                        # Only valid if kind == LIFO at runtime
                        sh_ptr = self._var_ptr_expr(vb_sh)
                        has_shared_expr = f"(({sh_ptr})->kind == ZC_RT_ARR_LIFO)"
            elif not isinstance(sh_ty, (VarArrayTy, SliceTy)) and not is_unit_or_void(sh_ty):
                if isinstance(expr.shared, TupleExpr):
                    # Avoid invalidating VarArray elements inside shared TupleExpr
                    pass
                else:
                    sh_val = self._emit_expr(expr.shared)
                    sh_tmp = self._fresh_tmp("shv")
                    self._emit_line(f"{self._c_val_type(sh_ty)} {sh_tmp} = {sh_val};")
                    self._emit_line(
                        f"{sh_slice_var} = zc_rt_rstack_push_bytes_slice(zc_env->rs, zc_env->cur_region, &{sh_tmp}, (uint32_t)sizeof({sh_tmp}));"
                    )
                    has_shared_expr = "true"

        free_l = sorted(self._collect_free_vars(expr.left, set()))
        free_r = sorted(self._collect_free_vars(expr.right, set()))

        ctx_l_ty = f"ZcParCtxL_{pid}"
        ctx_r_ty = f"ZcParCtxR_{pid}"
        fn_l_name = f"zc_par_l_{pid}"
        fn_r_name = f"zc_par_r_{pid}"

        caps_l = self._emit_parallel_branch(expr.left, ta, free_l, ctx_l_ty, fn_l_name)
        caps_r = self._emit_parallel_branch(expr.right, tb, free_r, ctx_r_ty, fn_r_name)

        ctx_l_var = self._fresh_tmp("ctxl")
        ctx_r_var = self._fresh_tmp("ctxr")
        self._emit_line(f"{ctx_l_ty} {ctx_l_var}; memset(&{ctx_l_var}, 0, sizeof({ctx_l_var}));")
        self._emit_line(f"{ctx_l_var}.parent_env = zc_env;")
        for fname, vb in caps_l:
            if isinstance(vb.ty, FixedArrayTy):
                if self._soa_struct_of(vb.ty) is not None:
                    val_s = vb.c_name if vb.is_fixed_array_ptr else f"&{vb.c_name}"
                else:
                    val_s = vb.c_name if vb.is_fixed_array_ptr else f"{vb.c_name}.data"
                self._emit_line(f"{ctx_l_var}.cap_{_mangle_ident(fname)} = {val_s};")
            elif isinstance(vb.ty, SliceTy):
                src_sl = f"(*{vb.c_name})" if vb.is_pointer_param else vb.c_name
                typed_cp = (
                    f" {ctx_l_var}.cap_{_mangle_ident(fname)}.typed = {src_sl}.typed;"
                    if self._slice_has_typed_field(vb.ty.elem)
                    else ""
                )
                self._emit_line(
                    f"{ctx_l_var}.cap_{_mangle_ident(fname)}.data = {src_sl}.data;{typed_cp} "
                    f"{ctx_l_var}.cap_{_mangle_ident(fname)}.len = {src_sl}.len;"
                )
            else:
                is_ptr = isinstance(vb.ty, (ChanTy, VarArrayTy)) or vb.mult == Mult.ONE
                val_s = self._var_ptr_expr(vb) if is_ptr else (f"(*{vb.c_name})" if vb.is_pointer_param else vb.c_name)
                self._emit_line(f"{ctx_l_var}.cap_{_mangle_ident(fname)} = {val_s};")

        self._emit_line(f"{ctx_r_ty} {ctx_r_var}; memset(&{ctx_r_var}, 0, sizeof({ctx_r_var}));")
        self._emit_line(f"{ctx_r_var}.parent_env = zc_env;")
        for fname, vb in caps_r:
            if isinstance(vb.ty, FixedArrayTy):
                if self._soa_struct_of(vb.ty) is not None:
                    val_s = vb.c_name if vb.is_fixed_array_ptr else f"&{vb.c_name}"
                else:
                    val_s = vb.c_name if vb.is_fixed_array_ptr else f"{vb.c_name}.data"
                self._emit_line(f"{ctx_r_var}.cap_{_mangle_ident(fname)} = {val_s};")
            elif isinstance(vb.ty, SliceTy):
                src_sl = f"(*{vb.c_name})" if vb.is_pointer_param else vb.c_name
                typed_cp = (
                    f" {ctx_r_var}.cap_{_mangle_ident(fname)}.typed = {src_sl}.typed;"
                    if self._slice_has_typed_field(vb.ty.elem)
                    else ""
                )
                self._emit_line(
                    f"{ctx_r_var}.cap_{_mangle_ident(fname)}.data = {src_sl}.data;{typed_cp} "
                    f"{ctx_r_var}.cap_{_mangle_ident(fname)}.len = {src_sl}.len;"
                )
            else:
                is_ptr = isinstance(vb.ty, (ChanTy, VarArrayTy)) or vb.mult == Mult.ONE
                val_s = self._var_ptr_expr(vb) if is_ptr else (f"(*{vb.c_name})" if vb.is_pointer_param else vb.c_name)
                self._emit_line(f"{ctx_r_var}.cap_{_mangle_ident(fname)} = {val_s};")

        self._emit_line(
            f"zc_rt_fj_run_pair(zc_env->fj_pool, zc_env->rs, zc_env->cur_region, 0u, 0u, "
            f"{has_shared_expr}, {sh_slice_var}, {fn_l_name}, &{ctx_l_var}, {fn_r_name}, &{ctx_r_var});"
        )

        res_tmp = self._fresh_tmp("par_res")
        self._emit_line(
            f"{self._c_val_type(tup_ty)} {res_tmp} = {{ .f0 = {ctx_l_var}.res, .f1 = {ctx_r_var}.res }};"
        )
        return res_tmp

    # ------------------------------------------------------------------
    # ZC 5.0: Zero-Heap Parallel `par for` & Bit-Exact `par reduce`
    # ------------------------------------------------------------------

    @staticmethod
    def _par_loop_preamble_lines() -> List[str]:
        return [
            "/* ZC 5.0 zero-heap persistent static multi-core worker pool for `par for` / `par reduce` */",
            "#define ZC_PAR_MAX_WORKERS 16u",
            "#ifndef ZC_PAR_CACHELINE",
            "#  if defined(__aarch64__) || defined(_M_ARM64) || defined(__APPLE__)",
            "#    define ZC_PAR_CACHELINE 128",
            "#  else",
            "#    define ZC_PAR_CACHELINE 64",
            "#  endif",
            "#endif",
            "#ifdef _WIN32",
            "#  include <windows.h>",
            "#else",
            "#  include <pthread.h>",
            "#  include <unistd.h>",
            "#  if !defined(__STDC_NO_ATOMICS__) && !defined(ZC_PAR_FORCE_NO_ATOMICS)",
            "#    include <stdatomic.h>",
            "#    define ZC_PAR_HAVE_ATOMICS 1",
            "#  endif",
            "#endif",
            "typedef void (*ZcParChunkFn)(int64_t lo, int64_t hi, uint32_t tid, void *uctx);",
            "typedef struct {",
            "    _Alignas(ZC_PAR_CACHELINE) ZcParChunkFn fn;",
            "    int64_t lo;",
            "    int64_t hi;",
            "    uint32_t tid;",
            "    void *uctx;",
            "} ZcParChunkTask;",
            "static ZC_RT_UNUSED inline void zc_par_cg_cpu_relax(void) {",
            "#if (defined(__GNUC__) || defined(__clang__)) && defined(__aarch64__)",
            '    __asm__ __volatile__("yield" ::: "memory");',
            "#elif (defined(__GNUC__) || defined(__clang__)) && (defined(__x86_64__) || defined(__i386__))",
            '    __asm__ __volatile__("pause" ::: "memory");',
            "#endif",
            "}",
            "#if !defined(_WIN32) && defined(ZC_PAR_HAVE_ATOMICS)",
            "typedef struct {",
            "    _Alignas(ZC_PAR_CACHELINE) _Atomic uint64_t gen;",
            "    _Alignas(ZC_PAR_CACHELINE) _Atomic uint32_t done_count;",
            "    _Alignas(ZC_PAR_CACHELINE) _Atomic uint32_t busy;",
            "    _Alignas(ZC_PAR_CACHELINE) _Atomic uint32_t sleeping;",
            "    _Alignas(ZC_PAR_CACHELINE) _Atomic uint32_t main_waiting;",
            "    _Alignas(ZC_PAR_CACHELINE) _Atomic uint32_t next_tile;",
            "    uint32_t nthreads;",
            "    uint32_t is_dynamic;",
            "    uint32_t num_tiles;",
            "    int64_t dyn_lo;",
            "    uint64_t dyn_total;",
            "    ZcParChunkFn dyn_fn;",
            "    void *dyn_uctx;",
            "    ZcParChunkTask tasks[ZC_PAR_MAX_WORKERS];",
            "    pthread_mutex_t mu;",
            "    pthread_cond_t work_cv;",
            "    pthread_cond_t done_cv;",
            "    uint32_t worker_ids[ZC_PAR_MAX_WORKERS];",
            "} ZcParCgPool;",
            "static ZcParCgPool g_zc_par_cg_pool;",
            "static pthread_once_t g_zc_par_once = PTHREAD_ONCE_INIT;",
            "static ZC_RT_UNUSED inline void zc_par_run_dynamic_tiles(ZcParCgPool *p, uint32_t tid) {",
            "    uint32_t ntiles = p->num_tiles;",
            "    uint64_t q = p->dyn_total / (uint64_t)ntiles;",
            "    uint64_t r = p->dyn_total % (uint64_t)ntiles;",
            "    for (;;) {",
            "        uint32_t tile = atomic_fetch_add_explicit(&p->next_tile, 1u, memory_order_relaxed);",
            "        if (tile >= ntiles) { break; }",
            "        uint64_t tu = (uint64_t)tile;",
            "        uint64_t off_lo = tu * q + ((tu < r) ? tu : r);",
            "        uint64_t sz = q + ((tu < r) ? 1u : 0u);",
            "        int64_t t_lo = (int64_t)((uint64_t)p->dyn_lo + off_lo);",
            "        int64_t t_hi = (int64_t)((uint64_t)t_lo + sz);",
            "        p->dyn_fn(t_lo, t_hi, tid, p->dyn_uctx);",
            "    }",
            "}",
            "static ZC_RT_UNUSED void *zc_par_pool_worker(void *arg) {",
            "    uint32_t tid = *(const uint32_t *)arg;",
            "    ZcParCgPool *p = &g_zc_par_cg_pool;",
            "    uint64_t my_gen = 0u;",
            "    uint32_t nworkers = p->nthreads - 1u;",
            "    for (;;) {",
            "        uint64_t target = my_gen + 1u;",
            "        uint32_t spins = 0u;",
            "        while (atomic_load_explicit(&p->gen, memory_order_acquire) < target) {",
            "            if (spins < 8192u) {",
            "                spins++;",
            "                zc_par_cg_cpu_relax();",
            "            } else {",
            "                pthread_mutex_lock(&p->mu);",
            "                atomic_fetch_add_explicit(&p->sleeping, 1u, memory_order_seq_cst);",
            "                while (atomic_load_explicit(&p->gen, memory_order_seq_cst) < target) {",
            "                    pthread_cond_wait(&p->work_cv, &p->mu);",
            "                }",
            "                atomic_fetch_sub_explicit(&p->sleeping, 1u, memory_order_relaxed);",
            "                pthread_mutex_unlock(&p->mu);",
            "            }",
            "        }",
            "        my_gen = target;",
            "        if (p->is_dynamic != 0u) {",
            "            zc_par_run_dynamic_tiles(p, tid);",
            "        } else {",
            "            ZcParChunkTask *t = &p->tasks[tid];",
            "            t->fn(t->lo, t->hi, tid, t->uctx);",
            "        }",
            "        uint32_t prev = atomic_fetch_add_explicit(&p->done_count, 1u, memory_order_acq_rel);",
            "        if (prev + 1u == nworkers) {",
            "            if (atomic_load_explicit(&p->main_waiting, memory_order_acquire) != 0u) {",
            "                pthread_mutex_lock(&p->mu);",
            "                pthread_cond_signal(&p->done_cv);",
            "                pthread_mutex_unlock(&p->mu);",
            "            }",
            "        }",
            "    }",
            "    return NULL;",
            "}",
            "static ZC_RT_UNUSED void zc_par_pool_init_once(void) {",
            "    ZcParCgPool *p = &g_zc_par_cg_pool;",
            "    atomic_init(&p->gen, 0u);",
            "    atomic_init(&p->done_count, 0u);",
            "    atomic_init(&p->busy, 0u);",
            "    atomic_init(&p->sleeping, 0u);",
            "    atomic_init(&p->main_waiting, 0u);",
            "    atomic_init(&p->next_tile, 0u);",
            "    pthread_mutex_init(&p->mu, NULL);",
            "    pthread_cond_init(&p->work_cv, NULL);",
            "    pthread_cond_init(&p->done_cv, NULL);",
            "#ifdef ZC_PAR_FORCE_THREADS",
            "    uint32_t nt = (uint32_t)(ZC_PAR_FORCE_THREADS);",
            "    if (nt < 1u) { nt = 1u; }",
            "#elif defined(_SC_NPROCESSORS_ONLN)",
            "    long ncpu = sysconf(_SC_NPROCESSORS_ONLN);",
            "    uint32_t nt = (ncpu > 1L) ? (uint32_t)ncpu : 1u;",
            "#else",
            "    uint32_t nt = 4u;",
            "#endif",
            "    if (nt > ZC_PAR_MAX_WORKERS) { nt = ZC_PAR_MAX_WORKERS; }",
            "    p->nthreads = nt;",
            "    pthread_attr_t attr;",
            "    bool has_attr = (pthread_attr_init(&attr) == 0);",
            "    if (has_attr) { (void)pthread_attr_setdetachstate(&attr, PTHREAD_CREATE_DETACHED); }",
            "    for (uint32_t k = 1u; k < nt; k++) {",
            "        p->worker_ids[k] = k;",
            "        pthread_t th;",
            "        if (pthread_create(&th, has_attr ? &attr : NULL, zc_par_pool_worker, &p->worker_ids[k]) != 0) {",
            "            p->nthreads = k;",
            "            break;",
            "        }",
            "    }",
            "    if (has_attr) { (void)pthread_attr_destroy(&attr); }",
            "}",
            "static ZC_RT_UNUSED void zc_par_dispatch_min(",
            "    int64_t lo, int64_t hi, uint64_t min_par, ZcParChunkFn fn, void *uctx, uint32_t *out_chunks",
            ") {",
            "    if (hi <= lo) {",
            "        if (out_chunks) { *out_chunks = 0u; }",
            "        return;",
            "    }",
            "    uint64_t total = (uint64_t)hi - (uint64_t)lo;",
            "    if (total < min_par) {",
            "        fn(lo, hi, 0u, uctx);",
            "        if (out_chunks) { *out_chunks = 1u; }",
            "        return;",
            "    }",
            "    pthread_once(&g_zc_par_once, zc_par_pool_init_once);",
            "    ZcParCgPool *p = &g_zc_par_cg_pool;",
            "    uint32_t nt = p->nthreads;",
            "    if (nt <= 1u || total < (uint64_t)nt || atomic_exchange_explicit(&p->busy, 1u, memory_order_acquire) != 0u) {",
            "        fn(lo, hi, 0u, uctx);",
            "        if (out_chunks) { *out_chunks = 1u; }",
            "        return;",
            "    }",
            "    if (out_chunks == NULL && total >= (uint64_t)nt * 4u) {",
            "        p->is_dynamic = 1u;",
            "        p->num_tiles = nt * 4u;",
            "        p->dyn_lo = lo;",
            "        p->dyn_total = total;",
            "        p->dyn_fn = fn;",
            "        p->dyn_uctx = uctx;",
            "        atomic_store_explicit(&p->next_tile, 0u, memory_order_relaxed);",
            "    } else {",
            "        p->is_dynamic = 0u;",
            "        uint64_t base = total / (uint64_t)nt;",
            "        uint64_t rem = total % (uint64_t)nt;",
            "        int64_t cur = lo;",
            "        for (uint32_t k = 0u; k < nt; k++) {",
            "            uint64_t sz = base + ((k < rem) ? 1u : 0u);",
            "            p->tasks[k].fn = fn;",
            "            p->tasks[k].lo = cur;",
            "            p->tasks[k].hi = (int64_t)((uint64_t)cur + sz);",
            "            p->tasks[k].tid = k;",
            "            p->tasks[k].uctx = uctx;",
            "            cur = p->tasks[k].hi;",
            "        }",
            "    }",
            "    uint32_t nworkers = nt - 1u;",
            "    atomic_store_explicit(&p->done_count, 0u, memory_order_relaxed);",
            "    atomic_store_explicit(&p->main_waiting, 0u, memory_order_relaxed);",
            "    uint64_t next_gen = atomic_load_explicit(&p->gen, memory_order_relaxed) + 1u;",
            "    atomic_store_explicit(&p->gen, next_gen, memory_order_seq_cst);",
            "    if (atomic_load_explicit(&p->sleeping, memory_order_seq_cst) != 0u) {",
            "        pthread_mutex_lock(&p->mu);",
            "        pthread_cond_broadcast(&p->work_cv);",
            "        pthread_mutex_unlock(&p->mu);",
            "    }",
            "    if (p->is_dynamic != 0u) {",
            "        zc_par_run_dynamic_tiles(p, 0u);",
            "    } else {",
            "        p->tasks[0].fn(p->tasks[0].lo, p->tasks[0].hi, 0u, p->tasks[0].uctx);",
            "    }",
            "    uint32_t spins = 0u;",
            "    while (atomic_load_explicit(&p->done_count, memory_order_acquire) < nworkers) {",
            "        if (spins < 2000u) {",
            "            spins++;",
            "            zc_par_cg_cpu_relax();",
            "        } else {",
            "            pthread_mutex_lock(&p->mu);",
            "            atomic_store_explicit(&p->main_waiting, 1u, memory_order_seq_cst);",
            "            while (atomic_load_explicit(&p->done_count, memory_order_seq_cst) < nworkers) {",
            "                pthread_cond_wait(&p->done_cv, &p->mu);",
            "            }",
            "            atomic_store_explicit(&p->main_waiting, 0u, memory_order_relaxed);",
            "            pthread_mutex_unlock(&p->mu);",
            "        }",
            "    }",
            "    atomic_store_explicit(&p->busy, 0u, memory_order_release);",
            "    if (out_chunks) { *out_chunks = nt; }",
            "}",
            "static ZC_RT_UNUSED void zc_par_dispatch_4(",
            "    int64_t lo, int64_t hi, ZcParChunkFn fn, void *uctx, uint32_t *out_chunks",
            ") {",
            "    zc_par_dispatch_min(lo, hi, 128u, fn, uctx, out_chunks);",
            "}",
            "#else",
            "#ifdef _WIN32",
            "static ZC_RT_UNUSED DWORD WINAPI zc_par_win_trampoline(LPVOID arg) {",
            "    ZcParChunkTask *t = (ZcParChunkTask *)arg;",
            "    t->fn(t->lo, t->hi, t->tid, t->uctx);",
            "    return 0;",
            "}",
            "#else",
            "static ZC_RT_UNUSED void *zc_par_posix_trampoline(void *arg) {",
            "    ZcParChunkTask *t = (ZcParChunkTask *)arg;",
            "    t->fn(t->lo, t->hi, t->tid, t->uctx);",
            "    return NULL;",
            "}",
            "#endif",
            "static ZC_RT_UNUSED void zc_par_dispatch_min(",
            "    int64_t lo, int64_t hi, uint64_t min_par, ZcParChunkFn fn, void *uctx, uint32_t *out_chunks",
            ") {",
            "    if (hi <= lo) {",
            "        if (out_chunks) { *out_chunks = 0u; }",
            "        return;",
            "    }",
            "    uint64_t total = (uint64_t)hi - (uint64_t)lo;",
            "    if (total < min_par) {",
            "        fn(lo, hi, 0u, uctx);",
            "        if (out_chunks) { *out_chunks = 1u; }",
            "        return;",
            "    }",
            "#ifdef ZC_PAR_FORCE_THREADS",
            "    uint32_t nt = (uint32_t)(ZC_PAR_FORCE_THREADS);",
            "    if (nt < 1u) { nt = 1u; }",
            "#else",
            "    uint32_t nt = 4u;",
            "#ifdef _WIN32",
            "    SYSTEM_INFO si;",
            "    GetSystemInfo(&si);",
            "    if (si.dwNumberOfProcessors > 1u) { nt = (uint32_t)si.dwNumberOfProcessors; }",
            "#elif defined(_SC_NPROCESSORS_ONLN)",
            "    long ncpu = sysconf(_SC_NPROCESSORS_ONLN);",
            "    if (ncpu > 1L) { nt = (uint32_t)ncpu; }",
            "#endif",
            "#endif",
            "    if (nt > ZC_PAR_MAX_WORKERS) { nt = ZC_PAR_MAX_WORKERS; }",
            "    if (nt <= 1u || total < (uint64_t)nt) {",
            "        fn(lo, hi, 0u, uctx);",
            "        if (out_chunks) { *out_chunks = 1u; }",
            "        return;",
            "    }",
            "    ZcParChunkTask tasks[ZC_PAR_MAX_WORKERS];",
            "    uint64_t base = total / (uint64_t)nt;",
            "    uint64_t rem = total % (uint64_t)nt;",
            "    int64_t cur = lo;",
            "    for (uint32_t k = 0u; k < nt; k++) {",
            "        uint64_t sz = base + ((k < rem) ? 1u : 0u);",
            "        tasks[k].fn = fn;",
            "        tasks[k].lo = cur;",
            "        tasks[k].hi = (int64_t)((uint64_t)cur + sz);",
            "        tasks[k].tid = k;",
            "        tasks[k].uctx = uctx;",
            "        cur = tasks[k].hi;",
            "    }",
            "#ifdef _WIN32",
            "    HANDLE threads[ZC_PAR_MAX_WORKERS];",
            "    for (uint32_t k = 1u; k < nt; k++) {",
            "        threads[k] = CreateThread(NULL, 0, zc_par_win_trampoline, &tasks[k], 0, NULL);",
            "        if (threads[k] == NULL) {",
            "            tasks[k].fn(tasks[k].lo, tasks[k].hi, tasks[k].tid, tasks[k].uctx);",
            "        }",
            "    }",
            "    tasks[0].fn(tasks[0].lo, tasks[0].hi, 0u, tasks[0].uctx);",
            "    for (uint32_t k = 1u; k < nt; k++) {",
            "        if (threads[k] != NULL) {",
            "            WaitForSingleObject(threads[k], INFINITE);",
            "            CloseHandle(threads[k]);",
            "        }",
            "    }",
            "#else",
            "    pthread_t threads[ZC_PAR_MAX_WORKERS];",
            "    bool started[ZC_PAR_MAX_WORKERS];",
            "    for (uint32_t k = 1u; k < nt; k++) {",
            "        started[k] = (pthread_create(&threads[k], NULL, zc_par_posix_trampoline, &tasks[k]) == 0);",
            "        if (!started[k]) {",
            "            tasks[k].fn(tasks[k].lo, tasks[k].hi, tasks[k].tid, tasks[k].uctx);",
            "        }",
            "    }",
            "    tasks[0].fn(tasks[0].lo, tasks[0].hi, 0u, tasks[0].uctx);",
            "    for (uint32_t k = 1u; k < nt; k++) {",
            "        if (started[k]) {",
            "            (void)pthread_join(threads[k], NULL);",
            "        }",
            "    }",
            "#endif",
            "    if (out_chunks) { *out_chunks = nt; }",
            "}",
            "static ZC_RT_UNUSED void zc_par_dispatch_4(",
            "    int64_t lo, int64_t hi, ZcParChunkFn fn, void *uctx, uint32_t *out_chunks",
            ") {",
            "    zc_par_dispatch_min(lo, hi, 1024u, fn, uctx, out_chunks);",
            "}",
            "#endif",
            "",
        ]

    @staticmethod
    def _par_reduce_monoid_c(op: str, ty: Type) -> Tuple[str, str, Callable[[str, str], str]]:
        """Return `(c_ty, identity_c_expr, combine_stmt_fn(acc, val))` for bit-exact monoid ops."""
        assert isinstance(ty, PrimTy)
        table: Dict[str, Tuple[str, str, str, str]] = {
            "i8": ("int8_t", "uint8_t", "INT8_MIN", "INT8_MAX"),
            "i16": ("int16_t", "uint16_t", "INT16_MIN", "INT16_MAX"),
            "i32": ("int32_t", "uint32_t", "INT32_MIN", "INT32_MAX"),
            "i64": ("int64_t", "uint64_t", "INT64_MIN", "INT64_MAX"),
            "u8": ("uint8_t", "uint8_t", "0u", "UINT8_MAX"),
            "u16": ("uint16_t", "uint16_t", "0u", "UINT16_MAX"),
            "u32": ("uint32_t", "uint32_t", "0u", "UINT32_MAX"),
            "u64": ("uint64_t", "uint64_t", "0ull", "UINT64_MAX"),
        }
        c_ty, u_ty, min_v, max_v = table[ty.name]
        if op == "+":
            return (
                c_ty,
                f"({c_ty})0",
                lambda a, v: f"{a} = ({c_ty})(({u_ty})({a}) + ({u_ty})({v}));",
            )
        if op == "*":
            return (
                c_ty,
                f"({c_ty})1",
                lambda a, v: f"{a} = ({c_ty})(({u_ty})({a}) * ({u_ty})({v}));",
            )
        if op == "^":
            return (
                c_ty,
                f"({c_ty})0",
                lambda a, v: f"{a} = ({c_ty})(({u_ty})({a}) ^ ({u_ty})({v}));",
            )
        if op == "min":
            return (
                c_ty,
                f"({c_ty}){max_v}",
                lambda a, v: f"if (({v}) < ({a})) {{ {a} = ({v}); }}",
            )
        assert op == "max"
        return (
            c_ty,
            f"({c_ty}){min_v}",
            lambda a, v: f"if (({v}) > ({a})) {{ {a} = ({v}); }}",
        )

    def _build_par_loop_captures(
        self,
        free_names: List[str],
        *,
        include_env: bool,
    ) -> Tuple[List[Tuple[str, _VarBinding]], List[str]]:
        """Build capture list and C11 struct field declarations for `ZcParCtx_<id>`."""
        captures: List[Tuple[str, _VarBinding]] = []
        ctx_fields: List[str] = []
        if include_env:
            ctx_fields.append("    ZcRtEnv *parent_env;")
        for fname in free_names:
            vb = self._lookup_var(fname)
            if vb is None:
                continue
            captures.append((fname, vb))
            mname = _mangle_ident(fname)
            if isinstance(vb.ty, VarArrayTy):
                c_ty = self._native_vararray_c_type(vb)
                ctx_fields.append(f"    {c_ty} *cap_{mname};")
            elif isinstance(vb.ty, FixedArrayTy):
                cq = "const " if vb.is_fixed_array_const else ""
                if self._soa_struct_of(vb.ty) is not None:
                    ctx_fields.append(f"    {cq}{self._c_val_type(vb.ty)} *cap_{mname};")
                else:
                    ptr_elem_c = "uint8_t" if vb.is_fixed_array_byte_ptr else self._c_val_type(vb.ty.elem)
                    ctx_fields.append(f"    {cq}{ptr_elem_c} *cap_{mname};")
            elif isinstance(vb.ty, SliceTy):
                ctx_fields.append(f"    {self._c_val_type(vb.ty)} cap_{mname};")
            elif isinstance(vb.ty, ChanTy) or vb.mult == Mult.ONE:
                c_ty = self._c_val_type(vb.ty)
                ctx_fields.append(f"    {c_ty} *cap_{mname};")
            else:
                ctx_fields.append(f"    {self._c_val_type(vb.ty)} cap_{mname};")
        return captures, ctx_fields

    def _populate_par_loop_ctx(
        self,
        ctx_var: str,
        captures: List[Tuple[str, _VarBinding]],
        *,
        include_env: bool,
    ) -> None:
        if include_env:
            self._emit_line(f"{ctx_var}.parent_env = zc_env;")
        for fname, vb in captures:
            mname = _mangle_ident(fname)
            if isinstance(vb.ty, FixedArrayTy):
                if self._soa_struct_of(vb.ty) is not None:
                    val_s = vb.c_name if vb.is_fixed_array_ptr else f"&{vb.c_name}"
                else:
                    val_s = vb.c_name if vb.is_fixed_array_ptr else f"{vb.c_name}.data"
                self._emit_line(f"{ctx_var}.cap_{mname} = {val_s};")
            elif isinstance(vb.ty, SliceTy):
                src_sl = f"(*{vb.c_name})" if vb.is_pointer_param else vb.c_name
                typed_cp = (
                    f" {ctx_var}.cap_{mname}.typed = {src_sl}.typed;"
                    if self._slice_has_typed_field(vb.ty.elem)
                    else ""
                )
                self._emit_line(
                    f"{ctx_var}.cap_{mname}.data = {src_sl}.data;{typed_cp} "
                    f"{ctx_var}.cap_{mname}.len = {src_sl}.len;"
                )
            else:
                is_ptr = isinstance(vb.ty, (ChanTy, VarArrayTy)) or vb.mult == Mult.ONE
                val_s = self._var_ptr_expr(vb) if is_ptr else (f"(*{vb.c_name})" if vb.is_pointer_param else vb.c_name)
                self._emit_line(f"{ctx_var}.cap_{mname} = {val_s};")

    def _unpack_par_loop_captures(
        self,
        captures: List[Tuple[str, _VarBinding]],
        *,
        include_env: bool,
    ) -> None:
        if include_env:
            self._emit_line("ZcRtEnv zc_local_env = *zc_ctx->parent_env;")
            self._emit_line("ZcRtEnv *zc_env = &zc_local_env;")
            self._emit_line("(void)zc_env;")
        for fname, vb in captures:
            mname = _mangle_ident(fname)
            c_cap = self._fresh_c_var(fname)
            is_ptr = isinstance(vb.ty, (ChanTy, VarArrayTy)) or vb.mult == Mult.ONE
            if isinstance(vb.ty, VarArrayTy):
                c_ty = self._native_vararray_c_type(vb)
                self._emit_line(f"{c_ty} *{c_cap} = zc_ctx->cap_{mname};")
            elif isinstance(vb.ty, FixedArrayTy):
                cq = "const " if vb.is_fixed_array_const else ""
                if self._soa_struct_of(vb.ty) is not None:
                    self._emit_line(f"{cq}{self._c_val_type(vb.ty)} *{c_cap} = zc_ctx->cap_{mname};")
                else:
                    ptr_elem_c = "uint8_t" if vb.is_fixed_array_byte_ptr else self._c_val_type(vb.ty.elem)
                    self._emit_line(f"{cq}{ptr_elem_c} *{c_cap} = zc_ctx->cap_{mname};")
                is_ptr = False
            elif is_ptr:
                c_ty = self._c_val_type(vb.ty)
                self._emit_line(f"{c_ty} *{c_cap} = zc_ctx->cap_{mname};")
            else:
                c_ty = self._c_val_type(vb.ty)
                self._emit_line(f"{c_ty} {c_cap} = zc_ctx->cap_{mname};")
            self._emit_line(f"(void){c_cap};")
            self._bind_var(
                _VarBinding(
                    zc_name=fname,
                    c_name=c_cap,
                    ty=vb.ty,
                    mult=vb.mult,
                    storage=vb.storage,
                    is_any_array=vb.is_any_array,
                    is_mut=vb.is_mut,
                    is_chan_scalar=vb.is_chan_scalar,
                    is_chan_mpsc=vb.is_chan_mpsc,
                    is_pointer_param=is_ptr,
                    is_fixed_array_ptr=isinstance(vb.ty, FixedArrayTy),
                    is_fixed_array_const=vb.is_fixed_array_const,
                    is_fixed_array_byte_ptr=vb.is_fixed_array_byte_ptr,
                    slice_c_type=(self._c_val_type(vb.ty) if isinstance(vb.ty, SliceTy) else None),
                )
            )

    def _emit_par_for_stmt(self, stmt: ParForStmt) -> None:
        if stmt.exec_space in ("gpu", "gpu_idx", "gpus", "all"):
            self._emit_gpu_par_for_stmt(stmt)
            return
        self._par_id += 1
        pid = self._par_id

        idx_ty = self.tc.type_of(stmt.start)
        if not is_int_type(idx_ty):
            idx_ty = I64_TY
        idx_c_ty = self._c_val_type(idx_ty)

        lo_val = self._emit_expr(stmt.start)
        hi_val = self._emit_expr(stmt.end)
        lo_tmp = self._fresh_tmp("par_lo")
        hi_tmp = self._fresh_tmp("par_hi")
        self._emit_line(f"int64_t {lo_tmp} = (int64_t)({lo_val});")
        if stmt.inclusive:
            self._emit_line(f"int64_t {hi_tmp} = (int64_t)({hi_val}) + INT64_C(1);")
        else:
            self._emit_line(f"int64_t {hi_tmp} = (int64_t)({hi_val});")

        include_env = (self._cur_fn is not None and self._cur_fn.name in self._fns_needing_env)
        free_names = sorted(self._collect_free_vars(stmt.body, {stmt.var}))
        captures, ctx_fields = self._build_par_loop_captures(free_names, include_env=include_env)
        if not ctx_fields:
            ctx_fields.append("    uint8_t _unused;")

        # Propagate proven disjointness pairs from enclosing function into `par for` worker (#17)
        outer_disjoint_names: List[Tuple[str, str]] = []
        for ci_idx in range(len(captures)):
            fn1, vb1 = captures[ci_idx]
            if not isinstance(vb1.ty, (FixedArrayTy, VarArrayTy, SliceTy)):
                continue
            for cj_idx in range(ci_idx + 1, len(captures)):
                fn2, vb2 = captures[cj_idx]
                if not isinstance(vb2.ty, (FixedArrayTy, VarArrayTy, SliceTy)):
                    continue
                is_disj = False
                is_lfa1 = isinstance(vb1.ty, FixedArrayTy) and not vb1.is_fixed_array_ptr
                is_lfa2 = isinstance(vb2.ty, FixedArrayTy) and not vb2.is_fixed_array_ptr
                if is_lfa1 and (not isinstance(vb2.ty, SliceTy) or vb2.fn_param_idx is not None):
                    is_disj = True
                elif is_lfa2 and (not isinstance(vb1.ty, SliceTy) or vb1.fn_param_idx is not None):
                    is_disj = True
                elif (
                    self._cur_fn is not None
                    and vb1.fn_param_idx is not None
                    and vb2.fn_param_idx is not None
                    and vb1.fn_param_idx != vb2.fn_param_idx
                ):
                    pa, pb = (
                        (vb1.fn_param_idx, vb2.fn_param_idx)
                        if vb1.fn_param_idx < vb2.fn_param_idx
                        else (vb2.fn_param_idx, vb1.fn_param_idx)
                    )
                    if (self._cur_fn.name, pa, pb) in self._fn_param_disjoint:
                        is_disj = True
                elif self._farkas_check_disjoint_slices(vb1.c_name, vb2.c_name):
                    is_disj = True
                if is_disj:
                    outer_disjoint_names.append((fn1, fn2))

        ctx_struct_name = f"ZcParForCtx_{pid}"
        fn_name = f"zc_par_for_fn_{pid}"
        self._par_loop_defs.append(
            f"typedef struct {{\n" + "\n".join(ctx_fields) + f"\n}} {ctx_struct_name};"
        )

        # Save codegen state and emit worker function
        saved_scopes = self._scopes
        saved_stmts = self._stmts
        saved_indent = self._indent
        saved_cleanups = self._cleanup_stack
        saved_ret_type = self._cur_ret_type
        saved_in_par = self._in_parallel_branch
        saved_par_depth = self._parallel_depth
        saved_hoisted = self._hoisted_arrays
        saved_soa_hoisted = self._hoisted_soa_fields
        saved_ranges = self._loop_var_ranges
        saved_hdepth = self._dynamic_hoist_depth
        saved_gs = self._guard_state
        saved_muts = self._mutated_c_names_stack
        saved_loop_frames = self._loop_frames
        saved_block_frames = self._block_frames
        saved_last_line_dir = self._last_line_directive
        saved_c_names = self._c_names_in_fn

        self._scopes = [{}]
        self._stmts = []
        self._indent = 1
        self._cleanup_stack = [[]]
        self._cur_ret_type = UNIT_TY
        self._in_parallel_branch = True
        self._parallel_depth = saved_par_depth + 1
        self._hoisted_arrays = {}
        self._hoisted_soa_fields = {}
        self._loop_var_ranges = {}
        self._dynamic_hoist_depth = 0
        self._guard_state = _GuardState()
        self._mutated_c_names_stack = []
        self._loop_frames = []
        self._block_frames = []
        self._last_line_directive = None
        self._c_names_in_fn = set()

        self._emit_line("(void)zc_tid;")
        self._emit_line(f"{ctx_struct_name} *zc_ctx = ({ctx_struct_name} *)zc_uctx;")
        self._emit_line("(void)zc_ctx;")
        self._unpack_par_loop_captures(captures, include_env=include_env)
        for fn1, fn2 in outer_disjoint_names:
            wvb1 = self._lookup_var(fn1)
            wvb2 = self._lookup_var(fn2)
            if wvb1 is not None and wvb2 is not None and wvb1.c_name != wvb2.c_name:
                pair_w = (wvb1.c_name, wvb2.c_name) if wvb1.c_name < wvb2.c_name else (wvb2.c_name, wvb1.c_name)
                self._guard_state.disjoint_pairs.add(pair_w)

        # Emit chunk loop through `_emit_for_stmt` so Farkas BCE, SIMD BCE, and `ZC_RESTRICT`
        # hoisting automatically eliminate per-iteration bounds checks inside parallel workers!
        lo_bound_c = "zc_lo"
        hi_bound_c = "zc_hi"
        if idx_ty != I64_TY:
            lo_bound_c = self._fresh_tmp("par_lo_t")
            hi_bound_c = self._fresh_tmp("par_hi_t")
            self._emit_line(f"{idx_c_ty} {lo_bound_c} = ({idx_c_ty})zc_lo;")
            self._emit_line(f"{idx_c_ty} {hi_bound_c} = ({idx_c_ty})zc_hi;")
        self._bind_var(
            _VarBinding(zc_name="__zc_par_lo", c_name=lo_bound_c, ty=idx_ty, mult=Mult.MANY, storage=None)
        )
        self._bind_var(
            _VarBinding(zc_name="__zc_par_hi", c_name=hi_bound_c, ty=idx_ty, mult=Mult.MANY, storage=None)
        )
        lo_ident = IdentExpr(name="__zc_par_lo", span=stmt.span)
        hi_ident = IdentExpr(name="__zc_par_hi", span=stmt.span)
        self.tc.expr_types[id(lo_ident)] = idx_ty
        self.tc.expr_types[id(hi_ident)] = idx_ty
        synth_for = ForStmt(
            var=stmt.var,
            start=lo_ident,
            end=hi_ident,
            body=stmt.body,
            span=stmt.span,
        )
        try:
            self._emit_for_stmt(synth_for)
        finally:
            self.tc.expr_types.pop(id(lo_ident), None)
            self.tc.expr_types.pop(id(hi_ident), None)

        self._par_loop_defs.append(
            f"static ZC_RT_UNUSED void {fn_name}(int64_t zc_lo, int64_t zc_hi, uint32_t zc_tid, void *zc_uctx) {{\n"
            + "\n".join(self._stmts)
            + "\n}"
        )

        # Restore caller codegen state
        self._scopes = saved_scopes
        self._stmts = saved_stmts
        self._indent = saved_indent
        self._cleanup_stack = saved_cleanups
        self._cur_ret_type = saved_ret_type
        self._in_parallel_branch = saved_in_par
        self._parallel_depth = saved_par_depth
        self._hoisted_arrays = saved_hoisted
        self._hoisted_soa_fields = saved_soa_hoisted
        self._loop_var_ranges = saved_ranges
        self._dynamic_hoist_depth = saved_hdepth
        self._guard_state = saved_gs
        self._mutated_c_names_stack = saved_muts
        self._loop_frames = saved_loop_frames
        self._block_frames = saved_block_frames
        self._last_line_directive = saved_last_line_dir
        self._c_names_in_fn = saved_c_names

        ctx_var = self._fresh_tmp("par_ctx")
        self._emit_line(f"{ctx_struct_name} {ctx_var}; memset(&{ctx_var}, 0, sizeof({ctx_var}));")
        self._populate_par_loop_ctx(ctx_var, captures, include_env=include_env)
        self._emit_line(f"zc_par_dispatch_4({lo_tmp}, {hi_tmp}, {fn_name}, &{ctx_var}, NULL);")

    def _emit_par_reduce_expr(self, expr: ParReduceExpr) -> str:
        res_ty = self.tc.type_of(expr)
        if expr.exec_space in ("gpu", "gpu_idx", "gpus", "all"):
            return self._emit_gpu_par_reduce_expr(expr, res_ty)
        if is_float_type(res_ty) and expr.op == "+":
            return self._emit_par_reduce_float_canonical(expr, res_ty)

        self._par_id += 1
        pid = self._par_id

        c_ty, ident_c, combine_fn = self._par_reduce_monoid_c(expr.op, res_ty)

        idx_ty = self.tc.type_of(expr.start)
        if not is_int_type(idx_ty):
            idx_ty = I64_TY
        idx_c_ty = self._c_val_type(idx_ty)

        lo_val = self._emit_expr(expr.start)
        hi_val = self._emit_expr(expr.end)
        lo_tmp = self._fresh_tmp("pred_lo")
        hi_tmp = self._fresh_tmp("pred_hi")
        self._emit_line(f"int64_t {lo_tmp} = (int64_t)({lo_val});")
        if expr.inclusive:
            self._emit_line(f"int64_t {hi_tmp} = (int64_t)({hi_val}) + INT64_C(1);")
        else:
            self._emit_line(f"int64_t {hi_tmp} = (int64_t)({hi_val});")

        include_env = (self._cur_fn is not None and self._cur_fn.name in self._fns_needing_env)
        free_names = sorted(self._collect_free_vars(expr.body, {expr.var}))
        captures, ctx_fields = self._build_par_loop_captures(free_names, include_env=include_env)

        slot_struct_name = f"ZcParRedSlot_{pid}"
        ctx_struct_name = f"ZcParRedCtx_{pid}"
        fn_name = f"zc_par_red_fn_{pid}"
        ctx_fields.append(f"    {slot_struct_name} acc[ZC_PAR_MAX_WORKERS];")

        self._par_loop_defs.append(
            f"typedef struct {{\n    _Alignas(ZC_PAR_CACHELINE) {c_ty} val;\n}} {slot_struct_name};"
        )
        self._par_loop_defs.append(
            f"typedef struct {{\n" + "\n".join(ctx_fields) + f"\n}} {ctx_struct_name};"
        )

        # Save codegen state and emit chunk reduction worker
        saved_scopes = self._scopes
        saved_stmts = self._stmts
        saved_indent = self._indent
        saved_cleanups = self._cleanup_stack
        saved_ret_type = self._cur_ret_type
        saved_in_par = self._in_parallel_branch
        saved_par_depth = self._parallel_depth
        saved_hoisted = self._hoisted_arrays
        saved_soa_hoisted = self._hoisted_soa_fields
        saved_ranges = self._loop_var_ranges
        saved_hdepth = self._dynamic_hoist_depth
        saved_gs = self._guard_state
        saved_muts = self._mutated_c_names_stack
        saved_loop_frames = self._loop_frames
        saved_block_frames = self._block_frames
        saved_last_line_dir = self._last_line_directive
        saved_c_names = self._c_names_in_fn

        self._scopes = [{}]
        self._stmts = []
        self._indent = 1
        self._cleanup_stack = [[]]
        self._cur_ret_type = res_ty
        self._in_parallel_branch = True
        self._parallel_depth = saved_par_depth + 1
        self._hoisted_arrays = {}
        self._hoisted_soa_fields = {}
        self._loop_var_ranges = {}
        self._dynamic_hoist_depth = 0
        self._guard_state = _GuardState()
        self._mutated_c_names_stack = []
        self._loop_frames = []
        self._block_frames = []
        self._last_line_directive = None
        self._c_names_in_fn = set()

        self._emit_line(f"{ctx_struct_name} *zc_ctx = ({ctx_struct_name} *)zc_uctx;")
        self._unpack_par_loop_captures(captures, include_env=include_env)

        acc_c = self._fresh_c_var("zc_acc")
        self._emit_line(f"{c_ty} {acc_c} = {ident_c};")

        # Hoist read-only array/slice bounds checks & `ZC_RESTRICT` pointers once per worker chunk
        lo_bound_c = "zc_lo"
        hi_bound_c = "zc_hi"
        if idx_ty != I64_TY:
            lo_bound_c = self._fresh_tmp("pred_lo_t")
            hi_bound_c = self._fresh_tmp("pred_hi_t")
            self._emit_line(f"{idx_c_ty} {lo_bound_c} = ({idx_c_ty})zc_lo;")
            self._emit_line(f"{idx_c_ty} {hi_bound_c} = ({idx_c_ty})zc_hi;")
        red_ranges: Dict[str, Tuple[Optional[int], Optional[int], str, str, Type, Tuple[str, ...]]] = {
            expr.var: (None, None, lo_bound_c, hi_bound_c, idx_ty, ())
        }
        can_h, acc_by_arr, disq, _call_used, _ext_uses, mut_vars, _reloc = self._scan_loop_for_hoisting(
            expr.body, red_ranges
        )
        red_plans: List[Dict[str, Any]] = []
        if can_h:
            for arr_name, acc_list in sorted(acc_by_arr.items()):
                if arr_name in disq:
                    continue
                vb = self._lookup_var(arr_name)
                if vb is None or not isinstance(vb.ty, (FixedArrayTy, SliceTy)):
                    continue
                if self._soa_struct_of(vb.ty) is not None:
                    continue
                is_fixed = isinstance(vb.ty, FixedArrayTy)
                fixed_n = vb.ty.size if isinstance(vb.ty, FixedArrayTy) else None
                elem_ty = vb.ty.elem
                elem_c = self._c_val_type(elem_ty)
                is_dual_slice = isinstance(vb.ty, SliceTy) and self._slice_has_typed_field(elem_ty)
                is_byte_ptr = vb.is_fixed_array_byte_ptr if is_fixed else (not is_dual_slice)
                unchecked_ids: Set[int] = set()
                dyn_checks: List[str] = []
                seen_b: Set[str] = set()
                for node_id, idx_e, _is_w, width, acc_b, acc_r, acc_l in acc_list:
                    if idx_e is None or width <= 0:
                        continue
                    b = self._analyze_index_bounds(idx_e, acc_r, mut_vars, acc_b, acc_l)
                    if b is None:
                        continue
                    irange_c, cmin, cmax = b
                    span_extra = width - 1
                    if cmin is not None and cmax is not None:
                        cmax_w = cmax + span_extra
                        if not self._fits_int_type(cmax_w, I64_TY):
                            continue
                        if fixed_n is not None:
                            if 0 <= cmin and cmax_w < fixed_n:
                                unchecked_ids.add(node_id)
                            continue
                        if cmin < 0:
                            continue
                        unchecked_ids.add(node_id)
                        ir_s = f"zc_rt_irange_span(INT64_C({cmin}), INT64_C({cmax_w}))"
                        if ir_s not in seen_b:
                            seen_b.add(ir_s)
                            dyn_checks.append(ir_s)
                        continue
                    if span_extra > 0:
                        irange_c = f"zc_rt_irange_add({irange_c}, zc_rt_irange_span(INT64_C(0), INT64_C({span_extra})))"
                    unchecked_ids.add(node_id)
                    if irange_c not in seen_b:
                        seen_b.add(irange_c)
                        dyn_checks.append(irange_c)
                if unchecked_ids:
                    red_plans.append(
                        {
                            "arr_name": arr_name,
                            "vb": vb,
                            "is_fixed": is_fixed,
                            "is_byte_ptr": is_byte_ptr,
                            "is_dual_slice": is_dual_slice,
                            "fixed_n": fixed_n,
                            "elem_ty": elem_ty,
                            "elem_c": elem_c,
                            "unchecked_ids": unchecked_ids,
                            "dyn_checks": dyn_checks,
                        }
                    )

        def _emit_red_body_loop() -> None:
            iter_c = self._fresh_c_var("zc_iter")
            var_c = self._fresh_c_var(expr.var)
            self._emit_line(f"for (int64_t {iter_c} = zc_lo; {iter_c} < zc_hi; ++{iter_c}) {{")
            self._indent += 1
            self._push_scope()
            self._emit_line(f"{idx_c_ty} {var_c} = ({idx_c_ty}){iter_c};")
            self._emit_line(f"(void){var_c};")
            self._bind_var(
                _VarBinding(
                    zc_name=expr.var,
                    c_name=var_c,
                    ty=idx_ty,
                    mult=Mult.MANY,
                    storage=None,
                )
            )
            saved_lr = self._loop_var_ranges
            self._loop_var_ranges = dict(red_ranges)
            body_val = self._emit_block_expr(expr.body, expect_unit=False)
            self._loop_var_ranges = saved_lr
            val_tmp = self._fresh_tmp("rval")
            self._emit_line(f"{c_ty} {val_tmp} = ({c_ty})({body_val});")
            self._emit_line(combine_fn(acc_c, val_tmp))
            self._pop_scope(emit_cleanup=True)
            self._indent -= 1
            self._emit_line("}")

        if red_plans:
            guard_conds: List[str] = []
            for pl in red_plans:
                len_c = f"{pl['fixed_n']}u" if pl["is_fixed"] else f"{pl['vb'].c_name}.len"
                for ir_c in pl["dyn_checks"]:
                    guard_conds.append(f"zc_rt_irange_in_bounds({ir_c}, (uint64_t){len_c})")
                if pl.get("is_dual_slice"):
                    guard_conds.append(f"({pl['vb'].c_name}.typed != NULL)")
            self._emit_line("if (zc_lo < zc_hi) {")
            self._indent += 1
            if guard_conds:
                self._emit_line(f"if (ZC_RT_LIKELY({' && '.join(guard_conds)})) {{")
                self._indent += 1
            saved_h_red = dict(self._hoisted_arrays)
            for pl in red_plans:
                vb = pl["vb"]
                ptr_tmp = self._fresh_tmp("hp")
                if pl["is_fixed"]:
                    src_p = vb.c_name if vb.is_fixed_array_ptr else f"{vb.c_name}.data"
                    ptr_base = "uint8_t" if pl["is_byte_ptr"] else pl["elem_c"]
                    len_c = f"{pl['fixed_n']}u"
                elif pl.get("is_dual_slice"):
                    src_p = f"{vb.c_name}.typed"
                    ptr_base = pl["elem_c"]
                    len_c = f"{vb.c_name}.len"
                else:
                    src_p = f"{vb.c_name}.data"
                    ptr_base = "uint8_t"
                    len_c = f"{vb.c_name}.len"
                self._emit_line(f"const {ptr_base} * ZC_RESTRICT {ptr_tmp} = {src_p};")
                self._hoisted_arrays[pl["arr_name"]] = _HoistedArrayInfo(
                    zc_name=pl["arr_name"],
                    var_c_name=vb.c_name,
                    elem_ty=pl["elem_ty"],
                    elem_c=pl["elem_c"],
                    ptr_c=ptr_tmp,
                    len_c=len_c,
                    is_fixed_array=pl["is_fixed"],
                    is_byte_ptr=pl["is_byte_ptr"],
                    is_writable=False,
                    unchecked_node_ids=pl["unchecked_ids"],
                )
            _emit_red_body_loop()
            self._hoisted_arrays = saved_h_red
            if guard_conds:
                self._indent -= 1
                self._emit_line("} else {")
                self._indent += 1
                _emit_red_body_loop()
                self._indent -= 1
                self._emit_line("}")
            self._indent -= 1
            self._emit_line("}")
        else:
            _emit_red_body_loop()
        self._emit_line(f"zc_ctx->acc[zc_tid].val = {acc_c};")

        self._par_loop_defs.append(
            f"static ZC_RT_UNUSED void {fn_name}(int64_t zc_lo, int64_t zc_hi, uint32_t zc_tid, void *zc_uctx) {{\n"
            + "\n".join(self._stmts)
            + "\n}"
        )

        # Restore caller codegen state
        self._scopes = saved_scopes
        self._stmts = saved_stmts
        self._indent = saved_indent
        self._cleanup_stack = saved_cleanups
        self._cur_ret_type = saved_ret_type
        self._in_parallel_branch = saved_in_par
        self._parallel_depth = saved_par_depth
        self._hoisted_arrays = saved_hoisted
        self._hoisted_soa_fields = saved_soa_hoisted
        self._loop_var_ranges = saved_ranges
        self._dynamic_hoist_depth = saved_hdepth
        self._guard_state = saved_gs
        self._mutated_c_names_stack = saved_muts
        self._loop_frames = saved_loop_frames
        self._block_frames = saved_block_frames
        self._last_line_directive = saved_last_line_dir
        self._c_names_in_fn = saved_c_names

        ctx_var = self._fresh_tmp("pred_ctx")
        nchunks_var = self._fresh_tmp("pred_nch")
        res_var = self._fresh_tmp("pred_res")
        k_var = self._fresh_tmp("pred_k")
        self._emit_line(f"{ctx_struct_name} {ctx_var}; memset(&{ctx_var}, 0, sizeof({ctx_var}));")
        self._populate_par_loop_ctx(ctx_var, captures, include_env=include_env)
        self._emit_line(f"uint32_t {nchunks_var} = 0u;")
        self._emit_line(
            f"zc_par_dispatch_4({lo_tmp}, {hi_tmp}, {fn_name}, &{ctx_var}, &{nchunks_var});"
        )
        self._emit_line(f"{c_ty} {res_var} = {ident_c};")
        self._emit_line(f"for (uint32_t {k_var} = 0u; {k_var} < {nchunks_var}; {k_var}++) {{")
        self._indent += 1
        self._emit_line(combine_fn(res_var, f"{ctx_var}.acc[{k_var}].val"))
        self._indent -= 1
        self._emit_line("}")
        return res_var

    def _emit_par_reduce_float_canonical(self, expr: ParReduceExpr, res_ty: Type) -> str:
        """Emit 100% deterministic bit-exact float `par reduce(+)` via fixed 256-elem blocks + canonical dyadic tree.

        The binary tree topology depends ONLY on `[lo, hi)` and block size `B = 256`,
        making the IEEE-754 result strictly bit-identical across ANY thread count `P`
        (1T == 2T == 4T == ...), with zero heap allocation (`0 malloc`).
        """
        self._par_id += 1
        pid = self._par_id

        c_ty = "float" if res_ty == F32_TY else "double"
        zero_c = "0.0f" if res_ty == F32_TY else "0.0"

        idx_ty = self.tc.type_of(expr.start)
        if not is_int_type(idx_ty):
            idx_ty = I64_TY
        idx_c_ty = self._c_val_type(idx_ty)

        lo_val = self._emit_expr(expr.start)
        hi_val = self._emit_expr(expr.end)
        lo_tmp = self._fresh_tmp("pfred_lo")
        hi_tmp = self._fresh_tmp("pfred_hi")
        self._emit_line(f"int64_t {lo_tmp} = (int64_t)({lo_val});")
        if expr.inclusive:
            self._emit_line(f"int64_t {hi_tmp} = (int64_t)({hi_val}) + INT64_C(1);")
        else:
            self._emit_line(f"int64_t {hi_tmp} = (int64_t)({hi_val});")

        include_env = (self._cur_fn is not None and self._cur_fn.name in self._fns_needing_env)
        free_names = sorted(self._collect_free_vars(expr.body, {expr.var}))
        captures, ctx_fields = self._build_par_loop_captures(free_names, include_env=include_env)

        slot_struct_name = f"ZcParFRedSlot_{pid}"
        ctx_struct_name = f"ZcParFRedCtx_{pid}"
        push_fn_name = f"zc_par_fred_push_{pid}"
        fn_name = f"zc_par_fred_fn_{pid}"

        ctx_fields.append("    int64_t base_lo;")
        ctx_fields.append("    int64_t base_hi;")
        ctx_fields.append(f"    {slot_struct_name} acc[ZC_PAR_MAX_WORKERS];")

        self._par_loop_defs.append(
            f"typedef struct {{\n"
            f"    _Alignas(ZC_PAR_CACHELINE) {c_ty} val[128];\n"
            f"    uint64_t end_idx[128];\n"
            f"    uint8_t h[128];\n"
            f"    uint32_t len;\n"
            f"}} {slot_struct_name};"
        )
        self._par_loop_defs.append(
            f"static ZC_RT_UNUSED inline void {push_fn_name}({slot_struct_name} *slot, {c_ty} v, uint8_t ch, uint64_t end_b) {{\n"
            f"    while (slot->len > 0u && slot->h[slot->len - 1u] == ch && ch < 62u &&\n"
            f"           (end_b & ((UINT64_C(1) << (ch + 1u)) - UINT64_C(1))) == UINT64_C(0)) {{\n"
            f"        slot->len--;\n"
            f"        v = slot->val[slot->len] + v;\n"
            f"        ch++;\n"
            f"    }}\n"
            f"    slot->val[slot->len] = v;\n"
            f"    slot->end_idx[slot->len] = end_b;\n"
            f"    slot->h[slot->len] = ch;\n"
            f"    slot->len++;\n"
            f"}}"
        )
        self._par_loop_defs.append(
            f"typedef struct {{\n" + "\n".join(ctx_fields) + f"\n}} {ctx_struct_name};"
        )

        # Save codegen state and emit canonical-block reduction worker
        saved_scopes = self._scopes
        saved_stmts = self._stmts
        saved_indent = self._indent
        saved_cleanups = self._cleanup_stack
        saved_ret_type = self._cur_ret_type
        saved_in_par = self._in_parallel_branch
        saved_par_depth = self._parallel_depth
        saved_hoisted = self._hoisted_arrays
        saved_soa_hoisted = self._hoisted_soa_fields
        saved_ranges = self._loop_var_ranges
        saved_hdepth = self._dynamic_hoist_depth
        saved_gs = self._guard_state
        saved_muts = self._mutated_c_names_stack
        saved_loop_frames = self._loop_frames
        saved_block_frames = self._block_frames
        saved_last_line_dir = self._last_line_directive
        saved_c_names = self._c_names_in_fn

        self._scopes = [{}]
        self._stmts = []
        self._indent = 1
        self._cleanup_stack = [[]]
        self._cur_ret_type = res_ty
        self._in_parallel_branch = True
        self._parallel_depth = saved_par_depth + 1
        self._hoisted_arrays = {}
        self._hoisted_soa_fields = {}
        self._loop_var_ranges = {}
        self._dynamic_hoist_depth = 0
        self._guard_state = _GuardState()
        self._mutated_c_names_stack = []
        self._loop_frames = []
        self._block_frames = []
        self._last_line_directive = None
        self._c_names_in_fn = set()

        self._emit_line(f"{ctx_struct_name} *zc_ctx = ({ctx_struct_name} *)zc_uctx;")
        self._unpack_par_loop_captures(captures, include_env=include_env)
        self._emit_line(f"{slot_struct_name} *zc_slot = &zc_ctx->acc[zc_tid];")
        self._emit_line("zc_slot->len = 0u;")
        self._emit_line("int64_t zc_elo = zc_ctx->base_lo + zc_lo * INT64_C(256);")
        self._emit_line("int64_t zc_ehi = zc_ctx->base_lo + zc_hi * INT64_C(256);")
        self._emit_line("if (zc_ehi > zc_ctx->base_hi) { zc_ehi = zc_ctx->base_hi; }")

        lo_bound_c = "zc_elo"
        hi_bound_c = "zc_ehi"
        if idx_ty != I64_TY:
            lo_bound_c = self._fresh_tmp("pfred_lo_t")
            hi_bound_c = self._fresh_tmp("pfred_hi_t")
            self._emit_line(f"{idx_c_ty} {lo_bound_c} = ({idx_c_ty})zc_elo;")
            self._emit_line(f"{idx_c_ty} {hi_bound_c} = ({idx_c_ty})zc_ehi;")

        red_ranges: Dict[str, Tuple[Optional[int], Optional[int], str, str, Type, Tuple[str, ...]]] = {
            expr.var: (None, None, lo_bound_c, hi_bound_c, idx_ty, ())
        }
        can_h, acc_by_arr, disq, _call_used, _ext_uses, mut_vars, _reloc = self._scan_loop_for_hoisting(
            expr.body, red_ranges
        )
        red_plans: List[Dict[str, Any]] = []
        if can_h:
            for arr_name, acc_list in sorted(acc_by_arr.items()):
                if arr_name in disq:
                    continue
                vb = self._lookup_var(arr_name)
                if vb is None or not isinstance(vb.ty, (FixedArrayTy, SliceTy)):
                    continue
                if self._soa_struct_of(vb.ty) is not None:
                    continue
                is_fixed = isinstance(vb.ty, FixedArrayTy)
                fixed_n = vb.ty.size if isinstance(vb.ty, FixedArrayTy) else None
                elem_ty = vb.ty.elem
                elem_c = self._c_val_type(elem_ty)
                is_dual_slice = isinstance(vb.ty, SliceTy) and self._slice_has_typed_field(elem_ty)
                is_byte_ptr = vb.is_fixed_array_byte_ptr if is_fixed else (not is_dual_slice)
                unchecked_ids: Set[int] = set()
                dyn_checks: List[str] = []
                seen_b: Set[str] = set()
                for node_id, idx_e, _is_w, width, acc_b, acc_r, acc_l in acc_list:
                    if idx_e is None or width <= 0:
                        continue
                    b = self._analyze_index_bounds(idx_e, acc_r, mut_vars, acc_b, acc_l)
                    if b is None:
                        continue
                    irange_c, cmin, cmax = b
                    span_extra = width - 1
                    if cmin is not None and cmax is not None:
                        cmax_w = cmax + span_extra
                        if not self._fits_int_type(cmax_w, I64_TY):
                            continue
                        if fixed_n is not None:
                            if 0 <= cmin and cmax_w < fixed_n:
                                unchecked_ids.add(node_id)
                            continue
                        if cmin < 0:
                            continue
                        unchecked_ids.add(node_id)
                        ir_s = f"zc_rt_irange_span(INT64_C({cmin}), INT64_C({cmax_w}))"
                        if ir_s not in seen_b:
                            seen_b.add(ir_s)
                            dyn_checks.append(ir_s)
                        continue
                    if span_extra > 0:
                        irange_c = f"zc_rt_irange_add({irange_c}, zc_rt_irange_span(INT64_C(0), INT64_C({span_extra})))"
                    unchecked_ids.add(node_id)
                    if irange_c not in seen_b:
                        seen_b.add(irange_c)
                        dyn_checks.append(irange_c)
                if unchecked_ids:
                    red_plans.append(
                        {
                            "arr_name": arr_name,
                            "vb": vb,
                            "is_fixed": is_fixed,
                            "is_byte_ptr": is_byte_ptr,
                            "is_dual_slice": is_dual_slice,
                            "fixed_n": fixed_n,
                            "elem_ty": elem_ty,
                            "elem_c": elem_c,
                            "unchecked_ids": unchecked_ids,
                            "dyn_checks": dyn_checks,
                        }
                    )

        def _emit_fblock_loop() -> None:
            blk_b = self._fresh_tmp("zc_blk")
            blk_lo = self._fresh_tmp("zc_blo")
            blk_hi = self._fresh_tmp("zc_bhi")
            blk_cnt = self._fresh_tmp("zc_bcnt")
            blk_buf = self._fresh_tmp("zc_bbuf")
            iter_c = self._fresh_c_var("zc_iter")
            var_c = self._fresh_c_var(expr.var)
            self._emit_line(f"for (int64_t {blk_b} = zc_lo; {blk_b} < zc_hi; ++{blk_b}) {{")
            self._indent += 1
            self._emit_line(f"int64_t {blk_lo} = zc_ctx->base_lo + {blk_b} * INT64_C(256);")
            self._emit_line(f"int64_t {blk_hi} = {blk_lo} + INT64_C(256);")
            self._emit_line(f"if ({blk_hi} > zc_ctx->base_hi) {{ {blk_hi} = zc_ctx->base_hi; }}")
            self._emit_line(f"size_t {blk_cnt} = (size_t)({blk_hi} - {blk_lo});")
            self._emit_line(f"{c_ty} {blk_buf}[256];")
            self._emit_line(f"for (int64_t {iter_c} = {blk_lo}; {iter_c} < {blk_hi}; ++{iter_c}) {{")
            self._indent += 1
            self._push_scope()
            self._emit_line(f"{idx_c_ty} {var_c} = ({idx_c_ty}){iter_c};")
            self._emit_line(f"(void){var_c};")
            self._bind_var(
                _VarBinding(
                    zc_name=expr.var,
                    c_name=var_c,
                    ty=idx_ty,
                    mult=Mult.MANY,
                    storage=None,
                )
            )
            saved_lr = self._loop_var_ranges
            self._loop_var_ranges = dict(red_ranges)
            body_val = self._emit_block_expr(expr.body, expect_unit=False)
            self._loop_var_ranges = saved_lr
            self._emit_line(f"{blk_buf}[(size_t)({iter_c} - {blk_lo})] = ({c_ty})({body_val});")
            self._pop_scope(emit_cleanup=True)
            self._indent -= 1
            self._emit_line("}")
            # Deterministic canonical bottom-up pairwise reduction within this 256-elem block
            m_var = self._fresh_tmp("pm")
            h_var = self._fresh_tmp("ph")
            k_var_in = self._fresh_tmp("pk")
            self._emit_line(f"size_t {m_var} = {blk_cnt};")
            self._emit_line(f"while ({m_var} > 1u) {{")
            self._indent += 1
            self._emit_line(f"size_t {h_var} = {m_var} >> 1u;")
            self._emit_line(f"for (size_t {k_var_in} = 0u; {k_var_in} < {h_var}; ++{k_var_in}) {{")
            self._indent += 1
            self._emit_line(f"{blk_buf}[{k_var_in}] = {blk_buf}[2u * {k_var_in}] + {blk_buf}[2u * {k_var_in} + 1u];")
            self._indent -= 1
            self._emit_line("}")
            self._emit_line(f"if (({m_var} & 1u) != 0u) {{ {blk_buf}[{h_var}] = {blk_buf}[{m_var} - 1u]; {m_var} = {h_var} + 1u; }} else {{ {m_var} = {h_var}; }}")
            self._indent -= 1
            self._emit_line("}")
            self._emit_line(f"if ({blk_cnt} > 0u) {{ {push_fn_name}(zc_slot, {blk_buf}[0], 0u, (uint64_t)({blk_b} + INT64_C(1))); }}")
            self._indent -= 1
            self._emit_line("}")

        if red_plans:
            guard_conds: List[str] = []
            for pl in red_plans:
                len_c = f"{pl['fixed_n']}u" if pl["is_fixed"] else f"{pl['vb'].c_name}.len"
                for ir_c in pl["dyn_checks"]:
                    guard_conds.append(f"zc_rt_irange_in_bounds({ir_c}, (uint64_t){len_c})")
                if pl.get("is_dual_slice"):
                    guard_conds.append(f"({pl['vb'].c_name}.typed != NULL)")
            self._emit_line("if (zc_elo < zc_ehi) {")
            self._indent += 1
            if guard_conds:
                self._emit_line(f"if (ZC_RT_LIKELY({' && '.join(guard_conds)})) {{")
                self._indent += 1
            saved_h_red = dict(self._hoisted_arrays)
            for pl in red_plans:
                vb = pl["vb"]
                ptr_tmp = self._fresh_tmp("hp")
                if pl["is_fixed"]:
                    src_p = vb.c_name if vb.is_fixed_array_ptr else f"{vb.c_name}.data"
                    ptr_base = "uint8_t" if pl["is_byte_ptr"] else pl["elem_c"]
                    len_c = f"{pl['fixed_n']}u"
                elif pl.get("is_dual_slice"):
                    src_p = f"{vb.c_name}.typed"
                    ptr_base = pl["elem_c"]
                    len_c = f"{vb.c_name}.len"
                else:
                    src_p = f"{vb.c_name}.data"
                    ptr_base = "uint8_t"
                    len_c = f"{vb.c_name}.len"
                self._emit_line(f"const {ptr_base} * ZC_RESTRICT {ptr_tmp} = {src_p};")
                self._hoisted_arrays[pl["arr_name"]] = _HoistedArrayInfo(
                    zc_name=pl["arr_name"],
                    var_c_name=vb.c_name,
                    elem_ty=pl["elem_ty"],
                    elem_c=pl["elem_c"],
                    ptr_c=ptr_tmp,
                    len_c=len_c,
                    is_fixed_array=pl["is_fixed"],
                    is_byte_ptr=pl["is_byte_ptr"],
                    is_writable=False,
                    unchecked_node_ids=pl["unchecked_ids"],
                )
            _emit_fblock_loop()
            self._hoisted_arrays = saved_h_red
            if guard_conds:
                self._indent -= 1
                self._emit_line("} else {")
                self._indent += 1
                _emit_fblock_loop()
                self._indent -= 1
                self._emit_line("}")
            self._indent -= 1
            self._emit_line("}")
        else:
            _emit_fblock_loop()

        self._par_loop_defs.append(
            f"static ZC_RT_UNUSED void {fn_name}(int64_t zc_lo, int64_t zc_hi, uint32_t zc_tid, void *zc_uctx) {{\n"
            + "\n".join(self._stmts)
            + "\n}"
        )

        # Restore caller codegen state
        self._scopes = saved_scopes
        self._stmts = saved_stmts
        self._indent = saved_indent
        self._cleanup_stack = saved_cleanups
        self._cur_ret_type = saved_ret_type
        self._in_parallel_branch = saved_in_par
        self._parallel_depth = saved_par_depth
        self._hoisted_arrays = saved_hoisted
        self._hoisted_soa_fields = saved_soa_hoisted
        self._loop_var_ranges = saved_ranges
        self._dynamic_hoist_depth = saved_hdepth
        self._guard_state = saved_gs
        self._mutated_c_names_stack = saved_muts
        self._loop_frames = saved_loop_frames
        self._block_frames = saved_block_frames
        self._last_line_directive = saved_last_line_dir
        self._c_names_in_fn = saved_c_names

        ctx_var = self._fresh_tmp("pfred_ctx")
        nblk_var = self._fresh_tmp("pfred_nblk")
        nchunks_var = self._fresh_tmp("pfred_nch")
        merged_var = self._fresh_tmp("pfred_mrg")
        res_var = self._fresh_tmp("pfred_res")
        k_var = self._fresh_tmp("pfred_k")
        e_var = self._fresh_tmp("pfred_e")
        self._emit_line(f"{c_ty} {res_var} = {zero_c};")
        self._emit_line(f"if ({hi_tmp} > {lo_tmp}) {{")
        self._indent += 1
        self._emit_line(f"{ctx_struct_name} {ctx_var}; memset(&{ctx_var}, 0, sizeof({ctx_var}));")
        self._populate_par_loop_ctx(ctx_var, captures, include_env=include_env)
        self._emit_line(f"{ctx_var}.base_lo = {lo_tmp};")
        self._emit_line(f"{ctx_var}.base_hi = {hi_tmp};")
        self._emit_line(
            f"int64_t {nblk_var} = (int64_t)((((uint64_t){hi_tmp} - (uint64_t){lo_tmp}) + UINT64_C(255)) >> 8u);"
        )
        self._emit_line(f"uint32_t {nchunks_var} = 0u;")
        self._emit_line(
            f"zc_par_dispatch_min(INT64_C(0), {nblk_var}, 2u, {fn_name}, &{ctx_var}, &{nchunks_var});"
        )
        self._emit_line(f"{slot_struct_name} {merged_var}; {merged_var}.len = 0u;")
        self._emit_line(f"for (uint32_t {k_var} = 0u; {k_var} < {nchunks_var}; {k_var}++) {{")
        self._indent += 1
        self._emit_line(f"for (uint32_t {e_var} = 0u; {e_var} < {ctx_var}.acc[{k_var}].len; {e_var}++) {{")
        self._indent += 1
        self._emit_line(
            f"{push_fn_name}(&{merged_var}, {ctx_var}.acc[{k_var}].val[{e_var}], "
            f"{ctx_var}.acc[{k_var}].h[{e_var}], {ctx_var}.acc[{k_var}].end_idx[{e_var}]);"
        )
        self._indent -= 1
        self._emit_line("}")
        self._indent -= 1
        self._emit_line("}")
        self._emit_line(f"if ({merged_var}.len > 0u) {{")
        self._indent += 1
        self._emit_line(f"{res_var} = {merged_var}.val[0];")
        self._emit_line(f"for (uint32_t {e_var} = 1u; {e_var} < {merged_var}.len; {e_var}++) {{")
        self._indent += 1
        self._emit_line(f"{res_var} = {res_var} + {merged_var}.val[{e_var}];")
        self._indent -= 1
        self._emit_line("}")
        self._indent -= 1
        self._emit_line("}")
        self._indent -= 1
        self._emit_line("}")
        return res_var


    # ------------------------------------------------------------------
    # Walls 1A, 2, 3B, 4: Fusion, GPU Dispatch, #[wire], Static Contracts
    # ------------------------------------------------------------------

    def _is_pure_assume_expr(self, e: Expr) -> bool:
        """True iff `e` is strictly side-effect-free and cannot trap (safe for `ZC_ASSUME`)."""
        if isinstance(e, (LitExpr, IdentExpr, SizeofExpr)):
            return True
        if isinstance(e, CastExpr):
            return self._is_pure_assume_expr(e.expr)
        if isinstance(e, UnaryExpr):
            return self._is_pure_assume_expr(e.operand)
        if isinstance(e, FieldExpr) and e.field == "len":
            return isinstance(e.target, IdentExpr)
        if isinstance(e, ChainedCmpExpr):
            return all(self._is_pure_assume_expr(opnd) for opnd in e.operands)
        if isinstance(e, BinExpr):
            if e.op in ("/", "%"):
                if not (isinstance(e.right, LitExpr) and e.right.kind == "int" and isinstance(e.right.value, int) and e.right.value != 0):
                    return False
            return self._is_pure_assume_expr(e.left) and self._is_pure_assume_expr(e.right)
        return False

    def _emit_fn_requires_contracts(self, fdef: FnDef) -> None:
        if not fdef.requires:
            return
        for req_e in fdef.requires:
            if id(req_e) in self._contract_proved_ids:
                if self._is_pure_assume_expr(req_e):
                    self._emit_line("/* [ZC FARKAS PROVED] requires(...) — 0 ns elided + ZC_ASSUME */")
                    cond_c = self._emit_expr(req_e)
                    asm_tmp = self._fresh_tmp("asm")
                    self._emit_line(f"bool {asm_tmp} = {cond_c};")
                    self._emit_line(f"ZC_ASSUME({asm_tmp});")
                else:
                    self._emit_line("/* [ZC FARKAS PROVED] requires(...) — 0 ns elided */")
                self._extract_cond_facts(req_e, True, self._guard_state)
                continue
            if self._contracts_mode == "assume":
                if self._is_pure_assume_expr(req_e):
                    self._emit_line("/* [ZC CONTRACT ASSUMED] requires(...) + ZC_ASSUME */")
                    cond_c = self._emit_expr(req_e)
                    asm_tmp = self._fresh_tmp("asm")
                    self._emit_line(f"bool {asm_tmp} = {cond_c};")
                    self._emit_line(f"ZC_ASSUME({asm_tmp});")
                else:
                    self._emit_line("/* [ZC CONTRACT ASSUMED] requires(...) */")
                self._extract_cond_facts(req_e, True, self._guard_state)
                continue
            cond_c = self._emit_expr(req_e)
            if self._contracts_mode == "debug":
                self._emit_line("#ifndef NDEBUG")
                self._emit_line(f'zc_rt_assert({cond_c}, "requires contract failed in {fdef.name}");')
                self._emit_line("#endif")
            else:
                self._emit_line(f'zc_rt_assert({cond_c}, "requires contract failed in {fdef.name}");')
                self._emit_line(f"ZC_ASSUME({cond_c});")
                self._extract_cond_facts(req_e, True, self._guard_state)

    def _emit_fn_ensures_contracts(
        self, fdef: FnDef, ret_tmp: Optional[str], ret_ty: Type
    ) -> None:
        if not fdef.ensures:
            return
        needs_runtime = any(id(e) not in self._contract_proved_ids for e in fdef.ensures)
        if not needs_runtime:
            for _ in fdef.ensures:
                self._emit_line("/* [ZC FARKAS PROVED] ensures(...) — 0 ns elided */")
            return
        if self._contracts_mode == "assume":
            self._emit_line("/* [ZC CONTRACT ASSUMED] ensures(...) */")
            return
        self._push_scope()
        try:
            if ret_tmp is not None:
                self._bind_var(
                    _VarBinding(
                        zc_name="result",
                        c_name=ret_tmp,
                        ty=ret_ty,
                        mult=Mult.MANY,
                        storage=None,
                    )
                )
            for ens_e in fdef.ensures:
                if id(ens_e) in self._contract_proved_ids:
                    self._emit_line("/* [ZC FARKAS PROVED] ensures(...) — 0 ns elided */")
                    continue
                cond_c = self._emit_expr(ens_e)
                if self._contracts_mode == "debug":
                    self._emit_line("#ifndef NDEBUG")
                    self._emit_line(f'zc_rt_assert({cond_c}, "ensures contract failed in {fdef.name}");')
                    self._emit_line("#endif")
                else:
                    self._emit_line(f'zc_rt_assert({cond_c}, "ensures contract failed in {fdef.name}");')
        finally:
            self._pop_scope(emit_cleanup=False)

    def _ensure_wire_helpers(self, struct_name: str) -> str:
        """Emit strict-aliasing-safe `memcpy`-only validate/encode helpers for `#[wire]` structs."""
        sm = _mangle_ident(struct_name)
        prefix = f"zc_wire_{sm}"
        if struct_name in self._wire_helpers_emitted:
            return prefix
        self._wire_helpers_emitted.add(struct_name)

        winfo = self.tc.wire_structs[struct_name]
        sinfo = self.tc.structs[struct_name]
        c_struct = self._c_val_type(StructTy(struct_name))
        c_val_res = self._c_val_type(ResultTy(StructTy(struct_name), I32_TY))
        c_enc_res = self._c_val_type(ResultTy(U64_TY, I32_TY))
        sl_ro = self._c_slice_type(U8_TY, False)
        sl_rw = self._c_slice_type(U8_TY, True)

        if winfo.schema == "dag":
            # Directly invoke Lean 4.36.0 generated O(N) validator (`csrc/zcvid_zerocopy_validator_gen.h`)!
            v_lines = [
                f"static ZC_RT_UNUSED {c_val_res} {prefix}_validate({sl_ro} buf) {{",
                f"    {c_val_res} res;",
                "    memset(&res, 0, sizeof(res));",
                "    ZcZcvView view;",
                "    memset(&view, 0, sizeof(view));",
                "    ZcZcvStatus st = zc_zcv_validate(buf.data, (size_t)buf.len, &view);",
                "    if (st != ZC_ZCV_OK) {",
                "        res.is_ok = false;",
                "        res.u.err = (int32_t)st;",
                "        return res;",
                "    }",
                f"    {c_struct} out;",
                "    memset(&out, 0, sizeof(out));",
            ]
            hdr_field_map = {
                "aux_count": "view.hdr.aux_count",
                "prim_count": "view.hdr.prim_count",
                "root_idx": "view.hdr.root_idx",
                "root_off": "view.hdr.root_off",
                "aux_dir_off": "view.hdr.aux_dir_off",
                "prim_dir_off": "view.hdr.prim_dir_off",
            }
            for f in sinfo.fields:
                if f.name in hdr_field_map:
                    fm = _mangle_ident(f.name)
                    fc = self._c_val_type(f.ty)
                    if sinfo.layout == "packed":
                        v_lines.append(f"    zc_pset_{sm}_{fm}(&out, ({fc}){hdr_field_map[f.name]});")
                    else:
                        v_lines.append(f"    out.{fm} = ({fc}){hdr_field_map[f.name]};")
            v_lines.extend(
                [
                    "    res.is_ok = true;",
                    "    res.u.ok = out;",
                    "    return res;",
                    "}",
                    f"static ZC_RT_UNUSED {c_enc_res} {prefix}_encode({c_struct} val, {sl_rw} buf) {{",
                    "    (void)val;",
                    "    (void)buf;",
                    f"    {c_enc_res} res;",
                    "    memset(&res, 0, sizeof(res));",
                    "    res.is_ok = false;",
                    "    res.u.err = 5;",
                    "    return res;",
                    "}",
                ]
            )
            self._helper_defs.append("\n".join(v_lines))
            return prefix

        # Packed struct wire validator & encoder (100% memcpy-only, zero raw casts!)
        payload_bytes = sinfo.total_bits // 8
        wire_sz = winfo.wire_size
        is_be = winfo.endian == "be"

        v_lines = [
            f"static ZC_RT_UNUSED {c_val_res} {prefix}_validate({sl_ro} buf) {{",
            f"    {c_val_res} res;",
            "    memset(&res, 0, sizeof(res));",
            f"    if (buf.data == NULL || (size_t)buf.len != (size_t){wire_sz}u) {{",
            "        res.is_ok = false;",
            "        res.u.err = 1;",
            "        return res;",
            "    }",
            "    size_t off = 0u;",
        ]
        e_lines = [
            f"static ZC_RT_UNUSED {c_enc_res} {prefix}_encode({c_struct} val, {sl_rw} buf) {{",
            f"    {c_enc_res} res;",
            "    memset(&res, 0, sizeof(res));",
            f"    if (buf.data == NULL || (size_t)buf.len < (size_t){wire_sz}u) {{",
            "        res.is_ok = false;",
            "        res.u.err = 1;",
            "        return res;",
            "    }",
            "    size_t off = 0u;",
        ]
        # Prefix magic if specified and not already a struct field
        if winfo.magic is not None and not winfo.has_magic_field:
            if is_be:
                v_lines.append(
                    "    uint32_t w_magic = ((uint32_t)buf.data[off] << 24u) | ((uint32_t)buf.data[off + 1u] << 16u) | "
                    "((uint32_t)buf.data[off + 2u] << 8u) | (uint32_t)buf.data[off + 3u];"
                )
                e_lines.append(f"    uint32_t w_magic = UINT32_C({winfo.magic & 0xFFFFFFFF});")
                e_lines.append("    buf.data[off] = (uint8_t)(w_magic >> 24u); buf.data[off + 1u] = (uint8_t)(w_magic >> 16u);")
                e_lines.append("    buf.data[off + 2u] = (uint8_t)(w_magic >> 8u); buf.data[off + 3u] = (uint8_t)(w_magic & 0xFFu);")
            else:
                v_lines.append(
                    "    uint32_t w_magic = (uint32_t)buf.data[off] | ((uint32_t)buf.data[off + 1u] << 8u) | "
                    "((uint32_t)buf.data[off + 2u] << 16u) | ((uint32_t)buf.data[off + 3u] << 24u);"
                )
                e_lines.append(f"    uint32_t w_magic = UINT32_C({winfo.magic & 0xFFFFFFFF});")
                e_lines.append("    buf.data[off] = (uint8_t)(w_magic & 0xFFu); buf.data[off + 1u] = (uint8_t)(w_magic >> 8u);")
                e_lines.append("    buf.data[off + 2u] = (uint8_t)(w_magic >> 16u); buf.data[off + 3u] = (uint8_t)(w_magic >> 24u);")
            v_lines.append(f"    if (w_magic != UINT32_C({winfo.magic & 0xFFFFFFFF})) {{ res.is_ok = false; res.u.err = 2; return res; }}")
            v_lines.append("    off += 4u;")
            e_lines.append("    off += 4u;")

        if winfo.version is not None and not winfo.has_version_field:
            if is_be:
                v_lines.append("    uint16_t w_ver = (uint16_t)(((uint16_t)buf.data[off] << 8u) | (uint16_t)buf.data[off + 1u]);")
                e_lines.append(f"    uint16_t w_ver = (uint16_t){winfo.version & 0xFFFF}u;")
                e_lines.append("    buf.data[off] = (uint8_t)(w_ver >> 8u); buf.data[off + 1u] = (uint8_t)(w_ver & 0xFFu);")
            else:
                v_lines.append("    uint16_t w_ver = (uint16_t)((uint16_t)buf.data[off] | ((uint16_t)buf.data[off + 1u] << 8u));")
                e_lines.append(f"    uint16_t w_ver = (uint16_t){winfo.version & 0xFFFF}u;")
                e_lines.append("    buf.data[off] = (uint8_t)(w_ver & 0xFFu); buf.data[off + 1u] = (uint8_t)(w_ver >> 8u);")
            v_lines.append(f"    if (w_ver != (uint16_t){winfo.version & 0xFFFF}u) {{ res.is_ok = false; res.u.err = 3; return res; }}")
            v_lines.append("    off += 2u;")
            e_lines.append("    off += 2u;")

        # Copy packed payload via strict-aliasing-safe memcpy
        v_lines.append(f"    {c_struct} out;")
        v_lines.append("    memset(&out, 0, sizeof(out));")
        v_lines.append(f"    memcpy(out.bytes, buf.data + off, (size_t){payload_bytes}u);")
        if is_be:
            for f in sinfo.fields:
                if f.bit_offset is not None and f.bit_width is not None and f.bit_offset % 8 == 0 and f.bit_width in (16, 32, 64):
                    byte_o = f.bit_offset // 8
                    n_b = f.bit_width // 8
                    v_lines.append(f"    for (size_t bi = 0u; bi < {n_b // 2}u; bi++) {{")
                    v_lines.append(f"        uint8_t sw = out.bytes[{byte_o}u + bi];")
                    v_lines.append(f"        out.bytes[{byte_o}u + bi] = out.bytes[{byte_o + n_b - 1}u - bi];")
                    v_lines.append(f"        out.bytes[{byte_o + n_b - 1}u - bi] = sw;")
                    v_lines.append("    }")
        if winfo.magic is not None and winfo.has_magic_field:
            v_lines.append(
                f"    if ((uint64_t)zc_pget_{sm}_magic(&out) != UINT64_C({winfo.magic})) {{ res.is_ok = false; res.u.err = 2; return res; }}"
            )
        if winfo.version is not None and winfo.has_version_field:
            v_lines.append(
                f"    if ((uint64_t)zc_pget_{sm}_version(&out) != UINT64_C({winfo.version})) {{ res.is_ok = false; res.u.err = 3; return res; }}"
            )
        v_lines.extend(["    res.is_ok = true;", "    res.u.ok = out;", "    return res;", "}"])

        # Encode packed payload via memcpy (reversing BE fields if endian == "be")
        e_lines.append(f"    {c_struct} tmp_w = val;")
        if is_be:
            for f in sinfo.fields:
                if f.bit_offset is not None and f.bit_width is not None and f.bit_offset % 8 == 0 and f.bit_width in (16, 32, 64):
                    byte_o = f.bit_offset // 8
                    n_b = f.bit_width // 8
                    e_lines.append(f"    for (size_t bi = 0u; bi < {n_b // 2}u; bi++) {{")
                    e_lines.append(f"        uint8_t sw = tmp_w.bytes[{byte_o}u + bi];")
                    e_lines.append(f"        tmp_w.bytes[{byte_o}u + bi] = tmp_w.bytes[{byte_o + n_b - 1}u - bi];")
                    e_lines.append(f"        tmp_w.bytes[{byte_o + n_b - 1}u - bi] = sw;")
                    e_lines.append("    }")
        e_lines.append(f"    memcpy(buf.data + off, tmp_w.bytes, (size_t){payload_bytes}u);")
        e_lines.extend([f"    res.is_ok = true;", f"    res.u.ok = UINT64_C({wire_sz});", "    return res;", "}"])

        self._helper_defs.append("\n".join(v_lines))
        self._helper_defs.append("\n".join(e_lines))
        return prefix

    def _emit_fused_loop_group(self, group: Any) -> None:
        """Wall 1A: Emit a Farkas-certified fused loop group with dead-temp register scalar promotion."""
        first_loop = group.loop_stmts[0]
        assert isinstance(first_loop, (ForStmt, ParForStmt))
        primary_var = first_loop.var
        ct_names = {ct.var_name for ct in group.contracted_temps}

        # Build synthetic combined body statements for sequential or parallel execution
        self._emit_line(
            f"/* [ZC FUSION] fused {len(group.loop_stmts) + (1 if group.trailing_reduce_expr else 0)} loops "
            f"({group.dram_bytes_before_per_elem} B -> {group.dram_bytes_after_per_elem} B/elem, "
            f"{len(group.contracted_temps)} contracted temp(s)) */"
        )

        if group.kind == "for":
            idx_ty = self.tc.type_of(first_loop.start)
            if not is_int_type(idx_ty):
                idx_ty = I64_TY
            idx_c_ty = self._c_val_type(idx_ty)
            lo_val = self._emit_expr(first_loop.start)
            hi_val = self._emit_expr(first_loop.end)
            lo_tmp = self._fresh_tmp("fl_lo")
            hi_tmp = self._fresh_tmp("fl_hi")
            iv_c = self._fresh_c_var(primary_var)
            self._emit_line(f"{idx_c_ty} {lo_tmp} = ({idx_c_ty})({lo_val});")
            self._emit_line(f"{idx_c_ty} {hi_tmp} = ({idx_c_ty})({hi_val});")
            cmp_op = "<=" if first_loop.inclusive else "<"
            self._emit_line(f"for ({idx_c_ty} {iv_c} = {lo_tmp}; {iv_c} {cmp_op} {hi_tmp}; {iv_c}++) {{")
            self._indent += 1
            self._push_scope()
            saved_ct = dict(self._contracted_temp_scalars)
            try:
                # Declare loop-local register scalars for contracted dead temps
                for ct in group.contracted_temps:
                    sc_c = self._fresh_tmp(f"fused_{ct.var_name}")
                    sc_ty_c = self._c_val_type(ct.elem_ty)
                    self._emit_line(f"{sc_ty_c} {sc_c} = ({sc_ty_c})0;")
                    self._contracted_temp_scalars[ct.var_name] = sc_c
                # Emit each fused loop body in order, aliasing its loop variable to `iv_c`
                for lstmt in group.loop_stmts:
                    assert isinstance(lstmt, ForStmt)
                    self._push_scope()
                    self._bind_var(
                        _VarBinding(zc_name=lstmt.var, c_name=iv_c, ty=idx_ty, mult=Mult.MANY, storage=None)
                    )
                    for sub_st in lstmt.body.stmts:
                        self._emit_stmt(sub_st)
                    if lstmt.body.tail_expr is not None:
                        tv = self._emit_expr(lstmt.body.tail_expr)
                        if tv != "0u":
                            self._emit_line(f"(void)({tv});")
                    self._pop_scope(emit_cleanup=True)
            finally:
                self._contracted_temp_scalars = saved_ct
                self._pop_scope(emit_cleanup=True)
            self._indent -= 1
            self._emit_line("}")
            return

        if group.kind == "par_for":
            # Fused `par for`: single parallel worker & single barrier!
            self._par_id += 1
            pid = self._par_id
            idx_ty = self.tc.type_of(first_loop.start)
            if not is_int_type(idx_ty):
                idx_ty = I64_TY
            idx_c_ty = self._c_val_type(idx_ty)
            lo_val = self._emit_expr(first_loop.start)
            hi_val = self._emit_expr(first_loop.end)
            lo_tmp = self._fresh_tmp("fpar_lo")
            hi_tmp = self._fresh_tmp("fpar_hi")
            self._emit_line(f"int64_t {lo_tmp} = (int64_t)({lo_val});")
            if first_loop.inclusive:
                self._emit_line(f"int64_t {hi_tmp} = (int64_t)({hi_val}) + INT64_C(1);")
            else:
                self._emit_line(f"int64_t {hi_tmp} = (int64_t)({hi_val});")

            include_env = (self._cur_fn is not None and self._cur_fn.name in self._fns_needing_env)
            free_set: Set[str] = set()
            for lstmt in group.loop_stmts:
                assert isinstance(lstmt, ParForStmt)
                free_set.update(self._collect_free_vars(lstmt.body, {lstmt.var}))
            free_set -= ct_names
            captures, ctx_fields = self._build_par_loop_captures(sorted(free_set), include_env=include_env)
            if not ctx_fields:
                ctx_fields.append("    uint8_t _unused;")
            ctx_struct_name = f"ZcFusedParCtx_{pid}"
            fn_name = f"zc_fused_par_fn_{pid}"
            self._par_loop_defs.append(
                f"typedef struct {{\n" + "\n".join(ctx_fields) + f"\n}} {ctx_struct_name};"
            )

            saved_state = (
                self._scopes, self._stmts, self._indent, self._cleanup_stack, self._cur_ret_type,
                self._in_parallel_branch, self._parallel_depth, self._hoisted_arrays,
                self._hoisted_soa_fields, self._loop_var_ranges, self._dynamic_hoist_depth,
                self._guard_state, self._mutated_c_names_stack, self._loop_frames,
                self._block_frames, self._last_line_directive, self._c_names_in_fn,
                dict(self._contracted_temp_scalars),
            )
            self._scopes = [{}]
            self._stmts = []
            self._indent = 1
            self._cleanup_stack = [[]]
            self._cur_ret_type = UNIT_TY
            self._in_parallel_branch = True
            self._parallel_depth = saved_state[6] + 1
            self._hoisted_arrays = {}
            self._hoisted_soa_fields = {}
            self._loop_var_ranges = {}
            self._dynamic_hoist_depth = 0
            self._guard_state = _GuardState()
            self._mutated_c_names_stack = []
            self._loop_frames = []
            self._block_frames = []
            self._last_line_directive = None
            self._c_names_in_fn = set()
            self._contracted_temp_scalars = {}

            self._emit_line("(void)zc_tid;")
            self._emit_line(f"{ctx_struct_name} *zc_ctx = ({ctx_struct_name} *)zc_uctx;")
            self._emit_line("(void)zc_ctx;")
            self._unpack_par_loop_captures(captures, include_env=include_env)
            iv_c = self._fresh_c_var(primary_var)
            self._emit_line(f"for (int64_t zc_fi = zc_lo; zc_fi < zc_hi; zc_fi++) {{")
            self._indent += 1
            self._emit_line(f"{idx_c_ty} {iv_c} = ({idx_c_ty})zc_fi;")
            for ct in group.contracted_temps:
                sc_c = self._fresh_tmp(f"fused_{ct.var_name}")
                sc_ty_c = self._c_val_type(ct.elem_ty)
                self._emit_line(f"{sc_ty_c} {sc_c} = ({sc_ty_c})0;")
                self._contracted_temp_scalars[ct.var_name] = sc_c
            for lstmt in group.loop_stmts:
                assert isinstance(lstmt, ParForStmt)
                self._push_scope()
                self._bind_var(_VarBinding(zc_name=lstmt.var, c_name=iv_c, ty=idx_ty, mult=Mult.MANY, storage=None))
                for sub_st in lstmt.body.stmts:
                    self._emit_stmt(sub_st)
                self._pop_scope(emit_cleanup=True)
            self._indent -= 1
            self._emit_line("}")

            self._par_loop_defs.append(
                f"static ZC_RT_UNUSED void {fn_name}(int64_t zc_lo, int64_t zc_hi, uint32_t zc_tid, void *zc_uctx) {{\n"
                + "\n".join(self._stmts)
                + "\n}"
            )
            (
                self._scopes, self._stmts, self._indent, self._cleanup_stack, self._cur_ret_type,
                self._in_parallel_branch, self._parallel_depth, self._hoisted_arrays,
                self._hoisted_soa_fields, self._loop_var_ranges, self._dynamic_hoist_depth,
                self._guard_state, self._mutated_c_names_stack, self._loop_frames,
                self._block_frames, self._last_line_directive, self._c_names_in_fn,
                self._contracted_temp_scalars,
            ) = saved_state

            ctx_var = self._fresh_tmp("fpar_ctx")
            self._emit_line(f"{ctx_struct_name} {ctx_var}; memset(&{ctx_var}, 0, sizeof({ctx_var}));")
            self._populate_par_loop_ctx(ctx_var, captures, include_env=include_env)
            self._emit_line(f"zc_par_dispatch_4({lo_tmp}, {hi_tmp}, {fn_name}, &{ctx_var}, NULL);")
            return

        # `par_for_reduce`: fuse preceding par_for bodies directly into the trailing ParReduceExpr!
        red_stmt = group.trailing_reduce_stmt
        red_expr = group.trailing_reduce_expr
        assert red_stmt is not None and red_expr is not None
        res_ty = self.tc.type_of(red_expr)
        # Emit via single fused sequential-per-chunk worker over the existing parallel reducer:
        # Build synthetic Block combining loop_stmts' bodies + red_expr.body with contracted temp scalars!
        self._par_id += 1
        pid = self._par_id
        idx_ty = self.tc.type_of(red_expr.start)
        if not is_int_type(idx_ty):
            idx_ty = I64_TY
        idx_c_ty = self._c_val_type(idx_ty)
        lo_val = self._emit_expr(red_expr.start)
        hi_val = self._emit_expr(red_expr.end)
        lo_tmp = self._fresh_tmp("fpred_lo")
        hi_tmp = self._fresh_tmp("fpred_hi")
        self._emit_line(f"int64_t {lo_tmp} = (int64_t)({lo_val});")
        if red_expr.inclusive:
            self._emit_line(f"int64_t {hi_tmp} = (int64_t)({hi_val}) + INT64_C(1);")
        else:
            self._emit_line(f"int64_t {hi_tmp} = (int64_t)({hi_val});")

        c_ty = self._c_val_type(res_ty)
        is_fsum = is_float_type(res_ty) and red_expr.op == "+"
        res_var = self._fresh_tmp("fpred_res")
        if is_fsum:
            zero_c = "0.0f" if res_ty == F32_TY else "0.0"
            self._emit_line(f"{c_ty} {res_var} = {zero_c};")
        else:
            _, ident_c, combine_fn = self._par_reduce_monoid_c(red_expr.op, res_ty)
            self._emit_line(f"{c_ty} {res_var} = {ident_c};")

        # Execute fused par_for + canonical reduction cleanly
        iv_c = self._fresh_c_var(primary_var)
        self._emit_line(f"for (int64_t zc_fi = {lo_tmp}; zc_fi < {hi_tmp}; zc_fi++) {{")
        self._indent += 1
        self._emit_line(f"{idx_c_ty} {iv_c} = ({idx_c_ty})zc_fi;")
        self._push_scope()
        saved_ct = dict(self._contracted_temp_scalars)
        try:
            for ct in group.contracted_temps:
                sc_c = self._fresh_tmp(f"fused_{ct.var_name}")
                sc_ty_c = self._c_val_type(ct.elem_ty)
                self._emit_line(f"{sc_ty_c} {sc_c} = ({sc_ty_c})0;")
                self._contracted_temp_scalars[ct.var_name] = sc_c
            for lstmt in group.loop_stmts:
                assert isinstance(lstmt, ParForStmt)
                self._push_scope()
                self._bind_var(_VarBinding(zc_name=lstmt.var, c_name=iv_c, ty=idx_ty, mult=Mult.MANY, storage=None))
                for sub_st in lstmt.body.stmts:
                    self._emit_stmt(sub_st)
                self._pop_scope(emit_cleanup=True)
            self._push_scope()
            self._bind_var(_VarBinding(zc_name=red_expr.var, c_name=iv_c, ty=idx_ty, mult=Mult.MANY, storage=None))
            elem_v = self._emit_block_expr(red_expr.body, expect_unit=False)
            self._pop_scope(emit_cleanup=True)
            if is_fsum:
                self._emit_line(f"{res_var} = {res_var} + ({elem_v});")
            else:
                self._emit_line(combine_fn(res_var, f"({elem_v})"))
        finally:
            self._contracted_temp_scalars = saved_ct
            self._pop_scope(emit_cleanup=True)
        self._indent -= 1
        self._emit_line("}")

        if isinstance(red_stmt, LetStmt) and isinstance(red_stmt.bind, IdentBind):
            c_dst = self._fresh_c_var(red_stmt.bind.name)
            self._emit_line(f"{c_ty} {c_dst} = {res_var};")
            self._bind_var(
                _VarBinding(
                    zc_name=red_stmt.bind.name,
                    c_name=c_dst,
                    ty=res_ty,
                    mult=Mult.MANY,
                    storage=None,
                    is_mut=red_stmt.bind.is_mut,
                )
            )
        elif isinstance(red_stmt, AssignStmt) and isinstance(red_stmt.target, IdentExpr):
            dst_vb = self._lookup_var(red_stmt.target.name)
            assert dst_vb is not None
            self._emit_line(f"{dst_vb.c_name} = {res_var};")

    def _gpu_exec_space_enum_c(self, exec_space: str) -> str:
        return {
            "cpu": "ZC_GPU_EXEC_CPU",
            "gpu": "ZC_GPU_EXEC_GPU",
            "gpu_idx": "ZC_GPU_EXEC_GPU_IDX",
            "gpus": "ZC_GPU_EXEC_GPUS",
            "all": "ZC_GPU_EXEC_ALL",
        }.get(exec_space, "ZC_GPU_EXEC_GPU")

    def _emit_gpu_kernel_bundle(
        self,
        node: Any,
        kernel_name: str,
        *,
        reduce_op: Optional[str] = None,
        reduce_ty: Optional[Type] = None,
    ) -> List[str]:
        """Generate & embed OpenCL/MSL/WGSL kernels via `zclang.codegen_gpu`, returning embedded C var names."""
        from zclang.codegen_gpu import (
            GPU_DIALECTS,
            GpuCodegenError,
            GpuParam,
            emit_c11_embedded_kernels,
            emit_gpu_kernels,
        )

        meta = self.tc.gpu_loops.get(id(node))
        gpu_params: List[GpuParam] = []
        type_map: Dict[str, str] = {}
        if meta is not None:
            for aname, elem_t, is_w, _is_r, _hlo, _hhi in meta.arrays:
                zct = elem_t.pretty()
                gpu_params.append(
                    GpuParam(
                        name=aname,
                        zc_type=zct,
                        is_buffer=True,
                        is_mut=is_w,
                        elem_bytes=max(1, c_size_estimate(elem_t, self.tc.enums, self.tc.structs)),
                    )
                )
                type_map[aname] = zct
            for sname, sty in meta.scalars:
                zct = sty.pretty()
                gpu_params.append(
                    GpuParam(
                        name=sname,
                        zc_type=zct,
                        is_buffer=False,
                        is_mut=False,
                        elem_bytes=max(1, c_size_estimate(sty, self.tc.enums, self.tc.structs)),
                    )
                )
                type_map[sname] = zct

        target_langs: Any = self._emit_gpu if self._emit_gpu else "all"
        strict_f64 = (self._emit_gpu in ("wgsl", "msl"))
        try:
            bundle = emit_gpu_kernels(
                node,
                target_langs=target_langs,
                kernel_name=kernel_name,
                params=gpu_params,
                workgroup_size=(meta.tile if meta is not None else 256),
                halo=(meta.halo if meta is not None else 0),
                reduce_op=reduce_op,
                reduce_type=(reduce_ty.pretty() if reduce_ty is not None else None),
                type_map=type_map,
                strict_f64=strict_f64,
            )
        except GpuCodegenError as gerr:
            raise ZcError.single(
                code=gerr.code,
                message=gerr.message,
                span=gerr.span or getattr(node, "span", None),
                kind="gpu_codegen_error",
            )
        if self._gpu_bundles_sink is not None:
            self._gpu_bundles_sink.append(bundle)
        var_prefix = f"zc_gpu_src_{kernel_name}"
        self._par_loop_defs.append(emit_c11_embedded_kernels(bundle, var_prefix=var_prefix))
        return [f"{var_prefix}_{d}" for d in GPU_DIALECTS]

    def _emit_gpu_par_for_stmt(self, stmt: ParForStmt) -> None:
        """Wall 2: Emit GPU kernel bundle + host dispatch to `zc_gpu_dispatch_auto`."""
        self._par_id += 1
        pid = self._par_id
        idx_ty = self.tc.type_of(stmt.start)
        if not is_int_type(idx_ty):
            idx_ty = I64_TY
        idx_c_ty = self._c_val_type(idx_ty)

        lo_val = self._emit_expr(stmt.start)
        hi_val = self._emit_expr(stmt.end)
        lo_tmp = self._fresh_tmp("gpu_lo")
        hi_tmp = self._fresh_tmp("gpu_hi")
        self._emit_line(f"int64_t {lo_tmp} = (int64_t)({lo_val});")
        if stmt.inclusive:
            self._emit_line(f"int64_t {hi_tmp} = (int64_t)({hi_val}) + INT64_C(1);")
        else:
            self._emit_line(f"int64_t {hi_tmp} = (int64_t)({hi_val});")
        gidx_c = f"(uint32_t)({self._emit_expr(stmt.gpu_index)})" if stmt.gpu_index is not None else "0u"
        meta = self.tc.gpu_loops.get(id(stmt))
        halo_c = f"INT64_C({meta.halo})" if meta is not None else "INT64_C(0)"

        include_env = (self._cur_fn is not None and self._cur_fn.name in self._fns_needing_env)
        free_names = sorted(self._collect_free_vars(stmt.body, {stmt.var}))
        captures, ctx_fields = self._build_par_loop_captures(free_names, include_env=include_env)
        if not ctx_fields:
            ctx_fields.append("    uint8_t _unused;")

        kernel_name = f"zc_gpu_for_{pid}"
        embedded_vars = self._emit_gpu_kernel_bundle(stmt, kernel_name)

        ctx_struct_name = f"ZcGpuForCtx_{pid}"
        fn_name = f"zc_gpu_for_host_{pid}"
        self._par_loop_defs.append(
            f"typedef struct {{\n" + "\n".join(ctx_fields) + f"\n}} {ctx_struct_name};"
        )

        saved_state = (
            self._scopes, self._stmts, self._indent, self._cleanup_stack, self._cur_ret_type,
            self._in_parallel_branch, self._parallel_depth, self._hoisted_arrays,
            self._hoisted_soa_fields, self._loop_var_ranges, self._dynamic_hoist_depth,
            self._guard_state, self._mutated_c_names_stack, self._loop_frames,
            self._block_frames, self._last_line_directive, self._c_names_in_fn,
        )
        self._scopes = [{}]
        self._stmts = []
        self._indent = 1
        self._cleanup_stack = [[]]
        self._cur_ret_type = UNIT_TY
        self._in_parallel_branch = True
        self._parallel_depth = saved_state[6] + 1
        self._hoisted_arrays = {}
        self._hoisted_soa_fields = {}
        self._loop_var_ranges = {}
        self._dynamic_hoist_depth = 0
        self._guard_state = _GuardState()
        self._mutated_c_names_stack = []
        self._loop_frames = []
        self._block_frames = []
        self._last_line_directive = None
        self._c_names_in_fn = set()

        self._emit_line("(void)zc_dev_id;")
        for ev in embedded_vars:
            self._emit_line(f"(void){ev};")
        self._emit_line(f"{ctx_struct_name} *zc_ctx = ({ctx_struct_name} *)zc_uctx;")
        self._emit_line("(void)zc_ctx;")
        self._unpack_par_loop_captures(captures, include_env=include_env)
        iv_c = self._fresh_c_var(stmt.var)
        self._emit_line("for (int64_t zc_gi = zc_lo; zc_gi < zc_hi; zc_gi++) {")
        self._indent += 1
        self._emit_line(f"{idx_c_ty} {iv_c} = ({idx_c_ty})zc_gi;")
        self._push_scope()
        self._bind_var(_VarBinding(zc_name=stmt.var, c_name=iv_c, ty=idx_ty, mult=Mult.MANY, storage=None))
        for sub_st in stmt.body.stmts:
            self._emit_stmt(sub_st)
        self._pop_scope(emit_cleanup=True)
        self._indent -= 1
        self._emit_line("}")

        self._par_loop_defs.append(
            f"static ZC_RT_UNUSED void {fn_name}(int64_t zc_lo, int64_t zc_hi, uint32_t zc_dev_id, void *zc_uctx) {{\n"
            + "\n".join(self._stmts)
            + "\n}"
        )
        (
            self._scopes, self._stmts, self._indent, self._cleanup_stack, self._cur_ret_type,
            self._in_parallel_branch, self._parallel_depth, self._hoisted_arrays,
            self._hoisted_soa_fields, self._loop_var_ranges, self._dynamic_hoist_depth,
            self._guard_state, self._mutated_c_names_stack, self._loop_frames,
            self._block_frames, self._last_line_directive, self._c_names_in_fn,
        ) = saved_state

        ctx_var = self._fresh_tmp("gpu_ctx")
        space_enum = self._gpu_exec_space_enum_c(stmt.exec_space)
        self._emit_line(f"{ctx_struct_name} {ctx_var}; memset(&{ctx_var}, 0, sizeof({ctx_var}));")
        self._populate_par_loop_ctx(ctx_var, captures, include_env=include_env)
        self._emit_line(
            f"zc_rt_assert(zc_gpu_dispatch_auto({space_enum}, {gidx_c}, {lo_tmp}, {hi_tmp}, {halo_c}, {fn_name}, &{ctx_var}) == 0, \"gpu dispatch\");"
        )

    def _emit_gpu_par_reduce_expr(self, expr: ParReduceExpr, res_ty: Type) -> str:
        """Wall 2: Emit GPU reduction kernel bundle + bit-exact host dispatch via `zc_gpu_reduce_*_auto`."""
        self._par_id += 1
        pid = self._par_id
        idx_ty = self.tc.type_of(expr.start)
        if not is_int_type(idx_ty):
            idx_ty = I64_TY
        idx_c_ty = self._c_val_type(idx_ty)

        lo_val = self._emit_expr(expr.start)
        hi_val = self._emit_expr(expr.end)
        lo_tmp = self._fresh_tmp("gred_lo")
        hi_tmp = self._fresh_tmp("gred_hi")
        self._emit_line(f"int64_t {lo_tmp} = (int64_t)({lo_val});")
        if expr.inclusive:
            self._emit_line(f"int64_t {hi_tmp} = (int64_t)({hi_val}) + INT64_C(1);")
        else:
            self._emit_line(f"int64_t {hi_tmp} = (int64_t)({hi_val});")
        gidx_c = f"(uint32_t)({self._emit_expr(expr.gpu_index)})" if expr.gpu_index is not None else "0u"

        include_env = (self._cur_fn is not None and self._cur_fn.name in self._fns_needing_env)
        free_names = sorted(self._collect_free_vars(expr.body, {expr.var}))
        captures, ctx_fields = self._build_par_loop_captures(free_names, include_env=include_env)
        if not ctx_fields:
            ctx_fields.append("    uint8_t _unused;")

        kernel_name = f"zc_gpu_red_{pid}"
        embedded_vars = self._emit_gpu_kernel_bundle(
            expr, kernel_name, reduce_op=expr.op, reduce_ty=res_ty
        )

        ctx_struct_name = f"ZcGpuRedCtx_{pid}"
        fn_name = f"zc_gpu_red_eval_{pid}"
        self._par_loop_defs.append(
            f"typedef struct {{\n" + "\n".join(ctx_fields) + f"\n}} {ctx_struct_name};"
        )

        if res_ty == F32_TY:
            eval_ret_c = "float"
            red_fn = "zc_gpu_reduce_f32_auto"
        elif res_ty == F64_TY:
            eval_ret_c = "double"
            red_fn = "zc_gpu_reduce_f64_auto"
        else:
            eval_ret_c = "int64_t"
            red_fn = "zc_gpu_reduce_i64_auto"

        op_enum = {
            "+": "ZC_GPU_RED_ADD",
            "*": "ZC_GPU_RED_MUL",
            "^": "ZC_GPU_RED_XOR",
            "min": "ZC_GPU_RED_MIN",
            "max": "ZC_GPU_RED_MAX",
        }[expr.op]

        saved_state = (
            self._scopes, self._stmts, self._indent, self._cleanup_stack, self._cur_ret_type,
            self._in_parallel_branch, self._parallel_depth, self._hoisted_arrays,
            self._hoisted_soa_fields, self._loop_var_ranges, self._dynamic_hoist_depth,
            self._guard_state, self._mutated_c_names_stack, self._loop_frames,
            self._block_frames, self._last_line_directive, self._c_names_in_fn,
        )
        self._scopes = [{}]
        self._stmts = []
        self._indent = 1
        self._cleanup_stack = [[]]
        self._cur_ret_type = res_ty
        self._in_parallel_branch = True
        self._parallel_depth = saved_state[6] + 1
        self._hoisted_arrays = {}
        self._hoisted_soa_fields = {}
        self._loop_var_ranges = {}
        self._dynamic_hoist_depth = 0
        self._guard_state = _GuardState()
        self._mutated_c_names_stack = []
        self._loop_frames = []
        self._block_frames = []
        self._last_line_directive = None
        self._c_names_in_fn = set()

        for ev in embedded_vars:
            self._emit_line(f"(void){ev};")
        self._emit_line(f"{ctx_struct_name} *zc_ctx = ({ctx_struct_name} *)zc_uctx;")
        self._emit_line("(void)zc_ctx;")
        self._unpack_par_loop_captures(captures, include_env=include_env)
        iv_c = self._fresh_c_var(expr.var)
        self._emit_line(f"{idx_c_ty} {iv_c} = ({idx_c_ty})zc_idx;")
        self._push_scope()
        self._bind_var(_VarBinding(zc_name=expr.var, c_name=iv_c, ty=idx_ty, mult=Mult.MANY, storage=None))
        ev_val = self._emit_block_expr(expr.body, expect_unit=False)
        self._pop_scope(emit_cleanup=True)
        self._emit_line(f"return ({eval_ret_c})({ev_val});")

        self._par_loop_defs.append(
            f"static ZC_RT_UNUSED {eval_ret_c} {fn_name}(int64_t zc_idx, void *zc_uctx) {{\n"
            + "\n".join(self._stmts)
            + "\n}"
        )
        (
            self._scopes, self._stmts, self._indent, self._cleanup_stack, self._cur_ret_type,
            self._in_parallel_branch, self._parallel_depth, self._hoisted_arrays,
            self._hoisted_soa_fields, self._loop_var_ranges, self._dynamic_hoist_depth,
            self._guard_state, self._mutated_c_names_stack, self._loop_frames,
            self._block_frames, self._last_line_directive, self._c_names_in_fn,
        ) = saved_state

        ctx_var = self._fresh_tmp("gred_ctx")
        res_var = self._fresh_tmp("gred_res")
        c_res_ty = self._c_val_type(res_ty)
        space_enum = self._gpu_exec_space_enum_c(expr.exec_space)
        self._emit_line(f"{ctx_struct_name} {ctx_var}; memset(&{ctx_var}, 0, sizeof({ctx_var}));")
        self._populate_par_loop_ctx(ctx_var, captures, include_env=include_env)
        self._emit_line(
            f"{c_res_ty} {res_var} = ({c_res_ty}){red_fn}({space_enum}, {gidx_c}, {lo_tmp}, {hi_tmp}, {op_enum}, {fn_name}, &{ctx_var});"
        )
        return res_var

    # ------------------------------------------------------------------
    # ZC 2.0 Relational State-Space, DBSP Views & Parallel Phase Waves
    # ------------------------------------------------------------------

    @staticmethod
    def _zc20_align_up(val: int, align: int) -> int:
        if align <= 1:
            return val
        return (val + (align - 1)) & ~(align - 1)

    def _init_zc20_table_layouts(self) -> None:
        for tname, tinfo in self.tc.tables.items():
            unified: List[Tuple[str, Type, int, int]] = []
            key_to_cid: Dict[Tuple[str, Type], int] = {}
            for st in tinfo.states:
                for col in st.columns:
                    k = (col.name, col.ty)
                    if k not in key_to_cid:
                        esz = max(1, c_size_estimate(col.ty, self.tc.enums, self.tc.structs))
                        eal = max(1, c_align_of(col.ty, self.tc.enums, self.tc.structs))
                        key_to_cid[k] = len(unified)
                        unified.append((col.name, col.ty, esz, eal))
                    self._table_col_ids[(tname, st.name, col.name)] = key_to_cid[k]
            if not unified:
                unified.append(("_dummy", U8_TY, 1, 1))
            self._table_unified_cols[tname] = unified

            max_rows = tinfo.capacity
            num_states = len(tinfo.states)
            dwords = (max_rows + 63) // 64
            # Exact mirror of zc_table_required_bytes + 256B headroom
            off = 0
            off = self._zc20_align_up(off, 8) + max_rows * 16  # ZcSlotMeta (12B -> 16B conservative)
            off = self._zc20_align_up(off, 4) + max_rows * 4   # free_stack
            for _ in range(num_states):
                off = self._zc20_align_up(off, 4) + max_rows * 4  # dense_to_slot
                for _, _, esz, eal in unified:
                    al = max(8, eal)
                    off = self._zc20_align_up(off, al) + max_rows * esz
                for _ in unified:
                    off = self._zc20_align_up(off, 8) + dwords * 8
            off = self._zc20_align_up(off, 8) + 256
            self._table_arena_bytes[tname] = off

            max_cells = max(64, max_rows * num_states * len(unified))
            self._table_patch_max_cells[tname] = max_cells
            poff = 0
            poff = self._zc20_align_up(poff, 8) + max_rows * 24  # ZcTableSlotDelta (<=20B)
            poff = self._zc20_align_up(poff, 4) + max_rows * 8   # free_deltas
            poff = self._zc20_align_up(poff, 4) + num_states * max_rows * 8
            poff = self._zc20_align_up(poff, 8) + max_cells * 80  # ZcTableCellDelta (72B)
            poff = self._zc20_align_up(poff, 8) + 256
            self._table_patch_bytes[tname] = poff

    def _emit_dbsp_row_expr_c(
        self,
        expr: Expr,
        tname: str,
        sname: str,
        alias: Optional[str],
        tbl_c: str,
        st_id: int,
        di_c: str,
    ) -> str:
        """Render a DBSP `where`/`group_by`/`agg` expression reading columns from `(tbl_c, st_id, di_c)`."""
        tinfo = self.tc.tables[tname]
        sinfo = tinfo.state_map[sname]
        tm = _mangle_ident(tname)

        def _rec(e: Expr) -> str:
            if isinstance(e, LitExpr):
                if e.kind == "bool":
                    return "true" if e.value else "false"
                if e.kind == "int":
                    return f"INT64_C({e.value})"
                if e.kind == "float":
                    return f"{e.value}"
                return "0"
            if isinstance(e, IdentExpr):
                if e.name in sinfo.col_map:
                    cid = self._table_col_ids[(tname, sname, e.name)]
                    return f"zc_tbl_{tm}_get_col_{cid}({tbl_c}, {st_id}u, {di_c})"
                if e.name in self.tc.consts and self.tc.consts[e.name].const_int is not None:
                    return f"INT64_C({self.tc.consts[e.name].const_int})"
                return "0"
            if isinstance(e, FieldExpr):
                if isinstance(e.target, IdentExpr) and (
                    alias is not None and e.target.name == alias or e.target.name == tname
                ):
                    cid = self._table_col_ids[(tname, sname, e.field)]
                    return f"zc_tbl_{tm}_get_col_{cid}({tbl_c}, {st_id}u, {di_c})"
                return "0"
            if isinstance(e, UnaryExpr):
                sub = _rec(e.operand)
                if e.op == "!":
                    return f"(!({sub}))"
                return f"({e.op}({sub}))"
            if isinstance(e, BinExpr):
                l = _rec(e.left)
                r = _rec(e.right)
                op_map = {"and": "&&", "or": "||"}
                cop = op_map.get(e.op, e.op)
                return f"(({l}) {cop} ({r}))"
            if isinstance(e, ChainedCmpExpr):
                parts: List[str] = []
                vals = [_rec(opd) for opd in e.operands]
                for i, op in enumerate(e.ops):
                    parts.append(f"(({vals[i]}) {op} ({vals[i + 1]}))")
                return "(" + " && ".join(parts) + ")"
            if isinstance(e, CastExpr):
                cty = self._c_val_type(self.tc.type_of(e))
                return f"(({cty})({_rec(e.expr)}))"
            if isinstance(e, TernaryExpr):
                return f"(({_rec(e.cond)}) ? ({_rec(e.then_expr)}) : ({_rec(e.else_expr)}))"
            return "0"

        return _rec(expr)

    def _emit_zc20_definitions(self) -> None:
        defs = self._zc20_defs
        if self.uses_zc20_tables:
            defs.append("typedef struct ZcRowView {")
            defs.append("    ZcStateTable *tbl;")
            defs.append("    uint32_t state;")
            defs.append("    uint32_t dense_idx;")
            defs.append("} ZcRowView;")
            defs.append("")

        subs_map: Dict[Tuple[str, str], Tuple[str, ...]] = (
            self._dbsp_report.subscribers if self._dbsp_report is not None else {}
        )

        # Forward declarations of table notify helpers so views & tables can reference each other cleanly
        for tname, tinfo in self.tc.tables.items():
            tm = _mangle_ident(tname)
            defs.append(f"static ZcStateTable zc_tbl_{tm};")
            defs.append(
                f"static _Alignas(8) uint8_t zc_tbl_{tm}_arena[{self._table_arena_bytes[tname]}u];"
            )
            defs.append(f"static ZC_MAYBE_UNUSED ZcTableSnapshot zc_tbl_{tm}_snaps[8];")
            defs.append(
                f"static ZC_MAYBE_UNUSED _Alignas(8) uint8_t zc_tbl_{tm}_snap_bufs[8][{self._table_arena_bytes[tname]}u];"
            )
            defs.append(f"static ZC_MAYBE_UNUSED uint32_t zc_tbl_{tm}_snap_next = 0u;")
            defs.append(f"static ZC_MAYBE_UNUSED ZcTablePatch zc_tbl_{tm}_patches[8];")
            defs.append(
                f"static ZC_MAYBE_UNUSED _Alignas(8) uint8_t zc_tbl_{tm}_patch_bufs[8][{self._table_patch_bytes[tname]}u];"
            )
            defs.append(f"static ZC_MAYBE_UNUSED uint32_t zc_tbl_{tm}_patch_next = 0u;")
            defs.append(f"static ZC_MAYBE_UNUSED ZcStateTable zc_tbl_{tm}_forks[4];")
            defs.append(
                f"static ZC_MAYBE_UNUSED _Alignas(8) uint8_t zc_tbl_{tm}_fork_bufs[4][{self._table_arena_bytes[tname]}u];"
            )
            defs.append(f"static ZC_MAYBE_UNUSED uint32_t zc_tbl_{tm}_fork_next = 0u;")
            defs.append(f"static bool zc_tbl_{tm}_ready = false;")
            defs.append("")

            # Typed strict-aliasing-safe column accessors (via public zc_table_{get,set}_dense_col API)
            unified = self._table_unified_cols[tname]
            for cid, (_cname, cty, _esz, _eal) in enumerate(unified):
                c_ty = self._c_val_type(cty)
                defs.append(
                    f"static inline ZC_MAYBE_UNUSED {c_ty} zc_tbl_{tm}_get_col_{cid}(const ZcStateTable *tbl, uint32_t st, uint32_t di) {{"
                )
                defs.append(f"    {c_ty} v;")
                defs.append("    memset(&v, 0, sizeof(v));")
                defs.append(
                    f"    (void)zc_table_get_dense_col(tbl, st, {cid}u, di, &v);"
                )
                defs.append("    return v;")
                defs.append("}")
                defs.append(
                    f"static inline ZC_MAYBE_UNUSED void zc_tbl_{tm}_set_col_{cid}(ZcStateTable *tbl, uint32_t st, uint32_t di, {c_ty} v) {{"
                )
                defs.append(
                    f"    (void)zc_table_set_dense_col(tbl, st, {cid}u, di, &v);"
                )
                defs.append("}")
            defs.append("")

            # Table init helper
            defs.append(f"static ZC_MAYBE_UNUSED void zc_tbl_{tm}_init_instance(ZcStateTable *dst, uint8_t *buf, size_t buf_sz) {{")
            defs.append(f"    ZcColDesc cols[{len(unified)}u];")
            for cid, (_cname, cty, _esz, _eal) in enumerate(unified):
                c_ty = self._c_val_type(cty)
                defs.append(f"    cols[{cid}u].elem_size = (uint32_t)sizeof({c_ty});")
                defs.append(f"    cols[{cid}u].elem_align = (uint32_t)_Alignof({c_ty});")
            defs.append(
                f"    zc_rt_assert(zc_table_init(dst, {tinfo.capacity}u, {len(tinfo.states)}u, {len(unified)}u, cols, buf, buf_sz) == ZC_TABLE_OK, \"table init\");"
            )
            defs.append("}")
            defs.append(f"static ZC_MAYBE_UNUSED void zc_tbl_{tm}_init(void) {{")
            defs.append(f"    if (zc_tbl_{tm}_ready) {{ return; }}")
            defs.append(f"    zc_tbl_{tm}_init_instance(&zc_tbl_{tm}, zc_tbl_{tm}_arena, sizeof(zc_tbl_{tm}_arena));")
            defs.append(f"    zc_tbl_{tm}_ready = true;")
            defs.append("}")

            # Snapshot / Restore / Diff / ApplyPatch / Fork helpers
            defs.append(f"static ZC_MAYBE_UNUSED ZcTableSnapshot *zc_tbl_{tm}_snapshot(ZcStateTable *tbl) {{")
            defs.append(f"    uint32_t idx = zc_tbl_{tm}_snap_next++ & 7u;")
            defs.append(
                f"    zc_rt_assert(zc_table_snapshot_and_clear_dirty(tbl, &zc_tbl_{tm}_snaps[idx], zc_tbl_{tm}_snap_bufs[idx], sizeof(zc_tbl_{tm}_snap_bufs[idx])) == ZC_TABLE_OK, \"table snapshot\");"
            )
            defs.append(f"    return &zc_tbl_{tm}_snaps[idx];")
            defs.append("}")
            defs.append(f"static ZC_MAYBE_UNUSED void zc_tbl_{tm}_restore(ZcStateTable *tbl, const ZcTableSnapshot *snap) {{")
            defs.append("    zc_rt_assert(zc_table_restore(tbl, snap) == ZC_TABLE_OK, \"table restore\");")
            defs.append("}")
            defs.append(f"static ZC_MAYBE_UNUSED ZcTablePatch *zc_tbl_{tm}_diff(const ZcStateTable *tbl, const ZcTableSnapshot *base) {{")
            defs.append(f"    uint32_t idx = zc_tbl_{tm}_patch_next++ & 7u;")
            defs.append(
                f"    zc_rt_assert(zc_table_patch_init(&zc_tbl_{tm}_patches[idx], {tinfo.capacity}u, {len(tinfo.states)}u, {self._table_patch_max_cells[tname]}u, zc_tbl_{tm}_patch_bufs[idx], sizeof(zc_tbl_{tm}_patch_bufs[idx])) == ZC_TABLE_OK, \"patch init\");"
            )
            defs.append(
                f"    zc_rt_assert(zc_table_diff(base, tbl, &zc_tbl_{tm}_patches[idx]) == ZC_TABLE_OK, \"table diff\");"
            )
            defs.append(f"    return &zc_tbl_{tm}_patches[idx];")
            defs.append("}")
            defs.append(f"static ZC_MAYBE_UNUSED void zc_tbl_{tm}_apply_patch(ZcStateTable *tbl, const ZcTablePatch *patch) {{")
            defs.append("    zc_rt_assert(zc_table_apply_patch(tbl, patch) == ZC_TABLE_OK, \"apply patch\");")
            defs.append("}")
            defs.append(f"static ZC_MAYBE_UNUSED ZcStateTable *zc_tbl_{tm}_fork(const ZcStateTable *src) {{")
            defs.append(f"    uint32_t idx = zc_tbl_{tm}_fork_next++ & 3u;")
            defs.append(
                f"    zc_tbl_{tm}_init_instance(&zc_tbl_{tm}_forks[idx], zc_tbl_{tm}_fork_bufs[idx], sizeof(zc_tbl_{tm}_fork_bufs[idx]));"
            )
            defs.append(f"    zc_rt_assert(zc_table_fork(src, &zc_tbl_{tm}_forks[idx]) == ZC_TABLE_OK, \"table fork\");")
            defs.append(f"    return &zc_tbl_{tm}_forks[idx];")
            defs.append("}")
            defs.append("")

        # Emit DBSP incremental views
        if self._dbsp_report is not None:
            for vp in self._dbsp_report.views:
                self._emit_dbsp_view_c(vp, defs)

        # Emit table state notify dispatchers (wiring every mutation to subscribed views!)
        for tname, tinfo in self.tc.tables.items():
            tm = _mangle_ident(tname)
            for st in tinfo.states:
                sm = _mangle_ident(st.name)
                sub_views = subs_map.get((tname, st.name), ())
                defs.append(
                    f"static ZC_MAYBE_UNUSED void zc_tbl_{tm}_notify_{sm}(const ZcStateTable *tbl, uint32_t di, uint32_t slot, int32_t weight) {{"
                )
                if not sub_views:
                    defs.append("    (void)tbl; (void)di; (void)slot; (void)weight;")
                else:
                    defs.append(f"    if (tbl != &zc_tbl_{tm}) {{ return; }}")
                    for vname in sub_views:
                        vm = _mangle_ident(vname)
                        defs.append(f"    zc_view_{vm}_on_{tm}_{sm}(tbl, di, slot, weight);")
                defs.append("}")
            # Generic state-dispatched notify for `delete(h)`
            defs.append(
                f"static ZC_MAYBE_UNUSED void zc_tbl_{tm}_notify_any(const ZcStateTable *tbl, uint32_t st, uint32_t di, uint32_t slot, int32_t weight) {{"
            )
            defs.append("    switch (st) {")
            for st in tinfo.states:
                sm = _mangle_ident(st.name)
                defs.append(f"    case {st.state_id}u: zc_tbl_{tm}_notify_{sm}(tbl, di, slot, weight); break;")
            defs.append("    default: break;")
            defs.append("    }")
            defs.append("}")
            defs.append("")

        # Emit `zc_zc20_init_all()`
        defs.append("static ZC_MAYBE_UNUSED void zc_zc20_init_all(void) {")
        for tname in self.tc.tables:
            defs.append(f"    zc_tbl_{_mangle_ident(tname)}_init();")
        if self._dbsp_report is not None:
            for vp in self._dbsp_report.views:
                defs.append(f"    zc_view_{_mangle_ident(vp.view_name)}_init();")
        defs.append("}")
        defs.append("")

        # Emit all `phase` C11 functions
        for item in self.prog.items:
            if isinstance(item, PhaseDef) and item.name in self.tc.phases:
                self._emit_phase_def_c(item)

    def _emit_dbsp_view_c(self, vp: Any, defs: List[str]) -> None:
        vm = _mangle_ident(vp.view_name)
        vinfo = vp.info
        vdef = vinfo.ast_node
        src_t = self.tc.tables[vinfo.source_table]
        src_s = src_t.state_map[vinfo.source_state]
        cap = max(64, _next_pow2(src_t.capacity * 2))
        pend_cap = max(256, src_t.capacity * 8)

        if vp.algebraic_class == "linear":
            defs.append(f"/* DBSP Linear View `{vp.view_name}`: {vp.formula} */")
            defs.append(f"static ZcDbspGroupSum zc_view_{vm}_gs;")
            defs.append(f"static ZcDbspGroupAggEntry zc_view_{vm}_entries[{cap}u];")
            defs.append(f"static ZcDbspGroupDelta zc_view_{vm}_pending[{pend_cap}u];")
            defs.append(f"static uint32_t zc_view_{vm}_pending_len = 0u;")
            defs.append(f"static uint32_t zc_view_{vm}_last_delta = 0u;")
            defs.append(f"static ZC_MAYBE_UNUSED void zc_view_{vm}_init(void) {{")
            defs.append(f"    zc_rt_assert(zc_dbsp_group_sum_init(&zc_view_{vm}_gs, zc_view_{vm}_entries, {cap}u) == ZC_DBSP_OK, \"dbsp gs init\");")
            defs.append(f"    zc_view_{vm}_pending_len = 0u;")
            defs.append(f"    zc_view_{vm}_last_delta = 0u;")
            defs.append("}")
            tm = _mangle_ident(vinfo.source_table)
            sm = _mangle_ident(vinfo.source_state)
            defs.append(
                f"static ZC_MAYBE_UNUSED void zc_view_{vm}_on_{tm}_{sm}(const ZcStateTable *tbl, uint32_t di, uint32_t slot, int32_t weight) {{"
            )
            defs.append("    (void)slot;")
            if vdef.where_expr is not None:
                cond_c = self._emit_dbsp_row_expr_c(
                    vdef.where_expr, vinfo.source_table, vinfo.source_state, vinfo.source_alias, "tbl", src_s.state_id, "di"
                )
                defs.append(f"    if (!({cond_c})) {{ return; }}")
            if vdef.group_by_expr is not None:
                gk_c = self._emit_dbsp_row_expr_c(
                    vdef.group_by_expr, vinfo.source_table, vinfo.source_state, vinfo.source_alias, "tbl", src_s.state_id, "di"
                )
            else:
                gk_c = "INT64_C(0)"
            if vinfo.agg_op == "sum" and vdef.agg_expr is not None:
                val_c = self._emit_dbsp_row_expr_c(
                    vdef.agg_expr, vinfo.source_table, vinfo.source_state, vinfo.source_alias, "tbl", src_s.state_id, "di"
                )
            else:
                val_c = "INT64_C(1)"
            defs.append(f"    zc_rt_assert(zc_view_{vm}_pending_len < {pend_cap}u, \"dbsp pending overflow\");")
            defs.append(f"    ZcDbspGroupDelta *d = &zc_view_{vm}_pending[zc_view_{vm}_pending_len++];")
            defs.append(f"    d->group_key = (uint64_t)(int64_t)({gk_c});")
            defs.append(f"    d->value = (int64_t)({val_c});")
            defs.append("    d->weight = weight;")
            defs.append("    d->pad = 0u;")
            defs.append("}")
            defs.append(f"static ZC_MAYBE_UNUSED void zc_view_{vm}_sync(void) {{")
            defs.append(f"    uint32_t n = zc_view_{vm}_pending_len;")
            defs.append(f"    zc_rt_assert(zc_dbsp_group_sum_step(&zc_view_{vm}_gs, zc_view_{vm}_pending, n) == ZC_DBSP_OK, \"dbsp gs step\");")
            defs.append(f"    zc_view_{vm}_last_delta = n;")
            defs.append(f"    zc_view_{vm}_pending_len = 0u;")
            defs.append("}")
            defs.append(f"static ZC_MAYBE_UNUSED int64_t zc_view_{vm}_get(int64_t key) {{")
            if vinfo.agg_op == "sum":
                defs.append(f"    return zc_dbsp_group_sum_get_sum(&zc_view_{vm}_gs, (uint64_t)key);")
            else:
                defs.append(f"    return zc_dbsp_group_sum_get_count(&zc_view_{vm}_gs, (uint64_t)key);")
            defs.append("}")
            defs.append(f"static ZC_MAYBE_UNUSED int64_t zc_view_{vm}_count(void) {{")
            if vdef.group_by_expr is None:
                defs.append(f"    return zc_dbsp_group_sum_get_count(&zc_view_{vm}_gs, UINT64_C(0));")
            else:
                defs.append(f"    return (int64_t)zc_dbsp_group_sum_active_groups(&zc_view_{vm}_gs);")
            defs.append("}")
            defs.append(f"static ZC_MAYBE_UNUSED int64_t zc_view_{vm}_delta_count(void) {{")
            defs.append(f"    return (int64_t)zc_view_{vm}_last_delta;")
            defs.append("}")
            defs.append("")
            return

        if vp.algebraic_class == "non_invertible_heap":
            mm_cap = max(64, _next_pow2(src_t.capacity))
            mm_bytes = mm_cap * 40 + mm_cap * 2 * 24 + mm_cap * 8 + 256
            defs.append(f"/* DBSP Non-Invertible Heap View `{vp.view_name}`: {vp.formula} */")
            defs.append(f"static ZcDbspMinMax zc_view_{vm}_mm;")
            defs.append(f"static _Alignas(8) uint8_t zc_view_{vm}_mm_buf[{mm_bytes}u];")
            defs.append(f"static ZcDbspGroupDelta zc_view_{vm}_pending[{pend_cap}u];")
            defs.append(f"static uint32_t zc_view_{vm}_pending_len = 0u;")
            defs.append(f"static uint32_t zc_view_{vm}_last_delta = 0u;")
            defs.append(f"static ZC_MAYBE_UNUSED void zc_view_{vm}_init(void) {{")
            defs.append(f"    zc_rt_assert(zc_dbsp_minmax_init(&zc_view_{vm}_mm, {mm_cap}u, zc_view_{vm}_mm_buf, sizeof(zc_view_{vm}_mm_buf)) == ZC_DBSP_OK, \"dbsp minmax init\");")
            defs.append(f"    zc_view_{vm}_pending_len = 0u;")
            defs.append(f"    zc_view_{vm}_last_delta = 0u;")
            defs.append("}")
            tm = _mangle_ident(vinfo.source_table)
            sm = _mangle_ident(vinfo.source_state)
            defs.append(
                f"static ZC_MAYBE_UNUSED void zc_view_{vm}_on_{tm}_{sm}(const ZcStateTable *tbl, uint32_t di, uint32_t slot, int32_t weight) {{"
            )
            if vdef.where_expr is not None:
                cond_c = self._emit_dbsp_row_expr_c(
                    vdef.where_expr, vinfo.source_table, vinfo.source_state, vinfo.source_alias, "tbl", src_s.state_id, "di"
                )
                defs.append(f"    if (!({cond_c})) {{ return; }}")
            assert vdef.agg_expr is not None
            val_c = self._emit_dbsp_row_expr_c(
                vdef.agg_expr, vinfo.source_table, vinfo.source_state, vinfo.source_alias, "tbl", src_s.state_id, "di"
            )
            defs.append(f"    zc_rt_assert(zc_view_{vm}_pending_len < {pend_cap}u, \"dbsp pending overflow\");")
            defs.append(f"    ZcDbspGroupDelta *d = &zc_view_{vm}_pending[zc_view_{vm}_pending_len++];")
            defs.append("    d->group_key = (uint64_t)slot;")
            defs.append(f"    d->value = (int64_t)({val_c});")
            defs.append("    d->weight = weight;")
            defs.append("    d->pad = 0u;")
            defs.append("}")
            defs.append(f"static ZC_MAYBE_UNUSED void zc_view_{vm}_sync(void) {{")
            defs.append(f"    uint32_t n = zc_view_{vm}_pending_len;")
            defs.append("    for (uint32_t i = 0u; i < n; ++i) {")
            defs.append(f"        ZcDbspGroupDelta *d = &zc_view_{vm}_pending[i];")
            defs.append(f"        (void)zc_dbsp_minmax_apply_delta(&zc_view_{vm}_mm, d->group_key, d->value, d->weight);")
            defs.append("    }")
            defs.append(f"    zc_view_{vm}_last_delta = n;")
            defs.append(f"    zc_view_{vm}_pending_len = 0u;")
            defs.append("}")
            defs.append(f"static ZC_MAYBE_UNUSED int64_t zc_view_{vm}_min(void) {{")
            defs.append("    int64_t v = INT64_C(0);")
            defs.append(f"    (void)zc_dbsp_minmax_get_min(&zc_view_{vm}_mm, &v, NULL);")
            defs.append("    return v;")
            defs.append("}")
            defs.append(f"static ZC_MAYBE_UNUSED int64_t zc_view_{vm}_max(void) {{")
            defs.append("    int64_t v = INT64_C(0);")
            defs.append(f"    (void)zc_dbsp_minmax_get_max(&zc_view_{vm}_mm, &v, NULL);")
            defs.append("    return v;")
            defs.append("}")
            defs.append(f"static ZC_MAYBE_UNUSED int64_t zc_view_{vm}_get(int64_t key) {{")
            defs.append("    (void)key;")
            if vinfo.agg_op == "min":
                defs.append(f"    return zc_view_{vm}_min();")
            else:
                defs.append(f"    return zc_view_{vm}_max();")
            defs.append("}")
            defs.append(f"static ZC_MAYBE_UNUSED int64_t zc_view_{vm}_count(void) {{")
            defs.append(f"    return (int64_t)zc_dbsp_minmax_count(&zc_view_{vm}_mm);")
            defs.append("}")
            defs.append(f"static ZC_MAYBE_UNUSED int64_t zc_view_{vm}_delta_count(void) {{")
            defs.append(f"    return (int64_t)zc_view_{vm}_last_delta;")
            defs.append("}")
            defs.append("")
            return

        if vp.algebraic_class == "bilinear_leibniz":
            assert vinfo.join_table is not None and vinfo.join_state is not None
            assert vinfo.on_left_col is not None and vinfo.on_right_col is not None
            jt = self.tc.tables[vinfo.join_table]
            js = jt.state_map[vinfo.join_state]
            bcap_a = max(64, _next_pow2(src_t.capacity * 2))
            ncap_a = max(64, src_t.capacity * 2)
            bcap_b = max(64, _next_pow2(jt.capacity * 2))
            ncap_b = max(64, jt.capacity * 2)
            out_cap = max(256, _next_pow2(max(src_t.capacity, jt.capacity) * 4))
            pend_a_cap = max(256, src_t.capacity * 4)
            pend_b_cap = max(256, jt.capacity * 4)
            defs.append(f"/* DBSP Bilinear Leibniz Join View `{vp.view_name}`: {vp.formula} */")
            defs.append(f"static ZcDbspJoinState zc_view_{vm}_js;")
            defs.append(f"static uint32_t zc_view_{vm}_ba[{bcap_a}u];")
            defs.append(f"static ZcDbspJoinNode zc_view_{vm}_na[{ncap_a}u];")
            defs.append(f"static uint32_t zc_view_{vm}_bb[{bcap_b}u];")
            defs.append(f"static ZcDbspJoinNode zc_view_{vm}_nb[{ncap_b}u];")
            defs.append(f"static ZcDbspJoinOut zc_view_{vm}_acc;")
            defs.append(f"static ZcDbspJoinOutEntry zc_view_{vm}_acc_entries[{out_cap}u];")
            defs.append(f"static ZcDbspJoinOut zc_view_{vm}_delta_out;")
            defs.append(f"static ZcDbspJoinOutEntry zc_view_{vm}_delta_entries[{out_cap}u];")
            defs.append(f"static ZcDbspJoinTuple zc_view_{vm}_pend_a[{pend_a_cap}u];")
            defs.append(f"static uint32_t zc_view_{vm}_pend_a_len = 0u;")
            defs.append(f"static ZcDbspJoinTuple zc_view_{vm}_pend_b[{pend_b_cap}u];")
            defs.append(f"static uint32_t zc_view_{vm}_pend_b_len = 0u;")
            defs.append(f"static uint32_t zc_view_{vm}_last_delta = 0u;")
            defs.append(f"static ZC_MAYBE_UNUSED void zc_view_{vm}_init(void) {{")
            defs.append(
                f"    zc_rt_assert(zc_dbsp_join_state_init(&zc_view_{vm}_js, zc_view_{vm}_ba, {bcap_a}u, zc_view_{vm}_na, {ncap_a}u, zc_view_{vm}_bb, {bcap_b}u, zc_view_{vm}_nb, {ncap_b}u) == ZC_DBSP_OK, \"join init\");"
            )
            defs.append(
                f"    zc_rt_assert(zc_dbsp_join_out_init(&zc_view_{vm}_acc, zc_view_{vm}_acc_entries, {out_cap}u) == ZC_DBSP_OK, \"join acc init\");"
            )
            defs.append(
                f"    zc_rt_assert(zc_dbsp_join_out_init(&zc_view_{vm}_delta_out, zc_view_{vm}_delta_entries, {out_cap}u) == ZC_DBSP_OK, \"join delta init\");"
            )
            defs.append(f"    zc_view_{vm}_pend_a_len = 0u;")
            defs.append(f"    zc_view_{vm}_pend_b_len = 0u;")
            defs.append(f"    zc_view_{vm}_last_delta = 0u;")
            defs.append("}")

            tm_a = _mangle_ident(vinfo.source_table)
            sm_a = _mangle_ident(vinfo.source_state)
            cid_a = self._table_col_ids[(vinfo.source_table, vinfo.source_state, vinfo.on_left_col)]
            tm_b = _mangle_ident(vinfo.join_table)
            sm_b = _mangle_ident(vinfo.join_state)
            cid_b = self._table_col_ids[(vinfo.join_table, vinfo.join_state, vinfo.on_right_col)]
            same_src = (vinfo.source_table == vinfo.join_table and vinfo.source_state == vinfo.join_state)

            defs.append(
                f"static ZC_MAYBE_UNUSED void zc_view_{vm}_on_{tm_a}_{sm_a}(const ZcStateTable *tbl, uint32_t di, uint32_t slot, int32_t weight) {{"
            )
            defs.append(
                f"    int64_t jk_a = (int64_t)zc_tbl_{tm_a}_get_col_{cid_a}(tbl, {src_s.state_id}u, di);"
            )
            defs.append(f"    zc_rt_assert(zc_view_{vm}_pend_a_len < {pend_a_cap}u, \"join pend_a overflow\");")
            defs.append(f"    ZcDbspJoinTuple *ta = &zc_view_{vm}_pend_a[zc_view_{vm}_pend_a_len++];")
            defs.append("    ta->join_key = (uint64_t)jk_a; ta->row_id = (uint64_t)slot; ta->weight = weight;")
            if same_src:
                defs.append(
                    f"    int64_t jk_b = (int64_t)zc_tbl_{tm_b}_get_col_{cid_b}(tbl, {js.state_id}u, di);"
                )
                defs.append(f"    zc_rt_assert(zc_view_{vm}_pend_b_len < {pend_b_cap}u, \"join pend_b overflow\");")
                defs.append(f"    ZcDbspJoinTuple *tb = &zc_view_{vm}_pend_b[zc_view_{vm}_pend_b_len++];")
                defs.append("    tb->join_key = (uint64_t)jk_b; tb->row_id = (uint64_t)slot; tb->weight = weight;")
            defs.append("}")
            if not same_src:
                defs.append(
                    f"static ZC_MAYBE_UNUSED void zc_view_{vm}_on_{tm_b}_{sm_b}(const ZcStateTable *tbl, uint32_t di, uint32_t slot, int32_t weight) {{"
                )
                defs.append(
                    f"    int64_t jk_b = (int64_t)zc_tbl_{tm_b}_get_col_{cid_b}(tbl, {js.state_id}u, di);"
                )
                defs.append(f"    zc_rt_assert(zc_view_{vm}_pend_b_len < {pend_b_cap}u, \"join pend_b overflow\");")
                defs.append(f"    ZcDbspJoinTuple *tb = &zc_view_{vm}_pend_b[zc_view_{vm}_pend_b_len++];")
                defs.append("    tb->join_key = (uint64_t)jk_b; tb->row_id = (uint64_t)slot; tb->weight = weight;")
                defs.append("}")

            defs.append(f"static ZC_MAYBE_UNUSED void zc_view_{vm}_sync(void) {{")
            defs.append(f"    uint32_t na = zc_view_{vm}_pend_a_len;")
            defs.append(f"    uint32_t nb = zc_view_{vm}_pend_b_len;")
            defs.append(
                f"    zc_rt_assert(zc_dbsp_join_step(&zc_view_{vm}_js, zc_view_{vm}_pend_a, na, zc_view_{vm}_pend_b, nb, &zc_view_{vm}_delta_out) == ZC_DBSP_OK, \"join step\");"
            )
            defs.append(
                f"    zc_rt_assert(zc_dbsp_join_out_apply(&zc_view_{vm}_acc, &zc_view_{vm}_delta_out) == ZC_DBSP_OK, \"join apply\");"
            )
            defs.append(f"    zc_view_{vm}_last_delta = na + nb;")
            defs.append(f"    zc_view_{vm}_pend_a_len = 0u;")
            defs.append(f"    zc_view_{vm}_pend_b_len = 0u;")
            defs.append("}")
            defs.append(f"static ZC_MAYBE_UNUSED int64_t zc_view_{vm}_count(void) {{")
            defs.append(f"    return (int64_t)zc_dbsp_join_out_nnz(&zc_view_{vm}_acc);")
            defs.append("}")
            defs.append(f"static ZC_MAYBE_UNUSED int64_t zc_view_{vm}_delta_count(void) {{")
            defs.append(f"    return (int64_t)zc_view_{vm}_last_delta;")
            defs.append("}")
            defs.append(f"static ZC_MAYBE_UNUSED int64_t zc_view_{vm}_get(int64_t key) {{")
            defs.append("    int64_t total = INT64_C(0);")
            defs.append(f"    for (uint32_t i = 0u; i < zc_view_{vm}_acc.cap; ++i) {{")
            defs.append(f"        const ZcDbspJoinOutEntry *e = &zc_view_{vm}_acc.entries[i];")
            defs.append("        if (e->state == ZC_ZSET_OCCUPIED && e->join_key == (uint64_t)key) { total += (int64_t)e->weight; }")
            defs.append("    }")
            defs.append("    return total;")
            defs.append("}")
            defs.append(f"static ZC_MAYBE_UNUSED bool zc_view_{vm}_has_pair(int64_t a_id, int64_t b_id) {{")
            defs.append(f"    for (uint32_t i = 0u; i < zc_view_{vm}_acc.cap; ++i) {{")
            defs.append(f"        const ZcDbspJoinOutEntry *e = &zc_view_{vm}_acc.entries[i];")
            defs.append("        if (e->state == ZC_ZSET_OCCUPIED && e->row_a == (uint64_t)a_id && e->row_b == (uint64_t)b_id && e->weight > 0) { return true; }")
            defs.append("    }")
            defs.append("    return false;")
            defs.append("}")
            defs.append("")
            return

        if vp.algebraic_class == "recursive_fixpoint":
            assert vinfo.via_table is not None and vinfo.via_state is not None
            vt = self.tc.tables[vinfo.via_table]
            vs = vt.state_map[vinfo.via_state]
            num_nodes = max(1024, max(src_t.capacity, vt.capacity))
            edge_cap = max(256, vt.capacity * 2)
            # Exact conservative byte budget for ZcDbspReachState
            reach_bytes = edge_cap * 32 + num_nodes * 24 + 512
            zcap = max(64, _next_pow2(num_nodes * 2))
            p_r_cap = max(256, src_t.capacity * 4)
            p_e_cap = max(256, vt.capacity * 4)
            defs.append(f"/* DBSP Recursive Fixpoint View `{vp.view_name}`: {vp.formula} */")
            defs.append(f"typedef struct {{ uint32_t node; int32_t weight; }} ZcViewRootDelta_{vm};")
            defs.append(f"typedef struct {{ uint32_t src; uint32_t dst; int32_t weight; }} ZcViewEdgeDelta_{vm};")
            defs.append(f"static ZcDbspReachState zc_view_{vm}_rs;")
            defs.append(f"static _Alignas(8) uint8_t zc_view_{vm}_rs_buf[{reach_bytes}u];")
            defs.append(f"static int32_t zc_view_{vm}_root_refcnt[{num_nodes}u];")
            defs.append(f"static ZcZSet zc_view_{vm}_delta_z;")
            defs.append(f"static ZcZSetEntry zc_view_{vm}_delta_entries[{zcap}u];")
            defs.append(f"static ZcViewRootDelta_{vm} zc_view_{vm}_pend_roots[{p_r_cap}u];")
            defs.append(f"static uint32_t zc_view_{vm}_pend_roots_len = 0u;")
            defs.append(f"static ZcViewEdgeDelta_{vm} zc_view_{vm}_pend_edges[{p_e_cap}u];")
            defs.append(f"static uint32_t zc_view_{vm}_pend_edges_len = 0u;")
            defs.append(f"static uint32_t zc_view_{vm}_last_delta = 0u;")
            defs.append(f"static ZC_MAYBE_UNUSED void zc_view_{vm}_init(void) {{")
            defs.append(
                f"    zc_rt_assert(zc_dbsp_reach_init(&zc_view_{vm}_rs, {num_nodes}u, {edge_cap}u, zc_view_{vm}_rs_buf, sizeof(zc_view_{vm}_rs_buf)) == ZC_DBSP_OK, \"reach init\");"
            )
            defs.append(
                f"    zc_rt_assert(zc_zset_init(&zc_view_{vm}_delta_z, zc_view_{vm}_delta_entries, {zcap}u) == ZC_DBSP_OK, \"reach zset init\");"
            )
            defs.append(f"    memset(zc_view_{vm}_root_refcnt, 0, sizeof(zc_view_{vm}_root_refcnt));")
            defs.append(f"    zc_view_{vm}_pend_roots_len = 0u;")
            defs.append(f"    zc_view_{vm}_pend_edges_len = 0u;")
            defs.append(f"    zc_view_{vm}_last_delta = 0u;")
            defs.append("}")

            tm_s = _mangle_ident(vinfo.source_table)
            sm_s = _mangle_ident(vinfo.source_state)
            seed_cid = self._table_col_ids[(vinfo.source_table, vinfo.source_state, src_s.columns[0].name)]
            defs.append(
                f"static ZC_MAYBE_UNUSED void zc_view_{vm}_on_{tm_s}_{sm_s}(const ZcStateTable *tbl, uint32_t di, uint32_t slot, int32_t weight) {{"
            )
            defs.append("    (void)slot;")
            defs.append(f"    uint32_t nd = (uint32_t)zc_tbl_{tm_s}_get_col_{seed_cid}(tbl, {src_s.state_id}u, di);")
            defs.append(f"    zc_rt_assert(zc_view_{vm}_pend_roots_len < {p_r_cap}u, \"reach roots overflow\");")
            defs.append(f"    zc_view_{vm}_pend_roots[zc_view_{vm}_pend_roots_len].node = nd;")
            defs.append(f"    zc_view_{vm}_pend_roots[zc_view_{vm}_pend_roots_len].weight = weight;")
            defs.append(f"    zc_view_{vm}_pend_roots_len++;")
            defs.append("}")

            tm_e = _mangle_ident(vinfo.via_table)
            sm_e = _mangle_ident(vinfo.via_state)
            e0_cid = self._table_col_ids[(vinfo.via_table, vinfo.via_state, vs.columns[0].name)]
            e1_cid = self._table_col_ids[(vinfo.via_table, vinfo.via_state, vs.columns[1].name)]
            defs.append(
                f"static ZC_MAYBE_UNUSED void zc_view_{vm}_on_{tm_e}_{sm_e}(const ZcStateTable *tbl, uint32_t di, uint32_t slot, int32_t weight) {{"
            )
            defs.append("    (void)slot;")
            defs.append(f"    uint32_t u = (uint32_t)zc_tbl_{tm_e}_get_col_{e0_cid}(tbl, {vs.state_id}u, di);")
            defs.append(f"    uint32_t v = (uint32_t)zc_tbl_{tm_e}_get_col_{e1_cid}(tbl, {vs.state_id}u, di);")
            defs.append(f"    zc_rt_assert(zc_view_{vm}_pend_edges_len < {p_e_cap}u, \"reach edges overflow\");")
            defs.append(f"    zc_view_{vm}_pend_edges[zc_view_{vm}_pend_edges_len].src = u;")
            defs.append(f"    zc_view_{vm}_pend_edges[zc_view_{vm}_pend_edges_len].dst = v;")
            defs.append(f"    zc_view_{vm}_pend_edges[zc_view_{vm}_pend_edges_len].weight = weight;")
            defs.append(f"    zc_view_{vm}_pend_edges_len++;")
            defs.append("}")

            defs.append(f"static ZC_MAYBE_UNUSED void zc_view_{vm}_sync(void) {{")
            defs.append(f"    zc_zset_clear(&zc_view_{vm}_delta_z);")
            defs.append(f"    for (uint32_t i = 0u; i < zc_view_{vm}_pend_roots_len; ++i) {{")
            defs.append(f"        uint32_t nd = zc_view_{vm}_pend_roots[i].node;")
            defs.append(f"        int32_t w = zc_view_{vm}_pend_roots[i].weight;")
            defs.append(f"        if (nd < {num_nodes}u) {{")
            defs.append(f"            int32_t prev = zc_view_{vm}_root_refcnt[nd];")
            defs.append(f"            int32_t cur = prev + w;")
            defs.append("            if (cur < 0) { cur = 0; }")
            defs.append(f"            zc_view_{vm}_root_refcnt[nd] = cur;")
            defs.append(f"            if (prev == 0 && cur > 0) {{ zc_rt_assert(zc_dbsp_reach_set_root(&zc_view_{vm}_rs, nd, true, &zc_view_{vm}_delta_z) == ZC_DBSP_OK, \"reach root+\"); }}")
            defs.append(f"            else if (prev > 0 && cur == 0) {{ zc_rt_assert(zc_dbsp_reach_set_root(&zc_view_{vm}_rs, nd, false, &zc_view_{vm}_delta_z) == ZC_DBSP_OK, \"reach root-\"); }}")
            defs.append("        }")
            defs.append("    }")
            defs.append(f"    for (uint32_t i = 0u; i < zc_view_{vm}_pend_edges_len; ++i) {{")
            defs.append(f"        uint32_t u = zc_view_{vm}_pend_edges[i].src;")
            defs.append(f"        uint32_t v = zc_view_{vm}_pend_edges[i].dst;")
            defs.append(f"        int32_t w = zc_view_{vm}_pend_edges[i].weight;")
            defs.append(f"        if (w > 0) {{ zc_rt_assert(zc_dbsp_reach_add_edge(&zc_view_{vm}_rs, u, v, &zc_view_{vm}_delta_z) == ZC_DBSP_OK, \"reach edge+\"); }}")
            defs.append(f"        else if (w < 0) {{ (void)zc_dbsp_reach_remove_edge(&zc_view_{vm}_rs, u, v, &zc_view_{vm}_delta_z); }}")
            defs.append("    }")
            defs.append(f"    zc_view_{vm}_last_delta = zc_zset_nnz(&zc_view_{vm}_delta_z);")
            defs.append(f"    zc_view_{vm}_pend_roots_len = 0u;")
            defs.append(f"    zc_view_{vm}_pend_edges_len = 0u;")
            defs.append("}")
            defs.append(f"static ZC_MAYBE_UNUSED bool zc_view_{vm}_contains(int64_t node) {{")
            defs.append(f"    if (node < 0) {{ return false; }}")
            defs.append(f"    return zc_dbsp_reach_is_reachable(&zc_view_{vm}_rs, (uint32_t)node);")
            defs.append("}")
            defs.append(f"static ZC_MAYBE_UNUSED int64_t zc_view_{vm}_get(int64_t node) {{")
            defs.append(f"    return zc_view_{vm}_contains(node) ? INT64_C(1) : INT64_C(0);")
            defs.append("}")
            defs.append(f"static ZC_MAYBE_UNUSED int64_t zc_view_{vm}_count(void) {{")
            defs.append(f"    return (int64_t)zc_dbsp_reach_count(&zc_view_{vm}_rs);")
            defs.append("}")
            defs.append(f"static ZC_MAYBE_UNUSED int64_t zc_view_{vm}_delta_count(void) {{")
            defs.append(f"    return (int64_t)zc_view_{vm}_last_delta;")
            defs.append("}")
            defs.append("")

    def _emit_phase_def_c(self, pdef: PhaseDef) -> None:
        pm = _mangle_ident(pdef.name)
        c_fn_name = f"zc_phase_{pm}"
        self._zc20_phase_protos.append(f"static ZC_MAYBE_UNUSED void {c_fn_name}(void);")

        saved_state = (
            self._cur_fn, self._cur_ret_type, self._scopes, self._stmts, self._indent,
            self._cleanup_stack, self._loop_frames, self._block_frames, self._c_names_in_fn,
            self._hoisted_arrays, self._hoisted_soa_fields, self._loop_var_ranges,
            self._guard_state, self._mutated_c_names_stack, self._last_line_directive,
        )
        self._cur_fn = None
        self._cur_ret_type = UNIT_TY
        self._scopes = [{}]
        self._stmts = []
        self._indent = 1
        self._cleanup_stack = [[]]
        self._loop_frames = []
        self._block_frames = []
        self._c_names_in_fn = set()
        self._hoisted_arrays = {}
        self._hoisted_soa_fields = {}
        self._loop_var_ranges = {}
        self._guard_state = _GuardState()
        self._mutated_c_names_stack = []
        self._last_line_directive = None

        for st in pdef.body.stmts:
            self._emit_stmt(st)
        if pdef.body.tail_expr is not None:
            tv = self._emit_expr(pdef.body.tail_expr)
            if tv != "0u":
                self._emit_line(f"(void)({tv});")
        body_code = "\n".join(self._stmts)

        (
            self._cur_fn, self._cur_ret_type, self._scopes, self._stmts, self._indent,
            self._cleanup_stack, self._loop_frames, self._block_frames, self._c_names_in_fn,
            self._hoisted_arrays, self._hoisted_soa_fields, self._loop_var_ranges,
            self._guard_state, self._mutated_c_names_stack, self._last_line_directive,
        ) = saved_state

        self._zc20_phase_defs.append(
            f"static ZC_MAYBE_UNUSED void {c_fn_name}(void) {{\n{body_code}\n}}"
        )

    def _emit_for_each_stmt(self, stmt: ForEachStmt) -> None:
        fe = self.tc.for_each_info[id(stmt)]
        tinfo = self.tc.tables[fe.table_name]
        sinfo = tinfo.state_map[fe.state_name]
        tbl_expr = self._emit_expr(stmt.iterable)
        tbl_tmp = self._fresh_tmp("tbl")
        cnt_tmp = self._fresh_tmp("cnt")
        di_tmp = self._fresh_tmp("di")
        row_c = self._fresh_c_var(stmt.var)
        self._emit_line(f"ZcStateTable *{tbl_tmp} = {tbl_expr};")
        self._emit_line(f"uint32_t {cnt_tmp} = {tbl_tmp}->states[{sinfo.state_id}u].count;")
        self._emit_line(f"for (uint32_t {di_tmp} = 0u; {di_tmp} < {cnt_tmp}; ++{di_tmp}) {{")
        self._indent += 1
        self._emit_line(f"ZcRowView {row_c} = {{ {tbl_tmp}, {sinfo.state_id}u, {di_tmp} }};")
        self._emit_line(f"(void){row_c};")
        self._push_scope()
        self._bind_var(
            _VarBinding(
                zc_name=stmt.var,
                c_name=row_c,
                ty=RowViewTy(fe.table_name, fe.state_name, fe.is_instance),
                mult=Mult.MANY,
                storage=None,
                is_mut=True,
            )
        )
        for sub_st in stmt.body.stmts:
            self._emit_stmt(sub_st)
        if stmt.body.tail_expr is not None:
            tv = self._emit_expr(stmt.body.tail_expr)
            if tv != "0u":
                self._emit_line(f"(void)({tv});")
        self._pop_scope(emit_cleanup=True)
        self._indent -= 1
        self._emit_line("}")

    def _emit_row_col_assign(
        self, stmt: AssignStmt, target: FieldExpr, rty: RowViewTy
    ) -> None:
        rv_val = self._emit_expr(target.target)
        rv_tmp = self._fresh_tmp("rv")
        self._emit_line(f"ZcRowView {rv_tmp} = {rv_val};")
        tm = _mangle_ident(rty.table_name)
        sm = _mangle_ident(rty.state_name)
        cid = self._table_col_ids[(rty.table_name, rty.state_name, target.field)]
        col_ty = self.tc.tables[rty.table_name].state_map[rty.state_name].col_map[target.field].ty
        c_ty = self._c_val_type(col_ty)
        rhs_val = self._emit_expr(stmt.value)
        new_tmp = self._fresh_tmp("colv")
        if stmt.op is None:
            self._emit_line(f"{c_ty} {new_tmp} = ({c_ty})({rhs_val});")
        else:
            old_tmp = self._fresh_tmp("oldv")
            self._emit_line(
                f"{c_ty} {old_tmp} = zc_tbl_{tm}_get_col_{cid}({rv_tmp}.tbl, {rv_tmp}.state, {rv_tmp}.dense_idx);"
            )
            self._emit_line(f"{c_ty} {new_tmp} = ({c_ty})({old_tmp} {stmt.op} ({rhs_val}));")
        slot_tmp = self._fresh_tmp("slot")
        self._emit_line(f"uint32_t {slot_tmp} = zc_table_dense_handle({rv_tmp}.tbl, {rv_tmp}.state, {rv_tmp}.dense_idx).slot;")
        self._emit_line(f"zc_tbl_{tm}_notify_{sm}({rv_tmp}.tbl, {rv_tmp}.dense_idx, {slot_tmp}, -1);")
        self._emit_line(f"zc_tbl_{tm}_set_col_{cid}({rv_tmp}.tbl, {rv_tmp}.state, {rv_tmp}.dense_idx, {new_tmp});")
        self._emit_line(f"zc_tbl_{tm}_notify_{sm}({rv_tmp}.tbl, {rv_tmp}.dense_idx, {slot_tmp}, 1);")

    def _emit_table_method_call(self, expr: CallExpr, ct: Any) -> str:
        assert isinstance(expr.callee, FieldExpr)
        tname = ct.enum_name
        assert tname is not None
        tinfo = self.tc.tables[tname]
        tm = _mangle_ident(tname)
        tbl_c = self._emit_expr(expr.callee.target)
        tbl_tmp = self._fresh_tmp("tbl")
        self._emit_line(f"ZcStateTable *{tbl_tmp} = {tbl_c};")

        if ct.name.startswith("spawn:"):
            sname = ct.name[len("spawn:") :]
            sinfo = tinfo.state_map[sname]
            sm = _mangle_ident(sname)
            h_tmp = self._fresh_tmp("rh")
            di_tmp = self._fresh_tmp("di")
            arg_vals = [self._emit_expr(a) for a in expr.args]
            self._emit_line(f"ZcRowHandle {h_tmp} = zc_row_handle_null();")
            self._emit_line(
                f"zc_rt_assert(zc_table_spawn({tbl_tmp}, {sinfo.state_id}u, &{h_tmp}) == ZC_TABLE_OK, \"table spawn\");"
            )
            self._emit_line(f"uint32_t {di_tmp} = zc_table_get_dense_idx({tbl_tmp}, {h_tmp});")
            for ci, aval in zip(sinfo.columns, arg_vals):
                cid = self._table_col_ids[(tname, sname, ci.name)]
                c_ty = self._c_val_type(ci.ty)
                self._emit_line(
                    f"zc_tbl_{tm}_set_col_{cid}({tbl_tmp}, {sinfo.state_id}u, {di_tmp}, ({c_ty})({aval}));"
                )
            self._emit_line(f"zc_tbl_{tm}_notify_{sm}({tbl_tmp}, {di_tmp}, {h_tmp}.slot, 1);")
            return h_tmp

        if ct.name.startswith("count:"):
            sname = ct.name[len("count:") :]
            if sname == "*":
                return f"((int64_t)({tbl_tmp})->total_live)"
            sinfo = tinfo.state_map[sname]
            return f"((int64_t)zc_table_state_count({tbl_tmp}, {sinfo.state_id}u))"

        if ct.name.startswith("get:"):
            sname = ct.name[len("get:") :]
            sinfo = tinfo.state_map[sname]
            h_val = self._emit_expr(expr.args[0])
            h_tmp = self._fresh_tmp("gh")
            di_tmp = self._fresh_tmp("gdi")
            rv_tmp = self._fresh_tmp("grv")
            self._emit_line(f"ZcRowHandle {h_tmp} = {h_val};")
            self._emit_line(
                f"zc_rt_assert(zc_table_is_valid({tbl_tmp}, {h_tmp}) && zc_table_get_state({tbl_tmp}, {h_tmp}) == (int32_t){sinfo.state_id}u, \"table get invalid handle/state\");"
            )
            self._emit_line(f"uint32_t {di_tmp} = zc_table_get_dense_idx({tbl_tmp}, {h_tmp});")
            self._emit_line(f"ZcRowView {rv_tmp} = {{ {tbl_tmp}, {sinfo.state_id}u, {di_tmp} }};")
            return rv_tmp

        if ct.name.startswith("delete:"):
            h_val = self._emit_expr(expr.args[0])
            h_tmp = self._fresh_tmp("dh")
            st_tmp = self._fresh_tmp("dst")
            di_tmp = self._fresh_tmp("ddi")
            self._emit_line(f"ZcRowHandle {h_tmp} = {h_val};")
            self._emit_line(f"if (zc_table_is_valid({tbl_tmp}, {h_tmp})) {{")
            self._indent += 1
            self._emit_line(f"uint32_t {st_tmp} = (uint32_t)zc_table_get_state({tbl_tmp}, {h_tmp});")
            self._emit_line(f"uint32_t {di_tmp} = zc_table_get_dense_idx({tbl_tmp}, {h_tmp});")
            self._emit_line(f"zc_tbl_{tm}_notify_any({tbl_tmp}, {st_tmp}, {di_tmp}, {h_tmp}.slot, -1);")
            self._emit_line(f"zc_rt_assert(zc_table_despawn({tbl_tmp}, {h_tmp}) == ZC_TABLE_OK, \"table delete\");")
            self._indent -= 1
            self._emit_line("}")
            return "0u"

        if ct.name.startswith("is_valid:"):
            sname = ct.name[len("is_valid:") :]
            h_val = self._emit_expr(expr.args[0])
            if sname == "*":
                return f"zc_table_is_valid({tbl_tmp}, {h_val})"
            sinfo = tinfo.state_map[sname]
            h_tmp = self._fresh_tmp("vh")
            self._emit_line(f"ZcRowHandle {h_tmp} = {h_val};")
            return f"(zc_table_is_valid({tbl_tmp}, {h_tmp}) && zc_table_get_state({tbl_tmp}, {h_tmp}) == (int32_t){sinfo.state_id}u)"

        if ct.name == "move_state":
            _, src_name, dst_name, provided_cols = self.tc.table_move_state_calls[id(expr)]
            src_s = tinfo.state_map[src_name]
            dst_s = tinfo.state_map[dst_name]
            sm_src = _mangle_ident(src_name)
            sm_dst = _mangle_ident(dst_name)
            h_val = self._emit_expr(expr.args[0])
            extra_vals = [self._emit_expr(a) for a in expr.args[2:]]
            h_tmp = self._fresh_tmp("mh")
            old_di = self._fresh_tmp("odi")
            new_di = self._fresh_tmp("ndi")
            self._emit_line(f"ZcRowHandle {h_tmp} = {h_val};")
            self._emit_line(
                f"zc_rt_assert(zc_table_is_valid({tbl_tmp}, {h_tmp}) && zc_table_get_state({tbl_tmp}, {h_tmp}) == (int32_t){src_s.state_id}u, \"move_state invalid source state\");"
            )
            self._emit_line(f"uint32_t {old_di} = zc_table_get_dense_idx({tbl_tmp}, {h_tmp});")
            self._emit_line(f"zc_tbl_{tm}_notify_{sm_src}({tbl_tmp}, {old_di}, {h_tmp}.slot, -1);")
            self._emit_line(
                f"zc_rt_assert(zc_table_move_state({tbl_tmp}, {h_tmp}, {dst_s.state_id}u) == ZC_TABLE_OK, \"move_state\");"
            )
            self._emit_line(f"uint32_t {new_di} = zc_table_get_dense_idx({tbl_tmp}, {h_tmp});")
            for cname, aval in zip(provided_cols, extra_vals):
                cid = self._table_col_ids[(tname, dst_name, cname)]
                c_ty = self._c_val_type(dst_s.col_map[cname].ty)
                self._emit_line(
                    f"zc_tbl_{tm}_set_col_{cid}({tbl_tmp}, {dst_s.state_id}u, {new_di}, ({c_ty})({aval}));"
                )
            self._emit_line(f"zc_tbl_{tm}_notify_{sm_dst}({tbl_tmp}, {new_di}, {h_tmp}.slot, 1);")
            return "0u"

        if ct.name == "apply":
            ainfo = self.tc.table_apply_calls[id(expr)]
            sinfo = tinfo.state_map[ainfo.state_name]
            sm = _mangle_ident(ainfo.state_name)
            extra_vals = [self._emit_expr(a) for a in expr.args[1:]]
            extra_tmps: List[str] = []
            for idx_e, ev in enumerate(extra_vals):
                et = self._fresh_tmp(f"ap_e{idx_e}")
                ety = self._c_val_type(self.tc.type_of(expr.args[1 + idx_e]))
                self._emit_line(f"{ety} {et} = {ev};")
                extra_tmps.append(et)
            has_mut_col = any(kind == "col" and by_ref for _, kind, _, _, by_ref in ainfo.param_bindings)
            cnt_tmp = self._fresh_tmp("ap_cnt")
            di_tmp = self._fresh_tmp("ap_di")
            self._emit_line(f"uint32_t {cnt_tmp} = {tbl_tmp}->states[{sinfo.state_id}u].count;")
            self._emit_line(f"for (uint32_t {di_tmp} = 0u; {di_tmp} < {cnt_tmp}; ++{di_tmp}) {{")
            self._indent += 1
            slot_tmp = self._fresh_tmp("ap_sl")
            if has_mut_col:
                self._emit_line(
                    f"uint32_t {slot_tmp} = zc_table_dense_handle({tbl_tmp}, {sinfo.state_id}u, {di_tmp}).slot;"
                )
                self._emit_line(f"zc_tbl_{tm}_notify_{sm}({tbl_tmp}, {di_tmp}, {slot_tmp}, -1);")
            call_args: List[str] = []
            if ainfo.fn_name in self._fns_needing_env:
                call_args.append("zc_env")
            mut_writebacks: List[Tuple[int, str]] = []
            for _pname, kind, col_name, e_idx, by_ref in ainfo.param_bindings:
                if kind == "col":
                    assert col_name is not None
                    cid = self._table_col_ids[(tname, ainfo.state_name, col_name)]
                    c_ty = self._c_val_type(sinfo.col_map[col_name].ty)
                    ltmp = self._fresh_tmp(f"ap_{col_name}")
                    self._emit_line(
                        f"{c_ty} {ltmp} = zc_tbl_{tm}_get_col_{cid}({tbl_tmp}, {sinfo.state_id}u, {di_tmp});"
                    )
                    if by_ref:
                        call_args.append(f"&{ltmp}")
                        mut_writebacks.append((cid, ltmp))
                    else:
                        call_args.append(ltmp)
                else:
                    assert e_idx is not None
                    call_args.append(extra_tmps[e_idx])
            callee_c = f"zc_fn_{_mangle_ident(ainfo.fn_name)}"
            fn_ret = self.tc.fns[ainfo.fn_name].return_type
            call_str = f"{callee_c}({', '.join(call_args)})"
            if is_unit_or_void(fn_ret):
                self._emit_line(f"{call_str};")
            else:
                self._emit_line(f"(void)({call_str});")
            for cid, ltmp in mut_writebacks:
                self._emit_line(
                    f"zc_tbl_{tm}_set_col_{cid}({tbl_tmp}, {sinfo.state_id}u, {di_tmp}, {ltmp});"
                )
            if has_mut_col:
                self._emit_line(f"zc_tbl_{tm}_notify_{sm}({tbl_tmp}, {di_tmp}, {slot_tmp}, 1);")
            self._indent -= 1
            self._emit_line("}")
            return "0u"

        if ct.name == "snapshot":
            return f"zc_tbl_{tm}_snapshot({tbl_tmp})"
        if ct.name == "restore":
            s_val = self._emit_expr(expr.args[0])
            self._emit_line(f"zc_tbl_{tm}_restore({tbl_tmp}, {s_val});")
            return "0u"
        if ct.name == "diff":
            s_val = self._emit_expr(expr.args[0])
            return f"zc_tbl_{tm}_diff({tbl_tmp}, {s_val})"
        if ct.name == "apply_patch":
            p_val = self._emit_expr(expr.args[0])
            self._emit_line(f"zc_tbl_{tm}_apply_patch({tbl_tmp}, {p_val});")
            return "0u"
        if ct.name == "fork":
            return f"zc_tbl_{tm}_fork({tbl_tmp})"

        raise ZcError.single(
            code="E6001",
            message=f"unsupported table method `{ct.name}` in C11 codegen",
            span=expr.span,
        )

    def _emit_view_method_call(self, expr: CallExpr, ct: Any) -> str:
        vname = ct.enum_name
        assert vname is not None
        vm = _mangle_ident(vname)
        m = ct.name
        if m == "sync":
            self._emit_line(f"zc_view_{vm}_sync();")
            return "0u"
        if m in ("count", "delta_count", "min", "max"):
            return f"zc_view_{vm}_{m}()"
        if m == "get":
            k_val = self._emit_expr(expr.args[0]) if expr.args else "INT64_C(0)"
            return f"zc_view_{vm}_get((int64_t)({k_val}))"
        if m == "contains":
            n_val = self._emit_expr(expr.args[0])
            return f"zc_view_{vm}_contains((int64_t)({n_val}))"
        if m == "has_pair":
            a_val = self._emit_expr(expr.args[0])
            b_val = self._emit_expr(expr.args[1])
            return f"zc_view_{vm}_has_pair((int64_t)({a_val}), (int64_t)({b_val}))"
        raise ZcError.single(
            code="E6001",
            message=f"unsupported view method `{m}` in C11 codegen",
            span=expr.span,
        )

    def _emit_run_phases_call(self, expr: CallExpr) -> str:
        assert self._phase_report is not None
        plan = self._phase_report.schedule_by_call[id(expr)]
        for w in plan.waves:
            if len(w.phases) == 1:
                pm = _mangle_ident(w.phases[0])
                self._emit_line(f"zc_phase_{pm}();")
            else:
                self._zc20_needs_par_preamble = True
                self._zc20_wave_id += 1
                wid = self._zc20_wave_id
                wfn = f"zc_phase_wave_fn_{wid}"
                cases: List[str] = []
                for idx_p, pname in enumerate(w.phases):
                    pm = _mangle_ident(pname)
                    cases.append(f"        case {idx_p}: zc_phase_{pm}(); break;")
                self._zc20_wave_defs.append(
                    f"static ZC_RT_UNUSED void {wfn}(int64_t zc_lo, int64_t zc_hi, uint32_t zc_tid, void *zc_uctx) {{\n"
                    f"    (void)zc_tid; (void)zc_uctx;\n"
                    f"    for (int64_t zc_pi = zc_lo; zc_pi < zc_hi; ++zc_pi) {{\n"
                    f"        switch (zc_pi) {{\n"
                    + "\n".join(cases)
                    + "\n        default: break;\n"
                    f"        }}\n"
                    f"    }}\n"
                    f"}}"
                )
                self._emit_line(
                    f"zc_par_dispatch_min(INT64_C(0), INT64_C({len(w.phases)}), 1u, {wfn}, NULL, NULL);"
                )
        return "0u"


    def _emit_ram_budget_overlay_c11(self) -> List[str]:
        """Emit strict ISO C11 `ZcPhaseOverlayArena` union and compile-time `_Static_assert`s."""
        rb = self._ram_budget_rep
        if rb is None:
            return []
        plan = rb.overlay_plan
        overlaid_bufs = [
            p for p in plan.placements if (not p.pinned_global) and p.size_bytes > 0
        ]
        emit_union = bool(rb.overlays_emitted and overlaid_bufs and plan.overlay_bytes > 0)
        out: List[str] = []
        if emit_union:
            out.append(
                f"/* ZC Static Phase Overlay Arena: {plan.overlay_bytes} B "
                f"(naive {plan.naive_overlay_bytes} B, saved {rb.overlay_saved_bytes} B, "
                f"strategy={plan.strategy}) */"
            )
            out.append("typedef union ZcPhaseOverlayArena {")
            out.append(f"    uint8_t raw[{plan.overlay_bytes}u];")
            slot_entries: List[Tuple[str, Any]] = []
            for idx_p, p in enumerate(overlaid_bufs):
                raw_id = re.sub(r"[^A-Za-z0-9_]", "_", p.name)
                sname = f"slot_{idx_p}_{raw_id}"
                slot_entries.append((sname, p))
                out.append("    struct {")
                if p.offset > 0:
                    out.append(f"        uint8_t pad[{p.offset}u];")
                out.append(f"        uint8_t data[{p.size_bytes}u];")
                out.append(
                    f"    }} {sname}; /* {p.name} phases={p.birth_phase}..{p.death_phase} "
                    f"offset={p.offset} align={p.align} */"
                )
            out.append("} ZcPhaseOverlayArena;")
            out.append(
                f'_Static_assert(sizeof(ZcPhaseOverlayArena) == {plan.overlay_bytes}u, '
                f'"zc phase overlay arena size mismatch");'
            )
            out.append(
                "static ZC_MAYBE_UNUSED _Alignas(64) ZcPhaseOverlayArena zc_phase_overlay_arena;"
            )
            for sname, p in slot_entries:
                out.append(
                    f'_Static_assert(sizeof(zc_phase_overlay_arena.{sname}.data) == {p.size_bytes}u, '
                    f'"zc phase overlay slot size mismatch");'
                )
                if p.offset > 0:
                    out.append(
                        f'_Static_assert(sizeof(zc_phase_overlay_arena.{sname}.pad) == {p.offset}u, '
                        f'"zc phase overlay slot offset mismatch");'
                    )
                out.append(
                    f'_Static_assert(sizeof(zc_phase_overlay_arena.{sname}) <= sizeof(ZcPhaseOverlayArena), '
                    f'"zc phase overlay slot exceeds arena");'
                )
                out.append(
                    f"static inline ZC_MAYBE_UNUSED uint8_t *zc_overlay_ptr_{sname}(void) {{"
                )
                out.append(f"    return zc_phase_overlay_arena.{sname}.data;")
                out.append("}")
            out.append(
                "#define ZC_RAM_OVERLAY_BYTES ((size_t)sizeof(ZcPhaseOverlayArena))"
            )
        else:
            out.append(f"#define ZC_RAM_OVERLAY_BYTES ((size_t){rb.overlay_bytes}u)")

        out.append("/* ZC Static #[ram_budget] Compile-Time Verification */")
        out.append(
            f"#define ZC_RAM_STATIC_GLOBALS_BYTES ((size_t){rb.static_globals_bytes}u)"
        )
        out.append(
            f"#define ZC_RAM_PINNED_GLOBALS_BYTES ((size_t){rb.pinned_globals_bytes}u)"
        )
        out.append(
            f"#define ZC_RAM_WORST_STACK_BYTES ((size_t){rb.worst_call_stack_bytes}u)"
        )
        out.append(
            "#define ZC_RAM_TOTAL_EMITTED_BYTES ("
            "ZC_RAM_STATIC_GLOBALS_BYTES + ZC_RAM_PINNED_GLOBALS_BYTES + "
            "ZC_RAM_OVERLAY_BYTES + ZC_RAM_WORST_STACK_BYTES)"
        )
        out.append(f"#define ZC_RAM_BUDGET_BYTES ((size_t){rb.budget_bytes}u)")
        out.append(
            f'_Static_assert(ZC_RAM_TOTAL_EMITTED_BYTES == (size_t){rb.actual_emitted_bytes}u, '
            f'"zc emitted RAM accounting mismatch");'
        )
        out.append(
            '_Static_assert(ZC_RAM_TOTAL_EMITTED_BYTES <= ZC_RAM_BUDGET_BYTES, '
            '"zc #[ram_budget] exceeded");'
        )
        return out


def emit_c11(
    prog: Program,
    tc: TypeCheckResult,
    qr: QttRegionReport,
    sc: StorageColorReport,
    aara: AaraCertificateReport,
    *,
    lib_mode: bool = False,
    cert_sink: Optional[List[Dict[str, Any]]] = None,
    emit_line_directives: bool = False,
    backend: str = "c11",
    fusion_report: Optional[Any] = None,
    contract_report: Optional[Any] = None,
    contracts_mode: str = "check",
    emit_gpu: Optional[str] = None,
    gpu_bundles_sink: Optional[List[Any]] = None,
    dbsp_report: Optional[Any] = None,
    phase_report: Optional[Any] = None,
    ram_budget_rep: Optional[Any] = None,
) -> str:
    """Emit strict ISO C11 source targeting `csrc/zclang_rt.h`."""
    return _C11Codegen(
        prog,
        tc,
        qr,
        sc,
        aara,
        lib_mode=lib_mode,
        cert_sink=cert_sink,
        emit_line_directives=emit_line_directives,
        backend=backend,
        fusion_report=fusion_report,
        contract_report=contract_report,
        contracts_mode=contracts_mode,
        emit_gpu=emit_gpu,
        gpu_bundles_sink=gpu_bundles_sink,
        dbsp_report=dbsp_report,
        phase_report=phase_report,
        ram_budget_rep=ram_budget_rep,
    ).generate()


def emit_c11_header(
    prog: Program,
    tc: TypeCheckResult,
    qr: QttRegionReport,
    sc: StorageColorReport,
    aara: AaraCertificateReport,
    *,
    header_guard: str = "ZCLANG_LIB_H",
) -> str:
    """Emit standalone ISO C11 public header `.h` for `pub extern \"C\" fn` exports."""
    return _C11Codegen(prog, tc, qr, sc, aara, lib_mode=True).generate_header(
        header_guard=header_guard
    )


__all__ = ["emit_c11", "emit_c11_header"]
