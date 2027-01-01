"""Semantic type representation, multiplicities, and typed IR for ZcLang (`docs/syntax.md`)."""

from __future__ import annotations

from dataclasses import dataclass, field
from enum import Enum
from typing import Any, Dict, Mapping, Optional, Sequence, Set, Tuple, Union

from zclang.ast import (
    Attr,
    ChanType,
    ConstDef,
    EnumDef,
    Expr,
    ExternFn,
    Field,
    FixedArrayType,
    FlagMember,
    FlagsDef,
    FnDef,
    FnType,
    IncrementalViewDef,
    NamedType,
    OpaqueDef,
    OptionType,
    Param,
    PhaseDef,
    PrimType,
    Program,
    PtrType,
    RefType,
    ResultType,
    SliceType,
    StructDef,
    TableDef,
    TupleType,
    TypeExpr,
    VarArrayType,
    Variant,
)
from zclang.errors import Diagnostic, SourceSpan, ZcError


# Certified runtime constants mirrored from csrc/zcvid_*.h
ZC_RD_MAX_DEPTH = 32
ZC_IM_CELL_BYTES = 24
ZCRUDP_PAGE_SIZE = 4096
ZC_PP_MAX_SHARD_PAGES = 64
ZC_CLOSURE_ENV_MAX = 512
MAX_STATIC_OBJECT_BYTES: int = 256 * 1024 * 1024
MAX_STATIC_BSS_BYTES: int = 256 * 1024 * 1024
MAX_TOTAL_STATIC_BSS_BYTES: int = 512 * 1024 * 1024
MAX_STACK_FRAME_BYTES: int = 4 * 1024 * 1024


class Mult(str, Enum):
    """QTT {0, 1, ω} multiplicity semiring."""

    ZERO = "erased"
    ONE = "own"
    MANY = "shared"

    def __str__(self) -> str:
        return self.value


def mult_from_qual(qual: Optional[str]) -> Optional[Mult]:
    """Convert AST multiplicity qualifier string (`own`/`erased`/`shared`) to `Mult`."""
    if qual is None:
        return None
    if qual == "erased":
        return Mult.ZERO
    if qual == "own":
        return Mult.ONE
    if qual == "shared":
        return Mult.MANY
    raise ValueError(f"unknown multiplicity qualifier: {qual!r}")


# ---------------------------------------------------------------------------
# Semantic Types
# ---------------------------------------------------------------------------


class Type:
    """Base class for all resolved semantic types in ZcLang."""

    def pretty(self) -> str:
        return repr(self)

    def __str__(self) -> str:
        return self.pretty()


@dataclass(frozen=True)
class PrimTy(Type):
    """Primitive type: i32, i64, u64, bool, unit, void, cstr."""

    name: str

    def pretty(self) -> str:
        return self.name


@dataclass(frozen=True)
class EnumTy(Type):
    """User-defined algebraic enum type."""

    name: str

    def pretty(self) -> str:
        return self.name


@dataclass(frozen=True)
class FlagsTy(Type):
    """User-defined bitflags type (`flags Name: uN`)."""

    name: str
    underlying: PrimTy

    def pretty(self) -> str:
        return self.name


@dataclass(frozen=True)
class RangeTy(Type):
    """Range value type (`lo..hi` or `lo..=hi`)."""

    elem: Type
    inclusive: bool = False

    def pretty(self) -> str:
        return f"RangeInclusive<{self.elem.pretty()}>" if self.inclusive else f"Range<{self.elem.pretty()}>"


@dataclass(frozen=True)
class StructTy(Type):
    """User-defined struct type."""

    name: str

    def pretty(self) -> str:
        return self.name


@dataclass(frozen=True)
class VarArrayTy(Type):
    """`T[..]` variable-size O(1)-indexed array type."""

    elem: Type

    def pretty(self) -> str:
        return f"{self.elem.pretty()}[..]"


@dataclass(frozen=True, init=False)
class SliceTy(Type):
    """Unboxed borrowed contiguous slice type `const T[]` or `T[]`."""

    elem: Type
    is_mut: bool = False

    def __init__(
        self,
        elem: Type,
        is_mut: bool = False,
        *,
        mutable: Optional[bool] = None,
    ) -> None:
        object.__setattr__(self, "elem", elem)
        object.__setattr__(self, "is_mut", bool(mutable) if mutable is not None else bool(is_mut))

    @property
    def mutable(self) -> bool:
        return self.is_mut

    def pretty(self) -> str:
        return f"{self.elem.pretty()}[]" if self.is_mut else f"const {self.elem.pretty()}[]"


@dataclass(frozen=True)
class FixedArrayTy(Type):
    """Fixed-size static array type `T[N]`."""

    elem: Type
    size: int

    def pretty(self) -> str:
        return f"{self.elem.pretty()}[{self.size}]"


@dataclass(frozen=True)
class ChanTy(Type):
    """`chan<T>` zero-copy SPSC/MPSC channel type."""

    elem: Type

    def pretty(self) -> str:
        return f"chan<{self.elem.pretty()}>"


@dataclass(frozen=True)
class OptionTy(Type):
    """`?T` built-in sum type (`Some(T)` | `none`)."""

    elem: Type

    def pretty(self) -> str:
        if isinstance(self.elem, OptionTy):
            return f"? {self.elem.pretty()}"
        return f"?{self.elem.pretty()}"


@dataclass(frozen=True)
class ResultTy(Type):
    """`T ! E` built-in zero-heap tagged result type (`Ok(T)` | `Err(E)`)."""

    ok: Type
    err: Type

    def pretty(self) -> str:
        return f"{self.ok.pretty()} ! {self.err.pretty()}"


@dataclass(frozen=True)
class PtrTy(Type):
    """`*T` or `const *T` FFI/raw pointer type."""

    elem: Type
    is_const: bool = False

    def pretty(self) -> str:
        if self.is_const:
            return f"const *{self.elem.pretty()}"
        return f"*{self.elem.pretty()}"


@dataclass(frozen=True)
class OpaqueTy(Type):
    """Opaque external FFI handle type (`opaque Name;`)."""

    name: str

    def pretty(self) -> str:
        return self.name


@dataclass(frozen=True)
class FnTy(Type):
    """Function or closure type `fn(T1, ...) -> R`."""

    params: Tuple[Type, ...]
    return_type: Type

    def pretty(self) -> str:
        p_str = ", ".join(p.pretty() for p in self.params)
        if self.return_type == UNIT_TY:
            return f"fn({p_str})"
        return f"fn({p_str}) -> {self.return_type.pretty()}"


@dataclass(frozen=True)
class TupleTy(Type):
    """Tuple product type `(T1, T2, ...)`."""

    elems: Tuple[Type, ...]

    def pretty(self) -> str:
        return "(" + ", ".join(e.pretty() for e in self.elems) + ")"


@dataclass(frozen=True)
class RowHandleTy(Type):
    """Generational 8-byte row handle (`ZcRowHandle`) for a `table`."""

    table_name: str

    def pretty(self) -> str:
        return f"RowHandle<{self.table_name}>"


@dataclass(frozen=True)
class RowViewTy(Type):
    """Dense row cursor / view into a specific `table` state partition (`for e in Table.State` / `Table.State.get(h)`)."""

    table_name: str
    state_name: str
    is_instance: bool = False

    def pretty(self) -> str:
        return f"{self.table_name}.{self.state_name}.Row"


@dataclass(frozen=True)
class TableRefTy(Type):
    """Reference to a `table`, a `table.State` partition, or a forked `table` instance."""

    table_name: str
    state_name: Optional[str] = None
    is_instance: bool = False

    def pretty(self) -> str:
        if self.state_name is not None:
            return f"{self.table_name}.{self.state_name}"
        return self.table_name


@dataclass(frozen=True)
class TableSnapshotTy(Type):
    """Zero-malloc snapshot value returned by `Table.snapshot()`."""

    table_name: str

    def pretty(self) -> str:
        return f"Snapshot<{self.table_name}>"


@dataclass(frozen=True)
class TablePatchTy(Type):
    """Zero-malloc compact diff patch returned by `Table.diff(snap)`."""

    table_name: str

    def pretty(self) -> str:
        return f"Patch<{self.table_name}>"


@dataclass(frozen=True)
class ViewRefTy(Type):
    """Reference to a DBSP `incremental view`."""

    view_name: str

    def pretty(self) -> str:
        return f"View<{self.view_name}>"


@dataclass(frozen=True)
class PhaseRefTy(Type):
    """Reference to a declared `phase` (used in `run_phases(...)`)."""

    phase_name: str

    def pretty(self) -> str:
        return f"Phase<{self.phase_name}>"


@dataclass(frozen=True)
class StateTransitionTy(Type):
    """State transition arrow value `FromState -> ToState`."""

    from_state: str
    to_state: str

    def pretty(self) -> str:
        return f"{self.from_state} -> {self.to_state}"


@dataclass(frozen=True)
class UnknownTy(Type):
    """Placeholder type for recovery / unresolved nodes."""

    def pretty(self) -> str:
        return "<unknown>"


@dataclass(frozen=True)
class ErrorTy(Type):
    """Poisoned type produced after a root type error to suppress cascading diagnostics."""

    def pretty(self) -> str:
        return "<error>"


ERROR_TY = ErrorTy()


def is_error_type(ty: Type) -> bool:
    """Return True if `ty` is the poisoned `ErrorTy` sentinel."""
    return isinstance(ty, ErrorTy)


U1_TY = PrimTy("u1")
U8_TY = PrimTy("u8")
U16_TY = PrimTy("u16")
U32_TY = PrimTy("u32")
I8_TY = PrimTy("i8")
I16_TY = PrimTy("i16")
I32_TY = PrimTy("i32")
I64_TY = PrimTy("i64")
U64_TY = PrimTy("u64")
ISIZE_TY = I64_TY
USIZE_TY = U64_TY
F32_TY = PrimTy("f32")
F64_TY = PrimTy("f64")
U8X16_TY = PrimTy("u8x16")
I32X4_TY = PrimTy("i32x4")
U32X4_TY = PrimTy("u32x4")
F32X4_TY = PrimTy("f32x4")
U8X32_TY = PrimTy("u8x32")
I32X8_TY = PrimTy("i32x8")
U32X8_TY = PrimTy("u32x8")
F32X8_TY = PrimTy("f32x8")
BOOL_TY = PrimTy("bool")
UNIT_TY = PrimTy("unit")
VOID_TY = PrimTy("void")
CSTR_TY = PrimTy("cstr")
DYN_TY = PrimTy("dyn")
UNKNOWN_TY = UnknownTy()

SIGNED_INT_TYPES: Tuple[PrimTy, ...] = (I8_TY, I16_TY, I32_TY, I64_TY)
UNSIGNED_INT_TYPES: Tuple[PrimTy, ...] = (U8_TY, U16_TY, U32_TY, U64_TY)
INT_TYPES: Tuple[PrimTy, ...] = (U8_TY, U16_TY, U32_TY, I8_TY, I16_TY, I32_TY, I64_TY, U64_TY)


def parse_int_prim_name(name: str) -> Optional[Tuple[bool, int]]:
    """Parse arbitrary-width integer primitive name `u1..u64` / `i1..i64` -> `(is_signed, width)`."""
    if len(name) < 2 or len(name) > 3:
        return None
    head = name[0]
    if head not in ("u", "i"):
        return None
    rest = name[1:]
    if not rest.isdigit() or rest[0] == "0":
        return None
    width = int(rest)
    if 1 <= width <= 64:
        return (head == "i", width)
    return None


def int_type_info(ty: Type) -> Optional[Tuple[bool, int]]:
    """Return `(is_signed, width)` if `ty` is an integer `PrimTy` (`u1..u64`, `i1..i64`)."""
    if isinstance(ty, PrimTy):
        return parse_int_prim_name(ty.name)
    return None


def int_type_bounds(ty: Type) -> Tuple[int, int]:
    """Return exact inclusive `(min_val, max_val)` for any integer type `u1..u64` / `i1..i64`."""
    info = int_type_info(ty)
    if info is None:
        raise ValueError(f"not an integer type: {ty.pretty()}")
    is_signed, width = info
    if is_signed:
        return (-(1 << (width - 1)), (1 << (width - 1)) - 1)
    return (0, (1 << width) - 1)


def int_backing_bytes(width: int) -> int:
    """Return smallest native C11 integer byte width covering `width` bits (1..64)."""
    if width <= 8:
        return 1
    if width <= 16:
        return 2
    if width <= 32:
        return 4
    return 8
FLOAT_TYPES: Tuple[PrimTy, ...] = (F32_TY, F64_TY)
SIMD_TYPES: Tuple[PrimTy, ...] = (
    U8X16_TY,
    I32X4_TY,
    U32X4_TY,
    F32X4_TY,
    U8X32_TY,
    I32X8_TY,
    U32X8_TY,
    F32X8_TY,
)
NUMERIC_TYPES: Tuple[PrimTy, ...] = INT_TYPES + FLOAT_TYPES


# ---------------------------------------------------------------------------
# Resolved Program Tables & Typed IR
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class EnumVariantInfo:
    """Resolved variant of a user-defined enum."""

    name: str
    tag: int
    payload_types: Tuple[Type, ...]
    ast_node: Variant


@dataclass(frozen=True)
class EnumDefInfo:
    """Resolved enum definition with recursion/representation classification."""

    name: str
    variants: Tuple[EnumVariantInfo, ...]
    variant_map: Mapping[str, EnumVariantInfo]
    is_recursive: bool
    is_flat_value: bool
    attrs: Tuple[Attr, ...]
    ast_node: EnumDef
    is_pub: bool = False
    underlying_type: Optional[PrimTy] = None


@dataclass(frozen=True)
class FlagMemberInfo:
    """Resolved member of a `flags Name: uN` bitflags declaration."""

    name: str
    value: int
    is_explicit: bool
    ast_node: FlagMember


@dataclass(frozen=True)
class FlagsDefInfo:
    """Resolved `flags Name: uN` bitflags definition."""

    name: str
    underlying: PrimTy
    bit_width: int
    mask_all: int
    members: Tuple[FlagMemberInfo, ...]
    member_map: Mapping[str, FlagMemberInfo]
    attrs: Tuple[Attr, ...]
    ast_node: FlagsDef
    is_pub: bool = False


@dataclass(frozen=True)
class ArrayInitRangePlan:
    """Resolved constant range `[start, end)` -> `value` inside an `ArrayFillExpr`."""

    start: int
    end: int  # exclusive, normalized from both `lo..hi`, `lo..=hi`, and `idx = val`
    value: Expr


@dataclass(frozen=True)
class ArrayInitPlan:
    """Resolved initialization plan for an ergonomic fixed array initializer (`ArrayFillExpr`)."""

    elem_ty: Type
    size: int
    prefix: Tuple[Expr, ...]
    entries: Tuple[ArrayInitRangePlan, ...]
    fill: Optional[Expr]


@dataclass(frozen=True)
class StructFieldInfo:
    """Resolved struct field with index, semantic type, visibility, and optional packed bit layout."""

    name: str
    index: int
    ty: Type
    ast_node: Field
    is_pub: bool = False
    bit_offset: Optional[int] = None
    bit_width: Optional[int] = None
    is_const: bool = False


@dataclass(frozen=True)
class StructDefInfo:
    """Resolved struct definition with C layout size/alignment estimate and layout mode."""

    name: str
    fields: Tuple[StructFieldInfo, ...]
    field_map: Mapping[str, StructFieldInfo]
    c_size: int
    c_align: int
    attrs: Tuple[Attr, ...]
    ast_node: StructDef
    layout: str = "auto"  # "auto" | "packed" | "extern" | "soa"
    emitted_fields: Tuple[StructFieldInfo, ...] = ()
    total_bits: int = 0
    is_pub: bool = False
    cimport_header: Optional[str] = None
    is_linear: bool = False
    flattened_opt_fields: Tuple[str, ...] = ()


@dataclass(frozen=True)
class WireStructInfo:
    """Resolved `#[wire(...)]` zero-copy validator/encoder metadata for a `packed struct`."""

    struct_name: str
    magic: Optional[int] = None
    version: Optional[int] = None
    endian: str = "le"  # "le" | "be"
    schema: Optional[str] = None  # None | "dag"
    wire_size: int = 0
    has_magic_field: bool = False
    has_version_field: bool = False


@dataclass(frozen=True)
class GpuLoopMeta:
    """Resolved Wall 2 GPU admissibility, footprint, and schedule metadata for `ParForStmt`/`ParReduceExpr`."""

    exec_space: str
    tile: int = 256
    halo: int = 0
    uses_f64: bool = False
    arrays: Tuple[Tuple[str, Type, bool, bool, int, int], ...] = ()  # (name, elem_ty, is_write, is_read, halo_lo, halo_hi)
    scalars: Tuple[Tuple[str, Type], ...] = ()
    reduce_op: Optional[str] = None
    reduce_ty: Optional[Type] = None


@dataclass(frozen=True)
class ConstDefInfo:
    """Resolved top-level `const` declaration."""

    name: str
    ty: Type
    const_int: Optional[int]
    attrs: Tuple[Attr, ...]
    ast_node: ConstDef
    is_pub: bool = False
    const_bool: Optional[bool] = None
    const_ctor: Optional[VarPatCtorInfo] = None


@dataclass(frozen=True)
class ParamInfo:
    """Resolved function or extern parameter."""

    name: str
    ty: Type
    mult: Mult
    explicit_mult: Optional[Mult]
    is_mut: bool
    ast_node: Param
    is_self: bool = False
    by_ref: bool = False
    is_const_type: bool = False


@dataclass(frozen=True)
class ExternFnInfo:
    """Resolved `extern "C"` function declaration."""

    name: str
    params: Tuple[ParamInfo, ...]
    return_type: Type
    fn_type: FnTy
    ast_node: ExternFn
    cimport_header: Optional[str] = None


@dataclass(frozen=True)
class OpaqueDefInfo:
    """Resolved `opaque Name;` external handle declaration."""

    name: str
    attrs: Tuple[Attr, ...]
    ast_node: OpaqueDef
    cimport_header: Optional[str] = None
    cimport_is_ptr_typedef: bool = False


@dataclass(frozen=True)
class FnTypeInfo:
    """Resolved ZcLang function signature."""

    name: str
    params: Tuple[ParamInfo, ...]
    return_type: Type
    fn_type: FnTy
    attrs: Tuple[Attr, ...]
    ast_node: FnDef
    is_pub: bool = False
    extern_abi: Optional[str] = None


@dataclass(frozen=True)
class VarPatCtorInfo:
    """Disambiguation record for a `VarPat` or `IdentExpr`/`PathExpr` resolving to a 0-ary constructor or constant."""

    enum_name: str
    ctor_name: str
    tag: int
    is_option: bool = False
    is_const: bool = False
    const_value: Optional[Union[int, bool]] = None
    const_ty: Optional[Type] = None


@dataclass(frozen=True)
class TableColumnInfo:
    """Resolved column metadata inside a `table` state partition."""

    name: str
    ty: Type
    col_idx: int
    attrs: Tuple[Attr, ...]
    invariants: Tuple[Expr, ...]
    span: SourceSpan


@dataclass(frozen=True)
class TableStateInfo:
    """Resolved state partition metadata inside a `table`."""

    name: str
    state_id: int
    columns: Tuple[TableColumnInfo, ...]
    col_map: Dict[str, TableColumnInfo]
    invariants: Tuple[Expr, ...]
    span: SourceSpan


@dataclass(frozen=True)
class TableDefInfo:
    """Resolved `table` declaration (partitioned or flat normalized to single `Default` state)."""

    name: str
    capacity: int
    is_partitioned: bool
    states: Tuple[TableStateInfo, ...]
    state_map: Dict[str, TableStateInfo]
    ast_node: TableDef
    is_pub: bool = False


@dataclass(frozen=True)
class IncrementalViewInfo:
    """Resolved DBSP `incremental view` metadata."""

    name: str
    query_kind: str  # "from" | "join" | "fixpoint"
    source_table: str
    source_state: str
    source_alias: Optional[str]
    join_table: Optional[str]
    join_state: Optional[str]
    join_alias: Optional[str]
    on_left_col: Optional[str]
    on_right_col: Optional[str]
    via_table: Optional[str]
    via_state: Optional[str]
    group_key_col: Optional[str]
    group_key_ty: Optional[Type]
    agg_op: Optional[str]  # None | "sum" | "count" | "min" | "max"
    agg_val_ty: Optional[Type]
    ast_node: IncrementalViewDef
    is_pub: bool = False


@dataclass(frozen=True)
class PhaseInfo:
    """Resolved `phase` declaration with expanded `(table, state, column)` footprints."""

    name: str
    params: Tuple[ParamInfo, ...]
    reads: Tuple[Tuple[str, str, str], ...]
    writes: Tuple[Tuple[str, str, str], ...]
    transitions: Tuple[Tuple[str, str, str], ...]  # (table, from_state, to_state)
    exec_space: str
    ast_node: PhaseDef
    is_pub: bool = False


@dataclass(frozen=True)
class ForEachInfo:
    """Resolved `for e in Table[.State]` iteration target metadata."""

    table_name: str
    state_name: str
    is_instance: bool = False


@dataclass(frozen=True)
class RunPhasesInfo:
    """Resolved `run_phases(P1, P2, ...)` schedule invocation metadata."""

    phase_names: Tuple[str, ...]


@dataclass(frozen=True)
class TableApplyInfo:
    """Resolved `Table.State.apply(fn, extra_args...)` auto-lift binding plan."""

    table_name: str
    state_name: str
    fn_name: str
    param_bindings: Tuple[Tuple[str, str, Optional[str], Optional[int], bool], ...]
    # Each entry: (param_name, "col"|"extra", col_name_or_None, extra_arg_idx_or_None, by_ref)
    is_instance: bool = False


@dataclass(frozen=True)
class CallTargetInfo:
    """Resolved call target classification for `CallExpr` nodes."""

    kind: str  # "fn" | "extern" | "builtin" | "ctor" | "option_some" | "closure" | "local"
    name: str
    enum_name: Optional[str] = None
    tag: Optional[int] = None


@dataclass(frozen=True)
class TypedProgram:
    """Complete typed IR attached by AST node object id (`id(node)`)."""

    program: Program
    enums: Dict[str, EnumDefInfo]
    structs: Dict[str, StructDefInfo]
    extern_fns: Dict[str, ExternFnInfo]
    fns: Dict[str, FnTypeInfo]
    expr_types: Dict[int, Type]
    pat_types: Dict[int, Type]
    bind_types: Dict[int, Type]
    varpat_ctors: Dict[int, VarPatCtorInfo]
    ident_ctors: Dict[int, VarPatCtorInfo]
    call_targets: Dict[int, CallTargetInfo]
    opaques: Dict[str, OpaqueDefInfo] = field(default_factory=dict)
    consts: Dict[str, ConstDefInfo] = field(default_factory=dict)
    statics: Dict[str, Tuple[Type, Any]] = field(default_factory=dict)  # name -> (type, StaticDef)
    cond_opt_unwraps: Dict[int, Type] = field(default_factory=dict)
    sizeof_types: Dict[int, Type] = field(default_factory=dict)
    flags: Dict[str, FlagsDefInfo] = field(default_factory=dict)
    flags_member_refs: Dict[int, Tuple[str, str, int]] = field(default_factory=dict)
    array_init_plans: Dict[int, ArrayInitPlan] = field(default_factory=dict)
    block_yield_targets: Dict[int, int] = field(default_factory=dict)
    block_has_yields: Set[int] = field(default_factory=set)
    wire_structs: Dict[str, WireStructInfo] = field(default_factory=dict)
    gpu_loops: Dict[int, GpuLoopMeta] = field(default_factory=dict)
    tables: Dict[str, TableDefInfo] = field(default_factory=dict)
    incremental_views: Dict[str, IncrementalViewInfo] = field(default_factory=dict)
    phases: Dict[str, PhaseInfo] = field(default_factory=dict)
    for_each_info: Dict[int, ForEachInfo] = field(default_factory=dict)
    run_phases_calls: Dict[int, RunPhasesInfo] = field(default_factory=dict)
    table_apply_calls: Dict[int, TableApplyInfo] = field(default_factory=dict)
    table_move_state_calls: Dict[int, Tuple[str, str, str, Tuple[str, ...]]] = field(default_factory=dict)
    dyn_fast_int_call_ids: Set[int] = field(default_factory=set)
    dyn_lattice_summary: Dict[str, int] = field(default_factory=dict)
    silicon_ops: Dict[str, Dict[str, Any]] = field(default_factory=dict)
    sovereign_fns: Dict[str, Dict[str, Any]] = field(default_factory=dict)
    holographic_laws: Dict[str, Dict[str, Any]] = field(default_factory=dict)
    swarm_rules: Dict[str, Dict[str, Any]] = field(default_factory=dict)
    swarm_wires: Dict[str, Dict[str, Any]] = field(default_factory=dict)

    def type_of(self, node: object) -> Type:
        nid = id(node)
        if nid in self.expr_types:
            return self.expr_types[nid]
        if nid in self.pat_types:
            return self.pat_types[nid]
        if nid in self.bind_types:
            return self.bind_types[nid]
        return UNKNOWN_TY


@dataclass(frozen=True)
class TypeCheckResult:
    """Result returned by `typecheck.check_program`."""

    typed_program: TypedProgram
    warnings: Tuple[Diagnostic, ...] = ()

    @property
    def enums(self) -> Dict[str, EnumDefInfo]:
        return self.typed_program.enums

    @property
    def structs(self) -> Dict[str, StructDefInfo]:
        return self.typed_program.structs

    @property
    def extern_fns(self) -> Dict[str, ExternFnInfo]:
        return self.typed_program.extern_fns

    @property
    def fns(self) -> Dict[str, FnTypeInfo]:
        return self.typed_program.fns

    @property
    def expr_types(self) -> Dict[int, Type]:
        return self.typed_program.expr_types

    @property
    def pat_types(self) -> Dict[int, Type]:
        return self.typed_program.pat_types

    @property
    def bind_types(self) -> Dict[int, Type]:
        return self.typed_program.bind_types

    @property
    def varpat_ctors(self) -> Dict[int, VarPatCtorInfo]:
        return self.typed_program.varpat_ctors

    @property
    def ident_ctors(self) -> Dict[int, VarPatCtorInfo]:
        return self.typed_program.ident_ctors

    @property
    def call_targets(self) -> Dict[int, CallTargetInfo]:
        return self.typed_program.call_targets

    @property
    def opaques(self) -> Dict[str, OpaqueDefInfo]:
        return self.typed_program.opaques

    @property
    def consts(self) -> Dict[str, ConstDefInfo]:
        return self.typed_program.consts

    @property
    def statics(self) -> Dict[str, Tuple[Type, Any]]:
        return self.typed_program.statics

    @property
    def cond_opt_unwraps(self) -> Dict[int, Type]:
        return self.typed_program.cond_opt_unwraps

    @property
    def sizeof_types(self) -> Dict[int, Type]:
        return self.typed_program.sizeof_types

    @property
    def flags(self) -> Dict[str, FlagsDefInfo]:
        return self.typed_program.flags

    @property
    def wire_structs(self) -> Dict[str, WireStructInfo]:
        return self.typed_program.wire_structs

    @property
    def gpu_loops(self) -> Dict[int, GpuLoopMeta]:
        return self.typed_program.gpu_loops

    @property
    def flags_member_refs(self) -> Dict[int, Tuple[str, str, int]]:
        return self.typed_program.flags_member_refs

    @property
    def array_init_plans(self) -> Dict[int, ArrayInitPlan]:
        return self.typed_program.array_init_plans

    @property
    def block_yield_targets(self) -> Dict[int, int]:
        return self.typed_program.block_yield_targets

    @property
    def block_has_yields(self) -> Set[int]:
        return self.typed_program.block_has_yields

    @property
    def tables(self) -> Dict[str, TableDefInfo]:
        return self.typed_program.tables

    @property
    def incremental_views(self) -> Dict[str, IncrementalViewInfo]:
        return self.typed_program.incremental_views

    @property
    def phases(self) -> Dict[str, PhaseInfo]:
        return self.typed_program.phases

    @property
    def for_each_info(self) -> Dict[int, ForEachInfo]:
        return self.typed_program.for_each_info

    @property
    def run_phases_calls(self) -> Dict[int, RunPhasesInfo]:
        return self.typed_program.run_phases_calls

    @property
    def dyn_fast_int_call_ids(self) -> Set[int]:
        return self.typed_program.dyn_fast_int_call_ids

    @property
    def dyn_lattice_summary(self) -> Dict[str, int]:
        return self.typed_program.dyn_lattice_summary

    @property
    def table_apply_calls(self) -> Dict[int, TableApplyInfo]:
        return self.typed_program.table_apply_calls

    @property
    def table_move_state_calls(self) -> Dict[int, Tuple[str, str, str, Tuple[str, ...]]]:
        return self.typed_program.table_move_state_calls

    def type_of(self, node: object) -> Type:
        return self.typed_program.type_of(node)


# ---------------------------------------------------------------------------
# Type Predicates & Helpers
# ---------------------------------------------------------------------------


def is_int_type(ty: Type) -> bool:
    return int_type_info(ty) is not None


def is_unsigned_int_type(ty: Type) -> bool:
    info = int_type_info(ty)
    return info is not None and not info[0]


def is_signed_int_type(ty: Type) -> bool:
    info = int_type_info(ty)
    return info is not None and info[0]


def is_float_type(ty: Type) -> bool:
    return ty in FLOAT_TYPES


def is_simd_type(ty: Type) -> bool:
    return ty in SIMD_TYPES


def is_numeric_type(ty: Type) -> bool:
    return is_int_type(ty) or is_float_type(ty)


def is_unit_or_void(ty: Type) -> bool:
    return ty == UNIT_TY or ty == VOID_TY


def is_scalar(ty: Type) -> bool:
    """Return True if `ty` is a primitive/pointer/flags scalar value type."""
    if isinstance(ty, PrimTy):
        if parse_int_prim_name(ty.name) is not None:
            return True
        return ty.name in (
            "f32",
            "f64",
            "bool",
            "unit",
            "void",
            "cstr",
            "dyn",
        )
    if isinstance(ty, (PtrTy, FlagsTy, RowHandleTy)):
        return True
    return False


def is_copyable_value(
    ty: Type,
    enums: Optional[Mapping[str, EnumDefInfo]] = None,
    structs: Optional[Mapping[str, StructDefInfo]] = None,
) -> bool:
    """Return True if `ty` can be copied implicitly without linear/region ownership."""
    if is_scalar(ty) or is_simd_type(ty) or isinstance(
        ty,
        (
            OpaqueTy,
            ErrorTy,
            RowHandleTy,
            RowViewTy,
            TableRefTy,
            TableSnapshotTy,
            TablePatchTy,
            ViewRefTy,
            PhaseRefTy,
            StateTransitionTy,
        ),
    ):
        return True
    if isinstance(ty, FixedArrayTy):
        return is_copyable_value(ty.elem, enums, structs)
    if isinstance(ty, TupleTy):
        return all(is_copyable_value(e, enums, structs) for e in ty.elems)
    if isinstance(ty, OptionTy):
        return is_copyable_value(ty.elem, enums, structs)
    if isinstance(ty, ResultTy):
        return is_copyable_value(ty.ok, enums, structs) and is_copyable_value(
            ty.err, enums, structs
        )
    if isinstance(ty, EnumTy) and enums is not None and ty.name in enums:
        einfo = enums[ty.name]
        if not einfo.is_flat_value:
            return False
        return all(
            is_copyable_value(pt, enums, structs)
            for v in einfo.variants
            for pt in v.payload_types
        )
    if isinstance(ty, StructTy) and structs is not None and ty.name in structs:
        sinfo = structs[ty.name]
        if sinfo.is_linear:
            return False
        return all(is_copyable_value(f.ty, enums, structs) for f in sinfo.fields)
    return False


def is_strict_linear_struct_type(
    ty: Type,
    structs: Optional[Mapping[str, StructDefInfo]] = None,
    enums: Optional[Mapping[str, EnumDefInfo]] = None,
) -> bool:
    """Return True if `ty` is or transitively contains a `linear struct` (enforces `Mult.ONE`: no drop, no reuse)."""
    if isinstance(ty, StructTy) and structs is not None and ty.name in structs:
        sinfo = structs[ty.name]
        if sinfo.is_linear:
            return True
        return any(is_strict_linear_struct_type(f.ty, structs, enums) for f in sinfo.fields)
    if isinstance(ty, FixedArrayTy):
        return is_strict_linear_struct_type(ty.elem, structs, enums)
    if isinstance(ty, OptionTy):
        return is_strict_linear_struct_type(ty.elem, structs, enums)
    if isinstance(ty, ResultTy):
        return is_strict_linear_struct_type(ty.ok, structs, enums) or is_strict_linear_struct_type(
            ty.err, structs, enums
        )
    if isinstance(ty, TupleTy):
        return any(is_strict_linear_struct_type(e, structs, enums) for e in ty.elems)
    if isinstance(ty, EnumTy) and enums is not None and ty.name in enums:
        einfo = enums[ty.name]
        if einfo.is_flat_value:
            return any(
                is_strict_linear_struct_type(pt, structs, enums)
                for v in einfo.variants
                for pt in v.payload_types
            )
    return False


def is_linear_default(
    ty: Type,
    enums: Optional[Mapping[str, EnumDefInfo]] = None,
    structs: Optional[Mapping[str, StructDefInfo]] = None,
) -> bool:
    """Return True if `ty` represents a resource type whose natural ownership is linear/non-copyable."""
    if isinstance(ty, (VarArrayTy, ChanTy)):
        return True
    if isinstance(ty, StructTy) and structs is not None and ty.name in structs:
        sinfo = structs[ty.name]
        if sinfo.is_linear:
            return True
        return any(is_linear_default(f.ty, enums, structs) for f in sinfo.fields)
    if isinstance(ty, FixedArrayTy):
        return is_linear_default(ty.elem, enums, structs)
    if isinstance(ty, EnumTy) and enums is not None and ty.name in enums:
        return enums[ty.name].is_recursive
    if isinstance(ty, OptionTy):
        return is_linear_default(ty.elem, enums, structs)
    if isinstance(ty, ResultTy):
        return is_linear_default(ty.ok, enums, structs) or is_linear_default(ty.err, enums, structs)
    if isinstance(ty, TupleTy):
        return any(is_linear_default(e, enums, structs) for e in ty.elems)
    return False


def is_recursive_enum(
    name: str,
    enums: Mapping[str, EnumDefInfo],
    structs: Optional[Mapping[str, StructDefInfo]] = None,
) -> bool:
    """Detect whether enum `name` reaches itself through variant payload types."""
    if name in enums:
        # If precomputed, still allow recomputing cleanly from payload types.
        pass
    visited: Set[str] = set()

    def _reaches(ty: Type, target: str) -> bool:
        if isinstance(ty, EnumTy):
            if ty.name == target:
                return True
            if ty.name in visited or ty.name not in enums:
                return False
            visited.add(ty.name)
            for v in enums[ty.name].variants:
                for pt in v.payload_types:
                    if _reaches(pt, target):
                        return True
            return False
        if isinstance(ty, StructTy) and structs is not None and ty.name in structs:
            for f in structs[ty.name].fields:
                if _reaches(f.ty, target):
                    return True
            return False
        if isinstance(ty, (VarArrayTy, FixedArrayTy, SliceTy, ChanTy, OptionTy, PtrTy)):
            return _reaches(ty.elem, target)
        if isinstance(ty, ResultTy):
            return _reaches(ty.ok, target) or _reaches(ty.err, target)
        if isinstance(ty, TupleTy):
            return any(_reaches(e, target) for e in ty.elems)
        if isinstance(ty, FnTy):
            return any(_reaches(p, target) for p in ty.params) or _reaches(
                ty.return_type, target
            )
        return False

    if name not in enums:
        return False
    for v in enums[name].variants:
        for pt in v.payload_types:
            if _reaches(pt, name):
                return True
    return False


def is_flat_value_enum(name: str, enums: Mapping[str, EnumDefInfo]) -> bool:
    """Return True if `name` is a non-recursive flat value enum."""
    if name not in enums:
        return False
    return enums[name].is_flat_value


def contains_slice_type(
    ty: Type,
    structs: Optional[Mapping[str, StructDefInfo]] = None,
    enums: Optional[Mapping[str, EnumDefInfo]] = None,
    _seen: Optional[Set[str]] = None,
) -> bool:
    """Return True if `ty` contains `Slice<...>` or `MutSlice<...>` anywhere structurally."""
    if isinstance(ty, SliceTy):
        return True
    if isinstance(ty, (VarArrayTy, FixedArrayTy, ChanTy, OptionTy, PtrTy)):
        return contains_slice_type(ty.elem, structs, enums, _seen)
    if isinstance(ty, ResultTy):
        return contains_slice_type(ty.ok, structs, enums, _seen) or contains_slice_type(
            ty.err, structs, enums, _seen
        )
    if isinstance(ty, TupleTy):
        return any(contains_slice_type(e, structs, enums, _seen) for e in ty.elems)
    if isinstance(ty, FnTy):
        return any(
            contains_slice_type(p, structs, enums, _seen) for p in ty.params
        ) or contains_slice_type(ty.return_type, structs, enums, _seen)
    seen = set(_seen) if _seen is not None else set()
    if isinstance(ty, StructTy) and structs is not None and ty.name in structs:
        key = f"S:{ty.name}"
        if key in seen:
            return False
        seen.add(key)
        return any(
            contains_slice_type(f.ty, structs, enums, seen)
            for f in structs[ty.name].fields
        )
    if isinstance(ty, EnumTy) and enums is not None and ty.name in enums:
        key = f"E:{ty.name}"
        if key in seen:
            return False
        seen.add(key)
        return any(
            contains_slice_type(pt, structs, enums, seen)
            for v in enums[ty.name].variants
            for pt in v.payload_types
        )
    return False


def contains_ptr_type(
    ty: Type,
    structs: Optional[Mapping[str, StructDefInfo]] = None,
    enums: Optional[Mapping[str, EnumDefInfo]] = None,
    _seen: Optional[Set[str]] = None,
) -> bool:
    """Return True if `ty` contains `ptr<...>` or `opaque` handle anywhere structurally."""
    if isinstance(ty, (PtrTy, OpaqueTy)):
        return True
    if isinstance(ty, (VarArrayTy, FixedArrayTy, SliceTy, ChanTy, OptionTy)):
        return contains_ptr_type(ty.elem, structs, enums, _seen)
    if isinstance(ty, ResultTy):
        return contains_ptr_type(ty.ok, structs, enums, _seen) or contains_ptr_type(
            ty.err, structs, enums, _seen
        )
    if isinstance(ty, TupleTy):
        return any(contains_ptr_type(e, structs, enums, _seen) for e in ty.elems)
    if isinstance(ty, FnTy):
        return any(
            contains_ptr_type(p, structs, enums, _seen) for p in ty.params
        ) or contains_ptr_type(ty.return_type, structs, enums, _seen)
    seen = set(_seen) if _seen is not None else set()
    if isinstance(ty, StructTy) and structs is not None and ty.name in structs:
        key = f"S:{ty.name}"
        if key in seen:
            return False
        seen.add(key)
        return any(
            contains_ptr_type(f.ty, structs, enums, seen)
            for f in structs[ty.name].fields
        )
    if isinstance(ty, EnumTy) and enums is not None and ty.name in enums:
        key = f"E:{ty.name}"
        if key in seen:
            return False
        seen.add(key)
        return any(
            contains_ptr_type(pt, structs, enums, seen)
            for v in enums[ty.name].variants
            for pt in v.payload_types
        )
    return False


def _align_up(val: int, align: int) -> int:
    if align <= 1:
        return val
    rem = val % align
    return val if rem == 0 else val + (align - rem)


SOA_ALLOWED_FIELD_TYPES: Tuple[PrimTy, ...] = (
    F32_TY,
    F64_TY,
    I32_TY,
    U32_TY,
    I64_TY,
    U64_TY,
    U8_TY,
    U16_TY,
)


def soa_conflict_free_stride_bytes(raw_bytes: int, line_bytes: int = 128) -> int:
    """Exact mirror of Lean 4 `conflictFreeStride` / C11 `zc_layout_conflict_free_stride`."""
    if line_bytes <= 0:
        return raw_bytes
    lines = 0 if raw_bytes <= 0 else (1 + (raw_bytes - 1) // line_bytes)
    odd_lines = (lines + 1) if (lines % 2 == 0) else lines
    return odd_lines * line_bytes


def option_niche_info(
    ty: OptionTy,
    enums: Optional[Mapping[str, EnumDefInfo]] = None,
) -> Optional[Tuple[str, int, int, int, int, int]]:
    """Return `(c_backing_ty, byte_size, align, none_val_int, remaining_niches, step_dir)`
    when `OptionTy` has a lossless 1-byte niche encoding, or `None` otherwise.

    Strictly conservative: never niche-packs raw `PtrTy` (C `*T` allows `Some(NULL)`),
    never NaN-boxes `f32`/`f64` (preserves bit-exact NaN payloads and `-ffast-math` safety),
    and never stores tags inside struct padding.
    """
    elem = ty.elem
    if elem == BOOL_TY:
        return ("uint8_t", 1, 1, 2, 253, 1)
    if isinstance(elem, EnumTy) and enums is not None:
        einfo = enums.get(elem.name)
        if (
            einfo is not None
            and einfo.underlying_type == U8_TY
            and not einfo.is_recursive
            and len(einfo.variants) <= 255
            and all((not v.payload_types) and 0 <= v.tag <= 254 for v in einfo.variants)
        ):
            max_tag = max((v.tag for v in einfo.variants), default=-1)
            return ("uint8_t", 1, 1, 255, 254 - max_tag, -1)
    if isinstance(elem, OptionTy):
        inner = option_niche_info(elem, enums)
        if inner is not None and inner[4] >= 1:
            return (inner[0], inner[1], inner[2], inner[3] + inner[5], inner[4] - 1, inner[5])
    return None


def contains_vararray_type(
    ty: Type,
    enums: Optional[Mapping[str, EnumDefInfo]] = None,
    structs: Optional[Mapping[str, StructDefInfo]] = None,
    _seen: Optional[Set[str]] = None,
) -> bool:
    """Return True if `ty` directly or transitively contains a dynamic `VarArrayTy`."""
    if isinstance(ty, VarArrayTy):
        return True
    if isinstance(ty, (OptionTy, FixedArrayTy)):
        return contains_vararray_type(ty.elem, enums, structs, _seen)
    if isinstance(ty, ResultTy):
        return contains_vararray_type(ty.ok, enums, structs, _seen) or contains_vararray_type(
            ty.err, enums, structs, _seen
        )
    if isinstance(ty, TupleTy):
        return any(contains_vararray_type(e, enums, structs, _seen) for e in ty.elems)
    seen = set(_seen) if _seen is not None else set()
    if isinstance(ty, StructTy) and structs is not None and ty.name in structs:
        key = f"S:{ty.name}"
        if key in seen:
            return False
        seen.add(key)
        return any(contains_vararray_type(f.ty, enums, structs, seen) for f in structs[ty.name].fields)
    if isinstance(ty, EnumTy) and enums is not None and ty.name in enums:
        key = f"E:{ty.name}"
        if key in seen:
            return False
        seen.add(key)
        return any(
            contains_vararray_type(pt, enums, structs, seen)
            for v in enums[ty.name].variants
            for pt in v.payload_types
        )
    return False


def struct_physical_members(
    sinfo: StructDefInfo,
    enums: Optional[Mapping[str, EnumDefInfo]] = None,
    structs: Optional[Mapping[str, StructDefInfo]] = None,
    _seen: Optional[Set[str]] = None,
) -> List[Tuple[str, str, Type]]:
    """Return physical C11 struct members as `(field_name, sub_kind, ty)`.

    `sub_kind` is `""` for regular fields, or `"val"` / `"some"` for non-niche
    `OptionTy` fields flattened into the parent struct to eliminate dead padding.
    """
    ordered = sinfo.emitted_fields if sinfo.emitted_fields else sinfo.fields
    if not sinfo.flattened_opt_fields:
        return [(f.name, "", f.ty) for f in ordered]
    flat_set = set(sinfo.flattened_opt_fields)
    expanded: List[Tuple[int, int, str, str, Type]] = []
    for f in sinfo.fields:
        if f.name in flat_set and isinstance(f.ty, OptionTy):
            expanded.append((f.index, 0, f.name, "val", f.ty.elem))
            expanded.append((f.index, 1, f.name, "some", BOOL_TY))
        else:
            expanded.append((f.index, 0, f.name, "", f.ty))
    expanded.sort(
        key=lambda item: (-c_align_of(item[4], enums, structs, _seen), item[0], item[1])
    )
    return [(name, sub, mty) for _, _, name, sub, mty in expanded]


def c_align_of(
    ty: Type,
    enums: Optional[Mapping[str, EnumDefInfo]] = None,
    structs: Optional[Mapping[str, StructDefInfo]] = None,
    _seen: Optional[Set[str]] = None,
) -> int:
    """Conservative C11 alignment estimate in bytes (exact integer arithmetic)."""
    if isinstance(ty, PrimTy):
        iinfo = parse_int_prim_name(ty.name)
        if iinfo is not None:
            return int_backing_bytes(iinfo[1])
        if ty.name in ("u8x32", "i32x8", "u32x8", "f32x8"):
            return 32
        if ty.name in ("u8x16", "i32x4", "u32x4", "f32x4"):
            return 16
        if ty.name in ("f64", "cstr", "dyn"):
            return 8
        if ty.name == "f32":
            return 4
        return 1
    if isinstance(ty, FixedArrayTy):
        if (
            isinstance(ty.elem, StructTy)
            and structs is not None
            and ty.elem.name in structs
            and structs[ty.elem.name].layout == "soa"
        ):
            return 128
        return c_align_of(ty.elem, enums, structs, _seen)
    if isinstance(ty, (PtrTy, OpaqueTy, FnTy, VarArrayTy, SliceTy, ChanTy, RowHandleTy, RowViewTy, TableRefTy, TableSnapshotTy, TablePatchTy, ViewRefTy, PhaseRefTy, StateTransitionTy)):
        return 8
    if isinstance(ty, TupleTy):
        if not ty.elems:
            return 1
        return max(c_align_of(e, enums, structs, _seen) for e in ty.elems)
    if isinstance(ty, OptionTy):
        niche = option_niche_info(ty, enums)
        if niche is not None:
            return niche[2]
        return max(1, c_align_of(ty.elem, enums, structs, _seen))
    if isinstance(ty, ResultTy):
        return max(
            4,
            c_align_of(ty.ok, enums, structs, _seen),
            c_align_of(ty.err, enums, structs, _seen),
        )
    seen = set(_seen) if _seen is not None else set()
    if isinstance(ty, StructTy) and structs is not None and ty.name in structs:
        sinfo = structs[ty.name]
        if sinfo.layout == "packed":
            return 1
        key = f"S:{ty.name}"
        if key in seen:
            return 8
        seen.add(key)
        if not sinfo.fields:
            return 1
        return max(
            c_align_of(f.ty, enums, structs, seen) for f in sinfo.fields
        )
    if isinstance(ty, FlagsTy):
        return c_align_of(ty.underlying, enums, structs, _seen)
    if isinstance(ty, EnumTy) and enums is not None and ty.name in enums:
        einfo = enums[ty.name]
        if einfo.underlying_type is not None:
            return c_align_of(einfo.underlying_type, enums, structs, _seen)
        if einfo.is_recursive:
            return 8
        key = f"E:{ty.name}"
        if key in seen:
            return 8
        seen.add(key)
        align = 4
        for v in einfo.variants:
            for pt in v.payload_types:
                align = max(align, c_align_of(pt, enums, structs, seen))
        return align
    return 8


def c_size_estimate(
    ty: Type,
    enums: Optional[Mapping[str, EnumDefInfo]] = None,
    structs: Optional[Mapping[str, StructDefInfo]] = None,
    _seen: Optional[Set[str]] = None,
) -> int:
    """Exact C11 byte-size estimate for ABI/channel payload bounds (no floats)."""
    if isinstance(ty, PrimTy):
        iinfo = parse_int_prim_name(ty.name)
        if iinfo is not None:
            return int_backing_bytes(iinfo[1])
        if ty.name in ("u8x32", "i32x8", "u32x8", "f32x8"):
            return 32
        if ty.name in ("u8x16", "i32x4", "u32x4", "f32x4"):
            return 16
        if ty.name in ("f64", "cstr", "dyn"):
            return 8
        if ty.name == "f32":
            return 4
        if ty.name == "bool":
            return 1
        return 0  # unit / void
    if isinstance(ty, FixedArrayTy):
        if (
            isinstance(ty.elem, StructTy)
            and structs is not None
            and ty.elem.name in structs
            and structs[ty.elem.name].layout == "soa"
        ):
            sinfo = structs[ty.elem.name]
            total = 0
            for f in sinfo.fields:
                fsz = c_size_estimate(f.ty, enums, structs, _seen)
                total += soa_conflict_free_stride_bytes(ty.size * fsz, 128)
            return total
        elem_align = c_align_of(ty.elem, enums, structs, _seen)
        elem_size = c_size_estimate(ty.elem, enums, structs, _seen)
        return _align_up(elem_size, elem_align) * ty.size
    if isinstance(ty, (PtrTy, OpaqueTy, FnTy, RowHandleTy, ViewRefTy, PhaseRefTy, StateTransitionTy)):
        return 8
    if isinstance(ty, (RowViewTy, TableRefTy)):
        return 16
    if isinstance(ty, (TableSnapshotTy, TablePatchTy)):
        return 64
    if isinstance(ty, VarArrayTy):
        # ZcRtLifoArray / ZcBipHandle / ZcPackHandle header representation
        return 32
    if isinstance(ty, SliceTy):
        # Unboxed contiguous view `{ const uint8_t *data; uint32_t len; }`
        return 16
    if isinstance(ty, ChanTy):
        return 64
    if isinstance(ty, TupleTy):
        offset = 0
        max_align = 1
        for elem in ty.elems:
            a = c_align_of(elem, enums, structs, _seen)
            s = c_size_estimate(elem, enums, structs, _seen)
            max_align = max(max_align, a)
            offset = _align_up(offset, a) + s
        return _align_up(offset, max_align)
    if isinstance(ty, OptionTy):
        niche = option_niche_info(ty, enums)
        if niche is not None:
            return niche[1]
        elem_align = c_align_of(ty.elem, enums, structs, _seen)
        elem_size = c_size_estimate(ty.elem, enums, structs, _seen)
        max_align = max(1, elem_align)
        return _align_up(elem_size + 1, max_align)
    if isinstance(ty, ResultTy):
        ok_align = c_align_of(ty.ok, enums, structs, _seen)
        err_align = c_align_of(ty.err, enums, structs, _seen)
        ok_size = c_size_estimate(ty.ok, enums, structs, _seen)
        err_size = c_size_estimate(ty.err, enums, structs, _seen)
        p_align = max(ok_align, err_align)
        p_size = max(ok_size, err_size)
        max_align = max(4, p_align)
        offset = _align_up(4, p_align) + p_size
        return _align_up(offset, max_align)
    seen = set(_seen) if _seen is not None else set()
    if isinstance(ty, StructTy) and structs is not None and ty.name in structs:
        sinfo = structs[ty.name]
        if sinfo.layout == "packed":
            return max(1, (sinfo.total_bits + 7) // 8)
        key = f"S:{ty.name}"
        if key in seen:
            return 0
        seen.add(key)
        members = struct_physical_members(sinfo, enums, structs, seen)
        offset = 0
        max_align = 1
        for _, _, mty in members:
            a = c_align_of(mty, enums, structs, seen)
            s = c_size_estimate(mty, enums, structs, seen)
            max_align = max(max_align, a)
            offset = _align_up(offset, a) + s
        return _align_up(offset, max_align)
    if isinstance(ty, FlagsTy):
        return c_size_estimate(ty.underlying, enums, structs, _seen)
    if isinstance(ty, EnumTy) and enums is not None and ty.name in enums:
        einfo = enums[ty.name]
        if einfo.underlying_type is not None:
            return c_size_estimate(einfo.underlying_type, enums, structs, _seen)
        if einfo.is_recursive:
            return ZC_IM_CELL_BYTES
        key = f"E:{ty.name}"
        if key in seen:
            return ZC_IM_CELL_BYTES
        seen.add(key)
        max_payload_size = 0
        max_align = 4
        for v in einfo.variants:
            p_off = 0
            p_align = 1
            for pt in v.payload_types:
                a = c_align_of(pt, enums, structs, seen)
                s = c_size_estimate(pt, enums, structs, seen)
                p_align = max(p_align, a)
                p_off = _align_up(p_off, a) + s
            p_total = _align_up(p_off, p_align)
            max_align = max(max_align, p_align)
            if p_total > max_payload_size:
                max_payload_size = p_total
        total = _align_up(4, max_align) + max_payload_size
        return _align_up(total, max_align)
    return 8


def _closure_field_layout(
    ty: Type,
    enums: Optional[Mapping[str, EnumDefInfo]],
    structs: Optional[Mapping[str, StructDefInfo]],
    fn_env_bytes: int,
    _seen: Optional[Set[str]] = None,
) -> Tuple[int, int]:
    """Return conservative C11 `(size, align)` for a field stored inside `ZcCloEnv_k`."""
    if isinstance(ty, FnTy):
        env_sz = _align_up(max(1, fn_env_bytes), 16)
        return (16 + env_sz, 16)
    if isinstance(ty, VarArrayTy):
        # Actual sizeof(ZcRtAnyArray) == 56 (align 8); 64 is conservative across ABIs.
        return (64, 8)
    if isinstance(ty, SliceTy):
        # Covers dual-TBAA `{ const uint8_t *data; const T *typed; uint32_t len; }` (24 B).
        return (24, 8)
    if isinstance(ty, ChanTy):
        return (64, 8)
    if isinstance(ty, FixedArrayTy):
        if (
            isinstance(ty.elem, StructTy)
            and structs is not None
            and ty.elem.name in structs
            and structs[ty.elem.name].layout == "soa"
        ):
            sinfo = structs[ty.elem.name]
            total = 0
            for f in sinfo.fields:
                fsz, _fal = _closure_field_layout(f.ty, enums, structs, fn_env_bytes, _seen)
                total += soa_conflict_free_stride_bytes(ty.size * max(1, fsz), 128)
            return (max(1, total), 128)
        elem_sz, elem_al = _closure_field_layout(ty.elem, enums, structs, fn_env_bytes, _seen)
        elem_al = max(1, elem_al)
        elem_sz = max(1, elem_sz)
        return (_align_up(elem_sz, elem_al) * ty.size, elem_al)
    if isinstance(ty, TupleTy):
        if not ty.elems:
            return (1, 1)
        offset = 0
        max_align = 1
        for elem in ty.elems:
            s, a = _closure_field_layout(elem, enums, structs, fn_env_bytes, _seen)
            max_align = max(max_align, a)
            offset = _align_up(offset, a) + s
        return (max(1, _align_up(offset, max_align)), max_align)
    if isinstance(ty, OptionTy):
        elem_sz, elem_al = _closure_field_layout(ty.elem, enums, structs, fn_env_bytes, _seen)
        max_align = max(4, elem_al)
        offset = _align_up(4, elem_al) + elem_sz
        return (_align_up(offset, max_align), max_align)
    if isinstance(ty, ResultTy):
        ok_sz, ok_al = _closure_field_layout(ty.ok, enums, structs, fn_env_bytes, _seen)
        err_sz, err_al = _closure_field_layout(ty.err, enums, structs, fn_env_bytes, _seen)
        p_al = max(ok_al, err_al)
        p_sz = max(ok_sz, err_sz)
        max_align = max(4, p_al)
        offset = _align_up(4, p_al) + p_sz
        return (_align_up(offset, max_align), max_align)
    seen = set(_seen) if _seen is not None else set()
    if isinstance(ty, StructTy) and structs is not None and ty.name in structs:
        sinfo = structs[ty.name]
        if sinfo.layout == "packed":
            return (max(1, (sinfo.total_bits + 7) // 8), 1)
        key = f"S:{ty.name}"
        if key in seen:
            return (1, 1)
        seen.add(key)
        ordered = sinfo.emitted_fields if sinfo.emitted_fields else sinfo.fields
        if not ordered:
            return (1, 1)
        offset = 0
        max_align = 1
        for f in ordered:
            s, a = _closure_field_layout(f.ty, enums, structs, fn_env_bytes, seen)
            max_align = max(max_align, a)
            offset = _align_up(offset, a) + s
        return (max(1, _align_up(offset, max_align)), max_align)
    if isinstance(ty, EnumTy) and enums is not None and ty.name in enums:
        einfo = enums[ty.name]
        if einfo.underlying_type is not None:
            return _closure_field_layout(einfo.underlying_type, enums, structs, fn_env_bytes, seen)
        if einfo.is_recursive:
            return (ZC_IM_CELL_BYTES, 8)
        key = f"E:{ty.name}"
        if key in seen:
            return (ZC_IM_CELL_BYTES, 8)
        seen.add(key)
        max_payload = 0
        max_align = 4
        for v in einfo.variants:
            p_off = 0
            p_align = 1
            for pt in v.payload_types:
                s, a = _closure_field_layout(pt, enums, structs, fn_env_bytes, seen)
                p_align = max(p_align, a)
                p_off = _align_up(p_off, a) + s
            p_total = _align_up(p_off, p_align)
            max_align = max(max_align, p_align)
            if p_total > max_payload:
                max_payload = p_total
        total = _align_up(4, max_align) + max_payload
        return (_align_up(total, max_align), max_align)
    sz = c_size_estimate(ty, enums, structs, _seen)
    al = c_align_of(ty, enums, structs, _seen)
    return (max(1, sz), max(1, al))


def closure_env_size_estimate(
    cap_types: Sequence[Type],
    enums: Optional[Mapping[str, EnumDefInfo]] = None,
    structs: Optional[Mapping[str, StructDefInfo]] = None,
    *,
    fn_env_bytes: int = 64,
) -> int:
    """Compute exact/conservative C11 `sizeof(ZcCloEnv_k)` for a closure's captured field types."""
    if not cap_types:
        return 1
    offset = 0
    max_align = 1
    for cty in cap_types:
        sz, al = _closure_field_layout(cty, enums, structs, fn_env_bytes)
        max_align = max(max_align, al)
        offset = _align_up(offset, al) + sz
    return max(1, _align_up(offset, max_align))


def checked_static_byte_size(
    ty: Type,
    enums: Optional[Mapping[str, EnumDefInfo]] = None,
    structs: Optional[Mapping[str, StructDefInfo]] = None,
    _seen: Optional[Set[str]] = None,
) -> int:
    """Exact arbitrary-precision byte size for static stack/BSS cap checks (treats `unit` array elems as 1 B)."""
    if isinstance(ty, FixedArrayTy):
        if (
            isinstance(ty.elem, StructTy)
            and structs is not None
            and ty.elem.name in structs
            and structs[ty.elem.name].layout == "soa"
        ):
            sinfo = structs[ty.elem.name]
            total = 0
            for f in sinfo.fields:
                fsz = max(1, checked_static_byte_size(f.ty, enums, structs, _seen))
                total += soa_conflict_free_stride_bytes(ty.size * fsz, 128)
            return total
        elem_align = max(1, c_align_of(ty.elem, enums, structs, _seen))
        elem_size = max(1, checked_static_byte_size(ty.elem, enums, structs, _seen))
        return _align_up(elem_size, elem_align) * ty.size
    if isinstance(ty, TupleTy):
        offset = 0
        max_align = 1
        for elem in ty.elems:
            a = max(1, c_align_of(elem, enums, structs, _seen))
            s = checked_static_byte_size(elem, enums, structs, _seen)
            max_align = max(max_align, a)
            offset = _align_up(offset, a) + s
        return _align_up(offset, max_align)
    if isinstance(ty, OptionTy):
        elem_align = max(1, c_align_of(ty.elem, enums, structs, _seen))
        elem_size = checked_static_byte_size(ty.elem, enums, structs, _seen)
        max_align = max(4, elem_align)
        offset = _align_up(4, elem_align) + elem_size
        return _align_up(offset, max_align)
    if isinstance(ty, ResultTy):
        ok_align = max(1, c_align_of(ty.ok, enums, structs, _seen))
        err_align = max(1, c_align_of(ty.err, enums, structs, _seen))
        ok_size = checked_static_byte_size(ty.ok, enums, structs, _seen)
        err_size = checked_static_byte_size(ty.err, enums, structs, _seen)
        p_align = max(ok_align, err_align)
        p_size = max(ok_size, err_size)
        max_align = max(4, p_align)
        offset = _align_up(4, p_align) + p_size
        return _align_up(offset, max_align)
    seen = set(_seen) if _seen is not None else set()
    if isinstance(ty, StructTy) and structs is not None and ty.name in structs:
        sinfo = structs[ty.name]
        if sinfo.layout == "packed":
            return max(1, (sinfo.total_bits + 7) // 8)
        key = f"S:{ty.name}"
        if key in seen:
            return 0
        seen.add(key)
        ordered = sinfo.emitted_fields if sinfo.emitted_fields else sinfo.fields
        offset = 0
        max_align = 1
        for f in ordered:
            a = max(1, c_align_of(f.ty, enums, structs, seen))
            s = checked_static_byte_size(f.ty, enums, structs, seen)
            max_align = max(max_align, a)
            offset = _align_up(offset, a) + s
        return _align_up(offset, max_align)
    if isinstance(ty, EnumTy) and enums is not None and ty.name in enums:
        einfo = enums[ty.name]
        if einfo.underlying_type is not None:
            return checked_static_byte_size(einfo.underlying_type, enums, structs, _seen)
        if einfo.is_recursive:
            return ZC_IM_CELL_BYTES
        key = f"E:{ty.name}"
        if key in seen:
            return ZC_IM_CELL_BYTES
        seen.add(key)
        max_payload_size = 0
        max_align = 4
        for v in einfo.variants:
            p_off = 0
            p_align = 1
            for pt in v.payload_types:
                a = max(1, c_align_of(pt, enums, structs, seen))
                s = checked_static_byte_size(pt, enums, structs, seen)
                p_align = max(p_align, a)
                p_off = _align_up(p_off, a) + s
            p_total = _align_up(p_off, p_align)
            max_align = max(max_align, p_align)
            if p_total > max_payload_size:
                max_payload_size = p_total
        total = _align_up(4, max_align) + max_payload_size
        return _align_up(total, max_align)
    return c_size_estimate(ty, enums, structs, _seen)


def format_byte_size(n: int) -> str:
    """Format an exact integer byte count into human-readable binary units without floats."""
    units = (
        (1 << 40, "TiB"),
        (1 << 30, "GiB"),
        (1 << 20, "MiB"),
        (1 << 10, "KiB"),
    )
    for unit_bytes, label in units:
        if n >= unit_bytes:
            whole = n // unit_bytes
            rem = n % unit_bytes
            if rem == 0:
                return f"{whole} {label}"
            frac = (rem * 100) // unit_bytes
            return f"{whole}.{frac:02d} {label}"
    return f"{n} B"


def resolve_type_expr(
    texpr: TypeExpr,
    enums: Mapping[str, object],
    structs: Mapping[str, object],
    *,
    opaques: Optional[Mapping[str, object]] = None,
    flags: Optional[Mapping[str, object]] = None,
    allow_void: bool = False,
    allow_ref: bool = False,
) -> Type:
    """Resolve an AST `TypeExpr` into a semantic `Type`, raising `ZcError(E2001)` if unknown."""
    if isinstance(texpr, PrimType):
        if texpr.name == "usize":
            return U64_TY
        if texpr.name == "isize":
            return I64_TY
        if texpr.name == "void" and not allow_void:
            raise ZcError.single(
                code="E2001",
                message="`void` is only allowed as a return type or inside `ptr<void>`",
                span=texpr.span,
            )
        return PrimTy(texpr.name)

    if isinstance(texpr, NamedType):
        if texpr.name in enums:
            return EnumTy(texpr.name)
        if texpr.name in structs:
            return StructTy(texpr.name)
        if flags is not None and texpr.name in flags:
            fentry = flags[texpr.name]
            if isinstance(fentry, FlagsDefInfo):
                return FlagsTy(texpr.name, fentry.underlying)
            if isinstance(fentry, PrimTy):
                return FlagsTy(texpr.name, fentry)
            if isinstance(fentry, FlagsDef):
                u = PrimTy(fentry.underlying_type.name) if isinstance(fentry.underlying_type, PrimType) else U32_TY
                return FlagsTy(texpr.name, u)
            return FlagsTy(texpr.name, U32_TY)
        if opaques is not None and texpr.name in opaques:
            return OpaqueTy(texpr.name)
        raise ZcError.single(
            code="E2001",
            message=f"unknown type `{texpr.name}`",
            span=texpr.span,
        )

    if isinstance(texpr, FixedArrayType):
        if not isinstance(texpr.size, int) or texpr.size <= 0:
            raise ZcError.single(
                code="E2001",
                message=f"unresolved or non-positive fixed array length `{texpr.size}`",
                span=texpr.span,
            )
        elem = resolve_type_expr(
            texpr.elem, enums, structs, opaques=opaques, flags=flags, allow_void=False
        )
        if isinstance(elem, (PtrTy, OpaqueTy, SliceTy)) or contains_ptr_type(elem) or contains_slice_type(elem):
            raise ZcError.single(
                code="E2006",
                message=f"raw pointer / opaque handle / borrowed slice type `{elem.pretty()}` is forbidden inside fixed array `[{elem.pretty()}; {texpr.size}]`",
                span=texpr.span,
                hint="fixed arrays cannot store raw pointers, opaque external handles, or borrowed slices",
            )
        return FixedArrayTy(elem=elem, size=texpr.size)

    if isinstance(texpr, VarArrayType):
        elem = resolve_type_expr(
            texpr.elem, enums, structs, opaques=opaques, flags=flags, allow_void=False
        )
        if isinstance(elem, (PtrTy, OpaqueTy, SliceTy)) or contains_ptr_type(elem) or contains_slice_type(elem):
            raise ZcError.single(
                code="E2006",
                message=f"raw pointer / opaque handle / borrowed slice type `{elem.pretty()}` is forbidden inside `VarArray<...>`",
                span=texpr.span,
                hint="relocatable VarArray buffers cannot store raw pointers, opaque handles, or borrowed slices",
            )
        return VarArrayTy(elem)

    if isinstance(texpr, SliceType):
        elem = resolve_type_expr(
            texpr.elem, enums, structs, opaques=opaques, flags=flags, allow_void=False
        )
        if isinstance(elem, (PtrTy, OpaqueTy, SliceTy)) or contains_ptr_type(elem) or contains_slice_type(elem):
            s_kind = "MutSlice" if texpr.is_mut else "Slice"
            raise ZcError.single(
                code="E2006",
                message=f"raw pointer / opaque handle / borrowed slice type `{elem.pretty()}` is forbidden inside `{s_kind}<...>`",
                span=texpr.span,
                hint=f"`{s_kind}<T>` requires a contiguous value element type `T`",
            )
        return SliceTy(elem=elem, is_mut=texpr.is_mut)

    if isinstance(texpr, ChanType):
        elem = resolve_type_expr(
            texpr.elem, enums, structs, opaques=opaques, flags=flags, allow_void=False
        )
        if isinstance(elem, (PtrTy, OpaqueTy, SliceTy)) or contains_ptr_type(elem) or contains_slice_type(elem):
            raise ZcError.single(
                code="E2006",
                message=f"raw pointer / opaque handle / borrowed slice type `{elem.pretty()}` is forbidden inside `chan<...>`",
                span=texpr.span,
                hint="channels cannot transport raw pointers, opaque external handles, or borrowed slices",
            )
        return ChanTy(elem)

    if isinstance(texpr, OptionType):
        elem = resolve_type_expr(
            texpr.elem, enums, structs, opaques=opaques, flags=flags, allow_void=False
        )
        return OptionTy(elem)

    if isinstance(texpr, ResultType):
        ok_ty = resolve_type_expr(
            texpr.ok_type, enums, structs, opaques=opaques, flags=flags, allow_void=False
        )
        err_ty = resolve_type_expr(
            texpr.err_type, enums, structs, opaques=opaques, flags=flags, allow_void=False
        )
        return ResultTy(ok=ok_ty, err=err_ty)

    if isinstance(texpr, PtrType):
        elem = resolve_type_expr(
            texpr.elem, enums, structs, opaques=opaques, flags=flags, allow_void=True
        )
        return PtrTy(elem, is_const=texpr.is_const)

    if isinstance(texpr, RefType):
        if isinstance(texpr.elem, RefType):
            raise ZcError.single(
                code="E2001",
                message="nested reference type `&&T` is not allowed: references `&T` are single-level non-null parameter references",
                span=texpr.span,
            )
        if not allow_ref:
            raise ZcError.single(
                code="E2001",
                message="reference type `&T` is only allowed on function or contract parameters",
                span=texpr.span,
            )
        return resolve_type_expr(
            texpr.elem, enums, structs, opaques=opaques, flags=flags, allow_void=False, allow_ref=False
        )

    if isinstance(texpr, FnType):
        params = tuple(
            resolve_type_expr(p, enums, structs, opaques=opaques, flags=flags, allow_void=False)
            for p in texpr.params
        )
        if texpr.return_type is None:
            ret: Type = UNIT_TY
        else:
            ret = resolve_type_expr(
                texpr.return_type, enums, structs, opaques=opaques, flags=flags, allow_void=True
            )
            if ret == VOID_TY:
                ret = UNIT_TY
        return FnTy(params=params, return_type=ret)

    if isinstance(texpr, TupleType):
        elems = tuple(
            resolve_type_expr(e, enums, structs, opaques=opaques, flags=flags, allow_void=False)
            for e in texpr.elems
        )
        return TupleTy(elems=elems)

    raise ZcError.single(
        code="E2001",
        message=f"unsupported type expression `{type(texpr).__name__}`",
        span=getattr(texpr, "span", None),
    )


def _c_fn_ptr_error(fn_ty, check, enums, structs) -> Optional[str]:
    """`*fn(A, B) -> R` is a plain C function pointer: every part of it must be C-ABI."""
    for p in fn_ty.params:
        err = check(p, enums, structs, is_return=False)
        if err is not None:
            return err
    return check(fn_ty.return_type, enums, structs, is_return=True)


def is_ffi_allowed_type(
    ty: Type,
    enums: Mapping[str, EnumDefInfo],
    structs: Mapping[str, StructDefInfo],
    *,
    is_return: bool = False,
) -> Optional[str]:
    """Return None if `ty` is valid across `extern \"C\"`, else a human reason (`E2005`)."""
    if isinstance(ty, PrimTy):
        if ty.name in ("u8", "u16", "u32", "i8", "i16", "i32", "i64", "u64", "f32", "f64", "bool", "cstr"):
            return None
        if ty.name in ("unit", "void"):
            if is_return:
                return None
            return "`unit`/`void` cannot be used as an `extern \"C\"` parameter type"
        return f"unsupported primitive `{ty.pretty()}` in `extern \"C\"` signature"

    if isinstance(ty, OpaqueTy):
        return None

    if isinstance(ty, PtrTy):
        if isinstance(ty.elem, PrimTy) and ty.elem.name in (
            "u8",
            "u16",
            "u32",
            "i8",
            "i16",
            "i32",
            "i64",
            "u64",
            "f32",
            "f64",
            "bool",
            "void",
            "unit",
        ):
            return None
        if isinstance(ty.elem, StructTy) and ty.elem.name in structs:
            return None
        if isinstance(ty.elem, PtrTy):
            return is_ffi_allowed_type(ty.elem, enums, structs, is_return=False)
        if isinstance(ty.elem, FnTy):
            return _c_fn_ptr_error(ty.elem, is_ffi_allowed_type, enums, structs)
        return f"pointer type `{ty.pretty()}` is not supported across `extern \"C\"`"

    if isinstance(ty, StructTy) and ty.name in structs:
        sinfo = structs[ty.name]
        if sinfo.layout == "extern" or sinfo.cimport_header is not None:
            return None
        return f"non-`extern` struct `{ty.name}` cannot cross `extern \"C\"` FFI boundary by value"

    if isinstance(ty, ChanTy):
        return f"`{ty.pretty()}` channels cannot cross `extern \"C\"` FFI boundary"
    if isinstance(ty, FnTy):
        return f"closure/function type `{ty.pretty()}` cannot cross `extern \"C\"` FFI boundary"
    if isinstance(ty, OptionTy):
        return f"`{ty.pretty()}` cannot cross `extern \"C\"` FFI boundary"
    if isinstance(ty, ResultTy):
        return f"`{ty.pretty()}` cannot cross `extern \"C\"` FFI boundary"
    if isinstance(ty, VarArrayTy):
        return f"`{ty.pretty()}` cannot cross `extern \"C\"` FFI boundary directly; pass `ptr<T>` via `as_ptr(arr)`"
    if isinstance(ty, SliceTy):
        return f"`{ty.pretty()}` cannot cross `extern \"C\"` FFI boundary directly; pass `ptr<T>` via `as_ptr(s)` / `as_bytes_ptr(s)` / `as_mut_bytes_ptr(s)` and `s.len()`"
    if isinstance(ty, FlagsTy):
        return is_ffi_allowed_type(ty.underlying, enums, structs, is_return=is_return)
    if isinstance(ty, EnumTy):
        if ty.name in enums and enums[ty.name].underlying_type is not None:
            return is_ffi_allowed_type(enums[ty.name].underlying_type, enums, structs, is_return=is_return)
        if ty.name in enums and enums[ty.name].is_recursive:
            return f"recursive enum `{ty.name}` cannot cross `extern \"C\"` FFI boundary"
        return f"enum `{ty.name}` cannot cross `extern \"C\"` FFI boundary"
    if isinstance(ty, TupleTy):
        return f"tuple type `{ty.pretty()}` cannot cross `extern \"C\"` FFI boundary"
    return f"type `{ty.pretty()}` cannot cross `extern \"C\"` FFI boundary"


def is_exported_c_abi_type(
    ty: Type,
    enums: Mapping[str, EnumDefInfo],
    structs: Mapping[str, StructDefInfo],
    *,
    is_return: bool = False,
    in_struct: bool = False,
    _seen: Optional[Set[str]] = None,
) -> Optional[str]:
    """Return None if `ty` is valid across `pub extern \"C\" fn` C-ABI boundary, else a reason (`E2005`)."""
    if isinstance(ty, PrimTy):
        if ty.name in ("u8", "u16", "u32", "i8", "i16", "i32", "i64", "u64", "f32", "f64", "bool", "cstr"):
            return None
        if ty.name in ("unit", "void"):
            if is_return:
                return None
            return "`unit`/`void` cannot be used as a `pub extern \"C\" fn` parameter type"
        return f"unsupported primitive `{ty.pretty()}` in `pub extern \"C\" fn` signature"

    if isinstance(ty, OpaqueTy):
        return None

    if isinstance(ty, PtrTy):
        if isinstance(ty.elem, PrimTy) and ty.elem.name in (
            "u8",
            "u16",
            "u32",
            "i8",
            "i16",
            "i32",
            "i64",
            "u64",
            "f32",
            "f64",
            "bool",
            "void",
            "unit",
        ):
            return None
        if isinstance(ty.elem, StructTy) and ty.elem.name in structs:
            return is_exported_c_abi_type(ty.elem, enums, structs, is_return=False, _seen=_seen)
        if isinstance(ty.elem, PtrTy):  # a pointer to a pointer is as good as what it ends on
            return is_exported_c_abi_type(ty.elem, enums, structs, is_return=False, _seen=_seen)
        if isinstance(ty.elem, FnTy):
            return _c_fn_ptr_error(ty.elem, is_exported_c_abi_type, enums, structs)
        return f"pointer type `{ty.pretty()}` is not supported in `pub extern \"C\" fn`"

    if isinstance(ty, SliceTy):
        if in_struct:
            return f"slice type `{ty.pretty()}` is not allowed inside C-ABI struct"
        if isinstance(ty.elem, PrimTy) and ty.elem.name in (
            "u8",
            "u16",
            "u32",
            "i8",
            "i16",
            "i32",
            "i64",
            "u64",
            "f32",
            "f64",
            "bool",
        ):
            return None
        if isinstance(ty.elem, StructTy) and ty.elem.name in structs:
            return is_exported_c_abi_type(ty.elem, enums, structs, is_return=False, _seen=_seen)
        return f"slice element type `{ty.elem.pretty()}` in `{ty.pretty()}` is not supported in `pub extern \"C\" fn`"

    if isinstance(ty, FixedArrayTy) and in_struct:
        if ty.size <= 0:
            return f"zero-length array `{ty.pretty()}` is not valid ISO C11"
        return is_exported_c_abi_type(
            ty.elem, enums, structs, is_return=False, in_struct=True, _seen=_seen
        )

    if isinstance(ty, StructTy) and ty.name in structs:
        seen = set(_seen) if _seen is not None else set()
        if ty.name in seen:
            return None
        seen.add(ty.name)
        for f in structs[ty.name].fields:
            if isinstance(f.ty, SliceTy):
                return f"struct `{ty.name}` field `{f.name}` of slice type `{f.ty.pretty()}` is not allowed in C-ABI struct"
            err = is_exported_c_abi_type(
                f.ty, enums, structs, is_return=False, in_struct=True, _seen=seen
            )
            if err is not None:
                return f"struct `{ty.name}` field `{f.name}`: {err}"
        return None

    if isinstance(ty, VarArrayTy):
        return f"`{ty.pretty()}` cannot cross `pub extern \"C\" fn` boundary; use `Slice<T>`, `MutSlice<T>`, or `ptr<T>`"
    if isinstance(ty, ChanTy):
        return f"`{ty.pretty()}` channels cannot cross `pub extern \"C\" fn` boundary"
    if isinstance(ty, FnTy):
        return f"closure/function type `{ty.pretty()}` cannot cross `pub extern \"C\" fn` boundary"
    if isinstance(ty, OptionTy):
        return f"`{ty.pretty()}` cannot cross `pub extern \"C\" fn` boundary"
    if isinstance(ty, ResultTy):
        return f"`{ty.pretty()}` cannot cross `pub extern \"C\" fn` boundary"
    if isinstance(ty, FlagsTy):
        return is_exported_c_abi_type(ty.underlying, enums, structs, is_return=is_return, in_struct=in_struct, _seen=_seen)
    if isinstance(ty, EnumTy):
        if ty.name in enums and enums[ty.name].underlying_type is not None:
            return is_exported_c_abi_type(enums[ty.name].underlying_type, enums, structs, is_return=is_return, in_struct=in_struct, _seen=_seen)
        return f"enum `{ty.name}` cannot cross `pub extern \"C\" fn` boundary"
    if isinstance(ty, TupleTy):
        return f"tuple type `{ty.pretty()}` cannot cross `pub extern \"C\" fn` boundary"
    return f"type `{ty.pretty()}` cannot cross `pub extern \"C\" fn` boundary"


__all__ = [
    "ZC_RD_MAX_DEPTH",
    "ZC_IM_CELL_BYTES",
    "ZCRUDP_PAGE_SIZE",
    "ZC_PP_MAX_SHARD_PAGES",
    "ZC_CLOSURE_ENV_MAX",
    "MAX_STATIC_OBJECT_BYTES",
    "MAX_STATIC_BSS_BYTES",
    "MAX_TOTAL_STATIC_BSS_BYTES",
    "MAX_STACK_FRAME_BYTES",
    "Mult",
    "mult_from_qual",
    "Type",
    "PrimTy",
    "EnumTy",
    "FlagsTy",
    "RangeTy",
    "StructTy",
    "VarArrayTy",
    "SliceTy",
    "FixedArrayTy",
    "ChanTy",
    "OptionTy",
    "ResultTy",
    "PtrTy",
    "OpaqueTy",
    "FnTy",
    "TupleTy",
    "RowHandleTy",
    "RowViewTy",
    "TableRefTy",
    "TableSnapshotTy",
    "TablePatchTy",
    "ViewRefTy",
    "PhaseRefTy",
    "StateTransitionTy",
    "UnknownTy",
    "ErrorTy",
    "ERROR_TY",
    "is_error_type",
    "U1_TY",
    "U8_TY",
    "U16_TY",
    "U32_TY",
    "I8_TY",
    "I16_TY",
    "I32_TY",
    "I64_TY",
    "U64_TY",
    "F32_TY",
    "F64_TY",
    "U8X16_TY",
    "I32X4_TY",
    "U32X4_TY",
    "F32X4_TY",
    "U8X32_TY",
    "I32X8_TY",
    "U32X8_TY",
    "F32X8_TY",
    "BOOL_TY",
    "UNIT_TY",
    "VOID_TY",
    "CSTR_TY",
    "DYN_TY",
    "UNKNOWN_TY",
    "SIGNED_INT_TYPES",
    "UNSIGNED_INT_TYPES",
    "INT_TYPES",
    "FLOAT_TYPES",
    "SIMD_TYPES",
    "NUMERIC_TYPES",
    "EnumVariantInfo",
    "EnumDefInfo",
    "FlagMemberInfo",
    "FlagsDefInfo",
    "ArrayInitRangePlan",
    "ArrayInitPlan",
    "StructFieldInfo",
    "StructDefInfo",
    "WireStructInfo",
    "GpuLoopMeta",
    "ConstDefInfo",
    "ParamInfo",
    "ExternFnInfo",
    "OpaqueDefInfo",
    "FnTypeInfo",
    "VarPatCtorInfo",
    "CallTargetInfo",
    "TableColumnInfo",
    "TableStateInfo",
    "TableDefInfo",
    "IncrementalViewInfo",
    "PhaseInfo",
    "ForEachInfo",
    "RunPhasesInfo",
    "TableApplyInfo",
    "TypedProgram",
    "TypeCheckResult",
    "parse_int_prim_name",
    "int_type_info",
    "int_type_bounds",
    "int_backing_bytes",
    "is_int_type",
    "is_unsigned_int_type",
    "is_signed_int_type",
    "is_float_type",
    "is_simd_type",
    "is_numeric_type",
    "is_unit_or_void",
    "is_scalar",
    "is_copyable_value",
    "is_strict_linear_struct_type",
    "is_linear_default",
    "is_recursive_enum",
    "is_flat_value_enum",
    "contains_ptr_type",
    "contains_slice_type",
    "contains_vararray_type",
    "option_niche_info",
    "struct_physical_members",
    "c_align_of",
    "c_size_estimate",
    "closure_env_size_estimate",
    "checked_static_byte_size",
    "format_byte_size",
    "resolve_type_expr",
    "is_ffi_allowed_type",
    "is_exported_c_abi_type",
]
