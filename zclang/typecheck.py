"""Bidirectional type checker, Maranget exhaustiveness, and FFI/pointer safety (`docs/syntax.md`)."""

from __future__ import annotations

import math
import re
from dataclasses import dataclass, fields, is_dataclass, replace
from difflib import get_close_matches
from pathlib import Path
from typing import Any, Dict, FrozenSet, List, Optional, Sequence, Set, Tuple, Union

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
    ClosureParam,
    ColumnRef,
    CondInit,
    ConstDef,
    StaticDef,
    ContinueStmt,
    ContractDecl,
    CtorPat,
    DeferStmt,
    EnumDef,
    Expr,
    ExprStmt,
    GhostStmt,
    ExternBlock,
    ExternFn,
    FieldExpr,
    FlagMember,
    FlagsDef,
    FnDef,
    NamedType,
    ForEachStmt,
    ForStmt,
    HoleExpr,
    IdentBind,
    IdentExpr,
    IfExpr,
    IncrementalViewDef,
    IndexExpr,
    LetBind,
    LetStmt,
    LitExpr,
    LitPat,
    MatchArm,
    MatchExpr,
    OpaqueDef,
    ParForStmt,
    ParReduceExpr,
    Param,
    PathExpr,
    Pattern,
    PhaseDef,
    PhaseTransition,
    Program,
    RangeExpr,
    RangePat,
    RawBlockExpr,
    RefType,
    RegionExpr,
    ParallelExpr,
    ReturnStmt,
    SizeofExpr,
    StateTransitionExpr,
    Stmt,
    StructDef,
    StructLitExpr,
    SubSliceExpr,
    TableColumnDef,
    TableDef,
    TableRef,
    TableStateDef,
    TernaryExpr,
    TryExpr,
    TupleBind,
    TupleExpr,
    TupleIndexExpr,
    TuplePat,
    TypeExpr,
    UnaryExpr,
    UninitExpr,
    VarArrayLitExpr,
    VarArrayNewExpr,
    VarPat,
    WhileStmt,
    WildcardPat,
    is_lvalue,
)
from zclang.errors import (
    Diagnostic,
    DiagnosticFix,
    ErrorCollector,
    RelatedSpan,
    SourceSpan,
    TextEdit,
    ZcError,
)
from zclang.par_tables import TableEffects, Use as TableUse
from zclang.phase_cycle import (
    PHASE_FN_PREFIX,
    find_wallless_cycle,
    is_wall,
    phase_as_fn,
    phase_fn_name,
)
from zclang.typesys import (
    BOOL_TY,
    CSTR_TY,
    ERROR_TY,
    F32_TY,
    F64_TY,
    F32X4_TY,
    F32X8_TY,
    I32_TY,
    I32X4_TY,
    I32X8_TY,
    I64_TY,
    INT_TYPES,
    U8_TY,
    U8X16_TY,
    U8X32_TY,
    U16_TY,
    U32_TY,
    U32X4_TY,
    U32X8_TY,
    U64_TY,
    UNIT_TY,
    UNKNOWN_TY,
    VOID_TY,
    ArrayInitPlan,
    ArrayInitRangePlan,
    CallTargetInfo,
    ChanTy,
    ConstDefInfo,
    EnumDefInfo,
    EnumTy,
    EnumVariantInfo,
    ErrorTy,
    ExternFnInfo,
    FixedArrayTy,
    FlagMemberInfo,
    FlagsDefInfo,
    FlagsTy,
    FnTy,
    FnTypeInfo,
    ForEachInfo,
    GpuLoopMeta,
    IncrementalViewInfo,
    Mult,
    OpaqueDefInfo,
    OpaqueTy,
    OptionTy,
    ParamInfo,
    PhaseInfo,
    PhaseTraits,
    PhaseRefTy,
    PrimTy,
    PtrTy,
    RangeTy,
    ResultTy,
    RowHandleTy,
    RowViewTy,
    RunPhasesInfo,
    SOA_ALLOWED_FIELD_TYPES,
    SliceTy,
    StateTransitionTy,
    StructDefInfo,
    StructFieldInfo,
    StructTy,
    TableApplyInfo,
    TableColumnInfo,
    TableDefInfo,
    TablePatchTy,
    TableRefTy,
    TableSnapshotTy,
    TableStateInfo,
    TupleTy,
    Type,
    TypeCheckResult,
    TypedProgram,
    VarArrayTy,
    VarPatCtorInfo,
    ViewRefTy,
    WireStructInfo,
    c_align_of,
    c_size_estimate,
    contains_ptr_type,
    contains_slice_type,
    int_type_bounds,
    int_type_info,
    is_copyable_value,
    is_error_type,
    is_exported_c_abi_type,
    is_ffi_allowed_type,
    is_float_type,
    is_int_type,
    is_linear_default,
    is_numeric_type,
    is_recursive_enum,
    is_scalar,
    is_signed_int_type,
    is_unit_or_void,
    is_unsigned_int_type,
    mult_from_qual,
    parse_int_prim_name,
    resolve_type_expr,
)


_INT_LITERAL_BOUNDS: Dict[str, Tuple[int, int]] = {
    **{f"u{w}": (0, (1 << w) - 1) for w in range(1, 65)},
    **{f"i{w}": (-(1 << (w - 1)), (1 << (w - 1)) - 1) for w in range(1, 65)},
}

_RESERVED_TYPE_NAMES = frozenset(
    {
        "Option",
        "Result",
        "VarArray",
        "Slice",
        "MutSlice",
        "chan",
        "ptr",
        "f32",
        "f64",
        "u8x16",
        "i32x4",
        "u32x4",
        "f32x4",
        "u8x32",
        "i32x8",
        "u32x8",
        "f32x8",
        "bool",
        "unit",
        "void",
        "cstr",
        "usize",
    }
    | set(_INT_LITERAL_BOUNDS.keys())
)

_SIMD_LOAD_BUILTINS: Dict[str, Tuple[Type, Type]] = {
    "u8x16_load": (U8_TY, U8X16_TY),
    "i32x4_load": (I32_TY, I32X4_TY),
    "u32x4_load": (U32_TY, U32X4_TY),
    "f32x4_load": (F32_TY, F32X4_TY),
    "u8x32_load": (U8_TY, U8X32_TY),
    "i32x8_load": (I32_TY, I32X8_TY),
    "u32x8_load": (U32_TY, U32X8_TY),
    "f32x8_load": (F32_TY, F32X8_TY),
}

_SIMD_STORE_BUILTINS: Dict[str, Tuple[Type, Type]] = {
    "u8x16_store": (U8_TY, U8X16_TY),
    "i32x4_store": (I32_TY, I32X4_TY),
    "u32x4_store": (U32_TY, U32X4_TY),
    "f32x4_store": (F32_TY, F32X4_TY),
    "u8x32_store": (U8_TY, U8X32_TY),
    "i32x8_store": (I32_TY, I32X8_TY),
    "u32x8_store": (U32_TY, U32X8_TY),
    "f32x8_store": (F32_TY, F32X8_TY),
}

_SIMD_PURE_BUILTINS: Dict[str, Tuple[Tuple[Type, ...], Type]] = {
    "u8x16_splat": ((U8_TY,), U8X16_TY),
    "u8x16_xor": ((U8X16_TY, U8X16_TY), U8X16_TY),
    "u8x16_and": ((U8X16_TY, U8X16_TY), U8X16_TY),
    "u8x16_or": ((U8X16_TY, U8X16_TY), U8X16_TY),
    "u8x16_add": ((U8X16_TY, U8X16_TY), U8X16_TY),
    "u8x16_shr4": ((U8X16_TY,), U8X16_TY),
    "u8x16_tbl": ((U8X16_TY, U8X16_TY), U8X16_TY),
    "u8x16_select": ((U8X16_TY, U8X16_TY, U8X16_TY), U8X16_TY),
    "i32x4_splat": ((I32_TY,), I32X4_TY),
    "i32x4_add": ((I32X4_TY, I32X4_TY), I32X4_TY),
    "i32x4_sub": ((I32X4_TY, I32X4_TY), I32X4_TY),
    "i32x4_mul": ((I32X4_TY, I32X4_TY), I32X4_TY),
    "i32x4_hsum": ((I32X4_TY,), I32_TY),
    "u32x4_splat": ((U32_TY,), U32X4_TY),
    "u32x4_add": ((U32X4_TY, U32X4_TY), U32X4_TY),
    "u32x4_xor": ((U32X4_TY, U32X4_TY), U32X4_TY),
    "u32x4_and": ((U32X4_TY, U32X4_TY), U32X4_TY),
    "u32x4_hsum": ((U32X4_TY,), U32_TY),
    "u32x4_div_const": ((U32X4_TY, U32_TY), U32X4_TY),
    "u32x4_mod_const": ((U32X4_TY, U32_TY), U32X4_TY),
    "f32x4_splat": ((F32_TY,), F32X4_TY),
    "f32x4_add": ((F32X4_TY, F32X4_TY), F32X4_TY),
    "f32x4_sub": ((F32X4_TY, F32X4_TY), F32X4_TY),
    "f32x4_mul": ((F32X4_TY, F32X4_TY), F32X4_TY),
    "f32x4_fma": ((F32X4_TY, F32X4_TY, F32X4_TY), F32X4_TY),
    "f32x4_hsum": ((F32X4_TY,), F32_TY),
    "f32x4_select": ((U32X4_TY, F32X4_TY, F32X4_TY), F32X4_TY),
    "u8x32_splat": ((U8_TY,), U8X32_TY),
    "u8x32_and": ((U8X32_TY, U8X32_TY), U8X32_TY),
    "u8x32_or": ((U8X32_TY, U8X32_TY), U8X32_TY),
    "u8x32_xor": ((U8X32_TY, U8X32_TY), U8X32_TY),
    "u8x32_add": ((U8X32_TY, U8X32_TY), U8X32_TY),
    "u8x32_shr4": ((U8X32_TY,), U8X32_TY),
    "u8x32_tbl": ((U8X16_TY, U8X32_TY), U8X32_TY),
    "u8x32_tbl32": ((U8X32_TY, U8X32_TY), U8X32_TY),
    "u8x32_eq": ((U8X32_TY, U8X32_TY), U8X32_TY),
    "u8x32_movemask": ((U8X32_TY,), U32_TY),
    "u8x16_eq": ((U8X16_TY, U8X16_TY), U8X16_TY),
    "u8x16_movemask": ((U8X16_TY,), U32_TY),
    "u64_trailing_zeros": ((U64_TY,), U32_TY),
    "u64_mul_hi": ((U64_TY, U64_TY), U64_TY),
    "f32x8_splat": ((F32_TY,), F32X8_TY),
    "f32x8_add": ((F32X8_TY, F32X8_TY), F32X8_TY),
    "f32x8_sub": ((F32X8_TY, F32X8_TY), F32X8_TY),
    "f32x8_mul": ((F32X8_TY, F32X8_TY), F32X8_TY),
    "f32x8_fma": ((F32X8_TY, F32X8_TY, F32X8_TY), F32X8_TY),
    "f32x8_hsum": ((F32X8_TY,), F32_TY),
    "i32x8_splat": ((I32_TY,), I32X8_TY),
    "i32x8_add": ((I32X8_TY, I32X8_TY), I32X8_TY),
    "i32x8_sub": ((I32X8_TY, I32X8_TY), I32X8_TY),
    "i32x8_mul": ((I32X8_TY, I32X8_TY), I32X8_TY),
    "i32x8_hsum": ((I32X8_TY,), I32_TY),
    "u32x8_splat": ((U32_TY,), U32X8_TY),
    "u32x8_add": ((U32X8_TY, U32X8_TY), U32X8_TY),
    "u32x8_and": ((U32X8_TY, U32X8_TY), U32X8_TY),
    "u32x8_or": ((U32X8_TY, U32X8_TY), U32X8_TY),
    "u32x8_xor": ((U32X8_TY, U32X8_TY), U32X8_TY),
    "u32x8_hsum": ((U32X8_TY,), U32_TY),
    "u32x8_div_const": ((U32X8_TY, U32_TY), U32X8_TY),
    "u32x8_mod_const": ((U32X8_TY, U32_TY), U32X8_TY),
}

_SIMD_VEC_SCALAR: Dict[str, Type] = {
    "u8x16": U8_TY,
    "i32x4": I32_TY,
    "u32x4": U32_TY,
    "f32x4": F32_TY,
    "u8x32": U8_TY,
    "i32x8": I32_TY,
    "u32x8": U32_TY,
    "f32x8": F32_TY,
}

_SIMD_VEC_BINOPS: Dict[Tuple[str, str], str] = {
    ("u8x16", "+"): "zc_rt_u8x16_add",
    ("u8x16", "&"): "zc_rt_u8x16_and",
    ("u8x16", "|"): "zc_rt_u8x16_or",
    ("u8x16", "^"): "zc_rt_u8x16_xor",
    ("i32x4", "+"): "zc_rt_i32x4_add",
    ("i32x4", "-"): "zc_rt_i32x4_sub",
    ("i32x4", "*"): "zc_rt_i32x4_mul",
    ("u32x4", "+"): "zc_rt_u32x4_add",
    ("u32x4", "&"): "zc_rt_u32x4_and",
    ("u32x4", "^"): "zc_rt_u32x4_xor",
    ("f32x4", "+"): "zc_rt_f32x4_add",
    ("f32x4", "-"): "zc_rt_f32x4_sub",
    ("f32x4", "*"): "zc_rt_f32x4_mul",
    ("u8x32", "+"): "zc_rt_u8x32_add",
    ("u8x32", "&"): "zc_rt_u8x32_and",
    ("u8x32", "|"): "zc_rt_u8x32_or",
    ("u8x32", "^"): "zc_rt_u8x32_xor",
    ("i32x8", "+"): "zc_rt_i32x8_add",
    ("i32x8", "-"): "zc_rt_i32x8_sub",
    ("i32x8", "*"): "zc_rt_i32x8_mul",
    ("u32x8", "+"): "zc_rt_u32x8_add",
    ("u32x8", "&"): "zc_rt_u32x8_and",
    ("u32x8", "|"): "zc_rt_u32x8_or",
    ("u32x8", "^"): "zc_rt_u32x8_xor",
    ("f32x8", "+"): "zc_rt_f32x8_add",
    ("f32x8", "-"): "zc_rt_f32x8_sub",
    ("f32x8", "*"): "zc_rt_f32x8_mul",
}

_SIMD_VEC_LANES: Dict[str, Tuple[int, str, Type]] = {
    "u8x16": (16, "uint8_t", U8_TY),
    "i32x4": (4, "int32_t", I32_TY),
    "u32x4": (4, "uint32_t", U32_TY),
    "f32x4": (4, "float", F32_TY),
    "u8x32": (32, "uint8_t", U8_TY),
    "i32x8": (8, "int32_t", I32_TY),
    "u32x8": (8, "uint32_t", U32_TY),
    "f32x8": (8, "float", F32_TY),
}

# Explicit narrowing/safe integer conversions: name -> (mode, target_ty, is_signed, lo, hi, c_type)
_EXPLICIT_CAST_BUILTINS: Dict[str, Tuple[str, Type, bool, int, int, str]] = {
    "sat_u8": ("sat", U8_TY, False, 0, 255, "uint8_t"),
    "sat_i8": ("sat", PrimTy("i8"), True, -128, 127, "int8_t"),
    "sat_u16": ("sat", U16_TY, False, 0, 65535, "uint16_t"),
    "sat_i16": ("sat", PrimTy("i16"), True, -32768, 32767, "int16_t"),
    "sat_u32": ("sat", U32_TY, False, 0, 4294967295, "uint32_t"),
    "sat_i32": ("sat", I32_TY, True, -2147483648, 2147483647, "int32_t"),
    "wrap_u8": ("wrap", U8_TY, False, 0, 255, "uint8_t"),
    "wrap_u16": ("wrap", U16_TY, False, 0, 65535, "uint16_t"),
    "wrap_u32": ("wrap", U32_TY, False, 0, 4294967295, "uint32_t"),
    "try_u8": ("try", U8_TY, False, 0, 255, "uint8_t"),
    "try_i8": ("try", PrimTy("i8"), True, -128, 127, "int8_t"),
    "try_u16": ("try", U16_TY, False, 0, 65535, "uint16_t"),
    "try_i16": ("try", PrimTy("i16"), True, -32768, 32767, "int16_t"),
    "try_u32": ("try", U32_TY, False, 0, 4294967295, "uint32_t"),
    "try_i32": ("try", I32_TY, True, -2147483648, 2147483647, "int32_t"),
}

_WIRE_READ_BUILTINS: Dict[str, Type] = {
    "read_u16_le": U16_TY,
    "read_u32_le": U32_TY,
    "read_u64_le": U64_TY,
    "read_i64_le": I64_TY,
    "read_u16_be": U16_TY,
    "read_u32_be": U32_TY,
    "read_u64_be": U64_TY,
    "read_i64_be": I64_TY,
}

_WIRE_WRITE_BUILTINS: Dict[str, Type] = {
    "write_u16_le": U16_TY,
    "write_u32_le": U32_TY,
    "write_u64_le": U64_TY,
    "write_i64_le": I64_TY,
    "write_u16_be": U16_TY,
    "write_u32_be": U32_TY,
    "write_u64_be": U64_TY,
    "write_i64_be": I64_TY,
}

# What `run_until_idle` calls for each `#[task]` (written by `zclang.tasks`).
_TASK_PARTS = ("__step", "__due", "__rearm", "__watch")

_MMU_LD_BUILTINS: Dict[str, Type] = {
    "mmu_ld_u8": U8_TY,
    "mmu_ld_u16": U16_TY,
    "mmu_ld_u32": U32_TY,
    "mmu_ld_u64": U64_TY,
    "mmu_ld_f32": F32_TY,
    "mmu_ld_f64": F64_TY,
}

_MMU_ST_BUILTINS: Dict[str, Type] = {
    "mmu_st_u8": U8_TY,
    "mmu_st_u16": U16_TY,
    "mmu_st_u32": U32_TY,
    "mmu_st_u64": U64_TY,
    "mmu_st_f32": F32_TY,
    "mmu_st_f64": F64_TY,
}

_RESERVED_BUILTIN_NAMES = frozenset(
    {
        "Some",
        "None",
        "Ok",
        "Err",
        "len",
        "cap",
        "push",
        "pop",
        "get",
        "set",
        "send",
        "recv",
        "try_send",
        "try_recv",
        "as_ptr",
        "zeroed",
        "as_bytes_ptr",
        "as_mut_bytes_ptr",
        "slice",
        "mut_slice",
        "parallel",
        "region",
        "select",
        "min",
        "max",
        "clamp",
        "abs",
        "raw_read",
        "raw_write",
        "volatile_read",
        "volatile_write",
        "addr_of",
        "asm",
        "asm_volatile",
        "asm_out",
        "asm_mem",
        "asm_in",
        "asm_clobber",
        "ptr_add",
        "mmu_arena_init",
        "mmu_arena_init_sized",
        "mmu_arena_close",
        "mmu_arena_grow_heap",
        "mmu_trap",
        "mmu_memcpy",
        "mmu_memmove",
        "mmu_bytecopy",
        "mmu_memset",
        "mmu_memcmp",
        "mmu_meta_ld_u32",
        "mmu_meta_st_u32",
        "mmu_meta_ld_u64",
        "mmu_meta_st_u64",
        "mmu_check_zero",
        "mmu_match_u8",
        "mmu_chacha20_xor",
        "f64_to_bits",
        "f64_from_bits",
        "popcount_u64",
        "ctz_u64",
        "clz_u64",
        "mulhi_u64",
        "has_hw_crc32_ieee",
        "crc32_ieee_u64",
        "crc32_ieee_u8",
        "raw_slice",
        "sizeof",
        "magic_div_u32_buf",
        "magic_mod_u32_buf",
    }
    | set(_SIMD_LOAD_BUILTINS.keys())
    | set(_SIMD_STORE_BUILTINS.keys())
    | set(_SIMD_PURE_BUILTINS.keys())
    | set(_WIRE_READ_BUILTINS.keys())
    | set(_WIRE_WRITE_BUILTINS.keys())
)


CAPABILITIES = ("fs", "net", "time", "env", "stdin", "stdout", "ffi")

# The C functions the standard library declares, by prefix. None: memory or pure computation.
_EXTERN_PREFIX_CAPS: Tuple[Tuple[str, Optional[str]], ...] = (
    ("zc_std_nvme_gpu_sram_stride", None),
    ("zc_std_nvme_little_law_depth", None),
    ("zc_std_nvme_", "fs"),
    ("zc_std_mmap_", "fs"),
    ("zc_std_fs_", "fs"),
    ("zc_std_udp_", "net"),
    ("zc_std_tcp_", "net"),
    ("zc_std_net_", "net"),
    ("zc_std_uring_", "net"),
    ("zc_std_umem_", "net"),
    ("zc_std_af_xdp_", "net"),
    ("zc_std_time_", "time"),
    ("zc_task_", "time"),  # the wait point of `#[task]` (csrc/zc_task.h)
    ("zc_std_now_", "time"),
    ("zc_std_env_", "env"),
    ("zc_std_cpu_", "env"),
    ("zc_std_pin_", "env"),
    ("zc_std_stdin_", "stdin"),
    ("zc_std_stdout_", "stdout"),
    ("zc_std_stderr_", "stdout"),
    ("zc_std_print_", "stdout"),
    ("zc_std_arena_", None),
    ("zc_std_vvec_", None),
    ("zc_std_col_", None),
    ("zc_std_ordset_", None),
    ("zc_std_ordmap_", None),
    ("zc_std_ordset_", None),
    ("zc_std_ordmap_", None),
    ("zc_std_tape_", None),
    ("zc_std_smap_", None),
    ("zc_std_csr_", None),
    ("zc_std_tbuf_", None),
    ("zc_std_seqlock_", None),
)

# C functions that only compute or move memory.
_PURE_EXTERNS = frozenset(
    name + suffix
    for name in (
        "sqrt cbrt exp exp2 log log2 log10 pow sin cos tan asin acos atan atan2 sinh cosh tanh "
        "fabs floor ceil round trunc fmod fmin fmax fma hypot"
    ).split()
    for suffix in ("", "f")
) | frozenset(("memcpy", "memmove", "memset", "memcmp", "strlen"))


def view_where_terms(expr: Expr) -> List[Expr]:
    """The `and` terms of a view's `where`."""
    if isinstance(expr, BinExpr) and expr.op in ("and", "&&"):
        return view_where_terms(expr.left) + view_where_terms(expr.right)
    return [expr]


def _extern_capability(name: str) -> Optional[str]:
    """Capability a call to the C function `name` needs, or None for pure ones."""
    if name in _PURE_EXTERNS:
        return None
    for prefix, cap in _EXTERN_PREFIX_CAPS:
        if name.startswith(prefix):
            return cap
    return "ffi"


@dataclass(frozen=True)
class HoleInfo:
    """Rich context captured at a typed hole (`_?`, `hole()`, `synth()`)."""

    hole_expr: HoleExpr
    name: Optional[str]
    is_synth: bool
    span: SourceSpan
    expected_type: Optional[Type]
    enclosing_fn: str
    enclosing_fn_node: Optional[FnDef]
    in_scope: Tuple[Tuple[str, Type, bool], ...]
    path_guards: Tuple[Tuple[Expr, bool], ...]
    requires: Tuple[Expr, ...]
    ensures: Tuple[Expr, ...]
    invariants: Tuple[Expr, ...]
    for_bounds: Tuple[Tuple[str, Expr, Expr, bool], ...]
    const_bounds: Tuple[Tuple[str, Optional[int], Optional[int]], ...]


@dataclass(frozen=True)
class _VarBinding:
    name: str
    ty: Type
    is_mut: bool
    mult: Optional[Mult]
    span: SourceSpan
    var_id: int = 0
    decl_span: Optional[SourceSpan] = None
    track_unused: bool = False


@dataclass
class _BlockYieldFrame:
    block_id: int
    label: Optional[str]
    expected: Optional[Type]
    yield_types: List[Tuple[Type, SourceSpan]]
    block_span: SourceSpan


def _edit_distance(a: str, b: str) -> int:
    """Exact Levenshtein edit distance (stdlib-only, deterministic)."""
    if a == b:
        return 0
    la, lb = len(a), len(b)
    if la == 0:
        return lb
    if lb == 0:
        return la
    prev = list(range(lb + 1))
    for i, ca in enumerate(a, start=1):
        curr = [i] + [0] * lb
        for j, cb in enumerate(b, start=1):
            cost = 0 if ca == cb else 1
            curr[j] = min(prev[j] + 1, curr[j - 1] + 1, prev[j - 1] + cost)
        prev = curr
    return prev[lb]


def _rank_fuzzy_candidates(
    target: str,
    candidates: Sequence[Tuple[str, Optional[Type], Optional[SourceSpan]]],
    *,
    expected_ty: Optional[Type] = None,
) -> List[Tuple[str, Optional[Type], Optional[SourceSpan], int]]:
    """Rank in-scope / member candidates by type compatibility and Levenshtein distance."""
    if not target:
        return []
    max_dist = 1 if len(target) <= 2 else (2 if len(target) <= 5 else 3)
    scored: List[Tuple[Tuple[int, int, int, str], Tuple[str, Optional[Type], Optional[SourceSpan], int]]] = []
    seen: Set[str] = set()
    for cname, cty, cspan in candidates:
        if cname == target or cname in seen:
            continue
        seen.add(cname)
        d = _edit_distance(target.lower(), cname.lower())
        if d > max_dist:
            continue
        ty_penalty = (
            0
            if (
                expected_ty is not None
                and not is_error_type(expected_ty)
                and cty is not None
                and cty == expected_ty
            )
            else 1
        )
        scored.append(
            ((ty_penalty, d, abs(len(cname) - len(target)), cname), (cname, cty, cspan, d))
        )
    scored.sort(key=lambda item: item[0])
    return [item[1] for item in scored]


# ---------------------------------------------------------------------------
# Maranget Pattern-Matrix Exhaustiveness & Reachability
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class _MPatWild:
    pass


@dataclass(frozen=True)
class _MPatCtor:
    ctor_key: Union[str, bool, int, Tuple[Any, ...]]
    subpats: Tuple["_MPat", ...]


_MPat = Union[_MPatWild, _MPatCtor]
_WILD = _MPatWild()


class _MarangetChecker:
    """Exact Maranget pattern-matrix usefulness/exhaustiveness checker (`E2003`, `W2001`)."""

    def __init__(
        self,
        enums: Dict[str, EnumDefInfo],
        varpat_ctors: Dict[int, VarPatCtorInfo],
    ) -> None:
        self.enums = enums
        self.varpat_ctors = varpat_ctors

    def convert_pattern(self, pat: Pattern, ty: Type) -> _MPat:
        if isinstance(pat, WildcardPat):
            return _WILD
        if isinstance(pat, VarPat):
            nid = id(pat)
            if nid in self.varpat_ctors:
                info = self.varpat_ctors[nid]
                return _MPatCtor(info.ctor_name, ())
            return _WILD
        if isinstance(pat, LitPat):
            if pat.kind == "bool":
                return _MPatCtor(bool(pat.value), ())
            return _MPatCtor(int(pat.value), ())
        if isinstance(pat, RangePat):
            return _MPatCtor(("range", int(pat.start.value), int(pat.end.value), pat.inclusive), ())
        if isinstance(pat, TuplePat):
            assert isinstance(ty, TupleTy)
            subs = tuple(
                self.convert_pattern(sub_p, sub_t)
                for sub_p, sub_t in zip(pat.elems, ty.elems)
            )
            return _MPatCtor("tuple", subs)
        if isinstance(pat, CtorPat):
            if isinstance(ty, OptionTy):
                if pat.ctor_name == "Some":
                    return _MPatCtor("Some", (self.convert_pattern(pat.args[0], ty.elem),))
                return _MPatCtor("None", ())
            if isinstance(ty, ResultTy):
                if pat.ctor_name == "Ok":
                    return _MPatCtor("Ok", (self.convert_pattern(pat.args[0], ty.ok),))
                return _MPatCtor("Err", (self.convert_pattern(pat.args[0], ty.err),))
            assert isinstance(ty, EnumTy)
            einfo = self.enums[ty.name]
            vinfo = einfo.variant_map[pat.ctor_name]
            subs = tuple(
                self.convert_pattern(sub_p, sub_t)
                for sub_p, sub_t in zip(pat.args, vinfo.payload_types)
            )
            return _MPatCtor(pat.ctor_name, subs)
        return _WILD

    def _finite_ctors(
        self, ty: Type
    ) -> Optional[List[Tuple[Union[str, bool], Tuple[Type, ...]]]]:
        if isinstance(ty, EnumTy) and ty.name in self.enums:
            einfo = self.enums[ty.name]
            return [(v.name, v.payload_types) for v in einfo.variants]
        if isinstance(ty, OptionTy):
            return [("Some", (ty.elem,)), ("None", ())]
        if isinstance(ty, ResultTy):
            return [("Ok", (ty.ok,)), ("Err", (ty.err,))]
        if ty == BOOL_TY:
            return [(True, ()), (False, ())]
        if isinstance(ty, TupleTy):
            return [("tuple", ty.elems)]
        return None

    def _specialize_row(
        self,
        row: Tuple[_MPat, ...],
        ctor_key: Union[str, bool, int],
        arity: int,
    ) -> Optional[Tuple[_MPat, ...]]:
        head, tail = row[0], row[1:]
        if isinstance(head, _MPatWild):
            return (_WILD,) * arity + tail
        if head.ctor_key == ctor_key:
            return head.subpats + tail
        return None

    def _specialize_matrix(
        self,
        matrix: List[Tuple[_MPat, ...]],
        ctor_key: Union[str, bool, int],
        arity: int,
    ) -> List[Tuple[_MPat, ...]]:
        res: List[Tuple[_MPat, ...]] = []
        for row in matrix:
            srow = self._specialize_row(row, ctor_key, arity)
            if srow is not None:
                res.append(srow)
        return res

    def _default_matrix(
        self, matrix: List[Tuple[_MPat, ...]]
    ) -> List[Tuple[_MPat, ...]]:
        return [row[1:] for row in matrix if isinstance(row[0], _MPatWild)]

    def is_useful(
        self,
        matrix: List[Tuple[_MPat, ...]],
        vec: Tuple[_MPat, ...],
        col_types: Tuple[Type, ...],
    ) -> bool:
        """Maranget's `U(P, q)` predicate: True iff pattern vector `vec` is not covered by `matrix`."""
        if not col_types:
            return len(matrix) == 0
        if not matrix:
            return True

        t0 = col_types[0]
        rest_types = col_types[1:]
        p0 = vec[0]
        p_rest = vec[1:]

        finite = self._finite_ctors(t0)

        if isinstance(p0, _MPatCtor):
            arity = len(p0.subpats)
            arg_types: Tuple[Type, ...] = ()
            if finite is not None:
                for ck, pts in finite:
                    if ck == p0.ctor_key:
                        arg_types = pts
                        break
            spec_m = self._specialize_matrix(matrix, p0.ctor_key, arity)
            return self.is_useful(spec_m, p0.subpats + p_rest, arg_types + rest_types)

        # p0 is _MPatWild
        if finite is not None:
            present = {
                row[0].ctor_key
                for row in matrix
                if isinstance(row[0], _MPatCtor)
            }
            all_present = all(ck in present for ck, _ in finite)
            if all_present:
                for ck, pts in finite:
                    spec_m = self._specialize_matrix(matrix, ck, len(pts))
                    if self.is_useful(
                        spec_m, (_WILD,) * len(pts) + p_rest, pts + rest_types
                    ):
                        return True
                return False
            def_m = self._default_matrix(matrix)
            return self.is_useful(def_m, p_rest, rest_types)

        # Infinite signature (integers, etc.)
        def_m = self._default_matrix(matrix)
        return self.is_useful(def_m, p_rest, rest_types)

    def _format_ctor(
        self, ty: Type, ctor_key: Union[str, bool, int], sub_strs: Tuple[str, ...]
    ) -> str:
        if isinstance(ty, EnumTy):
            if sub_strs:
                return f"{ty.name}::{ctor_key}({', '.join(sub_strs)})"
            return f"{ty.name}::{ctor_key}"
        if isinstance(ty, OptionTy):
            if ctor_key == "Some":
                return f"Some({sub_strs[0]})"
            return "None"
        if isinstance(ty, ResultTy):
            return f"{ctor_key}({sub_strs[0]})"
        if ty == BOOL_TY:
            return "true" if ctor_key else "false"
        if isinstance(ty, TupleTy):
            return "(" + ", ".join(sub_strs) + ")"
        return str(ctor_key)

    def find_missing_witnesses(
        self,
        matrix: List[Tuple[_MPat, ...]],
        col_types: Tuple[Type, ...],
        limit: int = 8,
    ) -> List[Tuple[str, ...]]:
        """Return concrete missing pattern witness tuples if `matrix` is non-exhaustive."""
        if not col_types:
            return [()] if not matrix else []

        t0 = col_types[0]
        rest_types = col_types[1:]
        finite = self._finite_ctors(t0)

        if not matrix:
            if finite is not None:
                out: List[Tuple[str, ...]] = []
                for ck, pts in finite:
                    head_str = self._format_ctor(t0, ck, tuple("_" for _ in pts))
                    out.append((head_str,) + tuple("_" for _ in rest_types))
                    if len(out) >= limit:
                        break
                return out
            return [("_",) + tuple("_" for _ in rest_types)]

        if finite is not None:
            present = {
                row[0].ctor_key
                for row in matrix
                if isinstance(row[0], _MPatCtor)
            }
            missing_ctors = [(ck, pts) for ck, pts in finite if ck not in present]
            if not missing_ctors:
                out = []
                for ck, pts in finite:
                    spec_m = self._specialize_matrix(matrix, ck, len(pts))
                    sub_wits = self.find_missing_witnesses(
                        spec_m, pts + rest_types, limit=limit - len(out)
                    )
                    for sw in sub_wits:
                        head_str = self._format_ctor(t0, ck, sw[: len(pts)])
                        out.append((head_str,) + sw[len(pts) :])
                        if len(out) >= limit:
                            return out
                return out
            def_m = self._default_matrix(matrix)
            rest_wits = self.find_missing_witnesses(def_m, rest_types, limit=1)
            if not rest_wits:
                return []
            rw = rest_wits[0]
            out = []
            for ck, pts in missing_ctors:
                head_str = self._format_ctor(t0, ck, tuple("_" for _ in pts))
                out.append((head_str,) + rw)
                if len(out) >= limit:
                    break
            return out

        # Infinite type (e.g. integers)
        def_m = self._default_matrix(matrix)
        rest_wits = self.find_missing_witnesses(def_m, rest_types, limit=limit)
        return [("_",) + rw for rw in rest_wits]


# ---------------------------------------------------------------------------
# Guard-Sensitive Exclusivity State (`E2012` Flow-Sensitive Distinctness)
# ---------------------------------------------------------------------------


class _BranchGuardState:
    """Flow-sensitive exact integer comparison facts for guard-sensitive `E2012`."""

    def __init__(self) -> None:
        self.neq_pairs: Set[Tuple[int, int]] = set()
        self.lt_edges: Set[Tuple[int, int]] = set()
        self.le_edges: Set[Tuple[int, int]] = set()
        self.const_neq: Set[Tuple[int, int]] = set()
        self.const_bounds: Dict[int, Tuple[Optional[int], Optional[int]]] = {}
        self.var_eq_affine: Dict[int, Tuple[int, int]] = {}

    def copy(self) -> _BranchGuardState:
        g = _BranchGuardState()
        g.neq_pairs = set(self.neq_pairs)
        g.lt_edges = set(self.lt_edges)
        g.le_edges = set(self.le_edges)
        g.const_neq = set(self.const_neq)
        g.const_bounds = dict(self.const_bounds)
        g.var_eq_affine = dict(self.var_eq_affine)
        return g

    def invalidate_var(self, vid: int) -> None:
        self.neq_pairs = {p for p in self.neq_pairs if vid not in p}
        self.lt_edges = {e for e in self.lt_edges if vid not in e}
        self.le_edges = {e for e in self.le_edges if vid not in e}
        self.const_neq = {p for p in self.const_neq if p[0] != vid}
        self.const_bounds.pop(vid, None)
        self.var_eq_affine.pop(vid, None)
        for k in [k for k, (base_v, _) in self.var_eq_affine.items() if base_v == vid]:
            self.var_eq_affine.pop(k, None)

    def add_neq(self, a: int, b: int) -> None:
        if a != b:
            self.neq_pairs.add((a, b) if a < b else (b, a))

    def add_lt(self, a: int, b: int) -> None:
        if a != b:
            self.lt_edges.add((a, b))
            self.le_edges.add((a, b))
            self.add_neq(a, b)

    def add_le(self, a: int, b: int) -> None:
        if a != b:
            self.le_edges.add((a, b))

    def add_const_neq(self, v: int, c: int) -> None:
        self.const_neq.add((v, c))

    def refine_const_bound(self, v: int, lo: Optional[int], hi: Optional[int]) -> None:
        cur_lo, cur_hi = self.const_bounds.get(v, (None, None))
        new_lo = lo if cur_lo is None else (cur_lo if lo is None else max(cur_lo, lo))
        new_hi = hi if cur_hi is None else (cur_hi if hi is None else min(cur_hi, hi))
        self.const_bounds[v] = (new_lo, new_hi)

    def is_lt(self, a: int, b: int) -> bool:
        """Return True iff `a < b` is implied by transitive closure of `lt_edges` & `le_edges`."""
        if a == b:
            return False
        if (a, b) in self.lt_edges:
            return True
        # BFS over (node, used_strict)
        visited: Set[Tuple[int, bool]] = {(a, False)}
        queue: List[Tuple[int, bool]] = [(a, False)]
        while queue:
            u, strict = queue.pop(0)
            for x, y in self.lt_edges:
                if x == u:
                    if y == b:
                        return True
                    st = (y, True)
                    if st not in visited:
                        visited.add(st)
                        queue.append(st)
            for x, y in self.le_edges:
                if x == u:
                    if y == b and strict:
                        return True
                    st = (y, strict)
                    if st not in visited:
                        visited.add(st)
                        queue.append(st)
        return False

    def is_le(self, a: int, b: int) -> bool:
        """Return True iff `a <= b` is implied by `lt_edges` / `le_edges`."""
        if a == b:
            return True
        if (a, b) in self.le_edges or (a, b) in self.lt_edges:
            return True
        visited: Set[int] = {a}
        queue: List[int] = [a]
        while queue:
            u = queue.pop(0)
            for x, y in self.le_edges:
                if x == u and y not in visited:
                    if y == b:
                        return True
                    visited.add(y)
                    queue.append(y)
        return False

    def are_vars_distinct(self, a: int, b: int) -> bool:
        if a == b:
            return False
        pair = (a, b) if a < b else (b, a)
        if pair in self.neq_pairs:
            return True
        if self.is_lt(a, b) or self.is_lt(b, a):
            return True
        ba = self.const_bounds.get(a)
        bb = self.const_bounds.get(b)
        if ba is not None and bb is not None:
            if ba[1] is not None and bb[0] is not None and ba[1] < bb[0]:
                return True
            if bb[1] is not None and ba[0] is not None and bb[1] < ba[0]:
                return True
        return False


# ---------------------------------------------------------------------------
# Type Checker Implementation
# ---------------------------------------------------------------------------


_LINK_SECTION_RE = re.compile(r"^[A-Za-z0-9_.$@-]+$")


# Attributes that promise or restrict something, and every other attribute the compiler reads.
_CHECKED_ATTRS = ("caps", "deterministic", "sandbox", "ram_budget", "aara", "may_not_end")
_KNOWN_ATTRS = frozenset(_CHECKED_ATTRS) | {
    "gpu_kernel", "link_section", "memo", "memo_ring", "storage", "task", "weak", "wire",
    "no_fuse", "repr", "inline", "noinline", "always_inline", "pymodule", "no_mangle", "must_use", "derive",
}

class TypeChecker:
    """Bidirectional type checker and static validator for ZcLang."""

    def __init__(self, prog: Program, path_caps: Sequence[Tuple[str, Path, FrozenSet[str]]] = ()) -> None:
        self.prog = prog
        self.path_caps = path_caps  # `[caps]` of zc.toml: (key, resolved path, capabilities)
        self.fn_value_refs: Dict[int, FnDef] = {}  # function names used as values
        self.enums: Dict[str, EnumDefInfo] = {}
        self.structs: Dict[str, StructDefInfo] = {}
        self.flags: Dict[str, FlagsDefInfo] = {}
        self.opaques: Dict[str, OpaqueDefInfo] = {}
        self.consts: Dict[str, ConstDefInfo] = {}
        self.statics: Dict[str, Tuple[Type, StaticDef]] = {}
        self._static_vids: Set[int] = set()
        self.extern_fns: Dict[str, ExternFnInfo] = {}
        self.fns: Dict[str, FnTypeInfo] = {}
        self.expr_types: Dict[int, Type] = {}
        self.pat_types: Dict[int, Type] = {}
        self.bind_types: Dict[int, Type] = {}
        self.varpat_ctors: Dict[int, VarPatCtorInfo] = {}
        self.ident_ctors: Dict[int, VarPatCtorInfo] = {}
        self.call_targets: Dict[int, CallTargetInfo] = {}
        self.cond_opt_unwraps: Dict[int, Type] = {}
        self.sizeof_types: Dict[int, Type] = {}
        self.flags_member_refs: Dict[int, Tuple[str, str, int]] = {}
        self.array_init_plans: Dict[int, ArrayInitPlan] = {}
        self.block_yield_targets: Dict[int, int] = {}
        self.block_has_yields: Set[int] = set()
        self.wire_structs: Dict[str, WireStructInfo] = {}
        self.gpu_loops: Dict[int, GpuLoopMeta] = {}
        self.tables: Dict[str, TableDefInfo] = {}
        self.incremental_views: Dict[str, IncrementalViewInfo] = {}
        self.phases: Dict[str, PhaseInfo] = {}
        self.for_each_info: Dict[int, ForEachInfo] = {}
        self.run_phases_calls: Dict[int, RunPhasesInfo] = {}
        self._ahead_sites: List[Tuple[CallExpr, List[Tuple[str, Type]]]] = []
        self.phase_fns: List[FnDef] = []
        self._until_idle_sites: List[CallExpr] = []
        self.table_apply_calls: Dict[int, TableApplyInfo] = {}
        self.table_move_state_calls: Dict[int, Tuple[str, str, str, Tuple[str, ...]]] = {}
        self.warnings: List[Diagnostic] = []
        self.errors: ErrorCollector = ErrorCollector(max_errors=50)
        self.holes: List[HoleInfo] = []

        self._scopes: List[Dict[str, _VarBinding]] = []
        self._current_return_type: Type = UNIT_TY
        self._current_fn_name: str = ""
        # Table accesses of each function body, so that a phase answers for what it calls.
        self._fn_table_effects: Dict[str, Set[Tuple[str, str, str, str]]] = {}
        self._phase_used_reads: Dict[str, Set[Tuple[str, str, str]]] = {}
        self._phase_traits: Dict[str, PhaseTraits] = {}
        self._current_fn_node: Optional[FnDef] = None
        self._current_fn_ret_span: Optional[SourceSpan] = None
        self._active_path_guards: List[Tuple[Expr, bool]] = []
        self._active_invariants: List[Expr] = []
        self._active_for_bounds: List[Tuple[str, Expr, Expr, bool]] = []
        self._in_extern_arg: bool = False
        self._loop_labels: List[Optional[str]] = []
        # Written bounds of the `par for` being checked, for narrowing casts of its index
        self._par_range: Optional[Tuple[int, int]] = None
        # `par for`, `par reduce` and `parallel` met so far, for `_check_par_effects`
        self._par_sites: Dict[int, Tuple[str, Any]] = {}
        self._block_frames: List[_BlockYieldFrame] = []
        self._raw_depth: int = 0
        self._strict_pub_modules: Set[str] = set()
        self._next_var_id: int = 1
        self._assigned: Set[int] = set()
        self._used_vars: Set[int] = set()
        self._slice_alias_roots: Dict[int, str] = {}
        self._slice_alias_has_offset: Set[int] = set()
        self._missing_branch_spans: Dict[int, SourceSpan] = {}
        self._cf_diverged: bool = False
        self._cf_escaped_targets: Set[Optional[int]] = set()
        self._expected_hint_ty: Optional[Type] = None
        self._branch_guards: _BranchGuardState = _BranchGuardState()
        self._active_phase: Optional[PhaseInfo] = None
        self._active_phase_reads: Set[Tuple[str, str, str]] = set()
        self._active_phase_writes: Set[Tuple[str, str, str]] = set()
        self._active_phase_transitions: Set[Tuple[str, str, str]] = set()
        self._row_field_guards: List[Expr] = []

    def _resolve_te(
        self, texpr: TypeExpr, *, allow_void: bool = False, allow_ref: bool = False
    ) -> Type:
        if allow_ref and isinstance(texpr, RefType) and isinstance(texpr.elem, NamedType):
            if texpr.elem.name == "Snapshot" and "Snapshot" not in self.structs:
                return self._resolve_te(texpr.elem)
        if (
            isinstance(texpr, NamedType)
            and texpr.name == "Snapshot"
            and texpr.name not in self.structs
            and len(texpr.type_args) == 1
            and isinstance(texpr.type_args[0], NamedType)
            and texpr.type_args[0].name in self.tables
        ):
            # `Snapshot<T>`: lets a snapshot be handed to a phase.
            return TableSnapshotTy(texpr.type_args[0].name)
        return resolve_type_expr(
            texpr,
            self.enums,
            self.structs,
            opaques=self.opaques,
            flags=self.flags,
            allow_void=allow_void,
            allow_ref=allow_ref,
        )

    @staticmethod
    def _format_struct_def_summary(sinfo: StructDefInfo) -> str:
        prefix = f"{sinfo.layout} " if sinfo.layout != "auto" else ""
        fields_s = ", ".join(f"{f.name}: {f.ty.pretty()}" for f in sinfo.fields)
        return f"{prefix}struct {sinfo.name} {{ {fields_s} }}"

    @staticmethod
    def _format_flags_def_summary(finfo: FlagsDefInfo) -> str:
        members_s = ", ".join(f"{m.name} = 0x{m.value:x}" for m in finfo.members)
        return f"flags {finfo.name}: {finfo.underlying.name} {{ {members_s} }}"

    @staticmethod
    def _format_fn_sig(fn_name: str, fn_ty: FnTy, params: Optional[Tuple[ParamInfo, ...]] = None) -> str:
        if params is not None:
            p_parts = []
            for p in params:
                mut_s = "mut " if p.is_mut else ""
                p_parts.append(f"{mut_s}{p.name}: {p.ty.pretty()}")
            p_str = ", ".join(p_parts)
        else:
            p_str = ", ".join(p.pretty() for p in fn_ty.params)
        if fn_ty.return_type == UNIT_TY:
            return f"fn {fn_name}({p_str})"
        return f"fn {fn_name}({p_str}) -> {fn_ty.return_type.pretty()}"

    @staticmethod
    def _field_name_span(expr: FieldExpr) -> SourceSpan:
        end_line = expr.span.end_line
        end_col = expr.span.end_col
        start_col = max(1, end_col - len(expr.field))
        end_off = expr.span.end_offset
        start_off = max(expr.span.start_offset, end_off - len(expr.field))
        return SourceSpan(
            file=expr.span.file,
            start_line=end_line,
            start_col=start_col,
            end_line=end_line,
            end_col=end_col,
            start_offset=start_off,
            end_offset=end_off,
        )

    def _collect_symbol_candidates(
        self, *, include_vars: bool = True, include_fns: bool = True
    ) -> List[Tuple[str, Optional[Type], Optional[SourceSpan]]]:
        cands: List[Tuple[str, Optional[Type], Optional[SourceSpan]]] = []
        if include_vars:
            for scope in reversed(self._scopes):
                for b in scope.values():
                    cands.append((b.name, b.ty, b.span))
            for cname, cinfo in self.consts.items():
                cands.append((cname, cinfo.ty, cinfo.ast_node.span))
        if include_fns:
            for fname, finfo in self.fns.items():
                cands.append((fname, finfo.fn_type, finfo.ast_node.span))
            for ename, einfo in self.extern_fns.items():
                cands.append((ename, einfo.fn_type, einfo.ast_node.span))
            for sname, sinfo in self.structs.items():
                cands.append((sname, StructTy(sname), sinfo.ast_node.span))
            for bname in ("Some", "Ok", "Err", "len", "cap", "push", "pop", "get", "set", "select", "min", "max", "clamp", "abs", "slice", "mut_slice"):
                cands.append((bname, None, None))
        return cands

    def _raise_unknown_field(
        self,
        sinfo: StructDefInfo,
        field_name: str,
        error_span: SourceSpan,
        replace_span: Optional[SourceSpan] = None,
        expected_ty: Optional[Type] = None,
    ) -> None:
        cands = [(f.name, f.ty, f.ast_node.span) for f in sinfo.fields]
        ranked = _rank_fuzzy_candidates(field_name, cands, expected_ty=expected_ty)
        facts: Dict[str, Any] = {
            "receiver_type": sinfo.name,
            "field": field_name,
            "available_fields": {f.name: f.ty.pretty() for f in sinfo.fields},
            "receiver_def": self._format_struct_def_summary(sinfo),
        }
        related: List[RelatedSpan] = [
            RelatedSpan(
                sinfo.ast_node.span,
                f"struct `{sinfo.name}` defined here",
                role="definition",
            )
        ]
        fixes: List[DiagnosticFix] = []
        hint: Optional[str] = None
        if ranked:
            facts["candidates"] = [r[0] for r in ranked[:3]]
            best_name, _best_ty, best_span, _best_d = ranked[0]
            hint = f"did you mean `{best_name}`?"
            if best_span is not None:
                related.append(
                    RelatedSpan(best_span, f"similar field `{best_name}` defined here", role="context")
                )
            if replace_span is not None:
                fixes.append(
                    DiagnosticFix(
                        title=f"replace `{field_name}` with `{best_name}`",
                        edits=(TextEdit.from_span(replace_span, best_name),),
                        confidence="likely",
                    )
                )
        raise ZcError.single(
            code="E2001",
            message=f"struct `{sinfo.name}` has no field `{field_name}`",
            span=error_span,
            hint=hint,
            kind="unknown_field",
            related=tuple(related),
            facts=facts,
            fixes=tuple(fixes),
        )

    def _raise_unknown_symbol(
        self,
        name: str,
        span: SourceSpan,
        *,
        is_call: bool = False,
        expected_ty: Optional[Type] = None,
        message: Optional[str] = None,
    ) -> None:
        cands = self._collect_symbol_candidates(include_vars=not is_call, include_fns=True)
        if is_call:
            # Also include local callable variables
            for scope in reversed(self._scopes):
                for b in scope.values():
                    if isinstance(b.ty, FnTy):
                        cands.append((b.name, b.ty, b.span))
        ranked = _rank_fuzzy_candidates(name, cands, expected_ty=expected_ty)
        facts: Dict[str, Any] = {
            "symbol": name,
            "candidates": [r[0] for r in ranked[:5]],
        }
        related: List[RelatedSpan] = []
        fixes: List[DiagnosticFix] = []
        hint: Optional[str] = None
        if ranked:
            best_name, _best_ty, best_span, _best_d = ranked[0]
            hint = f"did you mean `{best_name}`?"
            if best_span is not None:
                related.append(
                    RelatedSpan(best_span, f"`{best_name}` defined here", role="definition")
                )
            fixes.append(
                DiagnosticFix(
                    title=f"replace `{name}` with `{best_name}`",
                    edits=(TextEdit.from_span(span, best_name),),
                    confidence="likely",
                )
            )
        msg = message or (
            f"undefined function or constructor `{name}`"
            if is_call
            else f"undefined identifier `{name}`"
        )
        raise ZcError.single(
            code="E2001",
            message=msg,
            span=span,
            hint=hint,
            kind="unknown_function" if is_call else "unknown_symbol",
            related=tuple(related),
            facts=facts,
            fixes=tuple(fixes),
        )

    def _make_cast_fixes(
        self, expr_span: SourceSpan, expected: Type, actual: Type
    ) -> Tuple[Tuple[DiagnosticFix, ...], Optional[str]]:
        if is_numeric_type(actual) and is_numeric_type(expected) and actual != expected:
            open_edit = TextEdit(
                file=expr_span.file,
                start_line=expr_span.start_line,
                start_col=expr_span.start_col,
                end_line=expr_span.start_line,
                end_col=expr_span.start_col,
                new_text=f"{expected.pretty()}(",
            )
            close_edit = TextEdit(
                file=expr_span.file,
                start_line=expr_span.end_line,
                start_col=expr_span.end_col,
                end_line=expr_span.end_line,
                end_col=expr_span.end_col,
                new_text=")",
            )
            return (
                (
                    DiagnosticFix(
                        title=f"cast to `{expected.pretty()}`",
                        edits=(open_edit, close_edit),
                        confidence="possible",
                    ),
                ),
                f"add an explicit cast `{expected.pretty()}(...)`",
            )
        if isinstance(actual, FlagsTy) and is_int_type(expected):
            if expected == actual.underlying:
                dot_edit = TextEdit(
                    file=expr_span.file,
                    start_line=expr_span.end_line,
                    start_col=expr_span.end_col,
                    end_line=expr_span.end_line,
                    end_col=expr_span.end_col,
                    new_text=".bits()",
                )
                return (
                    (
                        DiagnosticFix(
                            title=f"extract underlying `{expected.pretty()}` bits with `.bits()`",
                            edits=(dot_edit,),
                            confidence="likely",
                        ),
                    ),
                    f"call `.bits()` or cast with `{expected.pretty()}(...)`",
                )
        return (), None

    def _raise_type_mismatch(
        self,
        expected: Type,
        actual: Type,
        span: SourceSpan,
        *,
        message: Optional[str] = None,
        related: Tuple[RelatedSpan, ...] = (),
        extra_facts: Optional[Dict[str, Any]] = None,
    ) -> None:
        facts: Dict[str, Any] = {
            "expected_type": expected.pretty(),
            "found_type": actual.pretty(),
        }
        if extra_facts:
            facts.update(extra_facts)
        fixes, hint = self._make_cast_fixes(span, expected, actual)
        raise ZcError.single(
            code="E2001",
            message=message or f"type mismatch: expected `{expected.pretty()}`, found `{actual.pretty()}`",
            span=span,
            hint=hint,
            kind="type_mismatch",
            related=related,
            facts=facts,
            fixes=fixes,
        )

    def _raise_arity_mismatch(
        self,
        fn_name: str,
        fn_ty: FnTy,
        found_count: int,
        span: SourceSpan,
        *,
        def_span: Optional[SourceSpan] = None,
        params: Optional[Tuple[ParamInfo, ...]] = None,
    ) -> None:
        sig = self._format_fn_sig(fn_name, fn_ty, params=params)
        related: Tuple[RelatedSpan, ...] = ()
        if def_span is not None:
            related = (
                RelatedSpan(
                    def_span,
                    f"`{fn_name}` defined here with {len(fn_ty.params)} parameter(s)",
                    role="definition",
                ),
            )
        raise ZcError.single(
            code="E2001",
            message=f"`{fn_name}` expects {len(fn_ty.params)} argument(s), found {found_count}",
            span=span,
            hint=f"signature is `{sig}`",
            kind="arity_mismatch",
            related=related,
            facts={
                "callee": fn_name,
                "callee_sig": sig,
                "expected_arity": len(fn_ty.params),
                "found_arity": found_count,
            },
        )

    def _report_uninit_var(self, binding: _VarBinding, use_span: SourceSpan) -> None:
        related: List[RelatedSpan] = [
            RelatedSpan(
                binding.decl_span or binding.span,
                f"`{binding.name}` declared without initializer here",
                role="definition",
            )
        ]
        if binding.var_id in self._missing_branch_spans:
            related.append(
                RelatedSpan(
                    self._missing_branch_spans[binding.var_id],
                    f"`{binding.name}` is not assigned on this branch",
                    role="branch",
                )
            )
        fixes: List[DiagnosticFix] = []
        dspan = binding.decl_span or binding.span
        if dspan is not None:
            if is_int_type(binding.ty):
                default_val = "0"
            elif is_float_type(binding.ty):
                default_val = "0.0"
            elif binding.ty == BOOL_TY:
                default_val = "false"
            elif isinstance(binding.ty, FixedArrayTy) and is_int_type(binding.ty.elem):
                default_val = "[..0]"
            else:
                default_val = None
            if default_val is not None:
                fixes.append(
                    DiagnosticFix(
                        title=f"initialize `{binding.name}` with `{default_val}`",
                        edits=(
                            TextEdit(
                                file=dspan.file,
                                start_line=dspan.end_line,
                                start_col=dspan.end_col,
                                end_line=dspan.end_line,
                                end_col=dspan.end_col,
                                new_text=f" := {default_val}",
                            ),
                        ),
                        confidence="likely",
                    )
                )
            fixes.append(
                DiagnosticFix(
                    title=f"explicitly opt out with `:= uninit`",
                    edits=(
                        TextEdit(
                            file=dspan.file,
                            start_line=dspan.end_line,
                            start_col=dspan.end_col,
                            end_line=dspan.end_line,
                            end_col=dspan.end_col,
                            new_text=" := uninit",
                        ),
                    ),
                    confidence="possible",
                )
            )
        self.errors.error(
            code="E2015",
            message=f"use of possibly uninitialized variable `{binding.name}`",
            span=use_span,
            hint=f"initialize `{binding.name}` at declaration (`:= 0` or `:= uninit`) or assign it on all paths",
            kind="uninitialized_var",
            related=tuple(related),
            facts={
                "variable": binding.name,
                "type": binding.ty.pretty(),
            },
            fixes=tuple(fixes),
        )

    def _check_visibility(
        self, def_file: str, is_pub: bool, kind: str, name: str, use_span: SourceSpan
    ) -> None:
        if use_span.file != def_file and def_file in self._strict_pub_modules and not is_pub:
            raise ZcError.single(
                code="E2009",
                message=f"{kind} `{name}` is private to module `{def_file}`",
                span=use_span,
                hint=f"prefix `{name}` with `pub` in `{def_file}` to export it across modules",
            )

    def _check_field_visibility(
        self, sinfo: StructDefInfo, fld: StructFieldInfo, use_span: SourceSpan
    ) -> None:
        def_file = sinfo.ast_node.span.file
        if (
            use_span.file != def_file
            and (def_file in self._strict_pub_modules or sinfo.is_pub)
            and not fld.is_pub
        ):
            raise ZcError.single(
                code="E2009",
                message=f"field `{fld.name}` of struct `{sinfo.name}` is private to module `{def_file}`",
                span=use_span,
                hint=f"prefix field `{fld.name}` with `pub` to access it across modules",
            )

    def check(self) -> TypeCheckResult:
        self._collect_top_items()
        for item in self.prog.items:
            if isinstance(item, FnDef):
                try:
                    self._check_fn_def(item)
                except ZcError as exc:
                    self.errors.extend(exc.diagnostics)
            elif isinstance(item, PhaseDef):
                try:
                    self._check_phase_def(item)
                except ZcError as exc:
                    self.errors.extend(exc.diagnostics)

        self._check_phase_callee_effects()
        self.errors.raise_if_errors()
        self._check_par_effects()
        self.errors.raise_if_errors()
        self._check_phase_cycles()

        # Wall 3B: enforce `#[deterministic]` purity effect guard (`E5301`)
        self._check_deterministic_fns()
        self._check_memo_fn_purity()
        self._check_ahead_sites()
        self.errors.raise_if_errors()

        typed = TypedProgram(
            program=self.prog,
            enums=self.enums,
            structs=self.structs,
            extern_fns=self.extern_fns,
            fns=self.fns,
            expr_types=self.expr_types,
            pat_types=self.pat_types,
            bind_types=self.bind_types,
            varpat_ctors=self.varpat_ctors,
            ident_ctors=self.ident_ctors,
            call_targets=self.call_targets,
            opaques=self.opaques,
            consts=self.consts,
            statics=self.statics,
            cond_opt_unwraps=self.cond_opt_unwraps,
            sizeof_types=self.sizeof_types,
            flags=self.flags,
            flags_member_refs=self.flags_member_refs,
            array_init_plans=self.array_init_plans,
            block_yield_targets=self.block_yield_targets,
            block_has_yields=self.block_has_yields,
            wire_structs=self.wire_structs,
            gpu_loops=self.gpu_loops,
            tables=self.tables,
            incremental_views=self.incremental_views,
            phases=self.phases,
            for_each_info=self.for_each_info,
            run_phases_calls=self.run_phases_calls,
            phase_fns=tuple(self.phase_fns),
            table_apply_calls=self.table_apply_calls,
            table_move_state_calls=self.table_move_state_calls,
            phase_used_reads=self._phase_used_reads,
            phase_traits=self._phase_traits,
        )
        return TypeCheckResult(typed_program=typed, warnings=tuple(self.warnings))

    # ------------------------------------------------------------------
    # Top-level Collection & Validation
    # ------------------------------------------------------------------

    def _collect_top_items(self) -> None:
        raw_enums: Dict[str, EnumDef] = {}
        raw_structs: Dict[str, StructDef] = {}
        raw_opaques: Dict[str, OpaqueDef] = {}
        raw_flags: Dict[str, FlagsDef] = {}
        seen_fn_names: Set[str] = set()

        # Detect modules that opt into module-level `pub` visibility
        for item in self.prog.items:
            if isinstance(item, FnDef) and item.is_pub:
                self._strict_pub_modules.add(item.span.file)
            elif isinstance(item, StructDef) and (item.is_pub or any(f.is_pub for f in item.fields)):
                self._strict_pub_modules.add(item.span.file)
            elif isinstance(item, EnumDef) and item.is_pub:
                self._strict_pub_modules.add(item.span.file)
            elif isinstance(item, FlagsDef) and item.is_pub:
                self._strict_pub_modules.add(item.span.file)
            elif isinstance(item, ConstDef) and item.is_pub:
                self._strict_pub_modules.add(item.span.file)
            elif isinstance(item, ContractDecl) and item.is_pub:
                self._strict_pub_modules.add(item.span.file)

        # Pass 1a: register type names & check duplicate top-level items
        for item in self.prog.items:
            if isinstance(item, EnumDef):
                if item.name in _RESERVED_TYPE_NAMES:
                    raise ZcError.single(
                        code="E2004",
                        message=f"cannot redefine built-in type `{item.name}`",
                        span=item.span,
                    )
                if (
                    item.name in raw_enums
                    or item.name in raw_structs
                    or item.name in raw_opaques
                    or item.name in raw_flags
                ):
                    raise ZcError.single(
                        code="E2004",
                        message=f"duplicate type definition `{item.name}`",
                        span=item.span,
                    )
                raw_enums[item.name] = item
                # Placeholder entry so mutually recursive types resolve
                self.enums[item.name] = EnumDefInfo(
                    name=item.name,
                    variants=(),
                    variant_map={},
                    is_recursive=False,
                    is_flat_value=True,
                    attrs=item.attrs,
                    ast_node=item,
                    is_pub=item.is_pub,
                )
            elif isinstance(item, FlagsDef):
                if item.name in _RESERVED_TYPE_NAMES:
                    raise ZcError.single(
                        code="E2004",
                        message=f"cannot redefine built-in type `{item.name}`",
                        span=item.span,
                    )
                if (
                    item.name in raw_enums
                    or item.name in raw_structs
                    or item.name in raw_opaques
                    or item.name in raw_flags
                ):
                    raise ZcError.single(
                        code="E2004",
                        message=f"duplicate type definition `{item.name}`",
                        span=item.span,
                    )
                if item.underlying_type is None:
                    u_prim = U32_TY
                    bit_w = 32
                else:
                    u_res = self._resolve_te(item.underlying_type, allow_void=False)
                    u_info = int_type_info(u_res)
                    if u_info is None or u_info[0]:
                        raise ZcError.single(
                            code="E2001",
                            message=f"`flags {item.name}` underlying type must be an unsigned integer (`u8`, `u16`, `u32`, `u64`, or `u1..u64`), found `{u_res.pretty()}`",
                            span=item.underlying_type.span,
                        )
                    assert isinstance(u_res, PrimTy)
                    u_prim = u_res
                    bit_w = u_info[1]
                raw_flags[item.name] = item
                self.flags[item.name] = FlagsDefInfo(
                    name=item.name,
                    underlying=u_prim,
                    bit_width=bit_w,
                    mask_all=(1 << bit_w) - 1,
                    members=(),
                    member_map={},
                    attrs=item.attrs,
                    ast_node=item,
                    is_pub=item.is_pub,
                )
            elif isinstance(item, StructDef):
                if item.name in _RESERVED_TYPE_NAMES:
                    raise ZcError.single(
                        code="E2004",
                        message=f"cannot redefine built-in type `{item.name}`",
                        span=item.span,
                    )
                if (
                    item.name in raw_enums
                    or item.name in raw_structs
                    or item.name in raw_opaques
                    or item.name in raw_flags
                ):
                    raise ZcError.single(
                        code="E2004",
                        message=f"duplicate type definition `{item.name}`",
                        span=item.span,
                    )
                raw_structs[item.name] = item
                self.structs[item.name] = StructDefInfo(
                    name=item.name,
                    fields=(),
                    field_map={},
                    c_size=0,
                    c_align=1,
                    attrs=item.attrs,
                    ast_node=item,
                    layout=item.layout,
                    is_pub=item.is_pub,
                    cimport_header=item.cimport_header,
                    is_linear=item.is_linear,
                )
            elif isinstance(item, OpaqueDef):
                if item.name in _RESERVED_TYPE_NAMES:
                    raise ZcError.single(
                        code="E2004",
                        message=f"cannot redefine built-in type `{item.name}`",
                        span=item.span,
                    )
                if (
                    item.name in raw_enums
                    or item.name in raw_structs
                    or item.name in raw_opaques
                    or item.name in raw_flags
                ):
                    raise ZcError.single(
                        code="E2004",
                        message=f"duplicate type definition `{item.name}`",
                        span=item.span,
                    )
                raw_opaques[item.name] = item
                self.opaques[item.name] = OpaqueDefInfo(
                    name=item.name,
                    attrs=item.attrs,
                    ast_node=item,
                    cimport_header=item.cimport_header,
                    cimport_is_ptr_typedef=item.cimport_is_ptr_typedef,
                )

        # Pass 1a-flags: evaluate `flags` member bit values & verify bitwidth/range
        for name, fdef in raw_flags.items():
            fplaceholder = self.flags[name]
            bit_w = fplaceholder.bit_width
            mask_all = fplaceholder.mask_all
            u_prim = fplaceholder.underlying
            next_bit = 0
            member_vals: Dict[str, int] = {}
            members_list: List[FlagMemberInfo] = []
            member_map: Dict[str, FlagMemberInfo] = {}
            for m in fdef.members:
                if m.name in member_map:
                    raise ZcError.single(
                        code="E2004",
                        message=f"duplicate flag member `{m.name}` in `flags {name}`",
                        span=m.span,
                    )
                if m.value is None:
                    if next_bit >= bit_w:
                        raise ZcError.single(
                            code="E2001",
                            message=(
                                f"auto-bit flag `{name}.{m.name}` requires bit {next_bit}, "
                                f"which exceeds `{u_prim.name}` width ({bit_w} bits)"
                            ),
                            span=m.span,
                            hint=f"widen `{name}` underlying type (e.g. `: u{min(64, max(16, bit_w * 2))}`) or assign an explicit mask value",
                            kind="flag_overflow",
                            facts={
                                "flags": name,
                                "member": m.name,
                                "bit_index": next_bit,
                                "underlying": u_prim.name,
                                "bit_width": bit_w,
                            },
                        )
                    val = 1 << next_bit
                    next_bit += 1
                else:
                    val = self._eval_flag_expr(m.value, name, member_vals, mask_all)
                    if val < 0 or val > mask_all:
                        raise ZcError.single(
                            code="E2001",
                            message=(
                                f"flag value `{val}` (`0x{val:x}`) for `{name}.{m.name}` "
                                f"exceeds `{u_prim.name}` range (0..={mask_all})"
                            ),
                            span=m.span,
                            kind="flag_overflow",
                            facts={
                                "flags": name,
                                "member": m.name,
                                "value": val,
                                "underlying": u_prim.name,
                                "max_value": mask_all,
                            },
                        )
                member_vals[m.name] = val
                minfo = FlagMemberInfo(
                    name=m.name,
                    value=val,
                    is_explicit=(m.value is not None),
                    ast_node=m,
                )
                members_list.append(minfo)
                member_map[m.name] = minfo
            self.flags[name] = FlagsDefInfo(
                name=name,
                underlying=u_prim,
                bit_width=bit_w,
                mask_all=mask_all,
                members=tuple(members_list),
                member_map=member_map,
                attrs=fdef.attrs,
                ast_node=fdef,
                is_pub=fdef.is_pub,
            )

        # Pass 1b: resolve struct fields & forbid ptr<T> inside structs
        for name, sdef in raw_structs.items():
            seen_fields: Set[str] = set()
            fields_list: List[StructFieldInfo] = []
            field_map: Dict[str, StructFieldInfo] = {}
            cur_bit_off = 0
            for idx, f in enumerate(sdef.fields):
                if f.name in seen_fields:
                    raise ZcError.single(
                        code="E2004",
                        message=f"duplicate field `{f.name}` in struct `{name}`",
                        span=f.span,
                    )
                seen_fields.add(f.name)
                fty = self._resolve_te(f.type_expr)
                if sdef.cimport_header is not None:
                    if isinstance(fty, SliceTy) or contains_slice_type(fty):
                        raise ZcError.single(
                            code="E2006",
                            message=f"borrowed slice type `{fty.pretty()}` is forbidden inside struct `{name}`",
                            span=f.span,
                        )
                elif (
                    isinstance(fty, (PtrTy, OpaqueTy, SliceTy))
                    or contains_ptr_type(fty)
                    or contains_slice_type(fty)
                ):
                    raise ZcError.single(
                        code="E2006",
                        message=f"raw pointer / opaque handle / borrowed slice type `{fty.pretty()}` is forbidden inside struct `{name}`",
                        span=f.span,
                        hint="relocatable/packed structs cannot store raw `ptr<T>`, `opaque` handles, or borrowed slices",
                    )
                bit_off: Optional[int] = None
                bit_w: Optional[int] = None
                if sdef.layout == "soa":
                    if fty not in SOA_ALLOWED_FIELD_TYPES:
                        raise ZcError.single(
                            code="E2001",
                            message=(
                                f"`soa struct {name}` field `{f.name}` has unsupported type `{fty.pretty()}`; "
                                "only scalar primitives (`f32`, `f64`, `i32`, `u32`, `i64`, `u64`, `u8`, `u16`) are allowed"
                            ),
                            span=f.span,
                        )
                if sdef.layout == "packed":
                    iinfo = int_type_info(fty)
                    if iinfo is not None:
                        bit_w = iinfo[1]
                    elif fty == BOOL_TY:
                        bit_w = 1
                    elif isinstance(fty, FlagsTy):
                        fi_info = int_type_info(fty.underlying)
                        bit_w = fi_info[1] if fi_info is not None else 32
                    elif (
                        isinstance(fty, StructTy)
                        and fty.name in raw_structs
                        and raw_structs[fty.name].layout == "packed"
                    ):
                        # Resolved in packed bit-layout pass below (supports arbitrary declaration order)
                        bit_w = 0
                    else:
                        raise ZcError.single(
                            code="E2001",
                            message=(
                                f"`packed struct {name}` field `{f.name}` has unsupported type `{fty.pretty()}`; "
                                "only integer (`u1`..`u64`, `i1`..`i64`), `bool`, `flags`, and nested `packed struct` fields are allowed"
                            ),
                            span=f.span,
                        )
                    bit_off = cur_bit_off
                    cur_bit_off += bit_w
                finfo = StructFieldInfo(
                    name=f.name,
                    index=idx,
                    ty=fty,
                    ast_node=f,
                    is_pub=f.is_pub,
                    bit_offset=bit_off,
                    bit_width=bit_w,
                )
                fields_list.append(finfo)
                field_map[f.name] = finfo
            self.structs[name] = StructDefInfo(
                name=name,
                fields=tuple(fields_list),
                field_map=field_map,
                c_size=0,
                c_align=1,
                attrs=sdef.attrs,
                ast_node=sdef,
                layout=sdef.layout,
                emitted_fields=tuple(fields_list),
                total_bits=cur_bit_off if sdef.layout == "packed" else 0,
                is_pub=sdef.is_pub,
                cimport_header=sdef.cimport_header,
                is_linear=sdef.is_linear,
            )

        # Pass 1b-2: resolve exact bit offsets & total_bits for packed structs (supporting nested packed structs)
        packed_resolved: Set[str] = set()
        packed_visiting: Set[str] = set()

        def _resolve_packed_bits(sname: str) -> int:
            if sname in packed_resolved:
                return self.structs[sname].total_bits
            if sname in packed_visiting:
                raise ZcError.single(
                    code="E2001",
                    message=f"recursive/cyclic nested `packed struct {sname}` has infinite bit width",
                    span=self.structs[sname].ast_node.span,
                )
            packed_visiting.add(sname)
            sinfo = self.structs[sname]
            cur_bo = 0
            new_fields: List[StructFieldInfo] = []
            new_fmap: Dict[str, StructFieldInfo] = {}
            for f in sinfo.fields:
                iinfo = int_type_info(f.ty)
                if iinfo is not None:
                    bw = iinfo[1]
                elif f.ty == BOOL_TY:
                    bw = 1
                elif isinstance(f.ty, FlagsTy):
                    fi_info = int_type_info(f.ty.underlying)
                    bw = fi_info[1] if fi_info is not None else 32
                else:
                    assert isinstance(f.ty, StructTy)
                    bw = _resolve_packed_bits(f.ty.name)
                nf = StructFieldInfo(
                    name=f.name,
                    index=f.index,
                    ty=f.ty,
                    ast_node=f.ast_node,
                    is_pub=f.is_pub,
                    bit_offset=cur_bo,
                    bit_width=bw,
                )
                cur_bo += bw
                new_fields.append(nf)
                new_fmap[f.name] = nf
            self.structs[sname] = StructDefInfo(
                name=sinfo.name,
                fields=tuple(new_fields),
                field_map=new_fmap,
                c_size=sinfo.c_size,
                c_align=sinfo.c_align,
                attrs=sinfo.attrs,
                ast_node=sinfo.ast_node,
                layout=sinfo.layout,
                emitted_fields=tuple(new_fields),
                total_bits=cur_bo,
                is_pub=sinfo.is_pub,
                cimport_header=sinfo.cimport_header,
                is_linear=sinfo.is_linear,
            )
            packed_visiting.remove(sname)
            packed_resolved.add(sname)
            return cur_bo

        for sname, sinfo in list(self.structs.items()):
            if sinfo.layout == "packed":
                _resolve_packed_bits(sname)

        # Pass 1c: resolve enum variants, underlying integer types & discriminants, forbid ptr<T> inside enums
        for name, edef in raw_enums.items():
            underlying_ty: Optional[PrimTy] = None
            disc_bounds: Optional[Tuple[int, int]] = None
            if edef.underlying_type is not None:
                u_res = self._resolve_te(edef.underlying_type, allow_void=False)
                u_info = int_type_info(u_res)
                if u_info is None:
                    raise ZcError.single(
                        code="E2001",
                        message=f"`enum {name}` underlying type must be an integer (`u1..u64` / `i8..i64`), found `{u_res.pretty()}`",
                        span=edef.underlying_type.span,
                    )
                assert isinstance(u_res, PrimTy)
                if any(v.payload_types for v in edef.variants):
                    raise ZcError.single(
                        code="E2001",
                        message=f"`enum {name}: {u_res.name}` with explicit underlying integer type cannot contain payload variants",
                        span=edef.span,
                        hint="remove the `: " + u_res.name + "` underlying type for tagged-union enums, or remove variant payloads",
                    )
                underlying_ty = u_res
                disc_bounds = int_type_bounds(u_res)
            elif any(v.discriminant is not None for v in edef.variants):
                if any(v.payload_types for v in edef.variants):
                    raise ZcError.single(
                        code="E2001",
                        message=f"enum `{name}` with explicit discriminants cannot contain payload variants",
                        span=edef.span,
                    )

            seen_vars: Set[str] = set()
            seen_discs: Dict[int, str] = {}
            variant_vals: Dict[str, int] = {}
            vars_list: List[EnumVariantInfo] = []
            var_map: Dict[str, EnumVariantInfo] = {}
            next_disc = 0
            for v in edef.variants:
                if v.name in seen_vars:
                    raise ZcError.single(
                        code="E2004",
                        message=f"duplicate variant `{v.name}` in enum `{name}`",
                        span=v.span,
                    )
                seen_vars.add(v.name)
                ptypes: List[Type] = []
                for pt_expr in v.payload_types:
                    pty = self._resolve_te(pt_expr)
                    if (
                        isinstance(pty, (PtrTy, OpaqueTy, SliceTy))
                        or contains_ptr_type(pty)
                        or contains_slice_type(pty)
                    ):
                        raise ZcError.single(
                            code="E2006",
                            message=f"raw pointer / opaque handle / borrowed slice type `{pty.pretty()}` is forbidden inside enum `{name}::{v.name}`",
                            span=v.span,
                            hint="relocatable enums cannot store raw `ptr<T>`, `opaque` handles, or borrowed slices",
                        )
                    ptypes.append(pty)
                if v.discriminant is not None:
                    dval = self._eval_const_int_expr(v.discriminant, extra_consts=variant_vals)
                    if dval is None:
                        raise ZcError.single(
                            code="E2001",
                            message=f"discriminant for enum variant `{name}.{v.name}` must be a compile-time constant integer",
                            span=v.discriminant.span,
                        )
                    tag = dval
                else:
                    tag = next_disc
                next_disc = tag + 1
                if disc_bounds is not None:
                    lo, hi = disc_bounds
                    if tag < lo or tag > hi:
                        assert underlying_ty is not None
                        raise ZcError.single(
                            code="E2001",
                            message=(
                                f"enum discriminant `{tag}` for `{name}.{v.name}` is out of range "
                                f"for `{underlying_ty.name}` ({lo}..={hi})"
                            ),
                            span=v.span,
                            kind="enum_discriminant_overflow",
                            facts={
                                "enum": name,
                                "variant": v.name,
                                "discriminant": tag,
                                "underlying": underlying_ty.name,
                                "min_value": lo,
                                "max_value": hi,
                            },
                        )
                if underlying_ty is not None or any(vv.discriminant is not None for vv in edef.variants):
                    if tag in seen_discs:
                        raise ZcError.single(
                            code="E2004",
                            message=f"duplicate discriminant value `{tag}` for `{name}.{v.name}` (already assigned to `{name}.{seen_discs[tag]}`)",
                            span=v.span,
                        )
                    seen_discs[tag] = v.name
                variant_vals[v.name] = tag
                vinfo = EnumVariantInfo(
                    name=v.name, tag=tag, payload_types=tuple(ptypes), ast_node=v
                )
                vars_list.append(vinfo)
                var_map[v.name] = vinfo
            self.enums[name] = EnumDefInfo(
                name=name,
                variants=tuple(vars_list),
                variant_map=var_map,
                is_recursive=False,
                is_flat_value=True,
                attrs=edef.attrs,
                ast_node=edef,
                is_pub=edef.is_pub,
                underlying_type=underlying_ty,
            )

        # Check direct struct cycles (without indirection)
        for sname in self.structs:
            self._check_struct_cycle(sname, set(), self.structs[sname].ast_node.span)

        # Check transitive ptr<T> containment inside structs & enums
        for sname, sinfo in self.structs.items():
            if sinfo.cimport_header is not None:
                continue
            if contains_ptr_type(StructTy(sname), self.structs, self.enums):
                raise ZcError.single(
                    code="E2006",
                    message=f"struct `{sname}` transitively contains forbidden raw `ptr<T>`",
                    span=sinfo.ast_node.span,
                )
        for ename, einfo in self.enums.items():
            if contains_ptr_type(EnumTy(ename), self.structs, self.enums):
                raise ZcError.single(
                    code="E2006",
                    message=f"enum `{ename}` transitively contains forbidden raw `ptr<T>`",
                    span=einfo.ast_node.span,
                )

        # Compute enum recursion flags
        for ename, einfo in list(self.enums.items()):
            rec = is_recursive_enum(ename, self.enums, self.structs)
            self.enums[ename] = EnumDefInfo(
                name=einfo.name,
                variants=einfo.variants,
                variant_map=einfo.variant_map,
                is_recursive=rec,
                is_flat_value=not rec,
                attrs=einfo.attrs,
                ast_node=einfo.ast_node,
                is_pub=einfo.is_pub,
                underlying_type=einfo.underlying_type,
            )

        # Pass 1d: collect & validate extern "C" and fn signatures first so C-ABI structs are known
        for item in self.prog.items:
            if isinstance(item, ExternBlock):
                for efn in item.fns:
                    if efn.name in _RESERVED_BUILTIN_NAMES:
                        if item.cimport_header is not None:
                            continue
                        raise ZcError.single(
                            code="E2004",
                            message=f"cannot declare extern function with built-in name `{efn.name}`",
                            span=efn.span,
                        )
                    try:
                        resolved_ext = self._resolve_extern_fn(
                            efn, cimport_header=item.cimport_header
                        )
                    except ZcError:
                        if item.cimport_header is not None:
                            continue
                        raise
                    if efn.name in seen_fn_names:
                        if (
                            efn.name in self.extern_fns
                            and self.extern_fns[efn.name].fn_type == resolved_ext.fn_type
                            and self.extern_fns[efn.name].is_variadic == resolved_ext.is_variadic
                        ):
                            # Prefer cimport origin so codegen does not emit conflicting extern proto
                            if (
                                item.cimport_header is not None
                                and self.extern_fns[efn.name].cimport_header is None
                            ):
                                self.extern_fns[efn.name] = resolved_ext
                            continue
                        raise ZcError.single(
                            code="E2004",
                            message=f"duplicate function declaration `{efn.name}`",
                            span=efn.span,
                        )
                    seen_fn_names.add(efn.name)
                    self.extern_fns[efn.name] = resolved_ext
            elif isinstance(item, FnDef):
                if item.name in _RESERVED_BUILTIN_NAMES:
                    raise ZcError.single(
                        code="E2004",
                        message=f"cannot define function with built-in name `{item.name}`",
                        span=item.span,
                    )
                if item.name in seen_fn_names:
                    raise ZcError.single(
                        code="E2004",
                        message=f"duplicate function definition `{item.name}`",
                        span=item.span,
                    )
                seen_fn_names.add(item.name)
                self.fns[item.name] = self._resolve_fn_sig(item)

        # Collect structs reachable from C-ABI signatures (`extern "C"` / `pub extern "C" fn`)
        c_abi_structs: Set[str] = set()

        def _mark_c_abi_structs(ty: Type) -> None:
            if isinstance(ty, StructTy) and ty.name in self.structs:
                if ty.name in c_abi_structs:
                    return
                c_abi_structs.add(ty.name)
                for fld in self.structs[ty.name].fields:
                    _mark_c_abi_structs(fld.ty)
            elif isinstance(ty, (PtrTy, SliceTy, FixedArrayTy, OptionTy, VarArrayTy, ChanTy)):
                _mark_c_abi_structs(ty.elem)
            elif isinstance(ty, ResultTy):
                _mark_c_abi_structs(ty.ok)
                _mark_c_abi_structs(ty.err)
            elif isinstance(ty, TupleTy):
                for el in ty.elems:
                    _mark_c_abi_structs(el)

        for efn_i in self.extern_fns.values():
            for p_i in efn_i.params:
                _mark_c_abi_structs(p_i.ty)
            _mark_c_abi_structs(efn_i.return_type)
        for fn_i in self.fns.values():
            if fn_i.extern_abi == "C":
                for p_i in fn_i.params:
                    _mark_c_abi_structs(p_i.ty)
                _mark_c_abi_structs(fn_i.return_type)

        # Compute struct field ordering (`auto` descending alignment vs `extern`/C-ABI vs `packed`)
        # and C size & alignment estimates
        for sname, sinfo in list(self.structs.items()):
            if sinfo.layout == "packed":
                emitted = sinfo.fields
            elif sinfo.layout == "soa":
                emitted = sinfo.fields
            elif sinfo.layout == "extern" or sname in c_abi_structs:
                emitted = sinfo.fields
            else:
                emitted = tuple(
                    sorted(
                        sinfo.fields,
                        key=lambda f: (-c_align_of(f.ty, self.enums, self.structs), f.index),
                    )
                )
            self.structs[sname] = StructDefInfo(
                name=sinfo.name,
                fields=sinfo.fields,
                field_map=sinfo.field_map,
                c_size=0,
                c_align=1,
                attrs=sinfo.attrs,
                ast_node=sinfo.ast_node,
                layout=sinfo.layout,
                emitted_fields=emitted,
                total_bits=sinfo.total_bits,
                is_pub=sinfo.is_pub,
                cimport_header=sinfo.cimport_header,
                is_linear=sinfo.is_linear,
            )
        for sname, sinfo in list(self.structs.items()):
            self.structs[sname] = StructDefInfo(
                name=sinfo.name,
                fields=sinfo.fields,
                field_map=sinfo.field_map,
                c_size=c_size_estimate(StructTy(sname), self.enums, self.structs),
                c_align=c_align_of(StructTy(sname), self.enums, self.structs),
                attrs=sinfo.attrs,
                ast_node=sinfo.ast_node,
                layout=sinfo.layout,
                emitted_fields=sinfo.emitted_fields,
                total_bits=sinfo.total_bits,
                is_pub=sinfo.is_pub,
                cimport_header=sinfo.cimport_header,
                is_linear=sinfo.is_linear,
            )
        # Wall 3B: validate `#[wire(...)]` attributes on structs
        for sname, sinfo in self.structs.items():
            for attr in sinfo.attrs:
                if attr.name != "wire":
                    continue
                magic_v: Optional[int] = None
                version_v: Optional[int] = None
                endian_v = "le"
                schema_v: Optional[str] = None
                for arg in attr.args:
                    if arg.key == "magic" and isinstance(arg.value, int):
                        magic_v = arg.value
                    elif arg.key == "version" and isinstance(arg.value, int):
                        version_v = arg.value
                    elif arg.key == "endian" and isinstance(arg.value, str):
                        if arg.value not in ("le", "be"):
                            raise ZcError.single(
                                code="E2001",
                                message=f"`#[wire]` endian must be `\"le\"` or `\"be\"`, found `{arg.value}`",
                                span=arg.span,
                            )
                        endian_v = arg.value
                    elif arg.key == "schema" and isinstance(arg.value, str):
                        if arg.value != "dag":
                            raise ZcError.single(
                                code="E2001",
                                message=f"unsupported `#[wire]` schema `{arg.value}` (supported: `\"dag\"`)",
                                span=arg.span,
                            )
                        schema_v = arg.value
                    else:
                        raise ZcError.single(
                            code="E2001",
                            message=f"unknown `#[wire]` attribute argument `{arg.key or arg.value}`",
                            span=arg.span,
                        )
                if schema_v != "dag" and sinfo.layout != "packed":
                    raise ZcError.single(
                        code="E2001",
                        message=f"`#[wire(...)]` on struct `{sname}` requires `packed struct` (or `schema = \"dag\"`)",
                        span=attr.span,
                        hint=f"change `struct {sname}` to `packed struct {sname}`",
                    )
                has_magic_f = "magic" in sinfo.field_map
                has_version_f = "version" in sinfo.field_map
                if schema_v == "dag":
                    wire_sz = 48
                else:
                    if sinfo.total_bits % 8 != 0:
                        raise ZcError.single(
                            code="E2001",
                            message=f"`#[wire]` packed struct `{sname}` total bit width ({sinfo.total_bits}) must be a multiple of 8",
                            span=sinfo.ast_node.span,
                        )
                    wire_sz = sinfo.total_bits // 8
                    if magic_v is not None and not has_magic_f:
                        wire_sz += 4
                    if version_v is not None and not has_version_f:
                        wire_sz += 2
                self.wire_structs[sname] = WireStructInfo(
                    struct_name=sname,
                    magic=magic_v,
                    version=version_v,
                    endian=endian_v,
                    schema=schema_v,
                    wire_size=wire_sz,
                    has_magic_field=has_magic_f,
                    has_version_field=has_version_f,
                )

        # Pass 1e: resolve & typecheck top-level `const` definitions
        for item in self.prog.items:
            if isinstance(item, ConstDef):
                if item.name in self.consts or item.name in seen_fn_names:
                    raise ZcError.single(
                        code="E2004",
                        message=f"duplicate top-level constant `{item.name}`",
                        span=item.span,
                    )
                self._push_scope()
                try:
                    if item.type_expr is not None:
                        cty = self._resolve_te(item.type_expr, allow_void=False)
                        self._check_expr(item.init, cty)
                    else:
                        cty = self._synth_expr(item.init)
                finally:
                    self._pop_scope()
                cint = self._eval_const_int_expr(item.init)
                self.consts[item.name] = ConstDefInfo(
                    name=item.name,
                    ty=cty,
                    const_int=cint,
                    attrs=item.attrs,
                    ast_node=item,
                    is_pub=item.is_pub,
                )

        # Pass 1e': `static` globals. Initializers are compile-time data, not code.
        for item in self.prog.items:
            if isinstance(item, StaticDef):
                self._collect_static(item, seen_fn_names)

        # Pass 1f: ZC 2.0 `table`, `incremental view`, and `phase` declarations
        self._collect_zc20_items()

    def _check_volatile_access(self, expr: Any, name: str) -> Type:
        """`volatile_read(p)` / `volatile_write(p, v)`: one access of exactly the pointee's width."""
        arity = 1 if name == "volatile_read" else 2
        if len(expr.args) != arity:
            raise ZcError.single(
                code="E2001",
                message=f"`{name}` expects {arity} argument(s), found {len(expr.args)}",
                span=expr.span,
            )
        pty = self._with_extern_arg(False, lambda: self._synth_expr(expr.args[0]))
        if not isinstance(pty, PtrTy) or not (isinstance(pty.elem, PtrTy) or is_int_type(pty.elem) or pty.elem == BOOL_TY):
            raise ZcError.single(
                code="E2001",
                message=f"`{name}` requires a pointer to an integer, `bool` or pointer, found `{pty.pretty()}`",
                span=expr.args[0].span,
            )
        self.call_targets[id(expr)] = CallTargetInfo(kind="builtin", name=name)
        if name == "volatile_read":
            return self._record_expr(expr, pty.elem)
        if pty.is_const:
            raise ZcError.single(
                code="E2001",
                message=f"cannot `volatile_write` through read-only pointer `{pty.pretty()}`",
                span=expr.args[0].span,
            )
        self._with_extern_arg(False, lambda: self._check_expr(expr.args[1], pty.elem))
        return self._record_expr(expr, UNIT_TY)

    def _check_field_ptr(self, expr: Any, field_expr: Any, base_ty: Any) -> Type:
        """`as_ptr(p.field)` for `p: *S`: C's `&p->field`, without reading `*p`."""
        info = self.structs.get(base_ty.elem.name)
        finfo = info.field_map.get(field_expr.field) if info is not None else None
        if finfo is None or info.layout in ("soa", "packed") or isinstance(finfo.ty, FixedArrayTy):
            raise ZcError.single(
                code="E2006",
                message=f"cannot take the address of field `.{field_expr.field}` of `{base_ty.elem.name}`",
                span=field_expr.span,
            )
        self.call_targets[id(expr)] = CallTargetInfo(kind="builtin", name="field_ptr")
        return self._record_expr(expr, PtrTy(finfo.ty, is_const=base_ty.is_const))

    def _check_addr_of(self, expr: Any) -> Type:
        """`addr_of(symbol[, bytes])`: the address of a function, a `static` or a
        string literal as `u64`. It is a link-time constant, so data may hold it.
        """
        def known(node: Any) -> bool:
            if isinstance(node, BytesLitExpr):
                return node.from_plain_str
            if isinstance(node, LitExpr):
                return node.kind == "str"
            return isinstance(node, IdentExpr) and (
                node.name in self.fns
                or node.name in self.extern_fns
                or any(isinstance(i, StaticDef) and i.name == node.name for i in self.prog.items)
            )

        offset_ok = len(expr.args) == 1 or (
            len(expr.args) == 2 and isinstance(expr.args[1], LitExpr) and expr.args[1].kind == "int"
        )
        if not offset_ok or not known(expr.args[0]):
            raise ZcError.single(
                code="E2001",
                message="`addr_of` takes a function, `static` or string literal, and an optional byte offset",
                span=expr.span,
            )
        self.call_targets[id(expr)] = CallTargetInfo(kind="builtin", name="addr_of")
        return self._record_expr(expr, U64_TY)

    def _check_inline_asm(self, expr: Any, name: str) -> Type:
        """`asm(template, operands...)`: GCC extended asm, passed through unchanged.

        Whatever the instructions write goes through a pointer operand, so the
        checker sees it the way it sees `raw_write`.
        """
        def fail(message: str, node: Any) -> None:
            raise ZcError.single(code="E2001", message=message, span=node.span)

        def text(node: Any, what: str) -> str:
            if isinstance(node, BytesLitExpr) and node.from_plain_str:
                return node.str_value
            if isinstance(node, LitExpr) and node.kind == "str":
                return str(node.value)
            fail(f"{what} must be a string literal", node)

        if not expr.args:
            fail(f"`{name}` needs an instruction template", expr)
        text(expr.args[0], f"the template of `{name}`")
        section = 0  # GCC numbers operands outputs first, then inputs
        for op in expr.args[1:]:
            kind = op.callee.name if isinstance(op, CallExpr) and isinstance(op.callee, IdentExpr) else ""
            arity = {"asm_out": 2, "asm_mem": 2, "asm_in": 2, "asm_clobber": 1}.get(kind)
            if arity is None or len(op.args) != arity:
                fail("expected asm_out(c, ptr), asm_mem(c, ptr), asm_in(c, value) or asm_clobber(name)", op)
            constraint = text(op.args[0], f"the first argument of `{kind}`")
            if kind == "asm_clobber":
                section = 2
                continue
            code = constraint.split("]")[-1]
            writes = code.startswith(("=", "+"))
            if (kind == "asm_out" and not writes) or (kind == "asm_in" and writes):
                fail(f"constraint `{constraint}` does not fit `{kind}`", op.args[0])
            here = 0 if writes else 1
            if here < section:
                fail("operands must come in GCC order: outputs, inputs, clobbers", op)
            section = here
            ty = self._with_extern_arg(False, lambda: self._synth_expr(op.args[1]))
            if kind != "asm_in":
                if not isinstance(ty, PtrTy):
                    fail(f"`{kind}` takes a pointer to the operand, found `{ty.pretty()}`", op.args[1])
                if writes and ty.is_const:
                    fail(f"cannot write through read-only pointer `{ty.pretty()}`", op.args[1])
                ty = ty.elem
            if not (isinstance(ty, PtrTy) or is_int_type(ty) or ty == BOOL_TY):
                fail(f"asm operands are integers, `bool` or pointers, found `{ty.pretty()}`", op.args[1])
        self.call_targets[id(expr)] = CallTargetInfo(kind="builtin", name=name)
        return self._record_expr(expr, UNIT_TY)

    def _collect_static(self, item: StaticDef, fn_names: Any) -> None:
        if item.name in self.statics or item.name in self.consts or item.name in fn_names:
            raise ZcError.single(
                code="E2004", message=f"duplicate top-level name `{item.name}`", span=item.span
            )
        self._validate_link_section_attrs(item.attrs, f"static `{item.name}`")
        ty = self._resolve_te(item.type_expr, allow_void=False)
        declared_elsewhere = item.extern_c and not item.is_pub
        if declared_elsewhere and item.init is not None:
            raise ZcError.single(
                code="E1007",
                message=f'`extern "C" static {item.name}` is defined elsewhere and takes no initializer',
                span=item.span,
                hint='write `pub extern "C" static` to define it here',
            )
        if item.init is not None:
            self._require_constant_data(item.init)
            saved_scopes, saved_raw = self._scopes, self._raw_depth
            self._scopes, self._raw_depth = [{}], 1
            try:
                self._check_expr(item.init, ty)
            finally:
                self._scopes, self._raw_depth = saved_scopes, saved_raw
        self.statics[item.name] = (ty, item)

    def _require_constant_data(self, expr: Expr) -> None:
        """A `static` initializer is data: literals, array and struct literals, constants."""
        if isinstance(expr, CallExpr) and isinstance(expr.callee, IdentExpr) and expr.callee.name == "addr_of":
            return
        if isinstance(expr, (LitExpr, BytesLitExpr)):
            return
        if isinstance(expr, IdentExpr) and expr.name in self.consts:
            return
        if isinstance(expr, UnaryExpr) and expr.op == "-":
            return self._require_constant_data(expr.operand)
        if isinstance(expr, ArrayLitExpr):
            for el in expr.elems:
                self._require_constant_data(el)
            return
        if isinstance(expr, ArrayRepeatExpr):
            return self._require_constant_data(expr.value)
        raise ZcError.single(
            code="E2004",
            message="a `static` initializer must be a literal, a constant or an array of those",
            span=expr.span,
        )

    def _eval_flag_expr(
        self,
        expr: Expr,
        flags_name: str,
        member_vals: Dict[str, int],
        mask_all: int,
    ) -> int:
        if isinstance(expr, LitExpr) and expr.kind in ("int", "byte") and isinstance(expr.value, int):
            return int(expr.value)
        if isinstance(expr, IdentExpr):
            if expr.name in member_vals:
                return member_vals[expr.name]
            if expr.name in self.consts and self.consts[expr.name].const_int is not None:
                return int(self.consts[expr.name].const_int)
            raise ZcError.single(
                code="E2001",
                message=f"unknown flag member or constant `{expr.name}` in `flags {flags_name}`",
                span=expr.span,
            )
        if isinstance(expr, PathExpr) and expr.qualifier == flags_name:
            if expr.member in member_vals:
                return member_vals[expr.member]
            raise ZcError.single(
                code="E2001",
                message=f"unknown flag member `{expr.member}` in `flags {flags_name}`",
                span=expr.span,
            )
        if (
            isinstance(expr, FieldExpr)
            and isinstance(expr.target, IdentExpr)
            and expr.target.name == flags_name
        ):
            if expr.field in member_vals:
                return member_vals[expr.field]
            raise ZcError.single(
                code="E2001",
                message=f"unknown flag member `{expr.field}` in `flags {flags_name}`",
                span=expr.span,
            )
        if isinstance(expr, UnaryExpr):
            v = self._eval_flag_expr(expr.operand, flags_name, member_vals, mask_all)
            if expr.op == "~":
                return (~v) & mask_all
            if expr.op == "-":
                return -v
            raise ZcError.single(
                code="E2001",
                message=f"unsupported unary operator `{expr.op}` in `flags {flags_name}` expression",
                span=expr.span,
            )
        if isinstance(expr, BinExpr):
            lv = self._eval_flag_expr(expr.left, flags_name, member_vals, mask_all)
            rv = self._eval_flag_expr(expr.right, flags_name, member_vals, mask_all)
            if expr.op == "|":
                return lv | rv
            if expr.op == "&":
                return lv & rv
            if expr.op == "^":
                return lv ^ rv
            if expr.op == "<<":
                if rv < 0 or rv >= 64:
                    raise ZcError.single(
                        code="E2001",
                        message=f"shift count `{rv}` out of bounds in `flags {flags_name}`",
                        span=expr.span,
                    )
                return lv << rv
            if expr.op == ">>":
                if rv < 0 or rv >= 64:
                    raise ZcError.single(
                        code="E2001",
                        message=f"shift count `{rv}` out of bounds in `flags {flags_name}`",
                        span=expr.span,
                    )
                return lv >> rv
            if expr.op == "+":
                return lv + rv
            if expr.op == "-":
                return lv - rv
            raise ZcError.single(
                code="E2001",
                message=f"unsupported binary operator `{expr.op}` in `flags {flags_name}` expression",
                span=expr.span,
            )
        raise ZcError.single(
            code="E2001",
            message=f"invalid constant expression `{type(expr).__name__}` in `flags {flags_name}`",
            span=getattr(expr, "span", None),
        )

    def _eval_const_int_expr(
        self, expr: Expr, *, extra_consts: Optional[Dict[str, int]] = None
    ) -> Optional[int]:
        if isinstance(expr, LitExpr) and expr.kind in ("int", "byte") and isinstance(expr.value, int):
            return expr.value
        if isinstance(expr, IdentExpr):
            if extra_consts is not None and expr.name in extra_consts:
                return extra_consts[expr.name]
            if expr.name in self.consts:
                return self.consts[expr.name].const_int
            return None
        if isinstance(expr, UnaryExpr):
            v = self._eval_const_int_expr(expr.operand, extra_consts=extra_consts)
            if v is None:
                return None
            if expr.op == "-":
                return -v
            if expr.op == "~":
                return ~v
            return None
        if isinstance(expr, BinExpr):
            lv = self._eval_const_int_expr(expr.left, extra_consts=extra_consts)
            rv = self._eval_const_int_expr(expr.right, extra_consts=extra_consts)
            if lv is None or rv is None:
                return None
            if expr.op == "+":
                return lv + rv
            if expr.op == "-":
                return lv - rv
            if expr.op == "*":
                return lv * rv
            if expr.op == "/" and rv != 0:
                return int(lv / rv) if lv * rv < 0 else lv // rv
            if expr.op == "%" and rv != 0:
                return lv % rv
            if expr.op == "<<" and 0 <= rv < 64:
                return lv << rv
            if expr.op == ">>" and 0 <= rv < 64:
                return lv >> rv
            if expr.op == "&":
                return lv & rv
            if expr.op == "|":
                return lv | rv
            if expr.op == "^":
                return lv ^ rv
        return None

    def _check_struct_cycle(
        self, sname: str, visiting: Set[str], span: SourceSpan
    ) -> None:
        if sname in visiting:
            raise ZcError.single(
                code="E2004",
                message=f"recursive struct `{sname}` has infinite size without indirection",
                span=span,
            )
        visiting.add(sname)
        for f in self.structs[sname].fields:
            self._check_struct_type_cycle(f.ty, visiting, f.ast_node.span)
        visiting.remove(sname)

    def _check_struct_type_cycle(
        self, ty: Type, visiting: Set[str], span: SourceSpan
    ) -> None:
        if isinstance(ty, StructTy):
            self._check_struct_cycle(ty.name, visiting, span)
        elif isinstance(ty, TupleTy):
            for e in ty.elems:
                self._check_struct_type_cycle(e, visiting, span)
        elif isinstance(ty, OptionTy):
            self._check_struct_type_cycle(ty.elem, visiting, span)
        elif isinstance(ty, ResultTy):
            self._check_struct_type_cycle(ty.ok, visiting, span)
            self._check_struct_type_cycle(ty.err, visiting, span)
        elif isinstance(ty, FixedArrayTy):
            self._check_struct_type_cycle(ty.elem, visiting, span)

    def _resolve_param(self, p: Param, *, allow_struct_by_ref: bool = False) -> ParamInfo:
        is_ref_te = isinstance(p.type_expr, RefType)
        pty = self._resolve_te(p.type_expr, allow_void=False, allow_ref=allow_struct_by_ref)
        exp_mult = mult_from_qual(p.mult)
        if exp_mult is not None:
            mult = exp_mult
        elif is_linear_default(pty, self.enums):
            mult = Mult.ONE
        else:
            mult = Mult.MANY
        eff_is_mut = p.is_mut or is_ref_te
        eff_by_ref = is_ref_te or p.by_ref or (allow_struct_by_ref and p.is_mut and isinstance(pty, StructTy))
        return ParamInfo(
            name=p.name,
            ty=pty,
            mult=mult,
            explicit_mult=exp_mult,
            is_mut=eff_is_mut,
            ast_node=p,
            is_self=p.is_self,
            by_ref=eff_by_ref,
        )

    def _validate_link_section_attrs(self, attrs: Sequence[Any], owner_desc: str) -> Optional[str]:
        """Validate `#[link_section(section = "...")]` (or positional string AST) (`E5403`)."""
        sec_attrs = [a for a in attrs if a.name == "link_section"]
        if not sec_attrs:
            return None
        if len(sec_attrs) > 1:
            raise ZcError.single(
                code="E5403",
                message=f"{owner_desc} cannot have multiple `#[link_section]` attributes",
                span=sec_attrs[1].span,
            )
        sa = sec_attrs[0]
        if len(sa.args) != 1:
            raise ZcError.single(
                code="E5403",
                message=f"`#[link_section]` on {owner_desc} requires exactly one section string argument",
                span=sa.span,
                hint='use `#[link_section(section = ".init.text")]`',
            )
        arg = sa.args[0]
        if arg.key is not None and arg.key != "section":
            raise ZcError.single(
                code="E5403",
                message=f"unknown `#[link_section]` argument `{arg.key}` on {owner_desc}",
                span=arg.span,
                hint='use `#[link_section(section = ".init.text")]`',
            )
        if not isinstance(arg.value, str):
            raise ZcError.single(
                code="E5403",
                message=f"`#[link_section]` on {owner_desc} requires a string literal section name",
                span=arg.span,
                hint='use `#[link_section(section = ".init.text")]`',
            )
        sec = arg.value
        if not sec or _LINK_SECTION_RE.fullmatch(sec) is None:
            raise ZcError.single(
                code="E5403",
                message=f"invalid ELF section name `{sec!r}` in `#[link_section]` on {owner_desc}",
                span=arg.span,
                hint="section name must be non-empty and match [A-Za-z0-9_.$@-]+",
            )
        return sec

    def _resolve_extern_fn(
        self, efn: ExternFn, *, cimport_header: Optional[str] = None
    ) -> ExternFnInfo:
        seen_p: Set[str] = set()
        params: List[ParamInfo] = []
        for p in efn.params:
            if p.name in seen_p:
                raise ZcError.single(
                    code="E2004",
                    message=f"duplicate parameter `{p.name}` in extern fn `{efn.name}`",
                    span=p.span,
                )
            seen_p.add(p.name)
            pinfo = self._resolve_param(p)
            err = is_ffi_allowed_type(
                pinfo.ty, self.enums, self.structs, is_return=False
            )
            if err is not None:
                raise ZcError.single(
                    code="E2005",
                    message=f"in `extern \"C\" fn {efn.name}` parameter `{p.name}`: {err}",
                    span=p.span,
                )
            params.append(pinfo)

        if efn.return_type is None:
            ret_ty: Type = UNIT_TY
        else:
            ret_ty = self._resolve_te(efn.return_type, allow_void=True)
            if ret_ty == VOID_TY:
                ret_ty = UNIT_TY
            err = is_ffi_allowed_type(
                ret_ty, self.enums, self.structs, is_return=True
            )
            if err is not None:
                raise ZcError.single(
                    code="E2005",
                    message=f"in `extern \"C\" fn {efn.name}` return type: {err}",
                    span=efn.return_type.span,
                )

        self._validate_link_section_attrs(getattr(efn, "attrs", ()), f"extern function `{efn.name}`")
        fn_ty = FnTy(params=tuple(p.ty for p in params), return_type=ret_ty)
        return ExternFnInfo(
            name=efn.name,
            is_variadic=efn.is_variadic,
            params=tuple(params),
            return_type=ret_ty,
            fn_type=fn_ty,
            ast_node=efn,
            cimport_header=cimport_header,
        )

    def _is_zeroable_type(self, ty: Type) -> bool:
        if isinstance(ty, PrimTy):
            return ty.name not in ("void", "unit", "cstr")
        if isinstance(ty, (OpaqueTy, PtrTy, FlagsTy)):
            return True
        if isinstance(ty, EnumTy) and ty.name in self.enums and self.enums[ty.name].underlying_type is not None:
            return True
        if isinstance(ty, FixedArrayTy):
            return self._is_zeroable_type(ty.elem)
        if isinstance(ty, TupleTy):
            return all(self._is_zeroable_type(e) for e in ty.elems)
        if isinstance(ty, StructTy) and ty.name in self.structs:
            return all(self._is_zeroable_type(f.ty) for f in self.structs[ty.name].fields)
        return False

    def _resolve_fn_sig(self, fdef: FnDef) -> FnTypeInfo:
        seen_p: Set[str] = set()
        params: List[ParamInfo] = []
        for p in fdef.params:
            if p.name in seen_p:
                raise ZcError.single(
                    code="E2004",
                    message=f"duplicate parameter `{p.name}` in function `{fdef.name}`",
                    span=p.span,
                )
            seen_p.add(p.name)
            params.append(self._resolve_param(p, allow_struct_by_ref=True))

        if fdef.return_type is None:
            ret_ty: Type = UNIT_TY
        else:
            ret_ty = self._resolve_te(fdef.return_type, allow_void=True)
            if ret_ty == VOID_TY:
                ret_ty = UNIT_TY

        if fdef.extern_abi == "C":
            for pinfo in params:
                err = is_exported_c_abi_type(
                    pinfo.ty, self.enums, self.structs, is_return=False
                )
                if err is not None:
                    raise ZcError.single(
                        code="E2005",
                        message=f"in `pub extern \"C\" fn {fdef.name}` parameter `{pinfo.name}`: {err}",
                        span=pinfo.ast_node.span,
                    )
            err = is_exported_c_abi_type(
                ret_ty, self.enums, self.structs, is_return=True
            )
            if err is not None:
                raise ZcError.single(
                    code="E2005",
                    message=f"in `pub extern \"C\" fn {fdef.name}` return type: {err}",
                    span=fdef.return_type.span if fdef.return_type is not None else fdef.span,
                )

        # Validate `#[memo(N)]` and `#[memo_ring(K)]` static memoization attributes
        memo_attrs = [a for a in fdef.attrs if a.name in ("memo", "memo_ring")]
        if len(memo_attrs) > 1:
            raise ZcError.single(
                code="E2051",
                message=f"function `{fdef.name}` cannot have multiple `#[memo]` / `#[memo_ring]` attributes",
                span=memo_attrs[1].span,
            )
        if memo_attrs:
            ma = memo_attrs[0]
            if len(ma.args) != 1 or not isinstance(ma.args[0].value, int) or ma.args[0].key not in (None, "cap", "size"):
                raise ZcError.single(
                    code="E2051",
                    message=f"`#[{ma.name}(N)]` on `{fdef.name}` requires a single positive integer capacity `N`",
                    span=ma.span,
                )
            cap_n = ma.args[0].value
            if cap_n < 1 or cap_n > 1048576:
                raise ZcError.single(
                    code="E2051",
                    message=f"`#[{ma.name}({cap_n})]` on `{fdef.name}` capacity must be in 1..=1048576",
                    span=ma.args[0].span,
                )
            if len(params) != 1 or not is_int_type(params[0].ty) or params[0].by_ref:
                raise ZcError.single(
                    code="E2051",
                    message=f"`#[{ma.name}({cap_n})]` on `{fdef.name}` requires exactly one by-value integer parameter",
                    span=ma.span,
                )
            if not is_scalar(ret_ty) or is_unit_or_void(ret_ty):
                raise ZcError.single(
                    code="E2051",
                    message=f"`#[{ma.name}({cap_n})]` on `{fdef.name}` requires a non-void scalar return type, found `{ret_ty.pretty()}`",
                    span=ma.span,
                )
        self._validate_link_section_attrs(fdef.attrs, f"function `{fdef.name}`")
        for attr in fdef.attrs:
            if attr.name == "weak" and (attr.args or not (fdef.is_pub and fdef.extern_abi)):
                raise ZcError.single(
                    code="E5403",
                    message=f'`#[weak]` takes no argument and belongs on a `pub extern "C" fn` (`{fdef.name}`)',
                    span=attr.span,
                )

        fn_ty = FnTy(params=tuple(p.ty for p in params), return_type=ret_ty)
        return FnTypeInfo(
            name=fdef.name,
            params=tuple(params),
            return_type=ret_ty,
            fn_type=fn_ty,
            attrs=fdef.attrs,
            ast_node=fdef,
            is_pub=fdef.is_pub,
            extern_abi=fdef.extern_abi,
        )

    # ------------------------------------------------------------------
    # Scope Helpers
    # ------------------------------------------------------------------

    def _emit_unused_var_warning(self, b: _VarBinding) -> None:
        if (
            not b.track_unused
            or b.var_id in self._used_vars
            or b.name.startswith("_")
            or is_error_type(b.ty)
        ):
            return
        msg = (
            f"unused uninitialized variable `{b.name}`"
            if b.var_id not in self._assigned
            else f"unused variable `{b.name}`"
        )
        fixes: Tuple[DiagnosticFix, ...] = ()
        if b.span.file and b.span.start_line >= 1 and b.span.start_col >= 1:
            fixes = (
                DiagnosticFix(
                    title=f"prefix `{b.name}` with `_` to silence warning",
                    edits=(
                        TextEdit(
                            file=b.span.file,
                            start_line=b.span.start_line,
                            start_col=b.span.start_col,
                            end_line=b.span.start_line,
                            end_col=b.span.start_col,
                            new_text="_",
                        ),
                    ),
                    confidence="likely",
                ),
            )
        self.warnings.append(
            Diagnostic(
                code="W2002",
                severity="warning",
                message=msg,
                span=b.span,
                hint=f"if this is intentional, prefix with an underscore: `_{b.name}`",
                kind="unused_var",
                facts={
                    "variable": b.name,
                    "type": b.ty.pretty(),
                    "initialized": b.var_id in self._assigned,
                },
                fixes=fixes,
            )
        )

    def _push_scope(self) -> None:
        self._scopes.append({})

    def _pop_scope(self) -> None:
        scope = self._scopes.pop()
        for b in scope.values():
            self._emit_unused_var_warning(b)

    def _bind(
        self,
        name: str,
        ty: Type,
        is_mut: bool,
        mult: Optional[Mult],
        span: SourceSpan,
        *,
        initialized: bool = True,
        decl_span: Optional[SourceSpan] = None,
        track_unused: bool = False,
    ) -> _VarBinding:
        vid = self._next_var_id
        self._next_var_id += 1
        binding = _VarBinding(
            name=name,
            ty=ty,
            is_mut=is_mut,
            mult=mult,
            span=span,
            var_id=vid,
            decl_span=decl_span or span,
            track_unused=track_unused,
        )
        prev = self._scopes[-1].get(name)
        if prev is not None:
            self._emit_unused_var_warning(prev)
        self._scopes[-1][name] = binding
        if initialized:
            self._assigned.add(vid)
        return binding

    def _lookup(self, name: str) -> Optional[_VarBinding]:
        for scope in reversed(self._scopes):
            if name in scope:
                found = scope[name]
                if found.var_id in self._static_vids and self._raw_depth <= 0:
                    self._check_static_access(name, found)
                return found
        return None

    def _check_static_access(self, name: str, binding: _VarBinding) -> None:
        """A mutable or foreign global can change under the checker's feet."""
        ty_item = self.statics.get(name)
        if ty_item is None:
            return
        item = ty_item[1]
        if item.is_mut or (item.extern_c and not item.is_pub):
            raise ZcError.single(
                code="E2008",
                message=f"access to global `{name}` is only allowed inside a `raw {{ ... }}` block",
                span=item.span,
                hint="wrap the access inside `raw { ... }`",
            )

    # ------------------------------------------------------------------
    # Function Body & Statement Checking
    # ------------------------------------------------------------------

    def _check_fn_def(self, fdef: FnDef) -> None:
        finfo = self.fns[fdef.name]
        self._scopes = [{}]
        saved_ret = self._current_return_type
        saved_fn_name = self._current_fn_name
        saved_fn_node = self._current_fn_node
        saved_fn_ret_span = self._current_fn_ret_span
        saved_path_guards = self._active_path_guards
        saved_invariants = self._active_invariants
        saved_for_bounds = self._active_for_bounds
        saved_loop_labels = self._loop_labels
        saved_block_frames = self._block_frames
        saved_raw_depth = self._raw_depth
        saved_assigned = self._assigned
        saved_missing = self._missing_branch_spans
        saved_div = self._cf_diverged
        saved_targets = self._cf_escaped_targets
        saved_guards = self._branch_guards

        self._assigned = set()
        self._missing_branch_spans = {}
        self._cf_diverged = False
        self._cf_escaped_targets = set()
        self._branch_guards = _BranchGuardState()
        # Globals sit below the parameters, so any local name shadows them.
        self._static_vids = {
            self._bind(name, ty, item.is_mut, None, item.span, initialized=True).var_id
            for name, (ty, item) in self.statics.items()
        }
        self._scopes.append({})
        for p in finfo.params:
            self._bind(p.name, p.ty, p.is_mut, p.explicit_mult, p.ast_node.span, initialized=True)
        self._current_return_type = finfo.return_type
        self._current_fn_name = fdef.name
        self._current_fn_node = fdef
        self._current_fn_ret_span = fdef.return_type.span if fdef.return_type is not None else fdef.span
        self._active_path_guards = []
        self._active_invariants = []
        self._active_for_bounds = []
        self._loop_labels = []
        self._block_frames = []
        self._raw_depth = 0
        try:
            for req_e in fdef.requires:
                self._check_expr(req_e, BOOL_TY)
                self._extract_branch_facts(req_e, True, self._branch_guards)
            if fdef.ensures:
                self._push_scope()
                try:
                    self._bind("result", finfo.return_type, is_mut=False, mult=Mult.MANY, span=fdef.span, initialized=True)
                    for ens_e in fdef.ensures:
                        self._check_expr(ens_e, BOOL_TY)
                finally:
                    self._pop_scope()
            self._check_block(fdef.body, expected=finfo.return_type)
        finally:
            self._current_return_type = saved_ret
            self._current_fn_name = saved_fn_name
            self._current_fn_node = saved_fn_node
            self._current_fn_ret_span = saved_fn_ret_span
            self._active_path_guards = saved_path_guards
            self._active_invariants = saved_invariants
            self._active_for_bounds = saved_for_bounds
            self._loop_labels = saved_loop_labels
            self._block_frames = saved_block_frames
            self._raw_depth = saved_raw_depth
            self._assigned = saved_assigned
            self._missing_branch_spans = saved_missing
            self._cf_diverged = saved_div
            self._cf_escaped_targets = saved_targets
            self._branch_guards = saved_guards
            self._scopes = []

    _binop_synth_memo: Optional[Dict[int, Type]] = None

    def _record_expr(self, expr: Expr, ty: Type) -> Type:
        self.expr_types[id(expr)] = ty
        return ty

    def _block_always_returns(self, block: Block) -> bool:
        for st in block.stmts:
            if self._stmt_always_returns(st):
                return True
        if block.tail_expr is not None:
            return self._expr_always_returns(block.tail_expr)
        return False

    def _stmt_always_returns(self, stmt: Stmt) -> bool:
        if isinstance(stmt, ReturnStmt):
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
            if isinstance(expr.else_branch, Block):
                else_ret = self._block_always_returns(expr.else_branch)
            else:
                else_ret = self._expr_always_returns(expr.else_branch)
            return then_ret and else_ret
        if isinstance(expr, MatchExpr):
            return all(self._expr_always_returns(a.body) for a in expr.arms)
        return False

    def _block_diverges(self, block: Block) -> bool:
        for st in block.stmts:
            if self._stmt_diverges(st):
                return True
        if block.tail_expr is not None:
            return self._expr_diverges(block.tail_expr)
        return False

    def _stmt_diverges(self, stmt: Stmt) -> bool:
        if isinstance(stmt, (ReturnStmt, BreakStmt, ContinueStmt, BlockYieldStmt)):
            return True
        if isinstance(stmt, ExprStmt):
            return self._expr_diverges(stmt.expr)
        return False

    def _expr_diverges(self, expr: Expr) -> bool:
        if isinstance(expr, Block):
            return self._block_diverges(expr)
        if isinstance(expr, RegionExpr):
            return self._block_diverges(expr.body)
        if isinstance(expr, RawBlockExpr):
            return self._block_diverges(expr.body)
        if isinstance(expr, IfExpr):
            if expr.else_branch is None:
                return False
            then_d = self._block_diverges(expr.then_block)
            if isinstance(expr.else_branch, Block):
                else_d = self._block_diverges(expr.else_branch)
            else:
                else_d = self._expr_diverges(expr.else_branch)
            return then_d and else_d
        if isinstance(expr, MatchExpr):
            return all(self._expr_diverges(a.body) for a in expr.arms)
        return False

    def _bind_let_pattern_error(self, bind: LetBind, span: SourceSpan, ty: Type = ERROR_TY) -> None:
        """Bind names from a failed `LetStmt` to `ty` (default `ERROR_TY`) to suppress cascading errors."""
        if isinstance(bind, IdentBind):
            self.bind_types[id(bind)] = ty
            self._bind(
                bind.name,
                ty,
                is_mut=bind.is_mut,
                mult=mult_from_qual(bind.mult),
                span=bind.span,
                initialized=True,
                decl_span=span,
            )
        elif isinstance(bind, TupleBind):
            self.bind_types[id(bind)] = ty
            for sub in bind.elems:
                self._bind_let_pattern_error(sub, span, ERROR_TY)

    def _check_block(self, block: Block, expected: Optional[Type]) -> Type:
        if block.label is not None:
            for existing in self._block_frames:
                if existing.label == block.label:
                    raise ZcError.single(
                        code="E2004",
                        message=f"duplicate nested block label `{block.label}`",
                        span=block.span,
                        related=(
                            RelatedSpan(
                                existing.block_span,
                                f"outer block label `{block.label}` defined here",
                                role="definition",
                            ),
                        ),
                    )
        bid = id(block)
        frame = _BlockYieldFrame(
            block_id=bid,
            label=block.label,
            expected=expected,
            yield_types=[],
            block_span=block.span,
        )
        self._push_scope()
        self._block_frames.append(frame)
        self._cf_diverged = False
        self._cf_escaped_targets = set()
        try:
            for st in block.stmts:
                try:
                    self._check_stmt(st)
                except ZcError as exc:
                    self.errors.extend(exc.diagnostics)
                    if isinstance(st, LetStmt):
                        # Preserve explicit annotation type if resolvable, else poison with ERROR_TY
                        fallback_ty: Type = ERROR_TY
                        if st.type_expr is not None:
                            try:
                                fallback_ty = self._resolve_te(st.type_expr, allow_void=False)
                            except ZcError:
                                fallback_ty = ERROR_TY
                        self._bind_let_pattern_error(st.bind, st.span, fallback_ty)

            non_err_yields = [
                (yt, ysp) for yt, ysp in frame.yield_types if not is_error_type(yt)
            ]
            first_yield: Optional[Tuple[Type, SourceSpan]] = (
                non_err_yields[0] if non_err_yields else None
            )

            if block.tail_expr is not None:
                eff_expected = expected
                tail_related: Tuple[RelatedSpan, ...] = ()
                if eff_expected is None and first_yield is not None:
                    eff_expected = first_yield[0]
                    tail_related = (
                        RelatedSpan(
                            first_yield[1],
                            f"block first yielded `{first_yield[0].pretty()}` here",
                            role="expected",
                        ),
                    )
                try:
                    if eff_expected is not None and not is_error_type(eff_expected):
                        res_ty = self._check_expr(block.tail_expr, eff_expected)
                    else:
                        res_ty = self._synth_expr(block.tail_expr)
                except ZcError as exc:
                    if tail_related and exc.diagnostics and not exc.diagnostics[0].related:
                        d0 = exc.diagnostics[0]
                        self.errors.add(
                            Diagnostic(
                                code=d0.code,
                                severity=d0.severity,
                                message=d0.message,
                                span=d0.span,
                                hint=d0.hint,
                                kind=d0.kind,
                                root=d0.root,
                                related=tail_related,
                                facts=dict(d0.facts),
                                fixes=d0.fixes,
                            )
                        )
                        self.errors.extend(exc.diagnostics[1:])
                    else:
                        self.errors.extend(exc.diagnostics)
                    res_ty = ERROR_TY

                # Re-check yields that may have been emitted INSIDE `block.tail_expr`
                # (e.g. `lbl: { if c { => :lbl 1i32 } }` or `lbl: { if c { => :lbl 1i32 } else { => :lbl 2i32 } }`)
                post_non_err_yields = [
                    (yt, ysp) for yt, ysp in frame.yield_types if not is_error_type(yt)
                ]
                if post_non_err_yields:
                    fy_ty, fy_sp = post_non_err_yields[0]
                    if self._cf_diverged:
                        # `tail_expr` unconditionally exited (via `=> :lbl` / `return`); block result is the yield type!
                        res_ty = expected if (expected is not None and not is_error_type(expected)) else fy_ty
                    elif not is_error_type(res_ty) and res_ty != fy_ty:
                        if is_unit_or_void(res_ty) and not is_unit_or_void(fy_ty):
                            self.errors.error(
                                code="E2001",
                                message=f"block may fall through with `unit`, but yields `{fy_ty.pretty()}`",
                                span=block.span,
                                kind="type_mismatch",
                                related=(
                                    RelatedSpan(
                                        fy_sp,
                                        f"block yields `{fy_ty.pretty()}` here",
                                        role="expected",
                                    ),
                                ),
                                facts={
                                    "expected_type": fy_ty.pretty(),
                                    "found_type": "unit",
                                },
                            )
                        else:
                            self.errors.error(
                                code="E2001",
                                message=f"block tail expression has type `{res_ty.pretty()}`, expected `{fy_ty.pretty()}`",
                                span=block.tail_expr.span,
                                kind="type_mismatch",
                                related=(
                                    RelatedSpan(
                                        fy_sp,
                                        f"block yields `{fy_ty.pretty()}` here",
                                        role="expected",
                                    ),
                                ),
                                facts={
                                    "expected_type": fy_ty.pretty(),
                                    "found_type": res_ty.pretty(),
                                },
                            )
                        res_ty = ERROR_TY
            else:
                block_terminated = self._cf_diverged
                if frame.yield_types:
                    y_ty = (
                        expected
                        if (expected is not None and not is_error_type(expected))
                        else (first_yield[0] if first_yield is not None else ERROR_TY)
                    )
                    if not block_terminated and not is_unit_or_void(y_ty) and not is_error_type(y_ty):
                        rel = (
                            (
                                RelatedSpan(
                                    first_yield[1],
                                    f"block yields `{first_yield[0].pretty()}` here",
                                    role="expected",
                                ),
                            )
                            if first_yield is not None
                            else ()
                        )
                        self.errors.error(
                            code="E2001",
                            message=f"block may fall through with `unit`, but yields `{y_ty.pretty()}`",
                            span=block.span,
                            kind="type_mismatch",
                            related=rel,
                            facts={
                                "expected_type": y_ty.pretty(),
                                "found_type": "unit",
                            },
                        )
                    res_ty = y_ty
                elif block_terminated and expected is not None:
                    res_ty = expected
                else:
                    res_ty = UNIT_TY
                    if (
                        expected is not None
                        and not is_error_type(expected)
                        and not is_unit_or_void(expected)
                    ):
                        self.errors.error(
                            code="E2001",
                            message=f"block returns `unit`, expected `{expected.pretty()}`",
                            span=block.span,
                            kind="type_mismatch",
                            facts={
                                "expected_type": expected.pretty(),
                                "found_type": "unit",
                            },
                        )
                        res_ty = ERROR_TY

            # Update control-flow divergence exiting THIS block:
            # If any path yielded directly to THIS block (`bid`), this block produces a value
            # and code after it is reachable (`_cf_diverged = False`).
            if self._cf_diverged:
                if bid in self._cf_escaped_targets:
                    self._cf_diverged = False
                    self._cf_escaped_targets = set()
        finally:
            self._block_frames.pop()
            self._pop_scope()
        return self._record_expr(block, res_ty)

    def _check_stmt(self, stmt: Stmt) -> None:
        """Check one statement, then drop the row-write guards it made stale."""
        loop = isinstance(stmt, (WhileStmt, ForStmt, ForEachStmt, ParForStmt))
        if loop:
            # A later pass sees what an earlier one wrote.
            self._kill_row_guards(stmt)
        self._check_stmt_kind(stmt)
        if not loop:
            self._kill_row_guards(stmt)

    def _kill_row_guards(self, node: object) -> None:
        """Forget `if` guards over values that `node` may write.

        A guard proves a table invariant at a write only while the locals and
        row fields it read still hold what it tested.
        """
        if all(g is None for g in self._row_field_guards):
            return
        names: Set[str] = set()
        cols: Set[str] = set()
        self._collect_writes(node, names, cols, set())
        if not names and not cols:
            return
        for i, guard in enumerate(self._row_field_guards):
            if guard is not None:
                self._row_field_guards[i] = self._still_true(guard, names, cols)

    def _still_true(self, guard: Expr, names: Set[str], cols: Set[str]) -> Optional[Expr]:
        """The conjuncts of `guard` that no write touched, or None."""
        if isinstance(guard, BinExpr) and guard.op in ("&&", "and"):
            left = self._still_true(guard.left, names, cols)
            right = self._still_true(guard.right, names, cols)
            if left is None or right is None:
                return left if right is None else right
            return BinExpr(op=guard.op, left=left, right=right, span=guard.span)
        return None if self._reads_any(guard, names, cols) else guard

    def _collect_writes(self, node: object, names: Set[str], cols: Set[str], seen: Set[str]) -> None:
        """Names and row fields `node` may write; `*` in `cols` means any field."""
        if isinstance(node, (list, tuple)):
            for child in node:
                self._collect_writes(child, names, cols, seen)
            return
        if not is_dataclass(node) or isinstance(node, SourceSpan):
            return
        if isinstance(node, AssignStmt):
            target: Expr = node.target
            by_field = False
            while isinstance(target, (FieldExpr, IndexExpr)):
                if isinstance(target, FieldExpr):
                    cols.add(target.field)
                    by_field = True
                target = target.target
            # `row.hp = ...` changes `hp`, not what `row.k` reads.
            if isinstance(target, IdentExpr) and not by_field:
                names.add(target.name)
        elif isinstance(node, CallExpr):
            callee = node.callee
            for arg in node.args:
                if isinstance(arg, UnaryExpr) and arg.op == "&" and isinstance(arg.operand, IdentExpr):
                    names.add(arg.operand.name)
            if isinstance(callee, FieldExpr):
                if callee.field in ("delete", "move_state", "restore", "apply_patch"):
                    cols.add("*")
            elif isinstance(callee, IdentExpr):
                info = self.fns.get(callee.name)
                if info is not None:
                    for arg, param in zip(node.args, info.params):
                        if param.by_ref and isinstance(arg, IdentExpr):
                            names.add(arg.name)
                    if callee.name not in seen:
                        seen.add(callee.name)
                        self._collect_writes(info.ast_node.body, set(), cols, seen)
                elif self._lookup(callee.name) is not None:
                    cols.add("*")  # a closure or function pointer
        for f in fields(node):
            if f.name != "span":
                self._collect_writes(getattr(node, f.name), names, cols, seen)

    def _reads_any(self, node: object, names: Set[str], cols: Set[str]) -> bool:
        if isinstance(node, (list, tuple)):
            return any(self._reads_any(child, names, cols) for child in node)
        if not is_dataclass(node) or isinstance(node, SourceSpan):
            return False
        if isinstance(node, IdentExpr):
            return node.name in names
        if isinstance(node, FieldExpr) and (node.field in cols or "*" in cols):
            return True
        return any(self._reads_any(getattr(node, f.name), names, cols) for f in fields(node) if f.name != "span")

    def _check_stmt_kind(self, stmt: Stmt) -> None:
        if isinstance(stmt, LetStmt):
            ann_ty: Optional[Type] = None
            if stmt.type_expr is not None:
                ann_ty = self._resolve_te(stmt.type_expr, allow_void=False)

            # Case 1: uninitialized declaration `x: T` (definite assignment tracked)
            if stmt.init is None:
                if stmt.is_const:
                    raise ZcError.single(
                        code="E2001",
                        message="`const` declaration requires an initializer",
                        span=stmt.span,
                    )
                if ann_ty is None:
                    raise ZcError.single(
                        code="E2001",
                        message="variable declaration without initializer requires an explicit type annotation",
                        span=stmt.span,
                    )
                if not isinstance(stmt.bind, IdentBind):
                    raise ZcError.single(
                        code="E2001",
                        message="tuple destructuring declaration requires an initializer",
                        span=stmt.span,
                    )
                self.bind_types[id(stmt.bind)] = ann_ty
                self._bind(
                    stmt.bind.name,
                    ann_ty,
                    is_mut=stmt.bind.is_mut,
                    mult=mult_from_qual(stmt.bind.mult),
                    span=stmt.bind.span,
                    initialized=False,
                    decl_span=stmt.span,
                    track_unused=True,
                )
                return

            # Case 2: explicit `uninit` opt-out `buf: u8[4096] := uninit`
            if stmt.is_uninit or isinstance(stmt.init, UninitExpr):
                if stmt.is_const:
                    raise ZcError.single(
                        code="E2001",
                        message="`const` declaration cannot be initialized with `uninit`",
                        span=stmt.span,
                    )
                if ann_ty is None:
                    raise ZcError.single(
                        code="E2001",
                        message="`uninit` requires an explicit type annotation, e.g. `buf: u8[4096] := uninit`",
                        span=stmt.span,
                        hint="add `: Type` before `:= uninit`",
                    )
                self._record_expr(stmt.init, ann_ty)
                self._bind_let_pattern(stmt.bind, ann_ty, stmt.span)
                return

            # Case 3: regular initialized declaration
            if ann_ty is not None:
                try:
                    init_ty = self._check_expr(stmt.init, ann_ty)
                except ZcError as exc:
                    if stmt.type_expr is not None and exc.diagnostics and not exc.diagnostics[0].related:
                        d0 = exc.diagnostics[0]
                        rel = (
                            RelatedSpan(
                                stmt.type_expr.span,
                                f"expected `{ann_ty.pretty()}` due to this type annotation",
                                role="expected",
                            ),
                        )
                        raise ZcError(
                            (
                                Diagnostic(
                                    code=d0.code,
                                    severity=d0.severity,
                                    message=d0.message,
                                    span=d0.span,
                                    hint=d0.hint,
                                    kind=d0.kind,
                                    root=d0.root,
                                    related=rel,
                                    facts=dict(d0.facts),
                                    fixes=d0.fixes,
                                ),
                                *exc.diagnostics[1:],
                            ),
                            exit_code=exc.exit_code,
                        ) from exc
                    raise
                if is_error_type(init_ty):
                    init_ty = ann_ty
            else:
                init_ty = self._synth_expr(stmt.init)
            self._bind_let_pattern(stmt.bind, init_ty, stmt.span)
            if isinstance(stmt.bind, IdentBind):
                nb = self._lookup(stmt.bind.name)
                if nb is not None:
                    if isinstance(init_ty, SliceTy):
                        aroot = self._extract_slice_alias_root(stmt.init)
                        if aroot is not None:
                            self._slice_alias_roots[nb.var_id] = aroot
                        if self._slice_expr_has_nonzero_offset(stmt.init):
                            self._slice_alias_has_offset.add(nb.var_id)
                    if is_int_type(init_ty):
                        aff = self._extract_guard_affine(stmt.init)
                        if aff is not None:
                            if aff[0] is not None and aff[0] != nb.var_id:
                                self._branch_guards.var_eq_affine[nb.var_id] = (aff[0], aff[1])
                            elif aff[0] is None:
                                self._branch_guards.refine_const_bound(nb.var_id, aff[1], aff[1])
            return

        if isinstance(stmt, BlockYieldStmt):
            target_frame: Optional[_BlockYieldFrame] = None
            if stmt.label is None:
                if self._block_frames:
                    target_frame = self._block_frames[-1]
            else:
                for fr in reversed(self._block_frames):
                    if fr.label == stmt.label:
                        target_frame = fr
                        break
            if target_frame is None:
                if stmt.label is not None:
                    raise ZcError.single(
                        code="E2001",
                        message=f"unknown block label `:{stmt.label}`",
                        span=stmt.span,
                        hint="label must name an enclosing labeled block `lbl: { ... }`",
                        kind="unknown_label",
                        facts={"label": stmt.label},
                    )
                raise ZcError.single(
                    code="E2001",
                    message="block yield `=>` outside of block",
                    span=stmt.span,
                )

            self.block_yield_targets[id(stmt)] = target_frame.block_id
            self.block_has_yields.add(target_frame.block_id)

            prev_non_err = [
                (yt, ysp) for yt, ysp in target_frame.yield_types if not is_error_type(yt)
            ]
            exp_ty: Optional[Type] = target_frame.expected
            related_exp: Tuple[RelatedSpan, ...] = ()
            if exp_ty is None and prev_non_err:
                exp_ty = prev_non_err[0][0]
                related_exp = (
                    RelatedSpan(
                        prev_non_err[0][1],
                        f"previous block yield had type `{exp_ty.pretty()}` here",
                        role="expected",
                    ),
                )

            if stmt.value is None:
                y_ty: Type = UNIT_TY
                if exp_ty is not None and not is_error_type(exp_ty) and not is_unit_or_void(exp_ty):
                    try:
                        self._raise_type_mismatch(
                            exp_ty,
                            UNIT_TY,
                            stmt.span,
                            message=f"block yield returns `unit`, expected `{exp_ty.pretty()}`",
                            related=related_exp,
                        )
                    except ZcError as exc:
                        self.errors.extend(exc.diagnostics)
                        y_ty = ERROR_TY
            else:
                try:
                    if exp_ty is not None and not is_error_type(exp_ty):
                        y_ty = self._check_expr(stmt.value, exp_ty)
                    else:
                        y_ty = self._synth_expr(stmt.value)
                except ZcError as exc:
                    if related_exp and exc.diagnostics and not exc.diagnostics[0].related:
                        d0 = exc.diagnostics[0]
                        self.errors.add(
                            Diagnostic(
                                code=d0.code,
                                severity=d0.severity,
                                message=d0.message,
                                span=d0.span,
                                hint=d0.hint,
                                kind=d0.kind,
                                root=d0.root,
                                related=related_exp,
                                facts=dict(d0.facts),
                                fixes=d0.fixes,
                            )
                        )
                        self.errors.extend(exc.diagnostics[1:])
                    else:
                        self.errors.extend(exc.diagnostics)
                    y_ty = ERROR_TY

            target_frame.yield_types.append((y_ty, stmt.span))
            self._cf_diverged = True
            self._cf_escaped_targets = {target_frame.block_id}
            return

        if isinstance(stmt, AssignStmt):
            # ZC 2.0: direct row-view column assignment `e.col = val` / `e.col += val`
            if isinstance(stmt.target, FieldExpr):
                base_ty = self._try_synth_row_view_target(stmt.target.target)
                if isinstance(base_ty, RowViewTy):
                    self._check_row_col_assign(stmt, stmt.target, base_ty)
                    return

            # Simple assignment `x = rhs` to a bare variable initializes `x` without reading `x` first!
            if isinstance(stmt.target, IdentExpr) and stmt.op is None:
                binding = self._lookup(stmt.target.name)
                if binding is None:
                    self._raise_unknown_symbol(
                        stmt.target.name,
                        stmt.target.span,
                        is_call=False,
                        message=f"undefined variable `{stmt.target.name}` in assignment",
                    )
                assert binding is not None
                is_first_init = binding.var_id not in self._assigned
                if not binding.is_mut and not is_first_init:
                    raise ZcError.single(
                        code="E2001",
                        message=f"cannot assign to immutable binding `{stmt.target.name}` (declare with `mut`)",
                        span=stmt.span,
                        related=(
                            RelatedSpan(
                                binding.span,
                                f"`{stmt.target.name}` declared immutable here",
                                role="definition",
                            ),
                        ),
                    )
                self._record_expr(stmt.target, binding.ty)
                if not is_error_type(binding.ty):
                    self._check_expr(stmt.value, binding.ty)
                self._assigned.add(binding.var_id)
                self._missing_branch_spans.pop(binding.var_id, None)
                self._branch_guards.invalidate_var(binding.var_id)
                if isinstance(binding.ty, SliceTy):
                    aroot = self._extract_slice_alias_root(stmt.value)
                    if aroot is not None:
                        self._slice_alias_roots[binding.var_id] = aroot
                    else:
                        self._slice_alias_roots.pop(binding.var_id, None)
                    if self._slice_expr_has_nonzero_offset(stmt.value):
                        self._slice_alias_has_offset.add(binding.var_id)
                    else:
                        self._slice_alias_has_offset.discard(binding.var_id)
                if is_int_type(binding.ty):
                    aff = self._extract_guard_affine(stmt.value)
                    if aff is not None:
                        if aff[0] is not None and aff[0] != binding.var_id:
                            self._branch_guards.var_eq_affine[binding.var_id] = (aff[0], aff[1])
                        elif aff[0] is None:
                            self._branch_guards.refine_const_bound(binding.var_id, aff[1], aff[1])
                return

            lhs_ty = self._check_lvalue(stmt.target, stmt.span)
            if isinstance(stmt.target, IdentExpr):
                b_mut = self._lookup(stmt.target.name)
                if b_mut is not None:
                    self._branch_guards.invalidate_var(b_mut.var_id)
            if is_error_type(lhs_ty):
                return
            if stmt.op is None:
                self._check_expr(stmt.value, lhs_ty)
            elif stmt.op in ("+", "-", "*", "/"):
                if not is_numeric_type(lhs_ty):
                    raise ZcError.single(
                        code="E2001",
                        message=f"compound assignment `{stmt.op}=` requires numeric target, found `{lhs_ty.pretty()}`",
                        span=stmt.span,
                    )
                self._check_expr(stmt.value, lhs_ty)
            elif stmt.op in ("&", "|", "^") and isinstance(lhs_ty, FlagsTy):
                self._check_expr(stmt.value, lhs_ty)
            elif stmt.op in ("%", "&", "|", "^"):
                if not is_int_type(lhs_ty):
                    raise ZcError.single(
                        code="E2001",
                        message=f"compound assignment `{stmt.op}=` requires integer target, found `{lhs_ty.pretty()}`",
                        span=stmt.span,
                    )
                self._check_expr(stmt.value, lhs_ty)
            elif stmt.op in ("<<", ">>"):
                if not is_int_type(lhs_ty):
                    raise ZcError.single(
                        code="E2001",
                        message=f"compound shift `{stmt.op}=` requires integer target, found `{lhs_ty.pretty()}`",
                        span=stmt.span,
                    )
                if self._is_unsuffixed_int_lit(stmt.value):
                    self._check_expr(stmt.value, lhs_ty)
                else:
                    rty = self._synth_expr(stmt.value)
                    if not is_error_type(rty) and not is_int_type(rty):
                        raise ZcError.single(
                            code="E2001",
                            message=f"compound shift `{stmt.op}=` count must be integer, found `{rty.pretty()}`",
                            span=stmt.value.span,
                        )
            else:
                raise ZcError.single(
                    code="E2001",
                    message=f"unsupported compound assignment operator `{stmt.op}=`",
                    span=stmt.span,
                )
            return

        if isinstance(stmt, WhileStmt):
            if stmt.label is not None and stmt.label in self._loop_labels:
                raise ZcError.single(
                    code="E2004",
                    message=f"duplicate nested loop label `{stmt.label}`",
                    span=stmt.span,
                )
            self._push_scope()
            self._loop_labels.append(stmt.label)
            before_assigned = set(self._assigned)
            before_guards = self._branch_guards.copy()
            mut_vids = self._collect_mutated_var_ids(stmt.body)
            for ci in stmt.cond_inits:
                if not ci.is_decl:
                    cb = self._lookup(ci.name)
                    if cb is not None:
                        mut_vids.add(cb.var_id)
            for vid in mut_vids:
                self._branch_guards.invalidate_var(vid)
            try:
                self._check_cond_inits_and_cond(
                    stmt, stmt.cond_inits, stmt.cond, stmt.is_bare_decl_cond
                )
                for inv_e in stmt.invariants:
                    self._check_expr(inv_e, BOOL_TY)
                if stmt.decreases is not None:
                    dec_ty = self._synth_expr(stmt.decreases)
                    if not is_int_type(dec_ty):
                        raise ZcError.single(
                            code="E2001",
                            message=f"`decreases(...)` variant expression must have an integer type, found `{dec_ty.pretty()}`",
                            span=stmt.decreases.span,
                        )
                self._extract_branch_facts(stmt.cond, True, self._branch_guards)
                saved_pg = list(self._active_path_guards)
                saved_inv = list(self._active_invariants)
                self._active_path_guards.append((stmt.cond, True))
                self._active_invariants.extend(stmt.invariants)
                try:
                    self._check_block(stmt.body, expected=None)
                finally:
                    self._active_path_guards = saved_pg
                    self._active_invariants = saved_inv
                for vid in self._assigned - before_assigned:
                    self._missing_branch_spans.setdefault(vid, stmt.span)
            finally:
                self._assigned = before_assigned
                self._cf_diverged = False
                self._cf_escaped_targets = set()
                self._branch_guards = before_guards
                for vid in mut_vids:
                    self._branch_guards.invalidate_var(vid)
                self._loop_labels.pop()
                self._pop_scope()
            return

        if isinstance(stmt, ForEachStmt):
            self._check_for_each_stmt(stmt)
            return

        if isinstance(stmt, ForStmt):
            if stmt.label is not None and stmt.label in self._loop_labels:
                raise ZcError.single(
                    code="E2004",
                    message=f"duplicate nested loop label `{stmt.label}`",
                    span=stmt.span,
                )
            idx_ty = self._unify_numeric_pair(stmt.start, stmt.end)
            self._push_scope()
            before_assigned = set(self._assigned)
            before_guards = self._branch_guards.copy()
            mut_vids = self._collect_mutated_var_ids(stmt.body)
            for vid in mut_vids:
                self._branch_guards.invalidate_var(vid)
            self._bind(stmt.var, idx_ty, is_mut=False, mult=Mult.MANY, span=stmt.span, initialized=True)
            iv_b = self._lookup(stmt.var)
            if iv_b is not None:
                lo_c = self._eval_guard_const_int(stmt.start)
                hi_c = self._eval_guard_const_int(stmt.end)
                hi_inc = hi_c if (hi_c is None or stmt.inclusive) else (hi_c - 1)
                if lo_c is not None or hi_inc is not None:
                    self._branch_guards.refine_const_bound(iv_b.var_id, lo_c, hi_inc)
            self._loop_labels.append(stmt.label)
            try:
                for inv_e in stmt.invariants:
                    self._check_expr(inv_e, BOOL_TY)
                if stmt.decreases is not None:
                    dec_ty = self._synth_expr(stmt.decreases)
                    if not is_int_type(dec_ty):
                        raise ZcError.single(
                            code="E2001",
                            message=f"`decreases(...)` variant expression must have an integer type, found `{dec_ty.pretty()}`",
                            span=stmt.decreases.span,
                        )
                saved_fb = list(self._active_for_bounds)
                saved_inv = list(self._active_invariants)
                self._active_for_bounds.append((stmt.var, stmt.start, stmt.end, stmt.inclusive))
                self._active_invariants.extend(stmt.invariants)
                try:
                    self._check_block(stmt.body, expected=None)
                finally:
                    self._active_for_bounds = saved_fb
                    self._active_invariants = saved_inv
                for vid in self._assigned - before_assigned:
                    self._missing_branch_spans.setdefault(vid, stmt.span)
            finally:
                self._assigned = before_assigned
                self._cf_diverged = False
                self._cf_escaped_targets = set()
                self._branch_guards = before_guards
                for vid in mut_vids:
                    self._branch_guards.invalidate_var(vid)
                self._loop_labels.pop()
                self._pop_scope()
            return

        if isinstance(stmt, ParForStmt):
            self._check_par_for_stmt(stmt)
            return

        if isinstance(stmt, BreakStmt):
            if not self._loop_labels:
                raise ZcError.single(
                    code="E2001",
                    message="`break`/`stop` outside of loop",
                    span=stmt.span,
                    hint="`break`/`stop` may only be used inside `for` or `while` loops",
                )
            if stmt.label is not None and stmt.label not in self._loop_labels:
                raise ZcError.single(
                    code="E2001",
                    message=f"unknown loop label `{stmt.label}`",
                    span=stmt.span,
                    hint="label must name an enclosing `for` or `while` loop",
                )
            self._cf_diverged = True
            self._cf_escaped_targets = {None}
            return

        if isinstance(stmt, ContinueStmt):
            if not self._loop_labels:
                raise ZcError.single(
                    code="E2001",
                    message="`continue`/`next` outside of loop",
                    span=stmt.span,
                    hint="`continue`/`next` may only be used inside `for` or `while` loops",
                )
            if stmt.label is not None and stmt.label not in self._loop_labels:
                raise ZcError.single(
                    code="E2001",
                    message=f"unknown loop label `{stmt.label}`",
                    span=stmt.span,
                    hint="label must name an enclosing `for` or `while` loop",
                )
            self._cf_diverged = True
            self._cf_escaped_targets = {None}
            return

        if isinstance(stmt, ReturnStmt):
            if stmt.value is None:
                if not is_unit_or_void(self._current_return_type):
                    rel = (
                        (
                            RelatedSpan(
                                self._current_fn_ret_span,
                                f"function `{self._current_fn_name}` returns `{self._current_return_type.pretty()}`",
                                role="expected",
                            ),
                        )
                        if self._current_fn_ret_span is not None
                        else ()
                    )
                    raise ZcError.single(
                        code="E2001",
                        message=f"`return;` with no value in function returning `{self._current_return_type.pretty()}`",
                        span=stmt.span,
                        kind="type_mismatch",
                        related=rel,
                        facts={
                            "expected_type": self._current_return_type.pretty(),
                            "found_type": "unit",
                        },
                    )
            else:
                try:
                    self._check_expr(stmt.value, self._current_return_type)
                except ZcError as exc:
                    if (
                        self._current_fn_ret_span is not None
                        and exc.diagnostics
                        and not exc.diagnostics[0].related
                    ):
                        d0 = exc.diagnostics[0]
                        rel = (
                            RelatedSpan(
                                self._current_fn_ret_span,
                                f"function `{self._current_fn_name}` returns `{self._current_return_type.pretty()}`",
                                role="expected",
                            ),
                        )
                        raise ZcError(
                            (
                                Diagnostic(
                                    code=d0.code,
                                    severity=d0.severity,
                                    message=d0.message,
                                    span=d0.span,
                                    hint=d0.hint,
                                    kind=d0.kind,
                                    root=d0.root,
                                    related=rel,
                                    facts=dict(d0.facts),
                                    fixes=d0.fixes,
                                ),
                                *exc.diagnostics[1:],
                            ),
                            exit_code=exc.exit_code,
                        ) from exc
                    raise
            self._cf_diverged = True
            self._cf_escaped_targets = {None}
            return

        if isinstance(stmt, DeferStmt):
            saved_div = self._cf_diverged
            saved_esc = set(self._cf_escaped_targets)
            self._cf_diverged = False
            self._cf_escaped_targets = set()
            self._check_block(stmt.body, expected=None)
            if self._cf_diverged and None in self._cf_escaped_targets:
                raise ZcError.single(
                    code="E2001",
                    message="`return` is not allowed inside `defer` / `errdefer`",
                    span=stmt.span,
                )
            self._cf_diverged = saved_div
            self._cf_escaped_targets = saved_esc
            return

        if isinstance(stmt, GhostStmt):
            saved_div = self._cf_diverged
            saved_esc = set(self._cf_escaped_targets)
            for gs in stmt.body.stmts:
                self._check_stmt(gs)
            if stmt.body.tail_expr is not None:
                self._synth_expr(stmt.body.tail_expr)
            self._cf_diverged = saved_div
            self._cf_escaped_targets = saved_esc
            return

        if isinstance(stmt, ExprStmt):
            self._synth_expr(stmt.expr)
            return

        raise ZcError.single(
            code="E2001",
            message=f"unsupported statement `{type(stmt).__name__}`",
            span=getattr(stmt, "span", None),
        )

    def _bind_let_pattern(self, bind: LetBind, ty: Type, span: SourceSpan) -> None:
        self.bind_types[id(bind)] = ty
        if isinstance(bind, IdentBind):
            self._bind(
                bind.name,
                ty,
                is_mut=bind.is_mut,
                mult=mult_from_qual(bind.mult),
                span=bind.span,
                initialized=True,
                decl_span=span,
                track_unused=True,
            )
            return
        if isinstance(bind, TupleBind):
            if is_error_type(ty):
                for sub_b in bind.elems:
                    self._bind_let_pattern(sub_b, ERROR_TY, span)
                return
            if not isinstance(ty, TupleTy):
                raise ZcError.single(
                    code="E2001",
                    message=f"cannot destructure non-tuple type `{ty.pretty()}`",
                    span=bind.span,
                )
            if len(bind.elems) != len(ty.elems):
                raise ZcError.single(
                    code="E2001",
                    message=f"tuple destructuring expected {len(ty.elems)} elements, found {len(bind.elems)}",
                    span=bind.span,
                )
            for sub_b, sub_t in zip(bind.elems, ty.elems):
                self._bind_let_pattern(sub_b, sub_t, span)
            return

    def _check_lvalue(self, target: Expr, stmt_span: SourceSpan) -> Type:
        # Walk to base identifier to verify mutability
        cur: Expr = target
        has_index = False
        while isinstance(cur, (FieldExpr, IndexExpr)):
            if isinstance(cur, IndexExpr):
                has_index = True
            cur = cur.target
        if not isinstance(cur, IdentExpr):
            raise ZcError.single(
                code="E2001",
                message="invalid assignment target",
                span=target.span,
            )
        binding = self._lookup(cur.name)
        if binding is None:
            self._raise_unknown_symbol(
                cur.name,
                cur.span,
                is_call=False,
                message=f"undefined variable `{cur.name}` in assignment",
            )
        assert binding is not None
        self._used_vars.add(binding.var_id)
        assert binding is not None
        if is_error_type(binding.ty):
            return ERROR_TY
        if not binding.is_mut and not (has_index and binding.mult == Mult.ONE):
            if has_index and isinstance(binding.ty, SliceTy) and binding.ty.is_mut:
                pass
            elif has_index and isinstance(binding.ty, SliceTy) and not binding.ty.is_mut:
                raise ZcError.single(
                    code="E2001",
                    message=f"cannot mutate element through immutable `{binding.ty.pretty()}` `{cur.name}` (use `MutSlice<{binding.ty.elem.pretty()}>`)",
                    span=stmt_span,
                )
            else:
                raise ZcError.single(
                    code="E2001",
                    message=f"cannot assign to immutable binding `{cur.name}` (declare with `mut`)",
                    span=stmt_span,
                )
        elif has_index and isinstance(binding.ty, SliceTy) and not binding.ty.is_mut:
            raise ZcError.single(
                code="E2001",
                message=f"cannot mutate element through immutable `{binding.ty.pretty()}` `{cur.name}` (use `MutSlice<{binding.ty.elem.pretty()}>`)",
                span=stmt_span,
            )
        return self._synth_expr(target)

    # ------------------------------------------------------------------
    # Bidirectional Expressions
    # ------------------------------------------------------------------

    def _is_unsuffixed_int_lit(self, expr: Expr) -> bool:
        if isinstance(expr, LitExpr) and expr.kind == "int" and expr.suffix is None:
            return True
        if isinstance(expr, UnaryExpr) and expr.op == "-":
            return self._is_unsuffixed_int_lit(expr.operand)
        return False

    def _is_unsuffixed_float_lit(self, expr: Expr) -> bool:
        if isinstance(expr, LitExpr) and expr.kind == "float" and expr.suffix is None:
            return True
        if isinstance(expr, UnaryExpr) and expr.op == "-":
            return self._is_unsuffixed_float_lit(expr.operand)
        return False

    def _handle_hole_expr(self, expr: HoleExpr, expected: Optional[Type]) -> Type:
        """Record a typed/synthesis hole (`_?`, `hole(...)`, `synth(...)`) and emit non-fatal `E2090`."""
        eff_expected: Optional[Type] = (
            expected
            if (expected is not None and not is_error_type(expected))
            else (
                self._expected_hint_ty
                if (self._expected_hint_ty is not None and not is_error_type(self._expected_hint_ty))
                else None
            )
        )
        seen_names: Set[str] = set()
        in_scope_list: List[Tuple[str, Type, bool]] = []
        const_bounds_list: List[Tuple[str, Optional[int], Optional[int]]] = []
        for scope in reversed(self._scopes):
            for b in scope.values():
                if b.name in seen_names:
                    continue
                if b.var_id not in self._assigned:
                    continue
                seen_names.add(b.name)
                in_scope_list.append((b.name, b.ty, b.is_mut))
                if b.var_id in self._branch_guards.const_bounds:
                    lo, hi = self._branch_guards.const_bounds[b.var_id]
                    const_bounds_list.append((b.name, lo, hi))
        for cname, cinfo in self.consts.items():
            if cname not in seen_names:
                seen_names.add(cname)
                in_scope_list.append((cname, cinfo.ty, False))

        reqs = self._current_fn_node.requires if self._current_fn_node is not None else ()
        enss = self._current_fn_node.ensures if self._current_fn_node is not None else ()
        hinfo = HoleInfo(
            hole_expr=expr,
            name=expr.name,
            is_synth=expr.is_synth,
            span=expr.span,
            expected_type=eff_expected,
            enclosing_fn=self._current_fn_name,
            enclosing_fn_node=self._current_fn_node,
            in_scope=tuple(in_scope_list),
            path_guards=tuple(self._active_path_guards),
            requires=reqs,
            ensures=enss,
            invariants=tuple(self._active_invariants),
            for_bounds=tuple(self._active_for_bounds),
            const_bounds=tuple(const_bounds_list),
        )
        self.holes.append(hinfo)

        exp_str = eff_expected.pretty() if eff_expected is not None else "<unknown>"
        if expr.is_synth:
            label = f'synth("{expr.name}")' if expr.name else "synth()"
            msg = f"synthesis hole `{label}` requires type `{exp_str}` in `{self._current_fn_name or '<top>'}`"
        else:
            label = f'hole("{expr.name}")' if expr.name else "_?"
            msg = f"typed hole `{label}` requires type `{exp_str}` in `{self._current_fn_name or '<top>'}`"
        self.errors.error(
            code="E2090",
            message=msg,
            span=expr.span,
            hint="run `zc holes <file.zc>` to inspect bounds/candidates or `zc synth <file.zc> --apply` to synthesize a verified replacement",
            kind="typed_hole",
            facts={
                "hole_name": expr.name,
                "is_synth": expr.is_synth,
                "expected_type": exp_str,
                "enclosing_fn": self._current_fn_name,
                "in_scope": {n: t.pretty() for n, t, _ in in_scope_list},
            },
        )
        if expected is not None and not is_error_type(expected):
            return self._record_expr(expr, expected)
        return self._record_expr(expr, ERROR_TY)

    def _unify_numeric_pair(
        self,
        left: Expr,
        right: Expr,
        preferred: Optional[Type] = None,
        *,
        allow_float: bool = False,
    ) -> Type:
        """Synthesize/check a pair of expressions expecting matching numeric types."""
        pred = is_numeric_type if allow_float else is_int_type
        kind_desc = "numeric" if allow_float else "integer"

        if isinstance(left, HoleExpr) and isinstance(right, HoleExpr):
            target = preferred if (preferred is not None and pred(preferred)) else None
            self._handle_hole_expr(left, target)
            self._handle_hole_expr(right, target)
            return target if target is not None else ERROR_TY
        if isinstance(left, HoleExpr):
            rt = (
                self._check_expr(right, preferred)
                if (preferred is not None and pred(preferred) and self._is_unsuffixed_int_lit(right))
                else self._synth_expr(right)
            )
            target = rt if (not is_error_type(rt) and pred(rt)) else preferred
            self._handle_hole_expr(left, target)
            return target if target is not None else ERROR_TY
        if isinstance(right, HoleExpr):
            lt = (
                self._check_expr(left, preferred)
                if (preferred is not None and pred(preferred) and self._is_unsuffixed_int_lit(left))
                else self._synth_expr(left)
            )
            target = lt if (not is_error_type(lt) and pred(lt)) else preferred
            self._handle_hole_expr(right, target)
            return target if target is not None else ERROR_TY

        l_unint = self._is_unsuffixed_int_lit(left)
        r_unint = self._is_unsuffixed_int_lit(right)
        l_unflt = allow_float and self._is_unsuffixed_float_lit(left)
        r_unflt = allow_float and self._is_unsuffixed_float_lit(right)

        if l_unint and not r_unint:
            rt = self._synth_expr(right)
            if is_error_type(rt):
                return ERROR_TY
            if not is_int_type(rt):
                raise ZcError.single(
                    code="E2001",
                    message=f"expected integer type, found `{rt.pretty()}`",
                    span=right.span,
                )
            self._check_expr(left, rt)
            return rt
        if r_unint and not l_unint:
            lt = self._synth_expr(left)
            if is_error_type(lt):
                return ERROR_TY
            if not is_int_type(lt):
                raise ZcError.single(
                    code="E2001",
                    message=f"expected integer type, found `{lt.pretty()}`",
                    span=left.span,
                )
            self._check_expr(right, lt)
            return lt
        if l_unflt and not r_unflt:
            rt = self._synth_expr(right)
            if is_error_type(rt):
                return ERROR_TY
            if not is_float_type(rt):
                raise ZcError.single(
                    code="E2001",
                    message=f"expected floating-point type, found `{rt.pretty()}`",
                    span=right.span,
                )
            self._check_expr(left, rt)
            return rt
        if r_unflt and not l_unflt:
            lt = self._synth_expr(left)
            if is_error_type(lt):
                return ERROR_TY
            if not is_float_type(lt):
                raise ZcError.single(
                    code="E2001",
                    message=f"expected floating-point type, found `{lt.pretty()}`",
                    span=left.span,
                )
            self._check_expr(right, lt)
            return lt
        if l_unint and r_unint and preferred is not None and is_int_type(preferred):
            self._check_expr(left, preferred)
            self._check_expr(right, preferred)
            return preferred
        if l_unflt and r_unflt and preferred is not None and is_float_type(preferred):
            self._check_expr(left, preferred)
            self._check_expr(right, preferred)
            return preferred

        lt = self._synth_expr(left)
        if is_error_type(lt):
            return ERROR_TY
        if not pred(lt):
            raise ZcError.single(
                code="E2001",
                message=f"expected {kind_desc} type, found `{lt.pretty()}`",
                span=left.span,
            )
        rt = self._check_expr(right, lt)
        return ERROR_TY if is_error_type(rt) else rt

    def _check_cond_inits_and_cond(
        self,
        owner_node: object,
        cond_inits: Tuple[CondInit, ...],
        cond: Expr,
        is_bare_decl_cond: bool,
    ) -> None:
        if not cond_inits:
            self._check_expr(cond, BOOL_TY)
            return
        for ci in cond_inits:
            if ci.kind == "assign":
                binding = self._lookup(ci.name)
                if binding is None:
                    self._raise_unknown_symbol(
                        ci.name,
                        ci.span,
                        is_call=False,
                        message=f"undefined variable `{ci.name}` in condition assignment",
                    )
                assert binding is not None
                is_first_init = binding.var_id not in self._assigned
                if not binding.is_mut and not is_first_init:
                    raise ZcError.single(
                        code="E2001",
                        message=f"cannot assign to immutable binding `{ci.name}` in condition",
                        span=ci.span,
                    )
                self._check_expr(ci.init, binding.ty)
                self._assigned.add(binding.var_id)
            else:
                ann_ty: Optional[Type] = None
                if ci.type_expr is not None:
                    ann_ty = self._resolve_te(ci.type_expr, allow_void=False)
                if ann_ty is not None:
                    init_ty = self._check_expr(ci.init, ann_ty)
                else:
                    init_ty = self._synth_expr(ci.init)
                if is_bare_decl_cond and len(cond_inits) == 1 and isinstance(init_ty, OptionTy):
                    self.cond_opt_unwraps[id(owner_node)] = init_ty.elem
                    self.bind_types[id(ci)] = init_ty.elem
                    self._bind(ci.name, init_ty.elem, is_mut=True, mult=None, span=ci.span, initialized=True)
                    self._record_expr(cond, init_ty.elem)
                    return
                self.bind_types[id(ci)] = init_ty
                self._bind(ci.name, init_ty, is_mut=True, mult=None, span=ci.span, initialized=True)
        self._check_expr(cond, BOOL_TY)

    def _unsuffixed_int_lit_val(self, expr: Expr) -> Optional[int]:
        if isinstance(expr, LitExpr) and expr.kind == "int" and expr.suffix is None and isinstance(expr.value, int):
            return expr.value
        if isinstance(expr, UnaryExpr) and expr.op == "-":
            iv = self._unsuffixed_int_lit_val(expr.operand)
            return -iv if iv is not None else None
        return None

    def _check_comparison_pair(self, left: Expr, op: str, right: Expr, span: SourceSpan) -> None:
        is_eq = op in ("==", "!=")
        l_unint = self._is_unsuffixed_int_lit(left)
        r_unint = self._is_unsuffixed_int_lit(right)
        l_unflt = self._is_unsuffixed_float_lit(left)
        r_unflt = self._is_unsuffixed_float_lit(right)

        def _check_unint_against(lit_e: Expr, peer_ty: Type) -> None:
            if not is_int_type(peer_ty):
                self._check_expr(lit_e, peer_ty)
                return
            v = self._unsuffixed_int_lit_val(lit_e)
            lo, hi = int_type_bounds(peer_ty)
            if v is not None and lo <= v <= hi:
                self._check_expr(lit_e, peer_ty)
            elif v is not None and v < 0:
                self._check_expr(lit_e, I64_TY)
            elif v is not None and v > (1 << 63) - 1:
                self._check_expr(lit_e, U64_TY)
            else:
                self._check_expr(lit_e, I64_TY)

        if l_unint and not r_unint:
            rt = self._synth_expr(right)
            if is_error_type(rt):
                return
            if is_int_type(rt):
                _check_unint_against(left, rt)
                return
            self._check_expr(left, rt)
            return
        if r_unint and not l_unint:
            lt = self._synth_expr(left)
            if is_error_type(lt):
                return
            if is_int_type(lt):
                _check_unint_against(right, lt)
                return
            self._check_expr(right, lt)
            return
        if l_unflt and not r_unflt:
            rt = self._synth_expr(right)
            if is_error_type(rt):
                return
            self._check_expr(left, rt)
            return
        if r_unflt and not l_unflt:
            lt = self._synth_expr(left)
            if is_error_type(lt):
                return
            self._check_expr(right, lt)
            return

        lt = self._synth_expr(left)
        if is_error_type(lt):
            return
        if is_int_type(lt):
            rt = self._synth_expr(right)
            if is_error_type(rt) or is_int_type(rt):
                return
            raise ZcError.single(
                code="E2001",
                message=f"cannot compare `{lt.pretty()}` with `{rt.pretty()}` using `{op}`",
                span=span,
            )
        if is_float_type(lt):
            self._check_expr(right, lt)
            return
        if is_eq:
            rt = self._check_expr(right, lt)
            if is_error_type(rt):
                return
            is_unit_enum = (
                isinstance(rt, EnumTy)
                and rt.name in self.enums
                and all(not v.payload_types for v in self.enums[rt.name].variants)
            )
            if not is_scalar(rt) and not is_unit_enum:
                raise ZcError.single(
                    code="E2001",
                    message=f"cannot compare values of type `{rt.pretty()}` with `{op}`",
                    span=span,
                )
            return
        raise ZcError.single(
            code="E2001",
            message=f"operator `{op}` requires numeric operands, found `{lt.pretty()}`",
            span=span,
        )

    def _check_int_lit_range(
        self, value: int, ty: Type, span: SourceSpan
    ) -> None:
        if isinstance(ty, PrimTy) and ty.name in _INT_LITERAL_BOUNDS:
            lo, hi = _INT_LITERAL_BOUNDS[ty.name]
            if value < lo or value > hi:
                raise ZcError.single(
                    code="E2001",
                    message=f"integer literal `{value}` is out of range for `{ty.pretty()}` ({lo}..={hi})",
                    span=span,
                )

    def _check_array_fill_expr(
        self, expr: ArrayFillExpr, expected: Optional[FixedArrayTy]
    ) -> Type:
        if expected is None:
            if expr.fill is not None:
                raise ZcError.single(
                    code="E2001",
                    message="cannot infer fixed array length for `[..fill]` initializer; add an explicit `T[N]` type annotation",
                    span=expr.span,
                    hint="annotate the variable or target with an explicit fixed array type `T[N]`",
                )
            # Infer element type & size from prefix + entries (no `..fill`)
            elem_ty: Optional[Type] = None
            all_vals: List[Expr] = [*expr.prefix, *(ent.value for ent in expr.entries)]
            if not all_vals:
                raise ZcError.single(
                    code="E2001",
                    message="empty array initializer requires an explicit `T[N]` type annotation",
                    span=expr.span,
                )
            for v in all_vals:
                if not self._is_unsuffixed_int_lit(v) and not self._is_unsuffixed_float_lit(v):
                    elem_ty = self._synth_expr(v)
                    break
            if elem_ty is None:
                elem_ty = self._synth_expr(all_vals[0])
            if is_error_type(elem_ty):
                return self._record_expr(expr, ERROR_TY)
            if (
                isinstance(elem_ty, (PtrTy, OpaqueTy, SliceTy))
                or contains_ptr_type(elem_ty, self.structs, self.enums)
                or contains_slice_type(elem_ty, self.structs, self.enums)
            ):
                raise ZcError.single(
                    code="E2006",
                    message=f"raw pointer / opaque / borrowed slice type `{elem_ty.pretty()}` is forbidden inside fixed array",
                    span=expr.span,
                )
            raw_plans: List[ArrayInitRangePlan] = []
            max_end = len(expr.prefix)
            for ent in expr.entries:
                st_ty = self._synth_expr(ent.start)
                if not is_error_type(st_ty) and not is_int_type(st_ty):
                    raise ZcError.single(
                        code="E2001",
                        message=f"array initializer index must be integer, found `{st_ty.pretty()}`",
                        span=ent.start.span,
                    )
                lo = self._eval_const_int_expr(ent.start)
                if lo is None:
                    raise ZcError.single(
                        code="E2001",
                        message="array initializer index must be a compile-time constant integer",
                        span=ent.start.span,
                    )
                if ent.end is None:
                    hi_excl = lo + 1
                else:
                    en_ty = self._synth_expr(ent.end)
                    if not is_error_type(en_ty) and not is_int_type(en_ty):
                        raise ZcError.single(
                            code="E2001",
                            message=f"array initializer range end must be integer, found `{en_ty.pretty()}`",
                            span=ent.end.span,
                        )
                    hi_val = self._eval_const_int_expr(ent.end)
                    if hi_val is None:
                        raise ZcError.single(
                            code="E2001",
                            message="array initializer range end must be a compile-time constant integer",
                            span=ent.end.span,
                        )
                    hi_excl = (hi_val + 1) if ent.inclusive else hi_val
                if lo < 0 or hi_excl < lo:
                    raise ZcError.single(
                        code="E2001",
                        message=f"invalid array initializer range [{lo}, {hi_excl})",
                        span=ent.span,
                    )
                if hi_excl > max_end:
                    max_end = hi_excl
                self._check_expr(ent.value, elem_ty)
                raw_plans.append(ArrayInitRangePlan(start=lo, end=hi_excl, value=ent.value))
            if max_end <= 0:
                raise ZcError.single(
                    code="E2001",
                    message="fixed array length must be positive",
                    span=expr.span,
                )
            for el in expr.prefix:
                self._check_expr(el, elem_ty)
            covered: Set[int] = set(range(len(expr.prefix)))
            for p in raw_plans:
                covered.update(range(p.start, p.end))
            for idx in range(max_end):
                if idx not in covered:
                    raise ZcError.single(
                        code="E2001",
                        message=f"array initializer leaves index {idx} uninitialized; add a `..default` fill or cover all {max_end} elements",
                        span=expr.span,
                    )
            self.array_init_plans[id(expr)] = ArrayInitPlan(
                elem_ty=elem_ty,
                size=max_end,
                prefix=expr.prefix,
                entries=tuple(raw_plans),
                fill=None,
            )
            return self._record_expr(expr, FixedArrayTy(elem_ty, max_end))

        size = expected.size
        elem_ty = expected.elem
        if len(expr.prefix) > size:
            raise ZcError.single(
                code="E2001",
                message=f"array initializer has {len(expr.prefix)} prefix element(s), exceeding array length {size}",
                span=expr.span,
            )
        for el in expr.prefix:
            self._check_expr(el, elem_ty)

        entry_plans: List[ArrayInitRangePlan] = []
        for ent in expr.entries:
            st_ty = self._synth_expr(ent.start)
            if not is_error_type(st_ty) and not is_int_type(st_ty):
                raise ZcError.single(
                    code="E2001",
                    message=f"array initializer index must be integer, found `{st_ty.pretty()}`",
                    span=ent.start.span,
                )
            lo = self._eval_const_int_expr(ent.start)
            if lo is None:
                raise ZcError.single(
                    code="E2001",
                    message="array initializer index must be a compile-time constant integer",
                    span=ent.start.span,
                )
            if ent.end is None:
                if lo < 0 or lo >= size:
                    raise ZcError.single(
                        code="E2001",
                        message=f"array initializer index `{lo}` out of bounds for array of length {size} (0..{size})",
                        span=ent.span,
                    )
                hi_excl = lo + 1
            else:
                en_ty = self._synth_expr(ent.end)
                if not is_error_type(en_ty) and not is_int_type(en_ty):
                    raise ZcError.single(
                        code="E2001",
                        message=f"array initializer range end must be integer, found `{en_ty.pretty()}`",
                        span=ent.end.span,
                    )
                hi_val = self._eval_const_int_expr(ent.end)
                if hi_val is None:
                    raise ZcError.single(
                        code="E2001",
                        message="array initializer range end must be a compile-time constant integer",
                        span=ent.end.span,
                    )
                hi_excl = (hi_val + 1) if ent.inclusive else hi_val
                op_s = "..=" if ent.inclusive else ".."
                if lo < 0 or hi_excl > size:
                    raise ZcError.single(
                        code="E2001",
                        message=f"array initializer range `{lo}{op_s}{hi_val}` is out of bounds for array of length {size} (0..{size})",
                        span=ent.span,
                    )
                if lo > hi_excl:
                    raise ZcError.single(
                        code="E2001",
                        message=f"array initializer range `{lo}{op_s}{hi_val}` has start > end",
                        span=ent.span,
                    )
            self._check_expr(ent.value, elem_ty)
            entry_plans.append(ArrayInitRangePlan(start=lo, end=hi_excl, value=ent.value))

        if expr.fill is not None:
            self._check_expr(expr.fill, elem_ty)
        else:
            covered_e: Set[int] = set(range(len(expr.prefix)))
            for p in entry_plans:
                covered_e.update(range(p.start, p.end))
            for idx in range(size):
                if idx not in covered_e:
                    raise ZcError.single(
                        code="E2001",
                        message=f"array initializer leaves index {idx} uninitialized; add a `..default` fill or cover all {size} elements",
                        span=expr.span,
                    )

        self.array_init_plans[id(expr)] = ArrayInitPlan(
            elem_ty=elem_ty,
            size=size,
            prefix=expr.prefix,
            entries=tuple(entry_plans),
            fill=expr.fill,
        )
        return self._record_expr(expr, expected)

    def _check_raw_slice(self, expr: CallExpr, expected: Type) -> Type:
        """`raw_slice(p, n)`: a `T[]` view of `n` elements at `p`, inside `raw { ... }`.

        The caller vouches that the memory holds `n` aligned `T` for as long as the slice lives.
        """
        if self._raw_depth <= 0:
            raise ZcError.single(
                code="E2008",
                message="`raw_slice(...)` is only allowed inside a `raw { ... }` block",
                span=expr.span,
                hint="wrap `raw_slice(...)` in `raw { ... }`",
            )
        if not isinstance(expected, SliceTy):
            self._raise_type_mismatch(expected, SliceTy(U8_TY, is_mut=False), expr.span)
        if len(expr.args) != 2:
            raise ZcError.single(
                code="E2001",
                message=f"`raw_slice` expects 2 arguments (ptr, len), found {len(expr.args)}",
                span=expr.span,
            )
        pty = self._with_extern_arg(False, lambda: self._synth_expr(expr.args[0]))
        if not isinstance(pty, PtrTy) or pty.elem not in (U8_TY, expected.elem):
            raise ZcError.single(
                code="E2001",
                message=f"`raw_slice` requires `*u8` or `*{expected.elem.pretty()}`, found `{pty.pretty()}`",
                span=expr.args[0].span,
            )
        if pty.is_const and expected.is_mut:
            raise ZcError.single(
                code="E2001",
                message="a read-only pointer only gives a `const` slice",
                span=expr.args[0].span,
            )
        nty = self._with_extern_arg(False, lambda: self._synth_expr(expr.args[1]))
        if not is_int_type(nty):
            raise ZcError.single(
                code="E2001",
                message=f"`raw_slice` length must be integer, found `{nty.pretty()}`",
                span=expr.args[1].span,
            )
        self.call_targets[id(expr)] = CallTargetInfo(kind="builtin", name="raw_slice")
        return self._record_expr(expr, expected)

    def _refuse_unused_view_clauses(self, item: IncrementalViewDef) -> None:
        """Refuse a clause the view's generated code would not run, so none is dropped in silence."""
        bad: List[Tuple[str, Optional[Expr]]] = [("select", item.select_expr)]
        why = "is not implemented"
        if item.query_kind != "from":
            bad.append(("group_by", item.group_by_expr))
            why = f"is not implemented for a `{item.query_kind}` view"
            if item.query_kind == "fixpoint":
                bad.append(("where", item.where_expr))
            if item.agg_op not in (None, "count"):
                bad.append((item.agg_op, item.agg_expr))
        for clause, expr in bad:
            if expr is not None:
                raise ZcError.single(
                    code="E5404",
                    message=f"incremental view `{item.name}`: `{clause}` {why}",
                    span=expr.span,
                )
        if item.agg_op == "count" and item.agg_expr is not None:
            raise ZcError.single(
                code="E5404",
                message=f"incremental view `{item.name}`: `count()` counts rows and takes no argument",
                span=item.agg_expr.span,
            )
        if item.agg_op in ("min", "max") and item.group_by_expr is not None:
            raise ZcError.single(
                code="E5404",
                message=f"incremental view `{item.name}`: `{item.agg_op}` with `group_by` is not implemented",
                span=item.group_by_expr.span,
            )

    def _check_view_expr(
        self, item: IncrementalViewDef, expr: Expr, cols: FrozenSet[str], rows: Set[str]
    ) -> Set[str]:
        """A view re-reads one row on each write of it: its expressions may use that
        row's columns and constants, and run nothing else. Returns the rows named."""
        used: Set[str] = set()

        def walk(e: Expr) -> None:
            if id(e) in self.ident_ctors:
                ctor = self.ident_ctors[id(e)]
                if not ctor.is_option:
                    return
            elif isinstance(e, LitExpr) and e.kind in ("int", "byte", "bool", "float"):
                return
            elif isinstance(e, IdentExpr):
                if e.name in cols or e.name in self.consts:
                    return
            elif isinstance(e, FieldExpr):
                if isinstance(e.target, IdentExpr) and e.target.name in rows:
                    used.add(e.target.name)
                    return
                if isinstance(self.expr_types.get(id(e.target)), StructTy):
                    walk(e.target)
                    return
            elif isinstance(e, IndexExpr):
                if isinstance(self.expr_types.get(id(e.target)), FixedArrayTy):
                    walk(e.target)
                    walk(e.index)
                    return
            elif isinstance(e, UnaryExpr):
                walk(e.operand)
                return
            elif isinstance(e, BinExpr):
                walk(e.left)
                walk(e.right)
                return
            elif isinstance(e, ChainedCmpExpr):
                for operand in e.operands:
                    walk(operand)
                return
            elif isinstance(e, CastExpr):
                walk(e.expr)
                return
            elif isinstance(e, TernaryExpr):
                walk(e.cond)
                walk(e.then_expr)
                walk(e.else_expr)
                return
            raise ZcError.single(
                code="E5404",
                message=f"incremental view `{item.name}`: a view expression may only use the row's columns, constants, operators, `as`, `?:`, struct fields and array elements",
                span=e.span,
            )

        walk(expr)
        return used

    def _check_expr(self, expr: Expr, expected: Type) -> Type:
        if is_error_type(expected):
            if isinstance(expr, HoleExpr):
                return self._handle_hole_expr(expr, None)
            return self._record_expr(expr, ERROR_TY)
        if is_unit_or_void(expected):
            expected = UNIT_TY

        if isinstance(expr, HoleExpr):
            return self._handle_hole_expr(expr, expected)

        if isinstance(expr, UninitExpr):
            raise ZcError.single(
                code="E2001",
                message="`uninit` may only be used as the initializer of a typed variable declaration (`x: T := uninit`)",
                span=expr.span,
            )

        if isinstance(expr, LitExpr):
            if expr.kind == "byte":
                if expected != U8_TY:
                    self._raise_type_mismatch(expected, U8_TY, expr.span)
                return self._record_expr(expr, U8_TY)
            if expr.kind == "int":
                if expr.suffix is not None:
                    actual: Type = PrimTy(expr.suffix)
                    if actual != expected:
                        self._raise_type_mismatch(expected, actual, expr.span)
                    if isinstance(expr.value, int):
                        self._check_int_lit_range(expr.value, actual, expr.span)
                    return self._record_expr(expr, actual)
                if is_int_type(expected):
                    if is_unsigned_int_type(expected) and isinstance(expr.value, int) and expr.value < 0:
                        raise ZcError.single(
                            code="E2001",
                            message=f"negative literal cannot have unsigned type `{expected.pretty()}`",
                            span=expr.span,
                        )
                    if isinstance(expr.value, int):
                        self._check_int_lit_range(expr.value, expected, expr.span)
                    return self._record_expr(expr, expected)
                self._raise_type_mismatch(
                    expected,
                    I64_TY,
                    expr.span,
                    message=f"integer literal cannot have type `{expected.pretty()}`",
                )
            if expr.kind == "float":
                if expr.suffix is not None:
                    actual_f: Type = PrimTy(expr.suffix)
                    if actual_f != expected:
                        self._raise_type_mismatch(expected, actual_f, expr.span)
                    return self._record_expr(expr, actual_f)
                if is_float_type(expected):
                    return self._record_expr(expr, expected)
                self._raise_type_mismatch(
                    expected,
                    F64_TY,
                    expr.span,
                    message=f"floating-point literal cannot have type `{expected.pretty()}`",
                )

        if isinstance(expr, UnaryExpr) and expr.op == "-" and is_numeric_type(expected):
            if is_unsigned_int_type(expected):
                raise ZcError.single(
                    code="E2001",
                    message=f"cannot negate value as unsigned type `{expected.pretty()}`",
                    span=expr.span,
                )
            if isinstance(expr.operand, LitExpr) and expr.operand.kind == "int" and isinstance(expr.operand.value, int):
                if expr.operand.suffix is not None and PrimTy(expr.operand.suffix) != expected:
                    self._raise_type_mismatch(expected, PrimTy(expr.operand.suffix), expr.operand.span)
                self._check_int_lit_range(-expr.operand.value, expected, expr.span)
                self._record_expr(expr.operand, expected)
                return self._record_expr(expr, expected)
            self._check_expr(expr.operand, expected)
            return self._record_expr(expr, expected)

        if isinstance(expr, UnaryExpr) and expr.op == "~" and (is_int_type(expected) or isinstance(expected, FlagsTy)):
            self._check_expr(expr.operand, expected)
            return self._record_expr(expr, expected)

        if isinstance(expr, ArrayRepeatExpr) and isinstance(expected, FixedArrayTy):
            if expr.count != expected.size:
                raise ZcError.single(
                    code="E2001",
                    message=f"fixed array length mismatch: expected `{expected.pretty()}`, found repeat count {expr.count}",
                    span=expr.span,
                )
            self._check_expr(expr.value, expected.elem)
            return self._record_expr(expr, expected)

        if isinstance(expr, BytesLitExpr):
            if expected == CSTR_TY and expr.from_plain_str:
                if b"\x00" in expr.value:
                    raise ZcError.single(
                        code="E2001",
                        message="string literal with embedded NUL byte cannot be coerced to `cstr`",
                        span=expr.span,
                        hint='use `c"..."` only for NUL-terminated C strings without embedded NUL bytes, or keep `const u8[]`',
                    )
                return self._record_expr(expr, CSTR_TY)
            if isinstance(expected, FixedArrayTy):
                if expected.elem != U8_TY:
                    self._raise_type_mismatch(expected, SliceTy(U8_TY, is_mut=False), expr.span)
                if len(expr.value) != expected.size:
                    raise ZcError.single(
                        code="E2001",
                        message=f"byte string literal length mismatch: expected {expected.size} byte(s), found {len(expr.value)}",
                        span=expr.span,
                    )
                return self._record_expr(expr, expected)
            if isinstance(expected, SliceTy):
                if expected.elem != U8_TY or expected.is_mut:
                    self._raise_type_mismatch(expected, SliceTy(U8_TY, is_mut=False), expr.span)
                return self._record_expr(expr, expected)
            self._raise_type_mismatch(expected, SliceTy(U8_TY, is_mut=False), expr.span)

        if isinstance(expr, SubSliceExpr) and not expr.is_mut and isinstance(expected, SliceTy) and not expected.is_mut:
            return self._check_subslice_expr(expr, prefer_const=True, expected=expected)

        if isinstance(expr, ArrayLitExpr) and isinstance(expected, FixedArrayTy):
            if len(expr.elems) != expected.size:
                raise ZcError.single(
                    code="E2001",
                    message=f"fixed array length mismatch: expected {expected.size} element(s), found {len(expr.elems)}",
                    span=expr.span,
                )
            for el in expr.elems:
                self._check_expr(el, expected.elem)
            return self._record_expr(expr, expected)

        if isinstance(expr, ArrayLitExpr) and isinstance(expected, VarArrayTy):
            elem_ty = expected.elem
            if (
                isinstance(elem_ty, (PtrTy, OpaqueTy, SliceTy))
                or contains_ptr_type(elem_ty, self.structs, self.enums)
                or contains_slice_type(elem_ty, self.structs, self.enums)
            ):
                raise ZcError.single(
                    code="E2006",
                    message=f"raw pointer / opaque / borrowed slice type `{elem_ty.pretty()}` is forbidden inside `VarArray<...>`",
                    span=expr.span,
                )
            for el in expr.elems:
                self._check_expr(el, elem_ty)
            return self._record_expr(expr, expected)

        if isinstance(expr, ArrayFillExpr):
            if not isinstance(expected, FixedArrayTy):
                raise ZcError.single(
                    code="E2001",
                    message=f"array initializer expects fixed array type `T[N]`, found `{expected.pretty()}`",
                    span=expr.span,
                )
            return self._check_array_fill_expr(expr, expected)

        if isinstance(expr, RangeExpr):
            pref = expected.elem if isinstance(expected, RangeTy) else None
            idx_ty = self._unify_numeric_pair(expr.start, expr.end, preferred=pref, allow_float=False)
            if is_error_type(idx_ty):
                return self._record_expr(expr, ERROR_TY)
            rty = RangeTy(elem=idx_ty, inclusive=expr.inclusive)
            if rty != expected:
                self._raise_type_mismatch(expected, rty, expr.span)
            return self._record_expr(expr, rty)

        if isinstance(expr, BinExpr) and expr.op == "??":
            self._check_expr(expr.left, OptionTy(expected))
            self._check_expr(expr.right, expected)
            return self._record_expr(expr, expected)

        if isinstance(expr, BinExpr) and isinstance(expected, FlagsTy) and expr.op in ("|", "&", "^"):
            self._check_expr(expr.left, expected)
            self._check_expr(expr.right, expected)
            return self._record_expr(expr, expected)

        if isinstance(expr, BinExpr) and is_numeric_type(expected):
            if expr.op in ("+", "-", "*", "/"):
                ty = self._unify_numeric_pair(
                    expr.left, expr.right, preferred=expected, allow_float=True
                )
                if is_error_type(ty):
                    return self._record_expr(expr, ERROR_TY)
                if ty != expected:
                    self._raise_type_mismatch(expected, ty, expr.span)
                return self._record_expr(expr, ty)
            if expr.op in ("%", "&", "|", "^", "+%", "-%", "*%", "+|", "-|") and is_int_type(expected):
                ty = self._unify_numeric_pair(
                    expr.left, expr.right, preferred=expected, allow_float=False
                )
                if is_error_type(ty):
                    return self._record_expr(expr, ERROR_TY)
                if ty != expected:
                    self._raise_type_mismatch(expected, ty, expr.span)
                return self._record_expr(expr, ty)
            if expr.op in ("<<", ">>") and is_int_type(expected):
                self._check_expr(expr.left, expected)
                if self._is_unsuffixed_int_lit(expr.right):
                    self._check_expr(expr.right, expected)
                else:
                    rty = self._synth_expr(expr.right)
                    if not is_error_type(rty) and not is_int_type(rty):
                        raise ZcError.single(
                            code="E2001",
                            message=f"shift count must be integer, found `{rty.pretty()}`",
                            span=expr.right.span,
                        )
                return self._record_expr(expr, expected)

        if isinstance(expr, IdentExpr) and expr.name == "None" and self._lookup("None") is None:
            if isinstance(expected, OptionTy):
                self.ident_ctors[id(expr)] = VarPatCtorInfo(
                    enum_name="Option", ctor_name="None", tag=1, is_option=True
                )
                return self._record_expr(expr, expected)
            raise ZcError.single(
                code="E2001",
                message=f"`None` has type `Option<_>`, expected `{expected.pretty()}`",
                span=expr.span,
            )

        if isinstance(expr, PathExpr) and expr.qualifier == "Option" and expr.member == "None":
            if isinstance(expected, OptionTy):
                self.ident_ctors[id(expr)] = VarPatCtorInfo(
                    enum_name="Option", ctor_name="None", tag=1, is_option=True
                )
                return self._record_expr(expr, expected)
            raise ZcError.single(
                code="E2001",
                message=f"`Option::None` has type `Option<_>`, expected `{expected.pretty()}`",
                span=expr.span,
            )

        if isinstance(expr, TupleExpr) and isinstance(expected, TupleTy):
            if len(expr.elems) != len(expected.elems):
                raise ZcError.single(
                    code="E2001",
                    message=f"tuple length mismatch: expected {len(expected.elems)}, found {len(expr.elems)}",
                    span=expr.span,
                )
            for el, ety in zip(expr.elems, expected.elems):
                self._check_expr(el, ety)
            return self._record_expr(expr, expected)

        if isinstance(expr, Block):
            return self._check_block(expr, expected=expected)

        if isinstance(expr, RegionExpr):
            ty = self._check_block(expr.body, expected=expected)
            return self._record_expr(expr, ty)

        if isinstance(expr, RawBlockExpr):
            self._raw_depth += 1
            try:
                ty = self._check_block(expr.body, expected=expected)
            finally:
                self._raw_depth -= 1
            return self._record_expr(expr, ty)

        if isinstance(expr, TernaryExpr):
            self._check_expr(expr.cond, BOOL_TY)
            self._check_expr(expr.then_expr, expected)
            self._check_expr(expr.else_expr, expected)
            return self._record_expr(expr, expected)

        if isinstance(expr, IfExpr):
            return self._check_if_expr(expr, expected=expected)

        if isinstance(expr, MatchExpr):
            return self._check_match_expr(expr, expected=expected)

        if isinstance(expr, ClosureExpr):
            return self._check_closure_expr(expr, expected=expected)

        if isinstance(expr, ParallelExpr):
            if isinstance(expected, TupleTy) and len(expected.elems) == 2:
                self._par_sites[id(expr)] = ("parallel", expr)
                self._synth_expr(expr.shared)
                ta = self._check_expr(expr.left, expected.elems[0])
                tb = self._check_expr(expr.right, expected.elems[1])
                return self._record_expr(expr, TupleTy((ta, tb)))

        if isinstance(expr, ParReduceExpr):
            return self._check_par_reduce_expr(expr, expected=expected)

        if isinstance(expr, TryExpr):
            if isinstance(self._current_return_type, ResultTy):
                inner_exp = ResultTy(expected, self._current_return_type.err)
                inner_ty = self._check_expr(expr.expr, inner_exp)
                assert isinstance(inner_ty, ResultTy)
                return self._record_expr(expr, inner_ty.ok)
            if isinstance(self._current_return_type, OptionTy):
                inner_exp_o = OptionTy(expected)
                inner_ty_o = self._check_expr(expr.expr, inner_exp_o)
                assert isinstance(inner_ty_o, OptionTy)
                return self._record_expr(expr, inner_ty_o.elem)
            return self._check_try_expr(expr, expected=expected)

        if isinstance(expr, CallExpr):
            if (
                isinstance(expr.callee, IdentExpr)
                and expr.callee.name == "Some"
                and self._lookup("Some") is None
            ) or (
                isinstance(expr.callee, PathExpr)
                and expr.callee.qualifier == "Option"
                and expr.callee.member == "Some"
            ):
                if expr.turbofish_args:
                    if len(expr.turbofish_args) != 1 or not isinstance(expr.turbofish_args[0], TypeExpr):
                        raise ZcError.single(
                            code="E2001",
                            message="`Some::<T>` expects 1 type argument",
                            span=expr.span,
                        )
                    tf_elem = self._resolve_te(expr.turbofish_args[0], allow_void=False)
                    if OptionTy(tf_elem) != expected:
                        raise ZcError.single(
                            code="E2001",
                            message=f"type mismatch: expected `{expected.pretty()}`, found `Option<{tf_elem.pretty()}>`",
                            span=expr.span,
                        )
                if not isinstance(expected, OptionTy):
                    raise ZcError.single(
                        code="E2001",
                        message=f"`Some(...)` produces `Option<_>`, expected `{expected.pretty()}`",
                        span=expr.span,
                    )
                if len(expr.args) != 1:
                    raise ZcError.single(
                        code="E2001",
                        message=f"`Some` expects 1 argument, found {len(expr.args)}",
                        span=expr.span,
                    )
                self._check_expr(expr.args[0], expected.elem)
                self.call_targets[id(expr)] = CallTargetInfo(
                    kind="option_some", name="Some", enum_name="Option", tag=0
                )
                return self._record_expr(expr, expected)

            if (
                isinstance(expr.callee, IdentExpr)
                and expr.callee.name in ("Ok", "Err")
                and self._lookup(expr.callee.name) is None
            ) or (
                isinstance(expr.callee, PathExpr)
                and expr.callee.qualifier == "Result"
                and expr.callee.member in ("Ok", "Err")
            ):
                ctor_nm = (
                    expr.callee.name
                    if isinstance(expr.callee, IdentExpr)
                    else expr.callee.member
                )
                if expr.turbofish_args:
                    if (
                        len(expr.turbofish_args) != 2
                        or not isinstance(expr.turbofish_args[0], TypeExpr)
                        or not isinstance(expr.turbofish_args[1], TypeExpr)
                    ):
                        raise ZcError.single(
                            code="E2001",
                            message=f"`{ctor_nm}::<T, E>` expects 2 type arguments",
                            span=expr.span,
                        )
                    tf_ok = self._resolve_te(expr.turbofish_args[0], allow_void=False)
                    tf_err = self._resolve_te(expr.turbofish_args[1], allow_void=False)
                    if ResultTy(tf_ok, tf_err) != expected:
                        raise ZcError.single(
                            code="E2001",
                            message=f"type mismatch: expected `{expected.pretty()}`, found `Result<{tf_ok.pretty()}, {tf_err.pretty()}>`",
                            span=expr.span,
                        )
                if not isinstance(expected, ResultTy):
                    raise ZcError.single(
                        code="E2001",
                        message=f"`{ctor_nm}(...)` produces `Result<_, _>`, expected `{expected.pretty()}`",
                        span=expr.span,
                    )
                if len(expr.args) != 1:
                    raise ZcError.single(
                        code="E2001",
                        message=f"`{ctor_nm}` expects 1 argument, found {len(expr.args)}",
                        span=expr.span,
                    )
                if ctor_nm == "Ok":
                    self._check_expr(expr.args[0], expected.ok)
                    self.call_targets[id(expr)] = CallTargetInfo(
                        kind="result_ok", name="Ok", enum_name="Result", tag=0
                    )
                else:
                    self._check_expr(expr.args[0], expected.err)
                    self.call_targets[id(expr)] = CallTargetInfo(
                        kind="result_err", name="Err", enum_name="Result", tag=1
                    )
                return self._record_expr(expr, expected)

            if isinstance(expr.callee, IdentExpr) and expr.callee.name == "raw_slice" and self._lookup("raw_slice") is None:
                return self._check_raw_slice(expr, expected)

            if isinstance(expr.callee, IdentExpr) and expr.callee.name == "select" and self._lookup("select") is None:
                if len(expr.args) != 3:
                    raise ZcError.single(
                        code="E2001",
                        message=f"`select` expects 3 arguments (cond, a, b), found {len(expr.args)}",
                        span=expr.span,
                    )
                self._check_expr(expr.args[0], BOOL_TY)
                self._check_expr(expr.args[1], expected)
                self._check_expr(expr.args[2], expected)
                self.call_targets[id(expr)] = CallTargetInfo(kind="builtin", name="select")
                return self._record_expr(expr, expected)

            if isinstance(expr.callee, IdentExpr) and expr.callee.name in ("min", "max") and self._lookup(expr.callee.name) is None:
                if len(expr.args) != 2:
                    raise ZcError.single(
                        code="E2001",
                        message=f"`{expr.callee.name}` expects 2 arguments, found {len(expr.args)}",
                        span=expr.span,
                    )
                if not is_numeric_type(expected):
                    raise ZcError.single(
                        code="E2001",
                        message=f"`{expr.callee.name}` requires numeric type, expected `{expected.pretty()}`",
                        span=expr.span,
                    )
                self._check_expr(expr.args[0], expected)
                self._check_expr(expr.args[1], expected)
                self.call_targets[id(expr)] = CallTargetInfo(kind="builtin", name=expr.callee.name)
                return self._record_expr(expr, expected)

            if isinstance(expr.callee, IdentExpr) and expr.callee.name == "clamp" and self._lookup("clamp") is None:
                if len(expr.args) != 3:
                    raise ZcError.single(
                        code="E2001",
                        message=f"`clamp` expects 3 arguments (x, lo, hi), found {len(expr.args)}",
                        span=expr.span,
                    )
                if not is_numeric_type(expected):
                    raise ZcError.single(
                        code="E2001",
                        message=f"`clamp` requires numeric type, expected `{expected.pretty()}`",
                        span=expr.span,
                    )
                self._check_expr(expr.args[0], expected)
                self._check_expr(expr.args[1], expected)
                self._check_expr(expr.args[2], expected)
                self.call_targets[id(expr)] = CallTargetInfo(kind="builtin", name="clamp")
                return self._record_expr(expr, expected)

            if isinstance(expr.callee, IdentExpr) and expr.callee.name == "abs" and self._lookup("abs") is None:
                if len(expr.args) != 1:
                    raise ZcError.single(
                        code="E2001",
                        message=f"`abs` expects 1 argument, found {len(expr.args)}",
                        span=expr.span,
                    )
                if not (is_signed_int_type(expected) or is_float_type(expected)):
                    raise ZcError.single(
                        code="E2001",
                        message=f"`abs` requires signed integer or floating-point type, expected `{expected.pretty()}`",
                        span=expr.span,
                    )
                self._check_expr(expr.args[0], expected)
                self.call_targets[id(expr)] = CallTargetInfo(kind="builtin", name="abs")
                return self._record_expr(expr, expected)

            if isinstance(expr.callee, IdentExpr) and expr.callee.name in (
                "recv",
                "try_recv",
            ) and self._lookup(expr.callee.name) is None:
                if not isinstance(expected, OptionTy):
                    raise ZcError.single(
                        code="E2001",
                        message=f"`{expr.callee.name}` returns `Option<_>`, expected `{expected.pretty()}`",
                        span=expr.span,
                    )

        prev_hint = self._expected_hint_ty
        self._expected_hint_ty = expected
        try:
            actual = self._synth_expr(expr)
        finally:
            self._expected_hint_ty = prev_hint
        if is_error_type(actual):
            return self._record_expr(expr, ERROR_TY)
        if actual != expected:
            if (
                isinstance(expected, PtrTy)
                and isinstance(actual, PtrTy)
                and (expected.is_const or not actual.is_const)
                and (is_unit_or_void(expected.elem) or actual.elem == expected.elem)
            ):
                return expected
            if isinstance(expected, SliceTy):
                if (
                    isinstance(actual, (FixedArrayTy, VarArrayTy))
                    and actual.elem == expected.elem
                ):
                    if expected.is_mut:
                        self._check_buf_mut_target(expr, actual, "MutSlice coercion")
                    return expected
                if (
                    isinstance(actual, SliceTy)
                    and actual.elem == expected.elem
                    and actual.is_mut
                    and not expected.is_mut
                ):
                    return expected
            self._raise_type_mismatch(expected, actual, expr.span)
        return actual

    def _synth_expr(self, expr: Expr) -> Type:
        # A binary operator synthesizes an operand once to see whether it is a SIMD vector,
        # then again to unify the pair. Without a memo that doubles the work at every level of
        # `a + b + c + ...` (25 terms took minutes). The memo lives for one outermost
        # expression only, so the scope it was filled in cannot have changed.
        if type(expr) is not BinExpr:
            return self._synth_expr_uncached(expr)
        memo = self._binop_synth_memo
        if memo is None:
            self._binop_synth_memo = {}
            try:
                return self._synth_expr_uncached(expr)
            finally:
                self._binop_synth_memo = None
        ty = memo.get(id(expr))
        if ty is None:
            ty = memo[id(expr)] = self._synth_expr_uncached(expr)
        return ty

    def _synth_expr_uncached(self, expr: Expr) -> Type:
        if isinstance(expr, HoleExpr):
            return self._handle_hole_expr(expr, None)

        if isinstance(expr, UninitExpr):
            raise ZcError.single(
                code="E2001",
                message="`uninit` may only be used as the initializer of a typed variable declaration (`x: T := uninit`)",
                span=expr.span,
            )

        if isinstance(expr, LitExpr):
            if expr.kind == "byte":
                return self._record_expr(expr, U8_TY)
            if expr.kind == "int":
                ty: Type = PrimTy(expr.suffix) if expr.suffix is not None else I64_TY
                if isinstance(expr.value, int):
                    self._check_int_lit_range(expr.value, ty, expr.span)
                return self._record_expr(expr, ty)
            if expr.kind == "float":
                ty_f: Type = PrimTy(expr.suffix) if expr.suffix is not None else F64_TY
                return self._record_expr(expr, ty_f)
            if expr.kind == "bool":
                return self._record_expr(expr, BOOL_TY)
            if expr.kind == "str":
                return self._record_expr(expr, CSTR_TY)
            if expr.kind == "unit":
                return self._record_expr(expr, UNIT_TY)

        if isinstance(expr, BytesLitExpr):
            return self._record_expr(expr, SliceTy(U8_TY, is_mut=False))

        if isinstance(expr, StateTransitionExpr):
            return self._record_expr(
                expr, StateTransitionTy(from_state=expr.from_state, to_state=expr.to_state)
            )

        if isinstance(expr, IdentExpr):
            b = self._lookup(expr.name)
            if b is not None:
                self._used_vars.add(b.var_id)
                if b.var_id not in self._assigned:
                    self._report_uninit_var(b, expr.span)
                    return self._record_expr(expr, ERROR_TY)
                return self._record_expr(expr, b.ty)
            if expr.name in self.consts:
                cinfo = self.consts[expr.name]
                self._check_visibility(
                    cinfo.ast_node.span.file, cinfo.is_pub, "constant", cinfo.name, expr.span
                )
                return self._record_expr(expr, cinfo.ty)
            if expr.name == "None":
                raise ZcError.single(
                    code="E2001",
                    message="cannot infer type parameter `T` for `None`; add an `Option<T>` type annotation",
                    span=expr.span,
                )
            # Check for unambiguous nullary enum variant
            matches: List[Tuple[str, EnumVariantInfo]] = []
            for ename, einfo in self.enums.items():
                if expr.name in einfo.variant_map:
                    vinfo = einfo.variant_map[expr.name]
                    if len(vinfo.payload_types) == 0:
                        matches.append((ename, vinfo))
            if len(matches) == 1:
                ename, vinfo = matches[0]
                einfo = self.enums[ename]
                self._check_visibility(
                    einfo.ast_node.span.file, einfo.is_pub, "enum", ename, expr.span
                )
                self.ident_ctors[id(expr)] = VarPatCtorInfo(
                    enum_name=ename, ctor_name=vinfo.name, tag=vinfo.tag, is_option=False
                )
                return self._record_expr(expr, EnumTy(ename))
            if len(matches) > 1:
                raise ZcError.single(
                    code="E2001",
                    message=f"ambiguous enum variant `{expr.name}`; qualify with `Enum::{expr.name}`",
                    span=expr.span,
                )
            if expr.name in self.fns:
                finfo = self.fns[expr.name]
                self._check_visibility(
                    finfo.ast_node.span.file, finfo.is_pub, "function", finfo.name, expr.span
                )
                if any(p.by_ref for p in finfo.params):
                    raise ZcError.single(
                        code="E2001",
                        message=f"`{expr.name}` has a `&` parameter and cannot be passed as a value: "
                        "a `fn(..)` type takes its arguments by value",
                        span=expr.span,
                    )
                self.fn_value_refs[id(expr)] = finfo.ast_node
                return self._record_expr(expr, finfo.fn_type)
            if expr.name in self.tables:
                return self._record_expr(expr, TableRefTy(expr.name, None, is_instance=False))
            if expr.name in self.incremental_views:
                return self._record_expr(expr, ViewRefTy(expr.name))
            if expr.name in self.phases:
                return self._record_expr(expr, PhaseRefTy(expr.name))
            self._raise_unknown_symbol(
                expr.name,
                expr.span,
                is_call=False,
                expected_ty=self._expected_hint_ty,
            )

        if isinstance(expr, PathExpr):
            if expr.qualifier == "Option":
                if expr.member == "None":
                    raise ZcError.single(
                        code="E2001",
                        message="cannot infer type parameter `T` for `Option::None`",
                        span=expr.span,
                    )
                raise ZcError.single(
                    code="E2001",
                    message=f"unknown `Option` member `{expr.member}`",
                    span=expr.span,
                )
            if expr.qualifier in self.flags:
                flinfo = self.flags[expr.qualifier]
                self._check_visibility(
                    flinfo.ast_node.span.file, flinfo.is_pub, "flags", flinfo.name, expr.span
                )
                if expr.member not in flinfo.member_map:
                    cands = [(m.name, FlagsTy(flinfo.name, flinfo.underlying), m.ast_node.span) for m in flinfo.members]
                    ranked = _rank_fuzzy_candidates(expr.member, cands)
                    hint = f"did you mean `{flinfo.name}.{ranked[0][0]}`?" if ranked else None
                    raise ZcError.single(
                        code="E2001",
                        message=f"flags `{expr.qualifier}` has no member `{expr.member}`",
                        span=expr.span,
                        hint=hint,
                        kind="unknown_field",
                        related=(
                            RelatedSpan(
                                flinfo.ast_node.span,
                                f"flags `{flinfo.name}` defined here",
                                role="definition",
                            ),
                        ),
                        facts={
                            "receiver_type": flinfo.name,
                            "field": expr.member,
                            "available_fields": {m.name: f"0x{m.value:x}" for m in flinfo.members},
                            "receiver_def": self._format_flags_def_summary(flinfo),
                            "candidates": [r[0] for r in ranked[:3]],
                        },
                    )
                minfo = flinfo.member_map[expr.member]
                self.flags_member_refs[id(expr)] = (flinfo.name, minfo.name, minfo.value)
                return self._record_expr(expr, FlagsTy(flinfo.name, flinfo.underlying))
            if expr.qualifier not in self.enums:
                raise ZcError.single(
                    code="E2001",
                    message=f"unknown enum `{expr.qualifier}` in path `{expr.qualifier}::{expr.member}`",
                    span=expr.span,
                )
            einfo = self.enums[expr.qualifier]
            self._check_visibility(
                einfo.ast_node.span.file, einfo.is_pub, "enum", einfo.name, expr.span
            )
            if expr.member not in einfo.variant_map:
                raise ZcError.single(
                    code="E2001",
                    message=f"enum `{expr.qualifier}` has no variant `{expr.member}`",
                    span=expr.span,
                )
            vinfo = einfo.variant_map[expr.member]
            if vinfo.payload_types:
                raise ZcError.single(
                    code="E2001",
                    message=f"enum variant `{expr.qualifier}::{expr.member}` requires {len(vinfo.payload_types)} argument(s)",
                    span=expr.span,
                )
            self.ident_ctors[id(expr)] = VarPatCtorInfo(
                enum_name=expr.qualifier,
                ctor_name=vinfo.name,
                tag=vinfo.tag,
                is_option=False,
            )
            return self._record_expr(expr, EnumTy(expr.qualifier))

        if isinstance(expr, UnaryExpr):
            if expr.op == "&":
                raise ZcError.single(
                    code="E2001",
                    message="`&` reference operator may only be passed to a `&T` parameter",
                    span=expr.span,
                )
            if expr.op == "!":
                self._check_expr(expr.operand, BOOL_TY)
                return self._record_expr(expr, BOOL_TY)
            if expr.op == "~":
                ot = self._synth_expr(expr.operand)
                if is_error_type(ot):
                    return self._record_expr(expr, ERROR_TY)
                if not is_int_type(ot) and not isinstance(ot, FlagsTy):
                    raise ZcError.single(
                        code="E2001",
                        message=f"unary `~` requires integer or `flags` operand, found `{ot.pretty()}`",
                        span=expr.span,
                    )
                return self._record_expr(expr, ot)
            if expr.op == "-":
                if isinstance(expr.operand, LitExpr) and expr.operand.kind == "int" and isinstance(expr.operand.value, int):
                    ot: Type = PrimTy(expr.operand.suffix) if expr.operand.suffix is not None else I64_TY
                    if is_unsigned_int_type(ot):
                        raise ZcError.single(
                            code="E2001",
                            message=f"cannot apply unary `-` to unsigned type `{ot.pretty()}`",
                            span=expr.span,
                        )
                    self._check_int_lit_range(-expr.operand.value, ot, expr.span)
                    self._record_expr(expr.operand, ot)
                    return self._record_expr(expr, ot)
                ot = self._synth_expr(expr.operand)
                if is_error_type(ot):
                    return self._record_expr(expr, ERROR_TY)
                if not is_numeric_type(ot):
                    raise ZcError.single(
                        code="E2001",
                        message=f"unary `-` requires numeric operand, found `{ot.pretty()}`",
                        span=expr.span,
                    )
                if is_unsigned_int_type(ot):
                    raise ZcError.single(
                        code="E2001",
                        message=f"cannot apply unary `-` to unsigned type `{ot.pretty()}`",
                        span=expr.span,
                    )
                return self._record_expr(expr, ot)

        if isinstance(expr, BinExpr):
            return self._synth_bin_expr(expr)

        if isinstance(expr, CastExpr):
            src_ty = self._synth_expr(expr.expr)
            dst_ty = self._resolve_te(expr.target_type, allow_void=False)
            if is_error_type(src_ty):
                return self._record_expr(expr, dst_ty)
            if is_numeric_type(src_ty) and is_numeric_type(dst_ty):
                return self._record_expr(expr, dst_ty)
            if isinstance(src_ty, FlagsTy) and is_int_type(dst_ty):
                return self._record_expr(expr, dst_ty)
            if is_int_type(src_ty) and isinstance(dst_ty, FlagsTy):
                return self._record_expr(expr, dst_ty)
            if (
                isinstance(src_ty, EnumTy)
                and src_ty.name in self.enums
                and all(not v.payload_types for v in self.enums[src_ty.name].variants)
                and is_int_type(dst_ty)
            ):
                return self._record_expr(expr, dst_ty)
            if src_ty == BOOL_TY and is_int_type(dst_ty):
                return self._record_expr(expr, dst_ty)
            if is_int_type(src_ty) and dst_ty == BOOL_TY:
                return self._record_expr(expr, dst_ty)
            if isinstance(src_ty, PtrTy) and isinstance(dst_ty, PtrTy):
                if self._raw_depth <= 0:
                    raise ZcError.single(
                        code="E2008",
                        message=f"raw pointer cast from `{src_ty.pretty()}` to `{dst_ty.pretty()}` is only allowed inside a `raw {{ ... }}` block",
                        span=expr.span,
                        hint="wrap pointer casts inside `raw { ... }`",
                    )
                if src_ty.is_const and not dst_ty.is_const:
                    raise ZcError.single(
                        code="E2001",
                        message=f"cannot cast away `const` from `{src_ty.pretty()}` to `{dst_ty.pretty()}`",
                        span=expr.span,
                    )
                return self._record_expr(expr, dst_ty)
            ptr_and_addr = (
                isinstance(src_ty, PtrTy) and dst_ty == PrimTy("u64")
            ) or (isinstance(dst_ty, PtrTy) and src_ty == PrimTy("u64"))
            if ptr_and_addr:
                if self._raw_depth <= 0:
                    raise ZcError.single(
                        code="E2008",
                        message=f"cast from `{src_ty.pretty()}` to `{dst_ty.pretty()}` is only allowed inside a `raw {{ ... }}` block",
                        span=expr.span,
                        hint="wrap pointer casts inside `raw { ... }`",
                    )
                return self._record_expr(expr, dst_ty)
            if src_ty == dst_ty and is_scalar(src_ty):
                return self._record_expr(expr, dst_ty)
            raise ZcError.single(
                code="E2001",
                message=f"invalid cast from `{src_ty.pretty()}` to `{dst_ty.pretty()}`",
                span=expr.span,
            )

        if isinstance(expr, TupleExpr):
            elems = tuple(self._synth_expr(e) for e in expr.elems)
            return self._record_expr(expr, TupleTy(elems))

        if isinstance(expr, TupleIndexExpr):
            target_ty = self._synth_expr(expr.target)
            if is_error_type(target_ty):
                return self._record_expr(expr, ERROR_TY)
            if not isinstance(target_ty, TupleTy):
                raise ZcError.single(
                    code="E2001",
                    message=f"tuple index `.{expr.index}` applied to non-tuple type `{target_ty.pretty()}`",
                    span=expr.span,
                )
            if expr.index < 0 or expr.index >= len(target_ty.elems):
                raise ZcError.single(
                    code="E2001",
                    message=f"tuple index `.{expr.index}` out of bounds for `{target_ty.pretty()}`",
                    span=expr.span,
                )
            return self._record_expr(expr, target_ty.elems[expr.index])

        if isinstance(expr, FieldExpr):
            # Dot-qualified `Flags.Member` or `Enum.Variant` when not shadowed by a local
            if isinstance(expr.target, IdentExpr) and self._lookup(expr.target.name) is None:
                if expr.target.name in self.flags:
                    flinfo = self.flags[expr.target.name]
                    self._check_visibility(
                        flinfo.ast_node.span.file, flinfo.is_pub, "flags", flinfo.name, expr.span
                    )
                    if expr.field not in flinfo.member_map:
                        cands = [(m.name, FlagsTy(flinfo.name, flinfo.underlying), m.ast_node.span) for m in flinfo.members]
                        ranked = _rank_fuzzy_candidates(expr.field, cands)
                        fixes: Tuple[DiagnosticFix, ...] = ()
                        hint: Optional[str] = None
                        if ranked:
                            best_m = ranked[0][0]
                            hint = f"did you mean `{flinfo.name}.{best_m}`?"
                            fixes = (
                                DiagnosticFix(
                                    title=f"replace `{expr.field}` with `{best_m}`",
                                    edits=(TextEdit.from_span(self._field_name_span(expr), best_m),),
                                    confidence="likely",
                                ),
                            )
                        raise ZcError.single(
                            code="E2001",
                            message=f"flags `{flinfo.name}` has no member `{expr.field}`",
                            span=expr.span,
                            hint=hint,
                            kind="unknown_field",
                            related=(
                                RelatedSpan(
                                    flinfo.ast_node.span,
                                    f"flags `{flinfo.name}` defined here",
                                    role="definition",
                                ),
                            ),
                            facts={
                                "receiver_type": flinfo.name,
                                "field": expr.field,
                                "available_fields": {m.name: f"0x{m.value:x}" for m in flinfo.members},
                                "receiver_def": self._format_flags_def_summary(flinfo),
                                "candidates": [r[0] for r in ranked[:3]],
                            },
                            fixes=fixes,
                        )
                    minfo = flinfo.member_map[expr.field]
                    self.flags_member_refs[id(expr)] = (flinfo.name, minfo.name, minfo.value)
                    return self._record_expr(expr, FlagsTy(flinfo.name, flinfo.underlying))
                if expr.target.name in self.enums:
                    einfo = self.enums[expr.target.name]
                    self._check_visibility(
                        einfo.ast_node.span.file, einfo.is_pub, "enum", einfo.name, expr.span
                    )
                    if expr.field not in einfo.variant_map:
                        raise ZcError.single(
                            code="E2001",
                            message=f"enum `{einfo.name}` has no variant `{expr.field}`",
                            span=expr.span,
                        )
                    vinfo = einfo.variant_map[expr.field]
                    if vinfo.payload_types:
                        raise ZcError.single(
                            code="E2001",
                            message=f"enum variant `{einfo.name}.{expr.field}` requires {len(vinfo.payload_types)} argument(s)",
                            span=expr.span,
                        )
                    self.ident_ctors[id(expr)] = VarPatCtorInfo(
                        enum_name=einfo.name, ctor_name=vinfo.name, tag=vinfo.tag, is_option=False
                    )
                    return self._record_expr(expr, EnumTy(einfo.name))

            target_ty = self._synth_expr(expr.target)
            if is_error_type(target_ty):
                return self._record_expr(expr, ERROR_TY)
            if isinstance(target_ty, TableRefTy) and target_ty.state_name is None:
                tinfo = self.tables[target_ty.table_name]
                if expr.field in tinfo.state_map:
                    return self._record_expr(
                        expr,
                        TableRefTy(
                            target_ty.table_name,
                            expr.field,
                            is_instance=target_ty.is_instance,
                        ),
                    )
                raise ZcError.single(
                    code="E5404",
                    message=f"table `{tinfo.name}` has no state `{expr.field}`",
                    span=expr.span,
                    hint=f"available states: {', '.join(s.name for s in tinfo.states)}",
                    kind="unknown_table_state",
                    facts={
                        "table": tinfo.name,
                        "state": expr.field,
                        "available_states": [s.name for s in tinfo.states],
                    },
                )
            if isinstance(target_ty, RowViewTy):
                tinfo = self.tables[target_ty.table_name]
                sinfo = tinfo.state_map[target_ty.state_name]
                if expr.field not in sinfo.col_map:
                    raise ZcError.single(
                        code="E2001",
                        message=f"table state `{tinfo.name}.{sinfo.name}` has no column `{expr.field}`",
                        span=expr.span,
                        hint=f"available columns: {', '.join(c.name for c in sinfo.columns)}",
                        kind="unknown_field",
                        facts={
                            "table": tinfo.name,
                            "state": sinfo.name,
                            "column": expr.field,
                            "available_columns": [c.name for c in sinfo.columns],
                        },
                    )
                self._enforce_phase_read(tinfo.name, sinfo.name, expr.field, expr.span)
                return self._record_expr(expr, sinfo.col_map[expr.field].ty)
            if expr.field == "len" and isinstance(target_ty, (FixedArrayTy, SliceTy, VarArrayTy)):
                return self._record_expr(expr, I64_TY)
            if not isinstance(target_ty, StructTy):
                hint: Optional[str] = None
                if isinstance(target_ty, ResultTy) and expr.field in ("is_ok", "is_err", "ok", "err", "val"):
                    hint = "ZC `T ! E` has no `.is_ok`/`.is_err` field — unpack with `switch r { Ok(v) => ..., Err(e) => ... }` or propagate with `?`"
                elif isinstance(target_ty, OptionTy) and expr.field in ("is_some", "is_none", "val", "some"):
                    hint = "ZC `?T` has no `.is_some`/`.is_none` field — unpack with `switch o { Some(v) => ..., none => ... }` or use `o ?? fallback`"
                raise ZcError.single(
                    code="E2001",
                    message=f"field `.{expr.field}` accessed on non-struct type `{target_ty.pretty()}`",
                    span=expr.span,
                    hint=hint,
                    kind="unknown_field",
                    facts={"receiver_type": target_ty.pretty(), "field": expr.field},
                )
            sinfo = self.structs[target_ty.name]
            if expr.field not in sinfo.field_map:
                self._raise_unknown_field(
                    sinfo,
                    expr.field,
                    error_span=expr.span,
                    replace_span=self._field_name_span(expr),
                    expected_ty=self._expected_hint_ty,
                )
            fld = sinfo.field_map[expr.field]
            self._check_field_visibility(sinfo, fld, expr.span)
            return self._record_expr(expr, fld.ty)

        if isinstance(expr, IndexExpr):
            target_ty = self._synth_expr(expr.target)
            if is_error_type(target_ty):
                return self._record_expr(expr, ERROR_TY)
            if not isinstance(target_ty, (VarArrayTy, FixedArrayTy, SliceTy)):
                raise ZcError.single(
                    code="E2001",
                    message=f"indexing requires `VarArray<T>`, `[T; N]`, `Slice<T>`, or `MutSlice<T>`, found `{target_ty.pretty()}`",
                    span=expr.span,
                )
            idx_ty = self._synth_expr(expr.index)
            if not is_error_type(idx_ty) and not is_int_type(idx_ty):
                raise ZcError.single(
                    code="E2001",
                    message=f"array index must be integer, found `{idx_ty.pretty()}`",
                    span=expr.index.span,
                )
            if isinstance(target_ty, (FixedArrayTy, SliceTy, VarArrayTy)) and not is_error_type(idx_ty):
                const_idx = self._eval_const_int_expr(expr.index)
                if const_idx is None and isinstance(expr.index, CastExpr):
                    raw_c = self._eval_const_int_expr(expr.index.expr)
                    i_info = int_type_info(idx_ty) if raw_c is not None else None
                    if raw_c is not None and i_info is not None:
                        is_signed, bits = i_info
                        mask = (1 << bits) - 1
                        trunc = raw_c & mask
                        if is_signed and (trunc & (1 << (bits - 1))):
                            trunc -= (1 << bits)
                        const_idx = trunc
                if const_idx is not None:
                    if isinstance(target_ty, FixedArrayTy) and (const_idx < 0 or const_idx >= target_ty.size):
                        raise ZcError.single(
                            code="E2050",
                            message=(
                                f"static out-of-bounds array index {const_idx} for fixed array "
                                f"`{target_ty.pretty()}` of length {target_ty.size} (valid range: 0..{target_ty.size})"
                            ),
                            span=expr.index.span,
                        )
                    if isinstance(target_ty, (SliceTy, VarArrayTy)) and const_idx < 0:
                        raise ZcError.single(
                            code="E2050",
                            message=(
                                f"static negative out-of-bounds index {const_idx} for `{target_ty.pretty()}`"
                            ),
                            span=expr.index.span,
                        )
            return self._record_expr(expr, target_ty.elem)

        if isinstance(expr, SubSliceExpr):
            return self._check_subslice_expr(expr, prefer_const=False, expected=None)

        if isinstance(expr, ArrayRepeatExpr):
            elem_ty = self._synth_expr(expr.value)
            if is_error_type(elem_ty):
                return self._record_expr(expr, ERROR_TY)
            if (
                isinstance(elem_ty, (PtrTy, OpaqueTy, SliceTy))
                or contains_ptr_type(elem_ty, self.structs, self.enums)
                or contains_slice_type(elem_ty, self.structs, self.enums)
            ):
                raise ZcError.single(
                    code="E2006",
                    message=f"raw pointer / opaque / borrowed slice type `{elem_ty.pretty()}` is forbidden inside fixed array",
                    span=expr.span,
                )
            return self._record_expr(expr, FixedArrayTy(elem_ty, expr.count))

        if isinstance(expr, ArrayLitExpr):
            if not expr.elems:
                raise ZcError.single(
                    code="E2001",
                    message="cannot infer element type of empty array literal `[]` without a type annotation",
                    span=expr.span,
                )
            elem_ty: Optional[Type] = None
            for el in expr.elems:
                if not self._is_unsuffixed_int_lit(el) and not self._is_unsuffixed_float_lit(el):
                    elem_ty = self._synth_expr(el)
                    break
            if elem_ty is None:
                elem_ty = self._synth_expr(expr.elems[0])
            if is_error_type(elem_ty):
                return self._record_expr(expr, ERROR_TY)
            if (
                isinstance(elem_ty, (PtrTy, OpaqueTy, SliceTy))
                or contains_ptr_type(elem_ty, self.structs, self.enums)
                or contains_slice_type(elem_ty, self.structs, self.enums)
            ):
                raise ZcError.single(
                    code="E2006",
                    message=f"raw pointer / opaque / borrowed slice type `{elem_ty.pretty()}` is forbidden inside fixed array",
                    span=expr.span,
                )
            for el in expr.elems:
                self._check_expr(el, elem_ty)
            return self._record_expr(expr, FixedArrayTy(elem_ty, len(expr.elems)))

        if isinstance(expr, ArrayFillExpr):
            return self._check_array_fill_expr(expr, expected=None)

        if isinstance(expr, RangeExpr):
            idx_ty = self._unify_numeric_pair(expr.start, expr.end, allow_float=False)
            if is_error_type(idx_ty):
                return self._record_expr(expr, ERROR_TY)
            return self._record_expr(expr, RangeTy(elem=idx_ty, inclusive=expr.inclusive))

        if isinstance(expr, VarArrayNewExpr):
            elem_ty = self._resolve_te(expr.elem_type, allow_void=False)
            if isinstance(elem_ty, PtrTy) or contains_ptr_type(
                elem_ty, self.structs, self.enums
            ):
                raise ZcError.single(
                    code="E2006",
                    message=f"raw pointer type `{elem_ty.pretty()}` is forbidden inside `VarArray<...>`",
                    span=expr.span,
                )
            cap_ty = self._synth_expr(expr.cap)
            if not is_error_type(cap_ty) and not is_int_type(cap_ty):
                raise ZcError.single(
                    code="E2001",
                    message=f"`vararray` capacity must be integer, found `{cap_ty.pretty()}`",
                    span=expr.cap.span,
                )
            return self._record_expr(expr, VarArrayTy(elem_ty))

        if isinstance(expr, VarArrayLitExpr):
            elem_ty = self._resolve_te(expr.elem_type, allow_void=False)
            if isinstance(elem_ty, PtrTy) or contains_ptr_type(
                elem_ty, self.structs, self.enums
            ):
                raise ZcError.single(
                    code="E2006",
                    message=f"raw pointer type `{elem_ty.pretty()}` is forbidden inside `VarArray<...>`",
                    span=expr.span,
                )
            for el in expr.elems:
                self._check_expr(el, elem_ty)
            return self._record_expr(expr, VarArrayTy(elem_ty))

        if isinstance(expr, ChanNewExpr):
            elem_ty = self._resolve_te(expr.elem_type, allow_void=False)
            if isinstance(elem_ty, PtrTy) or contains_ptr_type(
                elem_ty, self.structs, self.enums
            ):
                raise ZcError.single(
                    code="E2006",
                    message=f"raw pointer type `{elem_ty.pretty()}` is forbidden inside `chan<...>`",
                    span=expr.span,
                )
            if expr.producers is not None:
                prod_ty = self._synth_expr(expr.producers)
                if not is_error_type(prod_ty) and not is_int_type(prod_ty):
                    raise ZcError.single(
                        code="E2001",
                        message=f"`chan` producer count must be integer, found `{prod_ty.pretty()}`",
                        span=expr.producers.span,
                    )
            cap_ty = self._synth_expr(expr.cap)
            if not is_error_type(cap_ty) and not is_int_type(cap_ty):
                raise ZcError.single(
                    code="E2001",
                    message=f"`chan` capacity must be integer, found `{cap_ty.pretty()}`",
                    span=expr.cap.span,
                )
            return self._record_expr(expr, ChanTy(elem_ty))

        if isinstance(expr, Block):
            return self._check_block(expr, expected=None)

        if isinstance(expr, RegionExpr):
            ty = self._check_block(expr.body, expected=None)
            return self._record_expr(expr, ty)

        if isinstance(expr, RawBlockExpr):
            self._raw_depth += 1
            try:
                ty = self._check_block(expr.body, expected=None)
            finally:
                self._raw_depth -= 1
            return self._record_expr(expr, ty)

        if isinstance(expr, ChainedCmpExpr):
            for i, op in enumerate(expr.ops):
                self._check_comparison_pair(expr.operands[i], op, expr.operands[i + 1], expr.span)
            return self._record_expr(expr, BOOL_TY)

        if isinstance(expr, TernaryExpr):
            self._check_expr(expr.cond, BOOL_TY)
            if (
                self._is_unsuffixed_int_lit(expr.then_expr)
                and not self._is_unsuffixed_int_lit(expr.else_expr)
            ) or (
                self._is_unsuffixed_float_lit(expr.then_expr)
                and not self._is_unsuffixed_float_lit(expr.else_expr)
            ):
                ety = self._synth_expr(expr.else_expr)
                self._check_expr(expr.then_expr, ety)
                return self._record_expr(expr, ety)
            tty = self._synth_expr(expr.then_expr)
            self._check_expr(expr.else_expr, tty)
            return self._record_expr(expr, tty)

        if isinstance(expr, SizeofExpr):
            rty = self._resolve_te(expr.target_type, allow_void=False)
            self.sizeof_types[id(expr)] = rty
            return self._record_expr(expr, U64_TY)

        if isinstance(expr, ParallelExpr):
            self._par_sites[id(expr)] = ("parallel", expr)
            self._synth_expr(expr.shared)
            ta = self._synth_expr(expr.left)
            tb = self._synth_expr(expr.right)
            return self._record_expr(expr, TupleTy((ta, tb)))

        if isinstance(expr, ParReduceExpr):
            return self._check_par_reduce_expr(expr, expected=None)

        if isinstance(expr, ClosureExpr):
            return self._check_closure_expr(expr, expected=None)

        if isinstance(expr, IfExpr):
            return self._check_if_expr(expr, expected=None)

        if isinstance(expr, MatchExpr):
            return self._check_match_expr(expr, expected=None)

        if isinstance(expr, StructLitExpr):
            if expr.name not in self.structs:
                raise ZcError.single(
                    code="E2001",
                    message=f"unknown struct `{expr.name}` in struct literal",
                    span=expr.span,
                )
            sinfo = self.structs[expr.name]
            self._check_visibility(
                sinfo.ast_node.span.file, sinfo.is_pub, "struct", sinfo.name, expr.span
            )
            seen_f: Set[str] = set()
            for fname, fexpr in expr.fields:
                if fname in seen_f:
                    raise ZcError.single(
                        code="E2001",
                        message=f"duplicate field `{fname}` in struct literal `{expr.name}`",
                        span=fexpr.span,
                    )
                if fname not in sinfo.field_map:
                    self._raise_unknown_field(
                        sinfo,
                        fname,
                        error_span=fexpr.span,
                        replace_span=None,
                    )
                self._check_field_visibility(sinfo, sinfo.field_map[fname], fexpr.span)
                seen_f.add(fname)
                self._check_expr(fexpr, sinfo.field_map[fname].ty)
            missing_f = [f.name for f in sinfo.fields if f.name not in seen_f]
            if missing_f:
                m_str = ", ".join(f"`{m}`" for m in missing_f)
                raise ZcError.single(
                    code="E2001",
                    message=f"missing field(s) {m_str} in struct literal `{expr.name}`",
                    span=expr.span,
                    related=(
                        RelatedSpan(
                            sinfo.ast_node.span,
                            f"struct `{sinfo.name}` defined here",
                            role="definition",
                        ),
                    ),
                    facts={
                        "receiver_type": sinfo.name,
                        "missing_fields": missing_f,
                        "receiver_def": self._format_struct_def_summary(sinfo),
                    },
                )
            return self._record_expr(expr, StructTy(expr.name))

        if isinstance(expr, TryExpr):
            return self._check_try_expr(expr, expected=None)

        if isinstance(expr, CallExpr):
            return self._synth_call_expr(expr)

        raise ZcError.single(
            code="E2001",
            message=f"cannot synthesize type for `{type(expr).__name__}`",
            span=getattr(expr, "span", None),
        )

    def _synth_bin_expr(self, expr: BinExpr) -> Type:
        op = expr.op
        if op == "??":
            lt = self._synth_expr(expr.left)
            if is_error_type(lt):
                return self._record_expr(expr, ERROR_TY)
            if not isinstance(lt, OptionTy):
                raise ZcError.single(
                    code="E2001",
                    message=f"null-coalescing `??` requires `?T` / `Option<T>` on left, found `{lt.pretty()}`",
                    span=expr.left.span,
                )
            self._check_expr(expr.right, lt.elem)
            return self._record_expr(expr, lt.elem)

        if op in ("&&", "||"):
            self._check_expr(expr.left, BOOL_TY)
            self._check_expr(expr.right, BOOL_TY)
            return self._record_expr(expr, BOOL_TY)

        if op in ("+", "-", "*", "/"):
            if op != "/":
                l_is_lit = self._is_unsuffixed_int_lit(expr.left)
                r_is_lit = self._is_unsuffixed_int_lit(expr.right)
                lt_probe = None if l_is_lit else self._synth_expr(expr.left)
                if (
                    isinstance(lt_probe, PrimTy)
                    and lt_probe.name in _SIMD_VEC_SCALAR
                    and (lt_probe.name, op) in _SIMD_VEC_BINOPS
                ):
                    scalar_ty = _SIMD_VEC_SCALAR[lt_probe.name]
                    if r_is_lit:
                        self._check_expr(expr.right, scalar_ty)
                    else:
                        rt_probe = self._synth_expr(expr.right)
                        if not is_error_type(rt_probe) and rt_probe != lt_probe and rt_probe != scalar_ty:
                            self._raise_type_mismatch(
                                lt_probe,
                                rt_probe,
                                expr.right.span,
                                message=f"expected `{lt_probe.pretty()}` or `{scalar_ty.pretty()}` for vector `{op}`, found `{rt_probe.pretty()}`",
                            )
                    return self._record_expr(expr, lt_probe)
                if not r_is_lit:
                    rt_probe = self._synth_expr(expr.right)
                    if (
                        isinstance(rt_probe, PrimTy)
                        and rt_probe.name in _SIMD_VEC_SCALAR
                        and (rt_probe.name, op) in _SIMD_VEC_BINOPS
                    ):
                        scalar_ty = _SIMD_VEC_SCALAR[rt_probe.name]
                        if l_is_lit:
                            self._check_expr(expr.left, scalar_ty)
                        elif lt_probe is not None and not is_error_type(lt_probe) and lt_probe != scalar_ty:
                            self._raise_type_mismatch(
                                scalar_ty,
                                lt_probe,
                                expr.left.span,
                                message=f"expected `{rt_probe.pretty()}` or `{scalar_ty.pretty()}` for vector `{op}`, found `{lt_probe.pretty()}`",
                            )
                        return self._record_expr(expr, rt_probe)
            ty = self._unify_numeric_pair(expr.left, expr.right, allow_float=True)
            return self._record_expr(expr, ty)

        if op in ("&", "|", "^"):
            if not self._is_unsuffixed_int_lit(expr.left):
                lt = self._synth_expr(expr.left)
                if is_error_type(lt):
                    return self._record_expr(expr, ERROR_TY)
                if isinstance(lt, FlagsTy):
                    self._check_expr(expr.right, lt)
                    return self._record_expr(expr, lt)
                if (
                    isinstance(lt, PrimTy)
                    and lt.name in _SIMD_VEC_SCALAR
                    and (lt.name, op) in _SIMD_VEC_BINOPS
                ):
                    scalar_ty = _SIMD_VEC_SCALAR[lt.name]
                    if self._is_unsuffixed_int_lit(expr.right):
                        self._check_expr(expr.right, scalar_ty)
                    else:
                        rt = self._synth_expr(expr.right)
                        if not is_error_type(rt) and rt != lt and rt != scalar_ty:
                            self._raise_type_mismatch(
                                lt,
                                rt,
                                expr.right.span,
                                message=f"expected `{lt.pretty()}` or `{scalar_ty.pretty()}` for vector `{op}`, found `{rt.pretty()}`",
                            )
                    return self._record_expr(expr, lt)
                if not is_int_type(lt):
                    raise ZcError.single(
                        code="E2001",
                        message=f"bitwise `{op}` requires integer or `flags` operand, found `{lt.pretty()}`",
                        span=expr.left.span,
                    )
                rt = self._check_expr(expr.right, lt)
                return self._record_expr(expr, ERROR_TY if is_error_type(rt) else lt)
            ty = self._unify_numeric_pair(expr.left, expr.right, allow_float=False)
            return self._record_expr(expr, ty)

        if op in ("%", "+%", "-%", "*%", "+|", "-|"):
            ty = self._unify_numeric_pair(expr.left, expr.right, allow_float=False)
            return self._record_expr(expr, ty)

        if op in ("<<", ">>"):
            lt = self._synth_expr(expr.left)
            if is_error_type(lt):
                return self._record_expr(expr, ERROR_TY)
            if not is_int_type(lt):
                raise ZcError.single(
                    code="E2001",
                    message=f"shift `{op}` requires integer left operand, found `{lt.pretty()}`",
                    span=expr.left.span,
                )
            if self._is_unsuffixed_int_lit(expr.right):
                self._check_expr(expr.right, lt)
            else:
                rt = self._synth_expr(expr.right)
                if not is_error_type(rt) and not is_int_type(rt):
                    raise ZcError.single(
                        code="E2001",
                        message=f"shift `{op}` count must be integer, found `{rt.pretty()}`",
                        span=expr.right.span,
                    )
            return self._record_expr(expr, lt)

        if op in ("<", "<=", ">", ">=", "==", "!="):
            self._check_comparison_pair(expr.left, op, expr.right, expr.span)
            return self._record_expr(expr, BOOL_TY)

        raise ZcError.single(
            code="E2001",
            message=f"unknown binary operator `{op}`",
            span=expr.span,
        )

    def _check_try_expr(self, expr: TryExpr, expected: Optional[Type]) -> Type:
        inner_ty = self._synth_expr(expr.expr)
        if isinstance(inner_ty, ResultTy):
            if not isinstance(self._current_return_type, ResultTy):
                raise ZcError.single(
                    code="E2001",
                    message=f"`?` operator on `{inner_ty.pretty()}` can only be used in a function returning `Result<_, {inner_ty.err.pretty()}>`, found `{self._current_return_type.pretty()}`",
                    span=expr.span,
                )
            if inner_ty.err != self._current_return_type.err:
                raise ZcError.single(
                    code="E2001",
                    message=f"`?` error type mismatch: expression has error `{inner_ty.err.pretty()}`, enclosing function returns error `{self._current_return_type.err.pretty()}`",
                    span=expr.span,
                )
            res_ty = inner_ty.ok
        elif isinstance(inner_ty, OptionTy):
            if not isinstance(self._current_return_type, OptionTy):
                raise ZcError.single(
                    code="E2001",
                    message=f"`?` operator on `{inner_ty.pretty()}` can only be used in a function returning `Option<_>`, found `{self._current_return_type.pretty()}`",
                    span=expr.span,
                )
            res_ty = inner_ty.elem
        else:
            raise ZcError.single(
                code="E2001",
                message=f"`?` operator requires `Result<T, E>` or `Option<T>`, found `{inner_ty.pretty()}`",
                span=expr.span,
            )
        if expected is not None and res_ty != expected:
            raise ZcError.single(
                code="E2001",
                message=f"type mismatch: expected `{expected.pretty()}`, found `{res_ty.pretty()}`",
                span=expr.span,
            )
        return self._record_expr(expr, res_ty)

    def _unwrap_tail(self, expr: Expr) -> Expr:
        if isinstance(expr, Block) and expr.tail_expr is not None:
            return expr.tail_expr
        return expr

    def _is_bare_result_ctor(self, expr: Expr) -> Optional[Tuple[str, CallExpr]]:
        tail = self._unwrap_tail(expr)
        if isinstance(tail, CallExpr) and not tail.turbofish_args and len(tail.args) == 1:
            if (
                isinstance(tail.callee, IdentExpr)
                and tail.callee.name in ("Ok", "Err")
                and self._lookup(tail.callee.name) is None
            ):
                return tail.callee.name, tail
            if (
                isinstance(tail.callee, PathExpr)
                and tail.callee.qualifier == "Result"
                and tail.callee.member in ("Ok", "Err")
            ):
                return tail.callee.member, tail
        return None

    def _is_bare_none(self, expr: Expr) -> bool:
        tail = self._unwrap_tail(expr)
        if isinstance(tail, IdentExpr) and tail.name == "None" and self._lookup("None") is None:
            return True
        if isinstance(tail, PathExpr) and tail.qualifier == "Option" and tail.member == "None":
            return True
        return False

    def _is_bare_some(self, expr: Expr) -> Optional[CallExpr]:
        tail = self._unwrap_tail(expr)
        if isinstance(tail, CallExpr) and len(tail.args) == 1:
            if (
                isinstance(tail.callee, IdentExpr)
                and tail.callee.name == "Some"
                and self._lookup("Some") is None
            ) or (
                isinstance(tail.callee, PathExpr)
                and tail.callee.qualifier == "Option"
                and tail.callee.member == "Some"
            ):
                return tail
        return None

    def _check_if_expr(
        self, expr: IfExpr, expected: Optional[Type]
    ) -> Type:
        self._push_scope()
        try:
            self._check_cond_inits_and_cond(
                expr, expr.cond_inits, expr.cond, expr.is_bare_decl_cond
            )
            before_assigned = set(self._assigned)
            before_guards = self._branch_guards.copy()
            then_muts = self._collect_mutated_var_ids(expr.then_block)
            else_muts = (
                self._collect_mutated_var_ids(expr.else_branch)
                if expr.else_branch is not None
                else set()
            )

            if expr.else_branch is None:
                self._branch_guards = before_guards.copy()
                self._extract_branch_facts(expr.cond, True, self._branch_guards)
                self._row_field_guards.append(expr.cond)
                saved_pg_if = list(self._active_path_guards)
                self._active_path_guards.append((expr.cond, True))
                try:
                    self._check_block(expr.then_block, expected=None)
                finally:
                    self._row_field_guards.pop()
                    self._active_path_guards = saved_pg_if
                then_assigned = set(self._assigned)
                then_div = self._cf_diverged
                if expr.must_diverge and not then_div:
                    raise ZcError.single(
                        code="E2016",
                        message="`guard` `else` block must diverge (`return`, `stop`, `next`, or `=> :label`)",
                        span=expr.then_block.span,
                        hint="add `return`, `stop`, or `next` at the end of the `guard` `else` block",
                    )
                self._assigned = before_assigned
                self._cf_diverged = False
                self._cf_escaped_targets = set()
                self._branch_guards = before_guards.copy()
                if then_div:
                    # Early-exit guard (`if i == j { return; }`): negated cond holds afterwards!
                    self._extract_branch_facts(expr.cond, False, self._branch_guards)
                    self._active_path_guards.append((expr.cond, False))
                else:
                    for vid in then_muts:
                        self._branch_guards.invalidate_var(vid)
                for vid in then_assigned - before_assigned:
                    self._missing_branch_spans[vid] = expr.span
                if expected is not None and not is_error_type(expected) and not is_unit_or_void(expected):
                    self._raise_type_mismatch(
                        expected,
                        UNIT_TY,
                        expr.span,
                        message=f"`if` without `else` returns `unit`, expected `{expected.pretty()}`",
                    )
                return self._record_expr(expr, UNIT_TY)

            def _join_branches(
                then_a: Set[int],
                then_d: bool,
                then_t: Set[Optional[int]],
                else_a: Set[int],
                else_d: bool,
                else_t: Set[Optional[int]],
                then_g: Optional[_BranchGuardState] = None,
                else_g: Optional[_BranchGuardState] = None,
            ) -> None:
                assert expr.else_branch is not None
                if then_d and else_d:
                    self._assigned = set(before_assigned)
                    self._cf_diverged = True
                    self._cf_escaped_targets = then_t | else_t
                    self._branch_guards = before_guards.copy()
                elif then_d:
                    self._assigned = else_a
                    self._cf_diverged = False
                    self._cf_escaped_targets = set()
                    self._branch_guards = else_g.copy() if else_g is not None else before_guards.copy()
                elif else_d:
                    self._assigned = then_a
                    self._cf_diverged = False
                    self._cf_escaped_targets = set()
                    self._branch_guards = then_g.copy() if then_g is not None else before_guards.copy()
                else:
                    self._assigned = then_a & else_a
                    self._cf_diverged = False
                    self._cf_escaped_targets = set()
                    self._branch_guards = before_guards.copy()
                    for vid in then_muts | else_muts:
                        self._branch_guards.invalidate_var(vid)
                    for vid in then_a - else_a:
                        self._missing_branch_spans[vid] = expr.else_branch.span
                    for vid in else_a - then_a:
                        self._missing_branch_spans[vid] = expr.then_block.span

            if expected is not None:
                self._assigned = set(before_assigned)
                self._branch_guards = before_guards.copy()
                self._extract_branch_facts(expr.cond, True, self._branch_guards)
                saved_pg_exp = list(self._active_path_guards)
                self._active_path_guards = saved_pg_exp + [(expr.cond, True)]
                try:
                    self._check_block(expr.then_block, expected=expected)
                finally:
                    self._active_path_guards = saved_pg_exp
                then_a, then_d, then_t = (
                    set(self._assigned),
                    self._cf_diverged,
                    set(self._cf_escaped_targets),
                )
                then_g = self._branch_guards.copy()
                self._pop_scope()
                self._assigned = set(before_assigned)
                self._cf_diverged = False
                self._cf_escaped_targets = set()
                self._branch_guards = before_guards.copy()
                self._extract_branch_facts(expr.cond, False, self._branch_guards)
                self._active_path_guards = saved_pg_exp + [(expr.cond, False)]
                try:
                    if isinstance(expr.else_branch, Block):
                        self._check_block(expr.else_branch, expected=expected)
                    else:
                        self._check_if_expr(expr.else_branch, expected=expected)
                finally:
                    self._active_path_guards = saved_pg_exp
                else_a, else_d, else_t = (
                    set(self._assigned),
                    self._cf_diverged,
                    set(self._cf_escaped_targets),
                )
                else_g = self._branch_guards.copy()
                self._push_scope()
                _join_branches(then_a, then_d, then_t, else_a, else_d, else_t, then_g, else_g)
                return self._record_expr(expr, expected)

            # Cross-branch inference for `if c { Ok(v) } else { Err(e) }` and `if c { Some(v) } else { None }`
            if isinstance(expr.else_branch, Block):
                r_then = self._is_bare_result_ctor(expr.then_block)
                r_else = self._is_bare_result_ctor(expr.else_branch)
                if (
                    r_then is not None
                    and r_else is not None
                    and r_then[0] != r_else[0]
                    and not expr.then_block.stmts
                    and not expr.else_branch.stmts
                ):
                    ok_call = r_then[1] if r_then[0] == "Ok" else r_else[1]
                    err_call = r_then[1] if r_then[0] == "Err" else r_else[1]
                    ok_ty = self._synth_expr(ok_call.args[0])
                    err_ty = self._synth_expr(err_call.args[0])
                    inferred_res = ResultTy(ok_ty, err_ty)
                    self._assigned = set(before_assigned)
                    self._check_block(expr.then_block, expected=inferred_res)
                    then_a, then_d, then_t = set(self._assigned), self._cf_diverged, set(self._cf_escaped_targets)
                    self._pop_scope()
                    self._assigned = set(before_assigned)
                    self._check_block(expr.else_branch, expected=inferred_res)
                    else_a, else_d, else_t = set(self._assigned), self._cf_diverged, set(self._cf_escaped_targets)
                    self._push_scope()
                    _join_branches(then_a, then_d, then_t, else_a, else_d, else_t)
                    return self._record_expr(expr, inferred_res)
                if self._is_bare_none(expr.then_block) and not expr.then_block.stmts:
                    s_el = self._is_bare_some(expr.else_branch)
                    if s_el is not None and not expr.else_branch.stmts:
                        self._pop_scope()
                        self._assigned = set(before_assigned)
                        el_ty = self._synth_expr(s_el.args[0])
                        inferred_opt = OptionTy(el_ty)
                        self._check_block(expr.else_branch, expected=inferred_opt)
                        else_a, else_d, else_t = set(self._assigned), self._cf_diverged, set(self._cf_escaped_targets)
                        self._push_scope()
                        self._assigned = set(before_assigned)
                        self._check_block(expr.then_block, expected=inferred_opt)
                        then_a, then_d, then_t = set(self._assigned), self._cf_diverged, set(self._cf_escaped_targets)
                        _join_branches(then_a, then_d, then_t, else_a, else_d, else_t)
                        return self._record_expr(expr, inferred_opt)
                if self._is_bare_none(expr.else_branch) and not expr.else_branch.stmts:
                    s_th = self._is_bare_some(expr.then_block)
                    if s_th is not None and not expr.then_block.stmts:
                        self._assigned = set(before_assigned)
                        el_ty = self._synth_expr(s_th.args[0])
                        inferred_opt = OptionTy(el_ty)
                        self._check_block(expr.then_block, expected=inferred_opt)
                        then_a, then_d, then_t = set(self._assigned), self._cf_diverged, set(self._cf_escaped_targets)
                        self._pop_scope()
                        self._assigned = set(before_assigned)
                        self._check_block(expr.else_branch, expected=inferred_opt)
                        else_a, else_d, else_t = set(self._assigned), self._cf_diverged, set(self._cf_escaped_targets)
                        self._push_scope()
                        _join_branches(then_a, then_d, then_t, else_a, else_d, else_t)
                        return self._record_expr(expr, inferred_opt)

            self._assigned = set(before_assigned)
            self._branch_guards = before_guards.copy()
            self._extract_branch_facts(expr.cond, True, self._branch_guards)
            saved_pg_syn = list(self._active_path_guards)
            self._active_path_guards = saved_pg_syn + [(expr.cond, True)]
            try:
                then_ty = self._check_block(expr.then_block, expected=None)
            finally:
                self._active_path_guards = saved_pg_syn
            then_a, then_d, then_t = (
                set(self._assigned),
                self._cf_diverged,
                set(self._cf_escaped_targets),
            )
            then_g = self._branch_guards.copy()
            self._pop_scope()
            self._assigned = set(before_assigned)
            self._cf_diverged = False
            self._cf_escaped_targets = set()
            self._branch_guards = before_guards.copy()
            self._extract_branch_facts(expr.cond, False, self._branch_guards)

            if then_d and expr.then_block.tail_expr is None:
                self._active_path_guards = saved_pg_syn + [(expr.cond, False)]
                try:
                    else_ty = (
                        self._check_block(expr.else_branch, expected=None)
                        if isinstance(expr.else_branch, Block)
                        else self._check_if_expr(expr.else_branch, expected=None)
                    )
                finally:
                    self._active_path_guards = saved_pg_syn
                else_a, else_d, else_t = (
                    set(self._assigned),
                    self._cf_diverged,
                    set(self._cf_escaped_targets),
                )
                else_g = self._branch_guards.copy()
                self._push_scope()
                _join_branches(then_a, then_d, then_t, else_a, else_d, else_t, then_g, else_g)
                return self._record_expr(expr, else_ty)

            exp_else: Optional[Type] = None if is_error_type(then_ty) else then_ty
            self._active_path_guards = saved_pg_syn + [(expr.cond, False)]
            try:
                if isinstance(expr.else_branch, Block):
                    else_ty = self._check_block(expr.else_branch, expected=exp_else)
                else:
                    else_ty = self._check_if_expr(expr.else_branch, expected=exp_else)
            finally:
                self._active_path_guards = saved_pg_syn
            else_a, else_d, else_t = (
                set(self._assigned),
                self._cf_diverged,
                set(self._cf_escaped_targets),
            )
            else_g = self._branch_guards.copy()
            self._push_scope()
            _join_branches(then_a, then_d, then_t, else_a, else_d, else_t, then_g, else_g)
            final_ty = else_ty if not is_error_type(else_ty) else then_ty
            return self._record_expr(expr, final_ty)
        finally:
            self._pop_scope()

    def _synth_ahead(self, expr: CallExpr) -> Type:
        """`ahead(p, decide, then)`: run `then(p.guess)` while `decide()` finds the
        exact answer, and run it again only if the answer differs. The result is
        `then(decide().yes)`. `then` must be silent (`_check_ahead_sites`)."""

        def answer(name: str, fname: str) -> Optional[StructTy]:
            info = self.structs.get(name)
            if info is None or fname not in info.field_map or info.field_map[fname].ty != BOOL_TY:
                return None
            return StructTy(name)

        def refuse(message: str, span: SourceSpan) -> ZcError:
            return ZcError.single(code="E2001", message=message, span=span)

        if len(expr.args) != 3:
            raise refuse(f"`ahead` expects `(probable, decide, then)`, found {len(expr.args)} argument(s)", expr.span)
        probable, exact = answer("Probable", "guess"), answer("Exact", "yes")
        if probable is None or exact is None:
            raise refuse('`ahead` needs `import "std/guess"`', expr.span)
        guess_e, decide_e, then_e = expr.args
        if not (isinstance(decide_e, ClosureExpr) and isinstance(then_e, ClosureExpr)):
            raise refuse(
                "`ahead` takes what it runs as closures, `|| ...` and `|yes| ...`, so that it can check them", expr.span
            )
        guess_ty = self._synth_expr(guess_e)
        if not is_error_type(guess_ty) and guess_ty != probable:
            raise refuse(f"`ahead` starts from a `Probable`, found `{guess_ty.pretty()}`", guess_e.span)

        # What each closure takes from here: names of the enclosing function.
        def captures(e: ClosureExpr) -> List[Tuple[str, Type]]:
            names: Dict[str, None] = {}
            todo: List[object] = [e.body]
            while todo:
                node = todo.pop()
                if isinstance(node, (list, tuple)):
                    todo.extend(node)
                elif is_dataclass(node) and not isinstance(node, SourceSpan):
                    if isinstance(node, IdentExpr):
                        names[node.name] = None
                    todo.extend(getattr(node, f.name) for f in fields(node) if f.name != "span")
            own = {p.name for p in e.params}
            bound = ((n, self._lookup(n)) for n in names if n not in own)
            return [(n, b.ty) for n, b in bound if b is not None]

        taken = captures(decide_e) + captures(then_e)
        # The decision gives an `Exact`, never a `Probable`; what follows takes a `bool`.
        self._check_closure_expr(decide_e, expected=FnTy(params=(), return_type=exact))
        then_ty = self._check_closure_expr(then_e, expected=FnTy(params=(BOOL_TY,), return_type=None))
        assert isinstance(then_ty, FnTy)
        self._ahead_sites.append((expr, taken))
        self.call_targets[id(expr)] = CallTargetInfo(kind="builtin", name="ahead")
        return self._record_expr(expr, then_ty.return_type)

    def _holds_view(self, ty: object, seen: Set[str], *, slices: bool) -> bool:
        """True if a `ty` value can reach memory it does not own: a writable view,
        or with `slices` any view at all."""
        if isinstance(ty, SliceTy):
            return slices or ty.is_mut or self._holds_view(ty.elem, seen, slices=slices)
        if isinstance(ty, (VarArrayTy, PtrTy, ChanTy, FnTy, RowHandleTy, TableRefTy)):
            return True
        if isinstance(ty, (tuple, list)):
            return any(self._holds_view(t, seen, slices=slices) for t in ty)
        if isinstance(ty, StructTy) and ty.name in self.structs:
            if ty.name in seen:
                return False
            seen.add(ty.name)
            return any(self._holds_view(f.ty, seen, slices=slices) for f in self.structs[ty.name].fields)
        if isinstance(ty, EnumTy) and ty.name in self.enums:
            info = self.enums[ty.name]
            if info.is_recursive:
                return True  # its cells live in the arena of the thread that built them
            return any(self._holds_view(v.payload_types, seen, slices=slices) for v in info.variants)
        if isinstance(ty, Type):
            return any(self._holds_view(getattr(ty, f.name), seen, slices=slices) for f in fields(ty))
        return False

    def _check_ahead_sites(self) -> None:
        """`E5303`: what runs before the exact answer changes nothing outside itself.

        `then` and all it calls take no writable view from the enclosing function,
        use no table, no `raw`, no C function but libm, no function value and no
        parallel construct: its only effect is the value it returns. `decide` runs at
        the same time, so it takes no writable view either."""
        for call, taken in self._ahead_sites:
            result = self.expr_types.get(id(call))
            if result == UNIT_TY or self._holds_view(result, set(), slices=True):
                self.errors.error(
                    code="E5303",
                    message=f"`ahead` returns a value of its own, not `{result.pretty()}`",
                    span=call.span,
                    hint="return numbers, booleans, or structs and fixed arrays of them",
                )
            for name, ty in taken:
                if self._holds_view(ty, set(), slices=False):
                    self.errors.error(
                        code="E5303",
                        message=f"`ahead` cannot take `{name}`: through it memory could change before the answer",
                        span=call.span,
                        hint=f"bind a read-only view first, as in `view: const T[] := {name}`",
                    )
            then_e = call.args[2]
            assert isinstance(then_e, ClosureExpr)
            self._check_silent(then_e.body, then_e.span)

    def _check_silent(self, root: object, at: SourceSpan) -> None:
        """Report the first thing `root` does that cannot be taken back."""
        math_only = _PURE_EXTERNS - {"memcpy", "memmove", "memset"}
        table_types = (RowHandleTy, RowViewTy, TableRefTy, TableSnapshotTy, TablePatchTy, ViewRefTy, PhaseRefTy)
        seen: Set[str] = set()
        todo: List[Tuple[object, Tuple[str, ...]]] = [(root, ())]
        while todo:
            node, path = todo.pop()
            if isinstance(node, (list, tuple)):
                todo.extend((n, path) for n in reversed(node))
                continue
            if not is_dataclass(node) or isinstance(node, SourceSpan):
                continue
            what: Optional[str] = None
            called: Optional[str] = None
            if isinstance(node, RawBlockExpr):
                what = "a `raw { ... }` block"
            elif isinstance(node, (ParForStmt, ParReduceExpr, ParallelExpr)):
                what = "a parallel construct"
            elif isinstance(node, ChanNewExpr):
                what = "a channel"
            elif isinstance(node, StateTransitionExpr) or isinstance(self.expr_types.get(id(node)), table_types):
                what = "a table"
            elif isinstance(node, CallExpr):
                ct = self.call_targets.get(id(node))
                if ct is None or ct.kind in ("ctor", "flags_method"):
                    pass
                elif ct.kind == "fn" and ct.name in self.fns:
                    called = ct.name
                elif ct.kind == "extern" and ct.name in math_only:
                    pass
                elif ct.kind == "builtin" and ct.name not in ("ahead", "span_computed"):
                    pass
                else:
                    what = f"calling `{ct.name}`"
            elif isinstance(node, IdentExpr) and node.name in self.fns and isinstance(self.expr_types.get(id(node)), FnTy):
                what = f"using `{node.name}` as a value"
            if called is not None and called not in seen:
                seen.add(called)
                attrs = {a.name for a in self.fns[called].attrs}
                if attrs & {"memo", "memo_ring", "may_not_end"}:
                    what = f"calling `{called}` (`#[memo]` writes a cache, `#[may_not_end]` may never return)"
                else:
                    todo.append((self.fns[called].ast_node, path + (called,)))
            if what is not None:
                via = " (through " + " -> ".join(f"`{n}`" for n in path) + ")" if path else ""
                self.errors.error(
                    code="E5303",
                    message=f"{what}{via} could be seen before the exact answer of `ahead`",
                    span=at,
                    hint="do it with the value `ahead` returns, once the answer is exact",
                )
                return
            children = [getattr(node, f.name) for f in fields(node) if f.name != "span"]
            if isinstance(node, CallExpr) and isinstance(node.callee, IdentExpr):
                children = [node.args]  # the name is the call itself, not a value
            todo.extend((c, path) for c in reversed(children))

    def _check_closure_expr(
        self, expr: ClosureExpr, expected: Optional[FnTy] | Optional[Type]
    ) -> Type:
        exp_fn: Optional[FnTy] = None
        if expected is not None:
            if not isinstance(expected, FnTy):
                raise ZcError.single(
                    code="E2001",
                    message=f"closure found where `{expected.pretty()}` was expected",
                    span=expr.span,
                )
            exp_fn = expected
            if len(expr.params) != len(exp_fn.params):
                raise ZcError.single(
                    code="E2001",
                    message=f"closure expected {len(exp_fn.params)} parameter(s), found {len(expr.params)}",
                    span=expr.span,
                )

        param_types: List[Type] = []
        seen_p: Set[str] = set()
        for idx, cp in enumerate(expr.params):
            if cp.name in seen_p:
                raise ZcError.single(
                    code="E2004",
                    message=f"duplicate closure parameter `{cp.name}`",
                    span=cp.span,
                )
            seen_p.add(cp.name)
            if cp.type_expr is not None:
                pty = self._resolve_te(cp.type_expr, allow_void=False)
                if exp_fn is not None and pty != exp_fn.params[idx]:
                    raise ZcError.single(
                        code="E2001",
                        message=f"closure parameter `{cp.name}` has type `{pty.pretty()}`, expected `{exp_fn.params[idx].pretty()}`",
                        span=cp.span,
                    )
                param_types.append(pty)
            elif exp_fn is not None:
                param_types.append(exp_fn.params[idx])
            else:
                raise ZcError.single(
                    code="E2001",
                    message=f"cannot infer type for closure parameter `{cp.name}`; add a type annotation",
                    span=cp.span,
                )

        ann_ret: Optional[Type] = None
        if expr.return_type is not None:
            ann_ret = self._resolve_te(expr.return_type, allow_void=True)
            if ann_ret == VOID_TY:
                ann_ret = UNIT_TY
            if exp_fn is not None and exp_fn.return_type is not None and ann_ret != exp_fn.return_type:
                raise ZcError.single(
                    code="E2001",
                    message=f"closure return type `{ann_ret.pretty()}` mismatches expected `{exp_fn.return_type.pretty()}`",
                    span=expr.return_type.span,
                )
        elif exp_fn is not None:
            ann_ret = exp_fn.return_type

        self._push_scope()
        for cp, pty in zip(expr.params, param_types):
            mult = Mult.ONE if is_linear_default(pty, self.enums) else Mult.MANY
            self._bind(cp.name, pty, is_mut=False, mult=mult, span=cp.span)

        saved_ret = self._current_return_type
        saved_loop_labels = self._loop_labels
        saved_block_frames = self._block_frames
        saved_raw_depth = self._raw_depth
        saved_div = self._cf_diverged
        saved_targets = self._cf_escaped_targets
        self._current_return_type = ann_ret if ann_ret is not None else UNIT_TY
        self._loop_labels = []
        self._block_frames = []
        self._raw_depth = 0
        self._cf_diverged = False
        self._cf_escaped_targets = set()
        try:
            if ann_ret is not None:
                body_ty = self._check_expr(expr.body, ann_ret)
            else:
                body_ty = self._synth_expr(expr.body)
        finally:
            self._current_return_type = saved_ret
            self._loop_labels = saved_loop_labels
            self._block_frames = saved_block_frames
            self._raw_depth = saved_raw_depth
            self._cf_diverged = saved_div
            self._cf_escaped_targets = saved_targets
            self._pop_scope()

        fn_ty = FnTy(params=tuple(param_types), return_type=body_ty)
        return self._record_expr(expr, fn_ty)

    def _synth_call_expr(self, expr: CallExpr) -> Type:
        for _bi in range(len(expr.args) - 1):
            _a0, _a1 = expr.args[_bi], expr.args[_bi + 1]
            if (
                isinstance(_a0, LitExpr) and _a0.kind == "bool"
                and isinstance(_a1, LitExpr) and _a1.kind == "bool"
            ):
                self.warnings.append(
                    Diagnostic(
                        code="W2003",
                        severity="warning",
                        message="adjacent bare boolean literals are hard to read (boolean blindness)",
                        span=_a0.span.merge(_a1.span),
                        hint="prefer typed `flags`, an `enum`, or named locals explaining each flag",
                        kind="boolean_blindness",
                    )
                )
                break
        callee = expr.callee
        was_extern = self._in_extern_arg

        # 1. PathExpr constructor calls: Enum::Variant(args...), Option::Some(x), Result::Ok(x), Result::Err(e)
        if isinstance(callee, PathExpr):
            if callee.qualifier == "Option" and callee.member == "Some":
                if len(expr.args) != 1:
                    raise ZcError.single(
                        code="E2001",
                        message=f"`Option::Some` expects 1 argument, found {len(expr.args)}",
                        span=expr.span,
                    )
                if expr.turbofish_args:
                    if len(expr.turbofish_args) != 1 or not isinstance(expr.turbofish_args[0], TypeExpr):
                        raise ZcError.single(
                            code="E2001",
                            message="`Option::Some::<T>` expects 1 type argument",
                            span=expr.span,
                        )
                    t = self._resolve_te(expr.turbofish_args[0], allow_void=False)
                    self._with_extern_arg(False, lambda: self._check_expr(expr.args[0], t))
                else:
                    t = self._with_extern_arg(False, lambda: self._synth_expr(expr.args[0]))
                self.call_targets[id(expr)] = CallTargetInfo(
                    kind="option_some", name="Some", enum_name="Option", tag=0
                )
                return self._record_expr(expr, OptionTy(t))

            if callee.qualifier == "Result" and callee.member in ("Ok", "Err"):
                if len(expr.args) != 1:
                    raise ZcError.single(
                        code="E2001",
                        message=f"`Result::{callee.member}` expects 1 argument, found {len(expr.args)}",
                        span=expr.span,
                    )
                if expr.turbofish_args:
                    if (
                        len(expr.turbofish_args) != 2
                        or not isinstance(expr.turbofish_args[0], TypeExpr)
                        or not isinstance(expr.turbofish_args[1], TypeExpr)
                    ):
                        raise ZcError.single(
                            code="E2001",
                            message=f"`Result::{callee.member}::<T, E>` expects 2 type arguments",
                            span=expr.span,
                        )
                    ok_t = self._resolve_te(expr.turbofish_args[0], allow_void=False)
                    err_t = self._resolve_te(expr.turbofish_args[1], allow_void=False)
                    if callee.member == "Ok":
                        self._with_extern_arg(False, lambda: self._check_expr(expr.args[0], ok_t))
                        self.call_targets[id(expr)] = CallTargetInfo(
                            kind="result_ok", name="Ok", enum_name="Result", tag=0
                        )
                    else:
                        self._with_extern_arg(False, lambda: self._check_expr(expr.args[0], err_t))
                        self.call_targets[id(expr)] = CallTargetInfo(
                            kind="result_err", name="Err", enum_name="Result", tag=1
                        )
                    return self._record_expr(expr, ResultTy(ok_t, err_t))
                raise ZcError.single(
                    code="E2001",
                    message=f"cannot infer full type `Result<T, E>` for `Result::{callee.member}(...)`; add a `Result<T, E>` type annotation or use `Result::{callee.member}::<T, E>(...)`",
                    span=expr.span,
                )

            if callee.qualifier in self.flags:
                flinfo = self.flags[callee.qualifier]
                self._check_visibility(
                    flinfo.ast_node.span.file, flinfo.is_pub, "flags", flinfo.name, callee.span
                )
                if callee.member == "from_bits":
                    if len(expr.args) != 1:
                        raise ZcError.single(
                            code="E2001",
                            message=f"`{flinfo.name}.from_bits` expects 1 argument (`{flinfo.underlying.name}`), found {len(expr.args)}",
                            span=expr.span,
                            kind="arity_mismatch",
                            facts={
                                "callee": f"{flinfo.name}.from_bits",
                                "callee_sig": f"fn {flinfo.name}.from_bits(bits: {flinfo.underlying.name}) -> {flinfo.name}",
                                "expected_arity": 1,
                                "found_arity": len(expr.args),
                            },
                        )
                    self._with_extern_arg(False, lambda: self._check_expr(expr.args[0], flinfo.underlying))
                    self.call_targets[id(expr)] = CallTargetInfo(
                        kind="flags_ctor", name="from_bits", enum_name=flinfo.name
                    )
                    return self._record_expr(expr, FlagsTy(flinfo.name, flinfo.underlying))
                raise ZcError.single(
                    code="E2001",
                    message=f"flags `{flinfo.name}` has no associated function `{callee.member}`",
                    span=callee.span,
                    hint=f"use `{flinfo.name}.from_bits(x)` to construct from `{flinfo.underlying.name}`",
                )

            if callee.qualifier not in self.enums:
                raise ZcError.single(
                    code="E2001",
                    message=f"unknown enum `{callee.qualifier}`",
                    span=callee.span,
                )
            einfo = self.enums[callee.qualifier]
            self._check_visibility(
                einfo.ast_node.span.file, einfo.is_pub, "enum", einfo.name, callee.span
            )
            if callee.member not in einfo.variant_map:
                raise ZcError.single(
                    code="E2001",
                    message=f"enum `{callee.qualifier}` has no variant `{callee.member}`",
                    span=callee.span,
                )
            vinfo = einfo.variant_map[callee.member]
            if len(expr.args) != len(vinfo.payload_types):
                raise ZcError.single(
                    code="E2001",
                    message=f"variant `{callee.qualifier}::{callee.member}` expects {len(vinfo.payload_types)} argument(s), found {len(expr.args)}",
                    span=expr.span,
                )
            for arg, pt in zip(expr.args, vinfo.payload_types):
                self._with_extern_arg(False, lambda a=arg, t=pt: self._check_expr(a, t))
            self.call_targets[id(expr)] = CallTargetInfo(
                kind="ctor",
                name=vinfo.name,
                enum_name=einfo.name,
                tag=vinfo.tag,
            )
            return self._record_expr(expr, EnumTy(einfo.name))

        # 1B. Method calls on flags, arrays, slices, and callable struct fields
        if isinstance(callee, FieldExpr):
            # Associated call `Flags.from_bits(x)`
            if (
                isinstance(callee.target, IdentExpr)
                and self._lookup(callee.target.name) is None
                and callee.target.name in self.flags
            ):
                flinfo = self.flags[callee.target.name]
                self._check_visibility(
                    flinfo.ast_node.span.file, flinfo.is_pub, "flags", flinfo.name, callee.span
                )
                if callee.field == "from_bits":
                    if len(expr.args) != 1:
                        raise ZcError.single(
                            code="E2001",
                            message=f"`{flinfo.name}.from_bits` expects 1 argument (`{flinfo.underlying.name}`), found {len(expr.args)}",
                            span=expr.span,
                            kind="arity_mismatch",
                            facts={
                                "callee": f"{flinfo.name}.from_bits",
                                "callee_sig": f"fn {flinfo.name}.from_bits(bits: {flinfo.underlying.name}) -> {flinfo.name}",
                                "expected_arity": 1,
                                "found_arity": len(expr.args),
                            },
                        )
                    self._with_extern_arg(False, lambda: self._check_expr(expr.args[0], flinfo.underlying))
                    self.call_targets[id(expr)] = CallTargetInfo(
                        kind="flags_ctor", name="from_bits", enum_name=flinfo.name
                    )
                    return self._record_expr(expr, FlagsTy(flinfo.name, flinfo.underlying))
                raise ZcError.single(
                    code="E2001",
                    message=f"flags `{flinfo.name}` has no associated function `{callee.field}`",
                    span=callee.span,
                    hint=f"use `{flinfo.name}.from_bits(x)` to construct from `{flinfo.underlying.name}`",
                )

            # Associated `#[wire]` struct call: `Pkt.validate_wire(buf)` / `encode_wire(val, buf)` / `wire_size()`
            if (
                isinstance(callee.target, IdentExpr)
                and self._lookup(callee.target.name) is None
                and callee.target.name in self.wire_structs
                and callee.field in ("validate_wire", "encode_wire", "wire_size")
            ):
                sinfo = self.structs[callee.target.name]
                self._check_visibility(
                    sinfo.ast_node.span.file, sinfo.is_pub, "struct", sinfo.name, callee.span
                )
                if callee.field == "wire_size":
                    if len(expr.args) != 0:
                        raise ZcError.single(
                            code="E2001",
                            message=f"`{sinfo.name}.wire_size` expects 0 arguments, found {len(expr.args)}",
                            span=expr.span,
                        )
                    self.call_targets[id(expr)] = CallTargetInfo(
                        kind="wire_size", name=sinfo.name
                    )
                    return self._record_expr(expr, U64_TY)
                if callee.field == "validate_wire":
                    if len(expr.args) != 1:
                        raise ZcError.single(
                            code="E2001",
                            message=f"`{sinfo.name}.validate_wire` expects 1 byte-slice argument (`const u8[]`), found {len(expr.args)}",
                            span=expr.span,
                        )
                    self._with_extern_arg(
                        False,
                        lambda: self._check_expr(expr.args[0], SliceTy(U8_TY, is_mut=False)),
                    )
                    self.call_targets[id(expr)] = CallTargetInfo(
                        kind="wire_validate", name=sinfo.name
                    )
                    return self._record_expr(expr, ResultTy(StructTy(sinfo.name), I32_TY))
                # encode_wire(val, mut buf)
                if len(expr.args) != 2:
                    raise ZcError.single(
                        code="E2001",
                        message=f"`{sinfo.name}.encode_wire` expects 2 arguments (`{sinfo.name}`, `u8[]`), found {len(expr.args)}",
                        span=expr.span,
                    )
                self._with_extern_arg(False, lambda: self._check_expr(expr.args[0], StructTy(sinfo.name)))
                self._with_extern_arg(
                    False,
                    lambda: self._check_expr(expr.args[1], SliceTy(U8_TY, is_mut=True)),
                )
                self.call_targets[id(expr)] = CallTargetInfo(
                    kind="wire_encode", name=sinfo.name
                )
                return self._record_expr(expr, ResultTy(U64_TY, I32_TY))

            recv_ty = self._with_extern_arg(False, lambda: self._synth_expr(callee.target))
            if is_error_type(recv_ty):
                return self._record_expr(expr, ERROR_TY)
            if isinstance(recv_ty, TableRefTy):
                return self._check_table_method_call(expr, callee, recv_ty)
            if isinstance(recv_ty, RowViewTy):
                if callee.field == "handle":
                    if len(expr.args) != 0:
                        raise ZcError.single(
                            code="E2001",
                            message=f"`{recv_ty.pretty()}.handle()` expects 0 arguments, found {len(expr.args)}",
                            span=expr.span,
                        )
                    self.call_targets[id(expr)] = CallTargetInfo(
                        kind="row_method",
                        name="handle",
                        enum_name=recv_ty.table_name,
                    )
                    return self._record_expr(expr, RowHandleTy(recv_ty.table_name))
                raise ZcError.single(
                    code="E2001",
                    message=f"row view `{recv_ty.pretty()}` has no method `{callee.field}`",
                    span=callee.span,
                    hint="use `.handle()` to obtain the row's generational handle or access columns directly",
                )
            if isinstance(recv_ty, ViewRefTy):
                return self._check_view_method_call(expr, callee, recv_ty)
            if isinstance(recv_ty, FlagsTy):
                if callee.field in ("has", "any"):
                    if len(expr.args) != 1:
                        raise ZcError.single(
                            code="E2001",
                            message=f"`.{callee.field}()` expects 1 `{recv_ty.name}` argument, found {len(expr.args)}",
                            span=expr.span,
                            kind="arity_mismatch",
                            facts={
                                "callee": f"{recv_ty.name}.{callee.field}",
                                "callee_sig": f"fn {callee.field}(self: {recv_ty.name}, mask: {recv_ty.name}) -> bool",
                                "expected_arity": 1,
                                "found_arity": len(expr.args),
                            },
                        )
                    self._with_extern_arg(False, lambda: self._check_expr(expr.args[0], recv_ty))
                    self.call_targets[id(expr)] = CallTargetInfo(
                        kind="flags_method", name=callee.field, enum_name=recv_ty.name
                    )
                    return self._record_expr(expr, BOOL_TY)
                if callee.field == "bits":
                    if len(expr.args) != 0:
                        raise ZcError.single(
                            code="E2001",
                            message=f"`.bits()` expects 0 arguments, found {len(expr.args)}",
                            span=expr.span,
                            kind="arity_mismatch",
                            facts={
                                "callee": f"{recv_ty.name}.bits",
                                "callee_sig": f"fn bits(self: {recv_ty.name}) -> {recv_ty.underlying.name}",
                                "expected_arity": 0,
                                "found_arity": len(expr.args),
                            },
                        )
                    self.call_targets[id(expr)] = CallTargetInfo(
                        kind="flags_method", name="bits", enum_name=recv_ty.name
                    )
                    return self._record_expr(expr, recv_ty.underlying)
                raise ZcError.single(
                    code="E2001",
                    message=f"flags type `{recv_ty.name}` has no method `{callee.field}`",
                    span=callee.span,
                    hint="available flags methods: `.has(flag)`, `.any(mask)`, `.bits()`",
                    kind="unknown_method",
                    facts={
                        "receiver_type": recv_ty.name,
                        "method": callee.field,
                        "available_methods": ["has", "any", "bits"],
                    },
                )
            if (
                (callee.field in ("len", "cap") and isinstance(recv_ty, (FixedArrayTy, VarArrayTy)))
                or (callee.field == "len" and isinstance(recv_ty, SliceTy))
            ):
                if len(expr.args) != 0:
                    raise ZcError.single(
                        code="E2001",
                        message=f"`.{callee.field}()` expects 0 arguments, found {len(expr.args)}",
                        span=expr.span,
                    )
                self.call_targets[id(expr)] = CallTargetInfo(
                    kind="method", name=callee.field
                )
                return self._record_expr(expr, I64_TY)
            if callee.field == "swizzle" and isinstance(recv_ty, PrimTy) and recv_ty.name in _SIMD_VEC_LANES:
                lanes, _, _ = _SIMD_VEC_LANES[recv_ty.name]
                if len(expr.args) != lanes:
                    raise ZcError.single(
                        code="E2001",
                        message=f"`.swizzle(...)` on `{recv_ty.name}` expects {lanes} compile-time lane indices, found {len(expr.args)}",
                        span=expr.span,
                    )
                for arg in expr.args:
                    iv = self._eval_const_int_expr(arg)
                    if iv is None or not (0 <= iv < lanes):
                        raise ZcError.single(
                            code="E2001",
                            message=f"swizzle lane index must be a compile-time integer in `0..{lanes}`",
                            span=arg.span,
                        )
                self.call_targets[id(expr)] = CallTargetInfo(kind="method", name="swizzle")
                return self._record_expr(expr, recv_ty)
            if callee.field == "swizzle_xor" and is_int_type(recv_ty):
                if len(expr.args) != 3:
                    raise ZcError.single(
                        code="E2001",
                        message=f"`.swizzle_xor(B, M, S)` expects 3 compile-time integers, found {len(expr.args)}",
                        span=expr.span,
                    )
                b_val = self._eval_const_int_expr(expr.args[0])
                m_val = self._eval_const_int_expr(expr.args[1])
                s_val = self._eval_const_int_expr(expr.args[2])
                if b_val is None or not (0 <= b_val <= 31) or m_val is None or m_val < 0 or s_val is None or s_val < 0:
                    raise ZcError.single(
                        code="E2001",
                        message="`swizzle_xor(B, M, S)` requires compile-time integers with `0 <= B <= 31`, `M >= 0`, `S >= 0`",
                        span=expr.span,
                    )
                self.call_targets[id(expr)] = CallTargetInfo(kind="method", name="swizzle_xor")
                return self._record_expr(expr, recv_ty)
            if callee.field in _EXPLICIT_CAST_BUILTINS and is_int_type(recv_ty):
                mode, dst_ty, _, _, _, _ = _EXPLICIT_CAST_BUILTINS[callee.field]
                if len(expr.args) != 0:
                    raise ZcError.single(
                        code="E2001",
                        message=f"`.{callee.field}()` expects 0 arguments, found {len(expr.args)}",
                        span=expr.span,
                    )
                self.call_targets[id(expr)] = CallTargetInfo(kind="method", name=callee.field)
                return self._record_expr(expr, OptionTy(dst_ty) if mode == "try" else dst_ty)
            # Fall through if struct field is callable (e.g. FnTy)
            if isinstance(recv_ty, StructTy):
                sinfo = self.structs[recv_ty.name]
                if callee.field in sinfo.field_map:
                    fty = sinfo.field_map[callee.field].ty
                    if isinstance(fty, FnTy):
                        self._record_expr(callee, fty)
                        self._check_fn_call_args(
                            callee.field, fty, expr.args, expr.span, is_extern=False
                        )
                        self._check_callable_mut_slice_exclusivity(callee.field, fty, expr.args)
                        self.call_targets[id(expr)] = CallTargetInfo(
                            kind="closure", name=callee.field
                        )
                        return self._record_expr(expr, fty.return_type)
            raise ZcError.single(
                code="E2001",
                message=f"type `{recv_ty.pretty()}` has no method `{callee.field}`",
                span=callee.span,
                kind="unknown_method",
                facts={"receiver_type": recv_ty.pretty(), "method": callee.field},
            )

        # 2. IdentExpr: check local variable first (shadowing), then built-ins, externs, fns, ctors
        if isinstance(callee, IdentExpr):
            b = self._lookup(callee.name)
            if b is not None:
                self._used_vars.add(b.var_id)
                if b.var_id not in self._assigned:
                    self._report_uninit_var(b, callee.span)
                    return self._record_expr(expr, ERROR_TY)
                if is_error_type(b.ty):
                    return self._record_expr(expr, ERROR_TY)
                if isinstance(b.ty, PtrTy) and isinstance(b.ty.elem, FnTy):
                    self._record_expr(callee, b.ty)
                    return self._check_c_fn_ptr_call(expr, callee.name, b.ty.elem)
                if not isinstance(b.ty, FnTy):
                    raise ZcError.single(
                        code="E2001",
                        message=f"`{callee.name}` has type `{b.ty.pretty()}` and is not callable",
                        span=callee.span,
                    )
                self._record_expr(callee, b.ty)
                self._check_fn_call_args(
                    callee.name, b.ty, expr.args, expr.span, is_extern=False, def_span=b.span
                )
                self._check_callable_mut_slice_exclusivity(callee.name, b.ty, expr.args)
                self.call_targets[id(expr)] = CallTargetInfo(kind="local", name=callee.name)
                return self._record_expr(expr, b.ty.return_type)

            name = callee.name
            if name == "zeroed":
                if expr.args:
                    raise ZcError.single(
                        code="E2001",
                        message=f"`zeroed[T]()` expects 0 arguments, found {len(expr.args)}",
                        span=expr.span,
                    )
                if len(expr.turbofish_args) != 1 or not isinstance(expr.turbofish_args[0], TypeExpr):
                    raise ZcError.single(
                        code="E2001",
                        message="`zeroed[T]()` requires exactly one type argument `T`",
                        span=expr.span,
                    )
                zty = self._resolve_te(expr.turbofish_args[0], allow_void=False)
                if not self._is_zeroable_type(zty):
                    raise ZcError.single(
                        code="E2001",
                        message=f"`zeroed[{zty.pretty()}]()` is only supported for plain value structs, fixed arrays, and scalar primitives",
                        span=expr.span,
                    )
                self.call_targets[id(expr)] = CallTargetInfo(kind="builtin", name="zeroed")
                return self._record_expr(expr, zty)

            if name == "as_ptr":
                if not was_extern and self._raw_depth <= 0:
                    raise ZcError.single(
                        code="E2006",
                        message="`as_ptr(...)` may only be used directly as an argument to an `extern \"C\"` call or inside a `raw { ... }` block",
                        span=expr.span,
                        hint="wrap raw pointer usage in `raw { ... }` or pass directly to an `extern \"C\"` call",
                    )
                if len(expr.args) != 1:
                    raise ZcError.single(
                        code="E2001",
                        message=f"`as_ptr` expects 1 argument, found {len(expr.args)}",
                        span=expr.span,
                    )
                arg_expr = expr.args[0]
                if isinstance(arg_expr, FieldExpr) and self._raw_depth > 0:
                    base_ty = self._with_extern_arg(False, lambda: self._synth_expr(arg_expr.target))
                    if isinstance(base_ty, PtrTy) and isinstance(base_ty.elem, StructTy):
                        return self._check_field_ptr(expr, arg_expr, base_ty)
                arg_ty = self._with_extern_arg(False, lambda: self._synth_expr(arg_expr))
                if is_error_type(arg_ty):
                    return self._record_expr(expr, ERROR_TY)
                if isinstance(arg_ty, (VarArrayTy, FixedArrayTy, SliceTy)):
                    if (
                        isinstance(arg_ty, FixedArrayTy)
                        and isinstance(arg_ty.elem, StructTy)
                        and arg_ty.elem.name in self.structs
                        and self.structs[arg_ty.elem.name].layout == "soa"
                    ):
                        raise ZcError.single(
                            code="E2006",
                            message=f"cannot take AoS `as_ptr` of `soa struct` array `{arg_ty.pretty()}`",
                            span=arg_expr.span,
                        )
                    ptr_is_const = False
                    if not was_extern:
                        if isinstance(arg_ty, SliceTy) and not arg_ty.is_mut:
                            ptr_is_const = True
                        elif isinstance(arg_expr, IdentExpr):
                            ab = self._lookup(arg_expr.name)
                            if ab is not None and (not ab.is_mut) and ab.mult != Mult.ONE:
                                ptr_is_const = True
                            elif ab is None and arg_expr.name in self.consts:
                                ptr_is_const = True
                    self.call_targets[id(expr)] = CallTargetInfo(kind="builtin", name="as_ptr")
                    return self._record_expr(expr, PtrTy(arg_ty.elem, is_const=ptr_is_const))
                if isinstance(arg_ty, (StructTy, PrimTy, PtrTy)) and is_lvalue(arg_expr):
                    root: Expr = arg_expr
                    while isinstance(root, (FieldExpr, IndexExpr)):
                        root = root.target
                    ptr_is_const = False
                    if isinstance(root, IdentExpr):
                        ab = self._lookup(root.name)
                        if ab is None and root.name in self.consts:
                            ptr_is_const = True
                        elif ab is not None and (not ab.is_mut) and ab.mult != Mult.ONE:
                            ptr_is_const = True
                    self.call_targets[id(expr)] = CallTargetInfo(kind="builtin", name="as_ptr")
                    return self._record_expr(expr, PtrTy(arg_ty, is_const=ptr_is_const))
                raise ZcError.single(
                    code="E2006",
                    message=f"`as_ptr` expects `VarArray<T>`, `[T; N]`, `Slice<T>`, `MutSlice<T>`, or a stack struct/scalar lvalue, found `{arg_ty.pretty()}`",
                    span=arg_expr.span,
                )

            if name in ("as_bytes_ptr", "as_mut_bytes_ptr"):
                if not was_extern and self._raw_depth <= 0:
                    raise ZcError.single(
                        code="E2006",
                        message=f"`{name}(...)` may only be used directly as an argument to an `extern \"C\"` call or inside a `raw {{ ... }}` block",
                        span=expr.span,
                        hint=f"wrap raw pointer usage in `raw {{ ... }}` or pass directly to an `extern \"C\"` call",
                    )
                if len(expr.args) != 1:
                    raise ZcError.single(
                        code="E2001",
                        message=f"`{name}` expects 1 argument, found {len(expr.args)}",
                        span=expr.span,
                    )
                arg_ty = self._with_extern_arg(False, lambda: self._synth_expr(expr.args[0]))
                if not isinstance(arg_ty, (VarArrayTy, FixedArrayTy, SliceTy)) or arg_ty.elem != U8_TY:
                    raise ZcError.single(
                        code="E2006",
                        message=f"`{name}` expects `[u8; N]`, `VarArray<u8>`, `Slice<u8>`, or `MutSlice<u8>`, found `{arg_ty.pretty()}`",
                        span=expr.args[0].span,
                    )
                if name == "as_mut_bytes_ptr":
                    self._check_buf_mut_target(expr.args[0], arg_ty, name, err_code="E2006")
                self.call_targets[id(expr)] = CallTargetInfo(kind="builtin", name=name)
                return self._record_expr(expr, PtrTy(U8_TY))

            if name in ("slice", "mut_slice"):
                if len(expr.args) != 3:
                    raise ZcError.single(
                        code="E2001",
                        message=f"`{name}` expects 3 arguments (buf, off, len), found {len(expr.args)}",
                        span=expr.span,
                    )
                buf_ty = self._with_extern_arg(False, lambda: self._synth_expr(expr.args[0]))
                if is_error_type(buf_ty):
                    return self._record_expr(expr, ERROR_TY)
                if not isinstance(buf_ty, (FixedArrayTy, VarArrayTy, SliceTy)):
                    raise ZcError.single(
                        code="E2001",
                        message=f"`{name}` expects `[T; N]`, `VarArray<T>`, `Slice<T>`, or `MutSlice<T>`, found `{buf_ty.pretty()}`",
                        span=expr.args[0].span,
                    )
                if (
                    isinstance(buf_ty, FixedArrayTy)
                    and isinstance(buf_ty.elem, StructTy)
                    and buf_ty.elem.name in self.structs
                    and self.structs[buf_ty.elem.name].layout == "soa"
                ):
                    raise ZcError.single(
                        code="E2006",
                        message=f"cannot take contiguous AoS `{name}` of `soa struct` array `{buf_ty.pretty()}`",
                        span=expr.args[0].span,
                    )
                if name == "mut_slice":
                    self._check_buf_mut_target(expr.args[0], buf_ty, name)
                off_ty = self._with_extern_arg(False, lambda: self._synth_expr(expr.args[1]))
                if not is_int_type(off_ty):
                    raise ZcError.single(
                        code="E2001",
                        message=f"`{name}` offset must be integer, found `{off_ty.pretty()}`",
                        span=expr.args[1].span,
                    )
                len_ty = self._with_extern_arg(False, lambda: self._synth_expr(expr.args[2]))
                if not is_int_type(len_ty):
                    raise ZcError.single(
                        code="E2001",
                        message=f"`{name}` length must be integer, found `{len_ty.pretty()}`",
                        span=expr.args[2].span,
                    )
                self.call_targets[id(expr)] = CallTargetInfo(kind="builtin", name=name)
                return self._record_expr(expr, SliceTy(buf_ty.elem, is_mut=(name == "mut_slice")))

            if name in _SIMD_LOAD_BUILTINS:
                exp_elem, ret_vec = _SIMD_LOAD_BUILTINS[name]
                if len(expr.args) != 2:
                    raise ZcError.single(
                        code="E2001",
                        message=f"`{name}` expects 2 arguments (arr, off), found {len(expr.args)}",
                        span=expr.span,
                    )
                arr_ty = self._with_extern_arg(False, lambda: self._synth_expr(expr.args[0]))
                if not isinstance(arr_ty, (FixedArrayTy, VarArrayTy, SliceTy)) or arr_ty.elem != exp_elem:
                    raise ZcError.single(
                        code="E2001",
                        message=f"`{name}` expects `[{exp_elem.pretty()}; N]`, `VarArray<{exp_elem.pretty()}>`, `Slice<{exp_elem.pretty()}>`, or `MutSlice<{exp_elem.pretty()}>`, found `{arr_ty.pretty()}`",
                        span=expr.args[0].span,
                    )
                off_ty = self._with_extern_arg(False, lambda: self._synth_expr(expr.args[1]))
                if not is_int_type(off_ty):
                    raise ZcError.single(
                        code="E2001",
                        message=f"`{name}` offset must be integer, found `{off_ty.pretty()}`",
                        span=expr.args[1].span,
                    )
                self.call_targets[id(expr)] = CallTargetInfo(kind="builtin", name=name)
                return self._record_expr(expr, ret_vec)

            if name in _SIMD_STORE_BUILTINS:
                exp_elem, exp_vec = _SIMD_STORE_BUILTINS[name]
                if len(expr.args) != 3:
                    raise ZcError.single(
                        code="E2001",
                        message=f"`{name}` expects 3 arguments (arr, off, vec), found {len(expr.args)}",
                        span=expr.span,
                    )
                arr_ty = self._with_extern_arg(False, lambda: self._synth_expr(expr.args[0]))
                if not isinstance(arr_ty, (FixedArrayTy, VarArrayTy, SliceTy)) or arr_ty.elem != exp_elem:
                    raise ZcError.single(
                        code="E2001",
                        message=f"`{name}` expects `[{exp_elem.pretty()}; N]`, `VarArray<{exp_elem.pretty()}>`, or `MutSlice<{exp_elem.pretty()}>`, found `{arr_ty.pretty()}`",
                        span=expr.args[0].span,
                    )
                self._check_buf_mut_target(expr.args[0], arr_ty, name)
                off_ty = self._with_extern_arg(False, lambda: self._synth_expr(expr.args[1]))
                if not is_int_type(off_ty):
                    raise ZcError.single(
                        code="E2001",
                        message=f"`{name}` offset must be integer, found `{off_ty.pretty()}`",
                        span=expr.args[1].span,
                    )
                self._with_extern_arg(False, lambda: self._check_expr(expr.args[2], exp_vec))
                self.call_targets[id(expr)] = CallTargetInfo(kind="builtin", name=name)
                return self._record_expr(expr, UNIT_TY)

            if name in _SIMD_PURE_BUILTINS:
                p_tys, r_ty = _SIMD_PURE_BUILTINS[name]
                if len(expr.args) != len(p_tys):
                    raise ZcError.single(
                        code="E2001",
                        message=f"`{name}` expects {len(p_tys)} argument(s), found {len(expr.args)}",
                        span=expr.span,
                    )
                for a, pt in zip(expr.args, p_tys):
                    self._with_extern_arg(False, lambda arg=a, t=pt: self._check_expr(arg, t))
                self.call_targets[id(expr)] = CallTargetInfo(kind="builtin", name=name)
                return self._record_expr(expr, r_ty)

            if name == "swizzle":
                if not expr.args:
                    raise ZcError.single(
                        code="E2001",
                        message="`swizzle(v, i0, i1, ...)` requires a SIMD vector first argument",
                        span=expr.span,
                    )
                vty = self._with_extern_arg(False, lambda: self._synth_expr(expr.args[0]))
                if not (isinstance(vty, PrimTy) and vty.name in _SIMD_VEC_LANES):
                    raise ZcError.single(
                        code="E2001",
                        message=f"`swizzle` requires a SIMD vector (`u8x16`, `i32x4`, `u32x4`, `f32x4`, `u8x32`, `i32x8`, `u32x8`, `f32x8`), found `{vty.pretty()}`",
                        span=expr.args[0].span,
                    )
                lanes, _, _ = _SIMD_VEC_LANES[vty.name]
                if len(expr.args) != 1 + lanes:
                    raise ZcError.single(
                        code="E2001",
                        message=f"`swizzle` on `{vty.name}` expects {lanes} compile-time lane indices, found {len(expr.args) - 1}",
                        span=expr.span,
                    )
                for arg in expr.args[1:]:
                    iv = self._eval_const_int_expr(arg)
                    if iv is None or not (0 <= iv < lanes):
                        raise ZcError.single(
                            code="E2001",
                            message=f"swizzle lane index must be a compile-time integer in `0..{lanes}`",
                            span=arg.span,
                        )
                self.call_targets[id(expr)] = CallTargetInfo(kind="builtin", name="swizzle")
                return self._record_expr(expr, vty)

            if name == "swizzle_xor":
                if len(expr.args) != 4:
                    raise ZcError.single(
                        code="E2001",
                        message=f"`swizzle_xor(idx, B, M, S)` expects 4 arguments, found {len(expr.args)}",
                        span=expr.span,
                    )
                ity = self._with_extern_arg(False, lambda: self._synth_expr(expr.args[0]))
                if not is_int_type(ity):
                    raise ZcError.single(
                        code="E2001",
                        message=f"`swizzle_xor` requires an integer index as first argument, found `{ity.pretty()}`",
                        span=expr.args[0].span,
                    )
                b_val = self._eval_const_int_expr(expr.args[1])
                m_val = self._eval_const_int_expr(expr.args[2])
                s_val = self._eval_const_int_expr(expr.args[3])
                if b_val is None or not (0 <= b_val <= 31) or m_val is None or m_val < 0 or s_val is None or s_val < 0:
                    raise ZcError.single(
                        code="E2001",
                        message="`swizzle_xor(idx, B, M, S)` requires compile-time integers with `0 <= B <= 31`, `M >= 0`, `S >= 0`",
                        span=expr.span,
                    )
                self.call_targets[id(expr)] = CallTargetInfo(kind="builtin", name="swizzle_xor")
                return self._record_expr(expr, ity)

            if name in _EXPLICIT_CAST_BUILTINS:
                mode, dst_ty, _, _, _, _ = _EXPLICIT_CAST_BUILTINS[name]
                if len(expr.args) != 1:
                    raise ZcError.single(
                        code="E2001",
                        message=f"`{name}(x)` expects 1 integer argument, found {len(expr.args)}",
                        span=expr.span,
                    )
                aty = self._with_extern_arg(False, lambda: self._synth_expr(expr.args[0]))
                if not is_int_type(aty):
                    raise ZcError.single(
                        code="E2001",
                        message=f"`{name}` expects an integer argument, found `{aty.pretty()}`",
                        span=expr.args[0].span,
                    )
                self.call_targets[id(expr)] = CallTargetInfo(kind="builtin", name=name)
                return self._record_expr(expr, OptionTy(dst_ty) if mode == "try" else dst_ty)

            if name in ("magic_div_u32_buf", "magic_mod_u32_buf"):
                if len(expr.args) != 3:
                    raise ZcError.single(
                        code="E2001",
                        message=f"`{name}` expects 3 arguments (dst, src, d), found {len(expr.args)}",
                        span=expr.span,
                    )
                dst_ty = self._with_extern_arg(False, lambda: self._synth_expr(expr.args[0]))
                if not isinstance(dst_ty, (FixedArrayTy, VarArrayTy, SliceTy)) or dst_ty.elem != U32_TY:
                    raise ZcError.single(
                        code="E2001",
                        message=f"`{name}` dst must be `[u32; N]`, `VarArray<u32>`, or `MutSlice<u32>`, found `{dst_ty.pretty()}`",
                        span=expr.args[0].span,
                    )
                self._check_buf_mut_target(expr.args[0], dst_ty, name)
                src_ty = self._with_extern_arg(False, lambda: self._synth_expr(expr.args[1]))
                if not isinstance(src_ty, (FixedArrayTy, VarArrayTy, SliceTy)) or src_ty.elem != U32_TY:
                    raise ZcError.single(
                        code="E2001",
                        message=f"`{name}` src must be `[u32; N]`, `VarArray<u32>`, `Slice<u32>`, or `MutSlice<u32>`, found `{src_ty.pretty()}`",
                        span=expr.args[1].span,
                    )
                self._with_extern_arg(False, lambda: self._check_expr(expr.args[2], U32_TY))
                self.call_targets[id(expr)] = CallTargetInfo(kind="builtin", name=name)
                return self._record_expr(expr, UNIT_TY)

            if name in _WIRE_READ_BUILTINS:
                r_ty = _WIRE_READ_BUILTINS[name]
                if len(expr.args) != 2:
                    raise ZcError.single(
                        code="E2001",
                        message=f"`{name}` expects 2 arguments (buf, off), found {len(expr.args)}",
                        span=expr.span,
                    )
                arr_ty = self._with_extern_arg(False, lambda: self._synth_expr(expr.args[0]))
                if not isinstance(arr_ty, (FixedArrayTy, VarArrayTy, SliceTy)) or arr_ty.elem != U8_TY:
                    raise ZcError.single(
                        code="E2001",
                        message=f"`{name}` expects `[u8; N]`, `VarArray<u8>`, `Slice<u8>`, or `MutSlice<u8>`, found `{arr_ty.pretty()}`",
                        span=expr.args[0].span,
                    )
                off_ty = self._with_extern_arg(False, lambda: self._synth_expr(expr.args[1]))
                if not is_int_type(off_ty):
                    raise ZcError.single(
                        code="E2001",
                        message=f"`{name}` offset must be integer, found `{off_ty.pretty()}`",
                        span=expr.args[1].span,
                    )
                self.call_targets[id(expr)] = CallTargetInfo(kind="builtin", name=name)
                return self._record_expr(expr, r_ty)

            if name in _WIRE_WRITE_BUILTINS:
                v_ty = _WIRE_WRITE_BUILTINS[name]
                if len(expr.args) != 3:
                    raise ZcError.single(
                        code="E2001",
                        message=f"`{name}` expects 3 arguments (buf, off, val), found {len(expr.args)}",
                        span=expr.span,
                    )
                arr_ty = self._with_extern_arg(False, lambda: self._synth_expr(expr.args[0]))
                if not isinstance(arr_ty, (FixedArrayTy, VarArrayTy, SliceTy)) or arr_ty.elem != U8_TY:
                    raise ZcError.single(
                        code="E2001",
                        message=f"`{name}` expects `[u8; N]`, `VarArray<u8>`, or `MutSlice<u8>`, found `{arr_ty.pretty()}`",
                        span=expr.args[0].span,
                    )
                self._check_buf_mut_target(expr.args[0], arr_ty, name)
                off_ty = self._with_extern_arg(False, lambda: self._synth_expr(expr.args[1]))
                if not is_int_type(off_ty):
                    raise ZcError.single(
                        code="E2001",
                        message=f"`{name}` offset must be integer, found `{off_ty.pretty()}`",
                        span=expr.args[1].span,
                    )
                self._with_extern_arg(False, lambda: self._check_expr(expr.args[2], v_ty))
                self.call_targets[id(expr)] = CallTargetInfo(kind="builtin", name=name)
                return self._record_expr(expr, UNIT_TY)

            if name in ("mmu_arena_init", "mmu_arena_close", "mmu_trap"):
                if len(expr.args) != 0:
                    raise ZcError.single(
                        code="E2001",
                        message=f"`{name}` expects 0 arguments, found {len(expr.args)}",
                        span=expr.span,
                    )
                self.call_targets[id(expr)] = CallTargetInfo(kind="builtin", name=name)
                return self._record_expr(expr, UNIT_TY)

            if name in ("mmu_arena_init_sized", "mmu_arena_grow_heap"):
                if len(expr.args) != 2:
                    raise ZcError.single(
                        code="E2001",
                        message=f"`{name}` expects 2 arguments (u32, u32), found {len(expr.args)}",
                        span=expr.span,
                    )
                self._with_extern_arg(False, lambda: self._check_expr(expr.args[0], U32_TY))
                self._with_extern_arg(False, lambda: self._check_expr(expr.args[1], U32_TY))
                self.call_targets[id(expr)] = CallTargetInfo(kind="builtin", name=name)
                ret_ty = UNIT_TY if name == "mmu_arena_init_sized" else U32_TY
                return self._record_expr(expr, ret_ty)

            if name in ("mmu_memcpy", "mmu_memmove", "mmu_bytecopy"):
                if len(expr.args) != 3:
                    raise ZcError.single(
                        code="E2001",
                        message=f"`{name}` expects 3 arguments (dst: u32, src: u32, n: u64), found {len(expr.args)}",
                        span=expr.span,
                    )
                self._with_extern_arg(False, lambda: self._check_expr(expr.args[0], U32_TY))
                self._with_extern_arg(False, lambda: self._check_expr(expr.args[1], U32_TY))
                self._with_extern_arg(False, lambda: self._check_expr(expr.args[2], U64_TY))
                self.call_targets[id(expr)] = CallTargetInfo(kind="builtin", name=name)
                return self._record_expr(expr, UNIT_TY)

            if name == "mmu_memset":
                if len(expr.args) != 3:
                    raise ZcError.single(
                        code="E2001",
                        message=f"`{name}` expects 3 arguments (dst: u32, val: u8, n: u64), found {len(expr.args)}",
                        span=expr.span,
                    )
                self._with_extern_arg(False, lambda: self._check_expr(expr.args[0], U32_TY))
                self._with_extern_arg(False, lambda: self._check_expr(expr.args[1], U8_TY))
                self._with_extern_arg(False, lambda: self._check_expr(expr.args[2], U64_TY))
                self.call_targets[id(expr)] = CallTargetInfo(kind="builtin", name=name)
                return self._record_expr(expr, UNIT_TY)

            if name == "mmu_memcmp":
                if len(expr.args) != 3:
                    raise ZcError.single(
                        code="E2001",
                        message=f"`{name}` expects 3 arguments (a: u32, b: u32, n: u64), found {len(expr.args)}",
                        span=expr.span,
                    )
                self._with_extern_arg(False, lambda: self._check_expr(expr.args[0], U32_TY))
                self._with_extern_arg(False, lambda: self._check_expr(expr.args[1], U32_TY))
                self._with_extern_arg(False, lambda: self._check_expr(expr.args[2], U64_TY))
                self.call_targets[id(expr)] = CallTargetInfo(kind="builtin", name=name)
                return self._record_expr(expr, I32_TY)

            if name == "mmu_meta_ld_u32":
                if len(expr.args) != 1:
                    raise ZcError.single(
                        code="E2001",
                        message=f"`{name}` expects 1 argument (off: u32), found {len(expr.args)}",
                        span=expr.span,
                    )
                self._with_extern_arg(False, lambda: self._check_expr(expr.args[0], U32_TY))
                self.call_targets[id(expr)] = CallTargetInfo(kind="builtin", name=name)
                return self._record_expr(expr, U32_TY)

            if name == "mmu_meta_st_u32":
                if len(expr.args) != 2:
                    raise ZcError.single(
                        code="E2001",
                        message=f"`{name}` expects 2 arguments (off: u32, val: u32), found {len(expr.args)}",
                        span=expr.span,
                    )
                self._with_extern_arg(False, lambda: self._check_expr(expr.args[0], U32_TY))
                self._with_extern_arg(False, lambda: self._check_expr(expr.args[1], U32_TY))
                self.call_targets[id(expr)] = CallTargetInfo(kind="builtin", name=name)
                return self._record_expr(expr, UNIT_TY)

            if name == "mmu_meta_ld_u64":
                if len(expr.args) != 1:
                    raise ZcError.single(
                        code="E2001",
                        message=f"`{name}` expects 1 argument (off: u32), found {len(expr.args)}",
                        span=expr.span,
                    )
                self._with_extern_arg(False, lambda: self._check_expr(expr.args[0], U32_TY))
                self.call_targets[id(expr)] = CallTargetInfo(kind="builtin", name=name)
                return self._record_expr(expr, U64_TY)

            if name == "mmu_meta_st_u64":
                if len(expr.args) != 2:
                    raise ZcError.single(
                        code="E2001",
                        message=f"`{name}` expects 2 arguments (off: u32, val: u64), found {len(expr.args)}",
                        span=expr.span,
                    )
                self._with_extern_arg(False, lambda: self._check_expr(expr.args[0], U32_TY))
                self._with_extern_arg(False, lambda: self._check_expr(expr.args[1], U64_TY))
                self.call_targets[id(expr)] = CallTargetInfo(kind="builtin", name=name)
                return self._record_expr(expr, UNIT_TY)

            if name == "mmu_check_zero":
                if len(expr.args) != 2:
                    raise ZcError.single(
                        code="E2001",
                        message=f"`{name}` expects 2 arguments (off: u32, n: u64), found {len(expr.args)}",
                        span=expr.span,
                    )
                self._with_extern_arg(False, lambda: self._check_expr(expr.args[0], U32_TY))
                self._with_extern_arg(False, lambda: self._check_expr(expr.args[1], U64_TY))
                self.call_targets[id(expr)] = CallTargetInfo(kind="builtin", name=name)
                return self._record_expr(expr, U32_TY)

            if name == "mmu_match_u8":
                if len(expr.args) != 3:
                    raise ZcError.single(
                        code="E2001",
                        message=f"`{name}` expects 3 arguments (a: u32, b: u32, lim: u32), found {len(expr.args)}",
                        span=expr.span,
                    )
                for _i in range(3):
                    self._with_extern_arg(False, lambda i=_i: self._check_expr(expr.args[i], U32_TY))
                self.call_targets[id(expr)] = CallTargetInfo(kind="builtin", name=name)
                return self._record_expr(expr, U32_TY)

            if name == "mmu_chacha20_xor":
                if len(expr.args) != 6:
                    raise ZcError.single(
                        code="E2001",
                        message=f"`{name}` expects 6 arguments (key: u32, ctr: u32, nonce: u32, in: u32, out: u32, len: u64), found {len(expr.args)}",
                        span=expr.span,
                    )
                for _i in range(5):
                    self._with_extern_arg(False, lambda i=_i: self._check_expr(expr.args[i], U32_TY))
                self._with_extern_arg(False, lambda: self._check_expr(expr.args[5], U64_TY))
                self.call_targets[id(expr)] = CallTargetInfo(kind="builtin", name=name)
                return self._record_expr(expr, UNIT_TY)

            if name in ("f64_to_bits", "f64_from_bits"):
                if len(expr.args) != 1:
                    raise ZcError.single(
                        code="E2001",
                        message=f"`{name}` expects 1 argument, found {len(expr.args)}",
                        span=expr.span,
                    )
                in_ty = F64_TY if name == "f64_to_bits" else U64_TY
                out_ty = U64_TY if name == "f64_to_bits" else F64_TY
                self._with_extern_arg(False, lambda: self._check_expr(expr.args[0], in_ty))
                self.call_targets[id(expr)] = CallTargetInfo(kind="builtin", name=name)
                return self._record_expr(expr, out_ty)

            if name == "popcount_u64":
                if len(expr.args) != 1:
                    raise ZcError.single(
                        code="E2001",
                        message=f"`popcount_u64` expects 1 argument, found {len(expr.args)}",
                        span=expr.span,
                    )
                self._with_extern_arg(False, lambda: self._check_expr(expr.args[0], U64_TY))
                self.call_targets[id(expr)] = CallTargetInfo(kind="builtin", name=name)
                return self._record_expr(expr, U64_TY)

            if name in ("ctz_u64", "clz_u64"):
                if len(expr.args) != 1:
                    raise ZcError.single(
                        code="E2001",
                        message=f"`{name}` expects 1 argument, found {len(expr.args)}",
                        span=expr.span,
                    )
                self._with_extern_arg(False, lambda: self._check_expr(expr.args[0], U64_TY))
                self.call_targets[id(expr)] = CallTargetInfo(kind="builtin", name=name)
                return self._record_expr(expr, U32_TY)

            if name == "mulhi_u64":
                if len(expr.args) != 2:
                    raise ZcError.single(
                        code="E2001",
                        message=f"`mulhi_u64` expects 2 arguments, found {len(expr.args)}",
                        span=expr.span,
                    )
                self._with_extern_arg(False, lambda: self._check_expr(expr.args[0], U64_TY))
                self._with_extern_arg(False, lambda: self._check_expr(expr.args[1], U64_TY))
                self.call_targets[id(expr)] = CallTargetInfo(kind="builtin", name=name)
                return self._record_expr(expr, U64_TY)

            if name == "has_hw_crc32_ieee":
                if len(expr.args) != 0:
                    raise ZcError.single(
                        code="E2001",
                        message=f"`has_hw_crc32_ieee` expects 0 arguments, found {len(expr.args)}",
                        span=expr.span,
                    )
                self.call_targets[id(expr)] = CallTargetInfo(kind="builtin", name=name)
                return self._record_expr(expr, BOOL_TY)

            if name == "crc32_ieee_u64":
                if len(expr.args) != 2:
                    raise ZcError.single(
                        code="E2001",
                        message=f"`crc32_ieee_u64` expects 2 arguments (crc: u32, v: u64), found {len(expr.args)}",
                        span=expr.span,
                    )
                self._with_extern_arg(False, lambda: self._check_expr(expr.args[0], U32_TY))
                self._with_extern_arg(False, lambda: self._check_expr(expr.args[1], U64_TY))
                self.call_targets[id(expr)] = CallTargetInfo(kind="builtin", name=name)
                return self._record_expr(expr, U32_TY)

            if name == "crc32_ieee_u8":
                if len(expr.args) != 2:
                    raise ZcError.single(
                        code="E2001",
                        message=f"`crc32_ieee_u8` expects 2 arguments (crc: u32, b: u8), found {len(expr.args)}",
                        span=expr.span,
                    )
                self._with_extern_arg(False, lambda: self._check_expr(expr.args[0], U32_TY))
                self._with_extern_arg(False, lambda: self._check_expr(expr.args[1], U8_TY))
                self.call_targets[id(expr)] = CallTargetInfo(kind="builtin", name=name)
                return self._record_expr(expr, U32_TY)

            if name in _MMU_LD_BUILTINS:
                r_ty = _MMU_LD_BUILTINS[name]
                if len(expr.args) != 1:
                    raise ZcError.single(
                        code="E2001",
                        message=f"`{name}` expects 1 argument (off: u32), found {len(expr.args)}",
                        span=expr.span,
                    )
                self._with_extern_arg(False, lambda: self._check_expr(expr.args[0], U32_TY))
                self.call_targets[id(expr)] = CallTargetInfo(kind="builtin", name=name)
                return self._record_expr(expr, r_ty)

            if name in _MMU_ST_BUILTINS:
                v_ty = _MMU_ST_BUILTINS[name]
                if len(expr.args) != 2:
                    raise ZcError.single(
                        code="E2001",
                        message=f"`{name}` expects 2 arguments (off: u32, val), found {len(expr.args)}",
                        span=expr.span,
                    )
                self._with_extern_arg(False, lambda: self._check_expr(expr.args[0], U32_TY))
                self._with_extern_arg(False, lambda: self._check_expr(expr.args[1], v_ty))
                self.call_targets[id(expr)] = CallTargetInfo(kind="builtin", name=name)
                return self._record_expr(expr, UNIT_TY)

            if name == "Some":
                if len(expr.args) != 1:
                    raise ZcError.single(
                        code="E2001",
                        message=f"`Some` expects 1 argument, found {len(expr.args)}",
                        span=expr.span,
                    )
                if expr.turbofish_args:
                    if len(expr.turbofish_args) != 1 or not isinstance(expr.turbofish_args[0], TypeExpr):
                        raise ZcError.single(
                            code="E2001",
                            message="`Some::<T>` expects 1 type argument",
                            span=expr.span,
                        )
                    t = self._resolve_te(expr.turbofish_args[0], allow_void=False)
                    self._with_extern_arg(False, lambda: self._check_expr(expr.args[0], t))
                else:
                    t = self._with_extern_arg(False, lambda: self._synth_expr(expr.args[0]))
                self.call_targets[id(expr)] = CallTargetInfo(
                    kind="option_some", name="Some", enum_name="Option", tag=0
                )
                return self._record_expr(expr, OptionTy(t))

            if name in ("run_phases", "run_phases_at", "run_phases_within", "run_phases_at_within"):
                return self._check_run_phases_call(
                    expr, timed="_at" in name, budgeted=name.endswith("_within")
                )
            if name == "run_until_idle" and name not in self.fns:
                return self._check_run_until_idle_call(expr)

            if name == "drop":
                if len(expr.args) != 1:
                    raise ZcError.single(
                        code="E2001",
                        message=f"`drop` expects 1 argument, found {len(expr.args)}",
                        span=expr.span,
                    )
                self._with_extern_arg(False, lambda: self._synth_expr(expr.args[0]))
                self.call_targets[id(expr)] = CallTargetInfo(kind="builtin", name="drop")
                return self._record_expr(expr, UNIT_TY)

            if name in ("len", "cap"):
                if len(expr.args) != 1:
                    raise ZcError.single(
                        code="E2001",
                        message=f"`{name}` expects 1 argument, found {len(expr.args)}",
                        span=expr.span,
                    )
                arg_ty = self._with_extern_arg(False, lambda: self._synth_expr(expr.args[0]))
                if is_error_type(arg_ty):
                    return self._record_expr(expr, ERROR_TY)
                if (
                    (name == "len" and not isinstance(arg_ty, (VarArrayTy, FixedArrayTy, SliceTy)))
                    or (name == "cap" and not isinstance(arg_ty, (VarArrayTy, FixedArrayTy)))
                ):
                    exp_desc = "`VarArray<T>`, `[T; N]`, `Slice<T>`, or `MutSlice<T>`" if name == "len" else "`VarArray<T>` or `[T; N]`"
                    raise ZcError.single(
                        code="E2001",
                        message=f"`{name}` expects {exp_desc}, found `{arg_ty.pretty()}`",
                        span=expr.args[0].span,
                    )
                self.call_targets[id(expr)] = CallTargetInfo(kind="builtin", name=name)
                return self._record_expr(expr, I64_TY)

            if name == "push":
                if len(expr.args) != 2:
                    raise ZcError.single(
                        code="E2001",
                        message=f"`push` expects 2 arguments, found {len(expr.args)}",
                        span=expr.span,
                    )
                self._check_vararray_mut_target(expr.args[0], "push")
                arr_ty = self._with_extern_arg(False, lambda: self._synth_expr(expr.args[0]))
                if is_error_type(arr_ty):
                    return self._record_expr(expr, ERROR_TY)
                if not isinstance(arr_ty, VarArrayTy):
                    raise ZcError.single(
                        code="E2001",
                        message=f"`push` first argument must be `VarArray<T>`, found `{arr_ty.pretty()}`",
                        span=expr.args[0].span,
                    )
                self._with_extern_arg(False, lambda: self._check_expr(expr.args[1], arr_ty.elem))
                self.call_targets[id(expr)] = CallTargetInfo(kind="builtin", name="push")
                return self._record_expr(expr, UNIT_TY)

            if name == "pop":
                if len(expr.args) != 1:
                    raise ZcError.single(
                        code="E2001",
                        message=f"`pop` expects 1 argument, found {len(expr.args)}",
                        span=expr.span,
                    )
                self._check_vararray_mut_target(expr.args[0], "pop")
                arr_ty = self._with_extern_arg(False, lambda: self._synth_expr(expr.args[0]))
                if is_error_type(arr_ty):
                    return self._record_expr(expr, ERROR_TY)
                if not isinstance(arr_ty, VarArrayTy):
                    raise ZcError.single(
                        code="E2001",
                        message=f"`pop` argument must be `VarArray<T>`, found `{arr_ty.pretty()}`",
                        span=expr.args[0].span,
                    )
                self.call_targets[id(expr)] = CallTargetInfo(kind="builtin", name="pop")
                return self._record_expr(expr, arr_ty.elem)

            if name == "get":
                if len(expr.args) != 2:
                    raise ZcError.single(
                        code="E2001",
                        message=f"`get` expects 2 arguments, found {len(expr.args)}",
                        span=expr.span,
                    )
                arr_ty = self._with_extern_arg(False, lambda: self._synth_expr(expr.args[0]))
                if not isinstance(arr_ty, VarArrayTy):
                    raise ZcError.single(
                        code="E2001",
                        message=f"`get` first argument must be `VarArray<T>`, found `{arr_ty.pretty()}`",
                        span=expr.args[0].span,
                    )
                idx_ty = self._with_extern_arg(False, lambda: self._synth_expr(expr.args[1]))
                if not is_int_type(idx_ty):
                    raise ZcError.single(
                        code="E2001",
                        message=f"`get` index must be integer, found `{idx_ty.pretty()}`",
                        span=expr.args[1].span,
                    )
                self.call_targets[id(expr)] = CallTargetInfo(kind="builtin", name="get")
                return self._record_expr(expr, arr_ty.elem)

            if name == "set":
                if len(expr.args) != 3:
                    raise ZcError.single(
                        code="E2001",
                        message=f"`set` expects 3 arguments, found {len(expr.args)}",
                        span=expr.span,
                    )
                self._check_vararray_mut_target(expr.args[0], "set")
                arr_ty = self._with_extern_arg(False, lambda: self._synth_expr(expr.args[0]))
                if not isinstance(arr_ty, VarArrayTy):
                    raise ZcError.single(
                        code="E2001",
                        message=f"`set` first argument must be `VarArray<T>`, found `{arr_ty.pretty()}`",
                        span=expr.args[0].span,
                    )
                idx_ty = self._with_extern_arg(False, lambda: self._synth_expr(expr.args[1]))
                if not is_int_type(idx_ty):
                    raise ZcError.single(
                        code="E2001",
                        message=f"`set` index must be integer, found `{idx_ty.pretty()}`",
                        span=expr.args[1].span,
                    )
                self._with_extern_arg(False, lambda: self._check_expr(expr.args[2], arr_ty.elem))
                self.call_targets[id(expr)] = CallTargetInfo(kind="builtin", name="set")
                return self._record_expr(expr, UNIT_TY)

            if name in ("send", "try_send"):
                if len(expr.args) not in (2, 3):
                    raise ZcError.single(
                        code="E2001",
                        message=f"`{name}` expects 2 (SPSC) or 3 (MPSC) arguments, found {len(expr.args)}",
                        span=expr.span,
                    )
                ch_ty = self._with_extern_arg(False, lambda: self._synth_expr(expr.args[0]))
                if not isinstance(ch_ty, ChanTy):
                    raise ZcError.single(
                        code="E2001",
                        message=f"`{name}` first argument must be `chan<T>`, found `{ch_ty.pretty()}`",
                        span=expr.args[0].span,
                    )
                if len(expr.args) == 2:
                    self._with_extern_arg(False, lambda: self._check_expr(expr.args[1], ch_ty.elem))
                else:
                    pid_ty = self._with_extern_arg(False, lambda: self._synth_expr(expr.args[1]))
                    if not is_int_type(pid_ty):
                        raise ZcError.single(
                            code="E2001",
                            message=f"`{name}` producer id must be integer, found `{pid_ty.pretty()}`",
                            span=expr.args[1].span,
                        )
                    self._with_extern_arg(False, lambda: self._check_expr(expr.args[2], ch_ty.elem))
                self.call_targets[id(expr)] = CallTargetInfo(kind="builtin", name=name)
                ret = BOOL_TY if name == "try_send" else UNIT_TY
                return self._record_expr(expr, ret)

            if name in ("recv", "try_recv"):
                if len(expr.args) != 1:
                    raise ZcError.single(
                        code="E2001",
                        message=f"`{name}` expects 1 argument, found {len(expr.args)}",
                        span=expr.span,
                    )
                ch_ty = self._with_extern_arg(False, lambda: self._synth_expr(expr.args[0]))
                if not isinstance(ch_ty, ChanTy):
                    raise ZcError.single(
                        code="E2001",
                        message=f"`{name}` argument must be `chan<T>`, found `{ch_ty.pretty()}`",
                        span=expr.args[0].span,
                    )
                self.call_targets[id(expr)] = CallTargetInfo(kind="builtin", name=name)
                return self._record_expr(expr, OptionTy(ch_ty.elem))

            if name in ("Ok", "Err"):
                if len(expr.args) != 1:
                    raise ZcError.single(
                        code="E2001",
                        message=f"`{name}` expects 1 argument, found {len(expr.args)}",
                        span=expr.span,
                    )
                if expr.turbofish_args:
                    if (
                        len(expr.turbofish_args) != 2
                        or not isinstance(expr.turbofish_args[0], TypeExpr)
                        or not isinstance(expr.turbofish_args[1], TypeExpr)
                    ):
                        raise ZcError.single(
                            code="E2001",
                            message=f"`{name}::<T, E>` expects 2 type arguments",
                            span=expr.span,
                        )
                    ok_t = self._resolve_te(expr.turbofish_args[0], allow_void=False)
                    err_t = self._resolve_te(expr.turbofish_args[1], allow_void=False)
                    if name == "Ok":
                        self._with_extern_arg(False, lambda: self._check_expr(expr.args[0], ok_t))
                        self.call_targets[id(expr)] = CallTargetInfo(
                            kind="result_ok", name="Ok", enum_name="Result", tag=0
                        )
                    else:
                        self._with_extern_arg(False, lambda: self._check_expr(expr.args[0], err_t))
                        self.call_targets[id(expr)] = CallTargetInfo(
                            kind="result_err", name="Err", enum_name="Result", tag=1
                        )
                    return self._record_expr(expr, ResultTy(ok_t, err_t))
                raise ZcError.single(
                    code="E2001",
                    message=f"cannot infer full type `Result<T, E>` for `{name}(...)`; add a `Result<T, E>` type annotation or use `{name}::<T, E>(...)`",
                    span=expr.span,
                )

            if name in self.extern_fns:
                if expr.turbofish_args:
                    raise ZcError.single(
                        code="E2001",
                        message=f"extern function `{name}` does not take generic arguments",
                        span=expr.span,
                    )
                efn = self.extern_fns[name]
                self._record_expr(callee, efn.fn_type)
                named = expr.args
                # Nothing checks the extra arguments against the format that reads them.
                if efn.is_variadic and self._raw_depth <= 0:
                    raise ZcError.single(
                        code="E2008",
                        message=f"calling the variadic function `{name}` is only allowed inside a `raw {{ ... }}` block",
                        span=expr.span,
                        hint="wrap the call in `raw { ... }`",
                    )
                if efn.is_variadic and len(expr.args) >= len(efn.params):
                    named = expr.args[: len(efn.params)]
                    for arg in expr.args[len(efn.params) :]:
                        self._check_variadic_arg(name, arg)
                self._check_fn_call_args(
                    name,
                    efn.fn_type,
                    named,
                    expr.span,
                    is_extern=True,
                    def_span=efn.ast_node.span,
                    params=efn.params,
                )
                self.call_targets[id(expr)] = CallTargetInfo(kind="extern", name=name)
                return self._record_expr(expr, efn.return_type)

            if name == "assert" and name not in self.fns:
                if len(expr.args) not in (1, 2):
                    raise ZcError.single(
                        code="E2001",
                        message=f"`assert` expects 1 or 2 arguments (cond, \"message\"), found {len(expr.args)}",
                        span=expr.span,
                    )
                self._with_extern_arg(False, lambda: self._check_expr(expr.args[0], BOOL_TY))
                if len(expr.args) == 2 and not isinstance(expr.args[1], BytesLitExpr):
                    raise ZcError.single(
                        code="E2001",
                        message="the `assert` message must be a string literal",
                        span=expr.args[1].span,
                    )
                self.call_targets[id(expr)] = CallTargetInfo(kind="builtin", name="assert")
                return self._record_expr(expr, UNIT_TY)

            if name == "select":
                if len(expr.args) != 3:
                    raise ZcError.single(
                        code="E2001",
                        message=f"`select` expects 3 arguments (cond, a, b), found {len(expr.args)}",
                        span=expr.span,
                    )
                self._with_extern_arg(False, lambda: self._check_expr(expr.args[0], BOOL_TY))
                if (
                    self._is_unsuffixed_int_lit(expr.args[1])
                    and not self._is_unsuffixed_int_lit(expr.args[2])
                ) or (
                    self._is_unsuffixed_float_lit(expr.args[1])
                    and not self._is_unsuffixed_float_lit(expr.args[2])
                ):
                    rty = self._with_extern_arg(False, lambda: self._synth_expr(expr.args[2]))
                    self._with_extern_arg(False, lambda: self._check_expr(expr.args[1], rty))
                else:
                    rty = self._with_extern_arg(False, lambda: self._synth_expr(expr.args[1]))
                    self._with_extern_arg(False, lambda: self._check_expr(expr.args[2], rty))
                self.call_targets[id(expr)] = CallTargetInfo(kind="builtin", name="select")
                return self._record_expr(expr, rty)

            if name in ("min", "max"):
                if len(expr.args) != 2:
                    raise ZcError.single(
                        code="E2001",
                        message=f"`{name}` expects 2 arguments, found {len(expr.args)}",
                        span=expr.span,
                    )
                rty = self._with_extern_arg(
                    False, lambda: self._unify_numeric_pair(expr.args[0], expr.args[1], allow_float=True)
                )
                self.call_targets[id(expr)] = CallTargetInfo(kind="builtin", name=name)
                return self._record_expr(expr, rty)

            if name == "clamp":
                if len(expr.args) != 3:
                    raise ZcError.single(
                        code="E2001",
                        message=f"`clamp` expects 3 arguments (x, lo, hi), found {len(expr.args)}",
                        span=expr.span,
                    )
                rty = self._with_extern_arg(
                    False, lambda: self._unify_numeric_pair(expr.args[0], expr.args[1], allow_float=True)
                )
                self._with_extern_arg(False, lambda: self._check_expr(expr.args[2], rty))
                self.call_targets[id(expr)] = CallTargetInfo(kind="builtin", name="clamp")
                return self._record_expr(expr, rty)

            if name == "abs":
                if len(expr.args) != 1:
                    raise ZcError.single(
                        code="E2001",
                        message=f"`abs` expects 1 argument, found {len(expr.args)}",
                        span=expr.span,
                    )
                rty = self._with_extern_arg(False, lambda: self._synth_expr(expr.args[0]))
                if is_error_type(rty):
                    return self._record_expr(expr, ERROR_TY)
                if not (is_signed_int_type(rty) or is_float_type(rty)):
                    raise ZcError.single(
                        code="E2001",
                        message=f"`abs` requires signed integer or floating-point operand, found `{rty.pretty()}`",
                        span=expr.args[0].span,
                    )
                self.call_targets[id(expr)] = CallTargetInfo(kind="builtin", name="abs")
                return self._record_expr(expr, rty)

            if name == "raw_slice" and name not in self.fns:
                return self._synth_raw_slice(expr)

            if name == "raw_cstr" and name not in self.fns:
                if self._raw_depth <= 0 or len(expr.args) != 1:
                    raise ZcError.single(
                        code="E2008",
                        message="`raw_cstr(ptr)` takes one `*u8` to NUL-terminated bytes, inside `raw { ... }`",
                        span=expr.span,
                    )
                pty = self._with_extern_arg(False, lambda: self._synth_expr(expr.args[0]))
                if not isinstance(pty, PtrTy) or pty.elem != U8_TY:
                    raise ZcError.single(
                        code="E2001",
                        message=f"`raw_cstr` requires a `*u8`, found `{pty.pretty()}`",
                        span=expr.args[0].span,
                    )
                self.call_targets[id(expr)] = CallTargetInfo(kind="builtin", name="raw_cstr")
                return self._record_expr(expr, PrimTy("cstr"))

            if name == "span_computed" and name not in self.fns:
                return self._synth_span_computed(expr)
            if name == "flow_sum" and name not in self.fns:
                return self._synth_flow_sum(expr)

            if name == "ahead" and name not in self.fns:
                return self._synth_ahead(expr)

            if name == "addr_of":
                if self._raw_depth <= 0:
                    raise ZcError.single(
                        code="E2008",
                        message="`addr_of(...)` is only allowed in `raw { ... }` or a `static` initializer",
                        span=expr.span,
                    )
                return self._check_addr_of(expr)

            if name in ("asm", "asm_volatile"):
                if self._raw_depth <= 0:
                    raise ZcError.single(
                        code="E2008",
                        message=f"`{name}(...)` is only allowed inside a `raw {{ ... }}` block",
                        span=expr.span,
                        hint=f"wrap `{name}(...)` in `raw {{ ... }}`",
                    )
                return self._check_inline_asm(expr, name)

            if name in ("raw_read", "raw_write", "volatile_read", "volatile_write", "ptr_add"):
                if self._raw_depth <= 0:
                    raise ZcError.single(
                        code="E2008",
                        message=f"`{name}(...)` is only allowed inside a `raw {{ ... }}` block",
                        span=expr.span,
                        hint=f"wrap `{name}(...)` in `raw {{ ... }}`",
                    )
                if name in ("volatile_read", "volatile_write"):
                    return self._check_volatile_access(expr, name)
                if name == "raw_read":
                    if len(expr.args) != 1:
                        raise ZcError.single(
                            code="E2001",
                            message=f"`raw_read` expects 1 argument (ptr), found {len(expr.args)}",
                            span=expr.span,
                        )
                    pty = self._with_extern_arg(False, lambda: self._synth_expr(expr.args[0]))
                    if not isinstance(pty, PtrTy) or is_unit_or_void(pty.elem):
                        raise ZcError.single(
                            code="E2001",
                            message=f"`raw_read` requires a typed raw pointer `*T` (`T != void`), found `{pty.pretty()}`",
                            span=expr.args[0].span,
                        )
                    self.call_targets[id(expr)] = CallTargetInfo(kind="builtin", name="raw_read")
                    return self._record_expr(expr, pty.elem)
                if name == "raw_write":
                    if len(expr.args) != 2:
                        raise ZcError.single(
                            code="E2001",
                            message=f"`raw_write` expects 2 arguments (ptr, val), found {len(expr.args)}",
                            span=expr.span,
                        )
                    pty = self._with_extern_arg(False, lambda: self._synth_expr(expr.args[0]))
                    if not isinstance(pty, PtrTy) or is_unit_or_void(pty.elem):
                        raise ZcError.single(
                            code="E2001",
                            message=f"`raw_write` requires a mutable typed raw pointer `*T`, found `{pty.pretty()}`",
                            span=expr.args[0].span,
                        )
                    if pty.is_const:
                        raise ZcError.single(
                            code="E2001",
                            message=f"cannot `raw_write` through read-only pointer `{pty.pretty()}`",
                            span=expr.args[0].span,
                        )
                    self._with_extern_arg(False, lambda: self._check_expr(expr.args[1], pty.elem))
                    self.call_targets[id(expr)] = CallTargetInfo(kind="builtin", name="raw_write")
                    return self._record_expr(expr, UNIT_TY)
                # ptr_add(p, off)
                if len(expr.args) != 2:
                    raise ZcError.single(
                        code="E2001",
                        message=f"`ptr_add` expects 2 arguments (ptr, offset), found {len(expr.args)}",
                        span=expr.span,
                    )
                pty = self._with_extern_arg(False, lambda: self._synth_expr(expr.args[0]))
                if not isinstance(pty, PtrTy):
                    raise ZcError.single(
                        code="E2001",
                        message=f"`ptr_add` first argument must be a raw pointer `*T`, found `{pty.pretty()}`",
                        span=expr.args[0].span,
                    )
                off_ty = self._with_extern_arg(False, lambda: self._synth_expr(expr.args[1]))
                if not is_int_type(off_ty):
                    raise ZcError.single(
                        code="E2001",
                        message=f"`ptr_add` offset must be integer, found `{off_ty.pretty()}`",
                        span=expr.args[1].span,
                    )
                self.call_targets[id(expr)] = CallTargetInfo(kind="builtin", name="ptr_add")
                return self._record_expr(expr, pty)

            if name in self.fns:
                if expr.turbofish_args:
                    raise ZcError.single(
                        code="E2001",
                        message=f"function `{name}` does not take generic arguments",
                        span=expr.span,
                    )
                finfo = self.fns[name]
                self._check_visibility(
                    finfo.ast_node.span.file, finfo.is_pub, "function", finfo.name, callee.span
                )
                self._record_expr(callee, finfo.fn_type)
                self._check_fn_call_args(
                    name,
                    finfo.fn_type,
                    expr.args,
                    expr.span,
                    is_extern=False,
                    def_span=finfo.ast_node.span,
                    params=finfo.params,
                )
                by_ref_lvalues: List[Tuple[ParamInfo, Optional[Tuple[Any, ...]], SourceSpan]] = []
                for arg, pinfo in zip(expr.args, finfo.params):
                    if pinfo.by_ref:
                        lv_arg = arg.operand if (isinstance(arg, UnaryExpr) and arg.op == "&") else arg
                        if not is_lvalue(lv_arg):
                            raise ZcError.single(
                                code="E2001",
                                message=f"reference parameter `{pinfo.name}` of `{name}` requires a mutable lvalue",
                                span=arg.span,
                            )
                        self._check_lvalue(lv_arg, expr.span)
                        lpath = self._extract_lvalue_path(lv_arg)
                        for prev_pinfo, prev_path, prev_span in by_ref_lvalues:
                            if self._lvalue_paths_may_alias(prev_path, lpath):
                                root = str(lpath[0]) if lpath else "<expr>"
                                dyn_hint = self._exclusivity_guard_hint(prev_path, lpath)
                                raise ZcError.single(
                                    code="E2012",
                                    message=(
                                        f"Law of Exclusivity violation: mutable reference argument `{root}` "
                                        f"cannot be passed simultaneously to `&` / `mut` parameters "
                                        f"`{prev_pinfo.name}` and `{pinfo.name}` of `{name}`"
                                    ),
                                    span=arg.span,
                                    hint=dyn_hint,
                                    kind="exclusivity_violation",
                                    related=(
                                        RelatedSpan(
                                            prev_span,
                                            f"first mutable borrow of `{root}` passed to `{prev_pinfo.name}` here",
                                            role="conflict",
                                        ),
                                        RelatedSpan(
                                            finfo.ast_node.span,
                                            f"`{name}` defined here",
                                            role="definition",
                                        ),
                                    ),
                                    facts={
                                        "root": root,
                                        "callee": name,
                                        "callee_sig": self._format_fn_sig(name, finfo.fn_type, params=finfo.params),
                                        "first_param": prev_pinfo.name,
                                        "second_param": pinfo.name,
                                    },
                                )
                        by_ref_lvalues.append((pinfo, lpath, arg.span))
                for arg, pinfo in zip(expr.args, finfo.params):
                    lv_arg = arg.operand if (isinstance(arg, UnaryExpr) and arg.op == "&") else arg
                    if pinfo.by_ref and isinstance(lv_arg, IdentExpr):
                        ab = self._lookup(lv_arg.name)
                        if ab is not None:
                            self._used_vars.add(ab.var_id)
                            self._branch_guards.invalidate_var(ab.var_id)
                self.call_targets[id(expr)] = CallTargetInfo(kind="fn", name=name)
                return self._record_expr(expr, finfo.return_type)

            if name in self.structs:
                sinfo = self.structs[name]
                self._check_visibility(
                    sinfo.ast_node.span.file, sinfo.is_pub, "struct", sinfo.name, callee.span
                )
                for fld in sinfo.fields:
                    self._check_field_visibility(sinfo, fld, expr.span)
                if len(expr.args) != len(sinfo.fields):
                    raise ZcError.single(
                        code="E2001",
                        message=f"struct `{sinfo.name}` expects {len(sinfo.fields)} argument(s), found {len(expr.args)}",
                        span=expr.span,
                    )
                for arg, fld in zip(expr.args, sinfo.fields):
                    self._with_extern_arg(
                        False, lambda a=arg, t=fld.ty: self._check_expr(a, t)
                    )
                self.call_targets[id(expr)] = CallTargetInfo(
                    kind="struct_ctor", name=sinfo.name
                )
                return self._record_expr(expr, StructTy(sinfo.name))

            # Unqualified enum constructor call
            ctor_matches: List[Tuple[str, EnumVariantInfo]] = []
            for ename, einfo in self.enums.items():
                if name in einfo.variant_map:
                    ctor_matches.append((ename, einfo.variant_map[name]))
            if len(ctor_matches) == 1:
                ename, vinfo = ctor_matches[0]
                if len(expr.args) != len(vinfo.payload_types):
                    raise ZcError.single(
                        code="E2001",
                        message=f"variant `{ename}::{name}` expects {len(vinfo.payload_types)} argument(s), found {len(expr.args)}",
                        span=expr.span,
                    )
                for arg, pt in zip(expr.args, vinfo.payload_types):
                    self._with_extern_arg(False, lambda a=arg, t=pt: self._check_expr(a, t))
                self.call_targets[id(expr)] = CallTargetInfo(
                    kind="ctor", name=vinfo.name, enum_name=ename, tag=vinfo.tag
                )
                return self._record_expr(expr, EnumTy(ename))
            if len(ctor_matches) > 1:
                raise ZcError.single(
                    code="E2001",
                    message=f"ambiguous constructor `{name}`; qualify with `Enum::{name}`",
                    span=expr.span,
                )

            self._raise_unknown_symbol(
                name,
                callee.span,
                is_call=True,
                expected_ty=self._expected_hint_ty,
            )

        # 3. General callable expression (e.g. inline closure call)
        callee_ty = self._with_extern_arg(False, lambda: self._synth_expr(callee))
        if is_error_type(callee_ty):
            return self._record_expr(expr, ERROR_TY)
        if isinstance(callee_ty, PtrTy) and isinstance(callee_ty.elem, FnTy):
            return self._check_c_fn_ptr_call(expr, "<fn pointer>", callee_ty.elem)
        if not isinstance(callee_ty, FnTy):
            raise ZcError.single(
                code="E2001",
                message=f"expression of type `{callee_ty.pretty()}` is not callable",
                span=callee.span,
            )
        self._check_fn_call_args("<closure>", callee_ty, expr.args, expr.span, is_extern=False)
        self._check_callable_mut_slice_exclusivity("<closure>", callee_ty, expr.args)
        self.call_targets[id(expr)] = CallTargetInfo(kind="closure", name="<closure>")
        return self._record_expr(expr, callee_ty.return_type)

    def _check_c_fn_ptr_call(self, expr: CallExpr, name: str, fn_ty: FnTy) -> Type:
        """Call through a C function pointer. The target is unknown, so it is `raw` only."""
        if self._raw_depth <= 0:
            raise ZcError.single(
                code="E2008",
                message=f"calling the C function pointer `{name}` is only allowed inside a `raw {{ ... }}` block",
                span=expr.span,
                hint="wrap the call in `raw { ... }`",
            )
        self._check_fn_call_args(name, fn_ty, expr.args, expr.span, is_extern=True)
        self.call_targets[id(expr)] = CallTargetInfo(kind="cfnptr", name=name)
        return self._record_expr(expr, fn_ty.return_type)

    def _check_callable_mut_slice_exclusivity(
        self, callee_name: str, fn_ty: FnTy, args: Tuple[Expr, ...]
    ) -> None:
        """Enforce Law of Exclusivity (`E2012`) on mutable slice arguments to closures/local callables."""
        closure_mut_paths: List[Tuple[int, Optional[Tuple[Any, ...]], SourceSpan]] = []
        for idx_c, (arg_c, pty_c) in enumerate(zip(args, fn_ty.params)):
            if isinstance(pty_c, SliceTy) and pty_c.is_mut:
                lv_c = arg_c.target if isinstance(arg_c, SubSliceExpr) else arg_c
                lpath_c = self._extract_lvalue_path(lv_c)
                for prev_idx_c, prev_path_c, _prev_span_c in closure_mut_paths:
                    if self._lvalue_paths_may_alias(prev_path_c, lpath_c):
                        root_c = str(lpath_c[0]) if lpath_c else "<expr>"
                        raise ZcError.single(
                            code="E2012",
                            message=(
                                f"Law of Exclusivity violation: mutable slice argument `{root_c}` "
                                f"cannot be passed simultaneously to mutable parameters #{prev_idx_c} and #{idx_c} of `{callee_name}`"
                            ),
                            span=arg_c.span,
                            kind="exclusivity_violation",
                        )
                closure_mut_paths.append((idx_c, lpath_c, arg_c.span))

    def _with_extern_arg(self, flag: bool, fn):  # type: ignore[no-untyped-def]
        saved = self._in_extern_arg
        self._in_extern_arg = flag
        try:
            return fn()
        finally:
            self._in_extern_arg = saved

    def _check_variadic_arg(self, fn_name: str, arg: Expr) -> None:
        """An argument C passes through `...`: its own type decides what is read back."""
        want: Optional[Type] = None
        number = arg.operand if isinstance(arg, UnaryExpr) and arg.op == "-" else arg
        if isinstance(arg, BytesLitExpr):
            want = CSTR_TY  # a C string, as for a `cstr` parameter
        elif (
            isinstance(number, LitExpr)
            and number.kind == "int"
            and number.suffix is None
            and 0 <= number.value < 2**31
        ):
            want = I32_TY  # as in C: a small constant is an `int`
        got = self._with_extern_arg(
            True, lambda: self._check_expr(arg, want) if want else self._synth_expr(arg)
        )
        scalar = is_int_type(got) or is_float_type(got) or got in (BOOL_TY, CSTR_TY)
        if not (scalar or isinstance(got, PtrTy)):
            raise ZcError.single(
                code="E2005",
                message=f"`{got.pretty()}` cannot be passed to the variadic function `{fn_name}`",
                span=arg.span,
                hint="pass a number, a boolean or a raw pointer",
            )

    def _check_fn_call_args(
        self,
        fn_name: str,
        fn_ty: FnTy,
        args: Tuple[Expr, ...],
        span: SourceSpan,
        *,
        is_extern: bool,
        def_span: Optional[SourceSpan] = None,
        params: Optional[Tuple[ParamInfo, ...]] = None,
    ) -> None:
        if len(args) != len(fn_ty.params):
            self._raise_arity_mismatch(
                fn_name,
                fn_ty,
                len(args),
                span,
                def_span=def_span,
                params=params,
            )
        sig_str = self._format_fn_sig(fn_name, fn_ty, params=params)
        for idx, (arg, pty) in enumerate(zip(args, fn_ty.params)):
            pinfo_cur = params[idx] if (params is not None and idx < len(params)) else None
            try:
                if isinstance(arg, UnaryExpr) and arg.op == "&":
                    if pinfo_cur is None or not pinfo_cur.by_ref:
                        pname_e = pinfo_cur.name if pinfo_cur is not None else f"arg{idx}"
                        raise ZcError.single(
                            code="E2001",
                            message=f"`&` argument passed to non-reference parameter `{pname_e}` of `{fn_name}` (expected `{pty.pretty()}`)",
                            span=arg.span,
                        )
                    self._with_extern_arg(is_extern, lambda a=arg.operand, t=pty: self._check_expr(a, t))
                    self._record_expr(arg, pty)
                else:
                    self._with_extern_arg(is_extern, lambda a=arg, t=pty: self._check_expr(a, t))
            except ZcError as exc:
                pinfo = params[idx] if (params is not None and idx < len(params)) else None
                pspan = pinfo.ast_node.span if pinfo is not None else def_span
                pname = pinfo.name if pinfo is not None else f"arg{idx}"
                for d_i, d in enumerate(exc.diagnostics):
                    if d_i == 0:
                        new_facts = dict(d.facts)
                        new_facts.setdefault("callee", fn_name)
                        new_facts.setdefault("callee_sig", sig_str)
                        new_facts.setdefault("param_index", idx)
                        new_facts.setdefault("param_name", pname)
                        new_related = list(d.related)
                        if pspan is not None:
                            new_related.append(
                                RelatedSpan(
                                    pspan,
                                    f"parameter `{pname}` of `{fn_name}` expects `{pty.pretty()}`",
                                    role="expected",
                                )
                            )
                        self.errors.add(
                            Diagnostic(
                                code=d.code,
                                severity=d.severity,
                                message=d.message,
                                span=d.span,
                                hint=d.hint,
                                kind=d.kind,
                                root=d.root,
                                related=tuple(new_related),
                                facts=new_facts,
                                fixes=d.fixes,
                            )
                        )
                    else:
                        self.errors.add(d)

    @classmethod
    def _extract_lvalue_path(cls, expr: Expr) -> Optional[Tuple[Any, ...]]:
        """Extract canonical root+projection path for Law-of-Exclusivity aliasing checks."""
        if isinstance(expr, IdentExpr):
            return (expr.name,)
        if isinstance(expr, FieldExpr):
            base = cls._extract_lvalue_path(expr.target)
            if base is None:
                return None
            return base + (("f", expr.field),)
        if isinstance(expr, TupleIndexExpr):
            base = cls._extract_lvalue_path(expr.target)
            if base is None:
                return None
            return base + (("t", expr.index),)
        if isinstance(expr, IndexExpr):
            base = cls._extract_lvalue_path(expr.target)
            if base is None:
                return None
            if isinstance(expr.index, LitExpr) and expr.index.kind in ("int", "byte"):
                return base + (("ic", expr.index.value),)
            return base + (("idyn", expr.index),)
        return None

    def _collect_mutated_var_ids(self, node: object) -> Set[int]:
        """Collect `var_id`s of outer bindings mutated inside `node` (soundness for branch guards)."""
        out: Set[int] = set()

        def _walk(n: object) -> None:
            if isinstance(n, Block):
                for st in n.stmts:
                    _walk(st)
                if n.tail_expr is not None:
                    _walk(n.tail_expr)
            elif isinstance(n, AssignStmt):
                if isinstance(n.target, IdentExpr):
                    b = self._lookup(n.target.name)
                    if b is not None:
                        out.add(b.var_id)
                _walk(n.target)
                _walk(n.value)
            elif isinstance(n, LetStmt):
                if n.init is not None:
                    _walk(n.init)
            elif isinstance(n, ExprStmt):
                _walk(n.expr)
            elif isinstance(n, ReturnStmt) and n.value is not None:
                _walk(n.value)
            elif isinstance(n, BlockYieldStmt) and n.value is not None:
                _walk(n.value)
            elif isinstance(n, IfExpr):
                for ci in n.cond_inits:
                    _walk(ci.init)
                    if not ci.is_decl:
                        b = self._lookup(ci.name)
                        if b is not None:
                            out.add(b.var_id)
                _walk(n.cond)
                _walk(n.then_block)
                if n.else_branch is not None:
                    _walk(n.else_branch)
            elif isinstance(n, WhileStmt):
                for ci in n.cond_inits:
                    _walk(ci.init)
                    if not ci.is_decl:
                        b = self._lookup(ci.name)
                        if b is not None:
                            out.add(b.var_id)
                _walk(n.cond)
                _walk(n.body)
            elif isinstance(n, (ForStmt, ParForStmt)):
                _walk(n.start)
                _walk(n.end)
                _walk(n.body)
            elif isinstance(n, (RegionExpr, RawBlockExpr)):
                _walk(n.body)
            elif isinstance(n, MatchExpr):
                _walk(n.scrutinee)
                for arm in n.arms:
                    _walk(arm.body)
            elif isinstance(n, CallExpr):
                if isinstance(n.callee, IdentExpr) and n.callee.name in self.fns:
                    finfo = self.fns[n.callee.name]
                    for arg, p in zip(n.args, finfo.params):
                        lv_a = arg.operand if (isinstance(arg, UnaryExpr) and arg.op == "&") else arg
                        if p.by_ref and isinstance(lv_a, IdentExpr):
                            b = self._lookup(lv_a.name)
                            if b is not None:
                                out.add(b.var_id)
                for a in n.args:
                    _walk(a)
            elif isinstance(n, (list, tuple)):
                for child in n:
                    _walk(child)
            elif is_dataclass(n) and not isinstance(n, SourceSpan):
                # Every other node (table loops among them) can hold a write.
                for f in fields(n):
                    if f.name != "span":
                        _walk(getattr(n, f.name))

        _walk(node)
        return out

    def _eval_guard_const_int(self, expr: Expr) -> Optional[int]:
        if isinstance(expr, LitExpr) and expr.kind in ("int", "byte") and isinstance(expr.value, int):
            return int(expr.value)
        if isinstance(expr, IdentExpr) and self._lookup(expr.name) is None:
            cinfo = self.consts.get(expr.name)
            if cinfo is not None and cinfo.const_int is not None:
                return int(cinfo.const_int)
        if isinstance(expr, UnaryExpr) and expr.op == "-":
            sub = self._eval_guard_const_int(expr.operand)
            return None if sub is None else -sub
        if isinstance(expr, CastExpr):
            return self._eval_guard_const_int(expr.expr)
        if isinstance(expr, BinExpr):
            l = self._eval_guard_const_int(expr.left)
            r = self._eval_guard_const_int(expr.right)
            if l is not None and r is not None:
                if expr.op in ("+", "+%"):
                    return l + r
                if expr.op in ("-", "-%"):
                    return l - r
                if expr.op in ("*", "*%"):
                    return l * r
        return None

    def _extract_guard_affine(
        self, expr: Expr, *, _depth: int = 0
    ) -> Optional[Tuple[Optional[int], int]]:
        """Extract exact `(var_id_or_None, const_offset)` for `v + c` (or pure constant `(None, c)`)."""
        if _depth > 8:
            return None
        c = self._eval_guard_const_int(expr)
        if c is not None:
            return (None, c)
        if isinstance(expr, IdentExpr):
            b = self._lookup(expr.name)
            if b is None:
                return None
            vid = b.var_id
            off = 0
            seen: Set[int] = {vid}
            while vid in self._branch_guards.var_eq_affine:
                base_v, d = self._branch_guards.var_eq_affine[vid]
                if base_v in seen:
                    break
                seen.add(base_v)
                vid = base_v
                off += d
            return (vid, off)
        if isinstance(expr, CastExpr):
            ty = self.expr_types.get(id(expr))
            if ty is None or is_int_type(ty):
                return self._extract_guard_affine(expr.expr, _depth=_depth + 1)
            return None
        if isinstance(expr, BinExpr) and expr.op in ("+", "-", "+%", "-%"):
            la = self._extract_guard_affine(expr.left, _depth=_depth + 1)
            ra = self._extract_guard_affine(expr.right, _depth=_depth + 1)
            if la is None or ra is None:
                return None
            sign = 1 if expr.op in ("+", "+%") else -1
            if la[0] is None:
                if sign == 1:
                    return (ra[0], la[1] + ra[1])
                return None if ra[0] is not None else (None, la[1] - ra[1])
            if ra[0] is None:
                return (la[0], la[1] + sign * ra[1])
        return None

    def _record_cmp_fact(
        self, op: str, left: Expr, right: Expr, gs: _BranchGuardState
    ) -> None:
        if op == ">":
            op, left, right = "<", right, left
        elif op == ">=":
            op, left, right = "<=", right, left
        al = self._extract_guard_affine(left)
        ar = self._extract_guard_affine(right)
        if al is None or ar is None:
            return
        v1, o1 = al
        v2, o2 = ar
        if v1 is not None and v2 is not None:
            if v1 == v2:
                return
            if op == "!=" and o1 == o2:
                gs.add_neq(v1, v2)
            elif op == "<":
                if o1 >= o2:
                    gs.add_lt(v1, v2)
            elif op == "<=":
                if o1 > o2:
                    gs.add_lt(v1, v2)
                elif o1 == o2:
                    gs.add_le(v1, v2)
            elif op == "==" and o1 == o2:
                gs.add_le(v1, v2)
                gs.add_le(v2, v1)
            return
        if v1 is not None and v2 is None:
            c_adj = o2 - o1
            if op == "!=":
                gs.add_const_neq(v1, c_adj)
            elif op == "==":
                gs.refine_const_bound(v1, c_adj, c_adj)
            elif op == "<":
                gs.refine_const_bound(v1, None, c_adj - 1)
            elif op == "<=":
                gs.refine_const_bound(v1, None, c_adj)
            return
        if v1 is None and v2 is not None:
            # o1 op (v2 + o2)  =>  v2 inv_op (o1 - o2)
            c_adj = o1 - o2
            if op == "!=":
                gs.add_const_neq(v2, c_adj)
            elif op == "==":
                gs.refine_const_bound(v2, c_adj, c_adj)
            elif op == "<":
                gs.refine_const_bound(v2, c_adj + 1, None)
            elif op == "<=":
                gs.refine_const_bound(v2, c_adj, None)

    def _extract_branch_facts(
        self, cond: Expr, truth: bool, gs: _BranchGuardState
    ) -> None:
        if isinstance(cond, UnaryExpr) and cond.op == "!":
            self._extract_branch_facts(cond.operand, not truth, gs)
            return
        if isinstance(cond, BinExpr):
            if cond.op == "&&" and truth:
                self._extract_branch_facts(cond.left, True, gs)
                self._extract_branch_facts(cond.right, True, gs)
                return
            if cond.op == "||" and not truth:
                self._extract_branch_facts(cond.left, False, gs)
                self._extract_branch_facts(cond.right, False, gs)
                return
            if cond.op in ("==", "!=", "<", "<=", ">", ">="):
                eff_op = cond.op
                if not truth:
                    eff_op = {
                        "==": "!=",
                        "!=": "==",
                        "<": ">=",
                        "<=": ">",
                        ">": "<=",
                        ">=": "<",
                    }[cond.op]
                self._record_cmp_fact(eff_op, cond.left, cond.right, gs)
                return
        if isinstance(cond, ChainedCmpExpr) and truth:
            for lhs_e, op, rhs_e in zip(cond.operands, cond.ops, cond.operands[1:]):
                self._record_cmp_fact(op, lhs_e, rhs_e, gs)

    def _extract_linear_stride(
        self, expr: Expr
    ) -> Optional[Tuple[Optional[int], int, int]]:
        """Extract `(var_id_or_None, stride, offset)` for `stride * v + offset`."""
        aff = self._extract_guard_affine(expr)
        if aff is not None:
            return (aff[0], 1 if aff[0] is not None else 0, aff[1])
        if isinstance(expr, CastExpr):
            return self._extract_linear_stride(expr.expr)
        if isinstance(expr, BinExpr):
            if expr.op in ("+", "-", "+%", "-%"):
                ls = self._extract_linear_stride(expr.left)
                rs = self._extract_linear_stride(expr.right)
                if ls is None or rs is None:
                    return None
                sgn = 1 if expr.op in ("+", "+%") else -1
                if ls[0] is None:
                    return (rs[0], sgn * rs[1], ls[2] + sgn * rs[2])
                if rs[0] is None:
                    return (ls[0], ls[1], ls[2] + sgn * rs[2])
                if ls[0] == rs[0]:
                    return (ls[0], ls[1] + sgn * rs[1], ls[2] + sgn * rs[2])
                return None
            if expr.op in ("*", "*%"):
                lc = self._eval_guard_const_int(expr.left)
                rc = self._eval_guard_const_int(expr.right)
                if lc is not None:
                    rs = self._extract_linear_stride(expr.right)
                    if rs is not None:
                        return (rs[0], lc * rs[1], lc * rs[2])
                if rc is not None:
                    ls = self._extract_linear_stride(expr.left)
                    if ls is not None:
                        return (ls[0], ls[1] * rc, ls[2] * rc)
        return None

    def _index_steps_provably_distinct(
        self, s1: Tuple[Any, Any], s2: Tuple[Any, Any]
    ) -> bool:
        """Return True iff two index path steps `('ic', c)` / `('idyn', expr)` are provably distinct."""
        if s1[0] == "ic" and s2[0] == "ic":
            return s1[1] != s2[1]
        a1: Optional[Tuple[Optional[int], int]] = (
            (None, int(s1[1])) if s1[0] == "ic" else (self._extract_guard_affine(s1[1]) if s1[1] is not None else None)
        )
        a2: Optional[Tuple[Optional[int], int]] = (
            (None, int(s2[1])) if s2[0] == "ic" else (self._extract_guard_affine(s2[1]) if s2[1] is not None else None)
        )
        gs = self._branch_guards
        if a1 is not None and a2 is not None:
            v1, o1 = a1
            v2, o2 = a2
            if v1 is None and v2 is None:
                return o1 != o2
            if v1 == v2:
                return o1 != o2
            if v1 is not None and v2 is None:
                target_c = o2 - o1
                if (v1, target_c) in gs.const_neq:
                    return True
                b1 = gs.const_bounds.get(v1)
                if b1 is not None:
                    if b1[0] is not None and target_c < b1[0]:
                        return True
                    if b1[1] is not None and target_c > b1[1]:
                        return True
                return False
            if v1 is None and v2 is not None:
                target_c = o1 - o2
                if (v2, target_c) in gs.const_neq:
                    return True
                b2 = gs.const_bounds.get(v2)
                if b2 is not None:
                    if b2[0] is not None and target_c < b2[0]:
                        return True
                    if b2[1] is not None and target_c > b2[1]:
                        return True
                return False
            assert v1 is not None and v2 is not None
            if o1 == o2 and gs.are_vars_distinct(v1, v2):
                return True
            if o1 < o2 and gs.is_le(v1, v2):
                return True
            if o2 < o1 and gs.is_le(v2, v1):
                return True
            b1 = gs.const_bounds.get(v1)
            b2 = gs.const_bounds.get(v2)
            if b1 is not None and b2 is not None:
                if b1[1] is not None and b2[0] is not None and (b1[1] + o1) < (b2[0] + o2):
                    return True
                if b2[1] is not None and b1[0] is not None and (b2[1] + o2) < (b1[0] + o1):
                    return True
        # Parity / GCD distinctness for strided indices (e.g. `a[2*i]` vs `a[2*j + 1]`)
        ls1 = (None, 0, int(s1[1])) if s1[0] == "ic" else (self._extract_linear_stride(s1[1]) if s1[1] is not None else None)
        ls2 = (None, 0, int(s2[1])) if s2[0] == "ic" else (self._extract_linear_stride(s2[1]) if s2[1] is not None else None)
        if ls1 is not None and ls2 is not None:
            v1, st1, off1 = ls1
            v2, st2, off2 = ls2
            if v1 == v2 and st1 == st2 and off1 != off2:
                return True
            g = math.gcd(abs(st1), abs(st2))
            # unsigned and `*%` arithmetic wrap at a power of two, and casts truncate at one:
            # a residue modulo 3 survives neither (`3 *% i` reaches every u64)
            if g & (g - 1) != 0 and not (self._index_is_exact(s1) and self._index_is_exact(s2)):
                return False
            if g > 1 and (off1 - off2) % g != 0:
                return True
        return False

    def _index_is_exact(self, step: Tuple[Any, Any]) -> bool:
        """True if an index is computed over the integers: signed `+ - *` (they trap) only."""
        if step[0] == "ic":
            return True

        def _exact(e: Optional[Expr]) -> bool:
            if isinstance(e, (LitExpr, IdentExpr)):
                return True
            if isinstance(e, BinExpr) and e.op in ("+", "-", "*"):
                ty = self.expr_types.get(id(e))
                return (
                    isinstance(ty, PrimTy)
                    and ty.name.startswith("i")
                    and _exact(e.left)
                    and _exact(e.right)
                )
            return False

        return _exact(step[1])

    def _canonical_buffer_root(self, name: str) -> str:
        """Resolve a slice variable name to its canonical underlying root buffer name."""
        b = self._lookup(name)
        if b is not None and b.var_id in self._slice_alias_roots:
            return self._slice_alias_roots[b.var_id]
        return name

    def _extract_slice_alias_root(self, expr: Expr) -> Optional[str]:
        """Extract the canonical underlying buffer root name for a slice initializer expression."""
        cur = expr
        while isinstance(cur, SubSliceExpr):
            cur = cur.target
        if isinstance(cur, IdentExpr):
            return self._canonical_buffer_root(cur.name)
        root, _ = self._lvalue_root_and_first_index(cur)
        if root is not None:
            return self._canonical_buffer_root(root)
        return None

    def _slice_expr_has_nonzero_offset(self, expr: Expr) -> bool:
        """Return True if a slice initializer shifts the base pointer by a non-zero or dynamic offset."""
        cur = expr
        while isinstance(cur, SubSliceExpr):
            if cur.start is not None:
                c_start = self._eval_const_int_expr(cur.start)
                if c_start is None or c_start != 0:
                    return True
            cur = cur.target
        if isinstance(cur, IdentExpr):
            b = self._lookup(cur.name)
            if b is not None and b.var_id in self._slice_alias_has_offset:
                return True
        return False

    def _check_memo_fn_purity(self) -> None:
        """Verify that `#[memo]` / `#[memo_ring]` functions are pure (no extern/I/O/raw/global mutation)."""
        impure_builtins = frozenset(
            ("print", "println", "stdout_write", "stderr_write", "push", "pop", "send", "recv", "try_recv")
        )
        for finfo in self.fns.values():
            if not any(a.name in ("memo", "memo_ring") for a in finfo.attrs):
                continue
            fdef = finfo.ast_node

            def _walk_pure(node: object) -> None:
                if node is None:
                    return
                if isinstance(node, RawBlockExpr):
                    raise ZcError.single(
                        code="E2051",
                        message=f"`#[memo]` / `#[memo_ring]` function `{fdef.name}` cannot contain `raw {{}}` blocks",
                        span=node.span,
                    )
                if isinstance(node, CallExpr):
                    ct = self.call_targets.get(id(node))
                    if ct is not None:
                        if ct.kind == "extern":
                            raise ZcError.single(
                                code="E2051",
                                message=f"`#[memo]` / `#[memo_ring]` function `{fdef.name}` cannot call `extern` function `{ct.name}`",
                                span=node.span,
                            )
                        if ct.kind == "builtin" and ct.name in impure_builtins:
                            raise ZcError.single(
                                code="E2051",
                                message=f"`#[memo]` / `#[memo_ring]` function `{fdef.name}` cannot call impure builtin `{ct.name}`",
                                span=node.span,
                            )
                        if ct.kind == "closure":
                            raise ZcError.single(
                                code="E2051",
                                message=f"`#[memo]` / `#[memo_ring]` function `{fdef.name}` cannot call closures",
                                span=node.span,
                            )
                    _walk_pure(node.callee)
                    for a in node.args:
                        _walk_pure(a)
                    return
                if isinstance(node, Block):
                    for s in node.stmts:
                        _walk_pure(s)
                    _walk_pure(node.tail_expr)
                elif isinstance(node, LetStmt):
                    _walk_pure(node.init)
                elif isinstance(node, AssignStmt):
                    _walk_pure(node.target)
                    _walk_pure(node.value)
                elif isinstance(node, ReturnStmt):
                    _walk_pure(node.value)
                elif isinstance(node, ExprStmt):
                    _walk_pure(node.expr)
                elif isinstance(node, IfExpr):
                    for ci in node.cond_inits:
                        _walk_pure(ci.init)
                    _walk_pure(node.cond)
                    _walk_pure(node.then_block)
                    _walk_pure(node.else_branch)
                elif isinstance(node, (WhileStmt, ForStmt, ParForStmt)):
                    if isinstance(node, WhileStmt):
                        for ci in node.cond_inits:
                            _walk_pure(ci.init)
                        _walk_pure(node.cond)
                    else:
                        _walk_pure(node.start)
                        _walk_pure(node.end)
                    _walk_pure(node.body)
                elif isinstance(node, BinExpr):
                    _walk_pure(node.left)
                    _walk_pure(node.right)
                elif isinstance(node, UnaryExpr):
                    _walk_pure(node.operand)
                elif isinstance(node, TernaryExpr):
                    _walk_pure(node.cond)
                    _walk_pure(node.then_expr)
                    _walk_pure(node.else_expr)
                elif isinstance(node, CastExpr):
                    _walk_pure(node.expr)
                elif isinstance(node, IndexExpr):
                    _walk_pure(node.target)
                    _walk_pure(node.index)
                elif isinstance(node, FieldExpr):
                    _walk_pure(node.target)
                elif isinstance(node, MatchExpr):
                    _walk_pure(node.scrutinee)
                    for arm in node.arms:
                        _walk_pure(arm.body)

            _walk_pure(fdef.body)

    def _lvalue_paths_may_alias(
        self, p1: Optional[Tuple[Any, ...]], p2: Optional[Tuple[Any, ...]]
    ) -> bool:
        """Return True iff two lvalue paths may refer to overlapping memory locations (fail-closed)."""
        if p1 is None or p2 is None or not p1 or not p2:
            return True
        r1 = self._canonical_buffer_root(str(p1[0]))
        r2 = self._canonical_buffer_root(str(p2[0]))
        if r1 != r2:
            return False
        for s1, s2 in zip(p1[1:], p2[1:]):
            if s1[0] in ("ic", "idyn") and s2[0] in ("ic", "idyn"):
                if self._index_steps_provably_distinct(s1, s2):
                    return False
                return True
            if s1 == s2:
                continue
            return False
        return True

    @staticmethod
    def _exclusivity_guard_hint(
        p1: Optional[Tuple[Any, ...]], p2: Optional[Tuple[Any, ...]]
    ) -> str:
        if p1 is not None and p2 is not None and p1 and p2 and p1[0] == p2[0]:
            for s1, s2 in zip(p1[1:], p2[1:]):
                if s1[0] in ("ic", "idyn") and s2[0] in ("ic", "idyn"):
                    def _fmt(s: Tuple[Any, Any]) -> Optional[str]:
                        if s[0] == "ic":
                            return str(s[1])
                        if isinstance(s[1], IdentExpr):
                            return s[1].name
                        return None
                    n1, n2 = _fmt(s1), _fmt(s2)
                    if n1 is not None and n2 is not None and n1 != n2:
                        return (
                            f"guard with `if {n1} != {n2} {{ ... }}` to prove distinct indices, "
                            "or pass non-overlapping mutable lvalues"
                        )
                    return "guard with `if i != j { ... }` to prove distinct indices, or pass non-overlapping mutable lvalues"
        return "pass distinct non-overlapping mutable lvalues to each `mut` parameter"

    def _check_vararray_mut_target(self, target: Expr, op_name: str) -> None:
        if isinstance(target, IdentExpr):
            b = self._lookup(target.name)
            if b is not None and not b.is_mut and b.mult != Mult.ONE:
                raise ZcError.single(
                    code="E2001",
                    message=f"`{op_name}` requires a mutable (`mut`) or `own` `VarArray`, `{target.name}` is immutable",
                    span=target.span,
                )

    def _check_buf_mut_target(
        self, target: Expr, arr_ty: Type, op_name: str, *, err_code: str = "E2001"
    ) -> None:
        if isinstance(arr_ty, SliceTy):
            if not arr_ty.is_mut:
                raise ZcError.single(
                    code=err_code,
                    message=f"`{op_name}` requires a mutable `MutSlice<{arr_ty.elem.pretty()}>`, found immutable `{arr_ty.pretty()}`",
                    span=target.span,
                )
            return
        cur: Expr = target
        while isinstance(cur, (FieldExpr, IndexExpr)):
            cur = cur.target
        if not isinstance(cur, IdentExpr):
            raise ZcError.single(
                code=err_code,
                message=f"`{op_name}` requires a mutable buffer binding",
                span=target.span,
            )
        b = self._lookup(cur.name)
        if b is None:
            if cur.name in self.consts:
                raise ZcError.single(
                    code=err_code,
                    message=f"`{op_name}` requires a mutable buffer, `const` `{cur.name}` is immutable",
                    span=target.span,
                )
            return
        if isinstance(arr_ty, FixedArrayTy):
            if not b.is_mut and b.mult != Mult.ONE:
                raise ZcError.single(
                    code=err_code,
                    message=f"`{op_name}` requires a mutable (`mut`) buffer, `{cur.name}` is immutable",
                    span=target.span,
                )
        else:
            if not b.is_mut and b.mult != Mult.ONE:
                raise ZcError.single(
                    code=err_code,
                    message=f"`{op_name}` requires a mutable (`mut`) or `own` `VarArray`, `{cur.name}` is immutable",
                    span=target.span,
                )

    def _is_buf_mutable(self, target: Expr, buf_ty: Type) -> bool:
        """Return True iff `target` is a mutable buffer that yields mutable `T[]` on sub-slicing."""
        if isinstance(buf_ty, SliceTy):
            return buf_ty.is_mut
        cur: Expr = target
        while isinstance(cur, (FieldExpr, IndexExpr)):
            cur = cur.target
        if not isinstance(cur, IdentExpr):
            return False
        b = self._lookup(cur.name)
        if b is None:
            return False
        return bool(b.is_mut or b.mult == Mult.ONE)

    def _check_subslice_expr(
        self, expr: SubSliceExpr, *, prefer_const: bool, expected: Optional[SliceTy]
    ) -> Type:
        buf_ty = self._with_extern_arg(False, lambda: self._synth_expr(expr.target))
        if is_error_type(buf_ty):
            return self._record_expr(expr, ERROR_TY)
        if not isinstance(buf_ty, (FixedArrayTy, VarArrayTy, SliceTy)):
            raise ZcError.single(
                code="E2001",
                message=f"sub-slice requires `[T; N]`, `VarArray<T>`, `Slice<T>`, or `MutSlice<T>`, found `{buf_ty.pretty()}`",
                span=expr.target.span,
            )
        if (
            isinstance(buf_ty, FixedArrayTy)
            and isinstance(buf_ty.elem, StructTy)
            and buf_ty.elem.name in self.structs
            and self.structs[buf_ty.elem.name].layout == "soa"
        ):
            raise ZcError.single(
                code="E2006",
                message=f"cannot take contiguous AoS sub-slice of `soa struct` array `{buf_ty.pretty()}`",
                span=expr.target.span,
            )
        if expr.is_mut:
            self._check_buf_mut_target(expr.target, buf_ty, "mut_slice")
            res_is_mut = True
        elif prefer_const:
            res_is_mut = False
        else:
            res_is_mut = self._is_buf_mutable(expr.target, buf_ty)
        start_ty = self._with_extern_arg(False, lambda: self._synth_expr(expr.start))
        if not is_error_type(start_ty) and not is_int_type(start_ty):
            raise ZcError.single(
                code="E2001",
                message=f"sub-slice start index must be integer, found `{start_ty.pretty()}`",
                span=expr.start.span,
            )
        end_ty = self._with_extern_arg(False, lambda: self._synth_expr(expr.end))
        if not is_error_type(end_ty) and not is_int_type(end_ty):
            raise ZcError.single(
                code="E2001",
                message=f"sub-slice end index must be integer, found `{end_ty.pretty()}`",
                span=expr.end.span,
            )
        res_ty = SliceTy(buf_ty.elem, is_mut=res_is_mut)
        if expected is not None and res_ty != expected:
            self._raise_type_mismatch(expected, res_ty, expr.span)
        return self._record_expr(expr, res_ty)

    # ------------------------------------------------------------------
    # Match & Pattern Checking + Maranget Exhaustiveness
    # ------------------------------------------------------------------

    def _check_match_expr(
        self, expr: MatchExpr, expected: Optional[Type]
    ) -> Type:
        scrut_ty = self._synth_expr(expr.scrutinee)
        if is_error_type(scrut_ty):
            return self._record_expr(expr, ERROR_TY)
        if not (
            isinstance(scrut_ty, (EnumTy, OptionTy, ResultTy, TupleTy))
            or scrut_ty == BOOL_TY
            or is_int_type(scrut_ty)
        ):
            raise ZcError.single(
                code="E2002",
                message=f"cannot `match` on value of type `{scrut_ty.pretty()}`",
                span=expr.scrutinee.span,
            )

        before_assigned = set(self._assigned)
        arm_types: List[Optional[Type]] = []
        arm_diverges: List[bool] = []
        arm_cf_info: List[Tuple[Set[int], bool, Set[Optional[int]], SourceSpan]] = []
        expected_arm = expected

        # Cross-arm inference for `match x { ... => Ok(v), ... => Err(e) }` and `Some(v)` / `None`
        if expected_arm is None and expr.arms:
            ok_arm: Optional[Tuple[MatchArm, CallExpr]] = None
            err_arm: Optional[Tuple[MatchArm, CallExpr]] = None
            some_arm: Optional[Tuple[MatchArm, CallExpr]] = None
            saw_none = False
            for arm in expr.arms:
                if isinstance(arm.body, Block) and arm.body.stmts:
                    continue
                rc = self._is_bare_result_ctor(arm.body)
                if rc is not None:
                    if rc[0] == "Ok" and ok_arm is None:
                        ok_arm = (arm, rc[1])
                    elif rc[0] == "Err" and err_arm is None:
                        err_arm = (arm, rc[1])
                if self._is_bare_none(arm.body):
                    saw_none = True
                else:
                    sc = self._is_bare_some(arm.body)
                    if sc is not None and some_arm is None:
                        some_arm = (arm, sc)
            if ok_arm is not None and err_arm is not None:
                self._push_scope()
                self._check_pattern(ok_arm[0].pattern, scrut_ty)
                ok_ty = self._synth_expr(ok_arm[1].args[0])
                self._pop_scope()
                self._push_scope()
                self._check_pattern(err_arm[0].pattern, scrut_ty)
                err_ty = self._synth_expr(err_arm[1].args[0])
                self._pop_scope()
                expected_arm = ResultTy(ok_ty, err_ty)
            elif saw_none and some_arm is not None:
                self._push_scope()
                self._check_pattern(some_arm[0].pattern, scrut_ty)
                el_ty = self._synth_expr(some_arm[1].args[0])
                self._pop_scope()
                expected_arm = OptionTy(el_ty)

        for arm in expr.arms:
            self._push_scope()
            self._assigned = set(before_assigned)
            self._cf_diverged = False
            self._cf_escaped_targets = set()
            self._check_pattern(arm.pattern, scrut_ty)
            diverges_static = self._expr_diverges(arm.body)
            if expected_arm is not None and not is_error_type(expected_arm):
                aty: Optional[Type] = self._check_expr(arm.body, expected_arm)
            elif diverges_static and isinstance(arm.body, Block) and arm.body.tail_expr is None:
                self._check_block(arm.body, expected=None)
                aty = None
            else:
                aty = self._synth_expr(arm.body)
                if not self._cf_diverged and not is_error_type(aty):
                    expected_arm = aty
            arm_a = set(self._assigned)
            arm_d = self._cf_diverged
            arm_t = set(self._cf_escaped_targets)
            self._pop_scope()
            arm_types.append(aty)
            arm_diverges.append(arm_d)
            arm_cf_info.append((arm_a, arm_d, arm_t, arm.span))

        # Join definite-assignment state across all non-diverging match arms
        live_arms = [(a_s, a_sp) for a_s, a_d, _a_t, a_sp in arm_cf_info if not a_d]
        if not live_arms and arm_cf_info:
            self._assigned = set(before_assigned)
            self._cf_diverged = True
            self._cf_escaped_targets = set().union(*(a_t for _, _, a_t, _ in arm_cf_info))
        elif live_arms:
            joined_assigned = set(live_arms[0][0])
            for a_s, _ in live_arms[1:]:
                joined_assigned &= a_s
            union_assigned = set().union(*(a_s for a_s, _ in live_arms))
            for vid in union_assigned - joined_assigned:
                for a_s, a_sp in live_arms:
                    if vid not in a_s:
                        self._missing_branch_spans[vid] = a_sp
                        break
            self._assigned = joined_assigned
            self._cf_diverged = False
            self._cf_escaped_targets = set()
        else:
            self._assigned = set(before_assigned)
            self._cf_diverged = False
            self._cf_escaped_targets = set()

        # Resolve final match expression type
        res_ty: Optional[Type] = expected
        if res_ty is None:
            for aty, div in zip(arm_types, arm_diverges):
                if aty is not None and not is_error_type(aty) and not div:
                    res_ty = aty
                    break
            if res_ty is None:
                for aty in arm_types:
                    if aty is not None and not is_error_type(aty):
                        res_ty = aty
                        break
            if res_ty is None:
                res_ty = UNIT_TY

        # Re-verify all non-diverging arms match res_ty
        for arm, aty, div in zip(expr.arms, arm_types, arm_diverges):
            if (
                aty is not None
                and not is_error_type(aty)
                and not is_error_type(res_ty)
                and aty != res_ty
                and not (div and isinstance(arm.body, Block) and arm.body.tail_expr is None)
            ):
                self._raise_type_mismatch(
                    res_ty,
                    aty,
                    arm.body.span,
                    message=f"match arm returns `{aty.pretty()}`, expected `{res_ty.pretty()}`",
                )

        # Maranget reachability (`W2001`) & exhaustiveness (`E2003`)
        checker = _MarangetChecker(self.enums, self.varpat_ctors)
        matrix: List[Tuple[_MPat, ...]] = []
        col_types = (scrut_ty,)
        for arm in expr.arms:
            mpat = checker.convert_pattern(arm.pattern, scrut_ty)
            row = (mpat,)
            if not checker.is_useful(matrix, row, col_types):
                self.warnings.append(
                    Diagnostic(
                        code="W2001",
                        severity="warning",
                        message="unreachable match arm shadowed by earlier patterns",
                        span=arm.span,
                    )
                )
            matrix.append(row)

        missing = checker.find_missing_witnesses(matrix, col_types)
        if missing:
            witness_str = ", ".join(w[0] for w in missing)
            raise ZcError.single(
                code="E2003",
                message=f"non-exhaustive `match` on `{scrut_ty.pretty()}`: missing pattern(s) {witness_str}",
                span=expr.span,
                hint=f"add match arm(s) covering: {witness_str}",
            )

        return self._record_expr(expr, res_ty)

    def _check_pattern(self, pat: Pattern, ty: Type) -> None:
        self.pat_types[id(pat)] = ty

        if isinstance(pat, WildcardPat):
            return

        if isinstance(pat, VarPat):
            # Disambiguate nullary constructor in scope vs variable binding!
            if isinstance(ty, OptionTy):
                if pat.name == "None":
                    self.varpat_ctors[id(pat)] = VarPatCtorInfo(
                        enum_name="Option", ctor_name="None", tag=1, is_option=True
                    )
                    return
                if pat.name == "Some":
                    raise ZcError.single(
                        code="E2002",
                        message="constructor pattern `Some` requires 1 argument: `Some(x)`",
                        span=pat.span,
                    )
            if isinstance(ty, ResultTy):
                if pat.name in ("Ok", "Err"):
                    raise ZcError.single(
                        code="E2002",
                        message=f"constructor pattern `{pat.name}` requires 1 argument: `{pat.name}(x)`",
                        span=pat.span,
                    )
            if isinstance(ty, EnumTy) and ty.name in self.enums:
                einfo = self.enums[ty.name]
                if pat.name in einfo.variant_map:
                    self._check_visibility(
                        einfo.ast_node.span.file, einfo.is_pub, "enum", einfo.name, pat.span
                    )
                    vinfo = einfo.variant_map[pat.name]
                    if len(vinfo.payload_types) != 0:
                        raise ZcError.single(
                            code="E2002",
                            message=f"variant `{ty.name}::{pat.name}` requires {len(vinfo.payload_types)} argument(s)",
                            span=pat.span,
                        )
                    self.varpat_ctors[id(pat)] = VarPatCtorInfo(
                        enum_name=ty.name,
                        ctor_name=vinfo.name,
                        tag=vinfo.tag,
                        is_option=False,
                    )
                    return
            # Otherwise: pattern variable binding
            mult = Mult.ONE if is_linear_default(ty, self.enums) else Mult.MANY
            self._bind(pat.name, ty, is_mut=False, mult=mult, span=pat.span)
            return

        if isinstance(pat, LitPat):
            if pat.kind == "bool":
                if ty != BOOL_TY:
                    raise ZcError.single(
                        code="E2002",
                        message=f"boolean pattern cannot match type `{ty.pretty()}`",
                        span=pat.span,
                    )
                return
            if pat.kind in ("int", "byte"):
                if not is_int_type(ty):
                    raise ZcError.single(
                        code="E2002",
                        message=f"integer pattern cannot match type `{ty.pretty()}`",
                        span=pat.span,
                    )
                if pat.suffix is not None and PrimTy(pat.suffix) != ty:
                    raise ZcError.single(
                        code="E2002",
                        message=f"integer pattern suffix `{pat.suffix}` mismatches `{ty.pretty()}`",
                        span=pat.span,
                    )
                if is_unsigned_int_type(ty) and isinstance(pat.value, int) and pat.value < 0:
                    raise ZcError.single(
                        code="E2002",
                        message=f"negative integer pattern cannot match `{ty.pretty()}`",
                        span=pat.span,
                    )
                return

        if isinstance(pat, RangePat):
            if not is_int_type(ty):
                raise ZcError.single(
                    code="E2002",
                    message=f"range pattern cannot match non-integer type `{ty.pretty()}`",
                    span=pat.span,
                )
            self._check_pattern(pat.start, ty)
            self._check_pattern(pat.end, ty)
            if isinstance(pat.start.value, int) and isinstance(pat.end.value, int):
                self._check_int_lit_range(pat.start.value, ty, pat.start.span)
                self._check_int_lit_range(pat.end.value, ty, pat.end.span)
                empty = (
                    pat.start.value > pat.end.value
                    if pat.inclusive
                    else pat.start.value >= pat.end.value
                )
                if empty:
                    op_s = "..=" if pat.inclusive else ".."
                    raise ZcError.single(
                        code="E2002",
                        message=f"empty range pattern `{pat.start.value}{op_s}{pat.end.value}`",
                        span=pat.span,
                    )
            return

        if isinstance(pat, TuplePat):
            if not isinstance(ty, TupleTy):
                raise ZcError.single(
                    code="E2002",
                    message=f"tuple pattern cannot match non-tuple type `{ty.pretty()}`",
                    span=pat.span,
                )
            if len(pat.elems) != len(ty.elems):
                raise ZcError.single(
                    code="E2002",
                    message=f"tuple pattern has {len(pat.elems)} element(s), expected {len(ty.elems)}",
                    span=pat.span,
                )
            for sub_p, sub_t in zip(pat.elems, ty.elems):
                self._check_pattern(sub_p, sub_t)
            return

        if isinstance(pat, CtorPat):
            if isinstance(ty, OptionTy):
                if pat.enum_name is not None and pat.enum_name != "Option":
                    raise ZcError.single(
                        code="E2002",
                        message=f"pattern `{pat.enum_name}::{pat.ctor_name}` does not match `{ty.pretty()}`",
                        span=pat.span,
                    )
                if pat.ctor_name == "Some":
                    if len(pat.args) != 1:
                        raise ZcError.single(
                            code="E2002",
                            message=f"`Some` pattern expects 1 argument, found {len(pat.args)}",
                            span=pat.span,
                        )
                    self._check_pattern(pat.args[0], ty.elem)
                    return
                if pat.ctor_name == "None":
                    if len(pat.args) != 0:
                        raise ZcError.single(
                            code="E2002",
                            message=f"`None` pattern expects 0 arguments, found {len(pat.args)}",
                            span=pat.span,
                        )
                    return
                raise ZcError.single(
                    code="E2002",
                    message=f"unknown `Option` constructor `{pat.ctor_name}`",
                    span=pat.span,
                )

            if isinstance(ty, ResultTy):
                if pat.enum_name is not None and pat.enum_name != "Result":
                    raise ZcError.single(
                        code="E2002",
                        message=f"pattern `{pat.enum_name}::{pat.ctor_name}` does not match `{ty.pretty()}`",
                        span=pat.span,
                    )
                if pat.ctor_name == "Ok":
                    if len(pat.args) != 1:
                        raise ZcError.single(
                            code="E2002",
                            message=f"`Ok` pattern expects 1 argument, found {len(pat.args)}",
                            span=pat.span,
                        )
                    self._check_pattern(pat.args[0], ty.ok)
                    return
                if pat.ctor_name == "Err":
                    if len(pat.args) != 1:
                        raise ZcError.single(
                            code="E2002",
                            message=f"`Err` pattern expects 1 argument, found {len(pat.args)}",
                            span=pat.span,
                        )
                    self._check_pattern(pat.args[0], ty.err)
                    return
                raise ZcError.single(
                    code="E2002",
                    message=f"unknown `Result` constructor `{pat.ctor_name}`",
                    span=pat.span,
                )

            if not isinstance(ty, EnumTy) or ty.name not in self.enums:
                raise ZcError.single(
                    code="E2002",
                    message=f"constructor pattern `{pat.ctor_name}` cannot match type `{ty.pretty()}`",
                    span=pat.span,
                )
            if pat.enum_name is not None and pat.enum_name != ty.name:
                raise ZcError.single(
                    code="E2002",
                    message=f"constructor `{pat.enum_name}::{pat.ctor_name}` does not match enum `{ty.name}`",
                    span=pat.span,
                )
            einfo = self.enums[ty.name]
            self._check_visibility(
                einfo.ast_node.span.file, einfo.is_pub, "enum", einfo.name, pat.span
            )
            if pat.ctor_name not in einfo.variant_map:
                raise ZcError.single(
                    code="E2002",
                    message=f"enum `{ty.name}` has no variant `{pat.ctor_name}`",
                    span=pat.span,
                )
            vinfo = einfo.variant_map[pat.ctor_name]
            if len(pat.args) != len(vinfo.payload_types):
                raise ZcError.single(
                    code="E2002",
                    message=f"variant `{ty.name}::{pat.ctor_name}` expects {len(vinfo.payload_types)} argument(s), found {len(pat.args)}",
                    span=pat.span,
                )
            for sub_p, sub_t in zip(pat.args, vinfo.payload_types):
                self._check_pattern(sub_p, sub_t)
            return

        raise ZcError.single(
            code="E2002",
            message=f"unsupported pattern `{type(pat).__name__}`",
            span=getattr(pat, "span", None),
        )

    # ------------------------------------------------------------------
    # ZC 5.0: Proof-Carrying `par for` (Farkas E5101) & `par reduce` (E5102)
    # ------------------------------------------------------------------

    @staticmethod
    def _ext_gcd(a: int, b: int) -> Tuple[int, int, int]:
        """Exact arbitrary-precision extended Euclidean algorithm: `(g, x, y)` with `g >= 0` and `a*x + b*y == g`."""
        old_r, r = a, b
        old_s, s = 1, 0
        old_t, t = 0, 1
        while r != 0:
            q = old_r // r
            old_r, r = r, old_r - q * r
            old_s, s = s, old_s - q * s
            old_t, t = t, old_t - q * t
        if old_r < 0:
            return -old_r, -old_s, -old_t
        return old_r, old_s, old_t

    def _check_par_control_flow(self, body: Block, *, construct: str) -> None:
        """Reject `return`, or `break`/`stop`/`continue`/`next` escaping `par for` / `par reduce` (`E5101`)."""

        def _walk_stmt(st: Stmt, inner_depth: int, inner_labels: Set[str]) -> None:
            if isinstance(st, ReturnStmt):
                raise ZcError.single(
                    code="E5101",
                    message=f"`return` cannot jump out of `{construct}` loop",
                    span=st.span,
                    hint=f"compute per-iteration results without early `return` inside `{construct}`",
                )
            if isinstance(st, BreakStmt):
                if st.label is not None:
                    if st.label not in inner_labels:
                        raise ZcError.single(
                            code="E5101",
                            message=f"`break`/`stop {st.label}` cannot jump out of `{construct}` loop",
                            span=st.span,
                        )
                elif inner_depth == 0:
                    raise ZcError.single(
                        code="E5101",
                        message=f"`break`/`stop` cannot jump out of `{construct}` loop",
                        span=st.span,
                    )
                return
            if isinstance(st, ContinueStmt):
                if st.label is not None:
                    if st.label not in inner_labels:
                        raise ZcError.single(
                            code="E5101",
                            message=f"`continue`/`next {st.label}` cannot jump out of `{construct}` loop",
                            span=st.span,
                        )
                elif inner_depth == 0:
                    raise ZcError.single(
                        code="E5101",
                        message=f"`continue`/`next` cannot jump out of `{construct}` loop",
                        span=st.span,
                    )
                return
            if isinstance(st, LetStmt):
                if st.init is not None:
                    _walk_expr(st.init, inner_depth, inner_labels)
            elif isinstance(st, BlockYieldStmt):
                if st.value is not None:
                    _walk_expr(st.value, inner_depth, inner_labels)
            elif isinstance(st, AssignStmt):
                _walk_expr(st.target, inner_depth, inner_labels)
                _walk_expr(st.value, inner_depth, inner_labels)
            elif isinstance(st, WhileStmt):
                for ci in st.cond_inits:
                    _walk_expr(ci.init, inner_depth, inner_labels)
                _walk_expr(st.cond, inner_depth, inner_labels)
                nl = set(inner_labels)
                if st.label is not None:
                    nl.add(st.label)
                _walk_block(st.body, inner_depth + 1, nl)
            elif isinstance(st, ForStmt):
                _walk_expr(st.start, inner_depth, inner_labels)
                _walk_expr(st.end, inner_depth, inner_labels)
                nl = set(inner_labels)
                if st.label is not None:
                    nl.add(st.label)
                _walk_block(st.body, inner_depth + 1, nl)
            elif isinstance(st, ParForStmt):
                _walk_expr(st.start, inner_depth, inner_labels)
                _walk_expr(st.end, inner_depth, inner_labels)
                # Nested par for has its own control-flow check when typechecked
            elif isinstance(st, ExprStmt):
                _walk_expr(st.expr, inner_depth, inner_labels)

        def _walk_block(blk: Block, inner_depth: int, inner_labels: Set[str]) -> None:
            for st in blk.stmts:
                _walk_stmt(st, inner_depth, inner_labels)
            if blk.tail_expr is not None:
                _walk_expr(blk.tail_expr, inner_depth, inner_labels)

        def _walk_expr(e: Expr, inner_depth: int, inner_labels: Set[str]) -> None:
            if isinstance(e, Block):
                _walk_block(e, inner_depth, inner_labels)
            elif isinstance(e, (RegionExpr, RawBlockExpr)):
                _walk_block(e.body, inner_depth, inner_labels)
            elif isinstance(e, IfExpr):
                for ci in e.cond_inits:
                    _walk_expr(ci.init, inner_depth, inner_labels)
                _walk_expr(e.cond, inner_depth, inner_labels)
                _walk_block(e.then_block, inner_depth, inner_labels)
                if e.else_branch is not None:
                    _walk_expr(e.else_branch, inner_depth, inner_labels)
            elif isinstance(e, MatchExpr):
                _walk_expr(e.scrutinee, inner_depth, inner_labels)
                for arm in e.arms:
                    _walk_expr(arm.body, inner_depth, inner_labels)
            elif isinstance(e, TernaryExpr):
                _walk_expr(e.cond, inner_depth, inner_labels)
                _walk_expr(e.then_expr, inner_depth, inner_labels)
                _walk_expr(e.else_expr, inner_depth, inner_labels)
            elif isinstance(e, BinExpr):
                _walk_expr(e.left, inner_depth, inner_labels)
                _walk_expr(e.right, inner_depth, inner_labels)
            elif isinstance(e, UnaryExpr):
                _walk_expr(e.operand, inner_depth, inner_labels)
            elif isinstance(e, CallExpr):
                _walk_expr(e.callee, inner_depth, inner_labels)
                for a in e.args:
                    _walk_expr(a, inner_depth, inner_labels)
            elif isinstance(e, IndexExpr):
                _walk_expr(e.target, inner_depth, inner_labels)
                _walk_expr(e.index, inner_depth, inner_labels)
            elif isinstance(e, FieldExpr):
                _walk_expr(e.target, inner_depth, inner_labels)
            elif isinstance(e, CastExpr):
                _walk_expr(e.expr, inner_depth, inner_labels)
            elif isinstance(e, TupleExpr):
                for el in e.elems:
                    _walk_expr(el, inner_depth, inner_labels)
            elif isinstance(e, ArrayLitExpr):
                for el in e.elems:
                    _walk_expr(el, inner_depth, inner_labels)
            elif isinstance(e, ArrayFillExpr):
                for el in e.prefix:
                    _walk_expr(el, inner_depth, inner_labels)
                for ent in e.entries:
                    _walk_expr(ent.start, inner_depth, inner_labels)
                    if ent.end is not None:
                        _walk_expr(ent.end, inner_depth, inner_labels)
                    _walk_expr(ent.value, inner_depth, inner_labels)
                if e.fill is not None:
                    _walk_expr(e.fill, inner_depth, inner_labels)
            elif isinstance(e, RangeExpr):
                _walk_expr(e.start, inner_depth, inner_labels)
                _walk_expr(e.end, inner_depth, inner_labels)
            elif isinstance(e, StructLitExpr):
                for _, fe in e.fields:
                    _walk_expr(fe, inner_depth, inner_labels)

        _walk_block(body, 0, set())

    def _extract_par_affine(
        self,
        expr: Expr,
        loop_var: str,
        local_affine: Dict[str, Optional[Tuple[int, int]]],
    ) -> Optional[Tuple[int, int]]:
        """Extract exact integer affine form `(a, b)` for `a * loop_var + b` (zero floats), or `None`."""
        if isinstance(expr, LitExpr) and expr.kind in ("int", "byte") and isinstance(expr.value, int):
            return (0, int(expr.value))
        if isinstance(expr, IdentExpr):
            if expr.name == loop_var:
                return (1, 0)
            if expr.name in local_affine:
                return local_affine[expr.name]
            if expr.name in self.consts and self.consts[expr.name].const_int is not None:
                return (0, int(self.consts[expr.name].const_int))
            return None
        if isinstance(expr, UnaryExpr):
            sub = self._extract_par_affine(expr.operand, loop_var, local_affine)
            if sub is None:
                return None
            if expr.op == "-":
                return (-sub[0], -sub[1])
            return None
        if isinstance(expr, CastExpr):
            ty = self.expr_types.get(id(expr))
            if ty is not None and is_int_type(ty):
                inner = self._extract_par_affine(expr.expr, loop_var, local_affine)
                if inner is not None and self._par_cast_keeps_apart(expr, inner):
                    return inner
            return None
        if isinstance(expr, BinExpr):
            la = self._extract_par_affine(expr.left, loop_var, local_affine)
            ra = self._extract_par_affine(expr.right, loop_var, local_affine)
            if la is None or ra is None:
                return None
            a1, b1 = la
            a2, b2 = ra
            res: Optional[Tuple[int, int]] = None
            if expr.op in ("+", "+%"):
                res = (a1 + a2, b1 + b2)
            elif expr.op in ("-", "-%"):
                res = (a1 - a2, b1 - b2)
            elif expr.op in ("*", "*%"):
                if a1 == 0:
                    res = (b1 * a2, b1 * b2)
                elif a2 == 0:
                    res = (a1 * b2, b1 * b2)
            elif expr.op == "<<" and a2 == 0 and 0 <= b2 <= 62:
                scale = 1 << b2
                res = (a1 * scale, b1 * scale)
            if res is not None and self._par_wraps_together(expr, res[0]):
                return None
            return res
        return None

    def _par_wraps_together(self, expr: BinExpr, a: int) -> bool:
        """True if wrapping may send two iterations to one index. An even stride
        `a` repeats every `2 ** (width - twos)` turns; an odd one never does."""
        if a == 0 or a % 2:
            return False
        ty = self.expr_types.get(id(expr))
        info = parse_int_prim_name(getattr(ty, "name", ""))
        if info is None or (info[0] and not expr.op.endswith("%") and expr.op != "<<"):
            return False  # signed arithmetic traps instead of wrapping
        period_bits = info[1] - ((a & -a).bit_length() - 1)
        if self._par_range is None:
            return period_bits < 48  # more turns than a program can run
        lo, hi = self._par_range
        return period_bits < 0 or hi - lo > (1 << period_bits)

    def _par_cast_keeps_apart(self, cast: CastExpr, inner: Optional[Tuple[int, int]]) -> bool:
        """True if the cast cannot send two iterations to one index: it does not
        narrow, or every value of `inner` over a written range fits the target."""
        src = self.expr_types.get(id(cast.expr))
        dst = self.expr_types.get(id(cast))
        si = parse_int_prim_name(getattr(src, "name", ""))
        di = parse_int_prim_name(getattr(dst, "name", ""))
        if si is None or di is None:
            return src == dst
        if di[1] >= si[1]:
            return True
        if inner is None or self._par_range is None:
            return False
        a, b = inner
        lo, hi = self._par_range
        ends = (a * lo + b, a * max(hi - 1, lo) + b)
        low, high = (-(1 << (di[1] - 1)), (1 << (di[1] - 1)) - 1) if di[0] else (0, (1 << di[1]) - 1)
        return low <= min(ends) and max(ends) <= high

    @staticmethod
    def _lvalue_root_and_first_index(expr: Expr) -> Tuple[Optional[str], Optional[IndexExpr]]:
        """Walk an lvalue chain to find `(root_ident_name, first_IndexExpr_on_root)`."""
        chain: List[Expr] = []
        cur: Expr = expr
        while True:
            chain.append(cur)
            if isinstance(cur, IdentExpr):
                first_idx: Optional[IndexExpr] = None
                for node in reversed(chain):
                    if isinstance(node, IndexExpr):
                        first_idx = node
                        break
                return cur.name, first_idx
            if isinstance(cur, (FieldExpr, IndexExpr)):
                cur = cur.target
                continue
            return None, None

    @staticmethod
    def _collect_bind_names(bind: LetBind) -> Set[str]:
        if isinstance(bind, IdentBind):
            return {bind.name}
        if isinstance(bind, TupleBind):
            out: Set[str] = set()
            for e in bind.elems:
                out.update(TypeChecker._collect_bind_names(e))
            return out
        return set()

    def _collect_pat_names(self, pat: Pattern) -> Set[str]:
        if isinstance(pat, VarPat):
            if id(pat) in self.varpat_ctors:
                return set()
            return {pat.name}
        if isinstance(pat, TuplePat):
            out: Set[str] = set()
            for e in pat.elems:
                out.update(self._collect_pat_names(e))
            return out
        if isinstance(pat, CtorPat):
            out = set()
            for a in pat.args:
                out.update(self._collect_pat_names(a))
            return out
        return set()

    def _find_diophantine_witness(
        self, a1: int, b1: int, a2: int, b2: int
    ) -> Optional[Tuple[int, int, int]]:
        """Exact integer Farkas / extended-GCD test for `a1*i + b1 == a2*j + b2` with `i != j`.

        Returns `None` iff Farkas/GCD proves NO integer solution exists (race-free!).
        Otherwise returns exact witness `(i_w, i_o, idx_val)` with `i_w != i_o` and
        `a1*i_w + b1 == a2*i_o + b2 == idx_val`.
        """
        c = b2 - b1
        if a1 == a2:
            s = a1
            if c % s != 0:
                return None
            delta = c // s  # i_w - i_o == delta, delta != 0
            if delta > 0:
                i_w, i_o = delta, 0
            else:
                i_w, i_o = 0, -delta
            idx_val = a1 * i_w + b1
            if idx_val < 0 and a1 > 0:
                shift = (-idx_val + a1 - 1) // a1
                i_w += shift
                i_o += shift
                idx_val = a1 * i_w + b1
            return (i_w, i_o, idx_val)

        # General case a1 != a2: solve a1*i - a2*j = c
        g, u, v = self._ext_gcd(a1, -a2)
        if c % g != 0:
            return None
        k = c // g
        i0 = u * k
        j0 = v * k
        di = a2 // g
        dj = a1 // g

        cand_ts: Set[int] = {0, 1, -1, 2, -2}
        if di != 0:
            ti = -i0 // di
            for d in range(-2, 4):
                cand_ts.add(ti + d)
        if dj != 0:
            tj = -j0 // dj
            for d in range(-2, 4):
                cand_ts.add(tj + d)
        if di != 0 and dj != 0:
            tmax = max(-i0 // di, -j0 // dj)
            tmin = min(-i0 // di, -j0 // dj)
            for d in range(-2, 4):
                cand_ts.add(tmax + d)
                cand_ts.add(tmin + d)

        best: Optional[Tuple[Tuple[int, int, int], Tuple[int, int, int]]] = None
        for t in sorted(cand_ts):
            iw = i0 + t * di
            io = j0 + t * dj
            if iw == io:
                continue
            idx_val = a1 * iw + b1
            score = (
                1 if (iw >= 0 and io >= 0 and idx_val >= 0) else 0,
                1 if (iw >= 0 and io >= 0) else 0,
                -(abs(iw) + abs(io)),
            )
            if best is None or score > best[0]:
                best = (score, (iw, io, idx_val))
        assert best is not None
        return best[1]

    def _extract_par_index_desc(
        self,
        expr: Expr,
        loop_var: str,
        local_affine: Dict[str, Optional[Tuple[int, int]]],
        local_exprs: Dict[str, Optional[Expr]],
        local_for_bounds: Dict[str, Tuple[Optional[int], Optional[Union[int, str]]]],
        local_guard_bounds: Dict[str, Set[Tuple[str, Union[int, str]]]],
        outer_names: Set[str],
        local_names: Set[str],
        start_nonneg: bool,
    ) -> Optional[Tuple[Any, ...]]:
        """Classify a `par for` index as:
        - `('affine', a, b)` for `a * i + b`
        - `('bilinear', base_key, stride_key, scale_i)` for `base + (scale_i * i) * stride + j` with `0 <= j < |scale_i|*stride`
        - `('tiled', base_key, B, S, extra_off)` for `base + (i / B) * S + (i % B) + extra_off` with `i >= 0, 0 < B <= S`
        """
        aff = self._extract_par_affine(expr, loop_var, local_affine)
        if aff is not None:
            return ("affine", aff[0], aff[1])

        def _expand(e: Expr, depth: int = 0) -> Expr:
            if depth > 8:
                return e
            if isinstance(e, CastExpr):
                ty = self.expr_types.get(id(e))
                if ty is None or (is_int_type(ty) and self._par_cast_keeps_apart(e, None)):
                    return _expand(e.expr, depth + 1)
            if isinstance(e, IdentExpr) and e.name in local_exprs and local_exprs[e.name] is not None:
                return _expand(local_exprs[e.name], depth + 1)  # type: ignore[arg-type]
            return e

        def _flatten_sum(e: Expr, sign: int = 1, depth: int = 0) -> List[Tuple[int, Expr]]:
            e = _expand(e, depth)
            if depth > 12:
                return [(sign, e)]
            if isinstance(e, BinExpr) and e.op in ("+", "+%"):
                return _flatten_sum(e.left, sign, depth + 1) + _flatten_sum(e.right, sign, depth + 1)
            if isinstance(e, BinExpr) and e.op in ("-", "-%"):
                return _flatten_sum(e.left, sign, depth + 1) + _flatten_sum(e.right, -sign, depth + 1)
            if isinstance(e, UnaryExpr) and e.op == "-":
                return _flatten_sum(e.operand, -sign, depth + 1)
            return [(sign, e)]

        def _const_val(e: Expr) -> Optional[int]:
            e = _expand(e)
            return self._eval_guard_const_int(e)

        def _is_invariant_sym(e: Expr) -> Optional[Union[int, str]]:
            e = _expand(e)
            c = self._eval_guard_const_int(e)
            if c is not None:
                return c
            if isinstance(e, IdentExpr) and e.name != loop_var and e.name not in local_names and e.name in outer_names:
                return e.name
            return None

        def _is_nonneg_lt_stride(j_expr: Expr, stride_sym: Union[int, str]) -> bool:
            je = _expand(j_expr)
            jc = self._eval_guard_const_int(je)
            if jc is not None:
                if jc < 0:
                    return False
                if isinstance(stride_sym, int):
                    return jc < stride_sym
                if isinstance(stride_sym, str):
                    # Check if guarded `stride > jc` or `stride >= jc + 1`
                    sb = self._lookup(stride_sym)
                    if sb is not None:
                        cb = self._branch_guards.const_bounds.get(sb.var_id)
                        if cb is not None and cb[0] is not None and cb[0] > jc:
                            return True
                    for op_g, rhs_g in local_guard_bounds.get(stride_sym, ()):
                        if isinstance(rhs_g, int):
                            if op_g == ">" and rhs_g >= jc:
                                return True
                            if op_g == ">=" and rhs_g > jc:
                                return True
                    return False
            if isinstance(je, IdentExpr):
                jname = je.name
                # Check inner `for j in 0..stride` bounds
                fb = local_for_bounds.get(jname)
                if fb is not None:
                    lo_v, hi_v = fb
                    if lo_v is not None and lo_v >= 0:
                        if hi_v == stride_sym:
                            return True
                        if isinstance(hi_v, int) and isinstance(stride_sym, int) and hi_v <= stride_sym:
                            return True
                # Check guard bounds `0 <= j && j < stride` (or unsigned `j` + `j < stride`)
                j_bind = self._lookup(jname)
                j_nonneg = (
                    j_bind is not None
                    and isinstance(j_bind.ty, PrimTy)
                    and j_bind.ty.name.startswith("u")
                )
                j_lt_stride = False
                for op_g, rhs_g in local_guard_bounds.get(jname, ()):
                    if op_g == ">=" and isinstance(rhs_g, int) and rhs_g >= 0:
                        j_nonneg = True
                    elif op_g == ">" and isinstance(rhs_g, int) and rhs_g >= -1:
                        j_nonneg = True
                    elif op_g == "<" and rhs_g == stride_sym:
                        j_lt_stride = True
                    elif op_g == "<" and isinstance(rhs_g, int) and isinstance(stride_sym, int) and rhs_g <= stride_sym:
                        j_lt_stride = True
                    elif op_g == "<=" and isinstance(rhs_g, int) and isinstance(stride_sym, int) and rhs_g < stride_sym:
                        j_lt_stride = True
                if j_nonneg and j_lt_stride:
                    return True
            return False

        terms = _flatten_sum(expr)

        # Pattern 1: Tiled `(i / B) * S + (i % B) + base + c` (`start_nonneg` and `0 < B <= S`)
        if start_nonneg:
            tile_q: Optional[Tuple[int, int]] = None  # (B, S)
            tile_r: Optional[int] = None  # B
            const_off = 0
            base_syms: List[str] = []
            tiled_ok = True
            for sgn, t in terms:
                c = _const_val(t)
                if c is not None:
                    const_off += sgn * c
                    continue
                if sgn == 1 and isinstance(t, BinExpr) and t.op in ("*", "*%"):
                    tl = _expand(t.left)
                    tr = _expand(t.right)
                    q_side, s_side = None, None
                    if isinstance(tl, BinExpr) and tl.op == "/":
                        q_side, s_side = tl, tr
                    elif isinstance(tr, BinExpr) and tr.op == "/":
                        q_side, s_side = tr, tl
                    if q_side is not None and s_side is not None:
                        ql = _expand(q_side.left)
                        qb = _const_val(q_side.right)
                        sv = _const_val(s_side)
                        if isinstance(ql, IdentExpr) and ql.name == loop_var and qb is not None and sv is not None and qb > 0 and sv >= qb:
                            if tile_q is None:
                                tile_q = (qb, sv)
                                continue
                if sgn == 1 and isinstance(t, BinExpr) and t.op == "%":
                    rl = _expand(t.left)
                    rb = _const_val(t.right)
                    if isinstance(rl, IdentExpr) and rl.name == loop_var and rb is not None and rb > 0:
                        if tile_r is None:
                            tile_r = rb
                            continue
                inv = _is_invariant_sym(t)
                if isinstance(inv, str):
                    base_syms.append(f"{'+' if sgn > 0 else '-'}{inv}")
                    continue
                tiled_ok = False
                break
            if tiled_ok and tile_q is not None and tile_r is not None and tile_q[0] == tile_r:
                base_key = "|".join(sorted(base_syms))
                return ("tiled", base_key, tile_q[0], tile_q[1], const_off)

        # Pattern 2: Bilinear `base + (scale_i * i) * stride + j` with `0 <= j < stride`
        mul_stride: Optional[Tuple[Union[int, str], int]] = None  # (stride_sym, scale_i)
        rem_terms: List[Tuple[int, Expr]] = []
        for sgn, t in terms:
            matched_mul = False
            if isinstance(t, BinExpr) and t.op in ("*", "*%"):
                tl = _expand(t.left)
                tr = _expand(t.right)
                la = self._extract_par_affine(tl, loop_var, local_affine)
                ra = self._extract_par_affine(tr, loop_var, local_affine)
                if la is not None and la[0] != 0 and la[1] == 0:
                    s_sym = _is_invariant_sym(tr)
                    if isinstance(s_sym, int) and self._par_wraps_together(t, la[0] * s_sym):
                        return None
                    if s_sym is not None and (not isinstance(s_sym, int) or s_sym > 0):
                        if mul_stride is None:
                            mul_stride = (s_sym, sgn * la[0])
                            matched_mul = True
                elif ra is not None and ra[0] != 0 and ra[1] == 0:
                    s_sym = _is_invariant_sym(tl)
                    if isinstance(s_sym, int) and self._par_wraps_together(t, ra[0] * s_sym):
                        return None
                    if s_sym is not None and (not isinstance(s_sym, int) or s_sym > 0):
                        if mul_stride is None:
                            mul_stride = (s_sym, sgn * ra[0])
                            matched_mul = True
            if not matched_mul:
                rem_terms.append((sgn, t))

        if mul_stride is not None:
            stride_sym, scale_i = mul_stride
            if abs(scale_i) == 1:
                if not rem_terms:
                    # `i * stride` alone (j == 0): valid if stride > 0 (or guarded)
                    if isinstance(stride_sym, int) and stride_sym > 0:
                        return ("bilinear", "", stride_sym, scale_i)
                    if _is_nonneg_lt_stride(LitExpr(kind="int", value=0, suffix=None, span=expr.span), stride_sym):
                        return ("bilinear", "", stride_sym, scale_i)
                elif len(rem_terms) == 1 and rem_terms[0][0] == 1:
                    if _is_nonneg_lt_stride(rem_terms[0][1], stride_sym):
                        return ("bilinear", "", stride_sym, scale_i)
                else:
                    # Try splitting `base_invariants + j` where exactly one term is `j` with `0 <= j < stride`
                    j_candidates = [
                        idx_k for idx_k, (sg, tm) in enumerate(rem_terms)
                        if sg == 1 and _is_nonneg_lt_stride(tm, stride_sym)
                    ]
                    for jk in j_candidates:
                        other_syms: List[str] = []
                        all_inv = True
                        for idx_k, (sg, tm) in enumerate(rem_terms):
                            if idx_k == jk:
                                continue
                            inv = _is_invariant_sym(tm)
                            if inv is None:
                                all_inv = False
                                break
                            other_syms.append(f"{'+' if sg > 0 else '-'}{inv}")
                        if all_inv:
                            return ("bilinear", "|".join(sorted(other_syms)), stride_sym, scale_i)

        # `a * i + b + h - k`, where `h` and `k` hold one value for the whole loop
        a = b = 0
        syms: List[Tuple[int, str]] = []
        for sgn, t in terms:
            part = self._extract_par_affine(t, loop_var, local_affine)
            if part is not None:
                a, b = a + sgn * part[0], b + sgn * part[1]
                continue
            inv = _is_invariant_sym(t)
            if not isinstance(inv, str):
                return None
            syms.append((sgn, inv))
        return ("offset", a, b, tuple(sorted(syms))) if syms else None

    def _verify_par_body_accesses(
        self,
        body: Block,
        *,
        loop_var: str,
        outer_names: Set[str],
        allow_array_writes: bool,
        construct: str,
        start_nonneg: bool = False,
        is_gpu: bool = False,
    ) -> None:
        """Verify data-race freedom of `par for` (exact Farkas/Bilinear/Tiled test) or `par reduce` (strict purity)."""
        # Access entries: (arr_name, is_write, desc_or_none, span)
        accesses: List[Tuple[str, bool, Optional[Tuple[Any, ...]], SourceSpan]] = []
        write_index_ids: Set[int] = set()
        # Conservative map of local variables that alias an outer buffer (even after reassignment)
        local_outer_aliases: Dict[str, str] = {}

        def _expr_outer_alias_root(
            ex: Optional[Expr],
            lnames: Set[str],
            lexprs: Dict[str, Optional[Expr]],
            seen: Optional[Set[str]] = None,
        ) -> Optional[str]:
            if ex is None:
                return None
            cur: Expr = ex
            while isinstance(cur, SubSliceExpr):
                cur = cur.target
            r, _ = self._lvalue_root_and_first_index(cur)
            if r is None:
                return None
            if r not in lnames and r in outer_names:
                return self._canonical_buffer_root(r)
            if r in local_outer_aliases:
                return local_outer_aliases[r]
            if r in lnames:
                vis = set(seen) if seen is not None else set()
                if r in vis:
                    return None
                vis.add(r)
                return _expr_outer_alias_root(lexprs.get(r), lnames, lexprs, vis)
            return None

        def _resolve_par_root(
            r: Optional[str],
            lnames: Set[str],
            lexprs: Dict[str, Optional[Expr]],
        ) -> Tuple[Optional[str], bool]:
            if r is None:
                return (None, False)
            if r not in lnames and r in outer_names:
                b_out = self._lookup(r)
                has_off = b_out is not None and b_out.var_id in self._slice_alias_has_offset
                return (self._canonical_buffer_root(r), has_off)
            if r in lnames:
                alias_r = _expr_outer_alias_root(lexprs.get(r), lnames, lexprs)
                if alias_r is not None:
                    return (alias_r, True)
                if r in local_outer_aliases:
                    return (local_outer_aliases[r], True)
            return (None, False)

        def _extract_local_guards(
            cond: Expr,
            gb: Dict[str, Set[Tuple[str, Union[int, str]]]],
        ) -> None:
            def _rec(op: str, l: Expr, r: Expr) -> None:
                if op == ">":
                    op, l, r = "<", r, l
                elif op == ">=":
                    op, l, r = "<=", r, l
                lc = self._eval_guard_const_int(l)
                rc = self._eval_guard_const_int(r)
                if isinstance(l, IdentExpr):
                    if rc is not None:
                        gb.setdefault(l.name, set()).add((op, rc))
                    elif isinstance(r, IdentExpr):
                        gb.setdefault(l.name, set()).add((op, r.name))
                if isinstance(r, IdentExpr):
                    inv_op = {"<": ">", "<=": ">=", "==": "==", "!=": "!="}.get(op)
                    if inv_op is not None:
                        if lc is not None:
                            gb.setdefault(r.name, set()).add((inv_op, lc))
                        elif isinstance(l, IdentExpr):
                            gb.setdefault(r.name, set()).add((inv_op, l.name))

            if isinstance(cond, BinExpr):
                if cond.op == "&&":
                    _extract_local_guards(cond.left, gb)
                    _extract_local_guards(cond.right, gb)
                elif cond.op in ("<", "<=", ">", ">=", "==", "!="):
                    _rec(cond.op, cond.left, cond.right)
            elif isinstance(cond, ChainedCmpExpr):
                for lhs_e, op, rhs_e in zip(cond.operands, cond.ops, cond.operands[1:]):
                    _rec(op, lhs_e, rhs_e)

        def _walk_block(
            blk: Block,
            local_names: Set[str],
            local_affine: Dict[str, Optional[Tuple[int, int]]],
            local_exprs: Dict[str, Optional[Expr]],
            local_for_bounds: Dict[str, Tuple[Optional[int], Optional[Union[int, str]]]],
            local_guard_bounds: Dict[str, Set[Tuple[str, Union[int, str]]]],
        ) -> None:
            cur_locals = set(local_names)
            cur_aff = dict(local_affine)
            cur_exprs = dict(local_exprs)
            cur_fb = dict(local_for_bounds)
            cur_gb = {k: set(v) for k, v in local_guard_bounds.items()}
            for st in blk.stmts:
                _walk_stmt(st, cur_locals, cur_aff, cur_exprs, cur_fb, cur_gb)
            if blk.tail_expr is not None:
                _walk_expr(blk.tail_expr, cur_locals, cur_aff, cur_exprs, cur_fb, cur_gb)

        def _walk_stmt(
            st: Stmt,
            local_names: Set[str],
            local_affine: Dict[str, Optional[Tuple[int, int]]],
            local_exprs: Dict[str, Optional[Expr]],
            local_for_bounds: Dict[str, Tuple[Optional[int], Optional[Union[int, str]]]],
            local_guard_bounds: Dict[str, Set[Tuple[str, Union[int, str]]]],
        ) -> None:
            if isinstance(st, LetStmt):
                if st.init is not None:
                    _walk_expr(st.init, local_names, local_affine, local_exprs, local_for_bounds, local_guard_bounds)
                bnames = self._collect_bind_names(st.bind)
                if isinstance(st.bind, IdentBind) and st.init is not None:
                    aff = self._extract_par_affine(st.init, loop_var, local_affine)
                    local_affine[st.bind.name] = aff
                    local_exprs[st.bind.name] = st.init
                    ar = _expr_outer_alias_root(st.init, local_names, local_exprs)
                    if ar is not None:
                        local_outer_aliases[st.bind.name] = ar
                else:
                    for bn in bnames:
                        local_affine[bn] = None
                        local_exprs[bn] = None
                local_names.update(bnames)
                return

            if isinstance(st, BlockYieldStmt):
                if st.value is not None:
                    _walk_expr(st.value, local_names, local_affine, local_exprs, local_for_bounds, local_guard_bounds)
                return

            if isinstance(st, AssignStmt):
                root, first_idx = self._lvalue_root_and_first_index(st.target)
                eff_root, via_local_alias = _resolve_par_root(root, local_names, local_exprs)
                if eff_root is not None and (not via_local_alias or first_idx is not None):
                    if not allow_array_writes:
                        raise ZcError.single(
                            code="E5101",
                            message=(
                                f"data race in `{construct}`: reduction body must be pure and "
                                f"cannot mutate outer variable `{eff_root}`"
                            ),
                            span=st.span,
                            hint="compute each iteration's contribution purely without mutating outer state",
                        )
                    if first_idx is None:
                        op_hint = st.op if st.op in ("+", "*", "^") else "+"
                        raise ZcError.single(
                            code="E5101",
                            message=(
                                f"data race in `par for`: cannot mutate outer scalar variable `{eff_root}` "
                                "across parallel iterations"
                            ),
                            span=st.span,
                            hint=f"use `par reduce({op_hint}) {loop_var} in ... {{ ... }}` for deterministic parallel reduction",
                        )
                    # Array/slice element write on outer buffer `eff_root[idx]`
                    # If accessed through a local slice alias `mut s := outer[..]`, conservatively treat index as non-affine!
                    desc = None if via_local_alias else self._extract_par_index_desc(
                        first_idx.index,
                        loop_var,
                        local_affine,
                        local_exprs,
                        local_for_bounds,
                        local_guard_bounds,
                        outer_names,
                        local_names,
                        start_nonneg,
                    )
                    accesses.append((eff_root, True, desc, st.span))
                    write_index_ids.add(id(first_idx))
                    # Walk sub-expressions inside target index (e.g. `idx[i]` in `a[idx[i]] = 1`)
                    _walk_expr(first_idx.index, local_names, local_affine, local_exprs, local_for_bounds, local_guard_bounds)
                    _walk_expr(st.value, local_names, local_affine, local_exprs, local_for_bounds, local_guard_bounds)
                    return

                # Track local slice reassignment to an outer buffer alias
                if root is not None and first_idx is None and root in local_names:
                    ar2 = _expr_outer_alias_root(st.value, local_names, local_exprs)
                    if ar2 is not None:
                        local_outer_aliases[root] = ar2
                # Local variable mutation inside loop body: invalidate its affine/expr alias
                if root is not None and root in local_affine:
                    local_affine[root] = None
                if root is not None and root in local_exprs:
                    local_exprs[root] = None
                if root is not None and root in local_guard_bounds:
                    local_guard_bounds.pop(root, None)
                _walk_expr(st.target, local_names, local_affine, local_exprs, local_for_bounds, local_guard_bounds)
                _walk_expr(st.value, local_names, local_affine, local_exprs, local_for_bounds, local_guard_bounds)
                return

            if isinstance(st, WhileStmt):
                wl = set(local_names)
                wa = dict(local_affine)
                we = dict(local_exprs)
                wfb = dict(local_for_bounds)
                wgb = {k: set(v) for k, v in local_guard_bounds.items()}
                for ci in st.cond_inits:
                    _walk_expr(ci.init, wl, wa, we, wfb, wgb)
                    if ci.is_decl:
                        wl.add(ci.name)
                        wa[ci.name] = None
                        we[ci.name] = None
                    elif ci.name not in wl and ci.name in outer_names:
                        raise ZcError.single(
                            code="E5101",
                            message=f"data race in `{construct}`: cannot mutate outer variable `{ci.name}`",
                            span=ci.span,
                        )
                _walk_expr(st.cond, wl, wa, we, wfb, wgb)
                _extract_local_guards(st.cond, wgb)
                _walk_block(st.body, wl, wa, we, wfb, wgb)
                return

            if isinstance(st, ForStmt):
                _walk_expr(st.start, local_names, local_affine, local_exprs, local_for_bounds, local_guard_bounds)
                _walk_expr(st.end, local_names, local_affine, local_exprs, local_for_bounds, local_guard_bounds)
                fl = set(local_names) | {st.var}
                fa = dict(local_affine)
                fa[st.var] = None
                fe = dict(local_exprs)
                fe[st.var] = None
                ffb = dict(local_for_bounds)
                lo_c = self._eval_guard_const_int(st.start)
                hi_sym: Optional[Union[int, str]] = self._eval_guard_const_int(st.end)
                if hi_sym is not None and st.inclusive:
                    hi_sym = hi_sym + 1
                elif hi_sym is None and not st.inclusive and isinstance(st.end, IdentExpr) and st.end.name in outer_names and st.end.name not in local_names:
                    hi_sym = st.end.name
                elif (
                    hi_sym is None
                    and st.inclusive
                    and isinstance(st.end, BinExpr)
                    and st.end.op in ("-", "-%")
                    and isinstance(st.end.left, IdentExpr)
                    and st.end.left.name in outer_names
                    and st.end.left.name not in local_names
                    and self._eval_guard_const_int(st.end.right) == 1
                ):
                    hi_sym = st.end.left.name
                ffb[st.var] = (lo_c, hi_sym)
                _walk_block(st.body, fl, fa, fe, ffb, local_guard_bounds)
                return

            if isinstance(st, ParForStmt):
                _walk_expr(st.start, local_names, local_affine, local_exprs, local_for_bounds, local_guard_bounds)
                _walk_expr(st.end, local_names, local_affine, local_exprs, local_for_bounds, local_guard_bounds)
                fl = set(local_names) | {st.var}
                fa = dict(local_affine)
                fa[st.var] = None
                fe = dict(local_exprs)
                fe[st.var] = None
                _walk_block(st.body, fl, fa, fe, local_for_bounds, local_guard_bounds)
                return

            if isinstance(st, ExprStmt):
                _walk_expr(st.expr, local_names, local_affine, local_exprs, local_for_bounds, local_guard_bounds)
                return

            if isinstance(st, ReturnStmt) and st.value is not None:
                _walk_expr(st.value, local_names, local_affine, local_exprs, local_for_bounds, local_guard_bounds)
                return

            # A deferred or ghost block writes like any other; a table scan binds its variable.
            if isinstance(st, (DeferStmt, GhostStmt)):
                _walk_block(st.body, local_names, local_affine, local_exprs, local_for_bounds, local_guard_bounds)
                return

            if isinstance(st, ForEachStmt):
                _walk_expr(st.iterable, local_names, local_affine, local_exprs, local_for_bounds, local_guard_bounds)
                el = set(local_names) | {st.var}
                ea = dict(local_affine)
                ea[st.var] = None
                ee = dict(local_exprs)
                ee[st.var] = None
                _walk_block(st.body, el, ea, ee, local_for_bounds, local_guard_bounds)

        def _walk_expr(
            e: Expr,
            local_names: Set[str],
            local_affine: Dict[str, Optional[Tuple[int, int]]],
            local_exprs: Dict[str, Optional[Expr]],
            local_for_bounds: Dict[str, Tuple[Optional[int], Optional[Union[int, str]]]],
            local_guard_bounds: Dict[str, Set[Tuple[str, Union[int, str]]]],
        ) -> None:
            if isinstance(e, IndexExpr):
                if id(e) not in write_index_ids:
                    root, _ = self._lvalue_root_and_first_index(e.target)
                    eff_root, via_local_alias = _resolve_par_root(root, local_names, local_exprs)
                    if eff_root is not None:
                        desc = None if via_local_alias else self._extract_par_index_desc(
                            e.index,
                            loop_var,
                            local_affine,
                            local_exprs,
                            local_for_bounds,
                            local_guard_bounds,
                            outer_names,
                            local_names,
                            start_nonneg,
                        )
                        accesses.append((eff_root, False, desc, e.span))
                _walk_expr(e.target, local_names, local_affine, local_exprs, local_for_bounds, local_guard_bounds)
                _walk_expr(e.index, local_names, local_affine, local_exprs, local_for_bounds, local_guard_bounds)
                return
            if isinstance(e, CallExpr):
                ct = self.call_targets.get(id(e))
                # Reject mutating builtins (`push`, `pop`, `send`, `recv`, `try_recv`) on outer vars / aliases
                if ct is not None and ct.kind == "builtin" and ct.name in ("push", "pop", "send", "recv", "try_recv"):
                    if e.args:
                        arg_root, _ = self._lvalue_root_and_first_index(e.args[0])
                        eff_arg, _ = _resolve_par_root(arg_root, local_names, local_exprs)
                        if eff_arg is not None:
                            raise ZcError.single(
                                code="E5101",
                                message=(
                                    f"data race in `{construct}`: cannot call `{ct.name}` on outer "
                                    f"variable `{eff_arg}` across parallel iterations"
                                ),
                                span=e.span,
                            )
                # Reject `extern`, `closure`, and `local` callable invocations inside `par for` / `par reduce`
                if ct is not None and ct.kind in ("extern", "closure", "local"):
                    raise ZcError.single(
                        code="E5101",
                        message=(
                            f"data race in `{construct}`: cannot invoke `{ct.kind}` `{ct.name}` "
                            "inside parallel loop (side effects / aliasing cannot be proved race-free)"
                        ),
                        span=e.span,
                    )
                # Reject `mut`/`by_ref` args; what the callee does itself is checked once all are typed
                if ct is not None and ct.kind == "fn" and ct.name in self.fns:
                    callee_info = self.fns[ct.name]
                    for pinfo, aexpr in zip(callee_info.params, e.args):
                        is_mut_param = pinfo.is_mut or pinfo.by_ref or (isinstance(pinfo.ty, SliceTy) and pinfo.ty.is_mut)
                        if is_mut_param:
                            arg_root, _ = self._lvalue_root_and_first_index(aexpr)
                            eff_arg, _ = _resolve_par_root(arg_root, local_names, local_exprs)
                            if eff_arg is None:
                                eff_arg = _expr_outer_alias_root(aexpr, local_names, local_exprs)
                            if eff_arg is not None:
                                raise ZcError.single(
                                    code="E5101",
                                    message=(
                                        f"data race in `{construct}`: cannot pass outer variable `{eff_arg}` "
                                        f"as `mut` / `&` argument to `{ct.name}` across parallel iterations"
                                    ),
                                    span=aexpr.span,
                                )
                _walk_expr(e.callee, local_names, local_affine, local_exprs, local_for_bounds, local_guard_bounds)
                for a in e.args:
                    _walk_expr(a, local_names, local_affine, local_exprs, local_for_bounds, local_guard_bounds)
                return
            if isinstance(e, Block):
                _walk_block(e, local_names, local_affine, local_exprs, local_for_bounds, local_guard_bounds)
            elif isinstance(e, RawBlockExpr):
                if not is_gpu:
                    raise ZcError.single(
                        code="E5101",
                        message=f"data race in `{construct}`: `raw {{}}` blocks are forbidden inside parallel loops",
                        span=e.span,
                    )
                _walk_block(e.body, local_names, local_affine, local_exprs, local_for_bounds, local_guard_bounds)
            elif isinstance(e, RegionExpr):
                _walk_block(e.body, local_names, local_affine, local_exprs, local_for_bounds, local_guard_bounds)
            elif isinstance(e, IfExpr):
                il = set(local_names)
                ia = dict(local_affine)
                ie = dict(local_exprs)
                ifb = dict(local_for_bounds)
                igb = {k: set(v) for k, v in local_guard_bounds.items()}
                for ci in e.cond_inits:
                    _walk_expr(ci.init, il, ia, ie, ifb, igb)
                    if ci.is_decl:
                        il.add(ci.name)
                        ia[ci.name] = None
                        ie[ci.name] = None
                    elif ci.name not in il and ci.name in outer_names:
                        raise ZcError.single(
                            code="E5101",
                            message=f"data race in `{construct}`: cannot mutate outer variable `{ci.name}`",
                            span=ci.span,
                        )
                _walk_expr(e.cond, il, ia, ie, ifb, igb)
                _extract_local_guards(e.cond, igb)
                _walk_block(e.then_block, il, ia, ie, ifb, igb)
                if e.else_branch is not None:
                    _walk_expr(e.else_branch, local_names, local_affine, local_exprs, local_for_bounds, local_guard_bounds)
            elif isinstance(e, MatchExpr):
                _walk_expr(e.scrutinee, local_names, local_affine, local_exprs, local_for_bounds, local_guard_bounds)
                for arm in e.arms:
                    al = set(local_names) | self._collect_pat_names(arm.pattern)
                    aa = dict(local_affine)
                    ae = dict(local_exprs)
                    for pn in al - local_names:
                        aa[pn] = None
                        ae[pn] = None
                    _walk_expr(arm.body, al, aa, ae, local_for_bounds, local_guard_bounds)
            elif isinstance(e, ParReduceExpr):
                _walk_expr(e.start, local_names, local_affine, local_exprs, local_for_bounds, local_guard_bounds)
                _walk_expr(e.end, local_names, local_affine, local_exprs, local_for_bounds, local_guard_bounds)
                rl = set(local_names) | {e.var}
                ra = dict(local_affine)
                ra[e.var] = None
                re_m = dict(local_exprs)
                re_m[e.var] = None
                _walk_block(e.body, rl, ra, re_m, local_for_bounds, local_guard_bounds)
            elif isinstance(e, BinExpr):
                _walk_expr(e.left, local_names, local_affine, local_exprs, local_for_bounds, local_guard_bounds)
                _walk_expr(e.right, local_names, local_affine, local_exprs, local_for_bounds, local_guard_bounds)
            elif isinstance(e, UnaryExpr):
                _walk_expr(e.operand, local_names, local_affine, local_exprs, local_for_bounds, local_guard_bounds)
            elif isinstance(e, TernaryExpr):
                _walk_expr(e.cond, local_names, local_affine, local_exprs, local_for_bounds, local_guard_bounds)
                _walk_expr(e.then_expr, local_names, local_affine, local_exprs, local_for_bounds, local_guard_bounds)
                _walk_expr(e.else_expr, local_names, local_affine, local_exprs, local_for_bounds, local_guard_bounds)
            elif isinstance(e, ChainedCmpExpr):
                for opnd in e.operands:
                    _walk_expr(opnd, local_names, local_affine, local_exprs, local_for_bounds, local_guard_bounds)
            elif isinstance(e, FieldExpr):
                _walk_expr(e.target, local_names, local_affine, local_exprs, local_for_bounds, local_guard_bounds)
            elif isinstance(e, TupleIndexExpr):
                _walk_expr(e.target, local_names, local_affine, local_exprs, local_for_bounds, local_guard_bounds)
            elif isinstance(e, CastExpr):
                _walk_expr(e.expr, local_names, local_affine, local_exprs, local_for_bounds, local_guard_bounds)
            elif isinstance(e, SubSliceExpr):
                _walk_expr(e.target, local_names, local_affine, local_exprs, local_for_bounds, local_guard_bounds)
                _walk_expr(e.start, local_names, local_affine, local_exprs, local_for_bounds, local_guard_bounds)
                _walk_expr(e.end, local_names, local_affine, local_exprs, local_for_bounds, local_guard_bounds)
            elif isinstance(e, TupleExpr):
                for el in e.elems:
                    _walk_expr(el, local_names, local_affine, local_exprs, local_for_bounds, local_guard_bounds)
            elif isinstance(e, ArrayLitExpr):
                for el in e.elems:
                    _walk_expr(el, local_names, local_affine, local_exprs, local_for_bounds, local_guard_bounds)
            elif isinstance(e, ArrayRepeatExpr):
                _walk_expr(e.value, local_names, local_affine, local_exprs, local_for_bounds, local_guard_bounds)
            elif isinstance(e, ArrayFillExpr):
                for el in e.prefix:
                    _walk_expr(el, local_names, local_affine, local_exprs, local_for_bounds, local_guard_bounds)
                for ent in e.entries:
                    _walk_expr(ent.start, local_names, local_affine, local_exprs, local_for_bounds, local_guard_bounds)
                    if ent.end is not None:
                        _walk_expr(ent.end, local_names, local_affine, local_exprs, local_for_bounds, local_guard_bounds)
                    _walk_expr(ent.value, local_names, local_affine, local_exprs, local_for_bounds, local_guard_bounds)
                if e.fill is not None:
                    _walk_expr(e.fill, local_names, local_affine, local_exprs, local_for_bounds, local_guard_bounds)
            elif isinstance(e, RangeExpr):
                _walk_expr(e.start, local_names, local_affine, local_exprs, local_for_bounds, local_guard_bounds)
                _walk_expr(e.end, local_names, local_affine, local_exprs, local_for_bounds, local_guard_bounds)
            elif isinstance(e, StructLitExpr):
                for _, fe in e.fields:
                    _walk_expr(fe, local_names, local_affine, local_exprs, local_for_bounds, local_guard_bounds)
            elif isinstance(e, TryExpr):
                _walk_expr(e.expr, local_names, local_affine, local_exprs, local_for_bounds, local_guard_bounds)
            elif isinstance(e, VarArrayNewExpr):
                _walk_expr(e.cap, local_names, local_affine, local_exprs, local_for_bounds, local_guard_bounds)
            elif isinstance(e, VarArrayLitExpr):
                for el in e.elems:
                    _walk_expr(el, local_names, local_affine, local_exprs, local_for_bounds, local_guard_bounds)
            elif isinstance(e, ParallelExpr):
                _walk_expr(e.shared, local_names, local_affine, local_exprs, local_for_bounds, local_guard_bounds)
                _walk_expr(e.left, local_names, local_affine, local_exprs, local_for_bounds, local_guard_bounds)
                _walk_expr(e.right, local_names, local_affine, local_exprs, local_for_bounds, local_guard_bounds)
            elif isinstance(e, ClosureExpr):
                cl = set(local_names) | {cp.name for cp in e.params}
                ca = dict(local_affine)
                ce = dict(local_exprs)
                for cp in e.params:
                    ca[cp.name] = None
                    ce[cp.name] = None
                _walk_expr(e.body, cl, ca, ce, local_for_bounds, local_guard_bounds)

        _walk_block(body, {loop_var}, {}, {}, {}, {})

        if not allow_array_writes:
            return

        # Group accesses by array name and run exact integer Farkas / Bilinear / Tiled check
        by_arr: Dict[str, List[Tuple[bool, Optional[Tuple[Any, ...]], SourceSpan]]] = {}
        for arr_name, is_write, desc, sp in accesses:
            by_arr.setdefault(arr_name, []).append((is_write, desc, sp))

        for arr_name, accs in by_arr.items():
            writes = [a for a in accs if a[0]]
            if not writes:
                continue  # Read-only array: always race-free!

            for is_write, desc, sp in accs:
                if desc is None:
                    kind_s = "write" if is_write else "read"
                    raise ZcError.single(
                        code="E5101",
                        message=(
                            f"cannot prove race-freedom for non-affine {kind_s} index "
                            f"`{arr_name}[...]` in `par for`"
                        ),
                        span=sp,
                        hint=(
                            f"index `{arr_name}` with affine `a * {loop_var} + b`, "
                            f"bilinear `{loop_var} * stride + j` (`0 <= j < stride`), "
                            f"or tiled `({loop_var} / B) * S + ({loop_var} % B)` (`0 < B <= S`)"
                        ),
                        kind="farkas_disjoint_write",
                        facts={"array": arr_name, "loop_var": loop_var, "access": kind_s},
                    )
                if desc[0] in ("affine", "offset") and is_write and desc[1] == 0:
                    raise ZcError.single(
                        code="E5101",
                        message=(
                            f"Farkas loop-carried dependency on `{arr_name}`: "
                            f"iteration {loop_var}=0 and {loop_var}=1 both write `{arr_name}[{desc[2]}]`"
                        ),
                        span=sp,
                        hint=f"index `{arr_name}` with a non-zero stride in `{loop_var}` or use `par reduce`",
                        kind="farkas_disjoint_write",
                        facts={
                            "array": arr_name,
                            "loop_var": loop_var,
                            "counterexample": {
                                loop_var: 0,
                                f"{loop_var}_other": 1,
                                "index": desc[2],
                            },
                        },
                    )

            # Pairwise Farkas / Bilinear / Tiled check: every write `w` vs every access `other` on `arr_name`
            for w_idx, (w_is_write, w_desc, w_sp) in enumerate(accs):
                if not w_is_write:
                    continue
                assert w_desc is not None
                for o_idx, (o_is_write, o_desc, o_sp) in enumerate(accs):
                    if o_idx == w_idx:
                        continue  # Injective in loop_var by construction
                    assert o_desc is not None
                    # Two indices with the same invariant offset differ as their affine parts do
                    w_off = w_desc[3] if w_desc[0] == "offset" else ()
                    o_off = o_desc[3] if o_desc[0] == "offset" else ()
                    if w_desc[0] in ("affine", "offset") and o_desc[0] in ("affine", "offset") and w_off == o_off:
                        a1, b1 = w_desc[1], w_desc[2]
                        a2, b2 = o_desc[1], o_desc[2]
                        if a1 == a2 and b1 == b2:
                            continue  # Same index iff i == j because a1 != 0
                        witness = self._find_diophantine_witness(a1, b1, a2, b2)
                        if witness is not None:
                            i_w, i_o, idx_val = witness
                            shift = "".join(f" {'+' if g > 0 else '-'} {n}" for g, n in w_off)
                            other_act = "writes" if o_is_write else "reads"
                            raise ZcError.single(
                                code="E5101",
                                message=(
                                    f"Farkas loop-carried dependency on `{arr_name}`: "
                                    f"iteration {loop_var}={i_w} writes `{arr_name}[{idx_val}{shift}]` while "
                                    f"iteration {loop_var}={i_o} {other_act} `{arr_name}[{idx_val}{shift}]`"
                                ),
                                span=w_sp,
                                hint="use disjoint affine index sets or sequential `for` for loop-carried recurrences",
                                kind="farkas_disjoint_write",
                                related=(
                                    RelatedSpan(
                                        o_sp,
                                        f"conflicting {other_act} at `{arr_name}[{idx_val}]`",
                                        role="conflict",
                                    ),
                                ),
                                facts={
                                    "array": arr_name,
                                    "loop_var": loop_var,
                                    "counterexample": {
                                        loop_var: i_w,
                                        f"{loop_var}_other": i_o,
                                        "index": idx_val,
                                    },
                                },
                            )
                        continue
                    if w_desc[0] == "bilinear" and o_desc[0] == "bilinear":
                        # Both belong to disjoint rows `[base + i*stride, base + (i+1)*stride)` iff same (base, stride, scale_i)
                        if w_desc == o_desc:
                            continue
                    if w_desc[0] == "tiled" and o_desc[0] == "tiled":
                        # Same injective tiling `(i / B) * S + (i % B) + c` touches the exact same slot iff i1 == i2
                        if w_desc == o_desc:
                            continue
                    other_act = "writes" if o_is_write else "reads"
                    raise ZcError.single(
                        code="E5101",
                        message=(
                            f"cannot prove disjointness between parallel write and {other_act} "
                            f"on `{arr_name}` with incompatible indexing schemes in `par for`"
                        ),
                        span=w_sp,
                        hint="use a consistent affine, bilinear (`i * stride + j` with `0 <= j < stride`), or tiled index per written array",
                        kind="farkas_disjoint_write",
                        related=(
                            RelatedSpan(
                                o_sp,
                                f"conflicting {other_act} on `{arr_name}`",
                                role="conflict",
                            ),
                        ),
                        facts={"array": arr_name, "loop_var": loop_var},
                    )

    def _current_outer_var_names(self) -> Set[str]:
        names: Set[str] = set()
        for scope in self._scopes:
            names.update(scope.keys())
        return names

    def _check_par_clause_exprs(
        self,
        exec_space: str,
        gpu_index: Optional[Expr],
        tile: Optional[Expr],
        halo: Optional[Expr],
        threads: Optional[Expr],
    ) -> Tuple[int, Optional[int]]:
        """Typecheck `par(...)` schedule clause expressions and extract optional constant `(tile, halo)`."""
        if gpu_index is not None:
            gty = self._synth_expr(gpu_index)
            if not is_int_type(gty):
                raise ZcError.single(
                    code="E2001",
                    message=f"`par(gpu[idx])` device index must be an integer, found `{gty.pretty()}`",
                    span=gpu_index.span,
                )
        tile_c = 256
        if tile is not None:
            tty = self._synth_expr(tile)
            if not is_int_type(tty):
                raise ZcError.single(
                    code="E2001",
                    message=f"`par(..., tile=...)` must be an integer, found `{tty.pretty()}`",
                    span=tile.span,
                )
            tc_val = self._eval_guard_const_int(tile)
            if tc_val is not None:
                if tc_val <= 0:
                    raise ZcError.single(
                        code="E5106",
                        message=f"GPU workgroup `tile={tc_val}` must be positive",
                        span=tile.span,
                        kind="gpu_tile_invalid",
                        facts={"tile": tc_val},
                    )
                tile_c = tc_val
        halo_c: Optional[int] = None
        if halo is not None:
            hty = self._synth_expr(halo)
            if not is_int_type(hty):
                raise ZcError.single(
                    code="E2001",
                    message=f"`par(..., halo=...)` must be an integer, found `{hty.pretty()}`",
                    span=halo.span,
                )
            hc_val = self._eval_guard_const_int(halo)
            if hc_val is not None:
                if hc_val < 0:
                    raise ZcError.single(
                        code="E5106",
                        message=f"GPU stencil `halo={hc_val}` must be non-negative",
                        span=halo.span,
                        kind="gpu_halo_invalid",
                        facts={"halo": hc_val},
                    )
                halo_c = hc_val
        if threads is not None:
            thty = self._synth_expr(threads)
            if not is_int_type(thty):
                raise ZcError.single(
                    code="E2001",
                    message=f"`par(..., threads=...)` must be an integer, found `{thty.pretty()}`",
                    span=threads.span,
                )
        _ = exec_space
        return tile_c, halo_c

    def _check_gpu_admissibility(
        self,
        node: Union[ParForStmt, ParReduceExpr],
        *,
        exec_space: str,
        tile_c: int,
        halo_c: Optional[int],
        outer_types: Dict[str, Type],
        reduce_op: Optional[str] = None,
        reduce_ty: Optional[Type] = None,
    ) -> None:
        """Wall 2 GPU admissibility (`E5105`), SRAM budget & halo check (`E5106`), and metadata extraction."""
        loop_var = node.var
        body = node.body
        uses_f64 = False
        max_elem_bytes = 4
        # arr_name -> [elem_ty, is_write, is_read, min_b, max_b]
        arr_map: Dict[str, List[Any]] = {}
        scalar_map: Dict[str, Type] = {}
        _GPU_SAFE_BUILTINS = frozenset(
            {"abs", "min", "max", "sqrt", "fma", "sin", "cos", "tan", "exp", "log", "floor", "ceil", "clamp", "len"}
        )

        def _extract_aff_const(e: Expr) -> Optional[Tuple[int, int]]:
            if isinstance(e, IdentExpr):
                return (1, 0) if e.name == loop_var else None
            if isinstance(e, LitExpr) and e.kind in ("int", "byte") and isinstance(e.value, int):
                return (0, e.value)
            if isinstance(e, CastExpr):
                return _extract_aff_const(e.expr)
            if isinstance(e, BinExpr):
                l = _extract_aff_const(e.left)
                r = _extract_aff_const(e.right)
                if l is not None and r is not None:
                    if e.op in ("+", "+%"):
                        return (l[0] + r[0], l[1] + r[1])
                    if e.op in ("-", "-%"):
                        return (l[0] - r[0], l[1] - r[1])
            return None

        def _walk_e(e: Expr, locals_s: Set[str]) -> None:
            nonlocal uses_f64, max_elem_bytes
            ety = self.expr_types.get(id(e))
            if ety == F64_TY:
                uses_f64 = True
                max_elem_bytes = max(max_elem_bytes, 8)
            elif ety is not None:
                eb = c_size_estimate(ety, self.enums, self.structs)
                if eb in (4, 8):
                    max_elem_bytes = max(max_elem_bytes, eb)

            if isinstance(e, (RawBlockExpr, RegionExpr, ParallelExpr, ClosureExpr, ChanNewExpr, VarArrayNewExpr, VarArrayLitExpr)):
                raise ZcError.single(
                    code="E5105",
                    message=f"non-GPU-safe construct `{type(e).__name__}` is forbidden inside `par({exec_space})` kernel",
                    span=e.span,
                    hint="GPU kernels only allow closed-form scalar arithmetic, affine array indexing, and structured control flow",
                    kind="gpu_inadmissible_op",
                    facts={"exec_space": exec_space, "construct": type(e).__name__},
                )
            if isinstance(e, LitExpr) and e.kind == "str":
                raise ZcError.single(
                    code="E5105",
                    message=f"string literal is forbidden inside `par({exec_space})` GPU kernel",
                    span=e.span,
                    kind="gpu_inadmissible_op",
                    facts={"exec_space": exec_space},
                )
            if isinstance(e, CallExpr):
                ct = self.call_targets.get(id(e))
                if ct is not None:
                    if ct.kind == "extern":
                        raise ZcError.single(
                            code="E5105",
                            message=f"host `extern \"C\"` call `{ct.name}` is forbidden inside `par({exec_space})` GPU kernel",
                            span=e.span,
                            kind="gpu_inadmissible_op",
                            facts={"exec_space": exec_space, "callee": ct.name},
                        )
                    if ct.kind == "builtin" and ct.name not in _GPU_SAFE_BUILTINS:
                        raise ZcError.single(
                            code="E5105",
                            message=f"host builtin `{ct.name}` is forbidden inside `par({exec_space})` GPU kernel",
                            span=e.span,
                            kind="gpu_inadmissible_op",
                            facts={"exec_space": exec_space, "callee": ct.name},
                        )
                    if ct.kind == "fn":
                        # Check for recursion (direct or calling enclosing fn)
                        if ct.name == self._current_fn_name:
                            raise ZcError.single(
                                code="E5105",
                                message=f"recursive call `{ct.name}` is forbidden inside `par({exec_space})` GPU kernel",
                                span=e.span,
                                kind="gpu_inadmissible_op",
                                facts={"exec_space": exec_space, "callee": ct.name},
                            )
                        # Check if callee body calls itself or externs
                        callee_finfo = self.fns.get(ct.name)
                        if callee_finfo is not None:
                            _check_callee_gpu_safe(callee_finfo.ast_node, {ct.name}, e.span)
                for a in e.args:
                    _walk_e(a, locals_s)
                return
            if isinstance(e, IndexExpr):
                if isinstance(e.target, IdentExpr) and e.target.name not in locals_s and e.target.name in outer_types:
                    aname = e.target.name
                    oty = outer_types[aname]
                    if isinstance(oty, (FixedArrayTy, VarArrayTy, SliceTy)):
                        elem_t = oty.elem
                        if elem_t == F64_TY:
                            uses_f64 = True
                        aff = _extract_aff_const(e.index)
                        b_off = aff[1] if aff is not None else 0
                        rec = arr_map.setdefault(aname, [elem_t, False, False, 0, 0])
                        rec[2] = True  # is_read
                        rec[3] = min(rec[3], b_off)
                        rec[4] = max(rec[4], b_off)
                _walk_e(e.index, locals_s)
                return
            if isinstance(e, IdentExpr):
                if e.name not in locals_s and e.name != loop_var and e.name in outer_types:
                    oty = outer_types[e.name]
                    if is_scalar(oty):
                        scalar_map[e.name] = oty
                        if oty == F64_TY:
                            uses_f64 = True
                return
            if isinstance(e, BinExpr):
                _walk_e(e.left, locals_s)
                _walk_e(e.right, locals_s)
            elif isinstance(e, UnaryExpr):
                _walk_e(e.operand, locals_s)
            elif isinstance(e, CastExpr):
                _walk_e(e.expr, locals_s)
            elif isinstance(e, TernaryExpr):
                _walk_e(e.cond, locals_s)
                _walk_e(e.then_expr, locals_s)
                _walk_e(e.else_expr, locals_s)
            elif isinstance(e, ChainedCmpExpr):
                for opnd in e.operands:
                    _walk_e(opnd, locals_s)
            elif isinstance(e, IfExpr):
                _walk_e(e.cond, locals_s)
                _walk_b(e.then_block, set(locals_s))
                if isinstance(e.else_branch, Block):
                    _walk_b(e.else_branch, set(locals_s))
                elif e.else_branch is not None:
                    _walk_e(e.else_branch, locals_s)
            elif isinstance(e, Block):
                _walk_b(e, set(locals_s))
            elif isinstance(e, FieldExpr):
                _walk_e(e.target, locals_s)

        def _check_callee_gpu_safe(fdef_c: FnDef, visited: Set[str], call_span: SourceSpan) -> None:
            stack: List[Any] = [fdef_c.body]
            while stack:
                nd = stack.pop()
                if isinstance(nd, (RawBlockExpr, RegionExpr, ParallelExpr, ChanNewExpr, VarArrayNewExpr)):
                    raise ZcError.single(
                        code="E5105",
                        message=f"callee `{fdef_c.name}` contains non-GPU-safe construct `{type(nd).__name__}`",
                        span=call_span,
                        kind="gpu_inadmissible_op",
                        facts={"exec_space": exec_space, "callee": fdef_c.name},
                    )
                if isinstance(nd, CallExpr):
                    ct2 = self.call_targets.get(id(nd))
                    if ct2 is not None:
                        if ct2.kind == "extern":
                            raise ZcError.single(
                                code="E5105",
                                message=f"callee `{fdef_c.name}` calls host extern `{ct2.name}` inside GPU kernel",
                                span=call_span,
                                kind="gpu_inadmissible_op",
                                facts={"exec_space": exec_space, "callee": ct2.name},
                            )
                        if ct2.kind == "fn":
                            if ct2.name in visited:
                                raise ZcError.single(
                                    code="E5105",
                                    message=f"recursive call `{ct2.name}` is forbidden inside `par({exec_space})` GPU kernel",
                                    span=call_span,
                                    kind="gpu_inadmissible_op",
                                    facts={"exec_space": exec_space, "callee": ct2.name},
                                )
                            cf = self.fns.get(ct2.name)
                            if cf is not None:
                                _check_callee_gpu_safe(cf.ast_node, visited | {ct2.name}, call_span)
                    stack.extend(nd.args)
                elif isinstance(nd, Block):
                    stack.extend(nd.stmts)
                    if nd.tail_expr is not None:
                        stack.append(nd.tail_expr)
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
                elif isinstance(nd, (ForStmt, WhileStmt)):
                    stack.append(nd.body)
                elif isinstance(nd, BinExpr):
                    stack.append(nd.left)
                    stack.append(nd.right)
                elif isinstance(nd, UnaryExpr):
                    stack.append(nd.operand)

        def _walk_b(blk: Block, locals_s: Set[str]) -> None:
            cur_l = set(locals_s)
            for st in blk.stmts:
                if isinstance(st, LetStmt):
                    if st.init is not None:
                        _walk_e(st.init, cur_l)
                    if isinstance(st.bind, IdentBind):
                        cur_l.add(st.bind.name)
                elif isinstance(st, AssignStmt):
                    _walk_e(st.value, cur_l)
                    if isinstance(st.target, IndexExpr) and isinstance(st.target.target, IdentExpr):
                        aname = st.target.target.name
                        if aname not in cur_l and aname in outer_types:
                            oty = outer_types[aname]
                            if isinstance(oty, (FixedArrayTy, VarArrayTy, SliceTy)):
                                elem_t = oty.elem
                                if elem_t == F64_TY:
                                    uses_f64 = True
                                rec = arr_map.setdefault(aname, [elem_t, False, False, 0, 0])
                                rec[1] = True  # is_write
                                if st.op is not None:
                                    rec[2] = True
                        _walk_e(st.target.index, cur_l)
                    else:
                        _walk_e(st.target, cur_l)
                elif isinstance(st, ExprStmt):
                    _walk_e(st.expr, cur_l)
                elif isinstance(st, ForStmt):
                    _walk_e(st.start, cur_l)
                    _walk_e(st.end, cur_l)
                    _walk_b(st.body, cur_l | {st.var})
                elif isinstance(st, WhileStmt):
                    _walk_e(st.cond, cur_l)
                    _walk_b(st.body, cur_l)
            if blk.tail_expr is not None:
                _walk_e(blk.tail_expr, cur_l)

        _walk_b(body, {loop_var})
        if reduce_ty == F64_TY:
            uses_f64 = True
            max_elem_bytes = max(max_elem_bytes, 8)

        # Compute derived stencil halo = max(|min_b|, |max_b|) across read arrays
        derived_halo = 0
        for rec in arr_map.values():
            if rec[2]:  # is_read
                derived_halo = max(derived_halo, abs(rec[3]), abs(rec[4]))
        eff_halo = halo_c if halo_c is not None else derived_halo
        if halo_c is not None and derived_halo > halo_c:
            raise ZcError.single(
                code="E5106",
                message=(
                    f"GPU stencil halo mismatch: body accesses offset radius {derived_halo}, "
                    f"exceeding declared `halo={halo_c}`"
                ),
                span=node.span,
                hint=f"increase `halo={derived_halo}` in `par({exec_space}, ...)`",
                kind="gpu_halo_overflow",
                facts={"declared_halo": halo_c, "required_halo": derived_halo},
            )

        # Exact integer SRAM tile budget check (`sram_tile_fits` + `+1` bank-conflict-free odd stride)
        # WGSL budget = 16384 B, Metal = 32768 B, OpenCL = 49152 B; check against max 49152 B (and 16384 B when tile > 256)
        raw_slots = tile_c + 2 * eff_halo
        padded_slots = raw_slots + (1 if raw_slots % 2 == 0 else 0)
        sram_bytes = padded_slots * max_elem_bytes
        if sram_bytes > 49152:
            raise ZcError.single(
                code="E5106",
                message=(
                    f"GPU workgroup SRAM tile overflow: `tile={tile_c}`, `halo={eff_halo}` "
                    f"requires {sram_bytes} bytes (padded {padded_slots} x {max_elem_bytes} B), "
                    f"exceeding maximum 49152-byte workgroup SRAM budget"
                ),
                span=node.span,
                hint="reduce `tile` (e.g. `tile=256` or `tile=128`) so shared memory fits target SRAM",
                kind="gpu_sram_overflow",
                facts={
                    "tile": tile_c,
                    "halo": eff_halo,
                    "sram_bytes": sram_bytes,
                    "sram_budget_bytes": 49152,
                },
            )

        arrays_tuple = tuple(
            (aname, rec[0], bool(rec[1]), bool(rec[2]), int(rec[3]), int(rec[4]))
            for aname, rec in sorted(arr_map.items())
        )
        scalars_tuple = tuple(sorted(scalar_map.items()))
        self.gpu_loops[id(node)] = GpuLoopMeta(
            exec_space=exec_space,
            tile=tile_c,
            halo=eff_halo,
            uses_f64=uses_f64,
            arrays=arrays_tuple,
            scalars=scalars_tuple,
            reduce_op=reduce_op,
            reduce_ty=reduce_ty,
        )

    def _synth_raw_slice(self, expr: CallExpr) -> Type:
        """`raw_slice(ptr, len)`: the slice over memory the program vouches for, in `raw {}` only."""
        if self._raw_depth <= 0:
            raise ZcError.single(
                code="E2008",
                message="`raw_slice(...)` is only allowed inside a `raw { ... }` block",
                span=expr.span,
                hint="wrap `raw_slice(...)` in `raw { ... }`",
            )
        if len(expr.args) != 2:
            raise ZcError.single(
                code="E2001",
                message=f"`raw_slice` expects 2 arguments (ptr, len), found {len(expr.args)}",
                span=expr.span,
            )
        pty = self._with_extern_arg(False, lambda: self._synth_expr(expr.args[0]))
        if not isinstance(pty, PtrTy) or is_unit_or_void(pty.elem):
            raise ZcError.single(
                code="E2001",
                message=f"`raw_slice` requires a typed raw pointer `*T` (`T != void`), found `{pty.pretty()}`",
                span=expr.args[0].span,
            )
        nty = self._with_extern_arg(False, lambda: self._synth_expr(expr.args[1]))
        if not is_int_type(nty):
            raise ZcError.single(
                code="E2001",
                message=f"`raw_slice` length must be integer, found `{nty.pretty()}`",
                span=expr.args[1].span,
            )
        self.call_targets[id(expr)] = CallTargetInfo(kind="builtin", name="raw_slice")
        return self._record_expr(expr, SliceTy(pty.elem, is_mut=not pty.is_const))

    def _synth_span_computed(self, expr: CallExpr) -> Type:
        """`span_computed(len, rule, src)` from std/span: `rule` fills a block when first read."""
        rule = expr.args[1] if len(expr.args) == 3 else None
        info = self.fns.get(rule.name) if isinstance(rule, IdentExpr) else None
        want = (SliceTy(PrimTy("u8"), is_mut=True), PrimTy("u64"), SliceTy(PrimTy("u8"), is_mut=False))
        if (
            info is None
            or tuple(p.ty for p in info.params) != want
            or not is_unit_or_void(info.return_type)
            or not any(a.name == "caps" and not a.args for a in info.ast_node.attrs)
        ):
            raise ZcError.single(
                code="E2001",
                message="`span_computed(len, rule, src)` needs a named `#[caps()] fn rule(out: u8[], at: u64, src: const u8[])`",
                span=expr.span,
            )
        if "zc_span_data" not in self.extern_fns:
            raise ZcError.single(code="E2001", message='`span_computed` needs `import "std/span"`', span=expr.span)
        self._with_extern_arg(False, lambda: self._check_expr(expr.args[0], PrimTy("u64")))
        # Typed like any function value, so the capability walk follows into the rule.
        self._with_extern_arg(False, lambda: self._synth_expr(rule))
        self.fn_value_refs.pop(id(rule), None)  # the code generator wants the function itself
        self._with_extern_arg(False, lambda: self._check_expr(expr.args[2], want[2]))
        self.call_targets[id(expr)] = CallTargetInfo(kind="builtin", name="span_computed")
        return self._record_expr(expr, OpaqueTy("Span"))

    def _synth_flow_sum(self, expr: CallExpr) -> Type:
        """`flow_sum(f, rule, totals, buf)` from std/flow: the readers of `f` run `rule` on
        the lines they bring and add its totals up. 0, or -errno."""
        rule = expr.args[1] if len(expr.args) == 4 else None
        info = self.fns.get(rule.name) if isinstance(rule, IdentExpr) else None
        want = (SliceTy(PrimTy("u8"), is_mut=False), SliceTy(PrimTy("u64"), is_mut=True))
        if (
            info is None
            or tuple(p.ty for p in info.params) != want
            or not is_unit_or_void(info.return_type)
            or not any(a.name == "caps" and not a.args for a in info.ast_node.attrs)
        ):
            raise ZcError.single(
                code="E2001",
                message="`flow_sum(f, rule, totals, buf)` needs a named `#[caps()] fn rule(lines: const u8[], totals: u64[])`",
                span=expr.span,
            )
        if "zc_flow_open" not in self.extern_fns:
            raise ZcError.single(code="E2001", message='`flow_sum` needs `import "std/flow"`', span=expr.span)
        from .flow_loops import _reaches_table

        table = _reaches_table(self.prog, info.ast_node.body)
        if table is not None:
            raise ZcError.single(
                code="E5101",
                message=f"`flow_sum` runs its rule on several threads: it cannot use the table `{table}`",
                span=expr.span,
            )
        self._with_extern_arg(False, lambda: self._check_expr(expr.args[0], OpaqueTy("Flow")))
        self._with_extern_arg(False, lambda: self._synth_expr(rule))
        self.fn_value_refs.pop(id(rule), None)  # the code generator wants the function itself
        for arg, elem in ((expr.args[2], PrimTy("u64")), (expr.args[3], PrimTy("u8"))):
            ty = self._with_extern_arg(False, lambda: self._synth_expr(arg))
            if not isinstance(ty, SliceTy) or ty.elem != elem:
                raise ZcError.single(
                    code="E2001", message="`flow_sum` takes its totals and its buffer as slices", span=arg.span
                )
        self.call_targets[id(expr)] = CallTargetInfo(kind="builtin", name="flow_sum")
        return self._record_expr(expr, PrimTy("i64"))

    def _check_deterministic_fns(self) -> None:
        """Enforce `#[caps(...)]` (`E5302`) and `#[deterministic]` (`E5301`) across all callees.

        A capability is a host service: fs, net, time, env, stdin, stdout (stderr too),
        and ffi for `raw {}` and for any C function ZC does not know.
        `#[deterministic]` allows `stdout` only.
        """
        for item in self.prog.items:
            if not isinstance(item, (FnDef, PhaseDef)):
                continue
            for attr in item.attrs:
                if attr.name not in _KNOWN_ATTRS:
                    # A misspelt restriction or guarantee must not be silently ignored.
                    close = get_close_matches(attr.name, _CHECKED_ATTRS, n=1, cutoff=0.75)
                    if close:
                        self.errors.error(
                            code="E5302",
                            message=f"unknown attribute `#[{attr.name}]` on `{item.name}`; did you mean `#[{close[0]}]`?",
                            span=attr.span,
                            hint=f"write `#[{close[0]}]`, or remove the attribute",
                            kind="unknown_capability",
                            facts={"fn": item.name, "attribute": attr.name},
                        )
                if attr.name == "sandbox" and not (
                    item.name == "main" and any(a.name == "caps" for a in item.attrs)
                ):
                    self.errors.error(
                        code="E5302",
                        message=f"`#[sandbox]` goes on `main`, next to `#[caps(...)]`, not on `{item.name}`",
                        span=attr.span,
                        hint="`#[caps(...)]` on `main` says what the kernel must allow",
                        kind="capability_not_declared",
                        facts={"fn": item.name},
                    )
                if attr.name == "deterministic":
                    self._check_fn_caps(item, frozenset({"stdout"}), deterministic=True)
                elif attr.name == "caps":
                    allowed = set()
                    for arg in attr.args:
                        if arg.key is None and arg.value in CAPABILITIES:
                            allowed.add(arg.value)
                        else:
                            self.errors.error(
                                code="E5302",
                                message=f"unknown capability `{arg.value}` on `{item.name}`",
                                span=arg.span,
                                hint="capabilities are " + ", ".join(f"`{c}`" for c in CAPABILITIES),
                                kind="unknown_capability",
                                facts={"fn": item.name, "capability": str(arg.value)},
                            )
                    self._check_fn_caps(item, frozenset(allowed), deterministic=False)
        if self.path_caps:
            # `[caps]` in zc.toml: everything defined under a listed path; most specific entry wins.
            grants = sorted(self.path_caps, key=lambda g: len(g[1].parts), reverse=True)
            where: Dict[str, Optional[Tuple[str, FrozenSet[str]]]] = {}
            reported: Set[str] = set()
            for item in self.prog.items:
                if not isinstance(item, (FnDef, PhaseDef)) or item.span is None:
                    continue
                file = item.span.file
                if file not in where:
                    resolved = Path(file).resolve()
                    where[file] = next(
                        ((key, allowed) for key, root, allowed in grants if resolved == root or root in resolved.parents),
                        None,
                    )
                grant = where[file]
                if grant is not None:
                    self._check_fn_caps(item, grant[1], deterministic=False, granted_to=grant[0], reported=reported)

    def _check_fn_caps(
        self,
        root: Union[FnDef, PhaseDef],
        allowed: FrozenSet[str],
        *,
        deterministic: bool,
        granted_to: Optional[str] = None,
        reported: Optional[Set[str]] = None,
    ) -> None:
        code = "E5301" if deterministic else "E5302"
        marker = "#[deterministic]" if deterministic else "#[caps]"
        kind = "nondeterministic_effect" if deterministic else "capability_not_declared"

        if reported is None:
            reported = set()

        def report(span: SourceSpan, what: str, cap: str, callee: str, path: Tuple[str, ...], hint: str = "") -> None:
            once = cap if granted_to is None else f"{granted_to}:{cap}"
            if once in reported:
                return  # one message per missing capability is enough to fix it
            reported.add(once)
            via = " (through " + " -> ".join(f"`{n}`" for n in path) + ")" if path else ""
            if deterministic:
                message = f"{what}{via} is forbidden inside `#[deterministic]` function `{root.name}`"
                hint = hint or "inject the value as a parameter, or use the virtual clock / RNG / network of `std/sim`"
            elif granted_to is not None:
                message = (
                    f"{what}{via} needs the `{cap}` capability, which zc.toml does not grant to "
                    f"`{granted_to}` (reached from `{root.name}`)"
                )
                hint = hint or f'if you trust it, add "{cap}" to `"{granted_to}"` under `[caps]` in zc.toml'
            else:
                message = f"{what}{via} needs the `{cap}` capability, which `{root.name}` does not declare"
                hint = hint or f"add `{cap}` to `#[caps(...)]` on `{root.name}`, or do this outside it"
            self.errors.error(
                code=code,
                message=message,
                span=span,
                hint=hint,
                kind=kind,
                facts={"fn": root.name, "callee": callee, "capability": cap},
            )

        # A function value handed in from outside could do anything, so there must be none.
        finfo = self.fns.get(root.name)
        # A library may call what the program hands it: a zc.toml grant is about its own code.
        checked = finfo.params if finfo is not None and granted_to is None else ()
        for param, pinfo in zip(getattr(root, "params", ()), checked):
            if "ffi" not in allowed and self._holds_fn_value(pinfo.ty, set()):
                self.errors.error(
                    code=code,
                    message=(
                        f"`{marker}` function `{root.name}` cannot take a function value: "
                        f"what `{pinfo.name}` does cannot be checked"
                    ),
                    span=param.span,
                    hint="call a named function instead, or move the restriction to the callers",
                    kind=kind,
                    facts={"fn": root.name, "param": pinfo.name},
                )

        # (node, call in `root` that leads to it, functions on the way): errors point into `root`.
        visited: Set[str] = {root.name}
        todo: List[Tuple[Any, Optional[SourceSpan], Tuple[str, ...]]] = [(root, None, ())]  # body and contracts

        while todo:
            node, site, path = todo.pop()
            if isinstance(node, (list, tuple)):
                todo.extend((n, site, path) for n in reversed(node))
                continue
            if not is_dataclass(node) or isinstance(node, SourceSpan):
                continue
            here: Optional[SourceSpan] = site or getattr(node, "span", None)
            called: Optional[str] = None  # ZC function reached from this node
            extern: Optional[str] = None  # C function reached from this node
            if isinstance(node, RawBlockExpr) and "ffi" not in allowed:
                report(here, "a `raw { ... }` block", "ffi", "raw", path, "remove `raw {}`")
            elif isinstance(node, CallExpr):
                ct = self.call_targets.get(id(node))
                if ct is not None and ct.kind == "extern":
                    extern = ct.name
                elif ct is not None and ct.kind == "fn":
                    called = ct.name
                elif ct is not None and ct.kind in ("run_phases", "run_until_idle"):
                    if ct.kind == "run_phases" and self.run_phases_calls[id(node)].budgeted and "time" not in allowed:
                        report(here, "`run_phases_within` reads the clock", "time", "run_phases_within", path)
                    todo.extend((i.body, here, path + ("run_phases",)) for i in self.prog.items if isinstance(i, PhaseDef))
            elif isinstance(node, IdentExpr) and isinstance(self.expr_types.get(id(node)), FnTy):
                # A function used as a value may be called later: check it as well.
                if node.name in self.extern_fns:
                    extern = node.name
                else:
                    called = node.name
            if extern is not None:
                cap = _extern_capability(extern)
                if cap is not None and cap not in allowed:
                    what = f"non-deterministic ambient call `{extern}`" if deterministic else f"calling `{extern}`"
                    report(here, what, cap, extern, path)
            # Arguments first in source order, so the path reported is the first one written.
            children = [getattr(node, f.name) for f in fields(node) if f.name != "span"]
            if isinstance(node, CallExpr) and isinstance(node.callee, IdentExpr):
                children = [node.args]  # the name is the call itself, not a value
            todo.extend((c, site, path) for c in reversed(children))
            if called is not None and called in self.fns and called not in visited:
                visited.add(called)
                todo.append((self.fns[called].ast_node, here, path + (called,)))

    def _holds_fn_value(self, ty: object, seen: Set[str]) -> bool:
        if isinstance(ty, FnTy):
            return True
        if isinstance(ty, (tuple, list)):
            return any(self._holds_fn_value(t, seen) for t in ty)
        if isinstance(ty, StructTy) and ty.name in self.structs:
            if ty.name in seen:
                return False
            seen.add(ty.name)
            return any(self._holds_fn_value(f.ty, seen) for f in self.structs[ty.name].fields)
        if isinstance(ty, EnumTy) and ty.name in self.enums:
            if ty.name in seen:
                return False
            seen.add(ty.name)
            return any(self._holds_fn_value(v.payload_types, seen) for v in self.enums[ty.name].variants)
        if isinstance(ty, Type):
            return any(self._holds_fn_value(getattr(ty, f.name), seen) for f in fields(ty))
        return False

    def _check_par_effects(self) -> None:
        """What a parallel body reaches through the functions it calls, and through
        tables. Run once every function is typechecked."""
        from zclang.contract_verifier import _walk_nodes  # it imports this module

        cache: Dict[str, Optional[str]] = {}
        effects = TableEffects(self)
        for construct, node in self._par_sites.values():
            if isinstance(node, ParallelExpr):
                left, right = effects.of(node.left), effects.of(node.right)
                for one, other in ((left, right), (right, left)):
                    shared = [name for name in one.writes if name in other.uses]
                    if shared:
                        name = shared[0]
                        self._par_table_error(
                            f"data race in `parallel`: one branch changes `{name}` while the other uses it",
                            one.writes[name],
                            f"run the two one after the other, or keep `{name}` in one branch",
                        )
                        break
                continue
            for call in _walk_nodes(node):
                ct = self.call_targets.get(id(call)) if isinstance(call, CallExpr) else None
                if ct is not None and ct.kind == "fn" and ct.name in self.fns:
                    reason = self._fn_par_impurity_reason(ct.name, set(), cache)
                    if reason is not None:
                        self.errors.error(
                            code="E5101",
                            message=(
                                f"data race in `{construct}`: cannot call `{ct.name}` "
                                f"({reason}) across parallel iterations"
                            ),
                            span=call.span,
                        )
            for name, use in effects.of(node).writes.items():
                self._par_table_error(
                    f"data race in `{construct}`: every thread would change `{name}`",
                    use,
                    f"change `{name}` in a `for` outside the loop; inside it, write to an array at the loop "
                    "variable and copy afterwards",
                )

    def _par_table_error(self, message: str, use: "TableUse", hint: str) -> None:
        through = " (through " + " -> ".join(f"`{n}`" for n in use.path) + ")" if use.path else ""
        self.errors.error(code="E5101", message=f"{message}: `{use.how}`{through}", span=use.span, hint=hint)

    def _fn_par_impurity_reason(
        self, fn_name: str, visiting: Set[str], impure_fn_cache: Dict[str, Optional[str]]
    ) -> Optional[str]:
        if fn_name in impure_fn_cache:
            return impure_fn_cache[fn_name]
        if fn_name in visiting or fn_name not in self.fns:
            return None
        visiting.add(fn_name)
        fi = self.fns[fn_name]
        if any(a.name in ("memo", "memo_ring") for a in fi.attrs):
            impure_fn_cache[fn_name] = f"`#[memo]` / `#[memo_ring]` function `{fn_name}` (non-atomic static cache)"
            return impure_fn_cache[fn_name]
        reason: Optional[str] = None

        def _scan_body(n: object) -> None:
            nonlocal reason
            if reason is not None or n is None:
                return
            if isinstance(n, RawBlockExpr):
                reason = f"`raw {{}}` inside `{fn_name}`"
                return
            if isinstance(n, CallExpr):
                ct_sub = self.call_targets.get(id(n))
                if ct_sub is not None:
                    if ct_sub.kind in ("extern", "closure", "local"):
                        reason = f"`{ct_sub.kind}` call `{ct_sub.name}` inside `{fn_name}`"
                        return
                    if ct_sub.kind == "fn" and ct_sub.name in self.fns:
                        sub_r = self._fn_par_impurity_reason(ct_sub.name, visiting, impure_fn_cache)
                        if sub_r is not None:
                            reason = f"transitive call to {sub_r}"
                            return
                _scan_body(n.callee)
                for a in n.args:
                    _scan_body(a)
                return
            if isinstance(n, Block):
                for s in n.stmts:
                    _scan_body(s)
                _scan_body(n.tail_expr)
            elif isinstance(n, LetStmt):
                _scan_body(n.init)
            elif isinstance(n, AssignStmt):
                _scan_body(n.target)
                _scan_body(n.value)
            elif isinstance(n, ReturnStmt):
                _scan_body(n.value)
            elif isinstance(n, ExprStmt):
                _scan_body(n.expr)
            elif isinstance(n, IfExpr):
                for ci in n.cond_inits:
                    _scan_body(ci.init)
                _scan_body(n.cond)
                _scan_body(n.then_block)
                _scan_body(n.else_branch)
            elif isinstance(n, (WhileStmt, ForStmt, ParForStmt)):
                _scan_body(n.body)
            elif isinstance(n, BinExpr):
                _scan_body(n.left)
                _scan_body(n.right)
            elif isinstance(n, UnaryExpr):
                _scan_body(n.operand)
            elif isinstance(n, TernaryExpr):
                _scan_body(n.cond)
                _scan_body(n.then_expr)
                _scan_body(n.else_expr)
            elif isinstance(n, CastExpr):
                _scan_body(n.expr)
            elif isinstance(n, IndexExpr):
                _scan_body(n.target)
                _scan_body(n.index)
            elif isinstance(n, FieldExpr):
                _scan_body(n.target)
            elif isinstance(n, MatchExpr):
                _scan_body(n.scrutinee)
                for arm in n.arms:
                    _scan_body(arm.body)

        _scan_body(fi.ast_node.body)
        visiting.discard(fn_name)
        impure_fn_cache[fn_name] = reason
        return reason

    def _current_outer_var_types(self) -> Dict[str, Type]:
        out: Dict[str, Type] = {}
        for scope in self._scopes:
            for k, b in scope.items():
                out[k] = b.ty
        return out

    def _check_par_for_stmt(self, stmt: ParForStmt) -> None:
        idx_ty = self._unify_numeric_pair(stmt.start, stmt.end)
        tile_c, halo_c = self._check_par_clause_exprs(
            stmt.exec_space, stmt.gpu_index, stmt.tile, stmt.halo, stmt.threads
        )
        self._check_par_control_flow(stmt.body, construct="par for")
        self._par_sites[id(stmt)] = ("par for", stmt.body)
        outer_names = self._current_outer_var_names()
        outer_types = self._current_outer_var_types()
        start_c = self._eval_guard_const_int(stmt.start)
        end_c = self._eval_guard_const_int(stmt.end)
        start_nonneg = (
            (isinstance(idx_ty, PrimTy) and idx_ty.name.startswith("u"))
            or (start_c is not None and start_c >= 0)
        )
        if not start_nonneg and isinstance(stmt.start, IdentExpr):
            sb = self._lookup(stmt.start.name)
            if sb is not None:
                cb = self._branch_guards.const_bounds.get(sb.var_id)
                if cb is not None and cb[0] is not None and cb[0] >= 0:
                    start_nonneg = True
        saved_labels = self._loop_labels
        self._loop_labels = []
        self._push_scope()
        self._bind(stmt.var, idx_ty, is_mut=False, mult=Mult.MANY, span=stmt.span)
        try:
            self._check_block(stmt.body, expected=None)
        finally:
            self._pop_scope()
            self._loop_labels = saved_labels
        self._par_range = None if start_c is None or end_c is None else (start_c, end_c)
        self._verify_par_body_accesses(
            stmt.body,
            loop_var=stmt.var,
            outer_names=outer_names,
            allow_array_writes=True,
            construct="par for",
            start_nonneg=start_nonneg,
            is_gpu=stmt.exec_space in ("gpu", "gpu_idx", "gpus", "all"),
        )
        self._par_range = None
        if stmt.exec_space in ("gpu", "gpu_idx", "gpus", "all"):
            self._check_gpu_admissibility(
                stmt,
                exec_space=stmt.exec_space,
                tile_c=tile_c,
                halo_c=halo_c,
                outer_types=outer_types,
            )

    def _check_par_reduce_expr(
        self, expr: ParReduceExpr, *, expected: Optional[Type]
    ) -> Type:
        idx_ty = self._unify_numeric_pair(expr.start, expr.end)
        tile_c, halo_c = self._check_par_clause_exprs(
            expr.exec_space, expr.gpu_index, expr.tile, expr.halo, expr.threads
        )
        self._check_par_control_flow(expr.body, construct=f"par reduce({expr.op})")
        self._par_sites[id(expr)] = (f"par reduce({expr.op})", expr.body)
        outer_names = self._current_outer_var_names()
        outer_types = self._current_outer_var_types()
        saved_labels = self._loop_labels
        self._loop_labels = []
        self._push_scope()
        self._bind(expr.var, idx_ty, is_mut=False, mult=Mult.MANY, span=expr.span)
        body_exp = (
            expected
            if (
                expected is not None
                and (expected in INT_TYPES or (expr.op == "+" and is_float_type(expected)))
            )
            else None
        )
        try:
            res_ty = self._check_block(expr.body, expected=body_exp)
        finally:
            self._pop_scope()
            self._loop_labels = saved_labels

        self._verify_par_body_accesses(
            expr.body,
            loop_var=expr.var,
            outer_names=outer_names,
            allow_array_writes=False,
            construct=f"par reduce({expr.op})",
        )

        if is_float_type(res_ty):
            if expr.op == "+":
                if expected is not None and res_ty != expected:
                    raise ZcError.single(
                        code="E2001",
                        message=f"type mismatch: expected `{expected.pretty()}`, found `{res_ty.pretty()}`",
                        span=expr.span,
                    )
                if expr.exec_space in ("gpu", "gpu_idx", "gpus", "all"):
                    self._check_gpu_admissibility(
                        expr,
                        exec_space=expr.exec_space,
                        tile_c=tile_c,
                        halo_c=halo_c,
                        outer_types=outer_types,
                        reduce_op=expr.op,
                        reduce_ty=res_ty,
                    )
                return self._record_expr(expr, res_ty)
            raise ZcError.single(
                code="E5102",
                message=(
                    f"non-associative floating-point `par reduce({expr.op})` on `{res_ty.pretty()}` "
                    "breaks bit-exact determinism across thread counts; use `par reduce(+)` (canonical tree) "
                    "or exact integer/fixed-point arithmetic"
                ),
                span=expr.span,
                hint="use `par reduce(+)` for deterministic canonical-tree float sums, or exact integer/fixed-point types (`i8..i64` / `u8..u64`)",
                kind="par_reduce_nondeterministic",
                facts={"op": expr.op, "found_type": res_ty.pretty()},
            )
        if res_ty not in INT_TYPES:
            raise ZcError.single(
                code="E5102",
                message=(
                    f"`par reduce({expr.op})` requires an exact integer type (`i8..i64` / `u8..u64`) "
                    f"or `f32`/`f64` with `+`, found `{res_ty.pretty()}`"
                ),
                span=expr.span,
                kind="par_reduce_nondeterministic",
                facts={"op": expr.op, "found_type": res_ty.pretty()},
            )
        if expected is not None and res_ty != expected:
            raise ZcError.single(
                code="E2001",
                message=f"type mismatch: expected `{expected.pretty()}`, found `{res_ty.pretty()}`",
                span=expr.span,
            )
        if expr.exec_space in ("gpu", "gpu_idx", "gpus", "all"):
            self._check_gpu_admissibility(
                expr,
                exec_space=expr.exec_space,
                tile_c=tile_c,
                halo_c=halo_c,
                outer_types=outer_types,
                reduce_op=expr.op,
                reduce_ty=res_ty,
            )
        return self._record_expr(expr, res_ty)

    # ------------------------------------------------------------------
    # ZC 2.0 Relational State-Space, DBSP Views & Effect Phases
    # ------------------------------------------------------------------

    def _resolve_table_ref(self, tref: TableRef, context: str) -> Tuple[TableDefInfo, TableStateInfo]:
        if tref.table not in self.tables:
            raise ZcError.single(
                code="E5404",
                message=f"unknown table `{tref.table}` in {context}",
                span=tref.span,
                kind="unknown_table",
                facts={"table": tref.table, "context": context},
            )
        tinfo = self.tables[tref.table]
        if tref.state is None:
            if not tinfo.is_partitioned:
                return tinfo, tinfo.states[0]
            raise ZcError.single(
                code="E5404",
                message=f"partitioned table `{tinfo.name}` requires an explicit state (e.g. `{tinfo.name}.{tinfo.states[0].name}`) in {context}",
                span=tref.span,
                hint=f"available states: {', '.join(s.name for s in tinfo.states)}",
                kind="missing_table_state",
                facts={"table": tinfo.name, "available_states": [s.name for s in tinfo.states]},
            )
        if tref.state not in tinfo.state_map:
            raise ZcError.single(
                code="E5404",
                message=f"table `{tinfo.name}` has no state `{tref.state}` in {context}",
                span=tref.span,
                hint=f"available states: {', '.join(s.name for s in tinfo.states)}",
                kind="unknown_table_state",
                facts={
                    "table": tinfo.name,
                    "state": tref.state,
                    "available_states": [s.name for s in tinfo.states],
                },
            )
        return tinfo, tinfo.state_map[tref.state]

    def _collect_zc20_items(self) -> None:
        # 1. Collect `table` declarations
        for item in self.prog.items:
            if not isinstance(item, TableDef):
                continue
            if (
                item.name in self.tables
                or item.name in self.structs
                or item.name in self.enums
                or item.name in self.flags
                or item.name in self.consts
                or item.name in self.fns
            ):
                raise ZcError.single(
                    code="E2004",
                    message=f"duplicate top-level definition `{item.name}`",
                    span=item.span,
                )
            cap = 1024
            if item.capacity is not None:
                cval = self._eval_const_int_expr(item.capacity)
                if cval is None or cval <= 0:
                    raise ZcError.single(
                        code="E2001",
                        message=f"table `{item.name}` capacity must be a positive integer constant",
                        span=item.capacity.span,
                    )
                cap = int(cval)

            is_part = len(item.states) > 0
            raw_states: List[TableStateDef] = (
                list(item.states)
                if is_part
                else [TableStateDef(name="Default", columns=item.columns, span=item.span)]
            )
            state_infos: List[TableStateInfo] = []
            state_map: Dict[str, TableStateInfo] = {}
            for st_idx, sdef in enumerate(raw_states):
                if sdef.name in state_map:
                    raise ZcError.single(
                        code="E2004",
                        message=f"duplicate state `{sdef.name}` in table `{item.name}`",
                        span=sdef.span,
                    )
                col_infos: List[TableColumnInfo] = []
                col_map: Dict[str, TableColumnInfo] = {}
                for c_idx, cdef in enumerate(sdef.columns):
                    if cdef.name in col_map:
                        raise ZcError.single(
                            code="E2004",
                            message=f"duplicate column `{cdef.name}` in `{item.name}.{sdef.name}`",
                            span=cdef.span,
                        )
                    cty = self._resolve_te(cdef.type_expr, allow_void=False)
                    if contains_slice_type(cty, self.structs, self.enums) or contains_ptr_type(
                        cty, self.structs, self.enums
                    ):
                        raise ZcError.single(
                            code="E2006",
                            message=f"table column `{item.name}.{sdef.name}.{cdef.name}` cannot store raw pointer or borrowed slice `{cty.pretty()}`",
                            span=cdef.span,
                        )
                    cinfo = TableColumnInfo(
                        name=cdef.name,
                        ty=cty,
                        col_idx=c_idx,
                        attrs=cdef.attrs,
                        invariants=cdef.invariants,
                        span=cdef.span,
                    )
                    col_infos.append(cinfo)
                    col_map[cdef.name] = cinfo
                # Typecheck column & state invariants in column scope
                all_invs: List[Expr] = list(sdef.invariants)
                for ci in col_infos:
                    all_invs.extend(ci.invariants)
                if all_invs:
                    self._push_scope()
                    try:
                        for ci in col_infos:
                            self._bind(
                                ci.name,
                                ci.ty,
                                is_mut=False,
                                mult=Mult.MANY,
                                span=ci.span,
                                initialized=True,
                            )
                        for inv_e in all_invs:
                            self._check_expr(inv_e, BOOL_TY)
                    finally:
                        self._pop_scope()
                st_info = TableStateInfo(
                    name=sdef.name,
                    state_id=st_idx,
                    columns=tuple(col_infos),
                    col_map=col_map,
                    invariants=tuple(all_invs),
                    span=sdef.span,
                )
                state_infos.append(st_info)
                state_map[sdef.name] = st_info

            self.tables[item.name] = TableDefInfo(
                name=item.name,
                capacity=cap,
                is_partitioned=is_part,
                states=tuple(state_infos),
                state_map=state_map,
                ast_node=item,
                is_pub=item.is_pub,
            )

        # 2. Collect `incremental view` declarations
        for item in self.prog.items:
            if not isinstance(item, IncrementalViewDef):
                continue
            if (
                item.name in self.incremental_views
                or item.name in self.tables
                or item.name in self.fns
                or item.name in self.consts
            ):
                raise ZcError.single(
                    code="E2004",
                    message=f"duplicate top-level definition `{item.name}`",
                    span=item.span,
                )
            src_t, src_s = self._resolve_table_ref(item.source, f"incremental view `{item.name}`")
            join_t_name: Optional[str] = None
            join_s_name: Optional[str] = None
            on_l_col: Optional[str] = None
            on_r_col: Optional[str] = None
            via_t_name: Optional[str] = None
            via_s_name: Optional[str] = None
            grp_col: Optional[str] = None
            grp_ty: Optional[Type] = None
            agg_val_ty: Optional[Type] = I64_TY

            self._refuse_unused_view_clauses(item)

            if item.query_kind == "fixpoint":
                if item.via_source is None:
                    raise ZcError.single(
                        code="E5404",
                        message=f"incremental view `{item.name}` `fixpoint reach` requires a `via <EdgeTable>` clause",
                        span=item.span,
                    )
                via_t, via_s = self._resolve_table_ref(item.via_source, f"incremental view `{item.name}`")
                if len(src_s.columns) < 1 or not is_int_type(src_s.columns[0].ty):
                    raise ZcError.single(
                        code="E5404",
                        message=f"fixpoint seed table `{src_t.name}.{src_s.name}` must have an integer node ID column",
                        span=item.source.span,
                    )
                if len(via_s.columns) < 2 or not (
                    is_int_type(via_s.columns[0].ty) and is_int_type(via_s.columns[1].ty)
                ):
                    raise ZcError.single(
                        code="E5404",
                        message=f"fixpoint edge table `{via_t.name}.{via_s.name}` must have at least two integer endpoint columns `(src, dst)`",
                        span=item.via_source.span,
                    )
                via_t_name = via_t.name
                via_s_name = via_s.name
                agg_val_ty = I64_TY

            elif item.query_kind == "join":
                if item.join_source is None or item.on_expr is None:
                    raise ZcError.single(
                        code="E5404",
                        message=f"incremental view `{item.name}` `join` requires two tables and an `on a.k == b.k` clause",
                        span=item.span,
                    )
                jt, js = self._resolve_table_ref(item.join_source, f"incremental view `{item.name}`")
                join_t_name = jt.name
                join_s_name = js.name
                l_alias = item.source_alias or src_t.name
                r_alias = item.join_alias or jt.name

                # Parse equi-join `on a.k1 == b.k2`
                if not (
                    isinstance(item.on_expr, BinExpr)
                    and item.on_expr.op == "=="
                    and isinstance(item.on_expr.left, FieldExpr)
                    and isinstance(item.on_expr.right, FieldExpr)
                    and isinstance(item.on_expr.left.target, IdentExpr)
                    and isinstance(item.on_expr.right.target, IdentExpr)
                ):
                    raise ZcError.single(
                        code="E5404",
                        message=f"incremental view `{item.name}` `on` clause must be an equi-join `{l_alias}.col == {r_alias}.col`",
                        span=item.on_expr.span,
                    )
                lt_name = item.on_expr.left.target.name
                rt_name = item.on_expr.right.target.name
                if lt_name == l_alias and rt_name == r_alias:
                    on_l_col = item.on_expr.left.field
                    on_r_col = item.on_expr.right.field
                elif lt_name == r_alias and rt_name == l_alias:
                    on_l_col = item.on_expr.right.field
                    on_r_col = item.on_expr.left.field
                else:
                    raise ZcError.single(
                        code="E5404",
                        message=f"incremental view `{item.name}` `on` aliases must reference `{l_alias}` and `{r_alias}`",
                        span=item.on_expr.span,
                    )
                if on_l_col not in src_s.col_map:
                    raise ZcError.single(
                        code="E5404",
                        message=f"table `{src_t.name}.{src_s.name}` has no join key column `{on_l_col}`",
                        span=item.on_expr.span,
                    )
                if on_r_col not in js.col_map:
                    raise ZcError.single(
                        code="E5404",
                        message=f"table `{jt.name}.{js.name}` has no join key column `{on_r_col}`",
                        span=item.on_expr.span,
                    )
                if not (is_int_type(src_s.col_map[on_l_col].ty) and is_int_type(js.col_map[on_r_col].ty)):
                    raise ZcError.single(
                        code="E5404",
                        message=f"equi-join key columns `{on_l_col}` and `{on_r_col}` must have integer types",
                        span=item.on_expr.span,
                    )

                # Typecheck optional `where`, `group_by`, `agg_expr` with alias RowViews
                self._push_scope()
                try:
                    self._bind(l_alias, RowViewTy(src_t.name, src_s.name), is_mut=False, mult=Mult.MANY, span=item.source.span, initialized=True)
                    self._bind(r_alias, RowViewTy(jt.name, js.name), is_mut=False, mult=Mult.MANY, span=item.join_source.span, initialized=True)
                    if item.where_expr is not None:
                        self._check_expr(item.where_expr, BOOL_TY)
                        for term in view_where_terms(item.where_expr):
                            used = self._check_view_expr(item, term, frozenset(), {l_alias, r_alias})
                            if len(used) > 1:
                                raise ZcError.single(
                                    code="E5404",
                                    message=f"incremental view `{item.name}`: a `join` filters each side on its own; this term reads both `{l_alias}` and `{r_alias}`",
                                    span=term.span,
                                )
                finally:
                    self._pop_scope()

            else:
                # query_kind == "from"
                self._push_scope()
                try:
                    if item.source_alias is not None:
                        self._bind(
                            item.source_alias,
                            RowViewTy(src_t.name, src_s.name),
                            is_mut=False,
                            mult=Mult.MANY,
                            span=item.source.span,
                            initialized=True,
                        )
                    for ci in src_s.columns:
                        self._bind(ci.name, ci.ty, is_mut=False, mult=Mult.MANY, span=ci.span, initialized=True)
                    if item.where_expr is not None:
                        self._check_expr(item.where_expr, BOOL_TY)
                    if item.group_by_expr is not None:
                        grp_ty = self._synth_expr(item.group_by_expr)
                        if isinstance(item.group_by_expr, IdentExpr):
                            grp_col = item.group_by_expr.name
                        elif isinstance(item.group_by_expr, FieldExpr):
                            grp_col = item.group_by_expr.field
                    if item.select_expr is not None:
                        self._synth_expr(item.select_expr)
                    if item.agg_expr is not None:
                        agg_val_ty = self._synth_expr(item.agg_expr)
                    else:
                        agg_val_ty = I64_TY
                    cols = frozenset(ci.name for ci in src_s.columns)
                    rows = {item.source_alias} if item.source_alias is not None else set()
                    for part in (item.where_expr, item.group_by_expr, item.agg_expr):
                        if part is not None:
                            self._check_view_expr(item, part, cols, rows)
                    # A view adds its values and keys in an `i64`.
                    for what, part, ty in (
                        ("`group_by` key", item.group_by_expr, grp_ty),
                        (f"`{item.agg_op}` value", item.agg_expr, agg_val_ty),
                    ):
                        if part is None or ty is None or is_int_type(ty) or (what.startswith("`group") and ty == BOOL_TY):
                            continue
                        raise ZcError.single(
                            code="E5404",
                            message=f"incremental view `{item.name}`: the {what} must be an integer, not `{ty.pretty()}`",
                            span=part.span,
                        )
                finally:
                    self._pop_scope()

            self.incremental_views[item.name] = IncrementalViewInfo(
                name=item.name,
                query_kind=item.query_kind,
                source_table=src_t.name,
                source_state=src_s.name,
                source_alias=item.source_alias,
                join_table=join_t_name,
                join_state=join_s_name,
                join_alias=item.join_alias,
                on_left_col=on_l_col,
                on_right_col=on_r_col,
                via_table=via_t_name,
                via_state=via_s_name,
                group_key_col=grp_col,
                group_key_ty=grp_ty,
                agg_op=item.agg_op,
                agg_val_ty=agg_val_ty,
                ast_node=item,
                is_pub=item.is_pub,
            )

        # 3. Collect `phase` declarations
        for item in self.prog.items:
            if not isinstance(item, PhaseDef):
                continue
            if (
                item.name in self.phases
                or item.name in self.tables
                or item.name in self.incremental_views
                or item.name in self.fns
            ):
                raise ZcError.single(
                    code="E2004",
                    message=f"duplicate top-level definition `{item.name}`",
                    span=item.span,
                )
            pinfos = [self._resolve_param(p, allow_struct_by_ref=True) for p in item.params]
            exp_reads = self._expand_phase_col_refs(item.reads, item.name, "reads")
            exp_writes = self._expand_phase_col_refs(item.writes, item.name, "writes")
            exp_trans: List[Tuple[str, str, str]] = []
            for tr in item.transitions:
                if tr.table not in self.tables:
                    raise ZcError.single(
                        code="E5404",
                        message=f"unknown table `{tr.table}` in `transitions(...)` of phase `{item.name}`",
                        span=tr.span,
                    )
                tinfo = self.tables[tr.table]
                for st_nm in (tr.from_state, tr.to_state):
                    if st_nm not in tinfo.state_map:
                        raise ZcError.single(
                            code="E5404",
                            message=f"table `{tinfo.name}` has no state `{st_nm}` in `transitions(...)` of phase `{item.name}`",
                            span=tr.span,
                        )
                exp_trans.append((tr.table, tr.from_state, tr.to_state))
            every, after = 1, 0
            if item.every is not None:
                n = self._eval_const_int_expr(item.every)
                k = 0 if item.after is None else self._eval_const_int_expr(item.after)
                if n is None or k is None or not (1 <= n < 2**31 and 0 <= k < n):
                    raise ZcError.single(
                        code="E5404",
                        message=f"phase `{item.name}`: `every N after K` needs constants with 1 <= N and 0 <= K < N",
                        span=item.every.span,
                        kind="phase_rhythm",
                    )
                every, after = n, k
            self.phases[item.name] = PhaseInfo(
                every=every,
                after=after,
                optional=item.optional,
                name=item.name,
                params=tuple(pinfos),
                reads=tuple(exp_reads),
                writes=tuple(exp_writes),
                transitions=tuple(exp_trans),
                exec_space=item.exec_space,
                ast_node=item,
                is_pub=item.is_pub,
            )
            fdef = phase_as_fn(item)
            if fdef.name in self.fns:
                raise ZcError.single(
                    code="E2004",
                    message=f"`{fdef.name}` is reserved for phase `{item.name}`",
                    span=item.span,
                )
            self.fns[fdef.name] = self._resolve_fn_sig(fdef)
            self.phase_fns.append(fdef)

    def _expand_phase_col_refs(
        self, refs: Tuple[ColumnRef, ...], phase_name: str, clause: str
    ) -> List[Tuple[str, str, str]]:
        out: List[Tuple[str, str, str]] = []
        seen: Set[Tuple[str, str, str]] = set()
        for ref in refs:
            if ref.table not in self.tables:
                raise ZcError.single(
                    code="E5404",
                    message=f"unknown table `{ref.table}` in `{clause}(...)` of phase `{phase_name}`",
                    span=ref.span,
                )
            tinfo = self.tables[ref.table]
            if ref.state is None and ref.column is None:
                # Entire table `T`
                for st in tinfo.states:
                    for c in st.columns:
                        k = (tinfo.name, st.name, c.name)
                        if k not in seen:
                            seen.add(k)
                            out.append(k)
            elif ref.state is None and ref.column is not None:
                # Could be `T.State` (all columns in State) or `T.col` on flat table
                if ref.column in tinfo.state_map:
                    st = tinfo.state_map[ref.column]
                    for c in st.columns:
                        k = (tinfo.name, st.name, c.name)
                        if k not in seen:
                            seen.add(k)
                            out.append(k)
                elif not tinfo.is_partitioned and (
                    ref.column == "*" or ref.column in tinfo.states[0].col_map
                ):
                    st = tinfo.states[0]
                    cols = st.columns if ref.column == "*" else (st.col_map[ref.column],)
                    for c in cols:
                        k = (tinfo.name, st.name, c.name)
                        if k not in seen:
                            seen.add(k)
                            out.append(k)
                else:
                    raise ZcError.single(
                        code="E5404",
                        message=f"unknown state or column `{ref.column}` on table `{tinfo.name}` in `{clause}(...)` of phase `{phase_name}`",
                        span=ref.span,
                    )
            else:
                assert ref.state is not None
                if ref.state not in tinfo.state_map:
                    raise ZcError.single(
                        code="E5404",
                        message=f"table `{tinfo.name}` has no state `{ref.state}` in `{clause}(...)` of phase `{phase_name}`",
                        span=ref.span,
                    )
                st = tinfo.state_map[ref.state]
                if ref.column is None or ref.column == "*":
                    for c in st.columns:
                        k = (tinfo.name, st.name, c.name)
                        if k not in seen:
                            seen.add(k)
                            out.append(k)
                elif ref.column in st.col_map:
                    k = (tinfo.name, st.name, ref.column)
                    if k not in seen:
                        seen.add(k)
                        out.append(k)
                else:
                    raise ZcError.single(
                        code="E5404",
                        message=f"table state `{tinfo.name}.{st.name}` has no column `{ref.column}` in `{clause}(...)` of phase `{phase_name}`",
                        span=ref.span,
                    )
        return out

    def _check_phase_def(self, pdef: PhaseDef) -> None:
        pinfo = self.phases[pdef.name]
        prev_phase = self._active_phase
        prev_reads = self._active_phase_reads
        prev_writes = self._active_phase_writes
        prev_trans = self._active_phase_transitions
        prev_ret = self._current_return_type
        prev_fn = self._current_fn_name
        prev_assigned = set(self._assigned)
        prev_guards = self._branch_guards.copy()

        self._active_phase = pinfo
        self._active_phase_reads = set(pinfo.reads)
        self._active_phase_writes = set(pinfo.writes)
        self._active_phase_transitions = set(pinfo.transitions)
        self._current_return_type = UNIT_TY
        self._current_fn_name = f"phase:{pdef.name}"
        self._assigned = set()
        self._branch_guards = _BranchGuardState()
        self._push_scope()
        try:
            for p in pinfo.params:
                self._bind(
                    p.name,
                    p.ty,
                    is_mut=p.is_mut,
                    mult=p.mult or Mult.MANY,
                    span=p.ast_node.span,
                    initialized=True,
                )
            self._check_block(pdef.body, expected=None)
        finally:
            self._pop_scope()
            self._active_phase = prev_phase
            self._active_phase_reads = prev_reads
            self._active_phase_writes = prev_writes
            self._active_phase_transitions = prev_trans
            self._current_return_type = prev_ret
            self._current_fn_name = prev_fn
            self._assigned = prev_assigned
            self._branch_guards = prev_guards

    def _make_phase_clause_fix(
        self, pdef: PhaseDef, clause: str, qual_col: str
    ) -> DiagnosticFix:
        existing = pdef.reads if clause == "reads" else pdef.writes
        if existing:
            last_sp = existing[-1].span
            edit = TextEdit(
                file=last_sp.file,
                start_line=last_sp.end_line,
                start_col=last_sp.end_col,
                end_line=last_sp.end_line,
                end_col=last_sp.end_col,
                new_text=f", {qual_col}",
            )
        else:
            bsp = pdef.body.span
            edit = TextEdit(
                file=bsp.file,
                start_line=bsp.start_line,
                start_col=bsp.start_col,
                end_line=bsp.start_line,
                end_col=bsp.start_col,
                new_text=f"{clause}({qual_col}) ",
            )
        return DiagnosticFix(
            title=f"add `{qual_col}` to `{clause}(...)` of phase `{pdef.name}`",
            edits=(edit,),
            confidence="exact",
        )

    def _format_qual_col(self, table: str, state: str, col: str) -> str:
        tinfo = self.tables.get(table)
        if tinfo is not None and not tinfo.is_partitioned:
            return f"{table}.{col}"
        return f"{table}.{state}.{col}"

    def _note_fn_effect(self, kind: str, table: str, state: str, col: str) -> None:
        self._fn_table_effects.setdefault(self._current_fn_name, set()).add((kind, table, state, col))

    def _check_phase_callee_effects(self) -> None:
        """A phase declares what the functions it calls touch, not only its own body.

        Without this, `run_phases` would run two phases in parallel while one reaches
        the other's columns through a call."""
        for pdef in self.prog.items:
            if not isinstance(pdef, PhaseDef) or pdef.name not in self.phases:
                continue
            pinfo = self.phases[pdef.name]
            reads, writes = set(pinfo.reads), set(pinfo.writes)
            trans = set(pinfo.transitions)
            visited: Set[str] = set()
            structural = {t for t, _, _ in trans}
            written = {t for t, _, _ in writes} | structural
            touched = {t for t, _, _ in reads} | written
            views: Set[str] = set()
            extern = raw = False
            # (node, call written in the phase that leads to it)
            whole: Set[str] = set()
            todo: List[Tuple[Any, Optional[SourceSpan]]] = [(pdef.body, None)]
            while todo:
                node, site = todo.pop()
                if isinstance(node, (list, tuple)):
                    todo.extend((n, site) for n in reversed(node))
                    continue
                if not is_dataclass(node) or isinstance(node, SourceSpan):
                    continue
                called: Optional[str] = None
                if isinstance(node, RawBlockExpr):
                    raw = True
                elif isinstance(node, ForEachStmt) and id(node) in self.for_each_info:
                    touched.add(self.for_each_info[id(node)].table_name)
                if isinstance(node, CallExpr):
                    ct = self.call_targets.get(id(node))
                    if ct is not None and ct.kind == "fn":
                        called = ct.name
                    elif ct is not None and ct.kind == "extern":
                        extern = True
                    elif ct is not None and ct.kind == "table_method" and ct.enum_name is not None:
                        touched.add(ct.enum_name)
                        op = ct.name.split(":")[0]
                        if op not in ("count", "get", "is_valid", "apply"):
                            structural.add(ct.enum_name)
                        if op not in ("count", "is_valid", "apply", "move_state", "delete") and not op.startswith("spawn"):
                            whole.add(ct.enum_name)  # `get`, snapshot, diff, fork, restore, patch
                    elif ct is not None and ct.kind == "view_method" and ct.enum_name is not None:
                        views.add(ct.enum_name)
                elif isinstance(node, IdentExpr) and isinstance(self.expr_types.get(id(node)), FnTy):
                    called = node.name
                todo.extend((getattr(node, f.name), site) for f in reversed(fields(node)) if f.name != "span")
                if called is None or called not in self.fns or called in visited:
                    continue
                visited.add(called)
                here = site or getattr(node, "span", pdef.span)
                todo.append((self.fns[called].ast_node, here))
                for kind, table, state, col in sorted(self._fn_table_effects.get(called, ())):
                    if kind == "r":
                        self._phase_used_reads.setdefault(pdef.name, set()).add((table, state, col))
                    touched.add(table)
                    if kind != "r":
                        written.add(table)
                    if kind == "t":
                        structural.add(table)
                    # The table behind a `#[task]` is the compiler's: nobody can name its
                    # columns. It stays in `structural` and `written`, which keeps two
                    # spawning phases off separate cores.
                    if table.endswith("__tasks") and table.removesuffix("__tasks") + _TASK_PARTS[0] in self.fns:
                        structural.add(table)
                        continue
                    if kind == "t":
                        if (table, state, col) not in trans:
                            self.errors.error(
                                code="E5404",
                                message=f"phase `{pdef.name}` performs undeclared transition `{table}: {state} -> {col}` through `{called}`",
                                span=here,
                                hint=f"add `transitions({table}: {state} -> {col})` to `phase {pdef.name}`",
                                kind="phase_undeclared_transition",
                                facts={"phase": pdef.name, "table": table, "from_state": state, "to_state": col, "callee": called},
                            )
                        continue
                    key = (table, state, col)
                    if key in writes or (kind == "r" and key in reads):
                        continue
                    if kind == "r" and ("w", table, state, col) in self._fn_table_effects[called]:
                        continue  # one error per column: the write one says it
                    qual = self._format_qual_col(table, state, col)
                    verb, clause, code = ("reads", "reads", "E5401") if kind == "r" else ("writes", "writes", "E5402")
                    self.errors.error(
                        code=code,
                        message=f"phase `{pdef.name}` {verb} undeclared column `{qual}` through `{called}`",
                        span=here,
                        hint=f"add `{qual}` to `{clause}(...)` on `phase {pdef.name}`",
                        kind=f"phase_undeclared_{'read' if kind == 'r' else 'write'}",
                        facts={"phase": pdef.name, "table": table, "state": state, "column": col, "qualified": qual, "callee": called},
                        fixes=(self._make_phase_clause_fix(pdef, clause, qual),),
                    )
            self._phase_traits[pdef.name] = PhaseTraits(
                structural=tuple(sorted(structural)),
                touched=tuple(sorted(touched)),
                written=tuple(sorted(written)),
                views=tuple(sorted(views)),
                extern=extern,
                raw=raw,
                whole=tuple(sorted(whole)),
            )
        self._check_optional_phases()

    def _check_optional_phases(self) -> None:
        """Skipping an `optional` phase must not change what the other phases compute."""
        needed = [p for p in self.phases.values() if not p.optional]
        for opt in (p for p in self.phases.values() if p.optional):
            traits = self._phase_traits.get(opt.name)
            if traits is None:
                continue
            why: Optional[str] = None
            if traits.raw:
                why = "uses a `raw` block, whose effects cannot be checked"
            for other in needed:
                theirs = self._phase_traits.get(other.name)
                if why is not None or theirs is None:
                    continue
                cols = set(opt.writes) & (set(other.reads) | set(other.writes))
                rows = set(traits.structural) & set(theirs.touched)
                whole = set(traits.written) & set(theirs.whole)
                views = {
                    v for v in theirs.views
                    if v in self.incremental_views
                    and {self.incremental_views[v].source_table, self.incremental_views[v].join_table,
                         self.incremental_views[v].via_table} & (set(traits.written) | set(traits.structural))
                }
                if cols:
                    table, state, col = sorted(cols)[0]
                    why = f"writes `{self._format_qual_col(table, state, col)}`, which phase `{other.name}` uses"
                elif rows:
                    why = f"adds, removes or moves rows of `{sorted(rows)[0]}`, which phase `{other.name}` uses"
                elif whole:
                    why = f"writes `{sorted(whole)[0]}`, whose rows phase `{other.name}` reads whole"
                elif views:
                    why = f"feeds the view `{sorted(views)[0]}`, which phase `{other.name}` reads"
            if why is not None:
                self.errors.error(
                    code="E5404",
                    message=f"`optional` phase `{opt.name}` {why}: skipping it would change the result",
                    span=opt.ast_node.span,
                    kind="phase_optional",
                    facts={"phase": opt.name},
                )

    def _enforce_phase_read(self, table: str, state: str, col: str, span: SourceSpan) -> None:
        if self._active_phase is None:
            self._note_fn_effect("r", table, state, col)
            return
        self._phase_used_reads.setdefault(self._active_phase.name, set()).add((table, state, col))
        if (table, state, col) in self._active_phase_reads or (
            table,
            state,
            col,
        ) in self._active_phase_writes:
            return
        pdef = self._active_phase.ast_node
        qual = self._format_qual_col(table, state, col)
        fix = self._make_phase_clause_fix(pdef, "reads", qual)
        self.errors.error(
            code="E5401",
            message=f"phase `{pdef.name}` reads undeclared column `{qual}`",
            span=span,
            hint=f"add `{qual}` to `reads(...)` on `phase {pdef.name}`",
            kind="phase_undeclared_read",
            related=(
                RelatedSpan(pdef.span, f"phase `{pdef.name}` declared here", role="definition"),
            ),
            facts={
                "phase": pdef.name,
                "table": table,
                "state": state,
                "column": col,
                "qualified": qual,
                "declared_reads": [self._format_qual_col(*c) for c in sorted(self._active_phase_reads)],
            },
            fixes=(fix,),
        )

    def _enforce_phase_write(self, table: str, state: str, col: str, span: SourceSpan) -> None:
        if self._active_phase is None:
            self._note_fn_effect("w", table, state, col)
            return
        if (table, state, col) in self._active_phase_writes:
            return
        pdef = self._active_phase.ast_node
        qual = self._format_qual_col(table, state, col)
        fix = self._make_phase_clause_fix(pdef, "writes", qual)
        self.errors.error(
            code="E5402",
            message=f"phase `{pdef.name}` writes undeclared column `{qual}`",
            span=span,
            hint=f"add `{qual}` to `writes(...)` on `phase {pdef.name}`",
            kind="phase_undeclared_write",
            related=(
                RelatedSpan(pdef.span, f"phase `{pdef.name}` declared here", role="definition"),
            ),
            facts={
                "phase": pdef.name,
                "table": table,
                "state": state,
                "column": col,
                "qualified": qual,
                "declared_writes": [self._format_qual_col(*c) for c in sorted(self._active_phase_writes)],
            },
            fixes=(fix,),
        )

    def _enforce_phase_transition(
        self, table: str, src_state: str, dst_state: str, span: SourceSpan
    ) -> None:
        if self._active_phase is None:
            self._note_fn_effect("t", table, src_state, dst_state)
            return
        if (table, src_state, dst_state) in self._active_phase_transitions:
            return
        pdef = self._active_phase.ast_node
        self.errors.error(
            code="E5404",
            message=f"phase `{pdef.name}` performs undeclared transition `{table}: {src_state} -> {dst_state}`",
            span=span,
            hint=f"add `transitions({table}: {src_state} -> {dst_state})` to `phase {pdef.name}`",
            kind="phase_undeclared_transition",
            facts={
                "phase": pdef.name,
                "table": table,
                "from_state": src_state,
                "to_state": dst_state,
            },
        )

    def _verify_table_state_invariants(
        self,
        tinfo: TableDefInfo,
        sinfo: TableStateInfo,
        col_value_exprs: Dict[str, Tuple[Optional[str], Expr]],
        span: SourceSpan,
        *,
        row_var_name: Optional[str] = None,
        is_update: bool = False,
        updated_col: Optional[str] = None,
    ) -> None:
        """Verify table state column invariants using Wall 4's exact rational Farkas prover (`E5403`)."""
        if not sinfo.invariants:
            return
        from zclang.contract_verifier import (
            TIER_PROVED,
            _Aff,
            _Ineq,
            _linearize_arith,
            _linearize_bool_dnf,
            _prove_implication,
            format_expr_short,
        )

        # Build symbolic environment & premises
        premises: List[_Ineq] = []
        local_env: Dict[str, _Aff] = {}

        # Include local integer variable constant bounds & unsigned bounds
        for scope in self._scopes:
            for vname, vb in scope.items():
                if is_int_type(vb.ty):
                    cb = self._branch_guards.const_bounds.get(vb.var_id)
                    if cb is not None and cb[0] is not None and cb[0] == cb[1]:
                        local_env[vname] = _Aff.lit(cb[0])
                    else:
                        local_env[vname] = _Aff.var(vname)
                        if cb is not None:
                            if cb[0] is not None:
                                premises.append(_Ineq.ge(_Aff.var(vname), _Aff.lit(cb[0])))
                            if cb[1] is not None:
                                premises.append(_Ineq.le(_Aff.var(vname), _Aff.lit(cb[1])))
                        if is_unsigned_int_type(vb.ty):
                            premises.append(_Ineq.ge(_Aff.var(vname), _Aff.zero()))

        # Map `e.col` expressions inside RHS or guards to old column symbols
        def _rewrite_row_fields(e: Expr, target_var: Optional[str], old_map: Dict[str, str]) -> Expr:
            if target_var is None:
                return e
            if isinstance(e, FieldExpr) and isinstance(e.target, IdentExpr) and e.target.name == target_var:
                return IdentExpr(name=old_map.get(e.field, e.field), span=e.span)
            if isinstance(e, UnaryExpr):
                return UnaryExpr(op=e.op, operand=_rewrite_row_fields(e.operand, target_var, old_map), span=e.span)
            if isinstance(e, BinExpr):
                return BinExpr(
                    op=e.op,
                    left=_rewrite_row_fields(e.left, target_var, old_map),
                    right=_rewrite_row_fields(e.right, target_var, old_map),
                    span=e.span,
                )
            if isinstance(e, ChainedCmpExpr):
                return ChainedCmpExpr(
                    operands=tuple(_rewrite_row_fields(opd, target_var, old_map) for opd in e.operands),
                    ops=e.ops,
                    span=e.span,
                )
            if isinstance(e, CastExpr):
                return CastExpr(
                    expr=_rewrite_row_fields(e.expr, target_var, old_map),
                    target_type=e.target_type,
                    span=e.span,
                )
            return e

        old_sym_map: Dict[str, str] = {}
        old_env: Dict[str, _Aff] = dict(local_env)
        if is_update:
            for ci in sinfo.columns:
                if is_int_type(ci.ty):
                    old_nm = f"{ci.name}_old"
                    old_sym_map[ci.name] = old_nm
                    old_env[ci.name] = _Aff.var(old_nm)
                    if is_unsigned_int_type(ci.ty):
                        premises.append(_Ineq.ge(_Aff.var(old_nm), _Aff.zero()))
            # Existing invariants of `sinfo` hold on old column values BEFORE the write!
            for inv_e in sinfo.invariants:
                dnf = _linearize_bool_dnf(inv_e, old_env, negated=False)
                if dnf is not None and len(dnf) == 1:
                    premises.extend(dnf[0])
            # Active branch guards on `e.col` (e.g. `if e.hp > 10 { e.hp = e.hp - 10 }`)
            for g_expr in self._row_field_guards:
                if g_expr is None:
                    continue
                rew_g = _rewrite_row_fields(g_expr, row_var_name, old_sym_map)
                g_env = dict(local_env)
                for onm in old_sym_map.values():
                    g_env[onm] = _Aff.var(onm)
                dnf_g = _linearize_bool_dnf(rew_g, g_env, negated=False)
                if dnf_g is not None and len(dnf_g) == 1:
                    premises.extend(dnf_g[0])

        # Build post-write column env
        inv_env: Dict[str, _Aff] = dict(local_env)
        const_vals: Dict[str, int] = {}
        for ci in sinfo.columns:
            if not is_int_type(ci.ty):
                continue
            if ci.name in col_value_exprs:
                op, val_expr = col_value_exprs[ci.name]
                rew_val = _rewrite_row_fields(val_expr, row_var_name, old_sym_map)
                eval_env = dict(local_env)
                for onm in old_sym_map.values():
                    eval_env[onm] = _Aff.var(onm)
                rhs_aff = _linearize_arith(rew_val, eval_env)
                if rhs_aff is not None:
                    if op is None:
                        aff_new = rhs_aff
                    elif op == "+" and is_update and ci.name in old_sym_map:
                        aff_new = _Aff.var(old_sym_map[ci.name]).add(rhs_aff)
                    elif op == "-" and is_update and ci.name in old_sym_map:
                        aff_new = _Aff.var(old_sym_map[ci.name]).sub(rhs_aff)
                    else:
                        aff_new = _Aff.var(f"_val_{ci.name}")
                    inv_env[ci.name] = aff_new
                    if aff_new.is_const():
                        const_vals[ci.name] = aff_new.const
                else:
                    inv_env[ci.name] = _Aff.var(f"_val_{ci.name}")
            elif is_update and ci.name in old_sym_map:
                inv_env[ci.name] = _Aff.var(old_sym_map[ci.name])
            else:
                inv_env[ci.name] = _Aff.var(ci.name)
                if is_unsigned_int_type(ci.ty):
                    premises.append(_Ineq.ge(_Aff.var(ci.name), _Aff.zero()))

        for inv_e in sinfo.invariants:
            # On single-column update, only check invariants that reference `updated_col`
            inv_txt = format_expr_short(inv_e)
            if is_update and updated_col is not None and updated_col not in inv_txt:
                continue
            status, _certs, cex, _cg, _reason = _prove_implication(
                premises,
                inv_e,
                inv_env,
                fn_name=self._current_fn_name or "<top>",
                kind="table_invariant",
                obligation_text=inv_txt,
            )
            # Nothing checks a table write at run time, so unproved is refused.
            if status != TIER_PROVED:
                clean_cex: Dict[str, int] = {}
                if cex:
                    for k, v in cex.items():
                        if not k.startswith("_"):
                            clean_cex[k] = int(v)
                for cname, cval in const_vals.items():
                    clean_cex.setdefault(cname, int(cval))
                if not clean_cex and cex:
                    clean_cex = {k: int(v) for k, v in cex.items()}
                pairs = ", ".join(f"{k}={v}" for k, v in sorted(clean_cex.items()))
                cex_str = f" (counterexample: {pairs})" if pairs else ""
                qual_st = f"{tinfo.name}.{sinfo.name}" if tinfo.is_partitioned else tinfo.name
                self.errors.error(
                    code="E5403",
                    message=f"table state invariant `{inv_txt}` on `{qual_st}` violated{cex_str}"
                    + ("" if cex else " (cannot be proved at this write)"),
                    span=span,
                    hint="supply a value satisfying the invariant, guard with `if`, or transition via `move_state`",
                    kind="table_invariant_violated",
                    related=(
                        RelatedSpan(inv_e.span, f"invariant `{inv_txt}` declared here", role="definition"),
                    ),
                    facts={
                        "table": tinfo.name,
                        "state": sinfo.name,
                        "column": updated_col or "",
                        "invariant": inv_txt,
                        "counterexample": clean_cex,
                        "exact_int": True,
                    },
                )

    def _try_synth_row_view_target(self, expr: Expr) -> Optional[Type]:
        if isinstance(expr, IdentExpr):
            b = self._lookup(expr.name)
            if b is not None and isinstance(b.ty, RowViewTy):
                return b.ty
        return None

    def _check_row_col_assign(
        self, stmt: AssignStmt, target: FieldExpr, rty: RowViewTy
    ) -> None:
        self._synth_expr(target.target)
        tinfo = self.tables[rty.table_name]
        sinfo = tinfo.state_map[rty.state_name]
        col_name = target.field
        if col_name not in sinfo.col_map:
            raise ZcError.single(
                code="E2001",
                message=f"table state `{tinfo.name}.{sinfo.name}` has no column `{col_name}`",
                span=target.span,
                hint=f"available columns: {', '.join(c.name for c in sinfo.columns)}",
            )
        col_ty = sinfo.col_map[col_name].ty
        self._record_expr(target, col_ty)
        self._enforce_phase_write(tinfo.name, sinfo.name, col_name, stmt.span)
        if stmt.op is not None:  # `+=` also reads; the write check above already covers the clause
            if self._active_phase is None:
                self._note_fn_effect("r", tinfo.name, sinfo.name, col_name)
            else:
                self._phase_used_reads.setdefault(self._active_phase.name, set()).add((tinfo.name, sinfo.name, col_name))
        if stmt.op is None:
            self._check_expr(stmt.value, col_ty)
        elif stmt.op in ("+", "-", "*", "/"):
            if not is_numeric_type(col_ty):
                raise ZcError.single(
                    code="E2001",
                    message=f"compound assignment `{stmt.op}=` requires numeric column, found `{col_ty.pretty()}`",
                    span=stmt.span,
                )
            self._check_expr(stmt.value, col_ty)
        elif stmt.op in ("%", "&", "|", "^"):
            if not is_int_type(col_ty):
                raise ZcError.single(
                    code="E2001",
                    message=f"compound assignment `{stmt.op}=` requires integer column, found `{col_ty.pretty()}`",
                    span=stmt.span,
                )
            self._check_expr(stmt.value, col_ty)
        else:
            raise ZcError.single(
                code="E2001",
                message=f"unsupported compound assignment operator `{stmt.op}=` on table column",
                span=stmt.span,
            )
        row_var = target.target.name if isinstance(target.target, IdentExpr) else None
        self._verify_table_state_invariants(
            tinfo,
            sinfo,
            {col_name: (stmt.op, stmt.value)},
            stmt.span,
            row_var_name=row_var,
            is_update=True,
            updated_col=col_name,
        )

    def _check_for_each_stmt(self, stmt: ForEachStmt) -> None:
        if stmt.label is not None and stmt.label in self._loop_labels:
            raise ZcError.single(
                code="E2004",
                message=f"duplicate nested loop label `{stmt.label}`",
                span=stmt.span,
            )
        upto_view: Optional[str] = None
        it = stmt.iterable
        if isinstance(it, CallExpr) and isinstance(it.callee, FieldExpr) and it.callee.field == "upto":
            recv = self._synth_expr(it.callee.target)
            if is_error_type(recv):
                return
            if isinstance(recv, ViewRefTy):
                upto_view = recv.view_name
        if upto_view is not None:
            vinfo = self.incremental_views[upto_view]
            if vinfo.agg_op != "min" or vinfo.ast_node.group_by_expr is not None or len(it.args) != 1:
                raise ZcError.single(
                    code="E2001",
                    message=f"`{upto_view}.upto(limit)` needs a `min` view without `group_by`, and one limit",
                    span=it.span,
                    hint=f"declare it as `incremental view {upto_view} := from Table.State min(column)`",
                )
            self._check_expr(it.args[0], I64_TY)
            iter_ty: Type = TableRefTy(vinfo.source_table, vinfo.source_state)
        else:
            iter_ty = self._synth_expr(stmt.iterable)
        if is_error_type(iter_ty):
            return
        if not isinstance(iter_ty, TableRefTy):
            raise ZcError.single(
                code="E2001",
                message=f"`for {stmt.var} in ...` requires a table or table state partition, found `{iter_ty.pretty()}`",
                span=stmt.iterable.span,
            )
        tinfo = self.tables[iter_ty.table_name]
        st_name = iter_ty.state_name
        if st_name is None:
            if tinfo.is_partitioned:
                raise ZcError.single(
                    code="E5404",
                    message=f"partitioned table `{tinfo.name}` requires explicit state in `for` loop (e.g. `for {stmt.var} in {tinfo.name}.{tinfo.states[0].name}`)",
                    span=stmt.iterable.span,
                )
            st_name = tinfo.states[0].name
        self.for_each_info[id(stmt)] = ForEachInfo(
            table_name=tinfo.name,
            state_name=st_name,
            is_instance=iter_ty.is_instance,
            upto_view=upto_view,
        )
        self._push_scope()
        before_assigned = set(self._assigned)
        before_guards = self._branch_guards.copy()
        mut_vids = self._collect_mutated_var_ids(stmt.body)
        for vid in mut_vids:
            self._branch_guards.invalidate_var(vid)
        self._bind(
            stmt.var,
            RowViewTy(tinfo.name, st_name, is_instance=iter_ty.is_instance),
            is_mut=True,
            mult=Mult.MANY,
            span=stmt.span,
            initialized=True,
        )
        self._loop_labels.append(stmt.label)
        try:
            for inv_e in stmt.invariants:
                self._check_expr(inv_e, BOOL_TY)
            self._check_block(stmt.body, expected=None)
        finally:
            self._assigned = before_assigned
            self._cf_diverged = False
            self._cf_escaped_targets = set()
            self._branch_guards = before_guards
            for vid in mut_vids:
                self._branch_guards.invalidate_var(vid)
            self._loop_labels.pop()
            self._pop_scope()

    def _check_table_method_call(
        self, expr: CallExpr, callee: FieldExpr, recv_ty: TableRefTy
    ) -> Type:
        tinfo = self.tables[recv_ty.table_name]
        m = callee.field
        st_name = recv_ty.state_name

        # 1. `Table.spawn_<State>(...)` or `Table.State.spawn(...)` or flat `Table.spawn(...)`
        spawn_state: Optional[str] = None
        if m == "spawn":
            if st_name is not None:
                spawn_state = st_name
            elif not tinfo.is_partitioned:
                spawn_state = tinfo.states[0].name
            else:
                raise ZcError.single(
                    code="E5404",
                    message=f"partitioned table `{tinfo.name}` requires `spawn_<State>(...)` or `{tinfo.name}.<State>.spawn(...)`",
                    span=callee.span,
                )
        elif st_name is None and m.startswith("spawn_"):
            cand_st = m[len("spawn_") :]
            if cand_st not in tinfo.state_map:
                raise ZcError.single(
                    code="E5404",
                    message=f"table `{tinfo.name}` has no state `{cand_st}` for `{m}`",
                    span=callee.span,
                )
            spawn_state = cand_st

        if spawn_state is not None:
            sinfo = tinfo.state_map[spawn_state]
            if len(expr.args) != len(sinfo.columns):
                raise ZcError.single(
                    code="E2001",
                    message=f"`{tinfo.name}.{m}` expects {len(sinfo.columns)} column argument(s) ({', '.join(c.name for c in sinfo.columns)}), found {len(expr.args)}",
                    span=expr.span,
                )
            col_exprs: Dict[str, Tuple[Optional[str], Expr]] = {}
            for ci, arg in zip(sinfo.columns, expr.args):
                self._with_extern_arg(False, lambda a=arg, t=ci.ty: self._check_expr(a, t))
                col_exprs[ci.name] = (None, arg)
                self._enforce_phase_write(tinfo.name, sinfo.name, ci.name, expr.span)
            self._verify_table_state_invariants(tinfo, sinfo, col_exprs, expr.span)
            self.call_targets[id(expr)] = CallTargetInfo(
                kind="table_method",
                name=f"spawn:{sinfo.name}",
                enum_name=tinfo.name,
            )
            return self._record_expr(expr, RowHandleTy(tinfo.name))

        # 2. `count` / `count_<State>`
        count_state: Optional[str] = None
        if m == "count":
            count_state = st_name if st_name is not None else (tinfo.states[0].name if not tinfo.is_partitioned else "*")
        elif st_name is None and m.startswith("count_"):
            cand_st = m[len("count_") :]
            if cand_st not in tinfo.state_map:
                raise ZcError.single(
                    code="E5404",
                    message=f"table `{tinfo.name}` has no state `{cand_st}` for `{m}`",
                    span=callee.span,
                )
            count_state = cand_st
        if count_state is not None:
            if len(expr.args) != 0:
                raise ZcError.single(
                    code="E2001",
                    message=f"`{recv_ty.pretty()}.{m}()` expects 0 arguments, found {len(expr.args)}",
                    span=expr.span,
                )
            self.call_targets[id(expr)] = CallTargetInfo(
                kind="table_method",
                name=f"count:{count_state}",
                enum_name=tinfo.name,
            )
            return self._record_expr(expr, I64_TY)

        # Written only by the `#[task]` lowering: the number the kernel is given for a
        # waiting row, and the way back from that number to the row.
        if m in ("zc_key", "zc_wake") and expr.span.file.startswith("<task"):
            if m == "zc_key":
                self._check_expr(expr.args[0], RowHandleTy(tinfo.name))
            else:
                for arg in expr.args:
                    self._check_expr(arg, I64_TY)
            self.call_targets[id(expr)] = CallTargetInfo(kind="table_method", name=m, enum_name=tinfo.name)
            return self._record_expr(expr, I64_TY if m == "zc_key" else UNIT_TY)

        # 3. `get` / `get_<State>`
        get_state: Optional[str] = None
        if m == "get":
            if st_name is not None:
                get_state = st_name
            elif not tinfo.is_partitioned:
                get_state = tinfo.states[0].name
            else:
                raise ZcError.single(
                    code="E5404",
                    message=f"partitioned table `{tinfo.name}` requires `{tinfo.name}.<State>.get(h)` or `{tinfo.name}.get_<State>(h)`",
                    span=callee.span,
                )
        elif st_name is None and m.startswith("get_"):
            cand_st = m[len("get_") :]
            if cand_st not in tinfo.state_map:
                raise ZcError.single(
                    code="E5404",
                    message=f"table `{tinfo.name}` has no state `{cand_st}` for `{m}`",
                    span=callee.span,
                )
            get_state = cand_st
        if get_state is not None:
            if len(expr.args) != 1:
                raise ZcError.single(
                    code="E2001",
                    message=f"`{recv_ty.pretty()}.{m}` expects 1 handle argument, found {len(expr.args)}",
                    span=expr.span,
                )
            self._with_extern_arg(False, lambda: self._check_expr(expr.args[0], RowHandleTy(tinfo.name)))
            self.call_targets[id(expr)] = CallTargetInfo(
                kind="table_method",
                name=f"get:{get_state}",
                enum_name=tinfo.name,
            )
            return self._record_expr(
                expr, RowViewTy(tinfo.name, get_state, is_instance=recv_ty.is_instance)
            )

        # 4. `delete(h)` / `remove(h)`
        if m in ("delete", "remove"):
            if len(expr.args) != 1:
                raise ZcError.single(
                    code="E2001",
                    message=f"`{recv_ty.pretty()}.{m}` expects 1 handle argument, found {len(expr.args)}",
                    span=expr.span,
                )
            self._with_extern_arg(False, lambda: self._check_expr(expr.args[0], RowHandleTy(tinfo.name)))
            self.call_targets[id(expr)] = CallTargetInfo(
                kind="table_method",
                name=f"delete:{st_name or '*'}",
                enum_name=tinfo.name,
            )
            return self._record_expr(expr, UNIT_TY)

        # 5. `is_valid(h)`
        if m == "is_valid":
            if len(expr.args) != 1:
                raise ZcError.single(
                    code="E2001",
                    message=f"`{recv_ty.pretty()}.is_valid` expects 1 handle argument, found {len(expr.args)}",
                    span=expr.span,
                )
            self._with_extern_arg(False, lambda: self._check_expr(expr.args[0], RowHandleTy(tinfo.name)))
            self.call_targets[id(expr)] = CallTargetInfo(
                kind="table_method",
                name=f"is_valid:{st_name or '*'}",
                enum_name=tinfo.name,
            )
            return self._record_expr(expr, BOOL_TY)

        # 6. `move_state(h, Src -> Dst, args...)`
        if m == "move_state":
            if len(expr.args) < 2 or not isinstance(expr.args[1], StateTransitionExpr):
                raise ZcError.single(
                    code="E5404",
                    message=f"`{tinfo.name}.move_state` expects `(handle, FromState -> ToState, ...)`",
                    span=expr.span,
                )
            self._with_extern_arg(False, lambda: self._check_expr(expr.args[0], RowHandleTy(tinfo.name)))
            tr = expr.args[1]
            self._record_expr(tr, StateTransitionTy(tr.from_state, tr.to_state))
            if tr.from_state not in tinfo.state_map:
                raise ZcError.single(
                    code="E5404",
                    message=f"table `{tinfo.name}` has no source state `{tr.from_state}`",
                    span=tr.span,
                )
            if tr.to_state not in tinfo.state_map:
                raise ZcError.single(
                    code="E5404",
                    message=f"table `{tinfo.name}` has no destination state `{tr.to_state}`",
                    span=tr.span,
                )
            src_s = tinfo.state_map[tr.from_state]
            dst_s = tinfo.state_map[tr.to_state]
            self._enforce_phase_transition(tinfo.name, src_s.name, dst_s.name, expr.span)
            extra = expr.args[2:]
            new_only_cols = [
                c for c in dst_s.columns if not (c.name in src_s.col_map and src_s.col_map[c.name].ty == c.ty)
            ]
            if len(extra) == len(dst_s.columns):
                provided_cols = list(dst_s.columns)
            elif len(extra) == len(new_only_cols):
                provided_cols = new_only_cols
            else:
                raise ZcError.single(
                    code="E2001",
                    message=(
                        f"`{tinfo.name}.move_state(..., {src_s.name} -> {dst_s.name}, ...)` expects "
                        f"{len(new_only_cols)} new-column arg(s) ({', '.join(c.name for c in new_only_cols)}) "
                        f"or all {len(dst_s.columns)} `{dst_s.name}` column arg(s), found {len(extra)}"
                    ),
                    span=expr.span,
                )
            col_exprs_m: Dict[str, Tuple[Optional[str], Expr]] = {}
            for ci, arg in zip(provided_cols, extra):
                self._with_extern_arg(False, lambda a=arg, t=ci.ty: self._check_expr(a, t))
                col_exprs_m[ci.name] = (None, arg)
            self._verify_table_state_invariants(tinfo, dst_s, col_exprs_m, expr.span)
            self.table_move_state_calls[id(expr)] = (
                tinfo.name,
                src_s.name,
                dst_s.name,
                tuple(c.name for c in provided_cols),
            )
            self.call_targets[id(expr)] = CallTargetInfo(
                kind="table_method",
                name="move_state",
                enum_name=tinfo.name,
            )
            return self._record_expr(expr, UNIT_TY)

        # 7. Auto-lifted `Table.State.apply(fn_name, extra_args...)`
        if m == "apply":
            eff_st = st_name if st_name is not None else (tinfo.states[0].name if not tinfo.is_partitioned else None)
            if eff_st is None:
                raise ZcError.single(
                    code="E5404",
                    message=f"partitioned table `{tinfo.name}` requires `{tinfo.name}.<State>.apply(fn, ...)`",
                    span=callee.span,
                )
            if not expr.args or not isinstance(expr.args[0], IdentExpr) or expr.args[0].name not in self.fns:
                raise ZcError.single(
                    code="E2001",
                    message=f"`{tinfo.name}.{eff_st}.apply` first argument must be a scalar function name",
                    span=expr.span,
                )
            fn_ident = expr.args[0]
            finfo = self.fns[fn_ident.name]
            self._record_expr(fn_ident, finfo.fn_type)
            sinfo = tinfo.state_map[eff_st]
            extra_args = expr.args[1:]
            bindings: List[Tuple[str, str, Optional[str], Optional[int], bool]] = []
            extra_idx = 0
            for p in finfo.params:
                if p.name in sinfo.col_map:
                    cinfo = sinfo.col_map[p.name]
                    if p.ty != cinfo.ty:
                        raise ZcError.single(
                            code="E2001",
                            message=f"`apply({finfo.name})`: parameter `{p.name}: {p.ty.pretty()}` does not match column `{tinfo.name}.{eff_st}.{cinfo.name}: {cinfo.ty.pretty()}`",
                            span=expr.span,
                        )
                    if p.by_ref or p.is_mut:
                        self._enforce_phase_write(tinfo.name, eff_st, cinfo.name, expr.span)
                        self._enforce_phase_read(tinfo.name, eff_st, cinfo.name, expr.span)
                    else:
                        self._enforce_phase_read(tinfo.name, eff_st, cinfo.name, expr.span)
                    bindings.append((p.name, "col", cinfo.name, None, p.by_ref or p.is_mut))
                else:
                    if extra_idx >= len(extra_args):
                        raise ZcError.single(
                            code="E2001",
                            message=f"`{tinfo.name}.{eff_st}.apply({finfo.name}, ...)`: missing extra argument for parameter `{p.name}: {p.ty.pretty()}`",
                            span=expr.span,
                        )
                    earg = extra_args[extra_idx]
                    self._with_extern_arg(False, lambda a=earg, t=p.ty: self._check_expr(a, t))
                    bindings.append((p.name, "extra", None, extra_idx, p.by_ref))
                    extra_idx += 1
            if extra_idx != len(extra_args):
                raise ZcError.single(
                    code="E2001",
                    message=f"`{tinfo.name}.{eff_st}.apply({finfo.name}, ...)`: too many extra arguments (expected {extra_idx}, found {len(extra_args)})",
                    span=expr.span,
                )
            self.table_apply_calls[id(expr)] = TableApplyInfo(
                table_name=tinfo.name,
                state_name=eff_st,
                fn_name=finfo.name,
                param_bindings=tuple(bindings),
                is_instance=recv_ty.is_instance,
            )
            self.call_targets[id(expr)] = CallTargetInfo(
                kind="table_method",
                name="apply",
                enum_name=tinfo.name,
            )
            return self._record_expr(expr, UNIT_TY)

        # 8. First-class Time: `snapshot()`, `restore(snap)`, `diff(snap)`, `apply_patch(patch)`, `fork()`
        if m == "snapshot":
            if len(expr.args) != 0:
                raise ZcError.single(
                    code="E2001",
                    message=f"`{tinfo.name}.snapshot()` expects 0 arguments, found {len(expr.args)}",
                    span=expr.span,
                )
            self.call_targets[id(expr)] = CallTargetInfo(
                kind="table_method", name="snapshot", enum_name=tinfo.name
            )
            return self._record_expr(expr, TableSnapshotTy(tinfo.name))

        if m == "restore":
            if len(expr.args) != 1:
                raise ZcError.single(
                    code="E2001",
                    message=f"`{tinfo.name}.restore(snap)` expects 1 snapshot argument, found {len(expr.args)}",
                    span=expr.span,
                )
            self._with_extern_arg(False, lambda: self._check_expr(expr.args[0], TableSnapshotTy(tinfo.name)))
            self.call_targets[id(expr)] = CallTargetInfo(
                kind="table_method", name="restore", enum_name=tinfo.name
            )
            return self._record_expr(expr, UNIT_TY)

        if m == "diff":
            if len(expr.args) != 1:
                raise ZcError.single(
                    code="E2001",
                    message=f"`{tinfo.name}.diff(snap)` expects 1 base snapshot argument, found {len(expr.args)}",
                    span=expr.span,
                )
            self._with_extern_arg(False, lambda: self._check_expr(expr.args[0], TableSnapshotTy(tinfo.name)))
            self.call_targets[id(expr)] = CallTargetInfo(
                kind="table_method", name="diff", enum_name=tinfo.name
            )
            return self._record_expr(expr, TablePatchTy(tinfo.name))

        if m == "apply_patch":
            if len(expr.args) != 1:
                raise ZcError.single(
                    code="E2001",
                    message=f"`{tinfo.name}.apply_patch(patch)` expects 1 patch argument, found {len(expr.args)}",
                    span=expr.span,
                )
            self._with_extern_arg(False, lambda: self._check_expr(expr.args[0], TablePatchTy(tinfo.name)))
            self.call_targets[id(expr)] = CallTargetInfo(
                kind="table_method", name="apply_patch", enum_name=tinfo.name
            )
            return self._record_expr(expr, UNIT_TY)

        if m == "fork":
            if len(expr.args) != 0:
                raise ZcError.single(
                    code="E2001",
                    message=f"`{tinfo.name}.fork()` expects 0 arguments, found {len(expr.args)}",
                    span=expr.span,
                )
            self.call_targets[id(expr)] = CallTargetInfo(
                kind="table_method", name="fork", enum_name=tinfo.name
            )
            return self._record_expr(expr, TableRefTy(tinfo.name, None, is_instance=True))

        raise ZcError.single(
            code="E2001",
            message=f"table `{recv_ty.pretty()}` has no method `{m}`",
            span=callee.span,
        )

    def _check_view_method_call(
        self, expr: CallExpr, callee: FieldExpr, recv_ty: ViewRefTy
    ) -> Type:
        vinfo = self.incremental_views[recv_ty.view_name]
        m = callee.field
        if m == "sync":
            if len(expr.args) != 0:
                raise ZcError.single(
                    code="E2001",
                    message=f"`{vinfo.name}.sync()` expects 0 arguments, found {len(expr.args)}",
                    span=expr.span,
                )
            self.call_targets[id(expr)] = CallTargetInfo(
                kind="view_method", name="sync", enum_name=vinfo.name
            )
            return self._record_expr(expr, UNIT_TY)

        if m in ("count", "delta_count"):
            if len(expr.args) != 0:
                raise ZcError.single(
                    code="E2001",
                    message=f"`{vinfo.name}.{m}()` expects 0 arguments, found {len(expr.args)}",
                    span=expr.span,
                )
            self.call_targets[id(expr)] = CallTargetInfo(
                kind="view_method", name=m, enum_name=vinfo.name
            )
            return self._record_expr(expr, I64_TY)

        if m in ("min", "max"):
            if len(expr.args) != 0:
                raise ZcError.single(
                    code="E2001",
                    message=f"`{vinfo.name}.{m}()` expects 0 arguments, found {len(expr.args)}",
                    span=expr.span,
                )
            self.call_targets[id(expr)] = CallTargetInfo(
                kind="view_method", name=m, enum_name=vinfo.name
            )
            return self._record_expr(expr, I64_TY)

        if m == "get":
            if len(expr.args) not in (0, 1):
                raise ZcError.single(
                    code="E2001",
                    message=f"`{vinfo.name}.get` expects 0 or 1 key argument, found {len(expr.args)}",
                    span=expr.span,
                )
            if len(expr.args) == 1:
                self._with_extern_arg(False, lambda: self._check_expr(expr.args[0], I64_TY))
            self.call_targets[id(expr)] = CallTargetInfo(
                kind="view_method", name="get", enum_name=vinfo.name
            )
            return self._record_expr(expr, I64_TY)

        if m == "contains":
            if len(expr.args) != 1:
                raise ZcError.single(
                    code="E2001",
                    message=f"`{vinfo.name}.contains(node)` expects 1 integer argument, found {len(expr.args)}",
                    span=expr.span,
                )
            self._with_extern_arg(False, lambda: self._check_expr(expr.args[0], I64_TY))
            self.call_targets[id(expr)] = CallTargetInfo(
                kind="view_method", name="contains", enum_name=vinfo.name
            )
            return self._record_expr(expr, BOOL_TY)

        if m == "has_pair":
            if len(expr.args) != 2:
                raise ZcError.single(
                    code="E2001",
                    message=f"`{vinfo.name}.has_pair(a, b)` expects 2 integer arguments, found {len(expr.args)}",
                    span=expr.span,
                )
            self._with_extern_arg(False, lambda: self._check_expr(expr.args[0], I64_TY))
            self._with_extern_arg(False, lambda: self._check_expr(expr.args[1], I64_TY))
            self.call_targets[id(expr)] = CallTargetInfo(
                kind="view_method", name="has_pair", enum_name=vinfo.name
            )
            return self._record_expr(expr, BOOL_TY)

        raise ZcError.single(
            code="E2001",
            message=f"incremental view `{vinfo.name}` has no method `{m}`",
            span=callee.span,
            hint="available view methods: `sync()`, `get(key)`, `count()`, `delta_count()`, `min()`, `max()`, `contains(id)`, `has_pair(a, b)`",
        )

    def _check_run_phases_call(self, expr: CallExpr, timed: bool = False, budgeted: bool = False) -> Type:
        args = expr.args
        for what, wanted in (("instant", timed), ("time budget in nanoseconds", budgeted)):
            if not wanted:
                continue
            if not args:
                raise ZcError.single(
                    code="E5404", message=f"this `run_phases` needs the {what} first", span=expr.span
                )
            ty = self._with_extern_arg(False, lambda: self._synth_expr(args[0]))
            if not is_int_type(ty):
                raise ZcError.single(
                    code="E5404",
                    message=f"the {what} of `run_phases` must be a whole number, found `{ty.pretty()}`",
                    span=args[0].span,
                )
            args = args[1:]
        if not args:
            raise ZcError.single(
                code="E5404",
                message="`run_phases(...)` requires at least one declared `phase` argument",
                span=expr.span,
            )
        pnames: List[str] = []
        for arg in args:
            if not isinstance(arg, IdentExpr) or arg.name not in self.phases:
                raise ZcError.single(
                    code="E5404",
                    message=f"`run_phases(...)` argument must name a declared `phase`",
                    span=arg.span,
                    kind="unknown_phase",
                )
            pinfo = self.phases[arg.name]
            if pinfo.params:
                raise ZcError.single(
                    code="E5404",
                    message=f"phase `{pinfo.name}` takes {len(pinfo.params)} parameter(s) and cannot be scheduled without arguments in `run_phases`",
                    span=arg.span,
                )
            if pinfo.every > 1 and not timed:
                raise ZcError.single(
                    code="E5404",
                    message=f"phase `{pinfo.name}` runs every {pinfo.every}: run it with `run_phases_at(instant, ...)`",
                    span=arg.span,
                    kind="phase_rhythm",
                )
            self._record_expr(arg, PhaseRefTy(pinfo.name))
            pnames.append(pinfo.name)
        self.run_phases_calls[id(expr)] = RunPhasesInfo(
            phase_names=tuple(pnames), timed=timed, budgeted=budgeted,
            calls=self._phase_calls(expr.args[len(expr.args) - len(pnames):], pnames),
        )
        self.call_targets[id(expr)] = CallTargetInfo(kind="run_phases", name="run_phases")
        return self._record_expr(expr, UNIT_TY)

    def _phase_calls(self, args: Sequence[Expr], pnames: Sequence[str]) -> Tuple[CallExpr, ...]:
        calls: List[CallExpr] = []
        for arg, pname in zip(args, pnames):
            fn = phase_fn_name(pname)
            call = CallExpr(callee=IdentExpr(name=fn, span=arg.span), args=(), span=arg.span)
            self.call_targets[id(call)] = CallTargetInfo(kind="fn", name=fn)
            self._record_expr(call, UNIT_TY)
            calls.append(call)
        return tuple(calls)

    def _check_run_until_idle_call(self, expr: CallExpr) -> Type:
        def fail(message: str, span: SourceSpan, hint: Optional[str] = None, code: str = "E5404"):
            raise ZcError.single(code=code, message=message, span=span, hint=hint)

        if self._active_phase is not None:
            fail("`run_until_idle(...)` cannot be called from a phase", expr.span)
        if not expr.args:
            fail("`run_until_idle(...)` requires at least one declared `phase` argument", expr.span)
        pnames: List[str] = []
        calls: List[CallExpr] = []
        tasks: List[Tuple[CallExpr, ...]] = []
        task_names: List[str] = []
        for arg in expr.args:
            # `P` or `P(args)`, the arguments evaluated each time the phase runs;
            # or the name of a `#[task]`, whose rows are woken here.
            target = arg.callee if isinstance(arg, CallExpr) else arg
            name = target.name if isinstance(target, IdentExpr) else ""
            if isinstance(arg, CallExpr) and name.endswith(_TASK_PARTS[1:]):
                continue  # checked before: the calls a task was turned into
            if isinstance(arg, CallExpr) and name.endswith(_TASK_PARTS[0]):
                name = name[: -len(_TASK_PARTS[0])]
                arg = target = IdentExpr(name=name, span=arg.span)
            if name.startswith(PHASE_FN_PREFIX):
                name = name[len(PHASE_FN_PREFIX):]
            if isinstance(arg, IdentExpr) and name not in self.phases and name + _TASK_PARTS[0] in self.fns:
                if name in task_names:
                    fail(f"task `{name}` is listed twice", arg.span)
                parts = []
                for suffix in _TASK_PARTS:
                    part = CallExpr(callee=IdentExpr(name=name + suffix, span=arg.span), args=(), span=arg.span)
                    self._synth_expr(part)
                    parts.append(part)
                tasks.append(tuple(parts))
                task_names.append(name)
                continue
            if name not in self.phases:
                fail("`run_until_idle(...)` arguments are phases (`P` or `P(args)`) or `#[task]` names", arg.span)
            pinfo = self.phases[name]
            if not pinfo.transitions:
                fail(
                    f"phase `{name}` waits for nothing, so `run_until_idle` cannot schedule it",
                    arg.span,
                    "add `transitions(Table: From -> To)`; the phase runs while `From` has rows",
                )
            if name in pnames:
                fail(f"phase `{name}` is listed twice", arg.span)
            if pinfo.every > 1:
                fail(f"phase `{name}` runs every {pinfo.every}: `run_until_idle` has no instant to count", arg.span)
            call = CallExpr(
                callee=IdentExpr(name=phase_fn_name(name), span=target.span),
                args=arg.args if isinstance(arg, CallExpr) else (),
                span=arg.span,
            )
            self._synth_expr(call)
            calls.append(call)
            pnames.append(name)
        # Later passes then see ordinary calls.
        every = (*calls, *(part for parts in tasks for part in parts))
        object.__setattr__(expr, "args", every)
        self.run_phases_calls[id(expr)] = RunPhasesInfo(
            phase_names=tuple(pnames), calls=every, until_idle=True, tasks=tuple(tasks)
        )
        self.call_targets[id(expr)] = CallTargetInfo(kind="run_until_idle", name="run_until_idle")
        self._until_idle_sites.append(expr)
        return self._record_expr(expr, UNIT_TY)

    def _check_phase_cycles(self) -> None:
        """Every cycle of states must cross a wall (needs all bodies typed first)."""
        fn_defs = {i.name: i for i in self.prog.items if isinstance(i, FnDef)}
        for site in self._until_idle_sites:
            info = self.run_phases_calls[id(site)]
            waits: List[Tuple[str, str]] = []
            walls: List[bool] = []
            wallless = []
            tables: Set[str] = set()
            for pname in info.phase_names:
                pinfo = self.phases[pname]
                table, src, _dst = pinfo.transitions[0]
                waits.append((table, src))
                tables.update(t for t, _s, _d in pinfo.transitions)
                wall = is_wall(
                    pinfo.ast_node, self.call_targets, fn_defs, _extern_capability, self.table_move_state_calls
                ) or any(
                    a.name == "may_not_end" for a in pinfo.ast_node.attrs
                )
                walls.append(wall)
                if not wall:
                    wallless.append((pname, pinfo.transitions))
            cycle = find_wallless_cycle(wallless)
            if cycle is not None:
                steps = ", ".join(f"{t}: {s} -> {d} (phase `{p}`)" for t, s, d, p in cycle)
                raise ZcError.single(
                    code="E5405",
                    message=f"cycle of states with no wall: {steps}",
                    span=site.span,
                    hint=(
                        "nothing on this cycle reaches the outside on every run, so it can spin forever; "
                        "show, write, read or wait in one of these phases, compute with a bounded `for`, "
                        "or write `#[may_not_end]` on a phase whose work may never finish"
                    ),
                )
            # A wall-less drain moves some row one state forward each round, so it
            # cannot need more rounds than there are rows times states.
            bound = len(info.phase_names)
            for t in tables:
                tinfo = self.tables[t]
                bound += tinfo.capacity * len(tinfo.states)
            self.run_phases_calls[id(site)] = replace(
                info, waits=tuple(waits), walls=tuple(walls), bound=bound
            )


def check_program(
    prog: Program, path_caps: Sequence[Tuple[str, Path, FrozenSet[str]]] = ()
) -> TypeCheckResult:
    """Run Pass 1 (bidirectional typechecking, Maranget exhaustiveness, FFI/pointer safety)."""
    checker = TypeChecker(prog, path_caps)
    result = checker.check()
    if not checker.fn_value_refs:
        return result
    # Checked once more as closures: every later pass then sees an ordinary call.
    _close_over_functions(prog, checker.fn_value_refs)
    return TypeChecker(prog, path_caps).check()


def _close_over_functions(prog: Program, refs: Dict[int, FnDef]) -> None:
    """Replace, in place, each function name used as a value by `|a, ..| name(a, ..)`."""
    closures: Dict[int, ClosureExpr] = {}

    def walk(node: Any) -> Any:
        if isinstance(node, (tuple, list)):
            new = [walk(v) for v in node]
            return node if all(a is b for a, b in zip(node, new)) else type(node)(new)
        fdef = refs.get(id(node))
        if fdef is not None:
            if id(node) not in closures:
                span = node.span
                params = tuple(ClosureParam(f"zc__a{i}", p.type_expr, span) for i, p in enumerate(fdef.params))
                args = tuple(IdentExpr(name=p.name, span=span) for p in params)
                call = CallExpr(callee=IdentExpr(name=node.name, span=span), args=args, span=span)
                closures[id(node)] = ClosureExpr(params=params, return_type=fdef.return_type, body=call, span=span)
            return closures[id(node)]
        if is_dataclass(node):
            for f in fields(node):
                old = getattr(node, f.name)
                new = walk(old)
                if new is not old:
                    object.__setattr__(node, f.name, new)
        return node

    walk(prog)


def inspect_program_holes(
    prog: Program,
) -> Tuple[List[HoleInfo], List[Diagnostic], Optional[TypeCheckResult]]:
    """Run Pass 1 collecting all typed/synthesis holes (`_?`, `hole()`, `synth()`) in one pass."""
    checker = TypeChecker(prog)
    try:
        tc = checker.check()
        return list(checker.holes), list(checker.warnings), tc
    except ZcError as err:
        return list(checker.holes), list(err.diagnostics) + list(checker.warnings), None


__all__ = ["HoleInfo", "TypeChecker", "check_program", "inspect_program_holes"]
