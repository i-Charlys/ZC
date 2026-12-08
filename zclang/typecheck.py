"""Bidirectional type checker, Maranget exhaustiveness, and FFI/pointer safety (`SPEC.md` §4.1)."""

from __future__ import annotations

import math
from dataclasses import dataclass
from typing import Any, Dict, List, Optional, Sequence, Set, Tuple, Union

from zclang.ast import (
    ArrayLitExpr,
    ArrayRepeatExpr,
    AssignStmt,
    BinExpr,
    Block,
    BreakStmt,
    CallExpr,
    CastExpr,
    ChainedCmpExpr,
    ChanNewExpr,
    ClosureExpr,
    CondInit,
    ConstDef,
    ContinueStmt,
    ContractDecl,
    CtorPat,
    EnumDef,
    Expr,
    ExprStmt,
    ExternBlock,
    ExternFn,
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
    LitPat,
    MatchArm,
    MatchExpr,
    OpaqueDef,
    ParForStmt,
    ParReduceExpr,
    Param,
    PathExpr,
    Pattern,
    Program,
    RawBlockExpr,
    RegionExpr,
    ParallelExpr,
    ReturnStmt,
    SizeofExpr,
    Stmt,
    StructDef,
    StructLitExpr,
    SubSliceExpr,
    TernaryExpr,
    TryExpr,
    TupleBind,
    TupleExpr,
    TupleIndexExpr,
    TuplePat,
    TypeExpr,
    UnaryExpr,
    VarArrayLitExpr,
    VarArrayNewExpr,
    VarPat,
    WhileStmt,
    WildcardPat,
    is_lvalue,
)
from zclang.errors import Diagnostic, SourceSpan, ZcError
from zclang.typesys import (
    BOOL_TY,
    CSTR_TY,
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
    CallTargetInfo,
    ChanTy,
    ConstDefInfo,
    EnumDefInfo,
    EnumTy,
    EnumVariantInfo,
    ExternFnInfo,
    FixedArrayTy,
    FnTy,
    FnTypeInfo,
    Mult,
    OpaqueDefInfo,
    OpaqueTy,
    OptionTy,
    ParamInfo,
    PrimTy,
    PtrTy,
    ResultTy,
    SOA_ALLOWED_FIELD_TYPES,
    SliceTy,
    StructDefInfo,
    StructFieldInfo,
    StructTy,
    TupleTy,
    Type,
    TypeCheckResult,
    TypedProgram,
    VarArrayTy,
    VarPatCtorInfo,
    c_align_of,
    c_size_estimate,
    contains_ptr_type,
    contains_slice_type,
    int_type_bounds,
    int_type_info,
    is_copyable_value,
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
        "ptr_add",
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


@dataclass(frozen=True)
class _VarBinding:
    name: str
    ty: Type
    is_mut: bool
    mult: Optional[Mult]
    span: SourceSpan


# ---------------------------------------------------------------------------
# Maranget Pattern-Matrix Exhaustiveness & Reachability
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class _MPatWild:
    pass


@dataclass(frozen=True)
class _MPatCtor:
    ctor_key: Union[str, bool, int]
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
# Type Checker Implementation
# ---------------------------------------------------------------------------


class TypeChecker:
    """Bidirectional type checker and static validator for ZcLang."""

    def __init__(self, prog: Program) -> None:
        self.prog = prog
        self.enums: Dict[str, EnumDefInfo] = {}
        self.structs: Dict[str, StructDefInfo] = {}
        self.opaques: Dict[str, OpaqueDefInfo] = {}
        self.consts: Dict[str, ConstDefInfo] = {}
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
        self.warnings: List[Diagnostic] = []

        self._scopes: List[Dict[str, _VarBinding]] = []
        self._current_return_type: Type = UNIT_TY
        self._in_extern_arg: bool = False
        self._loop_labels: List[Optional[str]] = []
        self._raw_depth: int = 0
        self._strict_pub_modules: Set[str] = set()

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
                self._check_fn_def(item)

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
            cond_opt_unwraps=self.cond_opt_unwraps,
            sizeof_types=self.sizeof_types,
        )
        return TypeCheckResult(typed_program=typed, warnings=tuple(self.warnings))

    # ------------------------------------------------------------------
    # Top-level Collection & Validation
    # ------------------------------------------------------------------

    def _collect_top_items(self) -> None:
        raw_enums: Dict[str, EnumDef] = {}
        raw_structs: Dict[str, StructDef] = {}
        raw_opaques: Dict[str, OpaqueDef] = {}
        seen_fn_names: Set[str] = set()

        # Detect modules that opt into module-level `pub` visibility
        for item in self.prog.items:
            if isinstance(item, FnDef) and item.is_pub:
                self._strict_pub_modules.add(item.span.file)
            elif isinstance(item, StructDef) and (item.is_pub or any(f.is_pub for f in item.fields)):
                self._strict_pub_modules.add(item.span.file)
            elif isinstance(item, EnumDef) and item.is_pub:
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
                if item.name in raw_enums or item.name in raw_structs or item.name in raw_opaques:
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
            elif isinstance(item, StructDef):
                if item.name in _RESERVED_TYPE_NAMES:
                    raise ZcError.single(
                        code="E2004",
                        message=f"cannot redefine built-in type `{item.name}`",
                        span=item.span,
                    )
                if item.name in raw_enums or item.name in raw_structs or item.name in raw_opaques:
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
                )
            elif isinstance(item, OpaqueDef):
                if item.name in _RESERVED_TYPE_NAMES:
                    raise ZcError.single(
                        code="E2004",
                        message=f"cannot redefine built-in type `{item.name}`",
                        span=item.span,
                    )
                if item.name in raw_enums or item.name in raw_structs or item.name in raw_opaques:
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
                fty = resolve_type_expr(
                    f.type_expr, self.enums, self.structs, opaques=self.opaques
                )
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
                                "only integer (`u1`..`u64`, `i1`..`i64`), `bool`, and nested `packed struct` fields are allowed"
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
            )
            packed_visiting.remove(sname)
            packed_resolved.add(sname)
            return cur_bo

        for sname, sinfo in list(self.structs.items()):
            if sinfo.layout == "packed":
                _resolve_packed_bits(sname)

        # Pass 1c: resolve enum variants & forbid ptr<T> inside enums
        for name, edef in raw_enums.items():
            seen_vars: Set[str] = set()
            vars_list: List[EnumVariantInfo] = []
            var_map: Dict[str, EnumVariantInfo] = {}
            for tag, v in enumerate(edef.variants):
                if v.name in seen_vars:
                    raise ZcError.single(
                        code="E2004",
                        message=f"duplicate variant `{v.name}` in enum `{name}`",
                        span=v.span,
                    )
                seen_vars.add(v.name)
                ptypes: List[Type] = []
                for pt_expr in v.payload_types:
                    pty = resolve_type_expr(
                        pt_expr, self.enums, self.structs, opaques=self.opaques
                    )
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
                        cty = resolve_type_expr(
                            item.type_expr, self.enums, self.structs, opaques=self.opaques, allow_void=False
                        )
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

    def _eval_const_int_expr(self, expr: Expr) -> Optional[int]:
        if isinstance(expr, LitExpr) and expr.kind == "int" and isinstance(expr.value, int):
            return expr.value
        if isinstance(expr, IdentExpr) and expr.name in self.consts:
            return self.consts[expr.name].const_int
        if isinstance(expr, UnaryExpr):
            v = self._eval_const_int_expr(expr.operand)
            if v is None:
                return None
            if expr.op == "-":
                return -v
            if expr.op == "~":
                return ~v
            return None
        if isinstance(expr, BinExpr):
            lv = self._eval_const_int_expr(expr.left)
            rv = self._eval_const_int_expr(expr.right)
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
        pty = resolve_type_expr(
            p.type_expr, self.enums, self.structs, opaques=self.opaques, allow_void=False
        )
        exp_mult = mult_from_qual(p.mult)
        if exp_mult is not None:
            mult = exp_mult
        elif is_linear_default(pty, self.enums):
            mult = Mult.ONE
        else:
            mult = Mult.MANY
        eff_by_ref = p.by_ref or (allow_struct_by_ref and p.is_mut and isinstance(pty, StructTy))
        return ParamInfo(
            name=p.name,
            ty=pty,
            mult=mult,
            explicit_mult=exp_mult,
            is_mut=p.is_mut,
            ast_node=p,
            is_self=p.is_self,
            by_ref=eff_by_ref,
        )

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
            ret_ty = resolve_type_expr(
                efn.return_type, self.enums, self.structs, opaques=self.opaques, allow_void=True
            )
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

        fn_ty = FnTy(params=tuple(p.ty for p in params), return_type=ret_ty)
        return ExternFnInfo(
            name=efn.name,
            params=tuple(params),
            return_type=ret_ty,
            fn_type=fn_ty,
            ast_node=efn,
            cimport_header=cimport_header,
        )

    def _is_zeroable_type(self, ty: Type) -> bool:
        if isinstance(ty, PrimTy):
            return ty.name not in ("void", "unit", "cstr")
        if isinstance(ty, (OpaqueTy, PtrTy)):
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
            ret_ty = resolve_type_expr(
                fdef.return_type, self.enums, self.structs, opaques=self.opaques, allow_void=True
            )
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

    def _push_scope(self) -> None:
        self._scopes.append({})

    def _pop_scope(self) -> None:
        self._scopes.pop()

    def _bind(
        self,
        name: str,
        ty: Type,
        is_mut: bool,
        mult: Optional[Mult],
        span: SourceSpan,
    ) -> None:
        self._scopes[-1][name] = _VarBinding(
            name=name, ty=ty, is_mut=is_mut, mult=mult, span=span
        )

    def _lookup(self, name: str) -> Optional[_VarBinding]:
        for scope in reversed(self._scopes):
            if name in scope:
                return scope[name]
        return None

    # ------------------------------------------------------------------
    # Function Body & Statement Checking
    # ------------------------------------------------------------------

    def _check_fn_def(self, fdef: FnDef) -> None:
        finfo = self.fns[fdef.name]
        self._scopes = [{}]
        for p in finfo.params:
            self._bind(p.name, p.ty, p.is_mut, p.explicit_mult, p.ast_node.span)
        saved_ret = self._current_return_type
        saved_loop_labels = self._loop_labels
        saved_raw_depth = self._raw_depth
        self._current_return_type = finfo.return_type
        self._loop_labels = []
        self._raw_depth = 0
        try:
            self._check_block(fdef.body, expected=finfo.return_type)
        finally:
            self._current_return_type = saved_ret
            self._loop_labels = saved_loop_labels
            self._raw_depth = saved_raw_depth
            self._scopes = []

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
        if isinstance(stmt, (ReturnStmt, BreakStmt, ContinueStmt)):
            return True
        if isinstance(stmt, ExprStmt):
            return self._expr_diverges(stmt.expr)
        return False

    def _expr_diverges(self, expr: Expr) -> bool:
        if isinstance(expr, Block):
            return self._block_diverges(expr)
        if isinstance(expr, RegionExpr):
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

    def _check_block(self, block: Block, expected: Optional[Type]) -> Type:
        self._push_scope()
        for st in block.stmts:
            self._check_stmt(st)

        if block.tail_expr is not None:
            if expected is not None:
                res_ty = self._check_expr(block.tail_expr, expected)
            else:
                res_ty = self._synth_expr(block.tail_expr)
        else:
            if self._block_diverges(block) and expected is not None:
                res_ty = expected
            else:
                res_ty = UNIT_TY
                if expected is not None and not is_unit_or_void(expected):
                    self._pop_scope()
                    raise ZcError.single(
                        code="E2001",
                        message=f"block returns `unit`, expected `{expected.pretty()}`",
                        span=block.span,
                    )

        self._pop_scope()
        return self._record_expr(block, res_ty)

    def _check_stmt(self, stmt: Stmt) -> None:
        if isinstance(stmt, LetStmt):
            ann_ty: Optional[Type] = None
            if stmt.type_expr is not None:
                ann_ty = resolve_type_expr(
                    stmt.type_expr, self.enums, self.structs, opaques=self.opaques, allow_void=False
                )
            if ann_ty is not None:
                init_ty = self._check_expr(stmt.init, ann_ty)
            else:
                init_ty = self._synth_expr(stmt.init)
            self._bind_let_pattern(stmt.bind, init_ty, stmt.span)
            return

        if isinstance(stmt, AssignStmt):
            lhs_ty = self._check_lvalue(stmt.target, stmt.span)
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
                    if not is_int_type(rty):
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
            try:
                self._check_cond_inits_and_cond(
                    stmt, stmt.cond_inits, stmt.cond, stmt.is_bare_decl_cond
                )
                self._check_block(stmt.body, expected=None)
            finally:
                self._loop_labels.pop()
                self._pop_scope()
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
            self._bind(stmt.var, idx_ty, is_mut=False, mult=Mult.MANY, span=stmt.span)
            self._loop_labels.append(stmt.label)
            try:
                self._check_block(stmt.body, expected=None)
            finally:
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
            return

        if isinstance(stmt, ReturnStmt):
            if stmt.value is None:
                if not is_unit_or_void(self._current_return_type):
                    raise ZcError.single(
                        code="E2001",
                        message=f"`return;` with no value in function returning `{self._current_return_type.pretty()}`",
                        span=stmt.span,
                    )
            else:
                self._check_expr(stmt.value, self._current_return_type)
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
            )
            return
        if isinstance(bind, TupleBind):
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
            raise ZcError.single(
                code="E2001",
                message=f"undefined variable `{cur.name}` in assignment",
                span=cur.span,
            )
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

        l_unint = self._is_unsuffixed_int_lit(left)
        r_unint = self._is_unsuffixed_int_lit(right)
        l_unflt = allow_float and self._is_unsuffixed_float_lit(left)
        r_unflt = allow_float and self._is_unsuffixed_float_lit(right)

        if l_unint and not r_unint:
            rt = self._synth_expr(right)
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
        if not pred(lt):
            raise ZcError.single(
                code="E2001",
                message=f"expected {kind_desc} type, found `{lt.pretty()}`",
                span=left.span,
            )
        rt = self._check_expr(right, lt)
        return rt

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
                    raise ZcError.single(
                        code="E2001",
                        message=f"undefined variable `{ci.name}` in condition assignment",
                        span=ci.span,
                    )
                if not binding.is_mut:
                    raise ZcError.single(
                        code="E2001",
                        message=f"cannot assign to immutable binding `{ci.name}` in condition",
                        span=ci.span,
                    )
                self._check_expr(ci.init, binding.ty)
            else:
                ann_ty: Optional[Type] = None
                if ci.type_expr is not None:
                    ann_ty = resolve_type_expr(
                        ci.type_expr, self.enums, self.structs, opaques=self.opaques, allow_void=False
                    )
                if ann_ty is not None:
                    init_ty = self._check_expr(ci.init, ann_ty)
                else:
                    init_ty = self._synth_expr(ci.init)
                if is_bare_decl_cond and len(cond_inits) == 1 and isinstance(init_ty, OptionTy):
                    self.cond_opt_unwraps[id(owner_node)] = init_ty.elem
                    self.bind_types[id(ci)] = init_ty.elem
                    self._bind(ci.name, init_ty.elem, is_mut=True, mult=None, span=ci.span)
                    self._record_expr(cond, init_ty.elem)
                    return
                self.bind_types[id(ci)] = init_ty
                self._bind(ci.name, init_ty, is_mut=True, mult=None, span=ci.span)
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
            if is_int_type(rt):
                _check_unint_against(left, rt)
                return
            self._check_expr(left, rt)
            return
        if r_unint and not l_unint:
            lt = self._synth_expr(left)
            if is_int_type(lt):
                _check_unint_against(right, lt)
                return
            self._check_expr(right, lt)
            return
        if l_unflt and not r_unflt:
            rt = self._synth_expr(right)
            self._check_expr(left, rt)
            return
        if r_unflt and not l_unflt:
            lt = self._synth_expr(left)
            self._check_expr(right, lt)
            return

        lt = self._synth_expr(left)
        if is_int_type(lt):
            rt = self._synth_expr(right)
            if is_int_type(rt):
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
            if not is_scalar(rt):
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

    def _check_expr(self, expr: Expr, expected: Type) -> Type:
        if is_unit_or_void(expected):
            expected = UNIT_TY

        if isinstance(expr, LitExpr):
            if expr.kind == "int":
                if expr.suffix is not None:
                    actual: Type = PrimTy(expr.suffix)
                    if actual != expected:
                        raise ZcError.single(
                            code="E2001",
                            message=f"type mismatch: expected `{expected.pretty()}`, found `{actual.pretty()}`",
                            span=expr.span,
                        )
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
                raise ZcError.single(
                    code="E2001",
                    message=f"integer literal cannot have type `{expected.pretty()}`",
                    span=expr.span,
                )
            if expr.kind == "float":
                if expr.suffix is not None:
                    actual_f: Type = PrimTy(expr.suffix)
                    if actual_f != expected:
                        raise ZcError.single(
                            code="E2001",
                            message=f"type mismatch: expected `{expected.pretty()}`, found `{actual_f.pretty()}`",
                            span=expr.span,
                        )
                    return self._record_expr(expr, actual_f)
                if is_float_type(expected):
                    return self._record_expr(expr, expected)
                raise ZcError.single(
                    code="E2001",
                    message=f"floating-point literal cannot have type `{expected.pretty()}`",
                    span=expr.span,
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
                    raise ZcError.single(
                        code="E2001",
                        message=f"type mismatch: expected `{expected.pretty()}`, found `{expr.operand.suffix}`",
                        span=expr.operand.span,
                    )
                self._check_int_lit_range(-expr.operand.value, expected, expr.span)
                self._record_expr(expr.operand, expected)
                return self._record_expr(expr, expected)
            self._check_expr(expr.operand, expected)
            return self._record_expr(expr, expected)

        if isinstance(expr, UnaryExpr) and expr.op == "~" and is_int_type(expected):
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

        if isinstance(expr, BinExpr) and expr.op == "??":
            self._check_expr(expr.left, OptionTy(expected))
            self._check_expr(expr.right, expected)
            return self._record_expr(expr, expected)

        if isinstance(expr, BinExpr) and is_numeric_type(expected):
            if expr.op in ("+", "-", "*", "/"):
                ty = self._unify_numeric_pair(
                    expr.left, expr.right, preferred=expected, allow_float=True
                )
                if ty != expected:
                    raise ZcError.single(
                        code="E2001",
                        message=f"type mismatch: expected `{expected.pretty()}`, found `{ty.pretty()}`",
                        span=expr.span,
                    )
                return self._record_expr(expr, ty)
            if expr.op in ("%", "&", "|", "^", "+%", "-%", "*%", "+|", "-|") and is_int_type(expected):
                ty = self._unify_numeric_pair(
                    expr.left, expr.right, preferred=expected, allow_float=False
                )
                if ty != expected:
                    raise ZcError.single(
                        code="E2001",
                        message=f"type mismatch: expected `{expected.pretty()}`, found `{ty.pretty()}`",
                        span=expr.span,
                    )
                return self._record_expr(expr, ty)
            if expr.op in ("<<", ">>") and is_int_type(expected):
                self._check_expr(expr.left, expected)
                if self._is_unsuffixed_int_lit(expr.right):
                    self._check_expr(expr.right, expected)
                else:
                    rty = self._synth_expr(expr.right)
                    if not is_int_type(rty):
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
                    tf_elem = resolve_type_expr(
                        expr.turbofish_args[0], self.enums, self.structs, opaques=self.opaques, allow_void=False
                    )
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
                    tf_ok = resolve_type_expr(
                        expr.turbofish_args[0], self.enums, self.structs, opaques=self.opaques, allow_void=False
                    )
                    tf_err = resolve_type_expr(
                        expr.turbofish_args[1], self.enums, self.structs, opaques=self.opaques, allow_void=False
                    )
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

        actual = self._synth_expr(expr)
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
            raise ZcError.single(
                code="E2001",
                message=f"type mismatch: expected `{expected.pretty()}`, found `{actual.pretty()}`",
                span=expr.span,
            )
        return actual

    def _synth_expr(self, expr: Expr) -> Type:
        if isinstance(expr, LitExpr):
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

        if isinstance(expr, IdentExpr):
            b = self._lookup(expr.name)
            if b is not None:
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
                return self._record_expr(expr, finfo.fn_type)
            raise ZcError.single(
                code="E2001",
                message=f"undefined identifier `{expr.name}`",
                span=expr.span,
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
            if expr.op == "!":
                self._check_expr(expr.operand, BOOL_TY)
                return self._record_expr(expr, BOOL_TY)
            if expr.op == "~":
                ot = self._synth_expr(expr.operand)
                if not is_int_type(ot):
                    raise ZcError.single(
                        code="E2001",
                        message=f"unary `~` requires integer operand, found `{ot.pretty()}`",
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
            dst_ty = resolve_type_expr(
                expr.target_type, self.enums, self.structs, opaques=self.opaques, allow_void=False
            )
            if is_numeric_type(src_ty) and is_numeric_type(dst_ty):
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
            target_ty = self._synth_expr(expr.target)
            if expr.field == "len" and isinstance(target_ty, (FixedArrayTy, SliceTy, VarArrayTy)):
                return self._record_expr(expr, I64_TY)
            if not isinstance(target_ty, StructTy):
                raise ZcError.single(
                    code="E2001",
                    message=f"field `.{expr.field}` accessed on non-struct type `{target_ty.pretty()}`",
                    span=expr.span,
                )
            sinfo = self.structs[target_ty.name]
            if expr.field not in sinfo.field_map:
                raise ZcError.single(
                    code="E2001",
                    message=f"struct `{target_ty.name}` has no field `{expr.field}`",
                    span=expr.span,
                )
            fld = sinfo.field_map[expr.field]
            self._check_field_visibility(sinfo, fld, expr.span)
            return self._record_expr(expr, fld.ty)

        if isinstance(expr, IndexExpr):
            target_ty = self._synth_expr(expr.target)
            if not isinstance(target_ty, (VarArrayTy, FixedArrayTy, SliceTy)):
                raise ZcError.single(
                    code="E2001",
                    message=f"indexing requires `VarArray<T>`, `[T; N]`, `Slice<T>`, or `MutSlice<T>`, found `{target_ty.pretty()}`",
                    span=expr.span,
                )
            idx_ty = self._synth_expr(expr.index)
            if not is_int_type(idx_ty):
                raise ZcError.single(
                    code="E2001",
                    message=f"array index must be integer, found `{idx_ty.pretty()}`",
                    span=expr.index.span,
                )
            return self._record_expr(expr, target_ty.elem)

        if isinstance(expr, SubSliceExpr):
            buf_ty = self._with_extern_arg(False, lambda: self._synth_expr(expr.target))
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
            start_ty = self._with_extern_arg(False, lambda: self._synth_expr(expr.start))
            if not is_int_type(start_ty):
                raise ZcError.single(
                    code="E2001",
                    message=f"sub-slice start index must be integer, found `{start_ty.pretty()}`",
                    span=expr.start.span,
                )
            end_ty = self._with_extern_arg(False, lambda: self._synth_expr(expr.end))
            if not is_int_type(end_ty):
                raise ZcError.single(
                    code="E2001",
                    message=f"sub-slice end index must be integer, found `{end_ty.pretty()}`",
                    span=expr.end.span,
                )
            return self._record_expr(expr, SliceTy(buf_ty.elem, is_mut=expr.is_mut))

        if isinstance(expr, ArrayRepeatExpr):
            elem_ty = self._synth_expr(expr.value)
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
            elem_ty: Optional[Type] = None
            for el in expr.elems:
                if not self._is_unsuffixed_int_lit(el) and not self._is_unsuffixed_float_lit(el):
                    elem_ty = self._synth_expr(el)
                    break
            if elem_ty is None:
                elem_ty = self._synth_expr(expr.elems[0])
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

        if isinstance(expr, VarArrayNewExpr):
            elem_ty = resolve_type_expr(
                expr.elem_type, self.enums, self.structs, opaques=self.opaques, allow_void=False
            )
            if isinstance(elem_ty, PtrTy) or contains_ptr_type(
                elem_ty, self.structs, self.enums
            ):
                raise ZcError.single(
                    code="E2006",
                    message=f"raw pointer type `{elem_ty.pretty()}` is forbidden inside `VarArray<...>`",
                    span=expr.span,
                )
            cap_ty = self._synth_expr(expr.cap)
            if not is_int_type(cap_ty):
                raise ZcError.single(
                    code="E2001",
                    message=f"`vararray` capacity must be integer, found `{cap_ty.pretty()}`",
                    span=expr.cap.span,
                )
            return self._record_expr(expr, VarArrayTy(elem_ty))

        if isinstance(expr, VarArrayLitExpr):
            elem_ty = resolve_type_expr(
                expr.elem_type, self.enums, self.structs, opaques=self.opaques, allow_void=False
            )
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
            elem_ty = resolve_type_expr(
                expr.elem_type, self.enums, self.structs, opaques=self.opaques, allow_void=False
            )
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
                if not is_int_type(prod_ty):
                    raise ZcError.single(
                        code="E2001",
                        message=f"`chan` producer count must be integer, found `{prod_ty.pretty()}`",
                        span=expr.producers.span,
                    )
            cap_ty = self._synth_expr(expr.cap)
            if not is_int_type(cap_ty):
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
            rty = resolve_type_expr(
                expr.target_type, self.enums, self.structs, opaques=self.opaques, allow_void=False
            )
            self.sizeof_types[id(expr)] = rty
            return self._record_expr(expr, U64_TY)

        if isinstance(expr, ParallelExpr):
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
                    raise ZcError.single(
                        code="E2001",
                        message=f"struct `{expr.name}` has no field `{fname}`",
                        span=fexpr.span,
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
            ty = self._unify_numeric_pair(expr.left, expr.right, allow_float=True)
            return self._record_expr(expr, ty)

        if op in ("%", "&", "|", "^", "+%", "-%", "*%", "+|", "-|"):
            ty = self._unify_numeric_pair(expr.left, expr.right, allow_float=False)
            return self._record_expr(expr, ty)

        if op in ("<<", ">>"):
            lt = self._synth_expr(expr.left)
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
                if not is_int_type(rt):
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
            if expr.else_branch is None:
                self._check_block(expr.then_block, expected=None)
                if expected is not None and not is_unit_or_void(expected):
                    raise ZcError.single(
                        code="E2001",
                        message=f"`if` without `else` returns `unit`, expected `{expected.pretty()}`",
                        span=expr.span,
                    )
                return self._record_expr(expr, UNIT_TY)

            if expected is not None:
                self._check_block(expr.then_block, expected=expected)
                self._pop_scope()
                if isinstance(expr.else_branch, Block):
                    self._check_block(expr.else_branch, expected=expected)
                else:
                    self._check_if_expr(expr.else_branch, expected=expected)
                self._push_scope()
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
                    self._check_block(expr.then_block, expected=inferred_res)
                    self._pop_scope()
                    self._check_block(expr.else_branch, expected=inferred_res)
                    self._push_scope()
                    return self._record_expr(expr, inferred_res)
                if self._is_bare_none(expr.then_block) and not expr.then_block.stmts:
                    s_el = self._is_bare_some(expr.else_branch)
                    if s_el is not None and not expr.else_branch.stmts:
                        self._pop_scope()
                        el_ty = self._synth_expr(s_el.args[0])
                        inferred_opt = OptionTy(el_ty)
                        self._check_block(expr.else_branch, expected=inferred_opt)
                        self._push_scope()
                        self._check_block(expr.then_block, expected=inferred_opt)
                        return self._record_expr(expr, inferred_opt)
                if self._is_bare_none(expr.else_branch) and not expr.else_branch.stmts:
                    s_th = self._is_bare_some(expr.then_block)
                    if s_th is not None and not expr.then_block.stmts:
                        el_ty = self._synth_expr(s_th.args[0])
                        inferred_opt = OptionTy(el_ty)
                        self._check_block(expr.then_block, expected=inferred_opt)
                        self._pop_scope()
                        self._check_block(expr.else_branch, expected=inferred_opt)
                        self._push_scope()
                        return self._record_expr(expr, inferred_opt)

            then_ret = self._block_diverges(expr.then_block)
            else_ret = (
                self._block_diverges(expr.else_branch)
                if isinstance(expr.else_branch, Block)
                else self._expr_diverges(expr.else_branch)
            )

            if then_ret and expr.then_block.tail_expr is None and not else_ret:
                self._check_block(expr.then_block, expected=None)
                self._pop_scope()
                else_ty = (
                    self._check_block(expr.else_branch, expected=None)
                    if isinstance(expr.else_branch, Block)
                    else self._check_if_expr(expr.else_branch, expected=None)
                )
                self._push_scope()
                return self._record_expr(expr, else_ty)

            if else_ret and (
                isinstance(expr.else_branch, Block) and expr.else_branch.tail_expr is None
            ) and not then_ret:
                then_ty = self._check_block(expr.then_block, expected=None)
                self._pop_scope()
                self._check_block(expr.else_branch, expected=then_ty)
                self._push_scope()
                return self._record_expr(expr, then_ty)

            then_ty = self._check_block(expr.then_block, expected=None)
            self._pop_scope()
            if isinstance(expr.else_branch, Block):
                else_ty = self._check_block(expr.else_branch, expected=then_ty)
            else:
                else_ty = self._check_if_expr(expr.else_branch, expected=then_ty)
            self._push_scope()
            return self._record_expr(expr, else_ty)
        finally:
            self._pop_scope()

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
                pty = resolve_type_expr(
                    cp.type_expr, self.enums, self.structs, opaques=self.opaques, allow_void=False
                )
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
            ann_ret = resolve_type_expr(
                expr.return_type, self.enums, self.structs, opaques=self.opaques, allow_void=True
            )
            if ann_ret == VOID_TY:
                ann_ret = UNIT_TY
            if exp_fn is not None and ann_ret != exp_fn.return_type:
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
        saved_raw_depth = self._raw_depth
        self._current_return_type = ann_ret if ann_ret is not None else UNIT_TY
        self._loop_labels = []
        self._raw_depth = 0
        try:
            if ann_ret is not None:
                body_ty = self._check_expr(expr.body, ann_ret)
            else:
                body_ty = self._synth_expr(expr.body)
        finally:
            self._current_return_type = saved_ret
            self._loop_labels = saved_loop_labels
            self._raw_depth = saved_raw_depth
            self._pop_scope()

        fn_ty = FnTy(params=tuple(param_types), return_type=body_ty)
        return self._record_expr(expr, fn_ty)

    def _synth_call_expr(self, expr: CallExpr) -> Type:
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
                    t = resolve_type_expr(
                        expr.turbofish_args[0], self.enums, self.structs, opaques=self.opaques, allow_void=False
                    )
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
                    ok_t = resolve_type_expr(
                        expr.turbofish_args[0], self.enums, self.structs, opaques=self.opaques, allow_void=False
                    )
                    err_t = resolve_type_expr(
                        expr.turbofish_args[1], self.enums, self.structs, opaques=self.opaques, allow_void=False
                    )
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

        # 1B. Method calls on arrays & slices (`arr.len()`, `arr.cap()`, `s.len()`)
        if isinstance(callee, FieldExpr):
            recv_ty = self._with_extern_arg(False, lambda: self._synth_expr(callee.target))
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
                        self.call_targets[id(expr)] = CallTargetInfo(
                            kind="closure", name=callee.field
                        )
                        return self._record_expr(expr, fty.return_type)
            raise ZcError.single(
                code="E2001",
                message=f"type `{recv_ty.pretty()}` has no method `{callee.field}`",
                span=callee.span,
            )

        # 2. IdentExpr: check local variable first (shadowing), then built-ins, externs, fns, ctors
        if isinstance(callee, IdentExpr):
            b = self._lookup(callee.name)
            if b is not None:
                if not isinstance(b.ty, FnTy):
                    raise ZcError.single(
                        code="E2001",
                        message=f"`{callee.name}` has type `{b.ty.pretty()}` and is not callable",
                        span=callee.span,
                    )
                self._record_expr(callee, b.ty)
                self._check_fn_call_args(callee.name, b.ty, expr.args, expr.span, is_extern=False)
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
                zty = resolve_type_expr(
                    expr.turbofish_args[0], self.enums, self.structs, opaques=self.opaques, allow_void=False
                )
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
                arg_ty = self._with_extern_arg(False, lambda: self._synth_expr(arg_expr))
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
                if isinstance(arg_ty, (StructTy, PrimTy)) and is_lvalue(arg_expr):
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
                    t = resolve_type_expr(
                        expr.turbofish_args[0], self.enums, self.structs, opaques=self.opaques, allow_void=False
                    )
                    self._with_extern_arg(False, lambda: self._check_expr(expr.args[0], t))
                else:
                    t = self._with_extern_arg(False, lambda: self._synth_expr(expr.args[0]))
                self.call_targets[id(expr)] = CallTargetInfo(
                    kind="option_some", name="Some", enum_name="Option", tag=0
                )
                return self._record_expr(expr, OptionTy(t))

            if name in ("len", "cap"):
                if len(expr.args) != 1:
                    raise ZcError.single(
                        code="E2001",
                        message=f"`{name}` expects 1 argument, found {len(expr.args)}",
                        span=expr.span,
                    )
                arg_ty = self._with_extern_arg(False, lambda: self._synth_expr(expr.args[0]))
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
                    ok_t = resolve_type_expr(
                        expr.turbofish_args[0], self.enums, self.structs, opaques=self.opaques, allow_void=False
                    )
                    err_t = resolve_type_expr(
                        expr.turbofish_args[1], self.enums, self.structs, opaques=self.opaques, allow_void=False
                    )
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
                self._check_fn_call_args(name, efn.fn_type, expr.args, expr.span, is_extern=True)
                self.call_targets[id(expr)] = CallTargetInfo(kind="extern", name=name)
                return self._record_expr(expr, efn.return_type)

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
                if not (is_signed_int_type(rty) or is_float_type(rty)):
                    raise ZcError.single(
                        code="E2001",
                        message=f"`abs` requires signed integer or floating-point operand, found `{rty.pretty()}`",
                        span=expr.args[0].span,
                    )
                self.call_targets[id(expr)] = CallTargetInfo(kind="builtin", name="abs")
                return self._record_expr(expr, rty)

            if name in ("raw_read", "raw_write", "ptr_add"):
                if self._raw_depth <= 0:
                    raise ZcError.single(
                        code="E2008",
                        message=f"`{name}(...)` is only allowed inside a `raw {{ ... }}` block",
                        span=expr.span,
                        hint=f"wrap `{name}(...)` in `raw {{ ... }}`",
                    )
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
                self._check_fn_call_args(name, finfo.fn_type, expr.args, expr.span, is_extern=False)
                by_ref_lvalues: List[Tuple[ParamInfo, Optional[Tuple[Any, ...]]]] = []
                for arg, pinfo in zip(expr.args, finfo.params):
                    if pinfo.by_ref:
                        if not is_lvalue(arg):
                            raise ZcError.single(
                                code="E2001",
                                message=f"`mut` parameter `{pinfo.name}` of `{name}` requires a mutable lvalue",
                                span=arg.span,
                            )
                        self._check_lvalue(arg, expr.span)
                        lpath = self._extract_lvalue_path(arg)
                        for prev_pinfo, prev_path in by_ref_lvalues:
                            if self._lvalue_paths_may_alias(prev_path, lpath):
                                root = str(lpath[0]) if lpath else "<expr>"
                                raise ZcError.single(
                                    code="E2012",
                                    message=(
                                        f"Law of Exclusivity violation: mutable reference argument `{root}` "
                                        f"cannot be passed simultaneously to `mut` parameters "
                                        f"`{prev_pinfo.name}` and `{pinfo.name}` of `{name}`"
                                    ),
                                    span=arg.span,
                                    hint="pass distinct non-overlapping mutable lvalues to each `mut` parameter",
                                )
                        by_ref_lvalues.append((pinfo, lpath))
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

            raise ZcError.single(
                code="E2001",
                message=f"undefined function or constructor `{name}`",
                span=callee.span,
            )

        # 3. General callable expression (e.g. inline closure call)
        callee_ty = self._with_extern_arg(False, lambda: self._synth_expr(callee))
        if not isinstance(callee_ty, FnTy):
            raise ZcError.single(
                code="E2001",
                message=f"expression of type `{callee_ty.pretty()}` is not callable",
                span=callee.span,
            )
        self._check_fn_call_args("<closure>", callee_ty, expr.args, expr.span, is_extern=False)
        self.call_targets[id(expr)] = CallTargetInfo(kind="closure", name="<closure>")
        return self._record_expr(expr, callee_ty.return_type)

    def _with_extern_arg(self, flag: bool, fn):  # type: ignore[no-untyped-def]
        saved = self._in_extern_arg
        self._in_extern_arg = flag
        try:
            return fn()
        finally:
            self._in_extern_arg = saved

    def _check_fn_call_args(
        self,
        fn_name: str,
        fn_ty: FnTy,
        args: Tuple[Expr, ...],
        span: SourceSpan,
        *,
        is_extern: bool,
    ) -> None:
        if len(args) != len(fn_ty.params):
            raise ZcError.single(
                code="E2001",
                message=f"`{fn_name}` expects {len(fn_ty.params)} argument(s), found {len(args)}",
                span=span,
            )
        for arg, pty in zip(args, fn_ty.params):
            self._with_extern_arg(is_extern, lambda a=arg, t=pty: self._check_expr(a, t))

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
            if isinstance(expr.index, LitExpr) and expr.index.kind == "int":
                return base + (("ic", expr.index.value),)
            return base + (("idyn", None),)
        return None

    @staticmethod
    def _lvalue_paths_may_alias(
        p1: Optional[Tuple[Any, ...]], p2: Optional[Tuple[Any, ...]]
    ) -> bool:
        """Return True iff two lvalue paths may refer to overlapping memory locations."""
        if p1 is None or p2 is None or not p1 or not p2:
            return False
        if p1[0] != p2[0]:
            return False
        for s1, s2 in zip(p1[1:], p2[1:]):
            if s1 == s2:
                continue
            if s1[0] == "idyn" or s2[0] == "idyn":
                return True
            return False
        return True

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

    # ------------------------------------------------------------------
    # Match & Pattern Checking + Maranget Exhaustiveness
    # ------------------------------------------------------------------

    def _check_match_expr(
        self, expr: MatchExpr, expected: Optional[Type]
    ) -> Type:
        scrut_ty = self._synth_expr(expr.scrutinee)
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

        arm_types: List[Optional[Type]] = []
        arm_diverges: List[bool] = []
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
            self._check_pattern(arm.pattern, scrut_ty)
            diverges = self._expr_diverges(arm.body)
            if expected_arm is not None:
                aty = self._check_expr(arm.body, expected_arm)
            elif diverges and isinstance(arm.body, Block) and arm.body.tail_expr is None:
                self._check_block(arm.body, expected=None)
                aty = None
            else:
                aty = self._synth_expr(arm.body)
                if not diverges:
                    expected_arm = aty
            self._pop_scope()
            arm_types.append(aty)
            arm_diverges.append(diverges)

        # Resolve final match expression type
        res_ty: Optional[Type] = expected
        if res_ty is None:
            for aty, div in zip(arm_types, arm_diverges):
                if aty is not None and not div:
                    res_ty = aty
                    break
            if res_ty is None:
                for aty in arm_types:
                    if aty is not None:
                        res_ty = aty
                        break
            if res_ty is None:
                res_ty = UNIT_TY

        # Re-verify all non-diverging arms match res_ty
        for arm, aty, div in zip(expr.arms, arm_types, arm_diverges):
            if aty is not None and aty != res_ty and not (
                div and isinstance(arm.body, Block) and arm.body.tail_expr is None
            ):
                raise ZcError.single(
                    code="E2001",
                    message=f"match arm returns `{aty.pretty()}`, expected `{res_ty.pretty()}`",
                    span=arm.body.span,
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
            if pat.kind == "int":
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
                _walk_expr(st.init, inner_depth, inner_labels)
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
        if isinstance(expr, LitExpr) and expr.kind == "int" and isinstance(expr.value, int):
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
                return self._extract_par_affine(expr.expr, loop_var, local_affine)
            return None
        if isinstance(expr, BinExpr):
            la = self._extract_par_affine(expr.left, loop_var, local_affine)
            ra = self._extract_par_affine(expr.right, loop_var, local_affine)
            if la is None or ra is None:
                return None
            a1, b1 = la
            a2, b2 = ra
            if expr.op in ("+", "+%"):
                return (a1 + a2, b1 + b2)
            if expr.op in ("-", "-%"):
                return (a1 - a2, b1 - b2)
            if expr.op in ("*", "*%"):
                if a1 == 0:
                    return (b1 * a2, b1 * b2)
                if a2 == 0:
                    return (a1 * b2, b1 * b2)
                return None
            if expr.op == "<<" and a2 == 0 and 0 <= b2 <= 62:
                scale = 1 << b2
                return (a1 * scale, b1 * scale)
        return None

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

    def _verify_par_body_accesses(
        self,
        body: Block,
        *,
        loop_var: str,
        outer_names: Set[str],
        allow_array_writes: bool,
        construct: str,
    ) -> None:
        """Verify data-race freedom of `par for` (Farkas exact integer test) or `par reduce` (strict purity)."""
        # Access entries: (arr_name, is_write, affine_or_none, span)
        accesses: List[Tuple[str, bool, Optional[Tuple[int, int]], SourceSpan]] = []
        write_index_ids: Set[int] = set()

        def _walk_block(
            blk: Block,
            local_names: Set[str],
            local_affine: Dict[str, Optional[Tuple[int, int]]],
        ) -> None:
            cur_locals = set(local_names)
            cur_aff = dict(local_affine)
            for st in blk.stmts:
                _walk_stmt(st, cur_locals, cur_aff)
            if blk.tail_expr is not None:
                _walk_expr(blk.tail_expr, cur_locals, cur_aff)

        def _walk_stmt(
            st: Stmt,
            local_names: Set[str],
            local_affine: Dict[str, Optional[Tuple[int, int]]],
        ) -> None:
            if isinstance(st, LetStmt):
                _walk_expr(st.init, local_names, local_affine)
                bnames = self._collect_bind_names(st.bind)
                if isinstance(st.bind, IdentBind):
                    aff = self._extract_par_affine(st.init, loop_var, local_affine)
                    local_affine[st.bind.name] = aff
                else:
                    for bn in bnames:
                        local_affine[bn] = None
                local_names.update(bnames)
                return

            if isinstance(st, AssignStmt):
                root, first_idx = self._lvalue_root_and_first_index(st.target)
                if root is not None and root not in local_names and root in outer_names:
                    if not allow_array_writes:
                        raise ZcError.single(
                            code="E5101",
                            message=(
                                f"data race in `{construct}`: reduction body must be pure and "
                                f"cannot mutate outer variable `{root}`"
                            ),
                            span=st.span,
                            hint="compute each iteration's contribution purely without mutating outer state",
                        )
                    if first_idx is None:
                        op_hint = st.op if st.op in ("+", "*", "^") else "+"
                        raise ZcError.single(
                            code="E5101",
                            message=(
                                f"data race in `par for`: cannot mutate outer scalar variable `{root}` "
                                "across parallel iterations"
                            ),
                            span=st.span,
                            hint=f"use `par reduce({op_hint}) {loop_var} in ... {{ ... }}` for deterministic parallel reduction",
                        )
                    # Array/slice element write on outer buffer `root[idx]`
                    aff = self._extract_par_affine(first_idx.index, loop_var, local_affine)
                    accesses.append((root, True, aff, st.span))
                    write_index_ids.add(id(first_idx))
                    # Walk sub-expressions inside target index (e.g. `idx[i]` in `a[idx[i]] = 1`)
                    _walk_expr(first_idx.index, local_names, local_affine)
                    _walk_expr(st.value, local_names, local_affine)
                    return

                # Local variable mutation inside loop body: invalidate its affine alias
                if root is not None and root in local_affine:
                    local_affine[root] = None
                _walk_expr(st.target, local_names, local_affine)
                _walk_expr(st.value, local_names, local_affine)
                return

            if isinstance(st, WhileStmt):
                wl = set(local_names)
                wa = dict(local_affine)
                for ci in st.cond_inits:
                    _walk_expr(ci.init, wl, wa)
                    if ci.is_decl:
                        wl.add(ci.name)
                        wa[ci.name] = None
                    elif ci.name not in wl and ci.name in outer_names:
                        raise ZcError.single(
                            code="E5101",
                            message=f"data race in `{construct}`: cannot mutate outer variable `{ci.name}`",
                            span=ci.span,
                        )
                _walk_expr(st.cond, wl, wa)
                _walk_block(st.body, wl, wa)
                return

            if isinstance(st, ForStmt):
                _walk_expr(st.start, local_names, local_affine)
                _walk_expr(st.end, local_names, local_affine)
                fl = set(local_names) | {st.var}
                fa = dict(local_affine)
                fa[st.var] = None
                _walk_block(st.body, fl, fa)
                return

            if isinstance(st, ParForStmt):
                _walk_expr(st.start, local_names, local_affine)
                _walk_expr(st.end, local_names, local_affine)
                fl = set(local_names) | {st.var}
                fa = dict(local_affine)
                fa[st.var] = None
                _walk_block(st.body, fl, fa)
                return

            if isinstance(st, ExprStmt):
                _walk_expr(st.expr, local_names, local_affine)
                return

            if isinstance(st, ReturnStmt) and st.value is not None:
                _walk_expr(st.value, local_names, local_affine)

        def _walk_expr(
            e: Expr,
            local_names: Set[str],
            local_affine: Dict[str, Optional[Tuple[int, int]]],
        ) -> None:
            if isinstance(e, IndexExpr):
                if id(e) not in write_index_ids:
                    root, _ = self._lvalue_root_and_first_index(e.target)
                    if root is not None and root not in local_names and root in outer_names:
                        aff = self._extract_par_affine(e.index, loop_var, local_affine)
                        accesses.append((root, False, aff, e.span))
                _walk_expr(e.target, local_names, local_affine)
                _walk_expr(e.index, local_names, local_affine)
                return
            if isinstance(e, CallExpr):
                ct = self.call_targets.get(id(e))
                # Reject mutating builtins (`push`, `pop`, `send`, `recv`, `try_recv`) on outer vars
                if ct is not None and ct.kind == "builtin" and ct.name in ("push", "pop", "send", "recv", "try_recv"):
                    if e.args:
                        arg_root, _ = self._lvalue_root_and_first_index(e.args[0])
                        if arg_root is not None and arg_root not in local_names and arg_root in outer_names:
                            raise ZcError.single(
                                code="E5101",
                                message=(
                                    f"data race in `{construct}`: cannot call `{ct.name}` on outer "
                                    f"variable `{arg_root}` across parallel iterations"
                                ),
                                span=e.span,
                            )
                # Reject passing outer variables to `mut` parameters of callees
                if ct is not None and ct.kind == "fn" and ct.name in self.fns:
                    callee_info = self.fns[ct.name]
                    for pinfo, aexpr in zip(callee_info.params, e.args):
                        if pinfo.is_mut:
                            arg_root, _ = self._lvalue_root_and_first_index(aexpr)
                            if arg_root is not None and arg_root not in local_names and arg_root in outer_names:
                                raise ZcError.single(
                                    code="E5101",
                                    message=(
                                        f"data race in `{construct}`: cannot pass outer variable `{arg_root}` "
                                        f"as `mut` argument to `{ct.name}` across parallel iterations"
                                    ),
                                    span=aexpr.span,
                                )
                _walk_expr(e.callee, local_names, local_affine)
                for a in e.args:
                    _walk_expr(a, local_names, local_affine)
                return
            if isinstance(e, Block):
                _walk_block(e, local_names, local_affine)
            elif isinstance(e, (RegionExpr, RawBlockExpr)):
                _walk_block(e.body, local_names, local_affine)
            elif isinstance(e, IfExpr):
                il = set(local_names)
                ia = dict(local_affine)
                for ci in e.cond_inits:
                    _walk_expr(ci.init, il, ia)
                    if ci.is_decl:
                        il.add(ci.name)
                        ia[ci.name] = None
                    elif ci.name not in il and ci.name in outer_names:
                        raise ZcError.single(
                            code="E5101",
                            message=f"data race in `{construct}`: cannot mutate outer variable `{ci.name}`",
                            span=ci.span,
                        )
                _walk_expr(e.cond, il, ia)
                _walk_block(e.then_block, il, ia)
                if e.else_branch is not None:
                    _walk_expr(e.else_branch, local_names, local_affine)
            elif isinstance(e, MatchExpr):
                _walk_expr(e.scrutinee, local_names, local_affine)
                for arm in e.arms:
                    al = set(local_names) | self._collect_pat_names(arm.pattern)
                    aa = dict(local_affine)
                    for pn in al - local_names:
                        aa[pn] = None
                    _walk_expr(arm.body, al, aa)
            elif isinstance(e, ParReduceExpr):
                _walk_expr(e.start, local_names, local_affine)
                _walk_expr(e.end, local_names, local_affine)
                rl = set(local_names) | {e.var}
                ra = dict(local_affine)
                ra[e.var] = None
                _walk_block(e.body, rl, ra)
            elif isinstance(e, BinExpr):
                _walk_expr(e.left, local_names, local_affine)
                _walk_expr(e.right, local_names, local_affine)
            elif isinstance(e, UnaryExpr):
                _walk_expr(e.operand, local_names, local_affine)
            elif isinstance(e, TernaryExpr):
                _walk_expr(e.cond, local_names, local_affine)
                _walk_expr(e.then_expr, local_names, local_affine)
                _walk_expr(e.else_expr, local_names, local_affine)
            elif isinstance(e, ChainedCmpExpr):
                for opnd in e.operands:
                    _walk_expr(opnd, local_names, local_affine)
            elif isinstance(e, FieldExpr):
                _walk_expr(e.target, local_names, local_affine)
            elif isinstance(e, TupleIndexExpr):
                _walk_expr(e.target, local_names, local_affine)
            elif isinstance(e, CastExpr):
                _walk_expr(e.expr, local_names, local_affine)
            elif isinstance(e, SubSliceExpr):
                _walk_expr(e.target, local_names, local_affine)
                _walk_expr(e.start, local_names, local_affine)
                _walk_expr(e.end, local_names, local_affine)
            elif isinstance(e, TupleExpr):
                for el in e.elems:
                    _walk_expr(el, local_names, local_affine)
            elif isinstance(e, ArrayLitExpr):
                for el in e.elems:
                    _walk_expr(el, local_names, local_affine)
            elif isinstance(e, ArrayRepeatExpr):
                _walk_expr(e.value, local_names, local_affine)
            elif isinstance(e, StructLitExpr):
                for _, fe in e.fields:
                    _walk_expr(fe, local_names, local_affine)
            elif isinstance(e, TryExpr):
                _walk_expr(e.expr, local_names, local_affine)
            elif isinstance(e, VarArrayNewExpr):
                _walk_expr(e.cap, local_names, local_affine)
            elif isinstance(e, VarArrayLitExpr):
                for el in e.elems:
                    _walk_expr(el, local_names, local_affine)
            elif isinstance(e, ParallelExpr):
                _walk_expr(e.shared, local_names, local_affine)
                _walk_expr(e.left, local_names, local_affine)
                _walk_expr(e.right, local_names, local_affine)
            elif isinstance(e, ClosureExpr):
                cl = set(local_names) | {cp.name for cp in e.params}
                ca = dict(local_affine)
                for cp in e.params:
                    ca[cp.name] = None
                _walk_expr(e.body, cl, ca)

        _walk_block(body, {loop_var}, {})

        if not allow_array_writes:
            return

        # Group accesses by array name and run exact integer Farkas / GCD check on every written array
        by_arr: Dict[str, List[Tuple[bool, Optional[Tuple[int, int]], SourceSpan]]] = {}
        for arr_name, is_write, aff, sp in accesses:
            by_arr.setdefault(arr_name, []).append((is_write, aff, sp))

        for arr_name, accs in by_arr.items():
            writes = [a for a in accs if a[0]]
            if not writes:
                continue  # Read-only array: always race-free!

            for is_write, aff, sp in accs:
                if aff is None:
                    kind_s = "write" if is_write else "read"
                    raise ZcError.single(
                        code="E5101",
                        message=(
                            f"cannot prove race-freedom for non-affine {kind_s} index "
                            f"`{arr_name}[...]` in `par for`"
                        ),
                        span=sp,
                        hint=f"index `{arr_name}` with an affine expression `a * {loop_var} + b`",
                    )
                if is_write and aff[0] == 0:
                    raise ZcError.single(
                        code="E5101",
                        message=(
                            f"Farkas loop-carried dependency on `{arr_name}`: "
                            f"iteration {loop_var}=0 and {loop_var}=1 both write `{arr_name}[{aff[1]}]`"
                        ),
                        span=sp,
                        hint=f"index `{arr_name}` with a non-zero stride in `{loop_var}` or use `par reduce`",
                    )

            # Pairwise Farkas / Diophantine check: every write `w` vs every access `other` on `arr_name`
            for w_idx, (w_is_write, w_aff, w_sp) in enumerate(accs):
                if not w_is_write:
                    continue
                assert w_aff is not None
                a1, b1 = w_aff
                for o_idx, (o_is_write, o_aff, o_sp) in enumerate(accs):
                    if o_idx == w_idx:
                        continue  # Injective because a1 != 0
                    assert o_aff is not None
                    a2, b2 = o_aff
                    if a1 == a2 and b1 == b2:
                        continue  # Same index iff i == j because a1 != 0
                    witness = self._find_diophantine_witness(a1, b1, a2, b2)
                    if witness is not None:
                        i_w, i_o, idx_val = witness
                        other_act = "writes" if o_is_write else "reads"
                        raise ZcError.single(
                            code="E5101",
                            message=(
                                f"Farkas loop-carried dependency on `{arr_name}`: "
                                f"iteration {loop_var}={i_w} writes `{arr_name}[{idx_val}]` while "
                                f"iteration {loop_var}={i_o} {other_act} `{arr_name}[{idx_val}]`"
                            ),
                            span=w_sp,
                            hint="use disjoint affine index sets or sequential `for` for loop-carried recurrences",
                        )

    def _current_outer_var_names(self) -> Set[str]:
        names: Set[str] = set()
        for scope in self._scopes:
            names.update(scope.keys())
        return names

    def _check_par_for_stmt(self, stmt: ParForStmt) -> None:
        idx_ty = self._unify_numeric_pair(stmt.start, stmt.end)
        self._check_par_control_flow(stmt.body, construct="par for")
        outer_names = self._current_outer_var_names()
        saved_labels = self._loop_labels
        self._loop_labels = []
        self._push_scope()
        self._bind(stmt.var, idx_ty, is_mut=False, mult=Mult.MANY, span=stmt.span)
        try:
            self._check_block(stmt.body, expected=None)
        finally:
            self._pop_scope()
            self._loop_labels = saved_labels
        self._verify_par_body_accesses(
            stmt.body,
            loop_var=stmt.var,
            outer_names=outer_names,
            allow_array_writes=True,
            construct="par for",
        )

    def _check_par_reduce_expr(
        self, expr: ParReduceExpr, *, expected: Optional[Type]
    ) -> Type:
        idx_ty = self._unify_numeric_pair(expr.start, expr.end)
        self._check_par_control_flow(expr.body, construct=f"par reduce({expr.op})")
        outer_names = self._current_outer_var_names()
        saved_labels = self._loop_labels
        self._loop_labels = []
        self._push_scope()
        self._bind(expr.var, idx_ty, is_mut=False, mult=Mult.MANY, span=expr.span)
        body_exp = expected if (expected is not None and expected in INT_TYPES) else None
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
            raise ZcError.single(
                code="E5102",
                message=(
                    f"non-associative floating-point `par reduce({expr.op})` on `{res_ty.pretty()}` "
                    "breaks bit-exact determinism across thread counts; use exact integer/fixed-point "
                    "arithmetic or `min`/`max`"
                ),
                span=expr.span,
                hint="convert values to exact integer/fixed-point (`i8..i64` / `u8..u64`) for bit-exact `par reduce`",
            )
        if res_ty not in INT_TYPES:
            raise ZcError.single(
                code="E5102",
                message=(
                    f"`par reduce({expr.op})` requires an exact integer type (`i8..i64` / `u8..u64`), "
                    f"found `{res_ty.pretty()}`"
                ),
                span=expr.span,
            )
        if expected is not None and res_ty != expected:
            raise ZcError.single(
                code="E2001",
                message=f"type mismatch: expected `{expected.pretty()}`, found `{res_ty.pretty()}`",
                span=expr.span,
            )
        return self._record_expr(expr, res_ty)


def check_program(prog: Program) -> TypeCheckResult:
    """Run Pass 1 (bidirectional typechecking, Maranget exhaustiveness, FFI/pointer safety)."""
    return TypeChecker(prog).check()


__all__ = ["TypeChecker", "check_program"]
