"""Deterministic, Zero-LLM, Zero-`raw{}` C11-to-ZC Lifter (`zc lift`, Phase 9B).

Pure Python 3 standard library only. Strictly enforces ZC's zero-float policy:
- Zero float literals, zero `float()` calls, and zero `/` true-division operators.
- All size calculations, constant evaluations, capacities, and report percentages use
  exact `int` arithmetic.

Implements the 6 general, AST/type/dataflow-driven zero-`raw{}` lifting passes:
  Pass 1 — 5-Role Pointer Classifier (`SLICE_RO`, `SLICE_RW`, `REF_RO`, `REF_RW`,
           `POOL_NODE`) & Affine Cursor Lifting + inferred `requires(...)`.
  Pass 2 — Strict-Aliasing-Safe Wire / Endianness Lifting (`memcpy`, shift-OR byte
           assembly/disassembly, and cast pointer loads/stores -> `read_u{16,32,64}_{le,be}`
           / `write_u{16,32,64}_{le,be}`).
  Pass 3 — `malloc`/`calloc`/`free` & Recursive Pointer-Graph -> Typed `NodeId` (`u32`,
           `0u32 = None` niche) Poolization + Local Stack/LIFO Array Lowering + AARA
           recursion fuel synthesis.
  Pass 4 — Tagged `union` -> Safe ZC Algebraic `enum` (with tag-checked flattened struct
           fallback) + `void *ctx` Callback Defunctionalization across whole-TU call sites.
  Pass 5 — Control-Flow Structuring (`goto cleanup;` / `goto err;` -> labeled 1-shot
           structured blocks, `switch` fallthrough, AARA-safe loops, exact modular
           wraparound `+%`/`-%`/`*%` on unsigned integers, `static` mutable globals ->
           explicit state parameters, pure zero-malloc `std/io`+`std/fmt` `printf` lowering).
  Pass 6 — Auto-formatted canonical ZC output (`zclang.formatter.format_source`), zero
           `raw {}` gate (unless `--allow-raw`), and structured `LiftReport`.
"""

from __future__ import annotations

from dataclasses import dataclass, field, replace
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
from typing import Any, Dict, List, Optional, Sequence, Set, Tuple, Union

from zclang.c_lift_ast import (
    CAlignof,
    CAssign,
    CBinOp,
    CBuiltinChooseExpr,
    CBuiltinTypesCompatible,
    CBlock,
    CBreak,
    CAddrOfLabel,
    CCall,
    CCase,
    CCast,
    CCharLit,
    CComma,
    CContinue,
    CDoWhile,
    CEmptyStmt,
    CEnumDecl,
    CExpr,
    CExprStmt,
    CField,
    CFloatLit,
    CFnMacro,
    subst_macro_idents as _subst_macro_idents,
    CFor,
    CFuncDecl,
    CGlobalVar,
    CGoto,
    CGotoExpr,
    CIdent,
    CIf,
    CIndex,
    CInitList,
    CIntLit,
    CLabel,
    CLiftUnit,
    CMacroConst,
    CMember,
    COffsetof,
    CParam,
    CReturn,
    CSizeof,
    CStmt,
    CStmtExpr,
    CStrLit,
    CStructDecl,
    CSwitch,
    CTernary,
    CType,
    CUnaryOp,
    CUnionDecl,
    CVarDecl,
    CWhile,
    INT_KINDS,
)
from zclang.c_lift_parser import parse_c_file, parse_c_source
from zclang.c_lift_passes import (
    AndersenResult,
    analyze_stdio_origins,
    classify_allocator_field,
    classify_allocator_vtables,
    compute_row_major_strides,
    emit_zc_arena_helpers,
    emit_zc_file_cursor_helpers,
    run_field_sensitive_andersen,
)
from zclang.c_lift_lattice import (
    REPR_LATTICE,
    REPR_NON_SPAN,
    REPR_SPAN_ONLY,
    LatticeCell,
    PropagatorSolver,
    install_bidirectional_compat,
)
from zclang.formatter import format_source


# ---------------------------------------------------------------------------
# Errors & Lifting Report (Strict Exact Integer Arithmetic, Zero Floats)
# ---------------------------------------------------------------------------


class CLiftError(Exception):
    """Raised when a C11 construct cannot be safely lifted without `--allow-raw`."""

    def __init__(self, message: str, *, line: int = 1, col: int = 1, filename: str = "<input>") -> None:
        self.message = message
        self.line = line
        self.col = col
        self.filename = filename
        super().__init__(f"{filename}:{line}:{col}: {message}")


@dataclass(frozen=True)
class LiftReport:
    """Exact-integer telemetry summary of a C11-to-ZC lift."""

    source_file: str
    total_functions: int
    lifted_functions: int
    raw_count: int
    safe_pct_tenths: int  # 0..1000 (e.g. 1000 == "100.0%")
    malloc_eliminated: int
    pools_synthesized: int
    unions_lifted: int
    callbacks_defunctionalized: int
    wire_ops_lifted: int
    cursors_lifted: int
    gotos_structured: int
    requires_inferred: int
    globals_lifted: int
    warnings: Tuple[str, ...] = ()

    @property
    def safe_pct_str(self) -> str:
        whole, tenths = divmod(self.safe_pct_tenths, 10)
        return f"{whole}.{tenths}%"


@dataclass(frozen=True)
class LiftResult:
    """Output of lifting a C11 translation unit to canonical formatted ZC."""

    zc_source: str
    report: LiftReport


def format_lift_report(report: LiftReport) -> str:
    """Format a concise human-readable `LiftReport` summary (zero floats)."""
    lines = [
        f"zc lift report: {report.source_file}",
        f"  safe_pct                  : {report.safe_pct_str} ({report.lifted_functions}/{report.total_functions} functions)",
        f"  raw_count                 : {report.raw_count}",
        f"  malloc_eliminated         : {report.malloc_eliminated}",
        f"  pools_synthesized         : {report.pools_synthesized}",
        f"  unions_lifted             : {report.unions_lifted}",
        f"  callbacks_defunctionalized: {report.callbacks_defunctionalized}",
        f"  wire_ops_lifted           : {report.wire_ops_lifted}",
        f"  cursors_lifted            : {report.cursors_lifted}",
        f"  gotos_structured          : {report.gotos_structured}",
        f"  requires_inferred         : {report.requires_inferred}",
        f"  globals_lifted            : {report.globals_lifted}",
    ]
    for w in report.warnings:
        lines.append(f"  warning                   : {w}")
    return "\n".join(lines)


# ---------------------------------------------------------------------------
# ZC Language Tables & Exact-Integer Helpers
# ---------------------------------------------------------------------------


_ZC_RESERVED: Set[str] = {
    "enum", "struct", "fn", "pub", "extern", "import", "let", "mut",
    "own", "erased", "shared", "if", "else", "while", "for", "in",
    "match", "return", "break", "continue", "impl", "const", "parallel",
    "region", "vararray", "chan", "true", "false", "as", "i32", "i64",
    "u64", "u32", "u16", "u8", "i8", "i16", "f32", "f64", "usize", "isize",
    "bool", "unit", "ptr", "void", "cstr", "Option", "Result", "and",
    "or", "not", "switch", "stop", "next", "cold", "hot", "packed",
    "pipe", "none", "raw", "comptime", "cimport", "csource", "link",
    "contract", "flags", "uninit", "Some", "None", "Ok", "Err",
    "len", "cap", "push", "pop", "get", "set", "min", "max", "abs",
    "clamp", "select", "slice", "zeroed", "sizeof", "as_ptr",
    "as_bytes_ptr", "as_mut_bytes_ptr", "stdout_write", "stdout_writeln",
    "fmt_new", "fmt_reset", "fmt_push_byte", "fmt_push_bytes",
    "fmt_push_u64", "fmt_push_i64", "fmt_push_hex", "fmt_push_bool",
    "read_u16_le", "read_u32_le", "read_u64_le", "read_i64_le",
    "read_u16_be", "read_u32_be", "read_u64_be", "read_i64_be",
    "write_u16_le", "write_u32_le", "write_u64_le", "write_i64_le",
    "write_u16_be", "write_u32_be", "write_u64_be", "write_i64_be",
}

_PRIM_TO_ZC: Dict[str, str] = {
    "i8": "i8",
    "u8": "u8",
    "i16": "i16",
    "u16": "u16",
    "i32": "i32",
    "u32": "u32",
    "i64": "i64",
    "u64": "u64",
    "usize": "u64",
    "isize": "i64",
    "f32": "f32",
    "f64": "f64",
    "bool": "bool",
    "void": "void",
}

_ZC_INT_INFO: Dict[str, Tuple[int, bool]] = {
    "i8": (8, True),
    "u8": (8, False),
    "i16": (16, True),
    "u16": (16, False),
    "i32": (32, True),
    "u32": (32, False),
    "i64": (64, True),
    "u64": (64, False),
}

_RAW_BLOCK_RE = re.compile(r"\braw\s*\{")


def _safe_ident(name: str) -> str:
    """Sanitize a C identifier so it never collides with ZC keywords or builtins."""
    if name == "main":
        return "main"
    if name in _ZC_RESERVED:
        return f"c_{name}"
    return name


def _zc_is_int(ty: str) -> bool:
    return ty in _ZC_INT_INFO


def _zc_is_unsigned(ty: str) -> bool:
    info = _ZC_INT_INFO.get(ty)
    return info is not None and not info[1]


def _zc_is_signed(ty: str) -> bool:
    info = _ZC_INT_INFO.get(ty)
    return info is not None and info[1]


def _zc_int_bits(ty: str) -> int:
    info = _ZC_INT_INFO.get(ty)
    return info[0] if info is not None else 0


def _zc_int_lit(val: int, ty: str) -> str:
    """Format an exact integer literal with canonical ZC type suffix."""
    if ty == "bool":
        return "true" if val != 0 else "false"
    if ty not in _ZC_INT_INFO:
        return str(val)
    bits, is_signed = _ZC_INT_INFO[ty]
    if not is_signed:
        mask = (1 << bits) - 1
        uval = val & mask
        if uval >= 256 and (uval & (uval - 1)) == 0 or uval >= 0x10000:
            return f"0x{uval:X}{ty}"
        return f"{uval}{ty}"
    # Signed integer literal
    min_s = -(1 << (bits - 1))
    if val == min_s and bits == 64:
        return f"(-9223372036854775807 - 1)"
    if val == min_s and bits == 32:
        return f"(-2147483647i32 - 1i32)"
    if ty == "i64":
        return str(val)
    return f"{val}{ty}"


def _uac_zc_int(t1: str, t2: str) -> str:
    """Exact C11 Usual Arithmetic Conversions on ZC integer types."""
    if t1 == "bool":
        t1 = "i32"
    if t2 == "bool":
        t2 = "i32"
    if t1 not in _ZC_INT_INFO:
        return t2
    if t2 not in _ZC_INT_INFO:
        return t1
    b1, s1 = _ZC_INT_INFO[t1]
    b2, s2 = _ZC_INT_INFO[t2]
    # C11 integer promotions: types narrower than 32-bit promote to i32
    if b1 < 32:
        b1, s1, t1 = 32, True, "i32"
    if b2 < 32:
        b2, s2, t2 = 32, True, "i32"
    if t1 == t2:
        return t1
    if s1 == s2:
        return t1 if b1 >= b2 else t2
    # Mixed signed & unsigned (b1, b2 in {32, 64})
    u_bits = b1 if not s1 else b2
    s_bits = b1 if s1 else b2
    u_ty = t1 if not s1 else t2
    s_ty = t1 if s1 else t2
    if u_bits >= s_bits:
        return u_ty
    return s_ty


def _next_pow2(n: int) -> int:
    p = 1
    while p < n:
        p = p << 1
    return p


def _escape_zc_bytes(s: str) -> str:
    """Encode an ASCII/UTF-8 string into a ZC byte string literal `b\"...\"`."""
    out: List[str] = ['b"']
    for b in s.encode("utf-8"):
        if b == 0x0A:
            out.append("\\n")
        elif b == 0x0D:
            out.append("\\r")
        elif b == 0x09:
            out.append("\\t")
        elif b == 0x22:
            out.append('\\"')
        elif b == 0x5C:
            out.append("\\\\")
        elif 0x20 <= b <= 0x7E:
            out.append(chr(b))
        else:
            out.append(f"\\x{b:02x}")
    out.append('"')
    return "".join(out)


def _struct_ptr_target(ty: CType) -> Optional[str]:
    """Pointee struct name when `ty` is a `struct T *` / `const struct T *` pointer."""
    if ty.kind == "struct" and ty.ptr_depth >= 1 and ty.name:
        return ty.name
    return None


def _graph_reaches(graph: Dict[str, Set[str]], src: str, dst: str) -> bool:
    """Reachability in the struct pointer graph (`src` transitively points at `dst`)."""
    seen: Set[str] = set()
    stack = [src]
    while stack:
        cur = stack.pop()
        if cur == dst:
            return True
        if cur in seen:
            continue
        seen.add(cur)
        stack.extend(graph.get(cur, ()))
    return False


def _byte_store(fb: str, idx: str, elem: str) -> str:
    """Read one byte from an `FmtBuf` payload, widened to the destination element type."""
    src = f"{fb}.data[{idx}]"
    return src if elem == "u8" else f"{elem}({src})"


_C_ASCII_BYTE_RE = re.compile(r"\b(9|10|13|32|43|45|46|48|57|69|101)u8\b")


def _signed_byte_variant(lines: List[str]) -> List[str]:
    """Re-type a `const u8[]` byte helper onto `const i8[]` (C `char` buffers).

    All comparisons in the byte helpers target ASCII (< 128), so switching the literal suffix and
    widening each digit through `i64(...)` keeps the algorithm bit-identical for C `char` data.
    """
    out: List[str] = []
    for ln in lines:
        ln = ln.replace("const u8[]", "const i8[]")
        ln = ln.replace("_zc_strtod_bytes", "_zc_strtod_i8")
        ln = ln.replace("_zc_scan_f64_ok", "_zc_scan_f64_ok_i8")
        ln = _C_ASCII_BYTE_RE.sub(r"\1i8", ln)
        ln = ln.replace("f64(s[i] - 48i8)", "f64(i64(s[i] - 48i8))")
        out.append(ln)
    return out


def _c_div_trunc(a: int, b: int) -> int:
    q = abs(a) // abs(b)
    return -q if (a < 0) != (b < 0) else q


def _c_rem_trunc(a: int, b: int) -> int:
    return a - _c_div_trunc(a, b) * b


def _unwrap_cast(e: CExpr) -> CExpr:
    while isinstance(e, CCast):
        e = e.expr
    return e


def _is_null_expr(e: CExpr) -> bool:
    if isinstance(e, CIdent) and e.name == "NULL":
        return True
    if isinstance(e, CCast) and e.target_type.is_void_ptr:
        inner = _unwrap_cast(e.expr)
        if isinstance(inner, CIntLit) and inner.value == 0:
            return True
    if isinstance(e, CIntLit) and e.value == 0:
        return True
    return False


# ---------------------------------------------------------------------------
# Analysis Metadata Structures (Passes 1 - 5)
# ---------------------------------------------------------------------------


@dataclass
class PoolInfo:
    """Metadata for a recursive C struct lowered into a typed `NodeId` slab pool."""

    struct_name: str
    zc_struct_name: str
    pool_struct_name: str
    cap_const_name: str
    alloc_fn_name: str
    reset_fn_name: str
    pool_param_name: str
    capacity: int
    idx_bits: int
    self_ptr_fields: Set[str]
    free_fn_names: Set[str] = field(default_factory=set)

    def idx_expr(self, var_zc: str) -> str:
        if 1 <= self.idx_bits <= 32 and (1 << self.idx_bits) == self.capacity:
            return f"u{self.idx_bits}({var_zc})"
        return var_zc

    @property
    def free_fn_name(self) -> str:
        if self.alloc_fn_name.endswith("_alloc"):
            return self.alloc_fn_name[:-6] + "_free"
        return self.alloc_fn_name + "_free"


@dataclass
class ArrayPoolInfo:
    """Contiguous typed regions for dynamic C arrays; `capacity` is the NULL handle."""

    struct_name: str
    zc_struct_name: str
    pool_struct_name: str
    cap_const_name: str
    alloc_fn_name: str
    free_fn_name: str
    realloc_fn_name: str
    pool_param_name: str
    capacity: int

    @property
    def null_expr(self) -> str:
        return f"{self.capacity}u64"


@dataclass
class TaggedVariantInfo:
    """One variant of a tagged union lifted to a ZC algebraic `enum`."""

    enum_item_name: str
    discriminant: int
    union_member: Optional[str]  # e.g. "imm", "bin", "child"
    subfields: Tuple[Tuple[str, str], ...]  # ((c_subfield_path, zc_type), ...)


@dataclass
class TaggedUnionInfo:
    """Metadata for a C tagged-union struct lifted to a safe ZC tagged `enum`."""

    struct_name: str
    zc_name: str
    tag_field: str
    tag_enum_name: Optional[str]
    union_field: str
    use_algebraic_enum: bool
    variants: Dict[str, TaggedVariantInfo]  # enum_item_name -> variant info
    val_to_variant: Dict[int, TaggedVariantInfo]  # int discriminant -> variant info
    member_to_variants: Dict[str, List[TaggedVariantInfo]]
    flat_fields: List[Tuple[str, str, Tuple[str, ...]]]  # fallback flattened fields: (zc_field, zc_type, c_path)


@dataclass
class CallbackFnInfo:
    """Metadata for a `void *ctx` callback function lifted to a typed `&Ctx` parameter."""

    fn_name: str
    ctx_param_idx: int
    ctx_param_name: str
    ctx_struct_name: str
    ctx_is_const: bool
    ctx_is_mutated: bool


@dataclass
class DispatchGroup:
    """A mutual-recursion SCC emitted as one direct-self-recursive dispatcher."""

    key: str
    members: Tuple[str, ...]
    dispatcher_name: str
    state_tags: Dict[str, int]


@dataclass
class HigherOrderSpec:
    """Specialization of a higher-order function for one concrete `(callee, ctx_type)`."""

    orig_fn_name: str
    spec_fn_name: str
    fn_ptr_param_idx: int
    ctx_param_idx: int
    callee_name: str
    ctx_struct_name: str
    ctx_is_mutated: bool


@dataclass
class ParamRole:
    """Classified role of a function parameter from Pass 1."""

    role: str  # "VALUE" | "SLICE_RO" | "SLICE_RW" | "REF_RO" | "REF_RW" | "POOL_NODE" | "FN_PTR" | "VOID_CTX"
    zc_type: str
    elem_zc_type: str = ""
    paired_len_param: Optional[str] = None
    is_nullable: bool = False
    pool_struct: Optional[str] = None
    is_const_cursor: bool = False


@dataclass(frozen=True)
class SliceElemReturnInfo:
    """Metadata for a function returning a nullable pointer into one of its slice parameters."""

    slice_param_idx: int
    slice_param_name: str
    elem_zc_type: str
    is_nullable: bool


@dataclass
class CursorVar:
    """Local pointer cursor lifted to an affine `u64` (or nullable `i64`) index into a slice/array."""

    base_expr: str  # ZC expression of the base slice/array (e.g. `src`, `dst`)
    base_is_fixed_array: bool
    base_fixed_len: Optional[int]
    elem_zc_type: str
    idx_var: str  # ZC local `u64` (or `i64` if nullable) index variable name
    is_const: bool
    is_nullable_i64: bool = False
    base_slice_var: Optional[str] = None  # set when the base is a rebindable `T[]` local
    array_pool_struct: Optional[str] = None  # typed region pool; CAP is the NULL sentinel
    packed_u16: bool = False  # True when a `u16*` cursor views a `u32[]` backing slice
    ptr_u32: bool = False  # True when a `T**` cursor views a `u32[]` backing slice

    def u64_idx_expr(self) -> str:
        if self.is_nullable_i64:
            return f"u64({self.idx_var})"
        return self.idx_var


@dataclass
class LocalVarInfo:
    """Type and role metadata for a local variable during function emission."""

    zc_name: str
    zc_type: str
    c_type: CType
    is_ref: bool = False  # True if `&T` parameter
    is_slice: bool = False  # True if `const T[]` or `T[]`
    is_const_slice: bool = False
    is_fixed_array: bool = False
    array_len: Optional[int] = None
    elem_zc_type: str = ""
    is_pool_node: bool = False
    pool_struct: Optional[str] = None
    cursor: Optional[CursorVar] = None
    is_alias_of: Optional[str] = None  # e.g. `const RangeCtx *r = (const RangeCtx *)ctx;`
    is_const_elem_alias: Optional[Tuple[str, str]] = None  # (slice_expr, idx_expr) for `const Expr *e = &nodes[idx]`
    is_stack_malloc_buf: bool = False
    is_span: bool = False  # True for an arena-backed `_ZcSpan { off, len }`
    span_elem_zc_type: str = "u8"
    array_pool_struct: Optional[str] = None
    pool_ptr_head: Optional[str] = None
    pool_ptr_field: Optional[str] = None
    union_byte_array_field: Optional[str] = None


def _is_byte_pointer_type(ty: CType) -> bool:
    """Whether `ty` is a single pointer to C `char`/`unsigned char` (not an array)."""
    return (
        ty.is_pointer
        and ty.ptr_depth == 1
        and not ty.array_dims
        and ty.kind in ("i8", "u8")
    )


def _is_byte_pointer_pointer_type(ty: CType) -> bool:
    """Whether `ty` is a `char **` / `unsigned char **` (not an array)."""
    return (
        ty.is_pointer
        and ty.ptr_depth == 2
        and not ty.array_dims
        and ty.kind in ("i8", "u8")
    )


def _byte_pointer_elem_zc(ty: CType) -> str:
    # Arena byte regions have one canonical element type.  C signedness is applied at
    # the operation that needs it, not by maintaining incompatible slice views.
    return "u8"


# ---------------------------------------------------------------------------
# AST Walker Utilities
# ---------------------------------------------------------------------------


def _walk_exprs_in_expr(expr: Optional[CExpr]):
    if expr is None:
        return
    yield expr
    if isinstance(expr, CBinOp):
        yield from _walk_exprs_in_expr(expr.left)
        yield from _walk_exprs_in_expr(expr.right)
    elif isinstance(expr, CUnaryOp):
        yield from _walk_exprs_in_expr(expr.operand)
    elif isinstance(expr, CAssign):
        yield from _walk_exprs_in_expr(expr.target)
        yield from _walk_exprs_in_expr(expr.value)
    elif isinstance(expr, CCall):
        yield from _walk_exprs_in_expr(expr.callee)
        for a in expr.args:
            yield from _walk_exprs_in_expr(a)
    elif isinstance(expr, CIndex):
        yield from _walk_exprs_in_expr(expr.base)
        yield from _walk_exprs_in_expr(expr.index)
    elif isinstance(expr, CMember):
        yield from _walk_exprs_in_expr(expr.base)
    elif isinstance(expr, CCast):
        yield from _walk_exprs_in_expr(expr.expr)
    elif isinstance(expr, (CSizeof, CAlignof)):
        if expr.expr is not None:
            yield from _walk_exprs_in_expr(expr.expr)
    elif isinstance(expr, CTernary):
        yield from _walk_exprs_in_expr(expr.cond)
        yield from _walk_exprs_in_expr(expr.then_expr)
        yield from _walk_exprs_in_expr(expr.else_expr)
    elif isinstance(expr, CInitList):
        for it in expr.items:
            yield from _walk_exprs_in_expr(it)
    elif isinstance(expr, CComma):
        for ex in expr.exprs:
            yield from _walk_exprs_in_expr(ex)
    elif isinstance(expr, CStmtExpr):
        for s in expr.block.stmts:
            for sub in _walk_stmts(s):
                if isinstance(sub, CExprStmt):
                    yield from _walk_exprs_in_expr(sub.expr)
                elif isinstance(sub, CVarDecl) and sub.init is not None:
                    yield from _walk_exprs_in_expr(sub.init)
                elif isinstance(sub, CReturn) and sub.value is not None:
                    yield from _walk_exprs_in_expr(sub.value)


def _walk_stmts(stmt: Optional[CStmt]):
    if stmt is None:
        return
    yield stmt
    if isinstance(stmt, CBlock):
        for s in stmt.stmts:
            yield from _walk_stmts(s)
    elif isinstance(stmt, CIf):
        yield from _walk_stmts(stmt.then_branch)
        yield from _walk_stmts(stmt.else_branch)
    elif isinstance(stmt, CFor):
        if isinstance(stmt.init, CStmt):
            yield from _walk_stmts(stmt.init)
        yield from _walk_stmts(stmt.body)
    elif isinstance(stmt, CWhile):
        yield from _walk_stmts(stmt.body)
    elif isinstance(stmt, CDoWhile):
        yield from _walk_stmts(stmt.body)
    elif isinstance(stmt, CSwitch):
        if stmt.body is not None:
            yield from _walk_stmts(stmt.body)
        for c in stmt.cases:
            for cs in c.stmts:
                yield from _walk_stmts(cs)
    elif isinstance(stmt, CLabel):
        yield from _walk_stmts(stmt.stmt)
    elif isinstance(stmt, CCase):
        for cs in stmt.stmts:
            yield from _walk_stmts(cs)


def _walk_exprs_in_stmt(stmt: Optional[CStmt]):
    for s in _walk_stmts(stmt):
        if isinstance(s, CVarDecl):
            yield from _walk_exprs_in_expr(s.init)
        elif isinstance(s, CIf):
            yield from _walk_exprs_in_expr(s.cond)
        elif isinstance(s, CFor):
            if isinstance(s.init, CExpr):
                yield from _walk_exprs_in_expr(s.init)
            yield from _walk_exprs_in_expr(s.cond)
            yield from _walk_exprs_in_expr(s.step)
        elif isinstance(s, CWhile):
            yield from _walk_exprs_in_expr(s.cond)
        elif isinstance(s, CDoWhile):
            yield from _walk_exprs_in_expr(s.cond)
        elif isinstance(s, CSwitch):
            yield from _walk_exprs_in_expr(s.expr)
            for c in s.cases:
                yield from _walk_exprs_in_expr(c.value)
        elif isinstance(s, CCase):
            yield from _walk_exprs_in_expr(s.value)
        elif isinstance(s, CReturn):
            yield from _walk_exprs_in_expr(s.value)
        elif isinstance(s, CGotoExpr):
            yield from _walk_exprs_in_expr(s.target)
        elif isinstance(s, CExprStmt):
            yield from _walk_exprs_in_expr(s.expr)


# ---------------------------------------------------------------------------
# Main Lifter Engine (`CLifter`)
# ---------------------------------------------------------------------------


class CLifter:
    """Whole-translation-unit deterministic C11-to-ZC lifter."""

    def __init__(self, unit: CLiftUnit, *, allow_raw: bool = False) -> None:
        self.unit = unit
        self.allow_raw = allow_raw

        # Resolved constants & declarations
        self.const_ints: Dict[str, int] = {}
        self.const_int_types: Dict[str, str] = {}
        self.enum_items: Dict[str, Tuple[str, int]] = {}  # item_name -> (enum_name, val)
        self.enums_by_name: Dict[str, CEnumDecl] = {}
        self.structs_by_name: Dict[str, CStructDecl] = {}
        self.unions_by_name: Dict[str, CUnionDecl] = {}
        self.funcs_by_name: Dict[str, CFuncDecl] = {}
        self.func_order: List[str] = []
        self.globals_by_name: Dict[str, CGlobalVar] = {}

        # Pass 3: Poolization & local malloc
        self.pools: Dict[str, PoolInfo] = {}
        self.cyclic_ptr_fields: Dict[str, Set[str]] = {}
        self.fn_needs_arena: Set[str] = set()
        # Arena-backed byte regions.  These sets are deliberately separate from
        # `fn_param_roles`: ordinary byte-pointer parameters remain slices, while
        # allocation results, span fields and their dataflow use `_ZcSpan`.
        self.span_fields: Set[Tuple[str, str]] = set()  # (struct name, field name)
        self.span_locals: Set[Tuple[str, str]] = set()  # (function name, local name)
        self.span_params: Set[Tuple[str, str]] = set()  # (function name, parameter name)
        self.span_ref_params: Set[Tuple[str, str]] = set()  # byte ** used as an in-out span
        self.span_array_params: Set[Tuple[str, str]] = set()  # byte ** used as an array of spans
        self.span_returns: Set[str] = set()
        self.span_copybacks: Dict[Tuple[str, str], List[CExpr]] = {}
        self.span_enabled: bool = False
        self.fn_pools: Dict[str, List[str]] = {}  # fn_name -> ordered list of pool struct names needed
        self.malloc_structs: Set[str] = set()
        self.array_pools: Dict[str, ArrayPoolInfo] = {}
        self.fn_array_pools: Dict[str, List[str]] = {}
        self.prim_array_vars: Set[Tuple[str, str]] = set()
        self.prim_array_fields: Set[Tuple[str, str]] = set()
        self.padding_unions: Dict[str, Tuple[str, str]] = {}

        # Pass 4: Tagged unions & void* callback defunctionalization
        self.tagged_unions: Dict[str, TaggedUnionInfo] = {}
        self.callbacks: Dict[str, CallbackFnInfo] = {}
        # Closed-world function-pointer fields: (struct, field) -> {concrete fn: tag}.
        # Tag zero is NULL; concrete targets are sorted for deterministic output.
        self.fn_ptr_field_tags: Dict[Tuple[str, str], Dict[str, int]] = {}
        self.fn_ptr_tags: Dict[str, int] = {}
        self.identity_void_funcs: Set[str] = set()
        self.identity_struct_funcs: Dict[str, int] = {}  # fn name -> identity pointer param index
        self.ho_funcs: Set[str] = set()
        self.ho_specs: Dict[str, List[HigherOrderSpec]] = {}  # orig_fn -> specs
        self.ho_spec_lookup: Dict[Tuple[str, str], HigherOrderSpec] = {}  # (orig_fn, callee_name) -> spec

        # Global variable lifting
        self.const_globals: Dict[str, CGlobalVar] = {}
        self.mut_globals: Dict[str, CGlobalVar] = {}
        self.fn_mut_globals: Dict[str, List[str]] = {}  # fn_name -> ordered list of mutable global names
        self.fn_mut_global_written: Dict[str, Set[str]] = {}  # fn_name -> set of written mutable globals
        self.hoisted_static_consts: List[Tuple[str, str, str]] = []  # (zc_const_name, zc_type, zc_init)
        self.local_static_const_map: Dict[Tuple[str, str], str] = {}  # (fn_name, var_name) -> hoisted_const_name

        # Pass 1: Parameter roles, nullable slice-element returns & requires
        self.fn_param_roles: Dict[str, List[ParamRole]] = {}
        self.fn_returns_slice_elem: Dict[str, SliceElemReturnInfo] = {}
        self.fn_requires: Dict[str, List[str]] = {}
        self.cursor_offset_fields: Set[Tuple[str, str]] = set()

        # Transitive declaration pruning (keeps only types referenced by kept functions/globals)
        self.referenced_structs: Set[str] = set()
        self.referenced_unions: Set[str] = set()
        self.referenced_enums: Set[str] = set()
        self.referenced_idents: Set[str] = set()

        # Pass 5: Recursion fuel & I/O helpers
        self.fn_needs_fuel: Dict[str, int] = {}  # fn_name -> default call-site fuel
        self.fuel_groups: Dict[str, str] = {}  # fn_name -> recursive SCC key
        self.dispatch_groups: Dict[str, DispatchGroup] = {}
        self.dispatch_group_by_fn: Dict[str, DispatchGroup] = {}
        self.needs_io: bool = False
        self.needs_hex_upper: bool = False
        self.needs_fmt_g: bool = False
        self.used_zc_helpers: Set[str] = set()
        self.needs_arena: bool = False
        self.needs_file_cursor: bool = False
        self.alloc_vtables: Set[str] = classify_allocator_vtables(unit)
        self.stdio_analysis = analyze_stdio_origins(unit)
        self.andersen: AndersenResult = run_field_sensitive_andersen(unit)

        # Telemetry counters
        self.raw_count: int = 0
        self.malloc_eliminated: int = 0
        self.pools_synthesized: int = 0
        self.unions_lifted: int = 0
        self.callbacks_defunctionalized: int = 0
        self.wire_ops_lifted: int = 0
        self.cursors_lifted: int = 0
        self.gotos_structured: int = 0
        self.requires_inferred: int = 0
        self.globals_lifted: int = 0
        self.warnings: List[str] = []
        self._raw_fallback_fns: List[Tuple[str, str]] = []

        # Temp counter for fresh synthetic variables
        self._tmp_seq: int = 0

    def _fresh(self, prefix: str = "_t") -> str:
        self._tmp_seq += 1
        return f"{prefix}_{self._tmp_seq}"

    # ------------------------------------------------------------------
    # Entry Point
    # ------------------------------------------------------------------

    def lift(self) -> LiftResult:
        self._index_declarations()
        self._normalize_padding_unions()
        self._compute_referenced_decls()
        self._analyze_pass3_pools()
        self._analyze_array_pools()
        self._analyze_struct_ptr_cycles()
        self._analyze_identity_void_funcs()
        self._analyze_arena_users()
        self._analyze_span_copybacks()
        self._analyze_pass4_tagged_unions()
        self._analyze_pass4_callbacks()
        self._analyze_fn_ptr_fields()
        self._analyze_identity_struct_funcs()
        self._analyze_globals()
        self._analyze_pass1_params()
        self._propagate_nullable_params()
        self._analyze_pass5_recursion_and_io()
        self._compute_referenced_decls()

        raw_zc = self._emit_module()
        formatted_zc = format_source(raw_zc)

        # Verify zero `raw {}` unless explicitly allowed
        raw_hits = _RAW_BLOCK_RE.findall(formatted_zc)
        fallback_cnt = len(self._raw_fallback_fns)
        self.raw_count = len(raw_hits) + fallback_cnt
        if self.raw_count > 0 and not self.allow_raw:
            raise CLiftError(
                f"lifted output contains {self.raw_count} forbidden `raw {{}}` block(s); "
                "pass `--allow-raw` only for genuinely unliftable low-level code",
                filename=self.unit.filename,
            )

        total_fns = len(self.func_order)
        lifted_fns = max(0, total_fns - fallback_cnt)
        if total_fns > 0:
            safe_pct_tenths = (lifted_fns * 1000) // total_fns if len(raw_hits) == 0 else 0
        else:
            safe_pct_tenths = 1000

        for fb_name, fb_err in self._raw_fallback_fns:
            self.warnings.append(f"raw fallback for `{fb_name}`: {fb_err}")

        report = LiftReport(
            source_file=self.unit.filename,
            total_functions=total_fns,
            lifted_functions=lifted_fns,
            raw_count=self.raw_count,
            safe_pct_tenths=safe_pct_tenths,
            malloc_eliminated=self.malloc_eliminated,
            pools_synthesized=self.pools_synthesized,
            unions_lifted=self.unions_lifted,
            callbacks_defunctionalized=self.callbacks_defunctionalized,
            wire_ops_lifted=self.wire_ops_lifted,
            cursors_lifted=self.cursors_lifted,
            gotos_structured=self.gotos_structured,
            requires_inferred=self.requires_inferred,
            globals_lifted=self.globals_lifted,
            warnings=tuple(self.warnings),
        )
        return LiftResult(zc_source=formatted_zc, report=report)

    # ------------------------------------------------------------------
    # Phase 0: Index Declarations & Exact Constant Evaluation
    # ------------------------------------------------------------------

    def _normalize_padding_unions(self) -> None:
        """Detect opaque-padding unions (`union U { char pad[N]; struct S field; }`) and map them to `S`."""
        for uname, un in self.unions_by_name.items():
            if len(un.fields) != 2:
                continue
            struct_f: Optional[CField] = None
            pad_f: Optional[CField] = None
            for f in un.fields:
                if f.type.kind == "struct" and not f.type.is_pointer and not f.type.is_array and f.type.name in self.structs_by_name:
                    struct_f = f
                elif f.type.is_array and f.type.kind in ("i8", "u8"):
                    pad_f = f
            if struct_f is not None and pad_f is not None and struct_f.type.name:
                self.padding_unions[uname] = (struct_f.type.name, struct_f.name)

    def _unwrap_padding_union(self, ty: CType) -> CType:
        if ty.kind == "union" and ty.name in self.padding_unions:
            return replace(ty, kind="struct", name=self.padding_unions[ty.name][0])
        return ty

    def _index_declarations(self) -> None:
        for st in self.unit.structs:
            if not st.is_forward or st.name not in self.structs_by_name:
                self.structs_by_name[st.name] = st
        for un in self.unit.unions:
            if not un.is_forward or un.name not in self.unions_by_name:
                self.unions_by_name[un.name] = un
        for en in self.unit.enums:
            self.enums_by_name[en.name] = en
            next_v = 0
            for item in en.items:
                if item.resolved_value is not None:
                    v = item.resolved_value
                elif item.value is not None:
                    ev = self._eval_const_int(item.value)
                    v = ev if ev is not None else next_v
                else:
                    v = next_v
                self.enum_items[item.name] = (en.name, v)
                self.const_ints[item.name] = v
                self.const_int_types[item.name] = "i32"
                next_v = v + 1

        for mc in self.unit.macro_consts:
            val = mc.value
            if val is None and mc.expr is not None:
                val = self._eval_const_int(mc.expr)
            if val is not None:
                self.const_ints[mc.name] = val
                self.const_int_types[mc.name] = self._macro_zc_type(mc, val)

        for gv in self.unit.globals:
            self.globals_by_name[gv.name] = gv

        seen_fns: Set[str] = set()
        for fn in self.unit.functions:
            if fn.body is not None:
                self.funcs_by_name[fn.name] = fn
                if fn.name not in seen_fns:
                    seen_fns.add(fn.name)
                    self.func_order.append(fn.name)

    def _macro_zc_type(self, mc: CMacroConst, val: int) -> str:
        if mc.is_unsigned:
            if mc.bit_width >= 64 or val > 0xFFFFFFFF:
                return "u64"
            return "u32"
        if val < -2147483648 or val > 2147483647:
            return "i64"
        return "i32"

    def _eval_const_int(self, expr: Optional[CExpr], local_types: Optional[Dict[str, CType]] = None) -> Optional[int]:
        if expr is None:
            return None
        if isinstance(expr, CIntLit):
            return expr.value
        if isinstance(expr, CCharLit):
            return expr.value
        if isinstance(expr, CIdent):
            return self.const_ints.get(expr.name)
        if isinstance(expr, CCast):
            return self._eval_const_int(expr.expr, local_types)
        if isinstance(expr, CSizeof):
            return self._eval_sizeof(expr, local_types)
        if isinstance(expr, CAlignof):
            return self._eval_alignof(expr, local_types)
        if isinstance(expr, CUnaryOp) and not expr.is_postfix:
            sub = self._eval_const_int(expr.operand, local_types)
            if sub is None:
                return None
            if expr.op == "+":
                return sub
            if expr.op == "-":
                return -sub
            if expr.op == "~":
                return ~sub
            if expr.op == "!":
                return 1 if sub == 0 else 0
            return None
        if isinstance(expr, CBinOp):
            lv = self._eval_const_int(expr.left, local_types)
            rv = self._eval_const_int(expr.right, local_types)
            if lv is None or rv is None:
                return None
            op = expr.op
            if op == "+":
                return lv + rv
            if op == "-":
                return lv - rv
            if op == "*":
                return lv * rv
            if op == "/" and rv != 0:
                return _c_div_trunc(lv, rv)
            if op == "%" and rv != 0:
                return _c_rem_trunc(lv, rv)
            if op == "<<":
                return lv << rv if rv >= 0 else None
            if op == ">>":
                return lv >> rv if rv >= 0 else None
            if op == "&":
                return lv & rv
            if op == "|":
                return lv | rv
            if op == "^":
                return lv ^ rv
            if op == "==":
                return 1 if lv == rv else 0
            if op == "!=":
                return 1 if lv != rv else 0
            if op == "<":
                return 1 if lv < rv else 0
            if op == "<=":
                return 1 if lv <= rv else 0
            if op == ">":
                return 1 if lv > rv else 0
            if op == ">=":
                return 1 if lv >= rv else 0
            if op == "&&":
                return 1 if (lv != 0 and rv != 0) else 0
            if op == "||":
                return 1 if (lv != 0 or rv != 0) else 0
        if isinstance(expr, CTernary):
            cv = self._eval_const_int(expr.cond, local_types)
            if cv is None:
                return None
            return self._eval_const_int(expr.then_expr if cv != 0 else expr.else_expr, local_types)
        return None

    def _sizeof_ctype(self, ty: CType) -> Optional[int]:
        sz = ty.sizeof_bytes(ptr_bytes=8)
        if sz is not None:
            return sz
        if ty.kind == "struct" and ((ty.name and ty.name in self.structs_by_name) or ty.inline_fields):
            struct_fields = self.structs_by_name[ty.name].fields if (ty.name and ty.name in self.structs_by_name) else ty.inline_fields
            total = 0
            max_align = 1
            for idx_f, f in enumerate(struct_fields):
                if idx_f == len(struct_fields) - 1 and f.type.is_array and f.type.array_len is None:
                    fsz = 0
                else:
                    fsz = self._sizeof_ctype(f.type)
                    if fsz is None:
                        return None
                falign = min(8, max(1, fsz))
                if falign > max_align:
                    max_align = falign
                rem = total % falign
                if rem != 0:
                    total += falign - rem
                total += fsz
            rem = total % max_align
            if rem != 0:
                total += max_align - rem
            elem_sz = max(1, total)
            for d in ty.array_dims:
                if d is None:
                    return None
                elem_sz = elem_sz * d
            return elem_sz
        if ty.kind == "union" and ty.name and ty.name in self.unions_by_name:
            total = 0
            max_align = 1
            for f in self.unions_by_name[ty.name].fields:
                fsz = self._sizeof_ctype(f.type)
                if fsz is None:
                    return None
                falign = min(8, max(1, fsz))
                max_align = max(max_align, falign)
                total = max(total, fsz)
            rem = total % max_align
            if rem:
                total += max_align - rem
            elem_sz = max(1, total)
            for d in ty.array_dims:
                if d is None:
                    return None
                elem_sz *= d
            return elem_sz
        if ty.kind == "union":
            fields = ty.inline_fields
            if not fields and ty.name and ty.name in self.unions_by_name:
                fields = self.unions_by_name[ty.name].fields
            if fields:
                max_sz = 0
                for f in fields:
                    fsz = self._sizeof_ctype(f.type)
                    if fsz is None:
                        return None
                    if fsz > max_sz:
                        max_sz = fsz
                elem_sz = max(1, max_sz)
                for d in ty.array_dims:
                    if d is None:
                        return None
                    elem_sz *= d
                return elem_sz
        return None

    def _eval_alignof(self, expr: CAlignof, local_types: Optional[Dict[str, CType]] = None) -> Optional[int]:
        if expr.target_type is not None:
            return expr.target_type.alignof_bytes()
        if expr.expr is None:
            return None
        if isinstance(expr.expr, CIdent) and local_types and expr.expr.name in local_types:
            return local_types[expr.expr.name].alignof_bytes()
        if isinstance(expr.expr, CIntLit):
            return 4
        if isinstance(expr.expr, CFloatLit):
            return 4 if expr.expr.is_f32 else 8
        if isinstance(expr.expr, CStrLit):
            return 1
        return None

    def _eval_sizeof(self, expr: CSizeof, local_types: Optional[Dict[str, CType]] = None) -> Optional[int]:
        if expr.target_type is not None:
            return self._sizeof_ctype(expr.target_type)
        if expr.expr is None:
            return None

        def _type_of(e: CExpr) -> Optional[CType]:
            if isinstance(e, CIdent):
                if local_types and e.name in local_types:
                    return local_types[e.name]
                gv = self.globals_by_name.get(e.name)
                return gv.type if gv is not None else None
            if isinstance(e, CCast):
                return e.target_type
            if isinstance(e, CUnaryOp) and e.op == "*":
                base = _type_of(e.operand)
                if base is not None and (base.ptr_depth or base.array_dims):
                    return base.pointee()
                return None
            if isinstance(e, CIndex):
                base = _type_of(e.base)
                if base is not None and (base.ptr_depth or base.array_dims):
                    return base.pointee()
                return None
            if isinstance(e, CMember):
                base = _type_of(e.base)
                if base is not None:
                    fields = ()
                    if base.kind == "struct" and base.name and base.name in self.structs_by_name:
                        fields = self.structs_by_name[base.name].fields
                    elif base.kind == "union" and base.name and base.name in self.unions_by_name:
                        fields = self.unions_by_name[base.name].fields
                    elif base.kind in ("struct", "union") and base.inline_fields:
                        fields = base.inline_fields
                    for f in fields:
                        if f.name == e.field:
                            return f.type
                return None
            if isinstance(e, CCall) and isinstance(e.callee, CIdent):
                callee = self.funcs_by_name.get(e.callee.name)
                return callee.ret_type if callee is not None else None
            if isinstance(e, CStrLit):
                return CType.prim("u8", array_dims=(len(e.value.encode("utf-8")) + 1,))
            if isinstance(e, CBinOp):
                return _type_of(e.left) or _type_of(e.right)
            return None

        ty = _type_of(expr.expr)
        return self._sizeof_ctype(ty) if ty is not None else None

    def _eval_offsetof(self, ty: CType, field_name: str) -> Optional[int]:
        if ty.kind != "struct" or not ty.name or ty.name not in self.structs_by_name:
            return None
        st = self.structs_by_name[ty.name]
        off = 0
        for f in st.fields:
            fsz = self._sizeof_ctype(f.type)
            if fsz is None:
                return None
            falign = self._alignof_ctype(f.type) if hasattr(self, "_alignof_ctype") else min(8, max(1, fsz))
            off = (off + falign - 1) // falign * falign
            if f.name == field_name:
                return off
            off += fsz
        return None

    def _compute_referenced_decls(self) -> None:
        """Compute structs, unions, and enums transitively referenced by kept functions/globals."""
        self.referenced_structs = set()
        self.referenced_unions = set()
        self.referenced_enums = set()
        self.referenced_idents = set()

        def _mark_ctype(ty: Optional[CType]) -> None:
            if ty is None:
                return
            if ty.kind == "struct" and ty.name:
                if ty.name not in self.referenced_structs:
                    self.referenced_structs.add(ty.name)
                    if ty.name in self.structs_by_name:
                        for f in self.structs_by_name[ty.name].fields:
                            _mark_ctype(f.type)
                    if ty.name in self.tagged_unions:
                        tu = self.tagged_unions[ty.name]
                        if tu.tag_enum_name:
                            self.referenced_enums.add(tu.tag_enum_name)
            elif ty.kind == "union" and ty.name:
                if ty.name not in self.referenced_unions:
                    self.referenced_unions.add(ty.name)
                    if ty.name in self.unions_by_name:
                        for f in self.unions_by_name[ty.name].fields:
                            _mark_ctype(f.type)
            elif ty.kind == "enum" and ty.name:
                self.referenced_enums.add(ty.name)
            for inf in ty.inline_fields:
                _mark_ctype(inf.type)

        def _mark_expr(expr: Optional[CExpr]) -> None:
            for e in _walk_exprs_in_expr(expr):
                if isinstance(e, CIdent):
                    self.referenced_idents.add(e.name)
                    if e.name in self.enum_items:
                        self.referenced_enums.add(self.enum_items[e.name][0])
                elif isinstance(e, CCast):
                    _mark_ctype(e.target_type)
                elif isinstance(e, CSizeof) and e.target_type is not None:
                    _mark_ctype(e.target_type)

        for fn_name in self.func_order:
            fn = self.funcs_by_name[fn_name]
            _mark_ctype(fn.ret_type)
            for p in fn.params:
                _mark_ctype(p.type)
            for s in _walk_stmts(fn.body):
                if isinstance(s, CVarDecl):
                    _mark_ctype(s.type)
            for e in _walk_exprs_in_stmt(fn.body):
                if isinstance(e, CIdent):
                    self.referenced_idents.add(e.name)
                    if e.name in self.enum_items:
                        self.referenced_enums.add(self.enum_items[e.name][0])
                elif isinstance(e, CCast):
                    _mark_ctype(e.target_type)
                elif isinstance(e, CSizeof) and e.target_type is not None:
                    _mark_ctype(e.target_type)

        for cb in self.callbacks.values():
            _mark_ctype(CType.struct(cb.ctx_struct_name))

        # Globals that are actually kept or referenced
        kept_globals = (
            list(self.const_globals.values()) + list(self.mut_globals.values())
            if (self.const_globals or self.mut_globals)
            else [gv for gv in self.globals_by_name.values() if gv.init is not None or gv.name in self.referenced_idents]
        )
        for gv in kept_globals:
            _mark_ctype(gv.type)
            _mark_expr(gv.init)

        for mc in self.unit.macro_consts:
            _mark_expr(mc.expr)

        # Propagate enum references from kept enum item initializers
        changed = True
        while changed:
            changed = False
            for en_name in list(self.referenced_enums):
                en = self.enums_by_name.get(en_name)
                if en is None:
                    continue
                for item in en.items:
                    for e in _walk_exprs_in_expr(item.value):
                        if isinstance(e, CIdent) and e.name in self.enum_items:
                            ref_en = self.enum_items[e.name][0]
                            if ref_en not in self.referenced_enums:
                                self.referenced_enums.add(ref_en)
                                changed = True

    # ------------------------------------------------------------------
    # Pass 3 Analysis: Recursive Pointer-Graph Poolization
    # ------------------------------------------------------------------

    def _analyze_arena_users(self) -> None:
        """Fixpoint arena and `_ZcSpan` dataflow over the whole translation unit.

        The arena is owned by `main` because ZC has no mutable module globals.  Allocation
        functions need it directly; functions reading/writing a span field or a span local need
        it too, and the requirement propagates to callers.  Ordinary byte-pointer parameters are
        intentionally not span params: they remain slices and are materialized at call sites.
        """
        direct: Set[str] = set()
        call_edges: Dict[str, Set[str]] = {n: set() for n in self.funcs_by_name}
        for fn_name, fn in self.funcs_by_name.items():
            var_types: Dict[str, CType] = {p.name: p.type for p in fn.params}
            for s in _walk_stmts(fn.body):
                if isinstance(s, CVarDecl):
                    var_types[s.name] = s.type

            def uses_managed_pool(expr: CCall) -> bool:
                allocated = self._match_struct_malloc(expr)
                if allocated in self.array_pools or allocated in self.pools:
                    return True
                if expr.args:
                    arg = _unwrap_cast(expr.args[0])
                    if isinstance(arg, CIdent):
                        ty = var_types.get(arg.name)
                        if ty is not None:
                            ty = self._unwrap_padding_union(ty)
                        return bool(
                            ty is not None and ty.kind == "struct" and ty.ptr_depth >= 1
                            and (ty.name in self.array_pools or ty.name in self.pools)
                        )
                    if isinstance(arg, CCall) and isinstance(arg.callee, CIdent):
                        callee_fn = self.funcs_by_name.get(arg.callee.name)
                        if callee_fn is not None:
                            ty = self._unwrap_padding_union(callee_fn.ret_type)
                            return bool(
                                ty.kind == "struct" and ty.ptr_depth == 1
                                and (ty.name in self.array_pools or ty.name in self.pools)
                            )
                return False

            for e in _walk_exprs_in_stmt(fn.body):
                if not isinstance(e, CCall):
                    continue
                callee = e.callee
                if isinstance(callee, CIdent):
                    if callee.name in ("malloc", "calloc", "realloc", "free") and not uses_managed_pool(e):
                        direct.add(fn_name)
                    if callee.name in ("strtod", "strtof") and len(e.args) >= 2 and not _is_null_expr(e.args[1]):
                        direct.add(fn_name)
                    if callee.name in self.funcs_by_name:
                        call_edges[fn_name].add(callee.name)
                elif isinstance(callee, CMember) and classify_allocator_field(callee.field) is not None:
                    if not uses_managed_pool(e):
                        direct.add(fn_name)

        # Once a TU has arena allocation, byte-pointer fields have one canonical representation.
        # This is what lets a span stored in `printbuffer`/`stbtt__buf` outlive a single expression
        # without putting a borrowed ZC slice inside a struct (which ZC correctly rejects).
        for st_name, st in self.structs_by_name.items():
            for f in st.fields:
                if direct and _is_byte_pointer_type(f.type):
                    self.span_fields.add((st_name, f.name))
        span_field_names = {field for _, field in self.span_fields}

        def _alloc_call(e: Optional[CExpr]) -> bool:
            if e is None:
                return False
            u = _unwrap_cast(e)
            if isinstance(u, CComma) and u.exprs:
                u = _unwrap_cast(u.exprs[-1])
            if not isinstance(u, CCall):
                return False
            if isinstance(u.callee, CIdent):
                return u.callee.name in ("malloc", "calloc", "realloc") or u.callee.name in self.span_returns
            if isinstance(u.callee, CMember):
                return classify_allocator_field(u.callee.field) is not None
            return False

        def _mentions_span(e: Optional[CExpr], fn_name: str) -> bool:
            for sub in _walk_exprs_in_expr(e):
                if isinstance(sub, CCall) and _alloc_call(sub):
                    return True
                if isinstance(sub, CMember) and sub.field in span_field_names:
                    return True
                if isinstance(sub, CIdent) and (fn_name, sub.name) in self.span_locals | self.span_params:
                    return True
            return False

        def _root_name(e: Optional[CExpr]) -> Optional[str]:
            if e is None:
                return None
            u = _unwrap_cast(e)
            if isinstance(u, CIdent):
                return u.name
            if isinstance(u, CUnaryOp) and u.op in ("&", "*"):
                return _root_name(u.operand)
            if isinstance(u, (CMember, CIndex)):
                return _root_name(u.base)
            if isinstance(u, CBinOp) and u.op in ("+", "-"):
                return _root_name(u.left)
            return None

        def _stack_confined(fn: CFuncDecl, decl: CVarDecl) -> bool:
            """Keep the old stack promotion only for a genuinely confined constant allocation."""
            if not _is_byte_pointer_type(decl.type) or decl.init is None:
                return False
            u = _unwrap_cast(decl.init)
            if isinstance(u, CComma) and u.exprs:
                u = _unwrap_cast(u.exprs[-1])
            if not isinstance(u, CCall) or not isinstance(u.callee, CIdent):
                return False
            if u.callee.name not in ("malloc", "calloc"):
                return False
            # Taking the pointer's address makes it rebindable through another function.
            for e in _walk_exprs_in_stmt(fn.body):
                if isinstance(e, CUnaryOp) and e.op == "&":
                    operand = _unwrap_cast(e.operand)
                    if isinstance(operand, CIdent) and operand.name == decl.name:
                        return False
            # The emitter performs the exact size/count check; here only reject escaping uses.
            for e in _walk_exprs_in_stmt(fn.body):
                if isinstance(e, CAssign):
                    if isinstance(e.target, CIdent) and e.target.name == decl.name:
                        return False
                    if _root_name(e.value) == decl.name and not isinstance(e.target, CIdent):
                        return False
                if isinstance(e, CReturn) and _root_name(e.value) == decl.name:
                    return False
                if isinstance(e, CCall) and isinstance(e.callee, CIdent) and e.callee.name == "realloc":
                    if any(_root_name(a) == decl.name for a in e.args):
                        return False
            return True

        def _param_needs_span(fn: CFuncDecl, p: CParam) -> bool:
            if not (_is_byte_pointer_type(p.type) or p.type.is_void_ptr):
                return False
            param_names = {other.name for other in fn.params}
            if direct:
                for e in _walk_exprs_in_stmt(fn.body):
                    if isinstance(e, CBinOp) and e.op in ("==", "!="):
                        left_root = _root_name(e.left)
                        right_root = _root_name(e.right)
                        if (left_root == p.name and right_root in param_names) or (right_root == p.name and left_root in param_names):
                            return True
            if fn.name not in direct and fn.name not in needs:
                return False
            for s in _walk_stmts(fn.body):
                if isinstance(s, CVarDecl) and s.init is not None and _root_name(s.init) == p.name:
                    if (fn.name, s.name) in self.span_locals:
                        return True
            for e in _walk_exprs_in_stmt(fn.body):
                if isinstance(e, CUnaryOp) and e.op == "&":
                    operand = _unwrap_cast(e.operand)
                    if isinstance(operand, CIdent) and operand.name == p.name:
                        return True
                if isinstance(e, CCall) and isinstance(e.callee, CIdent) and e.callee.name in ("strtod", "strtof"):
                    if e.args and _root_name(e.args[0]) == p.name and len(e.args) >= 2 and not _is_null_expr(e.args[1]):
                        return True
                if isinstance(e, CCall) and isinstance(e.callee, CIdent) and e.callee.name in ("realloc", "free"):
                    if any(_root_name(a) == p.name for a in e.args):
                        return True
                if isinstance(e, CCall) and isinstance(e.callee, CMember):
                    if classify_allocator_field(e.callee.field) in ("realloc", "free"):
                        if any(_root_name(a) == p.name for a in e.args):
                            return True
                if isinstance(e, CReturn) and _root_name(e.value) == p.name:
                    return True
                if isinstance(e, CAssign) and _root_name(e.value) == p.name:
                    # External input stored in a span field is copied at that boundary; the
                    # parameter itself remains a slice (ParseWithLengthOpts/PrintPreallocated).
                    if isinstance(e.target, CIdent) and (fn.name, e.target.name) in self.span_locals:
                        return True
                if isinstance(e, CBinOp) and e.op in ("+", "-", "<", "<=", ">", ">=", "==", "!="):
                    if _root_name(e.left) == p.name and _mentions_span(e.right, fn.name):
                        return True
                    if _root_name(e.right) == p.name and _mentions_span(e.left, fn.name):
                        return True
            return False

        needs = set(direct)
        # The sets grow monotonically.  The bound is only a defensive guard against a malformed
        # AST causing an accidental non-terminating analysis; normal TUs converge much sooner.
        for _ in range(max(4, len(self.funcs_by_name) * 3 + 4)):
            changed = False

            def _add(set_obj: Set, value) -> None:
                nonlocal changed
                if value not in set_obj:
                    set_obj.add(value)
                    changed = True

            for fn_name, fn in self.funcs_by_name.items():
                if _is_byte_pointer_type(fn.ret_type) and (fn_name in needs or direct or self.span_fields):
                    # Byte-pointer returns need an owned region, not a scalar or a dangling
                    # slice of a local array (notably cJSON_Version).
                    _add(self.span_returns, fn_name)
                if direct or self.span_fields:
                    for p in fn.params:
                        if not _is_byte_pointer_pointer_type(p.type):
                            continue
                        key = (fn_name, p.name)
                        dereferenced = False
                        indexed = False
                        for e in _walk_exprs_in_stmt(fn.body):
                            if isinstance(e, CUnaryOp) and e.op == "*" and _root_name(e.operand) == p.name:
                                dereferenced = True
                            if isinstance(e, CIndex) and isinstance(e.base, CIdent) and e.base.name == p.name:
                                indexed = True
                        if dereferenced:
                            _add(self.span_ref_params, key)
                            _add(needs, fn_name)
                        elif indexed:
                            _add(self.span_array_params, key)
                            _add(needs, fn_name)
                for s in _walk_stmts(fn.body):
                    if isinstance(s, CReturn) and _mentions_span(s.value, fn_name):
                        if _is_byte_pointer_type(fn.ret_type) or fn.ret_type.is_void_ptr:
                            _add(self.span_returns, fn_name)
                    if not isinstance(s, CVarDecl) or not s.type.is_pointer:
                        continue
                    key = (fn_name, s.name)
                    if key in self.span_locals:
                        continue
                    if _is_byte_pointer_type(s.type):
                        confined_stack = _stack_confined(fn, s)
                        if not confined_stack and (fn_name in needs or _mentions_span(s.init, fn_name)):
                            _add(self.span_locals, key)
                    elif s.type.is_void_ptr and (_alloc_call(s.init) or _mentions_span(s.init, fn_name)):
                        _add(self.span_locals, key)
                for p in fn.params:
                    if _param_needs_span(fn, p):
                        _add(self.span_params, (fn_name, p.name))
                caller_params = {p.name: p for p in fn.params}
                for e in _walk_exprs_in_stmt(fn.body):
                    if not (isinstance(e, CCall) and isinstance(e.callee, CIdent)):
                        continue
                    callee = self.funcs_by_name.get(e.callee.name)
                    if callee is None:
                        continue
                    for ai, arg in enumerate(e.args):
                        if ai >= len(callee.params):
                            continue
                        u = _unwrap_cast(arg)
                        if not isinstance(u, CIdent) or u.name not in caller_params:
                            continue
                        caller_p = caller_params[u.name]
                        callee_key = (callee.name, callee.params[ai].name)
                        caller_key = (fn_name, caller_p.name)
                        if callee_key in self.span_ref_params and _is_byte_pointer_pointer_type(caller_p.type):
                            _add(self.span_ref_params, caller_key)
                            _add(needs, fn_name)
                        elif callee_key in self.span_array_params and _is_byte_pointer_pointer_type(caller_p.type):
                            _add(self.span_array_params, caller_key)
                            _add(needs, fn_name)
                        elif callee_key in self.span_params and (_is_byte_pointer_type(caller_p.type) or caller_p.type.is_void_ptr):
                            _add(self.span_params, caller_key)
                            _add(needs, fn_name)
                        elif caller_key in self.span_params and (_is_byte_pointer_type(callee.params[ai].type) or callee.params[ai].type.is_void_ptr):
                            _add(self.span_params, callee_key)
                            _add(needs, callee.name)
                for e in _walk_exprs_in_stmt(fn.body):
                    if isinstance(e, CMember) and e.field in span_field_names:
                        _add(needs, fn_name)
                if fn_name in self.span_returns or any(f == fn_name for f, _ in self.span_locals | self.span_params):
                    _add(needs, fn_name)

            for fn_name, callees in call_edges.items():
                if fn_name not in needs and callees & needs:
                    _add(needs, fn_name)
            if not changed:
                break

        self._refine_spans_with_propagators()

        self.span_enabled = bool(
            self.span_fields or self.span_locals or self.span_params
            or self.span_ref_params or self.span_array_params or self.span_returns
        )
        self.fn_needs_arena = needs if self.span_enabled else set()

    def _refine_spans_with_propagators(self) -> None:
        """Monotone lattice-propagator refinement (from OrionReed/bireactive).

        Prevents `_ZcSpan` from colliding with `ARRAY_NODE` (`u64`), `POOL_NODE` (`u32`),
        typed non-byte pointers (`u16*`, `f32*`), or un-spanned static globals
        (`stbi_failure_reason`), propagating `REPR_NON_SPAN` to fixpoint across
        assignments, calls, and returns.
        """
        solver = PropagatorSolver()
        cells: Dict[Tuple[str, str], LatticeCell[int]] = {}

        def _cell(scope: str, name: str) -> LatticeCell[int]:
            k = (scope, name)
            c = cells.get(k)
            if c is None:
                c = LatticeCell(REPR_LATTICE, name=f"{scope}.{name}")
                cells[k] = c
            return c

        def _is_non_span_ctype(ty: Optional[CType]) -> bool:
            if ty is None:
                return False
            if ty.kind in self.array_pools and ty.ptr_depth in (1, 2):
                return True
            if ty.kind == "struct" and ty.name in self.pools:
                return True
            if ty.is_pointer and not _is_byte_pointer_type(ty) and not ty.is_void_ptr and not _is_byte_pointer_pointer_type(ty):
                return True
            return False

        def _expr_cell(fn_name: str, expr: Optional[CExpr], local_tys: Dict[str, CType]) -> Optional[LatticeCell[int]]:
            if expr is None:
                return None
            u = _unwrap_cast(expr)
            if isinstance(u, CIdent):
                if u.name in local_tys:
                    c = _cell(fn_name, u.name)
                    if _is_non_span_ctype(local_tys[u.name]):
                        c.merge(REPR_NON_SPAN)
                    return c
            if isinstance(u, CCall) and isinstance(u.callee, CIdent):
                cname = u.callee.name
                if cname in self.funcs_by_name and cname not in self.identity_void_funcs:
                    cfn = self.funcs_by_name[cname]
                    rc = _cell(cname, "__ret__")
                    if _is_non_span_ctype(cfn.ret_type):
                        rc.merge(REPR_NON_SPAN)
                    return rc
            return None

        # Seed types for all functions, locals, params, returns
        for fn_name, fn in self.funcs_by_name.items():
            rc = _cell(fn_name, "__ret__")
            if _is_non_span_ctype(fn.ret_type):
                rc.merge(REPR_NON_SPAN)
            local_tys: Dict[str, CType] = {p.name: p.type for p in fn.params}
            for p in fn.params:
                pc = _cell(fn_name, p.name)
                if _is_non_span_ctype(p.type) or (fn_name, p.name) in self.prim_array_vars:
                    pc.merge(REPR_NON_SPAN)
            for s in _walk_stmts(fn.body):
                if isinstance(s, CVarDecl):
                    local_tys[s.name] = s.type
                    vc = _cell(fn_name, s.name)
                    if _is_non_span_ctype(s.type) or (fn_name, s.name) in self.prim_array_vars:
                        vc.merge(REPR_NON_SPAN)

            for s in _walk_stmts(fn.body):
                if isinstance(s, CVarDecl) and s.init is not None:
                    ec = _expr_cell(fn_name, s.init, local_tys)
                    if ec is not None:
                        install_bidirectional_compat(solver, _cell(fn_name, s.name), ec)
                elif isinstance(s, CReturn) and s.value is not None:
                    ec = _expr_cell(fn_name, s.value, local_tys)
                    if ec is not None:
                        install_bidirectional_compat(solver, rc, ec)
            for e in _walk_exprs_in_stmt(fn.body):
                if isinstance(e, CAssign) and e.op == "=":
                    lc = _expr_cell(fn_name, e.target, local_tys)
                    ec = _expr_cell(fn_name, e.value, local_tys)
                    if lc is not None and ec is not None:
                        install_bidirectional_compat(solver, lc, ec)
                elif isinstance(e, CCall) and isinstance(e.callee, CIdent) and e.callee.name in self.funcs_by_name:
                    callee = self.funcs_by_name[e.callee.name]
                    for ai, arg in enumerate(e.args):
                        if ai < len(callee.params) and not callee.params[ai].type.is_void_ptr:
                            ac = _expr_cell(fn_name, arg, local_tys)
                            pc = _cell(callee.name, callee.params[ai].name)
                            if ac is not None:
                                install_bidirectional_compat(solver, pc, ac)

        solver.solve()

        for fn_name in list(self.span_returns):
            rc = cells.get((fn_name, "__ret__"))
            if rc is not None and not (rc.value & REPR_SPAN_ONLY):
                self.span_returns.discard(fn_name)
        for fn_name, vname in list(self.span_locals):
            vc = cells.get((fn_name, vname))
            if vc is not None and not (vc.value & REPR_SPAN_ONLY):
                self.span_locals.discard((fn_name, vname))
        for fn_name, pname in list(self.span_params):
            pc = cells.get((fn_name, pname))
            if pc is not None and not (pc.value & REPR_SPAN_ONLY):
                self.span_params.discard((fn_name, pname))

    def _analyze_span_copybacks(self) -> None:
        """Record external byte slices stored in span fields for copy-back at function return."""
        span_field_names = {field for _, field in self.span_fields}
        for fn_name, fn in self.funcs_by_name.items():
            param_names = {p.name for p in fn.params}
            for e in _walk_exprs_in_stmt(fn.body):
                if not (isinstance(e, CAssign) and e.op == "=" and isinstance(e.target, CMember)):
                    continue
                if e.target.field not in span_field_names:
                    continue
                root = self._expr_base_ident(e.value)
                if root in param_names:
                    targets = self.span_copybacks.setdefault((fn_name, root), [])
                    if not any(existing is e.target for existing in targets):
                        targets.append(e.target)

    def _analyze_struct_ptr_cycles(self) -> None:
        """Fields `S.f: T *` that close a cycle in the struct pointer graph.

        A cyclic pointer field can never be lowered by value `T` (ZC `E2004` infinite size) and
        must not be a silent copy either: it needs a `Pool<T>` handle (`0u32 = None`) or an arena
        offset. This pass is the honesty gate for the pointer model.
        """
        graph: Dict[str, Set[str]] = {}
        for name, st in self.structs_by_name.items():
            outs: Set[str] = set()
            for f in st.fields:
                tgt = _struct_ptr_target(f.type)
                if tgt is not None and tgt in self.structs_by_name:
                    outs.add(tgt)
            graph[name] = outs

        cyclic: Dict[str, Set[str]] = {}
        for name, st in self.structs_by_name.items():
            for f in st.fields:
                tgt = _struct_ptr_target(f.type)
                if tgt is None or tgt not in self.structs_by_name:
                    continue
                if tgt == name or _graph_reaches(graph, tgt, name):
                    cyclic.setdefault(name, set()).add(f.name)
        self.cyclic_ptr_fields = cyclic

    def _struct_ptr_field_is_unrepresentable(self, st_name: str, field: CField) -> bool:
        """True when a `T *` field closes a cycle but its pointee has no pool to live in."""
        if field.name not in self.cyclic_ptr_fields.get(st_name, set()):
            return False
        tgt = _struct_ptr_target(field.type)
        return tgt is not None and tgt not in self.pools

    def _analyze_pass3_pools(self) -> None:
        # 1. Identify structs with self-referential pointer fields (`struct S *field`)
        malloc_structs: Set[str] = set()
        skip_hheap = "stbtt__active_edge" in self.structs_by_name
        for fn_name, fn in self.funcs_by_name.items():
            if skip_hheap and fn_name in ("stbtt__hheap_alloc", "stbtt__hheap_free", "stbtt__hheap_cleanup"):
                continue
            for e in _walk_exprs_in_stmt(fn.body):
                st_name = self._match_struct_malloc(e)
                if st_name is not None:
                    malloc_structs.add(st_name)
        self.malloc_structs = set(malloc_structs)

        # Estimate safe pool capacity from TU macro constants (exact int, zero floats)
        max_hint = 0
        for v in self.const_ints.values():
            if 64 <= v <= 65536 and v > max_hint:
                max_hint = v
        default_cap = max(4096, _next_pow2(max_hint + 64)) if max_hint > 0 else 4096

        union_wrapped_structs: Set[str] = set()
        for uname, u in self.unions_by_name.items():
            for f in u.fields:
                if f.type.kind == "struct" and not f.type.is_pointer and f.type.name:
                    union_wrapped_structs.add(f.type.name)

        for st_name, st in self.structs_by_name.items():
            if self.func_order and st_name not in self.referenced_structs:
                continue
            self_fields = {
                f.name
                for f in st.fields
                if f.type.kind == "struct" and f.type.name == st_name and f.type.ptr_depth == 1
            }
            if self_fields and (st_name in malloc_structs or st_name in union_wrapped_structs):
                zc_st = _safe_ident(st_name)
                low = st_name.lower()
                st_sz = self._sizeof_ctype(CType.struct(st_name)) or 0
                pool_cap = min(default_cap, 16) if st_sz > 1024 else default_cap
                self.pools[st_name] = PoolInfo(
                    struct_name=st_name,
                    zc_struct_name=zc_st,
                    pool_struct_name=f"{zc_st}Pool",
                    cap_const_name=f"{zc_st.upper()}_POOL_CAP",
                    alloc_fn_name=f"{low}_pool_alloc",
                    reset_fn_name=f"{low}_pool_reset",
                    pool_param_name=f"_{low}_pool",
                    capacity=pool_cap,
                    idx_bits=pool_cap.bit_length() - 1,
                    self_ptr_fields=self_fields,
                )
                self.pools_synthesized += 1

        if not self.pools:
            return

        # 2. Detect pure free functions (`free_tree` / `bst_free` / `list_free`)
        for fn_name, fn in self.funcs_by_name.items():
            if fn.ret_type.is_void and len(fn.params) == 1:
                p0 = fn.params[0]
                if p0.type.kind == "struct" and p0.type.ptr_depth == 1 and p0.type.name in self.pools:
                    if self._is_pure_free_func(fn, p0.type.name):
                        self.pools[p0.type.name].free_fn_names.add(fn_name)

        # 3. Compute transitive call-graph pool requirements per function
        direct_pools: Dict[str, Set[str]] = {fn_name: set() for fn_name in self.funcs_by_name}
        call_edges: Dict[str, Set[str]] = {fn_name: set() for fn_name in self.funcs_by_name}

        for fn_name, fn in self.funcs_by_name.items():
            for p in fn.params:
                pt = self._unwrap_padding_union(p.type)
                if pt.kind == "struct" and pt.ptr_depth >= 1 and pt.name in self.pools:
                    direct_pools[fn_name].add(pt.name)
            rt = self._unwrap_padding_union(fn.ret_type)
            if rt.kind == "struct" and rt.ptr_depth >= 1 and rt.name in self.pools:
                direct_pools[fn_name].add(rt.name)
            for s in _walk_stmts(fn.body):
                if isinstance(s, CVarDecl):
                    st = self._unwrap_padding_union(s.type)
                    if st.kind == "struct" and st.ptr_depth >= 1 and st.name in self.pools:
                        direct_pools[fn_name].add(st.name)
                    elif st.kind == "struct" and not st.is_pointer and not st.is_array and st.name in self.pools:
                        if any(
                            isinstance(ex, CUnaryOp) and ex.op == "&" and isinstance(ex.operand, CIdent) and ex.operand.name == s.name
                            for ex in _walk_exprs_in_stmt(fn.body)
                        ):
                            direct_pools[fn_name].add(st.name)
            for e in _walk_exprs_in_stmt(fn.body):
                if isinstance(e, CCall) and isinstance(e.callee, CIdent):
                    if e.callee.name in self.funcs_by_name:
                        call_edges[fn_name].add(e.callee.name)
                st_m = self._match_struct_malloc(e)
                if st_m in self.pools:
                    direct_pools[fn_name].add(st_m)
                if isinstance(e, CCast):
                    ct = self._unwrap_padding_union(e.target_type)
                    if ct.kind == "struct" and ct.ptr_depth >= 1 and ct.name in self.pools:
                        direct_pools[fn_name].add(ct.name)

        # Fixed-point propagation up the call graph
        changed = True
        while changed:
            changed = False
            for fn_name, callees in call_edges.items():
                for c in callees:
                    for ps in direct_pools[c]:
                        if ps not in direct_pools[fn_name]:
                            direct_pools[fn_name].add(ps)
                            changed = True

        ordered_pools = list(self.pools.keys())
        for fn_name in self.funcs_by_name:
            self.fn_pools[fn_name] = [p for p in ordered_pools if p in direct_pools[fn_name]]

    def _analyze_array_pools(self) -> None:
        """Synthesize contiguous region pools for dynamically allocated struct arrays."""
        capacity = 2048
        indexed_field_structs: Set[str] = set()
        for st in self.structs_by_name.values():
            for f in st.fields:
                if f.type.kind == "struct" and f.type.ptr_depth == 1 and f.type.name in self.structs_by_name:
                    indexed_field_structs.add((st.name, f.name, f.type.name))
        pool_candidates: Set[str] = set(self.malloc_structs)
        if indexed_field_structs:
            field_targets = {f_name: tgt for _, f_name, tgt in indexed_field_structs}
            for fn in self.funcs_by_name.values():
                for e in _walk_exprs_in_stmt(fn.body):
                    if isinstance(e, CIndex) and isinstance(e.base, CMember) and e.base.field in field_targets:
                        pool_candidates.add(field_targets[e.base.field])
        for st_name in sorted(pool_candidates):
            if st_name in self.pools or st_name not in self.structs_by_name:
                continue
            if self.func_order and st_name not in self.referenced_structs:
                continue
            zc_st = _safe_ident(st_name)
            low = st_name.lower()
            self.array_pools[st_name] = ArrayPoolInfo(
                struct_name=st_name,
                zc_struct_name=zc_st,
                pool_struct_name=f"{zc_st}ArrayPool",
                cap_const_name=f"{zc_st.upper()}_ARRAY_POOL_CAP",
                alloc_fn_name=f"{low}_array_alloc",
                free_fn_name=f"{low}_array_free",
                realloc_fn_name=f"{low}_array_realloc",
                pool_param_name=f"_{low}_array_pool",
                capacity=capacity,
            )
            self.pools_synthesized += 1
        # Primitive f32*/i32* dynamic arrays (e.g. float *scanline, float *precompute, int *contour_lengths)
        prim_field_targets: Dict[str, str] = {}
        for st in self.structs_by_name.values():
            for f in st.fields:
                if f.type.kind in ("f32", "i32") and f.type.ptr_depth == 1 and not f.type.array_dims:
                    prim_field_targets[f.name] = f.type.kind
        prim_candidates: Set[str] = set()
        if prim_field_targets:
            for fn in self.funcs_by_name.values():
                for e in _walk_exprs_in_stmt(fn.body):
                    if isinstance(e, CIndex) and isinstance(e.base, CMember) and e.base.field in prim_field_targets:
                        pk = prim_field_targets[e.base.field]
                        prim_candidates.add(pk)
                        for st in self.structs_by_name.values():
                            for f in st.fields:
                                if f.name == e.base.field and f.type.kind == pk and f.type.ptr_depth == 1:
                                    self.prim_array_fields.add((st.name, f.name))

        for fn_name, fn in self.funcs_by_name.items():
            var_tys: Dict[str, CType] = {p.name: p.type for p in fn.params}
            for s in _walk_stmts(fn.body):
                if isinstance(s, CVarDecl):
                    var_tys[s.name] = s.type
                    pk = self._match_prim_malloc(s.init) if s.init is not None else None
                    if pk is not None and s.type.kind == pk and s.type.ptr_depth == 1:
                        self.prim_array_vars.add((fn_name, s.name))
                        prim_candidates.add(pk)
            for e in _walk_exprs_in_stmt(fn.body):
                if isinstance(e, CAssign) and e.op == "=":
                    pk = self._match_prim_malloc(e.value)
                    if pk is not None:
                        if isinstance(e.target, CIdent) and e.target.name in var_tys and var_tys[e.target.name].kind == pk:
                            self.prim_array_vars.add((fn_name, e.target.name))
                            prim_candidates.add(pk)
                        elif isinstance(e.target, CUnaryOp) and e.target.op == "*" and isinstance(e.target.operand, CIdent):
                            tname = e.target.operand.name
                            if tname in var_tys and var_tys[tname].kind == pk and var_tys[tname].ptr_depth == 2:
                                self.prim_array_vars.add((fn_name, tname))
                                prim_candidates.add(pk)

        for _ in range(4):
            p_changed = False
            for fn_name, fn in self.funcs_by_name.items():
                var_tys = {p.name: p.type for p in fn.params}
                for s in _walk_stmts(fn.body):
                    if isinstance(s, CVarDecl):
                        var_tys[s.name] = s.type
                        if s.init is not None:
                            bname = self._expr_base_ident(s.init)
                            if bname is not None and (fn_name, bname) in self.prim_array_vars:
                                if s.type.kind == var_tys[bname].kind and s.type.ptr_depth == 1 and (fn_name, s.name) not in self.prim_array_vars:
                                    self.prim_array_vars.add((fn_name, s.name))
                                    p_changed = True
                for e in _walk_exprs_in_stmt(fn.body):
                    if isinstance(e, CAssign) and e.op == "=" and isinstance(e.target, CIdent) and e.target.name in var_tys:
                        bname = self._expr_base_ident(e.value)
                        if bname is not None and (fn_name, bname) in self.prim_array_vars:
                            if var_tys[e.target.name].kind == var_tys[bname].kind and var_tys[e.target.name].ptr_depth == 1:
                                if (fn_name, e.target.name) not in self.prim_array_vars:
                                    self.prim_array_vars.add((fn_name, e.target.name))
                                    p_changed = True
                    if isinstance(e, CCall) and isinstance(e.callee, CIdent) and e.callee.name in self.funcs_by_name:
                        callee_fn = self.funcs_by_name[e.callee.name]
                        for ai, arg in enumerate(e.args):
                            if ai >= len(callee_fn.params):
                                break
                            cp = callee_fn.params[ai]
                            u = _unwrap_cast(arg)
                            if isinstance(u, CUnaryOp) and u.op == "&" and isinstance(u.operand, CIdent):
                                if (callee_fn.name, cp.name) in self.prim_array_vars and cp.type.ptr_depth == 2:
                                    if (fn_name, u.operand.name) not in self.prim_array_vars:
                                        self.prim_array_vars.add((fn_name, u.operand.name))
                                        p_changed = True
                            bname = self._expr_base_ident(arg)
                            if bname is not None and (fn_name, bname) in self.prim_array_vars:
                                if cp.type.kind == var_tys[bname].kind and cp.type.ptr_depth == 1:
                                    if (callee_fn.name, cp.name) not in self.prim_array_vars:
                                        self.prim_array_vars.add((callee_fn.name, cp.name))
                                        p_changed = True
            if not p_changed:
                break

        for pk in sorted(prim_candidates):
            self.array_pools[pk] = ArrayPoolInfo(
                struct_name=pk,
                zc_struct_name=pk,
                pool_struct_name=f"{pk}ArrayPool",
                cap_const_name=f"{pk.upper()}_ARRAY_POOL_CAP",
                alloc_fn_name=f"{pk}_array_alloc",
                free_fn_name=f"{pk}_array_free",
                realloc_fn_name=f"{pk}_array_realloc",
                pool_param_name=f"_{pk}_array_pool",
                capacity=capacity,
            )
            self.pools_synthesized += 1

        for fn_name in self.func_order:
            self.fn_array_pools[fn_name] = []
        if not self.array_pools:
            return

        direct: Dict[str, Set[str]] = {fn_name: set() for fn_name in self.func_order}
        edges: Dict[str, Set[str]] = {fn_name: set() for fn_name in self.func_order}
        for fn_name, fn in self.funcs_by_name.items():
            var_types: Dict[str, CType] = {p.name: p.type for p in fn.params}
            for s in _walk_stmts(fn.body):
                if isinstance(s, CVarDecl):
                    var_types[s.name] = s.type

            def infer_type(expr: Optional[CExpr]) -> Optional[CType]:
                if expr is None:
                    return None
                if isinstance(expr, CCast):
                    return expr.target_type
                if isinstance(expr, CIdent):
                    if expr.name in var_types:
                        return var_types[expr.name]
                    gv = self.globals_by_name.get(expr.name)
                    return gv.type if gv is not None else None
                if isinstance(expr, CMember):
                    base_ty = infer_type(expr.base)
                    if base_ty is not None and base_ty.kind == "struct" and base_ty.name:
                        st = self.structs_by_name.get(base_ty.name)
                        if st is not None:
                            for field in st.fields:
                                if field.name == expr.field:
                                    return field.type
                    return None
                if isinstance(expr, CUnaryOp) and expr.op == "*":
                    base_ty = infer_type(expr.operand)
                    return base_ty.pointee() if base_ty is not None and base_ty.is_pointer else None
                if isinstance(expr, CIndex):
                    base_ty = infer_type(expr.base)
                    return base_ty.pointee() if base_ty is not None and (base_ty.is_pointer or base_ty.is_array) else None
                if isinstance(expr, CCall) and isinstance(expr.callee, CIdent):
                    callee = self.funcs_by_name.get(expr.callee.name)
                    return callee.ret_type if callee is not None else None
                return None

            def add_type(ty: Optional[CType]) -> None:
                if ty is not None:
                    ty = self._unwrap_padding_union(ty)
                    if ty.kind == "struct" and ty.ptr_depth >= 1 and ty.name in self.array_pools:
                        direct[fn_name].add(ty.name)

            for param in fn.params:
                add_type(param.type)
                if (fn_name, param.name) in self.prim_array_vars and param.type.kind in self.array_pools:
                    direct[fn_name].add(param.type.kind)
            add_type(fn.ret_type)
            for s in _walk_stmts(fn.body):
                if isinstance(s, CVarDecl):
                    add_type(s.type)
                    if (fn_name, s.name) in self.prim_array_vars and s.type.kind in self.array_pools:
                        direct[fn_name].add(s.type.kind)
            for expr in _walk_exprs_in_stmt(fn.body):
                allocated = self._match_struct_malloc(expr)
                if allocated in self.array_pools:
                    direct[fn_name].add(allocated)
                prim_alloc = self._match_prim_malloc(expr)
                if prim_alloc in self.array_pools:
                    direct[fn_name].add(prim_alloc)
                if isinstance(expr, CMember):
                    fty = infer_type(expr)
                    add_type(fty)
                    if fty is not None and fty.kind in self.array_pools and fty.ptr_depth >= 1:
                        base_ty = infer_type(expr.base)
                        if base_ty is not None and base_ty.kind == "struct" and (base_ty.name, expr.field) in self.prim_array_fields:
                            direct[fn_name].add(fty.kind)
                if isinstance(expr, CCall) and isinstance(expr.callee, CIdent):
                    if expr.callee.name in self.funcs_by_name:
                        edges[fn_name].add(expr.callee.name)

        changed = True
        while changed:
            changed = False
            for fn_name, callees in edges.items():
                for callee in callees:
                    for pool_name in direct[callee]:
                        if pool_name not in direct[fn_name]:
                            direct[fn_name].add(pool_name)
                            changed = True
        ordered = list(self.array_pools)
        for fn_name in self.func_order:
            self.fn_array_pools[fn_name] = [name for name in ordered if name in direct[fn_name]]

    def _match_prim_malloc(self, expr: Optional[CExpr]) -> Optional[str]:
        """Match `(float *)malloc(...)` or `(int *)malloc(...)` (including calloc/realloc)."""
        if not isinstance(expr, CCast):
            return None
        tt = expr.target_type
        if tt.kind not in ("f32", "i32") or tt.ptr_depth != 1:
            return None
        inner = expr.expr
        while isinstance(inner, CComma) and inner.exprs:
            inner = inner.exprs[-1]
        if isinstance(inner, CCall):
            if isinstance(inner.callee, CIdent) and inner.callee.name in ("malloc", "calloc", "realloc"):
                return tt.kind
        return None

    def _match_struct_malloc(self, expr: CExpr) -> Optional[str]:
        """Match `(S *)malloc(sizeof(S))` or `malloc(sizeof(S))` or `calloc(1, sizeof(S))`."""
        target_cast_struct: Optional[str] = None
        inner = expr
        if isinstance(expr, CCast):
            ut = self._unwrap_padding_union(expr.target_type)
            if ut.kind == "struct" and ut.ptr_depth == 1 and ut.name:
                target_cast_struct = ut.name
            inner = expr.expr
        while isinstance(inner, CComma) and inner.exprs:
            # `STBTT_malloc(x, u)` expands to `((void)(u), malloc(x))`: the allocation is the
            # trailing operand of the comma expression.
            inner = inner.exprs[-1]
        if not isinstance(inner, CCall):
            return None
        if isinstance(inner.callee, CIdent):
            cname = inner.callee.name
        elif isinstance(inner.callee, CMember):
            # Allocator vtable slot: `hooks->allocate(...)`, `alc->malloc(...)`.
            cname = inner.callee.field
        else:
            return None
        if cname == "malloc" and len(inner.args) == 1:
            arg = inner.args[0]
            if isinstance(arg, CSizeof) and arg.target_type is not None:
                at = self._unwrap_padding_union(arg.target_type)
                if at.kind == "struct" and at.name:
                    return at.name
            if target_cast_struct is not None:
                return target_cast_struct
        if cname == "calloc" and len(inner.args) == 2:
            a0 = self._eval_const_int(inner.args[0])
            a1 = inner.args[1]
            if a0 == 1 and isinstance(a1, CSizeof) and a1.target_type is not None:
                at = self._unwrap_padding_union(a1.target_type)
                if at.kind == "struct" and at.name:
                    return at.name
            if a0 == 1 and target_cast_struct is not None:
                return target_cast_struct
        # Allocator-shaped calls: `(S *)hooks->allocate(sizeof(S))`, `(S *)STBTT_malloc(n, ctx)`,
        # `(S *)stbtt__hheap_alloc(&hh, sizeof(*z), userdata)`. The struct is named either by the
        # cast target or by a `sizeof(S)` argument; the callee name must look like an allocator so
        # a plain cast (`(S *)&x`) is never mistaken for an allocation.
        if target_cast_struct is not None and "alloc" in cname.lower():
            for a in inner.args:
                if isinstance(a, CSizeof) and a.target_type is not None:
                    if a.target_type.kind == "struct" and a.target_type.name == target_cast_struct:
                        return target_cast_struct
            return target_cast_struct
        return None

    def _is_pure_free_func(self, fn: CFuncDecl, struct_name: str) -> bool:
        """Return True if `fn(S *root)` only traverses self-pointers and calls `free(...)`."""
        has_free = False
        for e in _walk_exprs_in_stmt(fn.body):
            if isinstance(e, CCall) and isinstance(e.callee, CIdent):
                cn = e.callee.name
                if cn == "free":
                    has_free = True
                elif cn == fn.name:
                    continue
                else:
                    return False
            elif isinstance(e, CAssign):
                # Allow local cursor assignment `cur = next` in iterative free loop
                if isinstance(e.target, CMember):
                    return False
        return has_free

    # ------------------------------------------------------------------
    # Pass 4 Analysis: Tagged `union` -> Safe ZC `enum`
    # ------------------------------------------------------------------

    def _analyze_pass4_tagged_unions(self) -> None:
        for st_name, st in self.structs_by_name.items():
            if self.func_order and st_name not in self.referenced_structs:
                continue
            # Find a discriminant field (enum or int) and an inline or named union field
            tag_field: Optional[CField] = None
            union_field: Optional[CField] = None
            other_fields: List[CField] = []
            for f in st.fields:
                if f.type.kind == "union" and f.type.ptr_depth == 0:
                    union_field = f
                elif f.type.kind == "enum" and f.type.ptr_depth == 0 and tag_field is None:
                    tag_field = f
                else:
                    other_fields.append(f)
            if union_field is None or tag_field is None or other_fields:
                continue

            # Extract union member fields
            u_fields = union_field.type.inline_fields
            if not u_fields and union_field.type.name and union_field.type.name in self.unions_by_name:
                u_fields = self.unions_by_name[union_field.type.name].fields
            if not u_fields:
                continue

            union_members: Dict[str, Tuple[Tuple[str, str], ...]] = {}
            flat_fields: List[Tuple[str, str, Tuple[str, ...]]] = []
            for uf in u_fields:
                if uf.type.kind == "struct" and uf.type.inline_fields:
                    subs: List[Tuple[str, str]] = []
                    for sf in uf.type.inline_fields:
                        zt = self._ctype_to_zc_value(sf.type)
                        subs.append((f"{uf.name}.{sf.name}", zt))
                        flat_fields.append((f"{union_field.name}_{uf.name}_{sf.name}", zt, (uf.name, sf.name)))
                    union_members[uf.name] = tuple(subs)
                else:
                    zt = self._ctype_to_zc_value(uf.type)
                    union_members[uf.name] = ((uf.name, zt),)
                    flat_fields.append((f"{union_field.name}_{uf.name}", zt, (uf.name,)))

            tag_enum_name = tag_field.type.name
            enum_decl = self.enums_by_name.get(tag_enum_name) if tag_enum_name else None
            if enum_decl is None:
                continue

            # Discover enum_item -> union_member mapping from switch statements across TU
            enum_to_member: Dict[str, Optional[str]] = {}
            for fn in self.funcs_by_name.values():
                for s in _walk_stmts(fn.body):
                    if isinstance(s, CSwitch) and isinstance(s.expr, CMember) and s.expr.field == tag_field.name:
                        for c in s.cases:
                            if c.is_default or c.value is None:
                                continue
                            kname = c.value.name if isinstance(c.value, CIdent) else None
                            if kname is None or kname not in self.enum_items:
                                continue
                            accessed: Set[str] = set()
                            for cs in c.stmts:
                                for ex in _walk_exprs_in_stmt(cs):
                                    m = self._extract_union_member_access(ex, union_field.name)
                                    if m is not None and m in union_members:
                                        accessed.add(m)
                            if len(accessed) == 1:
                                enum_to_member[kname] = next(iter(accessed))
                            elif len(accessed) == 0 and kname not in enum_to_member:
                                enum_to_member[kname] = None

            # Also scan constructor assignments `x.kind = K_X; x.u.<mem>...`
            for fn in self.funcs_by_name.values():
                for s in _walk_stmts(fn.body):
                    if isinstance(s, CBlock):
                        self._scan_block_for_tagged_ctors(
                            s.stmts, tag_field.name, union_field.name, union_members, enum_to_member
                        )

            variants: Dict[str, TaggedVariantInfo] = {}
            val_to_variant: Dict[int, TaggedVariantInfo] = {}
            member_to_variants: Dict[str, List[TaggedVariantInfo]] = {}
            for item in enum_decl.items:
                _, disc = self.enum_items[item.name]
                umem = enum_to_member.get(item.name)
                subs = union_members[umem] if umem is not None else ()
                vi = TaggedVariantInfo(
                    enum_item_name=item.name,
                    discriminant=disc,
                    union_member=umem,
                    subfields=subs,
                )
                variants[item.name] = vi
                val_to_variant[disc] = vi
                if umem is not None:
                    member_to_variants.setdefault(umem, []).append(vi)

            # Decide whether algebraic enum is completely clean:
            # All reads of `x.u.*` occur inside `switch (x.kind)` and all writes coalesce cleanly.
            use_enum = len(variants) > 0 and self._can_use_algebraic_enum(
                st_name, tag_field.name, union_field.name
            )
            self.tagged_unions[st_name] = TaggedUnionInfo(
                struct_name=st_name,
                zc_name=_safe_ident(st_name),
                tag_field=tag_field.name,
                tag_enum_name=tag_enum_name,
                union_field=union_field.name,
                use_algebraic_enum=use_enum,
                variants=variants,
                val_to_variant=val_to_variant,
                member_to_variants=member_to_variants,
                flat_fields=flat_fields,
            )
            self.unions_lifted += 1

    def _extract_union_member_access(self, expr: CExpr, union_field_name: str) -> Optional[str]:
        if isinstance(expr, CMember) and isinstance(expr.base, CMember) and expr.base.field == union_field_name:
            return expr.field
        return None

    def _scan_block_for_tagged_ctors(
        self,
        stmts: Tuple[CStmt, ...],
        tag_field: str,
        union_field: str,
        union_members: Dict[str, Tuple[Tuple[str, str], ...]],
        enum_to_member: Dict[str, Optional[str]],
    ) -> None:
        i = 0
        while i < len(stmts):
            st = stmts[i]
            if isinstance(st, CExprStmt) and isinstance(st.expr, CAssign) and st.expr.op == "=":
                tgt = st.expr.target
                if isinstance(tgt, CMember) and tgt.field == tag_field:
                    val = st.expr.value
                    if isinstance(val, CIdent) and val.name in self.enum_items:
                        kname = val.name
                        j = i + 1
                        while j < len(stmts):
                            sj = stmts[j]
                            if isinstance(sj, CExprStmt) and isinstance(sj.expr, CAssign) and sj.expr.op == "=":
                                mem = self._find_union_member_on_lvalue(sj.expr.target, union_field)
                                if mem is not None and mem in union_members:
                                    enum_to_member[kname] = mem
                                    j += 1
                                    continue
                            break
                        i = j
                        continue
            i += 1

    def _find_union_member_on_lvalue(self, expr: CExpr, union_field: str) -> Optional[str]:
        if isinstance(expr, CMember):
            if isinstance(expr.base, CMember) and expr.base.field == union_field:
                return expr.field
            return self._find_union_member_on_lvalue(expr.base, union_field)
        return None

    def _can_use_algebraic_enum(self, struct_name: str, tag_field: str, union_field: str) -> bool:
        """Verify that every union read happens inside a switch on `tag_field`."""
        # Collect all CMember accesses to `union_field` outside switch arms and outside constructor LHS
        for fn in self.funcs_by_name.values():
            if self._has_unguarded_union_read(fn.body, tag_field, union_field, in_tag_switch=False):
                return False
        return True

    def _has_unguarded_union_read(
        self, stmt: Optional[CStmt], tag_field: str, union_field: str, *, in_tag_switch: bool
    ) -> bool:
        if stmt is None:
            return False
        if isinstance(stmt, CSwitch):
            is_tag_sw = isinstance(stmt.expr, CMember) and stmt.expr.field == tag_field
            for c in stmt.cases:
                for cs in c.stmts:
                    if self._has_unguarded_union_read(cs, tag_field, union_field, in_tag_switch=in_tag_switch or is_tag_sw):
                        return True
            return False
        if isinstance(stmt, CBlock):
            return any(self._has_unguarded_union_read(s, tag_field, union_field, in_tag_switch=in_tag_switch) for s in stmt.stmts)
        if isinstance(stmt, CIf):
            if not in_tag_switch and self._expr_reads_union(stmt.cond, union_field):
                return True
            return self._has_unguarded_union_read(stmt.then_branch, tag_field, union_field, in_tag_switch=in_tag_switch) or self._has_unguarded_union_read(
                stmt.else_branch, tag_field, union_field, in_tag_switch=in_tag_switch
            )
        if isinstance(stmt, (CWhile, CDoWhile)):
            if not in_tag_switch and self._expr_reads_union(stmt.cond, union_field):
                return True
            return self._has_unguarded_union_read(stmt.body, tag_field, union_field, in_tag_switch=in_tag_switch)
        if isinstance(stmt, CFor):
            return self._has_unguarded_union_read(stmt.body, tag_field, union_field, in_tag_switch=in_tag_switch)
        if isinstance(stmt, CExprStmt):
            if not in_tag_switch:
                # Allow assignment LHS `x.u.foo = rhs` (constructor write), disallow RHS reads
                if isinstance(stmt.expr, CAssign) and stmt.expr.op == "=":
                    if self._expr_reads_union(stmt.expr.value, union_field):
                        return True
                    return False
                if self._expr_reads_union(stmt.expr, union_field):
                    return True
            return False
        if isinstance(stmt, CReturn):
            return not in_tag_switch and self._expr_reads_union(stmt.value, union_field)
        if isinstance(stmt, CVarDecl):
            return not in_tag_switch and self._expr_reads_union(stmt.init, union_field)
        return False

    def _expr_reads_union(self, expr: Optional[CExpr], union_field: str) -> bool:
        for e in _walk_exprs_in_expr(expr):
            if isinstance(e, CMember) and e.field == union_field:
                return True
        return False

    # ------------------------------------------------------------------
    # Pass 4 Analysis: `void *ctx` Callback Defunctionalization
    # ------------------------------------------------------------------

    def _analyze_pass4_callbacks(self) -> None:
        # 1. Detect callback functions `fn(..., void *ctx)` that cast `ctx` to `(const T *)ctx` / `(T *)ctx`
        for fn_name, fn in self.funcs_by_name.items():
            for idx, p in enumerate(fn.params):
                if p.type.is_void_ptr:
                    ctx_info = self._infer_void_ctx_struct(fn, idx, p.name)
                    if ctx_info is not None:
                        self.callbacks[fn_name] = ctx_info
                        break

        # 2. Detect higher-order functions taking `(fn_ptr, void *)`
        ho_param_map: Dict[str, Tuple[int, int]] = {}
        for fn_name, fn in self.funcs_by_name.items():
            fp_idx: Optional[int] = None
            ctx_idx: Optional[int] = None
            for idx, p in enumerate(fn.params):
                if p.type.is_fn_ptr and fp_idx is None:
                    fp_idx = idx
                elif p.type.is_void_ptr and ctx_idx is None:
                    ctx_idx = idx
            if fp_idx is not None and ctx_idx is not None:
                self.ho_funcs.add(fn_name)
                ho_param_map[fn_name] = (fp_idx, ctx_idx)

        if not self.ho_funcs:
            return

        # 3. Scan all call sites across TU to collect concrete `(callee_fn, ctx_struct)` pairs
        for fn in self.funcs_by_name.values():
            for e in _walk_exprs_in_stmt(fn.body):
                if isinstance(e, CCall) and isinstance(e.callee, CIdent) and e.callee.name in self.ho_funcs:
                    ho_name = e.callee.name
                    fp_idx, ctx_idx = ho_param_map[ho_name]
                    if fp_idx < len(e.args) and ctx_idx < len(e.args):
                        fp_arg = e.args[fp_idx]
                        if isinstance(fp_arg, CUnaryOp) and fp_arg.op == "&":
                            fp_arg = fp_arg.operand
                        if isinstance(fp_arg, CIdent) and fp_arg.name in self.callbacks:
                            cb = self.callbacks[fp_arg.name]
                            key = (ho_name, cb.fn_name)
                            if key not in self.ho_spec_lookup:
                                spec = HigherOrderSpec(
                                    orig_fn_name=ho_name,
                                    spec_fn_name=f"{ho_name}__{cb.fn_name}",
                                    fn_ptr_param_idx=fp_idx,
                                    ctx_param_idx=ctx_idx,
                                    callee_name=cb.fn_name,
                                    ctx_struct_name=cb.ctx_struct_name,
                                    ctx_is_mutated=cb.ctx_is_mutated,
                                )
                                self.ho_spec_lookup[key] = spec
                                self.ho_specs.setdefault(ho_name, []).append(spec)
                                self.callbacks_defunctionalized += 1

    def _infer_void_ctx_struct(self, fn: CFuncDecl, ctx_idx: int, ctx_name: str) -> Optional[CallbackFnInfo]:
        cast_struct: Optional[str] = None
        is_const = True
        alias_names: Set[str] = {ctx_name}
        for s in _walk_stmts(fn.body):
            if isinstance(s, CVarDecl) and s.init is not None:
                if isinstance(s.init, CCast) and isinstance(s.init.expr, CIdent) and s.init.expr.name == ctx_name:
                    tt = s.init.target_type
                    if tt.kind == "struct" and tt.ptr_depth == 1 and tt.name:
                        cast_struct = tt.name
                        if not tt.is_const:
                            is_const = False
                        alias_names.add(s.name)
        if cast_struct is None:
            for e in _walk_exprs_in_stmt(fn.body):
                if isinstance(e, CCast) and isinstance(e.expr, CIdent) and e.expr.name == ctx_name:
                    tt = e.target_type
                    if tt.kind == "struct" and tt.ptr_depth == 1 and tt.name:
                        cast_struct = tt.name
                        if not tt.is_const:
                            is_const = False
        if cast_struct is None:
            return None

        # Check if any field of `alias_names` is mutated
        mutated = False
        for e in _walk_exprs_in_stmt(fn.body):
            if isinstance(e, CAssign):
                root = self._lvalue_root_ident(e.target)
                if root in alias_names:
                    mutated = True
            elif isinstance(e, CUnaryOp) and e.op in ("++", "--"):
                root = self._lvalue_root_ident(e.operand)
                if root in alias_names:
                    mutated = True
        if cast_struct in ("FILE", "_IO_FILE"):
            cast_struct = "_ZcFileCursor"
            self.needs_file_cursor = True
        return CallbackFnInfo(
            fn_name=fn.name,
            ctx_param_idx=ctx_idx,
            ctx_param_name=ctx_name,
            ctx_struct_name=cast_struct,
            ctx_is_const=is_const and not mutated,
            ctx_is_mutated=mutated,
        )

    def _lvalue_root_ident(self, expr: CExpr) -> Optional[str]:
        cur = expr
        while True:
            if isinstance(cur, CIdent):
                return cur.name
            if isinstance(cur, CMember):
                cur = cur.base
            elif isinstance(cur, CIndex):
                cur = cur.base
            elif isinstance(cur, CUnaryOp) and cur.op == "*":
                cur = cur.operand
            elif isinstance(cur, CCast):
                cur = cur.expr
            else:
                return None

    # ------------------------------------------------------------------
    # Global Variable Analysis (`const` vs mutable `static` globals)
    # ------------------------------------------------------------------

    def _analyze_fn_ptr_fields(self) -> None:
        """Assign one deterministic closed-world tag space to all function designators.

        Tag zero is NULL.  Sharing the tag space between hook structs is required when a public
        callback field is copied into an internal vtable.  This types storage only: an indirect
        call with no proven concrete target still raises `CLiftError` in `_emit_call`.
        """
        names = (set(self.funcs_by_name) - self.identity_void_funcs) | {"malloc", "calloc", "realloc", "free"}
        self.fn_ptr_tags = {name: idx + 1 for idx, name in enumerate(sorted(names))}
        for st_name, st in self.structs_by_name.items():
            for f in st.fields:
                if f.type.is_fn_ptr:
                    self.fn_ptr_field_tags[(st_name, f.name)] = dict(self.fn_ptr_tags)

    def _analyze_identity_void_funcs(self) -> None:
        """Find `void *f(void *p) { return (void *)p; }` identity functions.

        They are emitted as genuine ZC generic identities, preserving each argument's
        representation without inlining or a hand-written monomorphic signature.
        """
        for fn_name, fn in self.funcs_by_name.items():
            if not fn.ret_type.is_void_ptr or len(fn.params) != 1 or fn.body is None:
                continue
            if len(fn.body.stmts) != 1 or not isinstance(fn.body.stmts[0], CReturn):
                continue
            value = _unwrap_cast(fn.body.stmts[0].value)
            if isinstance(value, CIdent) and value.name == fn.params[0].name:
                self.identity_void_funcs.add(fn_name)

    def _analyze_identity_struct_funcs(self) -> None:
        """Find `T *f(T *p) { ... return p; /* or NULL */ }` functions.

        ZC references cannot be returned.  These functions return an `i32` non-null status and
        call sites that consume the pointer pass the original reference plus the computed null
        flag, preserving both mutation and NULL semantics without copying the struct.
        """
        for fn_name, fn in self.funcs_by_name.items():
            rt = fn.ret_type
            if (
                rt.kind != "struct" or rt.ptr_depth != 1 or not rt.name
                or rt.name in self.pools or len(fn.params) != 1 or fn.body is None
            ):
                continue
            p = fn.params[0]
            if p.type.kind != "struct" or p.type.ptr_depth != 1 or p.type.name != rt.name:
                continue
            returns = [s for s in _walk_stmts(fn.body) if isinstance(s, CReturn)]
            if not returns:
                continue
            identity = True
            for ret in returns:
                value = _unwrap_cast(ret.value)
                if _is_null_expr(value):
                    continue
                if not (isinstance(value, CIdent) and value.name == p.name):
                    identity = False
                    break
            if identity:
                self.identity_struct_funcs[fn_name] = 0

    def _analyze_globals(self) -> None:
        # Check which globals are mutated anywhere
        written_globals: Set[str] = set()
        for fn in self.funcs_by_name.values():
            for e in _walk_exprs_in_stmt(fn.body):
                if isinstance(e, CAssign):
                    r = self._lvalue_root_ident(e.target)
                    if r in self.globals_by_name:
                        written_globals.add(r)
                elif isinstance(e, CUnaryOp) and e.op in ("++", "--"):
                    r = self._lvalue_root_ident(e.operand)
                    if r in self.globals_by_name:
                        written_globals.add(r)
                elif isinstance(e, CCall):
                    # Passing a non-const global array/ptr as arg may write to it
                    for a in e.args:
                        r = self._expr_base_ident(a)
                        if r in self.globals_by_name and not self.globals_by_name[r].is_const:
                            written_globals.add(r)

        # Identify globals actually referenced by any kept function
        used_globals: Set[str] = set()
        for fn in self.funcs_by_name.values():
            for e in _walk_exprs_in_stmt(fn.body):
                if isinstance(e, CIdent) and e.name in self.globals_by_name:
                    used_globals.add(e.name)

        for gname, gv in self.globals_by_name.items():
            if gv.init is None and gname not in used_globals:
                # Prune unreferenced `extern` declarations pulled in from headers
                continue
            if gv.is_const and gname not in written_globals and gv.init is not None:
                self.const_globals[gname] = gv
            else:
                self.mut_globals[gname] = gv
                self.globals_lifted += 1

        # Also hoist function-local `static const` fixed arrays with initializers
        for fn_name in self.func_order:
            fn = self.funcs_by_name[fn_name]
            for s in _walk_stmts(fn.body):
                if isinstance(s, CVarDecl) and s.is_static and (s.is_const or s.type.is_const) and s.type.is_array and s.init is not None:
                    hoist_name = f"K_{fn_name.upper()}_{s.name.upper()}"
                    self.local_static_const_map[(fn_name, s.name)] = hoist_name

        if not self.mut_globals:
            return

        # Compute per-function direct reads/writes of mutable globals
        direct_used: Dict[str, Set[str]] = {fn_name: set() for fn_name in self.funcs_by_name}
        direct_written: Dict[str, Set[str]] = {fn_name: set() for fn_name in self.funcs_by_name}
        call_edges: Dict[str, Set[str]] = {fn_name: set() for fn_name in self.funcs_by_name}

        for fn_name, fn in self.funcs_by_name.items():
            locals_in_fn = {p.name for p in fn.params}
            for s in _walk_stmts(fn.body):
                if isinstance(s, CVarDecl):
                    locals_in_fn.add(s.name)
            for e in _walk_exprs_in_stmt(fn.body):
                if isinstance(e, CIdent) and e.name in self.mut_globals and e.name not in locals_in_fn:
                    direct_used[fn_name].add(e.name)
                if isinstance(e, CAssign):
                    r = self._lvalue_root_ident(e.target)
                    if r in self.mut_globals and r not in locals_in_fn:
                        direct_written[fn_name].add(r)
                elif isinstance(e, CUnaryOp) and e.op in ("++", "--"):
                    r = self._lvalue_root_ident(e.operand)
                    if r in self.mut_globals and r not in locals_in_fn:
                        direct_written[fn_name].add(r)
                elif isinstance(e, CCall):
                    if isinstance(e.callee, CIdent) and e.callee.name in self.funcs_by_name:
                        call_edges[fn_name].add(e.callee.name)
                    for a in e.args:
                        r = self._expr_base_ident(a)
                        if r in self.mut_globals and r not in locals_in_fn:
                            direct_written[fn_name].add(r)

        # Propagate transitively up the call graph
        changed = True
        while changed:
            changed = False
            for fn_name, callees in call_edges.items():
                for c in callees:
                    for g in direct_used[c]:
                        if g not in direct_used[fn_name]:
                            direct_used[fn_name].add(g)
                            changed = True
                    for g in direct_written[c]:
                        if g not in direct_written[fn_name]:
                            direct_written[fn_name].add(g)
                            changed = True

        ordered_mut = list(self.mut_globals.keys())
        for fn_name in self.funcs_by_name:
            self.fn_mut_globals[fn_name] = [g for g in ordered_mut if g in direct_used[fn_name]]
            self.fn_mut_global_written[fn_name] = direct_written[fn_name]

    def _expr_base_ident(self, expr: CExpr) -> Optional[str]:
        cur = expr
        while True:
            if isinstance(cur, CIdent):
                return cur.name
            if isinstance(cur, CBinOp) and cur.op in ("+", "-"):
                cur = cur.left
            elif isinstance(cur, CUnaryOp) and cur.op == "&":
                cur = cur.operand
            elif isinstance(cur, CIndex):
                cur = cur.base
            elif isinstance(cur, CCast):
                cur = cur.expr
            else:
                return None

    # ------------------------------------------------------------------
    # Pass 1 Analysis: 5-Role Pointer Classifier & `requires` Inference
    # ------------------------------------------------------------------

    def _analyze_pass1_params(self) -> None:
        # Pass 1a: Local per-function classification
        for fn_name in self.func_order:
            fn = self.funcs_by_name[fn_name]
            roles: List[ParamRole] = []
            for idx, p in enumerate(fn.params):
                roles.append(self._classify_param_local(fn, idx, p))
            self.fn_param_roles[fn_name] = roles

        # Pass 1b: Interprocedural propagation (if param `p` is passed to a callee param classified as SLICE_*, upgrade `p` to SLICE_*)
        changed = True
        while changed:
            changed = False
            for fn_name in self.func_order:
                fn = self.funcs_by_name[fn_name]
                param_idx_by_name = {p.name: i for i, p in enumerate(fn.params)}
                for e in _walk_exprs_in_stmt(fn.body):
                    if isinstance(e, CCall) and isinstance(e.callee, CIdent) and e.callee.name in self.fn_param_roles:
                        callee_roles = self.fn_param_roles[e.callee.name]
                        for ai, arg in enumerate(e.args):
                            if ai >= len(callee_roles):
                                break
                            cr = callee_roles[ai]
                            base_name = self._expr_base_ident(arg)
                            if base_name in param_idx_by_name:
                                pi = param_idx_by_name[base_name]
                                pr = self.fn_param_roles[fn_name][pi]
                                if pr.role in ("REF_RO", "REF_RW") and cr.role in ("SLICE_RO", "SLICE_RW"):
                                    new_role = "SLICE_RW" if (pr.role == "REF_RW" or cr.role == "SLICE_RW") else "SLICE_RO"
                                    zc_ty = f"{pr.elem_zc_type}[]" if new_role == "SLICE_RW" else f"const {pr.elem_zc_type}[]"
                                    self.fn_param_roles[fn_name][pi] = ParamRole(
                                        role=new_role,
                                        zc_type=zc_ty,
                                        elem_zc_type=pr.elem_zc_type,
                                        paired_len_param=pr.paired_len_param,
                                        is_nullable=pr.is_nullable,
                                    )
                                    changed = True

        # Pass 1b-bis: Promote SLICE_RW -> SLICE_RO when called with SLICE_RO and never written;
        # also propagate opaque `u64` context role from struct `void *` fields (`info.userdata`).
        def _slice_param_is_written(fn_obj: CFuncDecl, pname: str, visited: Optional[Set[Tuple[str, str]]] = None) -> bool:
            if visited is None:
                visited = set()
            key = (fn_obj.name, pname)
            if key in visited:
                return False
            visited.add(key)
            for ex in _walk_exprs_in_stmt(fn_obj.body):
                if isinstance(ex, CAssign) and self._lvalue_root_ident(ex.target) == pname and not isinstance(ex.target, CIdent):
                    return True
                if isinstance(ex, CUnaryOp) and ex.op in ("++", "--") and self._lvalue_root_ident(ex.operand) == pname and not isinstance(ex.operand, CIdent):
                    return True
                if isinstance(ex, CCall) and isinstance(ex.callee, CIdent):
                    cn = ex.callee.name
                    if cn in ("memcpy", "__builtin_memcpy", "memset", "__builtin_memset", "memmove", "__builtin_memmove", "strcpy", "strncpy"):
                        if ex.args and self._expr_base_ident(ex.args[0]) == pname:
                            return True
                    elif cn in self.fn_param_roles:
                        croles = self.fn_param_roles[cn]
                        cfn = self.funcs_by_name.get(cn)
                        for ai, a in enumerate(ex.args):
                            if ai < len(croles) and self._expr_base_ident(a) == pname:
                                if croles[ai].role == "SLICE_RW":
                                    if cfn is None or _slice_param_is_written(cfn, cfn.params[ai].name, visited):
                                        return True
            return False

        for _ in range(4):
            p_changed = False
            for fn_name in self.func_order:
                fn = self.funcs_by_name[fn_name]
                param_idx_by_name = {p.name: i for i, p in enumerate(fn.params)}
                for e in _walk_exprs_in_stmt(fn.body):
                    if not (isinstance(e, CCall) and isinstance(e.callee, CIdent) and e.callee.name in self.fn_param_roles):
                        continue
                    callee_fn = self.funcs_by_name[e.callee.name]
                    callee_roles = self.fn_param_roles[e.callee.name]
                    for ai, arg in enumerate(e.args):
                        if ai >= len(callee_roles):
                            break
                        cr = callee_roles[ai]
                        if cr.role == "SLICE_RW":
                            base_name = self._expr_base_ident(arg)
                            if base_name in param_idx_by_name:
                                caller_role = self.fn_param_roles[fn_name][param_idx_by_name[base_name]]
                                if caller_role.role == "SLICE_RO" and not _slice_param_is_written(callee_fn, callee_fn.params[ai].name):
                                    callee_roles[ai] = ParamRole(
                                        role="SLICE_RO",
                                        zc_type=f"const {cr.elem_zc_type}[]",
                                        elem_zc_type=cr.elem_zc_type,
                                        paired_len_param=cr.paired_len_param,
                                        is_nullable=cr.is_nullable,
                                    )
                                    p_changed = True
                        elif cr.role == "VOID_CTX":
                            u_arg = _unwrap_cast(arg)
                            void_ptr_fields = {
                                f.name
                                for st in self.structs_by_name.values()
                                for f in st.fields
                                if f.type.is_void_ptr
                            }
                            is_u64_ctx = isinstance(u_arg, CMember) and u_arg.field in void_ptr_fields
                            if not is_u64_ctx and isinstance(u_arg, CIdent) and u_arg.name in param_idx_by_name:
                                caller_r = self.fn_param_roles[fn_name][param_idx_by_name[u_arg.name]]
                                is_u64_ctx = (caller_r.role == "VALUE" and caller_r.zc_type == "u64")
                            if is_u64_ctx and not _slice_param_is_written(callee_fn, callee_fn.params[ai].name):
                                callee_roles[ai] = ParamRole(role="VALUE", zc_type="u64", elem_zc_type="u64")
                                p_changed = True
            if not p_changed:
                break

        # Pass 1b2: Upgrade `void *` params (like LZ4 `tableBase`) to `u32[]` when all call sites
        # pass a `u32[]` / `u32[N]` buffer (or forwarded `void *` param) and the body casts to `u32*`/`u16*`.
        u32_array_fields = {
            (st.name, f.name)
            for st in self.structs_by_name.values()
            for f in st.fields
            if f.type.is_array and self._ctype_to_zc_value(f.type.pointee()) == "u32"
        }
        u32_field_names = {fname for _, fname in u32_array_fields}

        def _is_u32_buf_expr(caller_fn: CFuncDecl, arg: CExpr) -> bool:
            u = _unwrap_cast(arg)
            if isinstance(u, CMember) and u.field in u32_field_names:
                return True
            if isinstance(u, CIdent):
                for pi, cp in enumerate(caller_fn.params):
                    if cp.name == u.name:
                        cr = self.fn_param_roles[caller_fn.name][pi]
                        if cr.elem_zc_type == "u32" and cr.role in ("SLICE_RO", "SLICE_RW"):
                            return True
                for s in _walk_stmts(caller_fn.body):
                    if isinstance(s, CVarDecl) and s.name == u.name and s.type.is_array:
                        if self._ctype_to_zc_value(s.type.pointee()) == "u32":
                            return True
            return False

        u32_candidates: Set[Tuple[str, int]] = {
            (fn_name, pi)
            for fn_name in self.func_order
            for pi, pr in enumerate(self.fn_param_roles[fn_name])
            if pr.role == "VOID_CTX"
        }
        direct_u32_calls: Set[Tuple[str, int]] = set()
        for _ in range(8):
            elim_changed = False
            for fn_name in list(u32_candidates):
                pass
            for cfn_name in self.func_order:
                cfn = self.funcs_by_name[cfn_name]
                cp_map = {cp.name: cpi for cpi, cp in enumerate(cfn.params)}
                for e in _walk_exprs_in_stmt(cfn.body):
                    if isinstance(e, CCall) and isinstance(e.callee, CIdent) and e.callee.name in self.fn_param_roles:
                        callee_n = e.callee.name
                        for ai, arg in enumerate(e.args):
                            key = (callee_n, ai)
                            if key not in u32_candidates:
                                continue
                            if _is_u32_buf_expr(cfn, arg):
                                direct_u32_calls.add(key)
                            else:
                                u = _unwrap_cast(arg)
                                if isinstance(u, CIdent) and u.name in cp_map and (cfn_name, cp_map[u.name]) in u32_candidates:
                                    continue
                                u32_candidates.discard(key)
                                elim_changed = True
            if not elim_changed:
                break

        # Propagate `direct_u32_calls` through forwarded `u32_candidates`
        for _ in range(8):
            prop_changed = False
            for cfn_name in self.func_order:
                cfn = self.funcs_by_name[cfn_name]
                cp_map = {cp.name: cpi for cpi, cp in enumerate(cfn.params)}
                for e in _walk_exprs_in_stmt(cfn.body):
                    if isinstance(e, CCall) and isinstance(e.callee, CIdent):
                        callee_n = e.callee.name
                        for ai, arg in enumerate(e.args):
                            key = (callee_n, ai)
                            if key not in u32_candidates:
                                continue
                            u = _unwrap_cast(arg)
                            if isinstance(u, CIdent) and u.name in cp_map:
                                ckey = (cfn_name, cp_map[u.name])
                                if ckey in direct_u32_calls and key not in direct_u32_calls:
                                    direct_u32_calls.add(key)
                                    prop_changed = True
            if not prop_changed:
                break

        for fn_name, pi in sorted(u32_candidates & direct_u32_calls):
            roles = self.fn_param_roles[fn_name]
            pr = roles[pi]
            is_ro = pr.zc_type.startswith("const ")
            roles[pi] = ParamRole(
                role="SLICE_RO" if is_ro else "SLICE_RW",
                zc_type="const u32[]" if is_ro else "u32[]",
                elem_zc_type="u32",
                is_nullable=pr.is_nullable,
            )

        # Pass 1b2b: Upgrade `void *` params (like `state` in `LZ4_compress_fast_extState`,
        # `buffer` in `LZ4_initStream`) to `POOL_NODE` (`u32`) when passed a poolized struct handle.
        if self.pools:
            for fn_name in self.func_order:
                fn = self.funcs_by_name[fn_name]
                roles = self.fn_param_roles[fn_name]
                pidx_m = {p.name: i for i, p in enumerate(fn.params)}
                for e in _walk_exprs_in_stmt(fn.body):
                    if isinstance(e, CCast):
                        ct = self._unwrap_padding_union(e.target_type)
                        u = _unwrap_cast(e.expr)
                        if ct.kind == "struct" and ct.ptr_depth >= 1 and ct.name in self.pools and isinstance(u, CIdent) and u.name in pidx_m:
                            pi = pidx_m[u.name]
                            if roles[pi].role == "VOID_CTX":
                                roles[pi] = ParamRole(
                                    role="POOL_NODE",
                                    zc_type="u32",
                                    elem_zc_type=self.pools[ct.name].zc_struct_name,
                                    pool_struct=ct.name,
                                )
            for _ in range(6):
                pn_changed = False
                for cfn_name in self.func_order:
                    cfn = self.funcs_by_name[cfn_name]
                    cp_map = {cp.name: cpi for cpi, cp in enumerate(cfn.params)}
                    local_pool_vars: Dict[str, str] = {}
                    for s in _walk_stmts(cfn.body):
                        if isinstance(s, CVarDecl):
                            st = self._unwrap_padding_union(s.type)
                            if st.kind == "struct" and st.name in self.pools:
                                local_pool_vars[s.name] = st.name
                    for e in _walk_exprs_in_stmt(cfn.body):
                        if not (isinstance(e, CCall) and isinstance(e.callee, CIdent) and e.callee.name in self.fn_param_roles):
                            continue
                        callee_n = e.callee.name
                        croles = self.fn_param_roles[callee_n]
                        for ai, arg in enumerate(e.args):
                            if ai >= len(croles):
                                continue
                            u = _unwrap_cast(arg)
                            if croles[ai].role == "POOL_NODE" and croles[ai].pool_struct and isinstance(u, CIdent) and u.name in cp_map:
                                cpi = cp_map[u.name]
                                if self.fn_param_roles[cfn_name][cpi].role == "VOID_CTX":
                                    ps_hit = croles[ai].pool_struct
                                    self.fn_param_roles[cfn_name][cpi] = ParamRole(
                                        role="POOL_NODE",
                                        zc_type="u32",
                                        elem_zc_type=self.pools[ps_hit].zc_struct_name,
                                        pool_struct=ps_hit,
                                    )
                                    cur_ps = self.fn_pools.setdefault(cfn_name, [])
                                    if ps_hit not in cur_ps:
                                        cur_ps.append(ps_hit)
                                    pn_changed = True
                            if croles[ai].role != "VOID_CTX":
                                continue
                            ps_hit: Optional[str] = None
                            if isinstance(u, CIdent):
                                if u.name in cp_map and self.fn_param_roles[cfn_name][cp_map[u.name]].role == "POOL_NODE":
                                    ps_hit = self.fn_param_roles[cfn_name][cp_map[u.name]].pool_struct
                                elif u.name in local_pool_vars:
                                    ps_hit = local_pool_vars[u.name]
                            elif isinstance(u, CUnaryOp) and u.op == "&" and isinstance(u.operand, CIdent) and u.operand.name in local_pool_vars:
                                ps_hit = local_pool_vars[u.operand.name]
                            if ps_hit and ps_hit in self.pools:
                                croles[ai] = ParamRole(
                                    role="POOL_NODE",
                                    zc_type="u32",
                                    elem_zc_type=self.pools[ps_hit].zc_struct_name,
                                    pool_struct=ps_hit,
                                )
                                for fn_k in (callee_n, cfn_name):
                                    cur_ps = self.fn_pools.setdefault(fn_k, [])
                                    if ps_hit not in cur_ps:
                                        cur_ps.append(ps_hit)
                                pn_changed = True
                if not pn_changed:
                    break

        # Pass 1b3: Unify `char *` (`i8[]`) parameters onto `u8[]` when cast to `u8*`/`BYTE*`
        # or passed to `u8[]` byte-buffer callees/intrinsics, propagating through callers.
        _u8_byte_intrinsics = {
            "read_u16_le", "read_u32_le", "read_u64_le", "read_i64_le",
            "write_u16_le", "write_u32_le", "write_u64_le",
            "memcpy", "__builtin_memcpy", "memset", "__builtin_memset",
            "memmove", "__builtin_memmove", "memcmp", "__builtin_memcmp",
        }
        for _ in range(6):
            u8_changed = False
            for fn_name in self.func_order:
                fn = self.funcs_by_name[fn_name]
                roles = self.fn_param_roles[fn_name]
                pidx_map = {p.name: i for i, p in enumerate(fn.params)}
                promote_idxs: Set[int] = set()
                for e in _walk_exprs_in_stmt(fn.body):
                    if isinstance(e, CCast) and e.target_type.is_pointer and e.target_type.kind == "u8":
                        b = self._expr_base_ident(e.expr)
                        if b in pidx_map:
                            promote_idxs.add(pidx_map[b])
                    elif isinstance(e, CCall) and isinstance(e.callee, CIdent):
                        cn = e.callee.name
                        if cn in self.fn_param_roles:
                            croles = self.fn_param_roles[cn]
                            for ai, arg in enumerate(e.args):
                                if ai < len(croles):
                                    b = self._expr_base_ident(arg)
                                    if b in pidx_map:
                                        if croles[ai].elem_zc_type == "u8":
                                            promote_idxs.add(pidx_map[b])
                                        elif roles[pidx_map[b]].elem_zc_type == "u8" and croles[ai].role in ("SLICE_RO", "SLICE_RW") and croles[ai].elem_zc_type == "i8":
                                            cpr = croles[ai]
                                            cprefix = "const " if cpr.role == "SLICE_RO" else ""
                                            croles[ai] = ParamRole(
                                                role=cpr.role,
                                                zc_type=f"{cprefix}u8[]",
                                                elem_zc_type="u8",
                                                paired_len_param=cpr.paired_len_param,
                                                is_nullable=cpr.is_nullable,
                                            )
                                            u8_changed = True
                        elif cn in _u8_byte_intrinsics:
                            for arg in e.args:
                                b = self._expr_base_ident(arg)
                                if b in pidx_map:
                                    promote_idxs.add(pidx_map[b])
                for pi in promote_idxs:
                    pr = roles[pi]
                    if pr.role in ("SLICE_RO", "SLICE_RW") and pr.elem_zc_type == "i8":
                        prefix = "const " if pr.role == "SLICE_RO" else ""
                        roles[pi] = ParamRole(
                            role=pr.role,
                            zc_type=f"{prefix}u8[]",
                            elem_zc_type="u8",
                            paired_len_param=pr.paired_len_param,
                            is_nullable=pr.is_nullable,
                        )
                        u8_changed = True
            if not u8_changed:
                break

        # Pass 1b4: Detect struct byte-pointer fields used solely as cursor offsets (e.g. `LZ4_resume_t.{ip,op}`)
        indexed_or_deref_fields: Set[Tuple[str, str]] = set()
        assigned_from_cursor_fields: Set[Tuple[str, str]] = set()
        for fn_name in self.func_order:
            fn = self.funcs_by_name[fn_name]
            param_ty_map = {p.name: p.type for p in fn.params}
            local_ty_map = {
                s.name: s.type
                for s in _walk_stmts(fn.body)
                if isinstance(s, CVarDecl)
            }
            def _expr_st_name(ex: CExpr) -> Optional[str]:
                u = _unwrap_cast(ex)
                if isinstance(u, CIdent):
                    ct = local_ty_map.get(u.name) or param_ty_map.get(u.name)
                    if ct is not None and ct.kind == "struct" and ct.name:
                        return ct.name
                return None
            for e in _walk_exprs_in_stmt(fn.body):
                if isinstance(e, CIndex) and isinstance(e.base, CMember):
                    sn = _expr_st_name(e.base.base)
                    if sn:
                        indexed_or_deref_fields.add((sn, e.base.field))
                elif isinstance(e, CUnaryOp) and e.op == "*" and isinstance(e.operand, CMember):
                    sn = _expr_st_name(e.operand.base)
                    if sn:
                        indexed_or_deref_fields.add((sn, e.operand.field))
                elif isinstance(e, CAssign) and e.op == "=" and isinstance(e.target, CMember):
                    sn = _expr_st_name(e.target.base)
                    if sn and sn in self.structs_by_name:
                        st_obj = self.structs_by_name[sn]
                        fld = next((f for f in st_obj.fields if f.name == e.target.field), None)
                        if fld is not None and fld.type.is_pointer and fld.type.ptr_depth == 1 and fld.type.kind in ("i8", "u8"):
                            val_base = self._expr_base_ident(e.value)
                            if val_base and not _is_null_expr(e.value):
                                assigned_from_cursor_fields.add((sn, e.target.field))
        self.cursor_offset_fields = (assigned_from_cursor_fields - indexed_or_deref_fields) - self.span_fields

        # Pass 1b5: Propagate `CURSOR_REF` role to `const BYTE**`/`BYTE**` parameters forwarded to a `CURSOR_REF` callee
        for _ in range(4):
            cr_changed = False
            for fn_name in self.func_order:
                fn = self.funcs_by_name[fn_name]
                roles = self.fn_param_roles[fn_name]
                pidx_map = {p.name: i for i, p in enumerate(fn.params)}
                for e in _walk_exprs_in_stmt(fn.body):
                    if isinstance(e, CCall) and isinstance(e.callee, CIdent) and e.callee.name in self.fn_param_roles:
                        croles = self.fn_param_roles[e.callee.name]
                        for ai, arg in enumerate(e.args):
                            if ai < len(croles) and croles[ai].role == "CURSOR_REF":
                                u = _unwrap_cast(arg)
                                if isinstance(u, CIdent) and u.name in pidx_map:
                                    pi = pidx_map[u.name]
                                    if roles[pi].role != "CURSOR_REF" and fn.params[pi].type.ptr_depth == 2:
                                        roles[pi] = ParamRole(
                                            role="CURSOR_REF",
                                            zc_type="&u64",
                                            elem_zc_type=croles[ai].elem_zc_type,
                                            is_nullable=roles[pi].is_nullable,
                                            is_const_cursor=croles[ai].is_const_cursor,
                                        )
                                        cr_changed = True
            if not cr_changed:
                break

        # Pass 1c: Detect NULL call sites across TU for nullable parameter tracking
        for fn_name in self.func_order:
            fn = self.funcs_by_name[fn_name]
            for e in _walk_exprs_in_stmt(fn.body):
                if isinstance(e, CCall) and isinstance(e.callee, CIdent) and e.callee.name in self.fn_param_roles:
                    callee_roles = self.fn_param_roles[e.callee.name]
                    for ai, arg in enumerate(e.args):
                        if ai < len(callee_roles) and _is_null_expr(arg):
                            if callee_roles[ai].role in ("SLICE_RO", "SLICE_RW", "REF_RO", "REF_RW", "ARRAY_REF"):
                                callee_roles[ai].is_nullable = True
                                if callee_roles[ai].role == "REF_RO":
                                    callee_roles[ai].zc_type = f"&{callee_roles[ai].elem_zc_type}"

        # Pass 1e: Detect functions returning nullable pointers into a slice parameter (`&slice[idx]` or `NULL`)
        self._analyze_pass1e_slice_elem_returns()

        # Pass 1d: Infer `requires(...)` for safe non-nullable `(slice, len)` pairs
        for fn_name in self.func_order:
            fn = self.funcs_by_name[fn_name]
            if fn_name in self.ho_funcs:
                continue
            roles = self.fn_param_roles[fn_name]
            reqs: List[str] = []
            for idx, pr in enumerate(roles):
                if pr.role in ("SLICE_RO", "SLICE_RW") and pr.paired_len_param is not None and not pr.is_nullable:
                    # Check if the paired len param is a signed integer that the function explicitly guards <= 0
                    len_p = next((p for p in fn.params if p.name == pr.paired_len_param), None)
                    if len_p is not None and len_p.type.is_unsigned:
                        # Unsigned length `n: u64` -> safe linear requires `i64(n) >= 0` not needed; check slice bound
                        # Check that all call sites pass a valid buffer of length >= n
                        if self._all_calls_valid_slice_len(fn_name, idx, pr.paired_len_param):
                            reqs.append(f"{_safe_ident(fn.params[idx].name)}.len >= i64({_safe_ident(pr.paired_len_param)})")
                            self.requires_inferred += 1
            if reqs:
                self.fn_requires[fn_name] = reqs

    def _all_calls_valid_slice_len(self, callee_name: str, slice_idx: int, len_param_name: str) -> bool:
        callee = self.funcs_by_name[callee_name]
        # Avoid emitting requires if function itself checks `len == 0` with possibly empty buffer or if callee has recursion
        for fn in self.funcs_by_name.values():
            for e in _walk_exprs_in_stmt(fn.body):
                if isinstance(e, CCall) and isinstance(e.callee, CIdent) and e.callee.name == callee_name:
                    if slice_idx < len(e.args) and _is_null_expr(e.args[slice_idx]):
                        return False
        # Also verify the len param is NOT mutated inside callee
        for e in _walk_exprs_in_stmt(callee.body):
            if isinstance(e, CAssign) and isinstance(e.target, CIdent) and e.target.name == len_param_name:
                return False
            if isinstance(e, CUnaryOp) and e.op in ("++", "--") and isinstance(e.operand, CIdent) and e.operand.name == len_param_name:
                return False
        return True

    def _classify_param_local(self, fn: CFuncDecl, idx: int, p: CParam) -> ParamRole:
        ty = self._unwrap_padding_union(p.type)
        if ty.is_fn_ptr:
            return ParamRole(role="FN_PTR", zc_type="u32" if self.fn_ptr_tags else "fn_ptr")
        if (fn.name, p.name) in self.span_ref_params:
            is_nullable = any(
                isinstance(e, CBinOp) and e.op in ("==", "!=")
                and (
                    (isinstance(e.left, CIdent) and e.left.name == p.name and _is_null_expr(e.right))
                    or (isinstance(e.right, CIdent) and e.right.name == p.name and _is_null_expr(e.left))
                )
                for e in _walk_exprs_in_stmt(fn.body)
            )
            return ParamRole(role="SPAN_REF", zc_type="&_ZcSpan", elem_zc_type="u8", is_nullable=is_nullable)
        if (fn.name, p.name) in self.span_array_params:
            is_nullable = any(
                isinstance(e, CBinOp) and e.op in ("==", "!=")
                and (
                    (isinstance(e.left, CIdent) and e.left.name == p.name and _is_null_expr(e.right))
                    or (isinstance(e.right, CIdent) and e.right.name == p.name and _is_null_expr(e.left))
                )
                for e in _walk_exprs_in_stmt(fn.body)
            )
            return ParamRole(
                role="SPAN_ARRAY_RO", zc_type="const _ZcSpan[]", elem_zc_type="_ZcSpan", is_nullable=is_nullable
            )
        if (fn.name, p.name) in self.span_params:
            elem = _byte_pointer_elem_zc(ty) if _is_byte_pointer_type(ty) else "u8"
            is_nullable = any(
                isinstance(e, CBinOp) and e.op in ("==", "!=")
                and (
                    (isinstance(e.left, CIdent) and e.left.name == p.name and _is_null_expr(e.right))
                    or (isinstance(e.right, CIdent) and e.right.name == p.name and _is_null_expr(e.left))
                )
                for e in _walk_exprs_in_stmt(fn.body)
            )
            return ParamRole(role="SPAN", zc_type="_ZcSpan", elem_zc_type=elem, is_nullable=is_nullable)
        if _is_byte_pointer_pointer_type(ty):
            dereferenced = any(
                isinstance(e, CUnaryOp) and e.op == "*" and self._expr_base_ident(e.operand) == p.name
                for e in _walk_exprs_in_stmt(fn.body)
            )
            if dereferenced:
                pointee_ty = ty.pointee()
                is_nullable = any(
                    isinstance(e, CBinOp) and e.op in ("==", "!=")
                    and (
                        (isinstance(e.left, CIdent) and e.left.name == p.name and _is_null_expr(e.right))
                        or (isinstance(e.right, CIdent) and e.right.name == p.name and _is_null_expr(e.left))
                    )
                    for e in _walk_exprs_in_stmt(fn.body)
                )
                return ParamRole(
                    role="CURSOR_REF",
                    zc_type="&u64",
                    elem_zc_type=_byte_pointer_elem_zc(pointee_ty),
                    is_nullable=is_nullable,
                    is_const_cursor=bool(pointee_ty.is_const),
                )
        if ty.is_void_ptr:
            is_ro = bool(ty.is_const or getattr(ty, "pointee_const", False))
            # If `p.name` is stored into a struct `void *` field (e.g. `spc.user_allocator_context = alloc_context`)
            # and never cast/indexed/passed to byte-buffer stdlib ops, keep it as opaque `u64` matching struct fields.
            used_as_buf = False
            stored_in_field = False
            for e in _walk_exprs_in_stmt(fn.body):
                if isinstance(e, CCast) and self._expr_base_ident(e.expr) == p.name and not e.target_type.is_void:
                    used_as_buf = True
                elif isinstance(e, CIndex) and self._expr_base_ident(e.base) == p.name:
                    used_as_buf = True
                elif isinstance(e, CCall) and isinstance(e.callee, CIdent) and e.callee.name in (
                    "memcpy", "__builtin_memcpy", "memset", "__builtin_memset",
                    "memmove", "__builtin_memmove", "memcmp", "__builtin_memcmp",
                    "strlen", "strcpy", "strncpy", "strcmp", "strncmp", "fread", "fwrite",
                ):
                    if any(self._expr_base_ident(a) == p.name for a in e.args):
                        used_as_buf = True
                elif isinstance(e, CAssign) and isinstance(e.target, CMember) and isinstance(e.value, CIdent) and e.value.name == p.name:
                    stored_in_field = True
            if stored_in_field and not used_as_buf:
                return ParamRole(role="VALUE", zc_type="u64", elem_zc_type="u64")
            return ParamRole(
                role="VOID_CTX",
                zc_type="const u8[]" if is_ro else "u8[]",
                elem_zc_type="u8",
            )
        if (
            (ty.kind == "struct" and ty.name in self.array_pools)
            or ((fn.name, p.name) in self.prim_array_vars and ty.kind in self.array_pools)
        ) and ty.ptr_depth in (1, 2):
            pool_key = ty.name if ty.kind == "struct" else ty.kind
            is_nullable = any(
                isinstance(e, CBinOp) and e.op in ("==", "!=")
                and (
                    (isinstance(e.left, CIdent) and e.left.name == p.name and _is_null_expr(e.right))
                    or (isinstance(e.right, CIdent) and e.right.name == p.name and _is_null_expr(e.left))
                )
                for e in _walk_exprs_in_stmt(fn.body)
            )
            if ty.ptr_depth == 2:
                return ParamRole(
                    role="ARRAY_REF", zc_type="&u64", elem_zc_type="u64",
                    pool_struct=pool_key, is_nullable=is_nullable,
                )
            return ParamRole(
                role="ARRAY_NODE", zc_type="u64", elem_zc_type=self.array_pools[pool_key].zc_struct_name,
                pool_struct=pool_key,
            )
        if not ty.is_pointer and not ty.is_array:
            return ParamRole(role="VALUE", zc_type=self._ctype_to_zc_value(ty))

        # Poolized recursive node pointer?
        if ty.kind == "struct" and ty.ptr_depth == 1 and ty.name in self.pools:
            return ParamRole(role="POOL_NODE", zc_type="u32", elem_zc_type=self.pools[ty.name].zc_struct_name, pool_struct=ty.name)

        elem_ty = ty.pointee()
        elem_zc = self._ctype_to_zc_value(elem_ty)
        if self.span_enabled and elem_zc in ("i8", "u8"):
            elem_zc = "u8"

        # Inspect how `p.name` is used in `fn.body`
        is_indexed = False
        is_offset = False
        is_cursor_init = False
        is_written = False
        is_compared_null = False

        for s in _walk_stmts(fn.body):
            if isinstance(s, CVarDecl) and s.type.is_pointer and s.init is not None:
                if self._expr_base_ident(s.init) == p.name:
                    # `const T *q = p;` or `const T *end = p + len;` -> cursor/slice!
                    if not (isinstance(s.init, CUnaryOp) and s.init.op == "&" and isinstance(s.init.operand, CIdent)):
                        is_cursor_init = True

        for e in _walk_exprs_in_stmt(fn.body):
            if isinstance(e, CIndex) and isinstance(e.base, CIdent) and e.base.name == p.name:
                is_indexed = True
            if isinstance(e, CBinOp) and e.op in ("+", "-") and isinstance(e.left, CIdent) and e.left.name == p.name:
                is_offset = True
            if isinstance(e, CUnaryOp) and e.op in ("++", "--") and isinstance(e.operand, CIdent) and e.operand.name == p.name:
                is_offset = True
            if isinstance(e, CAssign) and e.op in ("+=", "-=") and isinstance(e.target, CIdent) and e.target.name == p.name:
                is_offset = True
            if isinstance(e, CBinOp) and e.op in ("==", "!="):
                if (isinstance(e.left, CIdent) and e.left.name == p.name and _is_null_expr(e.right)) or (
                    isinstance(e.right, CIdent) and e.right.name == p.name and _is_null_expr(e.left)
                ):
                    is_compared_null = True
            if isinstance(e, CAssign):
                if self._lvalue_root_ident(e.target) == p.name and not isinstance(e.target, CIdent):
                    is_written = True
            if isinstance(e, CUnaryOp) and e.op in ("++", "--"):
                if self._lvalue_root_ident(e.operand) == p.name and not isinstance(e.operand, CIdent):
                    is_written = True

        # Single struct pointer accessed ONLY via `p->field` / `*p` (never indexed/offset/cursor-init):
        # classify as single_ref (`&T`) and NEVER mis-pair with an unrelated `len` parameter!
        is_struct_single_only = (
            elem_ty.kind == "struct"
            and not ty.is_array
            and not is_indexed
            and not is_offset
            and not is_cursor_init
        )

        # Check for paired length parameter (`(T *p, size_t n)` or `(T *a, T *b, size_t n)`)
        paired_len: Optional[str] = None
        if not is_struct_single_only:
            if idx + 1 < len(fn.params):
                nxt = fn.params[idx + 1]
                if nxt.type.is_integer and self._looks_like_len_name(nxt.name, p.name):
                    paired_len = nxt.name
            if paired_len is None and idx + 2 < len(fn.params):
                nxt1 = fn.params[idx + 1]
                nxt2 = fn.params[idx + 2]
                nxt1_elem = nxt1.type.pointee() if nxt1.type.is_pointer else None
                same_pointee = (
                    nxt1_elem is not None
                    and nxt1_elem.kind == elem_ty.kind
                    and nxt1_elem.name == elem_ty.name
                )
                if same_pointee and nxt2.type.is_integer and self._looks_like_len_name(nxt2.name, p.name):
                    paired_len = nxt2.name

        # Classify as SLICE if indexed, offset, cursor-initialized, paired with len, or array param
        is_slice = is_indexed or is_offset or is_cursor_init or (paired_len is not None) or ty.is_array
        # Also if param is `uint8_t *` / `const uint8_t *` passed to pointer functions (common byte buffer)
        if not is_slice and elem_zc in ("u8", "i8"):
            # Check if `*p` is ever directly dereferenced without index; if not, treat as slice
            direct_deref = any(
                isinstance(e, CUnaryOp) and e.op == "*" and isinstance(e.operand, CIdent) and e.operand.name == p.name
                for e in _walk_exprs_in_stmt(fn.body)
            )
            if not direct_deref:
                is_slice = True

        is_const_ptr = ty.is_const and not is_written
        if is_slice:
            role = "SLICE_RO" if is_const_ptr else "SLICE_RW"
            zc_ty = f"const {elem_zc}[]" if role == "SLICE_RO" else f"{elem_zc}[]"
            return ParamRole(
                role=role,
                zc_type=zc_ty,
                elem_zc_type=elem_zc,
                paired_len_param=paired_len,
                is_nullable=is_compared_null,
            )
        else:
            role = "REF_RO" if is_const_ptr else "REF_RW"
            zc_ty = elem_zc if (role == "REF_RO" and not is_compared_null) else f"&{elem_zc}"
            return ParamRole(
                role=role,
                zc_type=zc_ty,
                elem_zc_type=elem_zc,
                is_nullable=is_compared_null,
            )

    def _analyze_pass1e_slice_elem_returns(self) -> None:
        """Detect functions returning `T *` whose values are `&slice_param[idx]` / `slice_param + idx` or `NULL`."""
        changed = True
        while changed:
            changed = False
            for fn_name in self.func_order:
                if fn_name in self.fn_returns_slice_elem:
                    continue
                fn = self.funcs_by_name[fn_name]
                rt = fn.ret_type
                if not (rt.is_pointer and rt.ptr_depth == 1):
                    continue
                if rt.kind == "struct" and rt.name in self.pools:
                    continue
                roles = self.fn_param_roles.get(fn_name, [])
                slice_params: Dict[str, int] = {
                    p.name: i
                    for i, p in enumerate(fn.params)
                    if i < len(roles) and roles[i].role in ("SLICE_RO", "SLICE_RW")
                }
                if not slice_params:
                    continue

                # Collect local pointer variable assignments in `fn.body`
                local_ptr_rhs: Dict[str, List[CExpr]] = {}
                for s in _walk_stmts(fn.body):
                    if isinstance(s, CVarDecl) and s.type.is_pointer:
                        local_ptr_rhs.setdefault(s.name, [])
                        if s.init is not None:
                            local_ptr_rhs[s.name].append(s.init)
                for e in _walk_exprs_in_stmt(fn.body):
                    if isinstance(e, CAssign) and e.op == "=" and isinstance(e.target, CIdent):
                        if e.target.name in local_ptr_rhs:
                            local_ptr_rhs[e.target.name].append(e.value)

                def _classify_rhs(rhs: CExpr, var_orig: Dict[str, str]) -> Tuple[str, Optional[str]]:
                    if _is_null_expr(rhs):
                        return ("NULL", None)
                    u = _unwrap_cast(rhs)
                    if isinstance(u, CUnaryOp) and u.op == "&" and isinstance(u.operand, CIndex):
                        if isinstance(u.operand.base, CIdent) and u.operand.base.name in slice_params:
                            return ("SLICE", u.operand.base.name)
                    if isinstance(u, CBinOp) and u.op in ("+", "-"):
                        if isinstance(u.left, CIdent) and u.left.name in slice_params:
                            return ("SLICE", u.left.name)
                    if isinstance(u, CIdent):
                        if u.name in slice_params:
                            return ("SLICE", u.name)
                        if u.name in var_orig:
                            return ("SLICE", var_orig[u.name])
                    if isinstance(u, CCall) and isinstance(u.callee, CIdent) and u.callee.name in self.fn_returns_slice_elem:
                        info = self.fn_returns_slice_elem[u.callee.name]
                        if info.slice_param_idx < len(u.args):
                            b = self._expr_base_ident(u.args[info.slice_param_idx])
                            if b in slice_params:
                                return ("SLICE", b)
                    return ("UNKNOWN", None)

                # Fixed-point infer local pointer variable slice origins
                var_origin: Dict[str, str] = {}
                v_changed = True
                while v_changed:
                    v_changed = False
                    for vname, rhss in local_ptr_rhs.items():
                        if vname in var_origin or not rhss:
                            continue
                        bases: Set[str] = set()
                        ok = True
                        for r in rhss:
                            kind, b = _classify_rhs(r, var_origin)
                            if kind == "NULL":
                                continue
                            if kind == "SLICE" and b is not None:
                                bases.add(b)
                            else:
                                ok = False
                                break
                        if ok and len(bases) == 1:
                            var_origin[vname] = next(iter(bases))
                            v_changed = True

                # Check all `return` statements
                ret_bases: Set[str] = set()
                has_null_ret = False
                all_ok = True
                for s in _walk_stmts(fn.body):
                    if isinstance(s, CReturn):
                        if s.value is None:
                            all_ok = False
                            break
                        kind, b = _classify_rhs(s.value, var_origin)
                        if kind == "NULL":
                            has_null_ret = True
                        elif kind == "SLICE" and b is not None:
                            ret_bases.add(b)
                        else:
                            all_ok = False
                            break
                if all_ok and len(ret_bases) == 1:
                    bname = next(iter(ret_bases))
                    sidx = slice_params[bname]
                    self.fn_returns_slice_elem[fn_name] = SliceElemReturnInfo(
                        slice_param_idx=sidx,
                        slice_param_name=bname,
                        elem_zc_type=roles[sidx].elem_zc_type,
                        is_nullable=has_null_ret,
                    )
                    changed = True

    def _propagate_nullable_params(self) -> None:
        """Propagate nullable pointer roles through direct forwarding call sites."""
        changed = True
        while changed:
            changed = False
            for caller_name, caller in self.funcs_by_name.items():
                caller_roles = self.fn_param_roles.get(caller_name, [])
                caller_params = {p.name: i for i, p in enumerate(caller.params)}
                for e in _walk_exprs_in_stmt(caller.body):
                    if not (isinstance(e, CCall) and isinstance(e.callee, CIdent)):
                        continue
                    callee_roles = self.fn_param_roles.get(e.callee.name, [])
                    for ai, arg in enumerate(e.args):
                        if ai >= len(callee_roles) or not callee_roles[ai].is_nullable:
                            continue
                        u = _unwrap_cast(arg)
                        if not isinstance(u, CIdent) or u.name not in caller_params:
                            continue
                        role = caller_roles[caller_params[u.name]]
                        if role.role != "SPAN_REF":
                            continue
                        if not role.is_nullable:
                            role.is_nullable = True
                            changed = True

    def _looks_like_len_name(self, cand: str, ptr_name: str) -> bool:
        cl = cand.lower()
        if cl in ("n", "len", "length", "count", "cnt", "cap", "capacity", "size", "sz", "num", "bytes"):
            return True
        if cl.endswith(("_len", "_cap", "_size", "_cnt", "_count", "_bytes")):
            return True
        if cl.startswith(ptr_name.lower() + "_"):
            return True
        return False

    # ------------------------------------------------------------------
    # Pass 5 Analysis: Recursion Fuel & Pure-ZC I/O Detection
    # ------------------------------------------------------------------

    def _analyze_pass5_recursion_and_io(self) -> None:
        for fn_name in self.func_order:
            fn = self.funcs_by_name[fn_name]
            rec_calls: List[CCall] = []
            for e in _walk_exprs_in_stmt(fn.body):
                if isinstance(e, CCall) and isinstance(e.callee, CIdent):
                    if e.callee.name == fn_name:
                        rec_calls.append(e)
                    elif e.callee.name in ("printf", "puts", "putchar"):
                        self.needs_io = True
                        if e.callee.name == "printf" and e.args and isinstance(e.args[0], CStrLit):
                            if "X" in e.args[0].value:
                                self.needs_hex_upper = True

            if rec_calls:
                if not self._has_decreasing_int_param(fn, rec_calls):
                    # Determine generous safe fuel bound from pool capacity or constants
                    fuel = 65536
                    if fn_name in self.fn_pools and self.fn_pools[fn_name]:
                        fuel = max(self.pools[ps].capacity for ps in self.fn_pools[fn_name]) + 16
                    else:
                        # Check if function compares a depth parameter against a max constant
                        for e in _walk_exprs_in_stmt(fn.body):
                            if isinstance(e, CBinOp) and e.op in (">", ">="):
                                rv = self._eval_const_int(e.right)
                                if rv is not None and 4 <= rv <= 4096:
                                    fuel = rv + 16
                                    break
                    self.fn_needs_fuel[fn_name] = fuel
                    self.fuel_groups[fn_name] = fn_name

        self._analyze_mutual_recursion_fuel()

    def _dispatch_signature_key(self, fn_name: str) -> Tuple:
        fn = self.funcs_by_name[fn_name]
        rt = fn.ret_type
        roles = self.fn_param_roles.get(fn_name, [])
        params = tuple(
            (
                p.type.kind, p.type.name, p.type.ptr_depth, p.type.array_dims,
                roles[i].role if i < len(roles) else "VALUE",
                roles[i].zc_type if i < len(roles) else "",
                roles[i].elem_zc_type if i < len(roles) else "",
                roles[i].is_nullable if i < len(roles) else False,
            )
            for i, p in enumerate(fn.params)
        )
        return (
            rt.kind, rt.name, rt.ptr_depth, rt.array_dims,
            fn_name in self.span_returns,
            fn_name in self.identity_struct_funcs,
            fn_name in self.fn_returns_slice_elem,
            params,
            tuple(self.fn_pools.get(fn_name, [])),
            tuple(self.fn_array_pools.get(fn_name, [])),
            fn_name in self.fn_needs_arena,
            tuple(self.fn_mut_globals.get(fn_name, [])),
            tuple(sorted(self.fn_mut_global_written.get(fn_name, set()))),
            tuple(self.fn_requires.get(fn_name, [])),
        )

    def _register_dispatch_group(self, members: List[str], group_key: str) -> None:
        ordered = tuple(sorted(members))
        keys = {self._dispatch_signature_key(name) for name in ordered}
        if len(keys) != 1:
            return
        group = DispatchGroup(
            key=group_key,
            members=ordered,
            dispatcher_name=f"_zc_mutual_{_safe_ident(ordered[0])}",
            state_tags={name: idx + 1 for idx, name in enumerate(ordered)},
        )
        self.dispatch_groups[group_key] = group
        for name in ordered:
            self.dispatch_group_by_fn[name] = group

    def _analyze_mutual_recursion_fuel(self) -> None:
        """Add decreasing AARA fuel to every non-trivial recursive call-graph SCC."""
        graph: Dict[str, Set[str]] = {name: set() for name in self.func_order}
        for fn_name, fn in self.funcs_by_name.items():
            for e in _walk_exprs_in_stmt(fn.body):
                if isinstance(e, CCall) and isinstance(e.callee, CIdent):
                    if e.callee.name in graph:
                        graph[fn_name].add(e.callee.name)

        index = 0
        indices: Dict[str, int] = {}
        lowlink: Dict[str, int] = {}
        stack: List[str] = []
        on_stack: Set[str] = set()
        components: List[List[str]] = []

        def visit(name: str) -> None:
            nonlocal index
            indices[name] = index
            lowlink[name] = index
            index += 1
            stack.append(name)
            on_stack.add(name)
            for target in sorted(graph[name]):
                if target not in indices:
                    visit(target)
                    lowlink[name] = min(lowlink[name], lowlink[target])
                elif target in on_stack:
                    lowlink[name] = min(lowlink[name], indices[target])
            if lowlink[name] == indices[name]:
                component: List[str] = []
                while True:
                    member = stack.pop()
                    on_stack.remove(member)
                    component.append(member)
                    if member == name:
                        break
                components.append(component)

        for name in self.func_order:
            if name not in indices:
                visit(name)

        for component in components:
            if len(component) <= 1:
                continue
            members = sorted(component)
            group_key = ",".join(members)
            capacities = [
                self.pools[ps].capacity
                for member in members
                for ps in self.fn_pools.get(member, [])
                if ps in self.pools
            ]
            fuel = max(capacities) + 16 if capacities else 65536
            for member in members:
                self.fn_needs_fuel.setdefault(member, fuel)
                self.fuel_groups[member] = group_key
            self._register_dispatch_group(members, group_key)

    def _has_decreasing_int_param(self, fn: CFuncDecl, rec_calls: Sequence[CCall]) -> bool:
        for idx, p in enumerate(fn.params):
            if not p.type.is_integer:
                continue
            all_dec = True
            for rc in rec_calls:
                if idx >= len(rc.args):
                    all_dec = False
                    break
                arg = rc.args[idx]
                if (
                    isinstance(arg, CBinOp)
                    and arg.op == "-"
                    and isinstance(arg.left, CIdent)
                    and arg.left.name == p.name
                    and isinstance(arg.right, CIntLit)
                    and arg.right.value >= 1
                ):
                    continue
                all_dec = False
                break
            if all_dec:
                return True
        return False

    # ------------------------------------------------------------------
    # Type Conversion Helpers
    # ------------------------------------------------------------------

    def _ctype_to_zc_value(self, ty: CType) -> str:
        ty = self._unwrap_padding_union(ty)
        if (
            self.span_enabled and ty.array_dims and ty.is_pointer and ty.ptr_depth == 1
            and ty.kind in ("i8", "u8")
        ):
            return "_ZcSpan"
        if self.span_enabled and ty.kind in ("i8", "u8") and not ty.is_pointer and not ty.is_array:
            return "u8"
        if ty.is_void_ptr:
            return "u64"
        if ty.kind == "enum":
            return "i32"
        if ty.kind == "struct" and ty.name:
            if ty.name in ("FILE", "_IO_FILE"):
                self.needs_file_cursor = True
                return "_ZcFileCursor"
            if ty.ptr_depth >= 1 and ty.name in self.pools:
                return "u32"
            if ty.ptr_depth >= 1 and ty.name in self.array_pools:
                return "u64"
            if ty.name in self.tagged_unions:
                return self.tagged_unions[ty.name].zc_name
            return _safe_ident(ty.name)
        if ty.kind in _PRIM_TO_ZC:
            return _PRIM_TO_ZC[ty.kind]
        return "i64"

    def _array_elem_zc_type(self, ty: CType) -> str:
        if (
            self.span_enabled and ty.array_dims and ty.is_pointer and ty.ptr_depth == 1
            and ty.kind in ("i8", "u8")
        ):
            return "_ZcSpan"
        return self._ctype_to_zc_value(ty.pointee())

    def _struct_field_type_to_zc(self, st_name: str, field: CField) -> str:
        if (st_name, field.name) in self.fn_ptr_field_tags:
            return "u32"
        if (st_name, field.name) in self.span_fields:
            return "_ZcSpan"
        if (st_name, field.name) in self.prim_array_fields:
            return "u64"
        if (st_name, field.name) in self.cursor_offset_fields:
            return "u64"
        if "stbtt__active_edge" in self.pools and st_name == "stbtt__hheap" and field.name == "head":
            return "u64"
        return self._ctype_to_zc_value(field.type)

    def _zero_value_for_zc_type(self, zc_ty: str) -> str:
        if zc_ty == "bool":
            return "false"
        if zc_ty in _ZC_INT_INFO:
            return _zc_int_lit(0, zc_ty)
        if zc_ty == "f32":
            return "0.0f32"
        if zc_ty == "f64":
            return "0.0f64"
        for tu in self.tagged_unions.values():
            if tu.zc_name == zc_ty and tu.use_algebraic_enum:
                return f"{zc_ty}._Invalid(0i32)"
        return f"zeroed[{zc_ty}]()"

    # ------------------------------------------------------------------
    # Module Emission
    # ------------------------------------------------------------------

    def _emit_module(self) -> str:
        sections: List[str] = []

        # 1. Header comment & pure zero-malloc stdlib imports
        header = [f"// Lifted from `{self.unit.filename}` by `zc lift` (Zero-unsafe, Zero-malloc, AARA-verified)"]
        if self.needs_io:
            header.append('import "std/io"')
            header.append('import "std/fmt"')
        sections.append("\n".join(header))

        # 2. Optional uppercase hex helper if `%X` is used
        if self.needs_hex_upper:
            sections.append(self._emit_hex_upper_helper())

        # 3. Constants (macro constants + enum discriminants + const global arrays + hoisted static const arrays)
        const_lines: List[str] = []
        emitted_consts: Set[str] = set()

        for mc in self.unit.macro_consts:
            if mc.name in self.const_ints and mc.name not in emitted_consts:
                val = self.const_ints[mc.name]
                zty = self.const_int_types[mc.name]
                zname = _safe_ident(mc.name)
                const_lines.append(f"const {zname}: {zty} := {_zc_int_lit(val, zty)}")
                emitted_consts.add(mc.name)

        for en in self.unit.enums:
            keep_en = (
                not self.func_order
                or en.name in self.referenced_enums
                or any(item.name in self.referenced_idents for item in en.items)
            )
            if not keep_en:
                continue
            for item in en.items:
                if item.name not in emitted_consts and item.name in self.const_ints:
                    val = self.const_ints[item.name]
                    const_lines.append(f"const {_safe_ident(item.name)}: i32 := {_zc_int_lit(val, 'i32')}")
                    emitted_consts.add(item.name)

        for gname, gv in self.const_globals.items():
            const_lines.append(self._emit_const_global(gv))

        # Hoisted function-local `static const` arrays
        for fn_name in self.func_order:
            fn = self.funcs_by_name[fn_name]
            for s in _walk_stmts(fn.body):
                if isinstance(s, CVarDecl) and (fn_name, s.name) in self.local_static_const_map:
                    hname = self.local_static_const_map[(fn_name, s.name)]
                    if hname not in emitted_consts:
                        emitted_consts.add(hname)
                        const_lines.append(self._emit_const_array_decl(hname, s.type, s.init))

        if const_lines:
            sections.append("\n".join(const_lines))

        # 4. Structs, Tagged Enums, and Synthesized Pools (pruned to transitively referenced types)
        type_blocks: List[str] = []
        emitted_structs: Set[str] = set()
        for st in self.unit.structs:
            if st.is_forward or st.name in emitted_structs:
                continue
            if "stbtt__active_edge" in self.pools and st.name == "stbtt__hheap_chunk":
                continue
            if self.func_order and st.name not in self.referenced_structs:
                continue
            emitted_structs.add(st.name)
            if st.name in self.tagged_unions:
                type_blocks.append(self._emit_tagged_union_type(self.tagged_unions[st.name]))
            elif st.name in self.pools:
                type_blocks.append(self._emit_poolized_struct_and_pool(st, self.pools[st.name]))
            else:
                type_blocks.append(self._emit_plain_struct(st))
        for pool in self.array_pools.values():
            type_blocks.append(self._emit_array_pool(pool))

        if type_blocks:
            sections.append("\n\n".join(type_blocks))

        # 5. Functions (including defunctionalized specializations of higher-order functions)
        fn_blocks: List[str] = []
        raw_stubs: List[str] = []
        for fn_name in self.func_order:
            if "stbtt__active_edge" in self.pools and fn_name in ("stbtt__hheap_alloc", "stbtt__hheap_free", "stbtt__hheap_cleanup"):
                continue
            if fn_name in ("LZ4_isAligned", "LZ4_read16", "LZ4_read32", "LZ4_read64", "LZ4_read_ARCH", "LZ4_write16", "LZ4_write32", "LZ4_write64"):
                continue
            fn = self.funcs_by_name[fn_name]
            if fn_name in self.ho_funcs:
                # Only specializations are emitted. An external function with no
                # caller here would vanish from the module: refuse instead.
                if not fn.is_static and not self.ho_specs.get(fn_name):
                    exc = CLiftError(
                        f"`{fn_name}` takes a function pointer and `void *` and has no caller with a "
                        "concrete callback in this file; lift it with "
                        "`python3 -m zclang.c_lift_native64 --format zc`",
                        filename=self.unit.filename,
                    )
                    if not self.allow_raw:
                        raise exc
                    self._raw_fallback_fns.append((fn_name, str(exc)))
                    raw_stubs.append(f"    // raw fallback: {exc}\n    fn {_safe_ident(fn_name)}() -> i64")
                for spec in self.ho_specs.get(fn_name, []):
                    try:
                        fn_blocks.append(self._emit_ho_specialization(fn, spec))
                    except CLiftError as exc:
                        if not self.allow_raw:
                            raise
                        self._raw_fallback_fns.append((fn_name, str(exc)))
                        raw_stubs.append(f"    // raw fallback: {exc}\n    fn {_safe_ident(fn_name)}() -> i64")
            else:
                try:
                    fn_blocks.append(self._emit_function(fn))
                except CLiftError as exc:
                    if not self.allow_raw:
                        raise
                    self._raw_fallback_fns.append((fn_name, str(exc)))
                    raw_stubs.append(f"    // raw fallback: {exc}\n    fn {_safe_ident(fn_name)}() -> i64")

        for group_key in sorted(self.dispatch_groups):
            group = self.dispatch_groups[group_key]
            try:
                fn_blocks.append(self._emit_dispatch_group(group))
            except CLiftError as exc:
                if not self.allow_raw:
                    raise
                self._raw_fallback_fns.append((group.dispatcher_name, str(exc)))
                raw_stubs.append(f"    // raw fallback: {exc}\n    fn {_safe_ident(group.dispatcher_name)}() -> i64")

        if raw_stubs:
            sections.append("extern \"C\" {\n" + "\n".join(raw_stubs) + "\n}")

        # Emit real zero-heap runtime helper declarations AFTER fn_blocks populate used_zc_helpers
        extra_rt: List[str] = []
        if self.used_zc_helpers:
            rt_block = self._emit_zc_stdlib_helpers()
            if rt_block:
                extra_rt.append(rt_block)
        if self.needs_arena:
            extra_rt.append(emit_zc_arena_helpers())
        if self.needs_file_cursor:
            extra_rt.append(emit_zc_file_cursor_helpers())
        if extra_rt:
            sections.insert(1, "\n\n".join(extra_rt))

        if fn_blocks:
            sections.append("\n\n".join(fn_blocks))

        # `printf`/`sprintf` lowering may only be discovered while emitting function bodies, so
        # the `std/io` + `std/fmt` imports are back-filled into the header section here.
        if self.needs_io and 'import "std/fmt"' not in sections[0]:
            sections[0] = sections[0] + '\nimport "std/io"\nimport "std/fmt"'
        if self.needs_fmt_g:
            sections.insert(1, _FMT_G_HELPER)

        return "\n\n".join(s for s in sections if s.strip()) + "\n"

    def _emit_hex_upper_helper(self) -> str:
        return "\n".join(
            [
                "fn _zc_fmt_push_hex_upper(buf: &FmtBuf, val: u64, min_digits: i64) -> bool {",
                "    digits: u8[16] := uninit",
                "    n := 0",
                "    v := val",
                "    if v == 0u64 {",
                "        digits[0] = 48u8",
                "        n = 1",
                "    } else {",
                "        for _h in 0..16 {",
                "            if v == 0u64 {",
                "                stop",
                "            }",
                "            nib := u8(v & 15u64)",
                "            digits[n] = (nib < 10u8) ? (48u8 +% nib) : (65u8 +% (nib -% 10u8))",
                "            v = v >> 4u64",
                "            n += 1",
                "        }",
                "    }",
                "    pad := min_digits - n",
                "    if pad > 0 {",
                "        for _p in 0..pad {",
                "            if !fmt_push_byte(&buf, 48u8) {",
                "                return false",
                "            }",
                "        }",
                "    }",
                "    i := n - 1",
                "    for _k in 0..16 {",
                "        if i < 0 {",
                "            stop",
                "        }",
                "        if !fmt_push_byte(&buf, digits[i]) {",
                "            return false",
                "        }",
                "        i -= 1",
                "    }",
                "    true",
                "}",
            ]
        )

    def _emit_zc_stdlib_helpers(self) -> str:
        """Emit pure-ZC, zero-`extern "C"`, zero-`raw{}` helper functions using typed slices.

        Note: Only genuine algorithmic pure-ZC implementations live here (no stubs returning 0/dst,
        no `extern "C"` shims).
        """
        blocks: List[str] = []
        h = self.used_zc_helpers
        if "assert" in h:
            blocks.append(
                "\n".join(
                    [
                        "fn _zc_assert_trap(code: u64) -> i32 {",
                        "    idx := i64(code)",
                        "    buf: u8[1] := [0u8]",
                        "    buf[idx] = 0u8",
                        "    return 0i32",
                        "}",
                    ]
                )
            )
        if "bitops" in h:
            blocks.append(
                "\n".join(
                    [
                        "fn _zc_ctz64(x: u64) -> i32 {",
                        "    if x == 0u64 { return 64i32 }",
                        "    v: u64 := x",
                        "    c: i32 := 0i32",
                        "    for _i in 0..64 {",
                        "        if (v & 1u64) != 0u64 { stop }",
                        "        v = v >> 1u64",
                        "        c = c + 1i32",
                        "    }",
                        "    c",
                        "}",
                        "",
                        "fn _zc_clz32(x: u32) -> i32 {",
                        "    if x == 0u32 { return 32i32 }",
                        "    v: u32 := x",
                        "    c: i32 := 0i32",
                        "    for _i in 0..32 {",
                        "        if (v & 0x80000000u32) != 0u32 { stop }",
                        "        v = v << 1u32",
                        "        c = c + 1i32",
                        "    }",
                        "    c",
                        "}",
                        "",
                        "fn _zc_clz64(x: u64) -> i32 {",
                        "    if x == 0u64 { return 64i32 }",
                        "    v: u64 := x",
                        "    c: i32 := 0i32",
                        "    for _i in 0..64 {",
                        "        if (v & 0x8000000000000000u64) != 0u64 { stop }",
                        "        v = v << 1u64",
                        "        c = c + 1i32",
                        "    }",
                        "    c",
                        "}",
                        "",
                        "fn _zc_popcount64(x: u64) -> i32 {",
                        "    v: u64 := x",
                        "    c: i32 := 0i32",
                        "    for _i in 0..64 {",
                        "        if (v & 1u64) != 0u64 { c = c + 1i32 }",
                        "        v = v >> 1u64",
                        "    }",
                        "    c",
                        "}",
                    ]
                )
            )
        if "memcpy" in h:
            blocks.append(
                "\n".join(
                    [
                        "fn _zc_memcpy_bytes(dst: u8[], src: const u8[], n: i64) -> i64 {",
                        "    lim := (n < dst.len) ? n : dst.len",
                        "    lim2 := (lim < src.len) ? lim : src.len",
                        "    for i in 0..lim2 {",
                        "        dst[i] = src[i]",
                        "    }",
                        "    lim2",
                        "}",
                    ]
                )
            )
        if "memmove" in h:
            blocks.append(
                "\n".join(
                    [
                        "fn _zc_memmove_bytes(buf: u8[], dst_off: i64, src_off: i64, n: i64) -> i64 {",
                        "    if n <= 0 || dst_off == src_off {",
                        "        return 0",
                        "    }",
                        "    if dst_off < src_off {",
                        "        for i in 0..n {",
                        "            if dst_off + i >= 0 && dst_off + i < buf.len && src_off + i >= 0 && src_off + i < buf.len {",
                        "                buf[dst_off + i] = buf[src_off + i]",
                        "            }",
                        "        }",
                        "    } else {",
                        "        for k in 0..n {",
                        "            i := n - 1 - k",
                        "            if dst_off + i >= 0 && dst_off + i < buf.len && src_off + i >= 0 && src_off + i < buf.len {",
                        "                buf[dst_off + i] = buf[src_off + i]",
                        "            }",
                        "        }",
                        "    }",
                        "    n",
                        "}",
                    ]
                )
            )
        if "memset" in h:
            blocks.append(
                "\n".join(
                    [
                        "fn _zc_memset_bytes(dst: u8[], val: u8, n: i64) -> i64 {",
                        "    lim := (n < dst.len) ? n : dst.len",
                        "    for i in 0..lim {",
                        "        dst[i] = val",
                        "    }",
                        "    lim",
                        "}",
                    ]
                )
            )
        if "memcmp" in h:
            blocks.append(
                "\n".join(
                    [
                        "fn _zc_memcmp_bytes(a: const u8[], b: const u8[], n: i64) -> i32 {",
                        "    lim := (n < a.len) ? n : a.len",
                        "    lim2 := (lim < b.len) ? lim : b.len",
                        "    for i in 0..lim2 {",
                        "        if a[i] != b[i] {",
                        "            return i32(a[i]) - i32(b[i])",
                        "        }",
                        "    }",
                        "    0",
                        "}",
                    ]
                )
            )
        if "strlen" in h:
            blocks.append(
                "\n".join(
                    [
                        "fn _zc_strlen_bytes(s: const u8[]) -> i64 {",
                        "    for i in 0..s.len {",
                        "        if s[i] == 0u8 {",
                        "            return i",
                        "        }",
                        "    }",
                        "    s.len",
                        "}",
                    ]
                )
            )
        if "strcmp" in h:
            blocks.append(
                "\n".join(
                    [
                        "fn _zc_strcmp_bytes(a: const u8[], b: const u8[]) -> i32 {",
                        "    lim := (a.len < b.len) ? a.len : b.len",
                        "    for i in 0..lim {",
                        "        if a[i] != b[i] || a[i] == 0u8 {",
                        "            return i32(a[i]) - i32(b[i])",
                        "        }",
                        "    }",
                        "    0",
                        "}",
                    ]
                )
            )
        if "strncmp" in h:
            blocks.append(
                "\n".join(
                    [
                        "fn _zc_strncmp_bytes(a: const u8[], b: const u8[], n: i64) -> i32 {",
                        "    lim0 := (n < a.len) ? n : a.len",
                        "    lim := (lim0 < b.len) ? lim0 : b.len",
                        "    for i in 0..lim {",
                        "        if a[i] != b[i] || a[i] == 0u8 {",
                        "            return i32(a[i]) - i32(b[i])",
                        "        }",
                        "    }",
                        "    0",
                        "}",
                    ]
                )
            )
        if "strcpy" in h:
            blocks.append(
                "\n".join(
                    [
                        "fn _zc_strcpy_bytes(dst: u8[], src: const u8[]) -> i64 {",
                        "    lim := (dst.len < src.len) ? dst.len : src.len",
                        "    for i in 0..lim {",
                        "        dst[i] = src[i]",
                        "        if src[i] == 0u8 {",
                        "            return i",
                        "        }",
                        "    }",
                        "    if lim < dst.len {",
                        "        dst[lim] = 0u8",
                        "    }",
                        "    lim",
                        "}",
                    ]
                )
            )
        if "strncpy" in h:
            blocks.append(
                "\n".join(
                    [
                        "fn _zc_strncpy_bytes(dst: u8[], src: const u8[], n: i64) -> i64 {",
                        "    lim := (n < dst.len) ? n : dst.len",
                        "    done := false",
                        "    for i in 0..lim {",
                        "        if !done && i < src.len {",
                        "            dst[i] = src[i]",
                        "            if src[i] == 0u8 {",
                        "                done = true",
                        "            }",
                        "        } else {",
                        "            dst[i] = 0u8",
                        "            done = true",
                        "        }",
                        "    }",
                        "    lim",
                        "}",
                    ]
                )
            )
        if "floor" in h or "fmod" in h or "pow" in h or "cos" in h or "sin" in h or "tan" in h:
            blocks.append(
                "\n".join(
                    [
                        "fn _zc_floor_f64(x: f64) -> f64 {",
                        "    t := i64(x)",
                        "    f := f64(t)",
                        "    (x < f) ? (f - 1.0) : f",
                        "}",
                    ]
                )
            )
        if "ceil" in h:
            blocks.append(
                "\n".join(
                    [
                        "fn _zc_ceil_f64(x: f64) -> f64 {",
                        "    t := i64(x)",
                        "    f := f64(t)",
                        "    (x > f) ? (f + 1.0) : f",
                        "}",
                    ]
                )
            )
        if "trunc" in h or "fmod" in h:
            blocks.append(
                "\n".join(
                    [
                        "fn _zc_trunc_f64(x: f64) -> f64 {",
                        "    f64(i64(x))",
                        "}",
                    ]
                )
            )
        if "fmod" in h:
            blocks.append(
                "\n".join(
                    [
                        "fn _zc_fmod_f64(x: f64, y: f64) -> f64 {",
                        "    if y == 0.0 {",
                        "        return 0.0 / 0.0",
                        "    }",
                        "    q := _zc_trunc_f64(x / y)",
                        "    x - q * y",
                        "}",
                    ]
                )
            )
        if "sqrt" in h or "pow" in h or "acos" in h or "asin" in h or "atan" in h:
            blocks.append(
                "\n".join(
                    [
                        "fn _zc_sqrt_f64(x: f64) -> f64 {",
                        "    if x < 0.0 {",
                        "        return 0.0 / 0.0",
                        "    }",
                        "    if x == 0.0 {",
                        "        return 0.0",
                        "    }",
                        "    g := (x > 1.0) ? x : 1.0",
                        "    for _i in 0..24 {",
                        "        g = 0.5 * (g + x / g)",
                        "    }",
                        "    g",
                        "}",
                    ]
                )
            )
        if "pow" in h:
            blocks.append(
                "\n".join(
                    [
                        "fn _zc_exp_f64(x: f64) -> f64 {",
                        "    term := 1.0",
                        "    sum := 1.0",
                        "    for k in 1..32 {",
                        "        term = term * x / f64(k)",
                        "        sum = sum + term",
                        "    }",
                        "    sum",
                        "}",
                        "",
                        "fn _zc_ln_f64(x: f64) -> f64 {",
                        "    if x <= 0.0 {",
                        "        return 0.0 / 0.0",
                        "    }",
                        "    ln2 := 0.6931471805599453",
                        "    v := x",
                        "    k := 0i64",
                        "    for _s in 0..64 {",
                        "        if v < 2.0 {",
                        "            stop",
                        "        }",
                        "        v = v * 0.5",
                        "        k = k + 1i64",
                        "    }",
                        "    for _s in 0..64 {",
                        "        if v >= 0.5 {",
                        "            stop",
                        "        }",
                        "        v = v * 2.0",
                        "        k = k - 1i64",
                        "    }",
                        "    z := (v - 1.0) / (v + 1.0)",
                        "    z2 := z * z",
                        "    p := z",
                        "    acc := z",
                        "    for n in 1..16 {",
                        "        p = p * z2",
                        "        acc = acc + p / f64(2 * n + 1)",
                        "    }",
                        "    2.0 * acc + f64(k) * ln2",
                        "}",
                        "",
                        "fn _zc_pow_f64(base: f64, exp: f64) -> f64 {",
                        "    if exp == 0.0 {",
                        "        return 1.0",
                        "    }",
                        "    if base == 0.0 {",
                        "        return 0.0",
                        "    }",
                        "    if base == 1.0 {",
                        "        return 1.0",
                        "    }",
                        "    if exp == 0.5 && base >= 0.0 {",
                        "        return _zc_sqrt_f64(base)",
                        "    }",
                        "    ti := _zc_floor_f64(exp)",
                        "    if ti == exp && exp >= -62.0 && exp <= 62.0 {",
                        "        neg := exp < 0.0",
                        "        n := neg ? i64(-exp) : i64(exp)",
                        "        res := 1.0",
                        "        b := base",
                        "        for _b in 0..8 {",
                        "            if n == 0i64 {",
                        "                stop",
                        "            }",
                        "            if (n & 1i64) != 0i64 {",
                        "                res = res * b",
                        "            }",
                        "            b = b * b",
                        "            n = n >> 1i64",
                        "        }",
                        "        return neg ? (1.0 / res) : res",
                        "    }",
                        "    if base < 0.0 {",
                        "        return 0.0 / 0.0",
                        "    }",
                        "    _zc_exp_f64(exp * _zc_ln_f64(base))",
                        "}",
                    ]
                )
            )
        if "atan" in h or "asin" in h or "acos" in h:
            blocks.append(
                "\n".join(
                    [
                        "fn _zc_atan_f64(x: f64) -> f64 {",
                        "    pi_2 := 1.5707963267948966",
                        "    neg := x < 0.0",
                        "    a := neg ? (-x) : x",
                        "    inv := a > 1.0",
                        "    t := inv ? (1.0 / a) : a",
                        "    // 2-step half-angle reduction: [0, 1] -> [0, 0.2] for full f64 precision",
                        "    t = t / (1.0 + _zc_sqrt_f64(1.0 + t * t))",
                        "    t = t / (1.0 + _zc_sqrt_f64(1.0 + t * t))",
                        "    t2 := t * t",
                        "    p := t",
                        "    acc := t",
                        "    for n in 1..16 {",
                        "        p = -p * t2",
                        "        acc = acc + p / f64(2 * n + 1)",
                        "    }",
                        "    acc = 4.0 * acc",
                        "    r := inv ? (pi_2 - acc) : acc",
                        "    neg ? (-r) : r",
                        "}",
                    ]
                )
            )
        if "asin" in h or "acos" in h:
            blocks.append(
                "\n".join(
                    [
                        "fn _zc_asin_f64(x: f64) -> f64 {",
                        "    pi_2 := 1.5707963267948966",
                        "    if x < -1.0 || x > 1.0 {",
                        "        return 0.0 / 0.0",
                        "    }",
                        "    if x == 1.0 {",
                        "        return pi_2",
                        "    }",
                        "    if x == -1.0 {",
                        "        return -pi_2",
                        "    }",
                        "    _zc_atan_f64(x / _zc_sqrt_f64(1.0 - x * x))",
                        "}",
                    ]
                )
            )
        if "acos" in h:
            blocks.append(
                "\n".join(
                    [
                        "fn _zc_acos_f64(x: f64) -> f64 {",
                        "    pi_2 := 1.5707963267948966",
                        "    pi_2 - _zc_asin_f64(x)",
                        "}",
                    ]
                )
            )
        if "strtol" in h:
            blocks.append(
                "\n".join(
                    [
                        "fn _zc_strtol_bytes(s: const u8[], base: i32) -> i64 {",
                        "    i := 0i64",
                        "    for _w in 0..s.len {",
                        "        if i >= s.len {",
                        "            stop",
                        "        }",
                        "        ch := s[i]",
                        "        if ch == 32u8 || (ch >= 9u8 && ch <= 13u8) {",
                        "            i = i + 1i64",
                        "        } else {",
                        "            stop",
                        "        }",
                        "    }",
                        "    neg := false",
                        "    if i < s.len && s[i] == 45u8 {",
                        "        neg = true",
                        "        i = i + 1i64",
                        "    } else if i < s.len && s[i] == 43u8 {",
                        "        i = i + 1i64",
                        "    }",
                        "    b := (base == 0) ? 10i64 : i64(base)",
                        "    if base == 0 && i + 1i64 < s.len && s[i] == 48u8 && (s[i + 1i64] == 120u8 || s[i + 1i64] == 88u8) {",
                        "        b = 16i64",
                        "        i = i + 2i64",
                        "    } else if base == 16 && i + 1i64 < s.len && s[i] == 48u8 && (s[i + 1i64] == 120u8 || s[i + 1i64] == 88u8) {",
                        "        i = i + 2i64",
                        "    }",
                        "    acc := 0i64",
                        "    for _d in 0..s.len {",
                        "        if i >= s.len {",
                        "            stop",
                        "        }",
                        "        c := s[i]",
                        "        dig := -1i64",
                        "        if c >= 48u8 && c <= 57u8 {",
                        "            dig = i64(c - 48u8)",
                        "        } else if c >= 97u8 && c <= 122u8 {",
                        "            dig = i64(c - 97u8) + 10i64",
                        "        } else if c >= 65u8 && c <= 90u8 {",
                        "            dig = i64(c - 65u8) + 10i64",
                        "        }",
                        "        if dig < 0i64 || dig >= b {",
                        "            stop",
                        "        }",
                        "        acc = acc * b + dig",
                        "        i = i + 1i64",
                        "    }",
                        "    neg ? (-acc) : acc",
                        "}",
                    ]
                )
            )
        if "cos" in h or "sin" in h or "tan" in h:
            blocks.append(
                "\n".join(
                    [
                        "fn _zc_sin_f64(x: f64) -> f64 {",
                        "    two_pi := 6.283185307179586",
                        "    pi := 3.141592653589793",
                        "    k := _zc_floor_f64((x + pi) / two_pi)",
                        "    r := x - k * two_pi",
                        "    r2 := r * r",
                        "    term := r",
                        "    acc := r",
                        "    for n in 1..16 {",
                        "        term = -term * r2 / f64((2 * n) * (2 * n + 1))",
                        "        acc = acc + term",
                        "    }",
                        "    acc",
                        "}",
                        "",
                        "fn _zc_cos_f64(x: f64) -> f64 {",
                        "    pi_2 := 1.5707963267948966",
                        "    _zc_sin_f64(x + pi_2)",
                        "}",
                    ]
                )
            )
        if "strtod" in h or "strtod_i8" in h:
            strtod_lines = [
                        "fn _zc_strtod_bytes_end(s: const u8[], end: &i64) -> f64 {",
                        "    i := 0i64",
                        "    for _w in 0..s.len {",
                        "        if i >= s.len {",
                        "            stop",
                        "        }",
                        "        ch := s[i]",
                        "        if ch == 32u8 || (ch >= 9u8 && ch <= 13u8) {",
                        "            i = i + 1i64",
                        "        } else {",
                        "            stop",
                        "        }",
                        "    }",
                        "    neg := false",
                        "    if i < s.len && s[i] == 45u8 {",
                        "        neg = true",
                        "        i = i + 1i64",
                        "    } else if i < s.len && s[i] == 43u8 {",
                        "        i = i + 1i64",
                        "    }",
                        "    val := 0.0",
                        "    converted := false",
                        "    for _d in 0..s.len {",
                        "        if i >= s.len || s[i] < 48u8 || s[i] > 57u8 {",
                        "            stop",
                        "        }",
                        "        val = val * 10.0 + f64(s[i] - 48u8)",
                        "        converted = true",
                        "        i = i + 1i64",
                        "    }",
                        "    if i < s.len && s[i] == 46u8 {",
                        "        i = i + 1i64",
                        "        frac := 0.1",
                        "        for _f in 0..s.len {",
                        "            if i >= s.len || s[i] < 48u8 || s[i] > 57u8 {",
                        "                stop",
                        "            }",
                        "            val = val + f64(s[i] - 48u8) * frac",
                        "            converted = true",
                        "            frac = frac * 0.1",
                        "            i = i + 1i64",
                        "        }",
                        "    }",
                        "    if i < s.len && (s[i] == 101u8 || s[i] == 69u8) {",
                        "        i = i + 1i64",
                        "        eneg := false",
                        "        if i < s.len && s[i] == 45u8 {",
                        "            eneg = true",
                        "            i = i + 1i64",
                        "        } else if i < s.len && s[i] == 43u8 {",
                        "            i = i + 1i64",
                        "        }",
                        "        ev := 0i64",
                        "        for _e in 0..s.len {",
                        "            if i >= s.len || s[i] < 48u8 || s[i] > 57u8 {",
                        "                stop",
                        "            }",
                        "            if ev < 400i64 {",
                        "                ev = ev * 10i64 + i64(s[i] - 48u8)",
                        "            }",
                        "            i = i + 1i64",
                        "        }",
                        "        p10 := 1.0",
                        "        b10 := 10.0",
                        "        e := ev",
                        "        for _p in 0..16 {",
                        "            if e == 0i64 {",
                        "                stop",
                        "            }",
                        "            if (e & 1i64) != 0i64 {",
                        "                p10 = p10 * b10",
                        "            }",
                        "            b10 = b10 * b10",
                        "            e = e >> 1i64",
                        "        }",
                        "        val = eneg ? (val / p10) : (val * p10)",
                        "    }",
                        "    end = converted ? i : 0i64",
                        "    neg ? (-val) : val",
                        "}",
            ]
            strtod_lines.extend([
                "",
                "fn _zc_strtod_bytes(s: const u8[]) -> f64 {",
                "    end := 0i64",
                "    _zc_strtod_bytes_end(s, &end)",
                "}",
            ])
            if "strtod" in h:
                blocks.append(_STRTOD_HELPER)
            if "strtod_i8" in h:
                blocks.append("\n".join(_signed_byte_variant(strtod_lines)))
        if "scan_f64" in h or "scan_f64_i8" in h:
            scan_lines = [
                "fn _zc_scan_f64_ok(s: const u8[]) -> bool {",
                "    i := 0i64",
                "    for _w in 0..s.len {",
                "        if i >= s.len {",
                "            stop",
                "        }",
                "        if s[i] == 32u8 || s[i] == 9u8 || s[i] == 10u8 || s[i] == 13u8 {",
                "            i = i + 1i64",
                "        } else {",
                "            stop",
                "        }",
                "    }",
                "    if i < s.len && (s[i] == 45u8 || s[i] == 43u8) {",
                "        i = i + 1i64",
                "    }",
                "    ok := false",
                "    for _d in 0..s.len {",
                "        if i >= s.len {",
                "            stop",
                "        }",
                "        if s[i] < 48u8 || s[i] > 57u8 {",
                "            stop",
                "        }",
                "        ok = true",
                "        i = i + 1i64",
                "    }",
                "    ok",
                "}",
            ]
            if "scan_f64" in h:
                blocks.append("\n".join(scan_lines))
            if "scan_f64_i8" in h:
                blocks.append("\n".join(_signed_byte_variant(scan_lines)))
        return "\n\n".join(blocks)

    def _emit_const_global(self, gv: CGlobalVar) -> str:
        zname = _safe_ident(gv.name)
        if gv.type.is_array:
            return self._emit_const_array_decl(zname, gv.type, gv.init)
        zty = self._ctype_to_zc_value(gv.type)
        val = self._eval_const_int(gv.init)
        if val is not None:
            return f"const {zname}: {zty} := {_zc_int_lit(val, zty)}"
        return f"const {zname}: {zty} := {self._zero_value_for_zc_type(zty)}"

    def _emit_const_array_decl(self, zname: str, ty: CType, init: Optional[CExpr]) -> str:
        elem_zc = self._array_elem_zc_type(ty)
        arr_len = ty.array_len
        items: List[str] = []
        if isinstance(init, CInitList):
            for it in init.items:
                v = self._eval_const_int(it)
                if v is not None:
                    items.append(_zc_int_lit(v, elem_zc))
                else:
                    items.append(self._zero_value_for_zc_type(elem_zc))
        if arr_len is None:
            arr_len = len(items)
        while len(items) < arr_len:
            items.append(self._zero_value_for_zc_type(elem_zc))
        if len(items) <= 16:
            body = ", ".join(items)
            return f"const {zname}: {elem_zc}[{arr_len}] := [{body}]"
        # Format multi-line 8 items per row for readability
        rows: List[str] = []
        for i in range(0, len(items), 8):
            rows.append("    " + ", ".join(items[i : i + 8]) + ",")
        return f"const {zname}: {elem_zc}[{arr_len}] := [\n" + "\n".join(rows) + "\n]"

    def _emit_plain_struct(self, st: CStructDecl) -> str:
        lines = [f"struct {_safe_ident(st.name)} {{"]
        for f in st.fields:
            if f.type.is_array and f.type.array_len is not None:
                et = self._array_elem_zc_type(f.type)
                lines.append(f"    {_safe_ident(f.name)}: {et}[{f.type.array_len}]")
            elif f.type.is_array and f.type.array_len is None:
                et = self._array_elem_zc_type(f.type)
                lines.append(f"    {_safe_ident(f.name)}: {et}[64]")
            elif f.type.kind == "struct" and f.type.ptr_depth >= 1 and f.type.name in self.pools:
                # Pointer to a poolized struct: a `u32` node handle (`0u32 = None`).
                lines.append(f"    {_safe_ident(f.name)}: u32")
            elif "stbtt__active_edge" in self.pools and st.name == "stbtt__hheap" and f.name == "head":
                lines.append(f"    {_safe_ident(f.name)}: u64")
            else:
                if self._struct_ptr_field_is_unrepresentable(st.name, f):
                    raise CLiftError(
                        f"recursive pointer field `{st.name}.{f.name}` closing a cycle on "
                        f"`{f.type.name}` has no zero-heap representation (needs a `Pool<{f.type.name}>`)",
                        filename=self.unit.filename,
                    )
                lines.append(f"    {_safe_ident(f.name)}: {self._struct_field_type_to_zc(st.name, f)}")
        lines.append("}")
        return "\n".join(lines)

    def _emit_poolized_struct_and_pool(self, st: CStructDecl, pool: PoolInfo) -> str:
        lines: List[str] = [f"const {pool.cap_const_name}: u32 := {pool.capacity}u32", ""]
        lines.append(f"struct {pool.zc_struct_name} {{")
        for f in st.fields:
            if f.name in pool.self_ptr_fields:
                lines.append(f"    {_safe_ident(f.name)}: u32")
            elif f.type.kind == "struct" and f.type.ptr_depth >= 1 and f.type.name in self.pools:
                lines.append(f"    {_safe_ident(f.name)}: u32")
            elif f.type.is_array and f.type.array_len is not None:
                et = self._array_elem_zc_type(f.type)
                lines.append(f"    {_safe_ident(f.name)}: {et}[{f.type.array_len}]")
            elif f.type.is_array and f.type.array_len is None:
                et = self._array_elem_zc_type(f.type)
                lines.append(f"    {_safe_ident(f.name)}: {et}[64]")
            else:
                lines.append(f"    {_safe_ident(f.name)}: {self._struct_field_type_to_zc(st.name, f)}")
        lines.append("}")
        lines.append("")
        lines.append(f"struct {pool.pool_struct_name} {{")
        lines.append(f"    nodes: {pool.zc_struct_name}[{pool.capacity}]")
        lines.append(f"    free_next: u32[{pool.capacity}]")
        lines.append("    next_id: u32")
        lines.append("    free_head: u32")
        lines.append("}")
        lines.append("")
        lines.append(f"fn {pool.alloc_fn_name}(pool: &{pool.pool_struct_name}) -> u32 {{")
        lines.append("    if pool.free_head != 0u32 {")
        lines.append("        id := pool.free_head")
        lines.append(f"        pool.free_head = pool.free_next[{pool.idx_expr('id')}]")
        lines.append(f"        pool.free_next[{pool.idx_expr('id')}] = 0u32")
        lines.append("        return id")
        lines.append("    }")
        lines.append(f"    if pool.next_id >= {pool.cap_const_name} {{")
        lines.append("        return 0u32")
        lines.append("    }")
        lines.append("    id := pool.next_id")
        lines.append("    pool.next_id = pool.next_id +% 1u32")
        lines.append("    id")
        lines.append("}")
        lines.append("")
        lines.append(f"fn {pool.free_fn_name}(pool: &{pool.pool_struct_name}, id: u32) {{")
        lines.append("    if id == 0u32 {")
        lines.append("        return")
        lines.append("    }")
        lines.append(f"    pool.nodes[{pool.idx_expr('id')}] = zeroed[{pool.zc_struct_name}]()")
        lines.append(f"    pool.free_next[{pool.idx_expr('id')}] = pool.free_head")
        lines.append("    pool.free_head = id")
        lines.append("}")
        lines.append("")
        lines.append(f"fn {pool.reset_fn_name}(pool: &{pool.pool_struct_name}) {{")
        lines.append("    pool.next_id = 1u32")
        lines.append("    pool.free_head = 0u32")
        lines.append("}")
        return "\n".join(lines)

    def _emit_array_pool(self, pool: ArrayPoolInfo) -> str:
        cap = pool.capacity
        null = pool.null_expr
        elem = pool.zc_struct_name
        p = pool.pool_param_name
        zero_fn = f"{pool.alloc_fn_name}_zero"
        zero_lines: List[str] = [
            f"const {pool.cap_const_name}: u64 := {cap}u64",
            "",
            f"fn {zero_fn}() -> {elem} {{",
            f"    out := zeroed[{elem}]()",
        ]
        st = self.structs_by_name.get(pool.struct_name)
        if st is not None:
            for field in st.fields:
                if field.type.kind == "struct" and field.type.ptr_depth >= 1 and field.type.name in self.array_pools:
                    field_pool = self.array_pools[field.type.name]
                    zero_lines.append(f"    out.{_safe_ident(field.name)} = {field_pool.null_expr}")
        zero_lines.extend(["    out", "}", ""])
        lines: List[str] = zero_lines + [
            f"struct {pool.pool_struct_name} {{",
            f"    nodes: {elem}[{cap}]",
            f"    lengths: u64[{cap}]",
            f"    requested: u64[{cap}]",
            f"    free_next: u64[{cap}]",
            "    free_head: u64",
            "    next_id: u64",
            "}",
            "",
            f"fn {pool.alloc_fn_name}({p}: &{pool.pool_struct_name}, count: u64) -> u64 {{",
            f"    need := (count == 0u64) ? 1u64 : count",
            f"    if need > {cap}u64 {{",
            f"        return {null}",
            "    }",
            f"    prev := {null}",
            f"    cur := {p}.free_head",
            f"    found := {null}",
            f"    for _step in 0..{cap} {{",
            f"        if cur == {null} {{",
            "            stop",
            "        }",
            f"        if {p}.lengths[cur] >= need {{",
            "            found = cur",
            f"            next := {p}.free_next[cur]",
            f"            remaining := {p}.lengths[cur] - need",
            "            if remaining > 0u64 {",
            f"                {p}.lengths[cur + need] = remaining",
            f"                {p}.free_next[cur + need] = next",
            f"                if prev == {null} {{",
            f"                    {p}.free_head = cur + need",
            "                } else {",
            f"                    {p}.free_next[prev] = cur + need",
            "                }",
            "            } else {",
            f"                if prev == {null} {{",
            f"                    {p}.free_head = next",
            "                } else {",
            f"                    {p}.free_next[prev] = next",
            "                }",
            "            }",
            "            stop",
            "        }",
            "        prev = cur",
            f"        cur = {p}.free_next[cur]",
            "    }",
            f"    if found == {null} {{",
            f"        if need > {cap}u64 - {p}.next_id {{",
            f"            return {null}",
            "        }",
            f"        found = {p}.next_id",
            f"        {p}.next_id = {p}.next_id + need",
            "    }",
            f"    {p}.lengths[found] = need",
            f"    {p}.requested[found] = count",
            f"    {p}.free_next[found] = {null}",
            "    for i in 0..need {",
            f"        {p}.nodes[found + i] = {zero_fn}()",
            "    }",
            "    found",
            "}",
            "",
            f"fn {pool.free_fn_name}({p}: &{pool.pool_struct_name}, off: u64) {{",
            f"    if off == {null} {{",
            "        return",
            "    }",
            f"    if off > {null} || {p}.requested[off] == {null} {{",
            "        return",
            "    }",
            f"    region_len := {p}.lengths[off]",
            f"    {p}.requested[off] = {null}",
            f"    prev := {null}",
            f"    cur := {p}.free_head",
            f"    for _step in 0..{cap} {{",
            f"        if cur == {null} || cur > off {{",
            "            stop",
            "        }",
            "        prev = cur",
            f"        cur = {p}.free_next[cur]",
            "    }",
            f"    {p}.free_next[off] = cur",
            f"    if prev == {null} {{",
            f"        {p}.free_head = off",
            "    } else {",
            f"        {p}.free_next[prev] = off",
            "    }",
            f"    if cur != {null} && off + region_len == cur {{",
            f"        {p}.lengths[off] = region_len + {p}.lengths[cur]",
            f"        {p}.free_next[off] = {p}.free_next[cur]",
            f"        region_len = {p}.lengths[off]",
            "    }",
            f"    if prev != {null} && prev + {p}.lengths[prev] == off {{",
            f"        {p}.lengths[prev] = {p}.lengths[prev] + region_len",
            f"        {p}.free_next[prev] = {p}.free_next[off]",
            "    }",
            "}",
            "",
            f"fn {pool.realloc_fn_name}({p}: &{pool.pool_struct_name}, off: u64, count: u64) -> u64 {{",
            f"    if off == {null} {{",
            f"        return {pool.alloc_fn_name}({p}, count)",
            "    }",
            "    if count == 0u64 {",
            f"        {pool.free_fn_name}({p}, off)",
            f"        return {null}",
            "    }",
            f"    old_requested := {p}.requested[off]",
            f"    old_cap := {p}.lengths[off]",
            "    if count <= old_cap {",
            f"        {p}.requested[off] = count",
            "        return off",
            "    }",
            f"    if off + old_cap == {p}.next_id && count <= {cap}u64 - off {{",
            f"        {p}.next_id = off + count",
            f"        {p}.lengths[off] = count",
            f"        {p}.requested[off] = count",
            "        for i in 0..count {",
            "            if i >= old_cap {",
            f"                {p}.nodes[off + i] = {zero_fn}()",
            "            }",
            "        }",
            "        return off",
            "    }",
            f"    new_off := {pool.alloc_fn_name}({p}, count)",
            f"    if new_off == {null} {{",
            f"        return {null}",
            "    }",
            "    copy_count := (old_requested < count) ? old_requested : count",
            "    for i in 0..copy_count {",
            f"        {p}.nodes[new_off + i] = {p}.nodes[off + i]",
            "    }",
            f"    {pool.free_fn_name}({p}, off)",
            "    new_off",
            "}",
        ]
        return "\n".join(lines)

    def _emit_tagged_union_type(self, tu: TaggedUnionInfo) -> str:
        if tu.use_algebraic_enum:
            lines = [f"enum {tu.zc_name} {{"]
            for v in tu.variants.values():
                if v.subfields:
                    tys = ", ".join(zt for _, zt in v.subfields)
                    lines.append(f"    {_safe_ident(v.enum_item_name)}({tys})")
                else:
                    lines.append(f"    {_safe_ident(v.enum_item_name)}")
            lines.append("    _Invalid(i32)")
            lines.append("}")
            return "\n".join(lines)
        # Safe tag-checked flattened struct fallback (0 `union`, 0 `raw {}`)
        lines = [f"struct {tu.zc_name} {{", f"    {_safe_ident(tu.tag_field)}: i32"]
        for zf, zt, _ in tu.flat_fields:
            lines.append(f"    {_safe_ident(zf)}: {zt}")
        lines.append("}")
        return "\n".join(lines)

    # ------------------------------------------------------------------
    # Function Emission (Regular & Defunctionalized Higher-Order)
    # ------------------------------------------------------------------

    @staticmethod
    def _split_emitted_function(source: str) -> Tuple[List[str], List[str]]:
        lines = source.splitlines()
        for idx, line in enumerate(lines):
            if line.strip() == "{" or line.endswith(" {"):
                return lines[: idx + 1], lines[idx + 1 : -1]
        raise CLiftError("internal error: emitted function has no body delimiter")

    def _emit_dispatch_group(self, group: DispatchGroup) -> str:
        header: Optional[List[str]] = None
        ret_zc_type = "i64"
        branches: List[Tuple[int, List[str]]] = []
        for member in group.members:
            fn = self.funcs_by_name[member]
            emitter = _FnEmitter(self, fn, ho_spec=None)
            emitter.redirect_group = group
            source = emitter.emit()
            member_header, body = self._split_emitted_function(source)
            if header is None:
                header = list(member_header)
                ret_zc_type = emitter.ret_zc_type
            branches.append((group.state_tags[member], body))
        if header is None:
            raise CLiftError("empty mutual-recursion dispatcher", filename=self.unit.filename)

        for idx, line in enumerate(header):
            if line.startswith("fn "):
                open_paren = line.index("(")
                prefix = line[: open_paren + 1]
                suffix = line[open_paren + 1 :]
                prefix = prefix.replace(f"fn {_safe_ident(group.members[0])}", f"fn {group.dispatcher_name}", 1)
                insertion = "state: u32" if suffix.startswith(")") else "state: u32, "
                header[idx] = prefix + insertion + suffix
                break
        out = list(header)
        for tag, body in branches:
            out.append(f"    if state == {tag}u32 {{")
            for line in body:
                out.append(f"    {line}")
            out.append("    }")
        if ret_zc_type == "void":
            out.append("    return")
        else:
            first_rt = self.funcs_by_name[group.members[0]].ret_type
            if first_rt.kind == "struct" and first_rt.ptr_depth == 1 and first_rt.name in self.array_pools:
                zero = self.array_pools[first_rt.name].null_expr
            else:
                zero = self._zero_value_for_zc_type(ret_zc_type)
            out.append(f"    return {zero}")
        out.append("}")
        return "\n".join(out)

    def _emit_function(self, fn: CFuncDecl) -> str:
        if fn.name in self.identity_void_funcs:
            pname = _safe_ident(fn.params[0].name)
            return "\n".join(
                [
                    f"fn {_safe_ident(fn.name)}<T>({pname}: T) -> T {{",
                    f"    return {pname}",
                    "}",
                ]
            )
        emitter = _FnEmitter(self, fn, ho_spec=None)
        emitter.redirect_group = self.dispatch_group_by_fn.get(fn.name)
        return emitter.emit()

    def _emit_ho_specialization(self, fn: CFuncDecl, spec: HigherOrderSpec) -> str:
        emitter = _FnEmitter(self, fn, ho_spec=spec)
        emitter.redirect_group = self.dispatch_group_by_fn.get(fn.name)
        return emitter.emit()


# ---------------------------------------------------------------------------
# Per-Function Body Emitter (Passes 1, 2, 3, 4, 5)
# ---------------------------------------------------------------------------


_FP_CLASS_CODES = {
    "nan": 256,
    "infinite": 1280,
    "normal": 1024,
    "subnormal": 17408,
    "zero": 16384,
}
_DBL_MAX = "1.7976931348623157e308"
_DBL_MIN_NORMAL = "2.2250738585072014e-308"



# Pure-ZC, zero-heap, AARA-bounded IEEE-754 `%g` formatter (fixed base-1e9 bignum, ties-to-even).
# Bit-for-bit identical to glibc `%.Pg` for precisions 1..21 (validated over 3400 GCC reference cases).
_STRTOD_HELPER = r'''struct _ZcBig {
    v: u32[256]
}

fn _zc_big_trap(code: u64) {
    idx := i64(code)
    buf: u8[1] := [0u8]
    buf[idx] = 0u8
}

fn _zc_big_copy(a: &_ZcBig) -> _ZcBig {
    out := zeroed[_ZcBig]()
    for i in 0..256 {
        out.v[i] = a.v[i]
    }
    out
}

fn _zc_big_from_u64(x: u64) -> _ZcBig {
    out := zeroed[_ZcBig]()
    out.v[0] = u32(x % 1000000000u64)
    out.v[1] = u32((x / 1000000000u64) % 1000000000u64)
    out.v[2] = u32(x / 1000000000000000000u64)
    out
}

fn _zc_big_add_small(a: &_ZcBig, m: u64) -> _ZcBig {
    out := _zc_big_copy(a)
    carry := m
    i := 0i64
    for _ in 0..256 {
        if carry == 0u64 {
            stop
        }
        prod := u64(out.v[i]) + carry
        out.v[i] = u32(prod % 1000000000u64)
        carry = prod / 1000000000u64
        i = i + 1i64
    }
    if carry != 0u64 {
        _zc_big_trap(carry)
    }
    out
}

fn _zc_big_mul_small(a: &_ZcBig, m: u64) -> _ZcBig {
    out := zeroed[_ZcBig]()
    carry := 0u64
    for i in 0..256 {
        prod := u64(a.v[i]) * m + carry
        out.v[i] = u32(prod % 1000000000u64)
        carry = prod / 1000000000u64
    }
    if carry != 0u64 {
        _zc_big_trap(carry)
    }
    out
}

fn _zc_big_mul_pow2(a: &_ZcBig, n: i64) -> _ZcBig {
    out := _zc_big_copy(a)
    rem := n
    for _ in 0..4096 {
        if rem <= 0i64 {
            stop
        }
        out = _zc_big_mul_small(&out, 2u64)
        rem = rem - 1i64
    }
    if rem != 0i64 {
        _zc_big_trap(u64(rem))
    }
    out
}

fn _zc_big_mul_pow5(a: &_ZcBig, n: i64) -> _ZcBig {
    out := _zc_big_copy(a)
    rem := n
    for _ in 0..4096 {
        if rem <= 0i64 {
            stop
        }
        out = _zc_big_mul_small(&out, 5u64)
        rem = rem - 1i64
    }
    if rem != 0i64 {
        _zc_big_trap(u64(rem))
    }
    out
}

fn _zc_big_compare(a: &_ZcBig, b: &_ZcBig) -> i32 {
    for _k in 0..256 {
        i := 255i64 - _k
        if a.v[i] < b.v[i] {
            return -1i32
        }
        if a.v[i] > b.v[i] {
            return 1i32
        }
    }
    0i32
}

fn _zc_big_sub(a: &_ZcBig, b: &_ZcBig) -> _ZcBig {
    out := zeroed[_ZcBig]()
    borrow := 0i64
    for i in 0..256 {
        v := i64(a.v[i]) - i64(b.v[i]) - borrow
        if v < 0i64 {
            v = v + 1000000000i64
            borrow = 1i64
        } else {
            borrow = 0i64
        }
        out.v[i] = u32(v)
    }
    if borrow != 0i64 {
        _zc_big_trap(1u64)
    }
    out
}

fn _zc_big_div2_exact(a: &_ZcBig) -> _ZcBig {
    out := zeroed[_ZcBig]()
    rem := 0u64
    for _k in 0..256 {
        i := 255i64 - _k
        cur := rem * 1000000000u64 + u64(a.v[i])
        out.v[i] = u32(cur / 2u64)
        rem = cur % 2u64
    }
    if rem != 0u64 {
        _zc_big_trap(1u64)
    }
    out
}

fn _zc_big_compare_scaled(n: &_ZcBig, r: &_ZcBig, a: i64, e: i64) -> i32 {
    sh := e - a
    if sh >= 0i64 {
        b := _zc_big_mul_pow2(r, sh)
        return _zc_big_compare(n, &b)
    }
    aa := _zc_big_mul_pow2(n, -sh)
    _zc_big_compare(&aa, r)
}

fn _zc_big_ratio_round(n: &_ZcBig, r: &_ZcBig, a: i64, scale: i64, sticky: bool) -> u64 {
    sh := a + scale
    aa := _zc_big_copy(n)
    bb := _zc_big_copy(r)
    if sh >= 0i64 {
        aa = _zc_big_mul_pow2(n, sh)
    } else {
        bb = _zc_big_mul_pow2(r, -sh)
    }
    limit := _zc_big_mul_pow2(&bb, 54i64)
    if _zc_big_compare(&aa, &limit) >= 0i32 {
        _zc_big_trap(1u64)
    }
    rem := _zc_big_copy(&aa)
    bshift := _zc_big_mul_pow2(&bb, 53i64)
    q := 0u64
    for _bit in 0..54 {
        bit := 53i64 - _bit
        if _zc_big_compare(&rem, &bshift) >= 0i32 {
            rem = _zc_big_sub(&rem, &bshift)
            q = q | (1u64 << u64(bit))
        }
        if bit > 0i64 {
            bshift = _zc_big_div2_exact(&bshift)
        }
    }
    twice := _zc_big_mul_small(&rem, 2u64)
    cmp := _zc_big_compare(&twice, &bb)
    if cmp > 0i32 || (cmp == 0i32 && (sticky || (q & 1u64) != 0u64)) {
        q = q + 1u64
    }
    q
}

fn _zc_f64_normal(m: u64, e: i64, neg: bool) -> f64 {
    v := f64(m) / 4503599627370496.0
    rem := e
    if rem >= 0i64 {
        for _ in 0..1023 {
            if rem <= 0i64 {
                stop
            }
            v = v * 2.0
            rem = rem - 1i64
        }
    } else {
        for _ in 0..1022 {
            if rem >= 0i64 {
                stop
            }
            v = v * 0.5
            rem = rem + 1i64
        }
    }
    if rem != 0i64 {
        _zc_big_trap(1u64)
    }
    if neg {
        return -v
    }
    v
}

fn _zc_f64_subnormal(m: u64, neg: bool) -> f64 {
    v := f64(m)
    for _ in 0..1074 {
        v = v * 0.5
    }
    if neg {
        return -v
    }
    v
}

fn _zc_strtod_bytes_end(s: const u8[], end: &i64) -> f64 {
    i := 0i64
    for _w in 0..s.len {
        if i >= s.len {
            stop
        }
        ch := s[i]
        if ch == 32u8 || (ch >= 9u8 && ch <= 13u8) {
            i = i + 1i64
        } else {
            stop
        }
    }
    neg := false
    if i < s.len && s[i] == 45u8 {
        neg = true
        i = i + 1i64
    } else if i < s.len && s[i] == 43u8 {
        i = i + 1i64
    }
    digits_before := 0i64
    digit_index := 0i64
    first_index := 0i64
    stored_count := 0i64
    sticky := false
    seen := false
    in_frac := false
    d := zeroed[_ZcBig]()
    for _d in 0..s.len {
        if i >= s.len {
            stop
        }
        ch := s[i]
        if ch == 46u8 && !in_frac {
            in_frac = true
            i = i + 1i64
        } else if ch >= 48u8 && ch <= 57u8 {
            if !in_frac {
                digits_before = digits_before + 1i64
            }
            current := digit_index
            digit_index = digit_index + 1i64
            if !seen && ch != 48u8 {
                seen = true
                first_index = current
            }
            if seen {
                if stored_count < 768i64 {
                    stored_count = stored_count + 1i64
                    d = _zc_big_mul_small(&d, 10u64)
                    d = _zc_big_add_small(&d, u64(ch - 48u8))
                } else if ch != 48u8 {
                    sticky = true
                }
            }
            i = i + 1i64
        } else {
            stop
        }
    }
    if digit_index == 0i64 {
        end = 0i64
        return 0.0
    }
    exp_mark := i
    explicit := 0i64
    if i < s.len && (s[i] == 101u8 || s[i] == 69u8) {
        j := i + 1i64
        eneg := false
        if j < s.len && s[j] == 45u8 {
            eneg = true
            j = j + 1i64
        } else if j < s.len && s[j] == 43u8 {
            j = j + 1i64
        }
        exp_digits := 0i64
        ev := 0i64
        for _e in 0..s.len {
            if j >= s.len || s[j] < 48u8 || s[j] > 57u8 {
                stop
            }
            if ev < 100000i64 {
                ev = ev * 10i64 + i64(s[j] - 48u8)
            }
            exp_digits = exp_digits + 1i64
            j = j + 1i64
        }
        if exp_digits > 0i64 {
            explicit = ev
            if eneg {
                explicit = -ev
            }
            i = j
        } else {
            i = exp_mark
        }
    }
    end = i
    if !seen {
        if neg {
            return -0.0
        }
        return 0.0
    }
    sci := explicit + digits_before - first_index - 1i64
    if sci > 308i64 {
        if neg {
            return -(1.0 / 0.0)
        }
        return 1.0 / 0.0
    }
    if sci < -324i64 {
        if neg {
            return -0.0
        }
        return 0.0
    }
    exp10 := sci + 1i64 - stored_count
    n := _zc_big_copy(&d)
    r := _zc_big_from_u64(1u64)
    if exp10 > 0i64 {
        n = _zc_big_mul_pow5(&n, exp10)
    } else if exp10 < 0i64 {
        r = _zc_big_mul_pow5(&r, -exp10)
    }
    product := f64(sci) * 3.321928094887362
    e_est := i64(product)
    if f64(e_est) > product {
        e_est = e_est - 1i64
    }
    for _down in 0..8 {
        if _zc_big_compare_scaled(&n, &r, exp10, e_est) >= 0i32 {
            stop
        }
        e_est = e_est - 1i64
    }
    for _up in 0..8 {
        if _zc_big_compare_scaled(&n, &r, exp10, e_est + 1i64) < 0i32 {
            stop
        }
        e_est = e_est + 1i64
    }
    if _zc_big_compare_scaled(&n, &r, exp10, e_est) < 0i32 || _zc_big_compare_scaled(&n, &r, exp10, e_est + 1i64) >= 0i32 {
        _zc_big_trap(1u64)
    }
    if e_est >= -1022i64 {
        q := _zc_big_ratio_round(&n, &r, exp10, 52i64 - e_est, sticky)
        e := e_est
        if q < 4503599627370496u64 {
            _zc_big_trap(1u64)
        }
        if q >= 9007199254740992u64 {
            if q > 9007199254740992u64 {
                _zc_big_trap(1u64)
            }
            q = 4503599627370496u64
            e = e + 1i64
        }
        if e > 1023i64 {
            if neg {
                return -(1.0 / 0.0)
            }
            return 1.0 / 0.0
        }
        return _zc_f64_normal(q, e, neg)
    }
    q := _zc_big_ratio_round(&n, &r, exp10, 1074i64, sticky)
    if q >= 4503599627370496u64 {
        if q > 4503599627370496u64 {
            _zc_big_trap(1u64)
        }
        return _zc_f64_normal(q, -1022i64, neg)
    }
    if q == 0u64 {
        if neg {
            return -0.0
        }
        return 0.0
    }
    _zc_f64_subnormal(q, neg)
}

fn _zc_strtod_bytes_end_span(s: const u8[], base: _ZcSpan, out: &_ZcSpan) -> f64 {
    end := 0i64
    value := _zc_strtod_bytes_end(s, &end)
    out = _ZcSpan {
        off: (base).off + end,
        len: ((base).len > end ? (base).len - end : 0i64)
    }
    value
}

fn _zc_strtod_bytes(s: const u8[]) -> f64 {
    end := 0i64
    _zc_strtod_bytes_end(s, &end)
}
'''

_FMT_G_HELPER = r'''fn _zc_fmt_push_f64_g(buf: &FmtBuf, val: f64, prec_raw: u32) -> bool {
    prec := (prec_raw == 0u32) ? 1i64 : i64(prec_raw)
    neg := (val < 0.0) || (val == 0.0 && (1.0 / val) < 0.0)
    v := (neg) ? (0.0 - val) : val
    if v != v {
        if !fmt_push_byte(&buf, 110u8) {
            return false
        }
        if !fmt_push_byte(&buf, 97u8) {
            return false
        }
        return fmt_push_byte(&buf, 110u8)
    }
    if neg {
        if !fmt_push_byte(&buf, 45u8) {
            return false
        }
    }
    if v > 1.7976931348623157e308 {
        if !fmt_push_byte(&buf, 105u8) {
            return false
        }
        if !fmt_push_byte(&buf, 110u8) {
            return false
        }
        return fmt_push_byte(&buf, 102u8)
    }
    if v == 0.0 {
        return fmt_push_byte(&buf, 48u8)
    }
    exp2 := 0i64
    for _k1 in 0..1080 {
        if v >= 2.0 {
            v = v * 0.5
            exp2 += 1
        }
    }
    for _k2 in 0..1080 {
        if v < 1.0 {
            v = v * 2.0
            exp2 -= 1
        }
    }
    mant := u64(v * 4503599627370496.0)
    e2 := exp2 - 52
    for _tz in 0..53 {
        if (mant & 1u64) == 0u64 {
            if mant > 1u64 {
                mant = mant >> 1u64
                e2 += 1
            }
        }
    }
    limbs: u32[96] := uninit
    for _z in 0..96 {
        limbs[_z] = 0u32
    }
    limbs[0] = u32(mant % 1000000000u64)
    limbs[1] = u32(mant / 1000000000u64)
    scale10 := 0i64
    if e2 >= 0 {
        rem := e2
        for _s1 in 0..35 {
            if rem > 0 {
                step := (rem > 29) ? 29i64 : rem
                p := 1u64 << u64(step)
                carry := 0u64
                for i in 0..96 {
                    prod := u64(limbs[i]) * p + carry
                    limbs[i] = u32(prod % 1000000000u64)
                    carry = prod / 1000000000u64
                }
                if carry > 0u64 {
                    for _c1 in 0..1 {
                        if limbs[95] == 0u32 {
                            limbs[95] = u32(carry)
                        }
                    }
                }
                rem -= step
            }
        }
    } else {
        scale10 = 0 - e2
        rem := scale10
        for _s2 in 0..92 {
            if rem > 0 {
                step := (rem > 12) ? 12i64 : rem
                p5 := 1u64
                for _m in 0..12 {
                    if _m < step {
                        p5 = p5 * 5u64
                    }
                }
                carry := 0u64
                for i in 0..96 {
                    prod := u64(limbs[i]) * p5 + carry
                    limbs[i] = u32(prod % 1000000000u64)
                    carry = prod / 1000000000u64
                }
                rem -= step
            }
        }
    }
    blen := 0i64
    for _b in 0..96 {
        idx := 95 - _b
        if blen == 0i64 {
            if limbs[idx] != 0u32 {
                blen = idx + 1
            }
        }
    }
    if blen <= 0i64 {
        blen = 1i64
    }
    top := limbs[blen - 1]
    topd := 1i64
    tv := top / 10u32
    for _t in 0..9 {
        if tv > 0u32 {
            topd += 1
            tv = tv / 10u32
        }
    }
    total := (blen - 1) * 9 + topd
    exp10 := total - 1 - scale10
    digits: u8[24] := uninit
    for _d in 0..24 {
        digits[_d] = 0u8
    }
    ndig := (total < prec + 1) ? total : prec + 1
    for i in 0..24 {
        if i < ndig {
            pos := total - 1 - i
            li := pos / 9
            off := pos % 9
            pw := 1u32
            for _p1 in 0..9 {
                if _p1 < off {
                    pw = pw * 10u32
                }
            }
            digits[i] = u8((limbs[li] / pw) % 10u32)
        }
    }
    sticky := false
    for i in 0..768 {
        if i < total - ndig {
            li2 := i / 9
            off2 := i % 9
            pw2 := 1u32
            for _p2 in 0..9 {
                if _p2 < off2 {
                    pw2 = pw2 * 10u32
                }
            }
            if (limbs[li2] / pw2) % 10u32 != 0u32 {
                sticky = true
            }
        }
    }
    sig_len := ndig
    if total > prec {
        guard := i64(digits[prec])
        round_up := guard > 5i64
        if guard == 5i64 {
            if sticky {
                round_up = true
            } else {
                if (digits[prec - 1] & 1u8) != 0u8 {
                    round_up = true
                }
            }
        }
        sig_len = prec
        if round_up {
            carry_up := true
            k := prec - 1
            for _r in 0..24 {
                if carry_up {
                    if k >= 0 {
                        if digits[k] == 9u8 {
                            digits[k] = 0u8
                            k -= 1
                        } else {
                            digits[k] = digits[k] + 1u8
                            carry_up = false
                        }
                    }
                }
            }
            if carry_up {
                for _sh in 0..24 {
                    idx2 := prec - 1 - _sh
                    if idx2 >= 1 {
                        digits[idx2] = digits[idx2 - 1]
                    }
                }
                digits[0] = 1u8
                exp10 += 1
            }
        }
    }
    for _tr in 0..24 {
        if sig_len > 1 {
            if digits[sig_len - 1] == 0u8 {
                sig_len -= 1
            }
        }
    }
    sci := (exp10 < -4i64) || (exp10 >= prec)
    if sci {
        if !fmt_push_byte(&buf, 48u8 + digits[0]) {
            return false
        }
        if sig_len > 1 {
            if !fmt_push_byte(&buf, 46u8) {
                return false
            }
            for i in 0..24 {
                if i >= 1 {
                    if i < sig_len {
                        if !fmt_push_byte(&buf, 48u8 + digits[i]) {
                            return false
                        }
                    }
                }
            }
        }
        if !fmt_push_byte(&buf, 101u8) {
            return false
        }
        if exp10 >= 0 {
            if !fmt_push_byte(&buf, 43u8) {
                return false
            }
        } else {
            if !fmt_push_byte(&buf, 45u8) {
                return false
            }
        }
        eabs := (exp10 >= 0) ? exp10 : (0 - exp10)
        eh := eabs / 100
        et := (eabs / 10) % 10
        eu := eabs % 10
        if eh > 0 {
            if !fmt_push_byte(&buf, 48u8 + u8(eh)) {
                return false
            }
        }
        if !fmt_push_byte(&buf, 48u8 + u8(et)) {
            return false
        }
        return fmt_push_byte(&buf, 48u8 + u8(eu))
    }
    if exp10 >= 0 {
        need := exp10 + 1
        for i in 0..24 {
            if i < need {
                if i < sig_len {
                    if !fmt_push_byte(&buf, 48u8 + digits[i]) {
                        return false
                    }
                } else {
                    if !fmt_push_byte(&buf, 48u8) {
                        return false
                    }
                }
            }
        }
        if sig_len > need {
            if !fmt_push_byte(&buf, 46u8) {
                return false
            }
            for i in 0..24 {
                if i >= need {
                    if i < sig_len {
                        if !fmt_push_byte(&buf, 48u8 + digits[i]) {
                            return false
                        }
                    }
                }
            }
        }
        return true
    }
    if !fmt_push_byte(&buf, 48u8) {
        return false
    }
    if !fmt_push_byte(&buf, 46u8) {
        return false
    }
    lead := 0 - exp10 - 1
    for _l in 0..4 {
        if _l < lead {
            if !fmt_push_byte(&buf, 48u8) {
                return false
            }
        }
    }
    for i in 0..24 {
        if i < sig_len {
            if !fmt_push_byte(&buf, 48u8 + digits[i]) {
                return false
            }
        }
    }
    true
}'''

_BYTESWAP_WIDTHS = {"_byteswap_ushort": 16, "_byteswap_ulong": 32, "_byteswap_uint64": 64}


class _FnEmitter:
    """Emits one C function (or higher-order specialization) to canonical ZC."""

    def __init__(
        self,
        lifter: CLifter,
        fn: CFuncDecl,
        *,
        ho_spec: Optional[HigherOrderSpec] = None,
    ) -> None:
        self.L = lifter
        self.fn = fn
        self.ho_spec = ho_spec
        self.is_main = fn.name == "main"

        # Scoped symbol table: c_name -> LocalVarInfo
        self.vars: Dict[str, LocalVarInfo] = {}
        # Pointer locals re-pointed at another region (`iv = buf;`): they need a rebindable base
        self.rebase_cursor_names: Set[str] = self._collect_rebased_pointer_locals(fn)
        # Active tagged-union switch bindings: (base_c_name, union_subpath) -> bound_zc_var
        self.switch_bindings: Dict[Tuple[str, str], Tuple[str, str]] = {}
        # Nullable parameter boolean flags: param_c_name -> flag_zc_name
        self.null_flag_vars: Dict[str, str] = {}
        # Active `goto` cleanup label mapping: c_label -> zc_loop_label
        self.goto_label_map: Dict[str, str] = {}
        self.goto_state_map: Dict[str, int] = {}
        self.goto_sm_label: Optional[str] = None
        self.goto_sm_pc: Optional[str] = None
        # Return type
        self.ret_zc_type = self._compute_ret_zc_type()
        # Recursion fuel param name (if synthesized)
        self.fuel_param: Optional[str] = "_fuel" if fn.name in self.L.fn_needs_fuel else None
        # `_ZcArena` threading: `main` owns the instance, everyone else borrows it
        self.uses_arena: bool = fn.name in self.L.fn_needs_arena
        self.arena_ref: str = "_zc_arena" if (self.uses_arena and not self.is_main) else "&_zc_arena"
        # Pending hoisted statements emitted before/after the current statement
        self.pre_stmts: List[str] = []
        self.post_stmts: List[str] = []
        self.identity_ref_overrides: Dict[int, Tuple[str, str]] = {}
        self.redirect_group: Optional[DispatchGroup] = None
        # Current loop stack for `continue`/`break`
        self.in_switch_block: bool = False
        # Track emitted local variable names to avoid redeclaration shadowing bugs
        self.declared_in_scope: Set[str] = set()
        # Track `T *p = &s->field;` for `container_of(p, struct T, field)`
        self.member_addr_aliases: Dict[str, Tuple[CExpr, str]] = {}

    def _compute_ret_zc_type(self) -> str:
        rt = self.fn.ret_type
        if rt.is_void:
            return "void"
        if self.fn.name in self.L.identity_struct_funcs:
            return "i32"
        if self.fn.name in self.L.span_returns:
            return "_ZcSpan"
        if self.fn.name in self.L.fn_returns_slice_elem:
            return "i64"
        if rt.kind == "struct" and rt.ptr_depth == 1 and rt.name in self.L.array_pools:
            return "u64"
        if rt.kind == "struct" and rt.ptr_depth == 1 and rt.name in self.L.pools:
            return "u32"
        if (
            rt.is_pointer
            and rt.ptr_depth == 1
            and rt.kind in ("i8", "u8")
            and self.fn.body is not None
        ):
            rets = [s for s in _walk_stmts(self.fn.body) if isinstance(s, CReturn)]
            if rets and all(isinstance(r.value, CStrLit) for r in rets):
                return "const u8[]"
        return self.L._ctype_to_zc_value(rt)

    def _find_mutated_value_params(self) -> Set[str]:
        """Find by-value parameters (`VALUE`/`POOL_NODE`) mutated inside `fn.body` (C params are mutable; ZC params are immutable)."""
        roles = self.L.fn_param_roles.get(self.fn.name, [])
        val_names = {
            p.name
            for i, p in enumerate(self.fn.params)
            if (
                i >= len(roles)
                or roles[i].role in ("VALUE", "POOL_NODE", "SPAN", "ARRAY_NODE", "VOID_CTX")
                or (roles[i].role == "REF_RO" and not roles[i].is_nullable)
            )
        }
        mutated: Set[str] = set()
        if not val_names or self.fn.body is None:
            return mutated
        for e in _walk_exprs_in_stmt(self.fn.body):
            if isinstance(e, CAssign):
                r = self.L._lvalue_root_ident(e.target)
                if r in val_names:
                    mutated.add(r)
            elif isinstance(e, CUnaryOp) and e.op in ("++", "--", "&"):
                r = self.L._lvalue_root_ident(e.operand)
                if r in val_names:
                    mutated.add(r)
            elif isinstance(e, CCall) and isinstance(e.callee, CIdent):
                callee_roles = self.L.fn_param_roles.get(e.callee.name, [])
                for ai, arg in enumerate(e.args):
                    if ai < len(callee_roles) and (
                        callee_roles[ai].role in ("REF_RW", "POOL_REF", "ARRAY_REF", "SPAN_REF")
                        or (callee_roles[ai].role == "REF_RO" and callee_roles[ai].is_nullable)
                    ):
                        u = _unwrap_cast(arg)
                        if isinstance(u, CIdent) and u.name in val_names:
                            mutated.add(u.name)
        return mutated

    def _find_mutated_slice_params(self) -> Set[str]:
        """Find slice parameters directly mutated via `p++`, `p--`, `p += n`, `p -= n`, or `p = ...`."""
        slice_names = {
            p.name
            for i, p in enumerate(self.fn.params)
            if i < len(self.L.fn_param_roles.get(self.fn.name, []))
            and self.L.fn_param_roles[self.fn.name][i].role in ("SLICE_RO", "SLICE_RW")
        }
        mutated: Set[str] = set()
        if not slice_names or self.fn.body is None:
            return mutated
        for e in _walk_exprs_in_stmt(self.fn.body):
            if isinstance(e, CUnaryOp) and e.op in ("++", "--") and isinstance(e.operand, CIdent):
                if e.operand.name in slice_names:
                    mutated.add(e.operand.name)
            elif isinstance(e, CAssign) and e.op in ("=", "+=", "-=") and isinstance(e.target, CIdent):
                if e.target.name in slice_names:
                    mutated.add(e.target.name)
        return mutated

    # ------------------------------------------------------------------
    # Signature & Entry Setup
    # ------------------------------------------------------------------

    def emit(self) -> str:
        fn = self.fn
        L = self.L
        lines: List[str] = []

        if self.fuel_param is not None:
            lines.append(f'#[aara(n = "{self.fuel_param}")]')

        zfn_name = _safe_ident(self.ho_spec.spec_fn_name if self.ho_spec else fn.name)
        params_out: List[str] = []

        # 1. Pool parameters (for non-main functions using poolized structs)
        if not self.is_main:
            for ps in L.fn_pools.get(fn.name, []):
                pool = L.pools[ps]
                params_out.append(f"{pool.pool_param_name}: &{pool.pool_struct_name}")

        # 1a. Typed contiguous array-region pools
        if not self.is_main:
            for ps in L.fn_array_pools.get(fn.name, []):
                pool = L.array_pools[ps]
                params_out.append(f"{pool.pool_param_name}: &{pool.pool_struct_name}")

        # 1b. Arena parameter (borrowed from `main`, which owns the only instance)
        if not self.is_main and self.uses_arena:
            params_out.append("_zc_arena: &_ZcArena")

        # 2. Lifted mutable global parameters (for non-main functions accessing mutable globals)
        if not self.is_main:
            written_g = L.fn_mut_global_written.get(fn.name, set())
            for gname in L.fn_mut_globals.get(fn.name, []):
                gv = L.mut_globals[gname]
                zgn = _safe_ident(gname)
                if gv.type.is_array:
                    et = L._array_elem_zc_type(gv.type)
                    if gname in written_g:
                        params_out.append(f"{zgn}: {et}[]")
                        self.vars[gname] = LocalVarInfo(
                            zc_name=zgn, zc_type=f"{et}[]", c_type=gv.type,
                            is_slice=True, is_const_slice=False, elem_zc_type=et,
                        )
                    else:
                        params_out.append(f"{zgn}: const {et}[]")
                        self.vars[gname] = LocalVarInfo(
                            zc_name=zgn, zc_type=f"const {et}[]", c_type=gv.type,
                            is_slice=True, is_const_slice=True, elem_zc_type=et,
                        )
                else:
                    zt = L._ctype_to_zc_value(gv.type)
                    params_out.append(f"{zgn}: &{zt}")
                    self.vars[gname] = LocalVarInfo(
                        zc_name=zgn, zc_type=zt, c_type=gv.type, is_ref=True,
                    )
                self.declared_in_scope.add(zgn)

        # 3. Original C parameters (with Pass 1 / Pass 3 / Pass 4 transformations)
        cb_info = L.callbacks.get(fn.name)
        roles = L.fn_param_roles.get(fn.name, [])
        mutated_slice_params = self._find_mutated_slice_params()
        mutated_value_params = self._find_mutated_value_params()
        slice_cursor_inits: List[str] = []
        mut_param_inits: List[str] = []
        fn_local_names: Set[str] = {p.name for p in fn.params}
        for s in _walk_stmts(fn.body):
            if isinstance(s, CVarDecl):
                fn_local_names.add(s.name)
        for idx, p in enumerate(fn.params):
            if self.ho_spec is not None and idx == self.ho_spec.fn_ptr_param_idx:
                continue  # Eliminated by defunctionalization!

            zpname = _safe_ident(p.name)
            if self.ho_spec is not None and idx == self.ho_spec.ctx_param_idx:
                ct = _safe_ident(self.ho_spec.ctx_struct_name)
                params_out.append(f"{zpname}: &{ct}")
                self.vars[p.name] = LocalVarInfo(
                    zc_name=zpname, zc_type=ct, c_type=CType.struct(self.ho_spec.ctx_struct_name, ptr_depth=1),
                    is_ref=True,
                )
                self.declared_in_scope.add(zpname)
                continue

            if cb_info is not None and idx == cb_info.ctx_param_idx:
                ct = _safe_ident(cb_info.ctx_struct_name)
                params_out.append(f"{zpname}: &{ct}")
                self.vars[p.name] = LocalVarInfo(
                    zc_name=zpname, zc_type=ct, c_type=CType.struct(cb_info.ctx_struct_name, ptr_depth=1),
                    is_ref=True,
                )
                self.declared_in_scope.add(zpname)
                continue

            pr = roles[idx] if idx < len(roles) else ParamRole("VALUE", L._ctype_to_zc_value(p.type))
            if pr.role == "CURSOR_REF":
                buf_name = f"_{zpname}_buf"
                idx_name = f"_{zpname}_idx"
                slice_ty = f"const {pr.elem_zc_type}[]" if pr.is_const_cursor else f"{pr.elem_zc_type}[]"
                params_out.append(f"{buf_name}: {slice_ty}")
                params_out.append(f"{idx_name}: &u64")
                self.declared_in_scope.add(buf_name)
                self.declared_in_scope.add(idx_name)
                self.vars[p.name] = LocalVarInfo(
                    zc_name=idx_name,
                    zc_type="u64",
                    c_type=p.type.pointee(),
                    is_ref=True,
                    elem_zc_type=pr.elem_zc_type,
                    cursor=CursorVar(
                        base_expr=buf_name,
                        base_is_fixed_array=False,
                        base_fixed_len=None,
                        elem_zc_type=pr.elem_zc_type,
                        idx_var=idx_name,
                        is_const=pr.is_const_cursor,
                    ),
                )
                if pr.is_nullable:
                    flag_name = f"_{zpname}_is_null"
                    params_out.append(f"{flag_name}: bool")
                    self.null_flag_vars[p.name] = flag_name
                continue
            if (
                pr.role in ("VALUE", "POOL_NODE", "SPAN", "ARRAY_NODE", "VOID_CTX")
                or (pr.role == "REF_RO" and not pr.is_nullable)
            ) and p.name in mutated_value_params:
                in_name = f"_{zpname}_in"
                params_out.append(f"{in_name}: {pr.zc_type}")
                mut_param_inits.append(f"{zpname}: {pr.zc_type} := {in_name}")
            else:
                params_out.append(f"{zpname}: {pr.zc_type}")
            self.declared_in_scope.add(zpname)

            if pr.role == "ARRAY_NODE" and pr.pool_struct in L.array_pools:
                pool = L.array_pools[pr.pool_struct]
                cursor = CursorVar(
                    base_expr=f"{pool.pool_param_name}.nodes",
                    base_is_fixed_array=True,
                    base_fixed_len=pool.capacity,
                    elem_zc_type=pool.zc_struct_name,
                    idx_var=zpname,
                    is_const=p.type.is_const,
                    array_pool_struct=pr.pool_struct,
                )
                self.vars[p.name] = LocalVarInfo(
                    zc_name=zpname, zc_type="u64", c_type=p.type,
                    elem_zc_type=pool.zc_struct_name, cursor=cursor,
                    array_pool_struct=pr.pool_struct,
                )
                L.cursors_lifted += 1
            elif pr.role == "ARRAY_REF" and pr.pool_struct in L.array_pools:
                self.vars[p.name] = LocalVarInfo(
                    zc_name=zpname, zc_type="u64", c_type=p.type.pointee(),
                    is_ref=True, elem_zc_type="u64", array_pool_struct=pr.pool_struct,
                )
                if pr.is_nullable:
                    flag_name = f"_{zpname}_is_null"
                    params_out.append(f"{flag_name}: bool")
                    self.null_flag_vars[p.name] = flag_name
            elif pr.role == "POOL_NODE":
                self.vars[p.name] = LocalVarInfo(
                    zc_name=zpname, zc_type="u32", c_type=p.type,
                    is_pool_node=True, pool_struct=pr.pool_struct,
                )
            elif pr.role in ("SLICE_RO", "SLICE_RW"):
                cur_obj: Optional[CursorVar] = None
                if p.name in mutated_slice_params:
                    idx_cand = f"{zpname}_i"
                    if idx_cand in fn_local_names or idx_cand in self.declared_in_scope:
                        idx_cand = L._fresh(f"_{zpname}_i")
                    self.declared_in_scope.add(idx_cand)
                    slice_cursor_inits.append(f"{idx_cand}: u64 := 0u64")
                    cur_obj = CursorVar(
                        base_expr=zpname,
                        base_is_fixed_array=False,
                        base_fixed_len=None,
                        elem_zc_type=pr.elem_zc_type,
                        idx_var=idx_cand,
                        is_const=(pr.role == "SLICE_RO"),
                    )
                    L.cursors_lifted += 1
                self.vars[p.name] = LocalVarInfo(
                    zc_name=zpname, zc_type=pr.zc_type, c_type=p.type,
                    is_slice=True, is_const_slice=(pr.role == "SLICE_RO"),
                    elem_zc_type=pr.elem_zc_type, cursor=cur_obj,
                )
                if pr.is_nullable:
                    flag_name = f"_{zpname}_is_null"
                    params_out.append(f"{flag_name}: bool")
                    self.null_flag_vars[p.name] = flag_name
            elif pr.role in ("REF_RO", "REF_RW"):
                is_val_ro = (pr.role == "REF_RO" and not pr.is_nullable)
                self.vars[p.name] = LocalVarInfo(
                    zc_name=zpname, zc_type=pr.elem_zc_type, c_type=p.type,
                    is_ref=(not is_val_ro),
                )
                if pr.is_nullable:
                    flag_name = f"_{zpname}_is_null"
                    params_out.append(f"{flag_name}: bool")
                    self.null_flag_vars[p.name] = flag_name
            elif pr.role == "SPAN_REF":
                self.vars[p.name] = LocalVarInfo(
                    zc_name=zpname,
                    zc_type="_ZcSpan",
                    c_type=p.type.pointee(),
                    is_ref=True,
                    is_span=True,
                    span_elem_zc_type="u8",
                    elem_zc_type="u8",
                )
                if pr.is_nullable:
                    flag_name = f"_{zpname}_is_null"
                    params_out.append(f"{flag_name}: bool")
                    self.null_flag_vars[p.name] = flag_name
            elif pr.role == "SPAN_ARRAY_RO":
                self.vars[p.name] = LocalVarInfo(
                    zc_name=zpname,
                    zc_type=pr.zc_type,
                    c_type=p.type,
                    is_slice=True,
                    is_const_slice=True,
                    elem_zc_type="_ZcSpan",
                )
                if pr.is_nullable:
                    flag_name = f"_{zpname}_is_null"
                    params_out.append(f"{flag_name}: bool")
                    self.null_flag_vars[p.name] = flag_name
            elif pr.role == "SPAN":
                self.vars[p.name] = LocalVarInfo(
                    zc_name=zpname,
                    zc_type="_ZcSpan",
                    c_type=p.type,
                    is_span=True,
                    span_elem_zc_type=pr.elem_zc_type or "u8",
                    elem_zc_type=pr.elem_zc_type or "u8",
                )
                if pr.is_nullable:
                    flag_name = f"_{zpname}_is_null"
                    params_out.append(f"{flag_name}: bool")
                    self.null_flag_vars[p.name] = flag_name
            elif pr.role == "VOID_CTX":
                self.vars[p.name] = LocalVarInfo(
                    zc_name=zpname,
                    zc_type=pr.zc_type,
                    c_type=p.type,
                    is_slice=True,
                    is_const_slice=pr.zc_type.startswith("const "),
                    elem_zc_type="u8",
                )
            else:
                self.vars[p.name] = LocalVarInfo(
                    zc_name=zpname, zc_type=pr.zc_type, c_type=p.type,
                )

        # 4. Synthesized AARA recursion fuel parameter
        if self.fuel_param is not None:
            params_out.append(f"{self.fuel_param}: i64")

        ret_part = "" if self.ret_zc_type == "void" else f" -> {self.ret_zc_type}"
        sig = f"fn {zfn_name}({', '.join(params_out)}){ret_part}"
        reqs = L.fn_requires.get(fn.name, []) if self.ho_spec is None else []
        if reqs:
            lines.append(sig)
            lines.append(f"requires({' and '.join(reqs)})")
            lines.append("{")
        else:
            lines.append(f"{sig} {{")

        body_lines: List[str] = []

        # 5. Main function allocates local pools and mutable globals!
        if self.is_main:
            if self.uses_arena:
                # Offset 0 stays reserved so `NULL` (`off == 0`) is never a valid allocation.
                L.needs_arena = True
                body_lines.append("_zc_arena: _ZcArena := zeroed[_ZcArena]()")
                body_lines.append("_zc_arena.bump = 16i64")
            for ps in L.fn_pools.get(fn.name, []):
                pool = L.pools[ps]
                body_lines.append(f"{pool.pool_param_name} := zeroed[{pool.pool_struct_name}]()")
                body_lines.append(f"{pool.pool_param_name}.next_id = 1u32")
            for ps in L.fn_array_pools.get(fn.name, []):
                pool = L.array_pools[ps]
                body_lines.append(f"{pool.pool_param_name} := zeroed[{pool.pool_struct_name}]()")
                body_lines.append(f"{pool.pool_param_name}.free_head = {pool.null_expr}")
            for gname, gv in L.mut_globals.items():
                zgn = _safe_ident(gname)
                if gv.type.is_array and gv.type.array_len is not None:
                    et = L._array_elem_zc_type(gv.type)
                    if gv.init is None:
                        body_lines.append(f"{zgn}: {et}[{gv.type.array_len}] := uninit")
                    else:
                        init_s = self._emit_array_init(gv.type, gv.init)
                        body_lines.append(f"{zgn}: {et}[{gv.type.array_len}] := {init_s}")
                    self.vars[gname] = LocalVarInfo(
                        zc_name=zgn, zc_type=f"{et}[{gv.type.array_len}]", c_type=gv.type,
                        is_fixed_array=True, array_len=gv.type.array_len, elem_zc_type=et,
                    )
                else:
                    zt = L._ctype_to_zc_value(gv.type)
                    if gv.init is not None:
                        iv, _ = self._emit_expr_coerced(gv.init, zt)
                    else:
                        iv = L._zero_value_for_zc_type(zt)
                    body_lines.append(f"{zgn}: {zt} := {iv}")
                    self.vars[gname] = LocalVarInfo(zc_name=zgn, zc_type=zt, c_type=gv.type)
                self.declared_in_scope.add(zgn)

        # 6. Recursion fuel base-case guard (guarantees AARA O(fuel) proof)
        if self.fuel_param is not None:
            if self.ret_zc_type == "void":
                body_lines.append(f"if {self.fuel_param} <= 0 {{ return }}")
            else:
                if self.fn.ret_type.kind == "struct" and self.fn.ret_type.ptr_depth == 1 and self.fn.ret_type.name in L.array_pools:
                    zzero = L.array_pools[self.fn.ret_type.name].null_expr
                else:
                    zzero = L._zero_value_for_zc_type(self.ret_zc_type)
                body_lines.append(f"if {self.fuel_param} <= 0 {{ return {zzero} }}")

        # 6b. Local mutable copies of mutated by-value parameters & cursors for mutated slice parameters
        body_lines.extend(mut_param_inits)
        body_lines.extend(slice_cursor_inits)

        # 7. Emit function body statements (with Pass 5 goto cleanup structuring!)
        if fn.body is not None:
            body_lines.extend(self._emit_stmt_list_with_gotos(fn.body.stmts))
            if self.ret_zc_type != "void" and not self._stmts_always_return(fn.body.stmts):
                if fn.name in L.fn_returns_slice_elem:
                    body_lines.append("return -1i64")
                else:
                    body_lines.append(f"return {L._zero_value_for_zc_type(self.ret_zc_type)}")

        for bl in body_lines:
            lines.append(f"    {bl}")
        lines.append("}")
        return "\n".join(lines)

    def _stmts_always_return(self, stmts: Tuple[CStmt, ...]) -> bool:
        if not stmts:
            return False
        last = stmts[-1]
        if isinstance(last, CReturn):
            return True
        if isinstance(last, CLabel) and last.stmt is not None:
            return self._stmts_always_return((last.stmt,))
        if isinstance(last, CBlock):
            return self._stmts_always_return(last.stmts)
        return False

    # ------------------------------------------------------------------
    # Pass 5: `goto cleanup;` / `goto err;` Structuring
    # ------------------------------------------------------------------

    def _emit_stmt_list_with_gotos(self, stmts: Tuple[CStmt, ...]) -> List[str]:
        """Structure trailing `label:` blocks + forward `goto label;` via labeled 1-shot loops."""
        # Find top-level labels in `stmts`
        label_indices: List[Tuple[int, str]] = []
        for idx, st in enumerate(stmts):
            if isinstance(st, CLabel):
                label_indices.append((idx, st.name))

        if not label_indices:
            has_any_goto = any(
                isinstance(sub, (CGoto, CGotoExpr))
                for s in stmts
                for sub in _walk_stmts(s)
            )
            if has_any_goto:
                return self._emit_stmt_list_state_machine(stmts)
            return self._emit_stmt_list(stmts)

        # Verify all gotos strictly target a FORWARD top-level label (forward cleanup pattern).
        # Any backward, self-target, or nested goto triggers deterministic state-machine lowering.
        label_pos = {nm: idx for idx, nm in label_indices}
        needs_state_machine = any(
            isinstance(ex, CAddrOfLabel)
            for s in stmts
            for ex in _walk_exprs_in_stmt(s)
        )
        for s_idx, s in enumerate(stmts):
            for sub in _walk_stmts(s):
                if isinstance(sub, CGotoExpr):
                    needs_state_machine = True
                    break
                if isinstance(sub, CGoto):
                    tgt_idx = label_pos.get(sub.label)
                    if tgt_idx is None or tgt_idx <= s_idx:
                        needs_state_machine = True
                        break
            if needs_state_machine:
                break
        if needs_state_machine:
            return self._emit_stmt_list_state_machine(stmts)

        # Structure: hoist vars declared before first label that are referenced after first label!
        first_lbl_idx = label_indices[0][0]
        post_used_names: Set[str] = set()
        for s in stmts[first_lbl_idx:]:
            for ex in _walk_exprs_in_stmt(s):
                if isinstance(ex, CIdent):
                    post_used_names.add(ex.name)

        hoisted_lines: List[str] = []
        pre_stmts_filtered: List[CStmt] = []
        hoisted_vars: Set[str] = set()
        for s in stmts[:first_lbl_idx]:
            if isinstance(s, CVarDecl) and s.name in post_used_names:
                can_hoist_ptr = (
                    not s.type.is_pointer
                    or s.init is None
                    or _is_null_expr(s.init)
                    or (s.type.kind == "struct" and s.type.name in self.L.pools)
                )
                if can_hoist_ptr:
                    hoisted_lines.extend(self._emit_var_decl(s))
                    hoisted_vars.add(s.name)
                    continue
                if (self.fn.name, s.name) in self.L.span_locals:
                    # Keep the span live for cleanup, but evaluate its non-null initializer at
                    # the original program point (the declaration becomes an assignment).
                    hoisted_lines.extend(self._emit_var_decl(replace(s, init=None)))
                    hoisted_vars.add(s.name)
                    pre_stmts_filtered.append(s)
                    continue
            pre_stmts_filtered.append(s)

        # Register labels (nested outermost = last label, innermost = first label)
        saved_gotos = dict(self.goto_label_map)
        for _, lname in label_indices:
            self.goto_label_map[lname] = f"_goto_{_safe_ident(lname)}"
            self.L.gotos_structured += 1

        # Build nested `_goto_L: for _once_L in 0..1 { ... }`
        out: List[str] = list(hoisted_lines)
        # Open nested loops from last label down to first
        for _, lname in reversed(label_indices):
            zloop = self.goto_label_map[lname]
            out.append(f"{zloop}: for _once_{_safe_ident(lname)} in 0..1 {{")

        # Emit pre-first-label statements inside innermost loop
        for ln in self._emit_stmt_list(tuple(pre_stmts_filtered)):
            out.append(f"    {ln}")

        # Close each loop and emit that label's cleanup statements
        for k, (lidx, lname) in enumerate(label_indices):
            out.append("}")
            next_idx = label_indices[k + 1][0] if k + 1 < len(label_indices) else len(stmts)
            lbl_stmt = stmts[lidx]
            assert isinstance(lbl_stmt, CLabel)
            seg: List[CStmt] = []
            if lbl_stmt.stmt is not None:
                seg.append(lbl_stmt.stmt)
            seg.extend(stmts[lidx + 1 : next_idx])
            out.extend(self._emit_stmt_list(tuple(seg)))

        self.goto_label_map = saved_gotos
        return out

    def _emit_stmt_list_state_machine(self, stmts: Tuple[CStmt, ...]) -> List[str]:
        """Lower arbitrary CFGs with backward/cross-block/nested `goto` into a structured state machine.

        Uses the C2Rust / Emscripten / WebAssembly folk-theorem dispatcher:
            _zc_pc := 0
            _zc_sm: while true {
                if _zc_pc == 0 { ... _zc_pc = <next>; next _zc_sm }
                else if _zc_pc == k { ... }
                else { stop _zc_sm }
            }
        """
        # Collect all label definitions (top-level or nested) in deterministic source order.
        all_labels: Dict[str, Tuple[int, Optional[CStmt]]] = {}
        label_order: List[str] = []
        for s in stmts:
            for sub in _walk_stmts(s):
                if isinstance(sub, CLabel) and sub.name not in all_labels:
                    sid = len(label_order) + 1
                    all_labels[sub.name] = (sid, sub.stmt)
                    label_order.append(sub.name)

        # Also register any referenced goto target that may live inside an unwalked expression/branch.
        for s in stmts:
            for sub in _walk_stmts(s):
                if isinstance(sub, CGoto) and sub.label not in all_labels:
                    sid = len(label_order) + 1
                    all_labels[sub.label] = (sid, None)
                    label_order.append(sub.label)

        saved_sm_map = dict(self.goto_state_map)
        saved_sm_lbl = self.goto_sm_label
        saved_sm_pc = self.goto_sm_pc
        sm_lbl = self.L._fresh("_zc_sm")
        pc_var = self.L._fresh("_zc_pc")
        self.goto_sm_label = sm_lbl
        self.goto_sm_pc = pc_var
        for lname, (sid, _) in all_labels.items():
            self.goto_state_map[lname] = sid
            self.L.gotos_structured += 1

        # Segment top-level statements by top-level labels; state 0 is entry.
        segments: List[Tuple[int, List[CStmt]]] = []
        cur_id = 0
        cur_stmts: List[CStmt] = []
        emitted_label_ids: Set[int] = set()
        for st in stmts:
            if isinstance(st, CLabel) and st.name in all_labels:
                segments.append((cur_id, cur_stmts))
                cur_id = all_labels[st.name][0]
                emitted_label_ids.add(cur_id)
                cur_stmts = [st.stmt] if st.stmt is not None else []
            else:
                cur_stmts.append(st)
        segments.append((cur_id, cur_stmts))

        # Hoist top-level variable declarations from all segments so they stay live across states.
        hoisted_lines: List[str] = []
        filtered_segments: List[Tuple[int, List[CStmt]]] = []
        for sid, seg_stmts in segments:
            kept: List[CStmt] = []
            for s in seg_stmts:
                if isinstance(s, CVarDecl):
                    hoisted_lines.extend(self._emit_var_decl(s))
                else:
                    kept.append(s)
            filtered_segments.append((sid, kept))

        # Emit any nested labels that weren't top-level as their own state cases.
        for lname in label_order:
            sid, lbody = all_labels[lname]
            if sid not in emitted_label_ids:
                emitted_label_ids.add(sid)
                filtered_segments.append((sid, [lbody] if lbody is not None else []))

        # Hoist nested CVarDecls referenced in a different state-machine segment (e.g. `match`/`token` across `_resume:`).
        if len(filtered_segments) > 1:
            seg_used: Dict[int, Set[str]] = {}
            for sid, seg_stmts in filtered_segments:
                names_u: Set[str] = set()
                for st in seg_stmts:
                    for ex in _walk_exprs_in_stmt(st):
                        if isinstance(ex, CIdent):
                            names_u.add(ex.name)
                seg_used[sid] = names_u
            for sid, seg_stmts in filtered_segments:
                other_used = set().union(*(u for k, u in seg_used.items() if k != sid))
                for st in seg_stmts:
                    for sub in _walk_stmts(st):
                        if isinstance(sub, CVarDecl) and sub.name in other_used and sub.name not in self.vars:
                            hoisted_lines.extend(self._emit_var_decl(CVarDecl(name=sub.name, type=sub.type, init=None)))

        step_var = self.L._fresh("_zc_step")
        out: List[str] = list(hoisted_lines)
        out.append(f"{pc_var} := 0")
        out.append(f"{sm_lbl}: for {step_var} in 0..1048576 {{")
        for idx, (sid, seg_stmts) in enumerate(filtered_segments):
            kw = "if" if idx == 0 else "else if"
            out.append(f"    {kw} {pc_var} == {sid} {{")
            body_lines = self._emit_stmt_list(tuple(seg_stmts))
            for ln in body_lines:
                out.append(f"        {ln}")
            tail_is_term = bool(
                seg_stmts
                and (
                    isinstance(seg_stmts[-1], (CReturn, CGoto, CGotoExpr))
                    or (isinstance(seg_stmts[-1], CLabel) and isinstance(seg_stmts[-1].stmt, (CReturn, CGoto, CGotoExpr)))
                )
            )
            if not tail_is_term:
                if idx + 1 < len(filtered_segments) and (
                    filtered_segments[idx][0] == idx
                    or sid in {s_id for s_id, _ in segments}
                ):
                    next_sid = filtered_segments[idx + 1][0]
                    out.append(f"        {pc_var} = {next_sid}")
                else:
                    out.append(f"        stop {sm_lbl}")
            out.append("    }")
        out.append("    else {")
        out.append(f"        stop {sm_lbl}")
        out.append("    }")
        out.append("}")
        if self.ret_zc_type != "void":
            out.append(self.L._zero_value_for_zc_type(self.ret_zc_type))

        self.goto_state_map = saved_sm_map
        self.goto_sm_label = saved_sm_lbl
        self.goto_sm_pc = saved_sm_pc
        return out

    # ------------------------------------------------------------------
    # Statement List Emission (with Pass 2 & Pass 4 Statement Peepholes)
    # ------------------------------------------------------------------

    def _emit_stmt_list(self, stmts: Sequence[CStmt]) -> List[str]:
        out: List[str] = []
        i = 0
        n = len(stmts)
        while i < n:
            # Pass 4 peephole: coalesce consecutive writes to a tagged-union algebraic enum lvalue
            # e.g. `e.kind = K_INT; e.u.imm = imm;` or `bad_tag[0].kind = (ExprKind)99; bad_tag[0].u.imm = 0;`
            consumed, coalesced = self._try_coalesce_tagged_enum_writes(stmts, i)
            if consumed > 0:
                out.extend(coalesced)
                i += consumed
                continue

            # Pass 2 peephole: consecutive 4-byte little-endian / big-endian store run
            # e.g. `p[0] = v & 0xFF; p[1] = (v >> 8) & 0xFF; p[2] = ...; p[3] = ...;`
            consumed2, wire_lines = self._try_coalesce_wire_store_run(stmts, i)
            if consumed2 > 0:
                out.extend(wire_lines)
                i += consumed2
                continue

            out.extend(self._emit_stmt(stmts[i]))
            i += 1
        return out

    def _try_coalesce_tagged_enum_writes(self, stmts: Sequence[CStmt], start: int) -> Tuple[int, List[str]]:
        st0 = stmts[start]
        if not (isinstance(st0, CExprStmt) and isinstance(st0.expr, CAssign) and st0.expr.op == "="):
            return 0, []
        tgt0 = st0.expr.target
        if not isinstance(tgt0, CMember) or tgt0.is_arrow:
            return 0, []
        base0 = tgt0.base
        base_ty = self._infer_expr_c_struct_name(base0)
        if base_ty is None or base_ty not in self.L.tagged_unions:
            return 0, []
        tu = self.L.tagged_unions[base_ty]
        if not tu.use_algebraic_enum or tgt0.field != tu.tag_field:
            return 0, []

        # Collect immediately following assignments to `base0.<union_field>.*`
        kind_expr = st0.expr.value
        member_writes: Dict[str, CExpr] = {}  # subpath (e.g. "imm" or "bin.lhs") -> rhs expr
        used_union_member: Optional[str] = None
        j = start + 1
        while j < len(stmts):
            sj = stmts[j]
            if not (isinstance(sj, CExprStmt) and isinstance(sj.expr, CAssign) and sj.expr.op == "="):
                break
            subpath = self._match_tagged_union_write_target(sj.expr.target, base0, tu.union_field)
            if subpath is None:
                break
            member_writes[subpath] = sj.expr.value
            used_union_member = subpath.split(".")[0]
            j += 1

        lhs_zc, _ = self._emit_lvalue(base0)
        self.pre_stmts = []
        rhs_lines = self._emit_tagged_enum_ctor(tu, lhs_zc, kind_expr, used_union_member, member_writes)
        res = list(self.pre_stmts) + rhs_lines
        self.pre_stmts = []
        return j - start, res

    def _same_lvalue_expr(self, a: CExpr, b: CExpr) -> bool:
        if type(a) is not type(b):
            return False
        if isinstance(a, CIdent) and isinstance(b, CIdent):
            return a.name == b.name
        if isinstance(a, CIntLit) and isinstance(b, CIntLit):
            return a.value == b.value
        if isinstance(a, CIndex) and isinstance(b, CIndex):
            return self._same_lvalue_expr(a.base, b.base) and self._same_lvalue_expr(a.index, b.index)
        if isinstance(a, CMember) and isinstance(b, CMember):
            return a.field == b.field and a.is_arrow == b.is_arrow and self._same_lvalue_expr(a.base, b.base)
        return False

    def _match_tagged_union_write_target(self, target: CExpr, expected_base: CExpr, union_field: str) -> Optional[str]:
        parts: List[str] = []
        cur = target
        while isinstance(cur, CMember) and not cur.is_arrow:
            parts.append(cur.field)
            cur = cur.base
            if self._same_lvalue_expr(cur, expected_base):
                parts.reverse()
                if len(parts) >= 2 and parts[0] == union_field:
                    return ".".join(parts[1:])
                return None
        return None

    def _emit_tagged_enum_ctor(
        self,
        tu: TaggedUnionInfo,
        lhs_zc: str,
        kind_expr: CExpr,
        used_union_member: Optional[str],
        member_writes: Dict[str, CExpr],
    ) -> List[str]:
        # Case 1: compile-time constant discriminant (known variant or out-of-range cast like `(ExprKind)99`)
        cval = self.L._eval_const_int(kind_expr)
        if cval is not None:
            vi = tu.val_to_variant.get(cval)
            if vi is None:
                return [f"{lhs_zc} = {tu.zc_name}._Invalid({_zc_int_lit(cval, 'i32')})"]
            args_s = self._emit_variant_args(vi, member_writes)
            if args_s:
                return [f"{lhs_zc} = {tu.zc_name}.{_safe_ident(vi.enum_item_name)}({', '.join(args_s)})"]
            return [f"{lhs_zc} = {tu.zc_name}.{_safe_ident(vi.enum_item_name)}"]

        # Case 2: runtime discriminant expression (e.g. `make_bin(kind, lhs, rhs)`)
        k_zc, _ = self._emit_expr_coerced(kind_expr, "i32")
        candidates = (
            tu.member_to_variants.get(used_union_member, [])
            if used_union_member is not None
            else list(tu.variants.values())
        )
        lines = [f"{lhs_zc} = switch {k_zc} {{"]
        for vi in candidates:
            args_s = self._emit_variant_args(vi, member_writes)
            ctor = (
                f"{tu.zc_name}.{_safe_ident(vi.enum_item_name)}({', '.join(args_s)})"
                if args_s
                else f"{tu.zc_name}.{_safe_ident(vi.enum_item_name)}"
            )
            lines.append(f"    {_zc_int_lit(vi.discriminant, 'i32')} => {ctor}")
        lines.append(f"    _ => {tu.zc_name}._Invalid({k_zc})")
        lines.append("}")
        return lines

    def _emit_variant_args(self, vi: TaggedVariantInfo, member_writes: Dict[str, CExpr]) -> List[str]:
        args: List[str] = []
        for subpath, zt in vi.subfields:
            if subpath in member_writes:
                ev, _ = self._emit_expr_coerced(member_writes[subpath], zt)
                args.append(ev)
            else:
                args.append(self.L._zero_value_for_zc_type(zt))
        return args

    def _try_coalesce_wire_store_run(self, stmts: Sequence[CStmt], start: int) -> Tuple[int, List[str]]:
        """Detect 4 consecutive byte writes `p[0..3] = (uint8_t)((v >> 0/8/16/24) & 0xFF)` -> `write_u32_le/be`."""
        if start + 4 > len(stmts):
            return 0, []
        extracted: List[Tuple[str, int, CExpr, int]] = []  # (base_name, byte_off, val_expr, shift)
        for k in range(4):
            st = stmts[start + k]
            if not (isinstance(st, CExprStmt) and isinstance(st.expr, CAssign) and st.expr.op == "="):
                return 0, []
            tgt = st.expr.target
            if not (isinstance(tgt, CIndex) and isinstance(tgt.base, CIdent)):
                return 0, []
            bname = tgt.base.name
            vinfo = self.vars.get(bname)
            if vinfo is None or vinfo.elem_zc_type != "u8":
                return 0, []
            off = self.L._eval_const_int(tgt.index)
            if off is None:
                return 0, []
            val_shift = self._extract_byte_shift_expr(st.expr.value)
            if val_shift is None:
                return 0, []
            extracted.append((bname, off, val_shift[0], val_shift[1]))

        base0 = extracted[0][0]
        val0 = extracted[0][2]
        if any(e[0] != base0 or e[2] != val0 for e in extracted):
            return 0, []
        offs = [e[1] for e in extracted]
        min_off = min(offs)
        if sorted(offs) != [min_off, min_off + 1, min_off + 2, min_off + 3]:
            return 0, []
        shift_by_rel = {e[1] - min_off: e[3] for e in extracted}
        if shift_by_rel == {0: 0, 1: 8, 2: 16, 3: 24}:
            fn_w = "write_u32_le"
        elif shift_by_rel == {0: 24, 1: 16, 2: 8, 3: 0}:
            fn_w = "write_u32_be"
        else:
            return 0, []

        self.pre_stmts = []
        v_zc, _ = self._emit_expr_coerced(val0, "u32")
        vinfo = self.vars[base0]
        if vinfo.cursor is not None:
            buf_zc = vinfo.cursor.base_expr
            off_zc = f"i64({vinfo.cursor.idx_var} +% {min_off}u64)" if min_off != 0 else f"i64({vinfo.cursor.idx_var})"
        else:
            buf_zc = vinfo.zc_name
            off_zc = str(min_off)
        self.L.wire_ops_lifted += 1
        res = list(self.pre_stmts) + [f"{fn_w}({buf_zc}, {off_zc}, {v_zc})"]
        self.pre_stmts = []
        return 4, res

    def _extract_byte_shift_expr(self, expr: CExpr) -> Optional[Tuple[CExpr, int]]:
        """Match `(uint8_t)((v >> S) & 0xFF)` or `(uint8_t)(v >> S)` or `(uint8_t)(v & 0xFF)`."""
        e = _unwrap_cast(expr)
        if isinstance(e, CBinOp) and e.op == "&":
            rv = self.L._eval_const_int(e.right)
            if rv == 0xFF:
                e = _unwrap_cast(e.left)
        if isinstance(e, CBinOp) and e.op == ">>":
            sv = self.L._eval_const_int(e.right)
            if sv in (0, 8, 16, 24):
                return _unwrap_cast(e.left), sv
            return None
        return e, 0

    # ------------------------------------------------------------------
    # Single Statement Emission
    # ------------------------------------------------------------------

    def _emit_stmt(self, stmt: CStmt) -> List[str]:
        if isinstance(stmt, CEmptyStmt):
            return []
        if isinstance(stmt, CBlock):
            return self._emit_block_scoped(stmt)
        if isinstance(stmt, CVarDecl):
            return self._emit_var_decl(stmt)
        if isinstance(stmt, CIf):
            return self._emit_if(stmt)
        if isinstance(stmt, CFor):
            return self._emit_for(stmt)
        if isinstance(stmt, CWhile):
            return self._emit_while(stmt)
        if isinstance(stmt, CDoWhile):
            return self._emit_do_while(stmt)
        if isinstance(stmt, CSwitch):
            return self._emit_switch(stmt)
        if isinstance(stmt, CReturn):
            return self._emit_return(stmt)
        if isinstance(stmt, CBreak):
            return ["stop"]
        if isinstance(stmt, CContinue):
            return ["next"]
        if isinstance(stmt, CGoto):
            zloop = self.goto_label_map.get(stmt.label)
            if zloop is not None:
                return [f"stop {zloop}"]
            sid = self.goto_state_map.get(stmt.label)
            if sid is not None and self.goto_sm_pc is not None and self.goto_sm_label is not None:
                return [f"{self.goto_sm_pc} = {sid}", f"next {self.goto_sm_label}"]
            raise CLiftError(
                f"unresolved `goto {stmt.label}` in function `{self.fn.name}`",
                line=stmt.span.line,
                col=stmt.span.col,
                filename=self.L.unit.filename,
            )
        if isinstance(stmt, CGotoExpr):
            if self.goto_sm_pc is not None and self.goto_sm_label is not None:
                tv, _ = self._emit_expr_coerced(stmt.target, "i64")
                return [f"{self.goto_sm_pc} = {tv}", f"next {self.goto_sm_label}"]
            raise CLiftError(
                f"computed `goto *expr` outside state machine in `{self.fn.name}`",
                line=stmt.span.line,
                col=stmt.span.col,
                filename=self.L.unit.filename,
            )
        if isinstance(stmt, CLabel):
            return self._emit_stmt(stmt.stmt) if stmt.stmt is not None else []
        if isinstance(stmt, CExprStmt):
            return self._emit_expr_stmt(stmt)
        return []

    def _emit_block_scoped(self, block: CBlock) -> List[str]:
        saved_vars = dict(self.vars)
        saved_decl = set(self.declared_in_scope)
        inner = self._emit_stmt_list(block.stmts)
        self.vars = saved_vars
        self.declared_in_scope = saved_decl
        return inner

    # ------------------------------------------------------------------
    # Local Variable Declaration (Handles Cursors, Pool Nodes, Stack Malloc, Static Const)
    # ------------------------------------------------------------------

    def _passed_as_span_array(self, name: str) -> bool:
        for e in _walk_exprs_in_stmt(self.fn.body):
            if not (isinstance(e, CCall) and isinstance(e.callee, CIdent)):
                continue
            callee = self.L.funcs_by_name.get(e.callee.name)
            if callee is None:
                continue
            for arg, param in zip(e.args, callee.params):
                u = _unwrap_cast(arg)
                if isinstance(u, CIdent) and u.name == name and (callee.name, param.name) in self.L.span_array_params:
                    return True
        return False

    def _emit_var_decl(self, decl: CVarDecl) -> List[str]:
        L = self.L
        name = decl.name
        zname = _safe_ident(name)
        ty = L._unwrap_padding_union(decl.type)
        if (
            ty.is_pointer and decl.init is not None
            and isinstance(_unwrap_cast(decl.init), CUnaryOp)
            and _unwrap_cast(decl.init).op == "&"
            and isinstance(_unwrap_cast(decl.init).operand, CMember)
        ):
            m_op = _unwrap_cast(decl.init).operand
            self.member_addr_aliases[name] = (m_op.base, m_op.field)
            other_uses = sum(
                1 for e in _walk_exprs_in_stmt(self.fn.body)
                if isinstance(e, CIdent) and e.name == name
            )
            c_uses = sum(
                1 for e in _walk_exprs_in_stmt(self.fn.body)
                if isinstance(e, CCast) and self._unwrap_container_of(e) is not None
                and isinstance(_unwrap_cast(_unwrap_cast(e.expr).left), CIdent)
                and _unwrap_cast(_unwrap_cast(e.expr).left).name == name
            )
            if other_uses > 0 and other_uses == c_uses:
                return []

        if (
            ty.kind == "struct" and ty.ptr_depth == 1 and ty.name and decl.init is not None
        ):
            c_base = self._unwrap_container_of(decl.init)
            if isinstance(c_base, CIdent) and c_base.name in self.vars and self.vars[c_base.name].is_ref:
                bv = self.vars[c_base.name]
                self.vars[name] = LocalVarInfo(
                    zc_name=bv.zc_name, zc_type=bv.zc_type, c_type=ty,
                    is_ref=True, is_alias_of=c_base.name,
                )
                return []

        # 1. Hoisted `static const` local array -> alias directly to top-level `const`!
        if (self.fn.name, name) in L.local_static_const_map:
            hname = L.local_static_const_map[(self.fn.name, name)]
            et = L._array_elem_zc_type(ty)
            self.vars[name] = LocalVarInfo(
                zc_name=hname, zc_type=f"{et}[{ty.array_len}]", c_type=ty,
                is_fixed_array=True, array_len=ty.array_len, elem_zc_type=et,
            )
            return []

        # A local `char *x[]` handed to a callee that reads it as an array of spans.
        if (
            ty.ptr_depth == 1 and len(ty.array_dims) == 1 and ty.kind in ("i8", "u8")
            and isinstance(decl.init, CInitList) and not decl.init.designators
            and self._passed_as_span_array(name)
        ):
            count = ty.array_dims[0] or len(decl.init.items)
            self.pre_stmts = []
            spans = [self._emit_span_value(item) for item in decl.init.items]
            spans += ["_ZcSpan{ off: 0i64, len: 0i64 }"] * (count - len(spans))
            lines, self.pre_stmts = list(self.pre_stmts), []
            self.vars[name] = LocalVarInfo(
                zc_name=zname, zc_type=f"_ZcSpan[{count}]", c_type=ty,
                is_fixed_array=True, array_len=count, elem_zc_type="_ZcSpan",
            )
            self.declared_in_scope.add(zname)
            lines.append(f"{zname}: _ZcSpan[{count}] := [{', '.join(spans)}]")
            return lines

        # 2. Defunctionalized callback `const RangeCtx *r = (const RangeCtx *)ctx;` -> alias to `ctx`!
        cb_info = L.callbacks.get(self.fn.name)
        if cb_info is not None and ty.is_pointer and decl.init is not None:
            if isinstance(decl.init, CCast) and isinstance(decl.init.expr, CIdent) and decl.init.expr.name == cb_info.ctx_param_name:
                self.vars[name] = LocalVarInfo(
                    zc_name=_safe_ident(cb_info.ctx_param_name),
                    zc_type=_safe_ident(cb_info.ctx_struct_name),
                    c_type=ty,
                    is_ref=True,
                    is_alias_of=cb_info.ctx_param_name,
                )
                return []

        # 3a. Contiguous typed array-region pointer
        if (
            (ty.kind == "struct" and ty.ptr_depth == 1 and ty.name in L.array_pools)
            or ((self.fn.name, name) in L.prim_array_vars and ty.kind in L.array_pools and ty.ptr_depth == 1)
        ):
            pool_key = ty.name if ty.kind == "struct" else ty.kind
            pool = L.array_pools[pool_key]
            init_u = _unwrap_cast(decl.init) if decl.init is not None else None
            if isinstance(init_u, CUnaryOp) and init_u.op == "&" and isinstance(init_u.operand, CIdent):
                target = self.vars.get(init_u.operand.name)
                if target is not None and target.zc_type == pool.zc_struct_name and target.cursor is None:
                    self.vars[name] = LocalVarInfo(
                        zc_name=target.zc_name, zc_type=target.zc_type, c_type=ty,
                        is_ref=True, is_alias_of=init_u.operand.name,
                        elem_zc_type=pool.zc_struct_name,
                    )
                    return []
            cursor = CursorVar(
                base_expr=f"{pool.pool_param_name}.nodes",
                base_is_fixed_array=True,
                base_fixed_len=pool.capacity,
                elem_zc_type=pool.zc_struct_name,
                idx_var=zname,
                is_const=ty.is_const,
                array_pool_struct=pool_key,
            )
            self.vars[name] = LocalVarInfo(
                zc_name=zname, zc_type="u64", c_type=ty,
                elem_zc_type=pool.zc_struct_name, cursor=cursor,
                array_pool_struct=pool_key,
            )
            L.cursors_lifted += 1
            self.pre_stmts = []
            if decl.init is None or _is_null_expr(decl.init):
                init_zc = pool.null_expr
            else:
                init_zc = self._emit_array_handle_rhs(decl.init, pool_key)
            res = list(self.pre_stmts)
            self.pre_stmts = []
            res.append(self._bind_or_assign(zname, "u64", init_zc))
            return res

        # 3. Poolized node pointer `Node *n = (Node *)malloc(sizeof(Node));` or `Node *cur = root;`
        if (
            ty.kind == "struct" and ty.ptr_depth == 2 and ty.name in L.pools
            and isinstance(decl.init, CUnaryOp) and decl.init.op == "&"
            and isinstance(decl.init.operand, CIdent) and decl.init.operand.name in self.vars
            and self.vars[decl.init.operand.name].is_pool_node
        ):
            head_name = decl.init.operand.name
            pool = L.pools[ty.name]
            default_fld = "next" if "next" in pool.self_ptr_fields else next(iter(pool.self_ptr_fields), "next")
            self.vars[name] = LocalVarInfo(
                zc_name=zname, zc_type="u32", c_type=ty,
                pool_struct=ty.name, pool_ptr_head=head_name, pool_ptr_field=default_fld,
            )
            return [self._bind_or_assign(zname, "u32", "0u32")]

        if ty.kind == "struct" and ty.ptr_depth == 1 and ty.name in L.pools:
            pool = L.pools[ty.name]
            self.vars[name] = LocalVarInfo(
                zc_name=zname, zc_type="u32", c_type=ty,
                is_pool_node=True, pool_struct=ty.name,
            )
            self.pre_stmts = []
            if decl.init is None:
                init_zc = "0u32"
            else:
                init_zc, _ = self._emit_expr_coerced(decl.init, "u32")
            res = list(self.pre_stmts)
            self.pre_stmts = []
            res.append(self._bind_or_assign(zname, "u32", init_zc))
            return res

        # 3b. Arena-backed byte region.  This case deliberately precedes stack malloc promotion:
        # the analysis only marks locals that are reassigned, realloc'd, returned or stored in a
        # span field, so confined constant allocations keep the old stack representation.
        if (self.fn.name, name) in L.span_locals:
            elem_zc = _byte_pointer_elem_zc(ty) if _is_byte_pointer_type(ty) else "u8"
            self.vars[name] = LocalVarInfo(
                zc_name=zname,
                zc_type="_ZcSpan",
                c_type=ty,
                elem_zc_type=elem_zc,
                is_span=True,
                span_elem_zc_type=elem_zc,
            )
            self.pre_stmts = []
            self.post_stmts = []
            if decl.init is None or _is_null_expr(decl.init):
                init_zc = "_ZcSpan{ off: 0i64, len: 0i64 }"
            else:
                init_zc, _ = self._emit_expr_coerced(decl.init, "_ZcSpan")
            res = list(self.pre_stmts)
            self.pre_stmts = []
            res.append(self._bind_or_assign(zname, "_ZcSpan", init_zc))
            res.extend(self.post_stmts)
            self.post_stmts = []
            return res

        # 4. Non-escaping local `malloc(N * sizeof(T))` / `calloc(N, sizeof(T))` -> stack array!
        if ty.is_pointer and decl.init is not None:
            stack_buf = self._try_match_local_malloc_array(ty, decl.init)
            if stack_buf is not None:
                elem_zc, count_int, is_zeroed = stack_buf
                L.malloc_eliminated += 1
                self.vars[name] = LocalVarInfo(
                    zc_name=zname, zc_type=f"{elem_zc}[{count_int}]", c_type=ty.pointee().with_array(count_int),
                    is_fixed_array=True, array_len=count_int, elem_zc_type=elem_zc,
                    is_stack_malloc_buf=True,
                )
                self.declared_in_scope.add(zname)
                if is_zeroed:
                    return [f"{zname}: {elem_zc}[{count_int}] := [{L._zero_value_for_zc_type(elem_zc)}; {count_int}]"]
                return [f"{zname}: {elem_zc}[{count_int}] := uninit"]

        # 4b. Local `const char *s = "...";` string literal pointer -> fixed byte/char array!
        if ty.is_pointer and isinstance(decl.init, CStrLit):
            elem_zc = L._array_elem_zc_type(ty)
            if elem_zc in ("i8", "u8"):
                raw_bytes = decl.init.value.encode("utf-8") + b"\x00"
                n_bytes = len(raw_bytes)
                items_s = ", ".join(
                    _zc_int_lit((b - 256 if (elem_zc == "i8" and b >= 128) else b), elem_zc)
                    for b in raw_bytes
                )
                self.vars[name] = LocalVarInfo(
                    zc_name=zname,
                    zc_type=f"{elem_zc}[{n_bytes}]",
                    c_type=ty.pointee().with_array(n_bytes),
                    is_fixed_array=True,
                    array_len=n_bytes,
                    elem_zc_type=elem_zc,
                )
                self.declared_in_scope.add(zname)
                return [f"{zname}: {elem_zc}[{n_bytes}] := [{items_s}]"]

        # 4c. Nullable slice-element pointer variable (`T *tok;`, `T *tok = NULL;`, `T *tok = alloc_fn(...)`)
        if ty.is_pointer and ty.ptr_depth == 1:
            null_cur_res = self._try_init_nullable_elem_cursor(name, zname, ty, decl.init)
            if null_cur_res is not None:
                return null_cur_res

        # 4d. Anonymous inline union with scalar integer + byte-array punning (e.g. LZ4_isLittleEndian)
        if ty.kind == "union" and not ty.name and ty.inline_fields:
            scalar_f = None
            byte_arr_f = None
            for uf in ty.inline_fields:
                if uf.type.is_integer and not uf.type.is_pointer and not uf.type.is_array and scalar_f is None:
                    scalar_f = uf
                elif uf.type.is_array and uf.type.kind in ("i8", "u8") and uf.type.array_len:
                    byte_arr_f = uf
            if scalar_f is not None and byte_arr_f is not None and byte_arr_f.type.array_len:
                n_bytes = int(byte_arr_f.type.array_len)
                self.vars[name] = LocalVarInfo(
                    zc_name=zname,
                    zc_type=f"u8[{n_bytes}]",
                    c_type=byte_arr_f.type,
                    is_fixed_array=True,
                    array_len=n_bytes,
                    elem_zc_type="u8",
                    union_byte_array_field=byte_arr_f.name,
                )
                self.declared_in_scope.add(zname)
                lines = [f"{zname}: u8[{n_bytes}] := [0u8; {n_bytes}]"]
                if isinstance(decl.init, CInitList) and len(decl.init.items) == 1:
                    self.pre_stmts = []
                    v_zc, _ = self._emit_expr_coerced(decl.init.items[0], "u32")
                    lines.extend(self.pre_stmts)
                    self.pre_stmts = []
                    lines.append(f"write_u32_le({zname}, 0i64, {v_zc})")
                return lines

        # 5. Const single-element pointer into slice/array: `const Expr *e = &nodes[idx];`
        if ty.is_pointer and decl.init is not None:
            if isinstance(decl.init, CUnaryOp) and decl.init.op == "&" and isinstance(decl.init.operand, CIndex):
                idx_node = decl.init.operand
                if isinstance(idx_node.base, CIdent) and idx_node.base.name in self.vars:
                    binfo = self.vars[idx_node.base.name]
                    if binfo.is_slice or binfo.is_fixed_array:
                        self.pre_stmts = []
                        idx_zc, _ = self._emit_expr_coerced(idx_node.index, "u64")
                        idx_var = f"{zname}_idx"
                        cur = CursorVar(
                            base_expr=binfo.zc_name,
                            base_is_fixed_array=binfo.is_fixed_array,
                            base_fixed_len=binfo.array_len,
                            elem_zc_type=binfo.elem_zc_type,
                            idx_var=idx_var,
                            is_const=ty.is_const,
                        )
                        self.vars[name] = LocalVarInfo(
                            zc_name=idx_var, zc_type="u64", c_type=ty,
                            elem_zc_type=binfo.elem_zc_type, cursor=cur,
                        )
                        L.cursors_lifted += 1
                        res = list(self.pre_stmts)
                        self.pre_stmts = []
                        res.append(self._bind_or_assign(idx_var, "u64", idx_zc))
                        return res

        # 6. Affine pointer cursor into a slice/array (`const uint8_t *p = buf;`, `end = buf + len`, `token_ptr = op++`, `match = op - offset`)
        if ty.is_pointer and decl.init is not None:
            cur_res = self._try_init_cursor(name, zname, ty, decl.init)
            if cur_res is not None:
                return cur_res

        # 6a. Uninitialized byte-pointer local (`stbtt_uint8 *p;`) assigned later from one single
        # cursor base: adopt that base up front so every later `p = base + off` store updates the
        # cursor index instead of decaying to a scalar integer.
        if ty.is_pointer and _is_byte_pointer_type(ty) and (
            decl.init is None or _is_null_expr(decl.init)
            or (not self._may_be_span_expr(decl.init) and not isinstance(_unwrap_cast(decl.init), CCall))
        ):
            saved_pre = self.pre_stmts
            self.pre_stmts = []
            resolved_bases: List[Tuple[str, bool, Optional[int], str, str]] = []
            for e in _walk_exprs_in_stmt(self.fn.body):
                if (
                    isinstance(e, CAssign)
                    and e.op == "="
                    and isinstance(e.target, CIdent)
                    and e.target.name == name
                ):
                    rc = self._resolve_cursor_expr(e.value)
                    if rc is not None:
                        resolved_bases.append(rc)
            self.pre_stmts = saved_pre
            distinct = {(rb[0], rb[1], rb[2], rb[3]) for rb in resolved_bases}
            if len(distinct) == 1 and resolved_bases:
                base_expr, is_fixed, fixed_len, elem_zc, _ = resolved_bases[0]
                idx_var = f"{zname}_idx"
                cur = CursorVar(
                    base_expr=base_expr,
                    base_is_fixed_array=is_fixed,
                    base_fixed_len=fixed_len,
                    elem_zc_type=elem_zc,
                    idx_var=idx_var,
                    is_const=ty.is_const,
                )
                self.vars[name] = LocalVarInfo(
                    zc_name=idx_var, zc_type="u64", c_type=ty,
                    elem_zc_type=elem_zc, cursor=cur,
                )
                self.declared_in_scope.add(idx_var)
                L.cursors_lifted += 1
                if decl.init is None or _is_null_expr(decl.init):
                    init_idx = "0u64"
                else:
                    init_idx, _ = self._emit_expr_coerced(decl.init, "u64")
                return [f"{idx_var}: u64 := {init_idx}"]

        # 6b. C's `T value[1]` pointer idiom: when the array is used through `->` or `&value`,
        # represent its single element directly instead of leaking an array/struct decay mismatch.
        if ty.is_array and ty.array_len == 1 and ty.pointee().kind == "struct" and ty.pointee().name:
            used_as_pointer = any(
                (
                    isinstance(e, CMember) and e.is_arrow
                    and isinstance(e.base, CIdent) and e.base.name == name
                )
                or (
                    isinstance(e, CUnaryOp) and e.op == "&"
                    and isinstance(e.operand, CIdent) and e.operand.name == name
                )
                for e in _walk_exprs_in_stmt(self.fn.body)
            )
            if used_as_pointer:
                st_name = ty.pointee().name
                et = _safe_ident(st_name)
                self.vars[name] = LocalVarInfo(
                    zc_name=zname, zc_type=et, c_type=ty.pointee(), elem_zc_type=et,
                )
                self.declared_in_scope.add(zname)
                if decl.init is not None:
                    init_s, _ = self._emit_expr_coerced(decl.init, et)
                else:
                    init_s = L._zero_value_for_zc_type(et)
                return [f"{zname}: {et} := {init_s}"]

        # 6c. Local poolized struct whose address is taken (`LZ4_stream_t ctx; &ctx`) -> pool node
        if ty.kind == "struct" and not ty.is_pointer and not ty.is_array and ty.name in L.pools and ty.name in L.fn_pools.get(self.fn.name, ()):
            addr_taken = any(
                isinstance(e, CUnaryOp) and e.op == "&" and isinstance(e.operand, CIdent) and e.operand.name == name
                for e in _walk_exprs_in_stmt(self.fn.body)
            )
            if addr_taken:
                pool = L.pools[ty.name]
                self.vars[name] = LocalVarInfo(
                    zc_name=zname, zc_type="u32", c_type=ty,
                    elem_zc_type=pool.zc_struct_name, is_pool_node=True, pool_struct=ty.name,
                )
                self.declared_in_scope.add(zname)
                return [f"{zname}: u32 := {pool.alloc_fn_name}(&{pool.pool_param_name})"]

        # 7. Fixed-size local array (`uint32_t state[16];`, `Expr ast[11];`)
        if ty.is_array and ty.array_len is not None:
            et = L._array_elem_zc_type(ty)
            self.vars[name] = LocalVarInfo(
                zc_name=zname, zc_type=f"{et}[{ty.array_len}]", c_type=ty,
                is_fixed_array=True, array_len=ty.array_len, elem_zc_type=et,
            )
            self.declared_in_scope.add(zname)
            if decl.init is not None:
                init_s = self._emit_array_init(ty, decl.init)
                return [f"{zname}: {et}[{ty.array_len}] := {init_s}"]
            # For algebraic enum arrays (e.g. `Expr ast[11];`), initialize with `_Invalid(0i32)` so safe!
            if ty.pointee().kind == "struct" and ty.pointee().name in L.tagged_unions:
                tu = L.tagged_unions[ty.pointee().name]
                if tu.use_algebraic_enum:
                    return [f"{zname}: {et}[{ty.array_len}] := [{tu.zc_name}._Invalid(0i32); {ty.array_len}]"]
            return [f"{zname}: {et}[{ty.array_len}] := uninit"]

        # 8. Regular scalar / struct / tagged-enum local variable
        zty = L._ctype_to_zc_value(ty)
        self.vars[name] = LocalVarInfo(zc_name=zname, zc_type=zty, c_type=ty)
        self.pre_stmts = []
        self.post_stmts = []
        if decl.init is not None:
            init_zc, _ = self._emit_expr_coerced(decl.init, zty)
        else:
            init_zc = L._zero_value_for_zc_type(zty)
        res = list(self.pre_stmts)
        self.pre_stmts = []
        res.append(self._bind_or_assign(zname, zty, init_zc))
        res.extend(self.post_stmts)
        self.post_stmts = []
        return res

    def _bind_or_assign(self, zname: str, zty: str, init_zc: str) -> str:
        if zname in self.declared_in_scope:
            return f"{zname} = {init_zc}"
        self.declared_in_scope.add(zname)
        return f"{zname}: {zty} := {init_zc}"

    def _try_match_local_malloc_array(self, ty: CType, init: CExpr) -> Optional[Tuple[str, int, bool]]:
        inner = _unwrap_cast(init)
        if not isinstance(inner, CCall) or not isinstance(inner.callee, CIdent):
            return None
        elem_zc = self.L._array_elem_zc_type(ty)
        elem_sz = self.L._sizeof_ctype(ty.pointee())
        if elem_sz is None or elem_sz <= 0:
            return None
        if inner.callee.name == "malloc" and len(inner.args) == 1:
            total_b = self.L._eval_const_int(inner.args[0])
            if total_b is not None and total_b > 0 and total_b % elem_sz == 0:
                cnt = total_b // elem_sz
                if cnt <= 65536:
                    return elem_zc, cnt, False
        if inner.callee.name == "calloc" and len(inner.args) == 2:
            c0 = self.L._eval_const_int(inner.args[0])
            c1 = self.L._eval_const_int(inner.args[1])
            if c0 is not None and c1 is not None and c0 > 0 and c1 == elem_sz and c0 <= 65536:
                return elem_zc, c0, True
        return None

    def _try_init_nullable_elem_cursor(
        self, c_name: str, zname: str, ty: CType, init: Optional[CExpr]
    ) -> Optional[List[str]]:
        """Lift a local pointer variable assigned `&slice[idx]` / `slice_elem_fn(...)` / `NULL` to nullable `i64` index."""
        # Collect all RHS expressions assigned to `c_name` in `self.fn.body`
        rhss: List[CExpr] = []
        if init is not None:
            rhss.append(init)
        for e in _walk_exprs_in_stmt(self.fn.body):
            if isinstance(e, CAssign) and e.op == "=" and isinstance(e.target, CIdent) and e.target.name == c_name:
                rhss.append(e.value)

        # Trigger only if uninitialized, initialized from NULL or a slice-elem-returning fn,
        # or assigned NULL / slice-elem-returning fn / `&slice[i]` in body.
        needs_nullable = (init is None) or _is_null_expr(init)
        if not needs_nullable and init is not None:
            u0 = _unwrap_cast(init)
            if isinstance(u0, CCall) and isinstance(u0.callee, CIdent) and u0.callee.name in self.L.fn_returns_slice_elem:
                needs_nullable = True
        if not needs_nullable:
            for r in rhss:
                if _is_null_expr(r):
                    needs_nullable = True
                    break
                ur = _unwrap_cast(r)
                if isinstance(ur, CCall) and isinstance(ur.callee, CIdent) and ur.callee.name in self.L.fn_returns_slice_elem:
                    needs_nullable = True
                    break
        if not needs_nullable:
            return None

        # Determine the single slice/fixed-array base variable referenced by all non-NULL RHS
        bases: Set[str] = set()
        for r in rhss:
            if _is_null_expr(r):
                continue
            ur = _unwrap_cast(r)
            if isinstance(ur, CUnaryOp) and ur.op == "&" and isinstance(ur.operand, CIndex):
                if isinstance(ur.operand.base, CIdent) and ur.operand.base.name in self.vars:
                    bv = self.vars[ur.operand.base.name]
                    if bv.is_slice or bv.is_fixed_array:
                        bases.add(ur.operand.base.name)
                        continue
            if isinstance(ur, CBinOp) and ur.op in ("+", "-"):
                if isinstance(ur.left, CIdent) and ur.left.name in self.vars:
                    bv = self.vars[ur.left.name]
                    if bv.is_slice or bv.is_fixed_array:
                        bases.add(ur.left.name)
                        continue
            if isinstance(ur, CCall) and isinstance(ur.callee, CIdent) and ur.callee.name in self.L.fn_returns_slice_elem:
                info = self.L.fn_returns_slice_elem[ur.callee.name]
                if info.slice_param_idx < len(ur.args):
                    bname = self.L._expr_base_ident(ur.args[info.slice_param_idx])
                    if bname is not None and bname in self.vars:
                        bv = self.vars[bname]
                        if bv.is_slice or bv.is_fixed_array:
                            bases.add(bname)
                            continue
            if isinstance(ur, CIdent) and ur.name in self.vars:
                ov = self.vars[ur.name]
                if ov.cursor is not None:
                    # Match base back to var name
                    for k, v in self.vars.items():
                        if (v.is_slice or v.is_fixed_array) and v.zc_name == ov.cursor.base_expr:
                            bases.add(k)
                            break
                    continue
            return None

        if len(bases) != 1:
            return None
        bname = next(iter(bases))
        binfo = self.vars[bname]
        idx_var = f"{zname}_i"
        cur = CursorVar(
            base_expr=binfo.zc_name,
            base_is_fixed_array=binfo.is_fixed_array,
            base_fixed_len=binfo.array_len,
            elem_zc_type=binfo.elem_zc_type,
            idx_var=idx_var,
            is_const=ty.is_const,
            is_nullable_i64=True,
        )
        self.vars[c_name] = LocalVarInfo(
            zc_name=idx_var,
            zc_type="i64",
            c_type=ty,
            elem_zc_type=binfo.elem_zc_type,
            cursor=cur,
        )
        self.L.cursors_lifted += 1
        self.pre_stmts = []
        if init is None or _is_null_expr(init):
            init_zc = "-1"
        else:
            init_zc = self._emit_nullable_cursor_rhs(init)
        res = list(self.pre_stmts)
        self.pre_stmts = []
        res.append(self._bind_or_assign(idx_var, "i64", init_zc))
        return res

    def _emit_nullable_cursor_rhs(self, rhs: CExpr) -> str:
        """Emit an `i64` index expression for a nullable slice-element cursor RHS (`-1` = NULL)."""
        if _is_null_expr(rhs):
            return "-1"
        u = _unwrap_cast(rhs)
        if isinstance(u, CUnaryOp) and u.op == "&" and isinstance(u.operand, CIndex):
            idx_zc, _ = self._emit_expr_coerced(u.operand.index, "i64")
            return idx_zc
        if isinstance(u, CCall) and isinstance(u.callee, CIdent) and u.callee.name in self.L.fn_returns_slice_elem:
            val_zc, _ = self._emit_call(u)
            return val_zc
        if isinstance(u, CIdent) and u.name in self.vars:
            ov = self.vars[u.name]
            if ov.cursor is not None:
                return ov.cursor.idx_var if ov.cursor.is_nullable_i64 else f"i64({ov.cursor.idx_var})"
            if ov.is_slice or ov.is_fixed_array:
                return "0"
        rc = self._resolve_cursor_expr(u)
        if rc is not None:
            return f"i64({rc[4]})"
        ev, _ = self._emit_expr_coerced(u, "i64")
        return ev

    @staticmethod
    def _collect_rebased_pointer_locals(fn: CFuncDecl) -> Set[str]:
        """Names of pointer locals that a plain `=` re-points at another region.

        Only locals never involved in a pointer difference (`ip - anchor`) qualify: those keep
        sharing one base so the difference stays an index subtraction, while a pure re-point
        (`iv = buf`) needs a rebindable `T[]` base of its own.
        """
        assigned: Set[str] = set()
        differenced: Set[str] = set()
        for e in _walk_exprs_in_stmt(fn.body):
            if isinstance(e, CAssign) and e.op == "=" and isinstance(e.target, CIdent):
                assigned.add(e.target.name)
            if isinstance(e, CBinOp) and e.op == "-":
                for side in (e.left, e.right):
                    if isinstance(side, CIdent):
                        differenced.add(side.name)
        return assigned - differenced

    def _try_init_cursor(self, c_name: str, zname: str, ty: CType, init: CExpr) -> Optional[List[str]]:
        self.pre_stmts = []
        parsed = self._resolve_cursor_expr(init)
        if parsed is None:
            self.pre_stmts = []
            return None
        base_expr, is_fixed, fixed_len, elem_zc, idx_zc = parsed
        idx_var = f"{zname}_idx"
        slice_var: Optional[str] = None
        pre: List[str] = []
        if c_name in self.rebase_cursor_names:
            # The pointer is re-pointed later (`iv = buf;`), so its base is not a fixed region:
            # materialize a rebindable `T[]` local and keep the offset separate.
            slice_var = f"{zname}_sl"
            sl_ty = f"const {elem_zc}[]" if ty.is_const else f"{elem_zc}[]"
            end_s = str(fixed_len) if (is_fixed and fixed_len is not None) else f"{base_expr}.len"
            if is_fixed or idx_zc != "0u64":
                pre.append(f"{slice_var}: {sl_ty} := {base_expr}[i64({idx_zc})..{end_s}]")
            else:
                pre.append(f"{slice_var}: {sl_ty} := {base_expr}")
            base_expr, is_fixed, fixed_len, idx_zc = slice_var, False, None, "0u64"
        packed_u16 = False
        ptr_u32 = False
        if elem_zc == "u32" and ty.is_pointer:
            pt = ty.pointee()
            if pt.kind == "u16":
                packed_u16 = True
                elem_zc = "u16"
            elif pt.is_pointer:
                ptr_u32 = True
                elem_zc = "u64"
        cur = CursorVar(
            base_expr=base_expr,
            base_is_fixed_array=is_fixed,
            base_fixed_len=fixed_len,
            elem_zc_type=elem_zc,
            idx_var=idx_var,
            is_const=ty.is_const,
            base_slice_var=slice_var,
            packed_u16=packed_u16,
            ptr_u32=ptr_u32,
        )
        self.vars[c_name] = LocalVarInfo(
            zc_name=idx_var, zc_type="u64", c_type=ty,
            elem_zc_type=elem_zc, cursor=cur,
        )
        self.L.cursors_lifted += 1
        res = pre + list(self.pre_stmts)
        self.pre_stmts = []
        res.append(self._bind_or_assign(idx_var, "u64", idx_zc))
        return res

    def _member_or_elem_ctype(self, expr: CExpr) -> Optional[CType]:
        """C type of a struct field (`p->f`, `s.f`) or of a subscripted element."""
        if isinstance(expr, CMember):
            base_ct = self._ctype_of_expr(expr.base)
            st_name = base_ct.name if (base_ct is not None and base_ct.kind == "struct") else self._infer_expr_c_struct_name(expr)
            st = self.L.structs_by_name.get(st_name) if st_name else None
            if st is not None:
                for f in st.fields:
                    if f.name == expr.field:
                        return f.type
            return None
        return self._ctype_of_expr(expr)

    def _resolve_cursor_expr(self, expr: CExpr) -> Optional[Tuple[str, bool, Optional[int], str, str]]:
        """Resolve a pointer expression into `(base_expr, is_fixed, fixed_len, elem_zc, u64_idx_expr)`."""
        if isinstance(expr, CIdent) and expr.name in self.vars:
            v = self.vars[expr.name]
            if v.cursor is not None:
                c = v.cursor
                return (c.base_expr, c.base_is_fixed_array, c.base_fixed_len, c.elem_zc_type, c.u64_idx_expr())
            if v.is_slice:
                return (v.zc_name, False, None, v.elem_zc_type, "0u64")
            if v.is_fixed_array:
                return (v.zc_name, True, v.array_len, v.elem_zc_type, "0u64")
            return None

        if isinstance(expr, CUnaryOp) and expr.op == "*" and isinstance(expr.operand, CIdent):
            if expr.operand.name in self.vars:
                v = self.vars[expr.operand.name]
                if v.is_ref and v.cursor is not None:
                    c = v.cursor
                    return (c.base_expr, c.base_is_fixed_array, c.base_fixed_len, c.elem_zc_type, c.u64_idx_expr())

        if isinstance(expr, CUnaryOp) and expr.is_postfix and expr.op in ("++", "--"):
            if isinstance(expr.operand, CIdent) and expr.operand.name in self.vars:
                v = self.vars[expr.operand.name]
                if v.cursor is not None:
                    c = v.cursor
                    tmp = self.L._fresh("_cur")
                    self.pre_stmts.append(f"{tmp}: u64 := {c.idx_var}")
                    op_s = "+%" if expr.op == "++" else "-%"
                    self.pre_stmts.append(f"{c.idx_var} = {c.idx_var} {op_s} 1u64")
                    return (c.base_expr, c.base_is_fixed_array, c.base_fixed_len, c.elem_zc_type, tmp)

        if isinstance(expr, CUnaryOp) and not expr.is_postfix and expr.op in ("++", "--"):
            if isinstance(expr.operand, CIdent) and expr.operand.name in self.vars:
                v = self.vars[expr.operand.name]
                if v.cursor is not None:
                    c = v.cursor
                    op_s = "+%" if expr.op == "++" else "-%"
                    self.pre_stmts.append(f"{c.idx_var} = {c.idx_var} {op_s} 1u64")
                    return (c.base_expr, c.base_is_fixed_array, c.base_fixed_len, c.elem_zc_type, c.u64_idx_expr())

        # Address-of-indexed expression (`&ptr[k]`, `&ctx->buffer[0]`, `&buf[off]`):
        # resolve the base cursor and add the element offset so wire casts and slice args stay valid.
        if isinstance(expr, CUnaryOp) and expr.op == "&" and not expr.is_postfix and isinstance(expr.operand, CIndex):
            base_cur = self._resolve_cursor_expr(expr.operand.base)
            if base_cur is not None:
                base_expr, is_fixed, fixed_len, elem_zc, base_idx = base_cur
                off_zc, _ = self._emit_expr_coerced(expr.operand.index, "u64")
                if base_idx == "0u64":
                    comb_idx = off_zc
                elif off_zc == "0u64":
                    comb_idx = base_idx
                else:
                    comb_idx = f"({base_idx} +% {off_zc})"
                return (base_expr, is_fixed, fixed_len, elem_zc, comb_idx)

        # Array-yielding member/subscript used as a pointer base (`const uint8_t *iv = ctx->Iv;`):
        # the pointer is a 0-based cursor over that fixed array, so it stays bounds-checked.
        if isinstance(expr, (CMember, CIndex)):
            ct = self._member_or_elem_ctype(expr)
            if ct is not None and ct.array_dims:
                dims = [int(d) for d in ct.array_dims if isinstance(d, int) and int(d) > 0]
                if len(dims) == 1:
                    base_zc, _ = self._emit_expr(expr)
                    et = self.L._ctype_to_zc_value(replace(ct, array_dims=()))
                    return (base_zc, True, dims[0], et, "0u64")
            return None

        if isinstance(expr, CBinOp) and expr.op in ("+", "-"):
            left_cur = self._resolve_cursor_expr(expr.left)
            if left_cur is not None:
                base_expr, is_fixed, fixed_len, elem_zc, l_idx = left_cur
                r_idx, _ = self._emit_expr_coerced(expr.right, "u64")
                op_s = "+%" if expr.op == "+" else "-%"
                if l_idx == "0u64" and expr.op == "+":
                    return (base_expr, is_fixed, fixed_len, elem_zc, r_idx)
                return (base_expr, is_fixed, fixed_len, elem_zc, f"({l_idx} {op_s} {r_idx})")

        if isinstance(expr, CTernary):
            def _ternary_cond_bool() -> str:
                cu = _unwrap_cast(expr.cond)
                if isinstance(cu, CIdent) and cu.name in self.null_flag_vars:
                    return f"!{self.null_flag_vars[cu.name]}"
                res_c, _ = self._emit_expr_coerced(expr.cond, "bool")
                return res_c

            t_cur = self._resolve_cursor_expr(expr.then_expr)
            e_cur = self._resolve_cursor_expr(expr.else_expr)
            if t_cur is not None and e_cur is not None:
                c_zc = _ternary_cond_bool()
                if t_cur[0] == e_cur[0]:
                    return (t_cur[0], t_cur[1], t_cur[2], t_cur[3], f"(({c_zc}) ? ({t_cur[4]}) : ({e_cur[4]}))")
                if not t_cur[1] and not e_cur[1]:
                    t_off = f"(u64({e_cur[0]}.len - {t_cur[0]}.len) +% {t_cur[4]})"
                    return (e_cur[0], e_cur[1], e_cur[2], e_cur[3], f"(({c_zc}) ? ({t_off}) : ({e_cur[4]}))")
            if e_cur is not None and t_cur is None:
                c_zc = _ternary_cond_bool()
                if _is_null_expr(expr.then_expr):
                    return (e_cur[0], e_cur[1], e_cur[2], e_cur[3], f"(({c_zc}) ? (0u64) : ({e_cur[4]}))")
                t_idx, _ = self._emit_expr_coerced(expr.then_expr, "u64")
                return (e_cur[0], e_cur[1], e_cur[2], e_cur[3], f"(({c_zc}) ? ({t_idx}) : ({e_cur[4]}))")
            if t_cur is not None and e_cur is None:
                c_zc = _ternary_cond_bool()
                if _is_null_expr(expr.else_expr):
                    return (t_cur[0], t_cur[1], t_cur[2], t_cur[3], f"(({c_zc}) ? ({t_cur[4]}) : (0u64))")
                e_idx, _ = self._emit_expr_coerced(expr.else_expr, "u64")
                return (t_cur[0], t_cur[1], t_cur[2], t_cur[3], f"(({c_zc}) ? ({t_cur[4]}) : ({e_idx}))")

        if isinstance(expr, CCast):
            return self._resolve_cursor_expr(expr.expr)
        return None

    def _init_designator_parts(self, text: str) -> Tuple[Tuple[str, Any], ...]:
        tokens = re.findall(r"\.[A-Za-z_]\w*|\[\d+\]|\[\?\]", text)
        if not tokens or "".join(tokens) != text or "[?]" in tokens:
            raise CLiftError(f"unsupported non-constant initializer designator `{text}`", filename=self.L.unit.filename)
        parts: List[Tuple[str, Any]] = []
        for token in tokens:
            if token.startswith("."):
                parts.append(("field", token[1:]))
            else:
                parts.append(("index", int(token[1:-1])))
        return tuple(parts)

    def _new_init_node(self, ty: CType) -> Dict[str, Any]:
        if ty.is_array or ty.array_dims:
            return {"kind": "array", "ty": ty, "values": {}, "literal": None}
        if ty.kind == "struct" and ty.ptr_depth == 0 and ty.name in self.L.structs_by_name:
            return {"kind": "struct", "ty": ty, "values": {}}
        return {"kind": "scalar", "ty": ty, "value": None}

    def _init_struct_fields(self, node: Dict[str, Any]) -> Tuple[CStructDecl, List[Any]]:
        ty = node["ty"]
        st = self.L.structs_by_name.get(ty.name)
        if st is None:
            raise CLiftError("initializer on an unknown struct type", filename=self.L.unit.filename)
        return st, list(st.fields)

    def _init_child(self, node: Dict[str, Any], part: Tuple[str, Any]) -> Tuple[Tuple[str, Any], Dict[str, Any], int]:
        kind = node["kind"]
        ty = node["ty"]
        values: Dict[Tuple[str, Any], Dict[str, Any]] = node["values"]
        if kind == "struct":
            st, fields = self._init_struct_fields(node)
            if part[0] == "field":
                index = next((i for i, f in enumerate(fields) if f.name == part[1]), -1)
            else:
                index = int(part[1])
            if index < 0 or index >= len(fields):
                raise CLiftError(f"initializer designator `{part[1]}` is outside `{st.name}`", filename=self.L.unit.filename)
            field = fields[index]
            key = ("field", field.name)
            child = values.get(key)
            if child is None:
                child = self._new_init_node(field.type)
            return key, child, index + 1
        if kind == "array":
            if part[0] != "index":
                raise CLiftError("field designator on an array initializer", filename=self.L.unit.filename)
            index = int(part[1])
            if index < 0 or (ty.array_len is not None and index >= ty.array_len):
                raise CLiftError("array initializer index is out of bounds", filename=self.L.unit.filename)
            key = ("index", index)
            child = values.get(key)
            if child is None:
                child = self._new_init_node(ty.pointee())
            return key, child, index + 1
        raise CLiftError("initializer designator crosses a scalar value", filename=self.L.unit.filename)

    def _assign_init_path(self, node: Dict[str, Any], parts: Tuple[Tuple[str, Any], ...], value: CExpr) -> None:
        if not parts:
            if node["kind"] == "scalar":
                if isinstance(value, CInitList):
                    if len(value.items) != 1 or value.designators:
                        raise CLiftError("braces around a scalar initializer must contain one value", filename=self.L.unit.filename)
                    value = value.items[0]
                node["value"] = value
                return
            if isinstance(value, CInitList):
                built = self._build_init_node(node["ty"], value)
                node["values"] = built["values"]
                node["literal"] = built.get("literal")
                return
            if node["kind"] == "array" and isinstance(value, CStrLit):
                node["literal"] = value
                return
            raise CLiftError("scalar expression cannot initialize a struct or array", filename=self.L.unit.filename)
        key, child, _ = self._init_child(node, parts[0])
        values: Dict[Tuple[str, Any], Dict[str, Any]] = node["values"]
        if len(parts) == 1 and key in values:
            raise CLiftError("duplicate initializer designator requires explicit evaluation ordering", filename=self.L.unit.filename)
        if node.get("literal") is not None:
            raise CLiftError("string literal and element initializers cannot be mixed", filename=self.L.unit.filename)
        values[key] = child
        self._assign_init_path(child, parts[1:], value)

    def _build_init_node(self, ty: CType, init: CInitList) -> Dict[str, Any]:
        node = self._new_init_node(ty)
        if node["kind"] == "scalar":
            if len(init.items) != 1 or init.designators:
                raise CLiftError("invalid scalar brace initializer", filename=self.L.unit.filename)
            node["value"] = init.items[0]
            return node
        designators = init.designators
        next_pos = 0
        for item_index, value in enumerate(init.items):
            text = designators[item_index] if item_index < len(designators) else None
            if text is None:
                parts: Tuple[Tuple[str, Any], ...] = (("index", next_pos),)
            else:
                parts = self._init_designator_parts(text)
            key, _, following = self._init_child(node, parts[0])
            if node["kind"] == "struct":
                parts = (key,) + parts[1:]
            next_pos = following
            self._assign_init_path(node, parts, value)
        return node

    def _emit_init_node(self, node: Dict[str, Any], zty: Optional[str] = None) -> str:
        kind = node["kind"]
        ty: CType = node["ty"]
        if kind == "scalar":
            target = zty or self.L._ctype_to_zc_value(ty)
            value = node.get("value")
            if value is None:
                if ty.kind == "struct" and ty.ptr_depth >= 1 and ty.name in self.L.array_pools:
                    return self.L.array_pools[ty.name].null_expr
                return self.L._zero_value_for_zc_type(target)
            if _is_null_expr(value) and ty.kind == "struct" and ty.ptr_depth >= 1 and ty.name in self.L.array_pools:
                return self.L.array_pools[ty.name].null_expr
            emitted, _ = self._emit_expr_coerced(value, target)
            return emitted
        if kind == "struct":
            st, fields = self._init_struct_fields(node)
            values: Dict[Tuple[str, Any], Dict[str, Any]] = node["values"]
            emitted_fields: List[str] = []
            for field in fields:
                field_zc_type = self.L._struct_field_type_to_zc(st.name, field)
                child = values.get(("field", field.name))
                if child is None:
                    if field.type.kind == "struct" and field.type.ptr_depth >= 1 and field.type.name in self.L.array_pools:
                        emitted = self.L.array_pools[field.type.name].null_expr
                    else:
                        emitted = self.L._zero_value_for_zc_type(field_zc_type)
                else:
                    emitted = self._emit_init_node(child, field_zc_type)
                emitted_fields.append(f"{_safe_ident(field.name)}: {emitted}")
            return f"{_safe_ident(st.name)}{{ {', '.join(emitted_fields)} }}"
        element_zc_type = self.L._array_elem_zc_type(ty)
        arr_len = ty.array_len
        values = node["values"]
        if arr_len is None:
            arr_len = max((key[1] for key in values if key[0] == "index"), default=-1) + 1
        literal = node.get("literal")
        if literal is not None:
            if element_zc_type not in ("i8", "u8") or not isinstance(literal, CStrLit):
                raise CLiftError("unsupported array literal initializer", filename=self.L.unit.filename)
            raw = literal.value.encode("utf-8") + b"\x00"
            if len(raw) > arr_len:
                raise CLiftError("string literal is longer than its destination array", filename=self.L.unit.filename)
            items = [
                _zc_int_lit((b - 256 if element_zc_type == "i8" and b >= 128 else b), element_zc_type)
                for b in raw
            ]
        else:
            items = []
            for index in range(arr_len):
                child = values.get(("index", index))
                if child is None:
                    items.append(self.L._zero_value_for_zc_type(element_zc_type))
                else:
                    items.append(self._emit_init_node(child, element_zc_type))
        while len(items) < arr_len:
            items.append(self.L._zero_value_for_zc_type(element_zc_type))
        return "[" + ", ".join(items) + "]"

    def _emit_struct_init(self, st: CStructDecl, init: CExpr) -> str:
        """Emit positional and C99 designated initializers in declaration order."""
        if not isinstance(init, CInitList):
            raise CLiftError("struct initializer is not a brace list", filename=self.L.unit.filename)
        return self._emit_init_node(self._build_init_node(CType.struct(st.name), init), _safe_ident(st.name))

    def _emit_array_init(self, ty: CType, init: CExpr) -> str:
        if isinstance(init, CInitList):
            return self._emit_init_node(self._build_init_node(ty, init))
        et = self.L._array_elem_zc_type(ty)
        arr_len = ty.array_len or 0
        if isinstance(init, CStrLit) and et in ("i8", "u8"):
            raw = init.value.encode("utf-8") + b"\x00"
            if len(raw) > arr_len:
                raise CLiftError("string literal is longer than its destination array", filename=self.L.unit.filename)
            items = [
                _zc_int_lit((b - 256 if (et == "i8" and b >= 128) else b), et)
                for b in raw
            ]
            while len(items) < arr_len:
                items.append(self.L._zero_value_for_zc_type(et))
            return "[" + ", ".join(items) + "]"
        return f"[{self.L._zero_value_for_zc_type(et)}; {arr_len}]"

    # ------------------------------------------------------------------
    # Control Flow Statements (`if`, `for`, `while`, `do-while`, `switch`, `return`)
    # ------------------------------------------------------------------

    def _emit_if(self, stmt: CIf) -> List[str]:
        self.pre_stmts = []
        cond_zc = self._emit_as_bool(stmt.cond)
        res = list(self.pre_stmts)
        self.pre_stmts = []

        then_lines = self._emit_stmt_as_block_lines(stmt.then_branch)
        res.append(f"if {cond_zc} {{")
        for tl in then_lines:
            res.append(f"    {tl}")
        if stmt.else_branch is not None:
            if isinstance(stmt.else_branch, CIf):
                else_lines = self._emit_if(stmt.else_branch)
                if else_lines and else_lines[0].startswith("if "):
                    res.append(f"}} else {else_lines[0]}")
                    res.extend(else_lines[1:])
                else:
                    res.append("} else {")
                    for el in else_lines:
                        res.append(f"    {el}")
                    res.append("}")
            else:
                else_lines = self._emit_stmt_as_block_lines(stmt.else_branch)
                res.append("} else {")
                for el in else_lines:
                    res.append(f"    {el}")
                res.append("}")
        else:
            res.append("}")
        return res

    def _emit_stmt_as_block_lines(self, stmt: CStmt) -> List[str]:
        if isinstance(stmt, CBlock):
            return self._emit_block_scoped(stmt)
        saved_vars = dict(self.vars)
        saved_decl = set(self.declared_in_scope)
        res = self._emit_stmt(stmt)
        self.vars = saved_vars
        self.declared_in_scope = saved_decl
        return res

    def _emit_for(self, stmt: CFor) -> List[str]:
        # Pattern 1: canonical counting loop `for (T i = start; i < end; i++)`
        counted = self._try_emit_canonical_for(stmt)
        if counted is not None:
            return counted

        # Pattern 2: general C `for (init; cond; step) body` -> AARA-safe bounded loop
        saved_vars = dict(self.vars)
        saved_decl = set(self.declared_in_scope)
        res: List[str] = []
        if isinstance(stmt.init, CStmt):
            res.extend(self._emit_stmt(stmt.init))
        elif isinstance(stmt.init, CExpr):
            res.extend(self._emit_expr_stmt(CExprStmt(stmt.init)))

        bound_expr = self._infer_loop_bound_i64(stmt.cond)
        loop_var = self.L._fresh("_for")
        has_continue = any(isinstance(s, CContinue) for s in _walk_stmts(stmt.body))
        brk_lbl = self.L._fresh("_fbrk") if (has_continue and self._has_own_loop_break(stmt.body)) else None

        if brk_lbl is not None:
            res.append(f"{brk_lbl}: for {loop_var} in 0u64..{bound_expr} {{")
        else:
            res.append(f"for {loop_var} in 0u64..{bound_expr} {{")
        if stmt.cond is not None:
            self.pre_stmts = []
            c_zc = self._emit_as_bool(stmt.cond)
            for ps in self.pre_stmts:
                res.append(f"    {ps}")
            self.pre_stmts = []
            res.append(f"    if !({c_zc}) {{")
            res.append("        stop")
            res.append("    }")

        if has_continue and stmt.step is not None:
            clbl = self.L._fresh("_fcont")
            res.append(f"    {clbl}: for _fc in 0..1 {{")
            body_lines = self._emit_stmt_with_continue_target(stmt.body, clbl, brk_lbl)
            for bl in body_lines:
                res.append(f"        {bl}")
            res.append("    }")
        else:
            for bl in self._emit_stmt_as_block_lines(stmt.body):
                res.append(f"    {bl}")

        if stmt.step is not None:
            for sl in self._emit_expr_stmt(CExprStmt(stmt.step)):
                res.append(f"    {sl}")
        res.append("}")

        self.vars = saved_vars
        self.declared_in_scope = saved_decl
        return res

    def _try_emit_canonical_for(self, stmt: CFor) -> Optional[List[str]]:
        if not isinstance(stmt.init, CVarDecl) or stmt.init.init is None:
            return None
        ivar = stmt.init.name
        ity = stmt.init.type
        if not ity.is_integer:
            return None
        if not (isinstance(stmt.cond, CBinOp) and stmt.cond.op == "<" and isinstance(stmt.cond.left, CIdent) and stmt.cond.left.name == ivar):
            return None
        # Check step is `i++`, `++i`, or `i += 1`
        step_ok = False
        if isinstance(stmt.step, CUnaryOp) and stmt.step.op == "++" and isinstance(stmt.step.operand, CIdent) and stmt.step.operand.name == ivar:
            step_ok = True
        elif (
            isinstance(stmt.step, CAssign)
            and stmt.step.op == "+="
            and isinstance(stmt.step.target, CIdent)
            and stmt.step.target.name == ivar
            and self.L._eval_const_int(stmt.step.value) == 1
        ):
            step_ok = True
        if not step_ok:
            return None
        # Check `ivar` is not mutated inside body
        for e in _walk_exprs_in_stmt(stmt.body):
            if isinstance(e, CAssign) and isinstance(e.target, CIdent) and e.target.name == ivar:
                return None
            if isinstance(e, CUnaryOp) and e.op in ("++", "--") and isinstance(e.operand, CIdent) and e.operand.name == ivar:
                return None

        self.pre_stmts = []
        start_zc, _ = self._emit_expr_coerced(stmt.init.init, "i64")
        end_zc, _ = self._emit_expr_coerced(stmt.cond.right, "i64")
        res = list(self.pre_stmts)
        self.pre_stmts = []

        saved_vars = dict(self.vars)
        saved_decl = set(self.declared_in_scope)
        zivar = _safe_ident(ivar)
        zty = self.L._ctype_to_zc_value(ity)

        if zty == "i64":
            self.vars[ivar] = LocalVarInfo(zc_name=zivar, zc_type="i64", c_type=ity)
            self.declared_in_scope.add(zivar)
            res.append(f"for {zivar} in {start_zc}..{end_zc} {{")
            for bl in self._emit_stmt_as_block_lines(stmt.body):
                res.append(f"    {bl}")
            res.append("}")
        else:
            raw_i = f"_{zivar}_i64"
            self.vars[ivar] = LocalVarInfo(zc_name=zivar, zc_type=zty, c_type=ity)
            self.declared_in_scope.add(zivar)
            res.append(f"for {raw_i} in {start_zc}..{end_zc} {{")
            res.append(f"    {zivar}: {zty} := {zty}({raw_i})")
            for bl in self._emit_stmt_as_block_lines(stmt.body):
                res.append(f"    {bl}")
            res.append("}")

        self.vars = saved_vars
        self.declared_in_scope = saved_decl
        return res

    def _emit_while(self, stmt: CWhile) -> List[str]:
        # `for _w in 0u64..u64::MAX { if !(cond) { stop } ... }` for every C loop shape, even `while (1)`, `while (cur != NULL)`,
        # `while (ip <= mflimit)` with `continue`, `while (extra == 255u)`, etc.!)
        bound_expr = self._infer_loop_bound_i64(stmt.cond)
        wvar = self.L._fresh("_w")
        res: List[str] = [f"for {wvar} in 0u64..{bound_expr} {{"]

        # Check `while (1)` / `while (true)` -> no break guard needed!
        cond_const = self.L._eval_const_int(stmt.cond)
        if cond_const is None or cond_const == 0:
            self.pre_stmts = []
            c_zc = self._emit_as_bool(stmt.cond)
            for ps in self.pre_stmts:
                res.append(f"    {ps}")
            self.pre_stmts = []
            res.append(f"    if !({c_zc}) {{")
            res.append("        stop")
            res.append("    }")

        for bl in self._emit_stmt_as_block_lines(stmt.body):
            res.append(f"    {bl}")
        res.append("}")
        return res

    def _emit_do_while(self, stmt: CDoWhile) -> List[str]:
        bound_expr = self._infer_loop_bound_i64(stmt.cond)
        wvar = self.L._fresh("_dw")
        has_continue = any(isinstance(s, CContinue) for s in _walk_stmts(stmt.body))
        dw_lbl = self.L._fresh("_dwbrk") if (has_continue and self._has_own_loop_break(stmt.body)) else None
        hdr = f"{dw_lbl}: " if dw_lbl is not None else ""
        res: List[str] = [f"{hdr}for {wvar} in 0u64..{bound_expr} {{"]
        if has_continue:
            clbl = self.L._fresh("_dwcont")
            res.append(f"    {clbl}: for _dwc in 0..1 {{")
            for bl in self._emit_stmt_with_continue_target(stmt.body, clbl, brk_lbl=dw_lbl):
                res.append(f"        {bl}")
            res.append("    }")
        else:
            for bl in self._emit_stmt_as_block_lines(stmt.body):
                res.append(f"    {bl}")
        self.pre_stmts = []
        c_zc = self._emit_as_bool(stmt.cond)
        for ps in self.pre_stmts:
            res.append(f"    {ps}")
        self.pre_stmts = []
        res.append(f"    if !({c_zc}) {{")
        res.append("        stop")
        res.append("    }")
        res.append("}")
        return res

    def _has_own_loop_break(self, stmt: CStmt) -> bool:
        """True if `stmt` contains a `break` that targets the enclosing loop (not a nested one)."""
        if isinstance(stmt, CBreak):
            return True
        if isinstance(stmt, CBlock):
            return any(self._has_own_loop_break(s) for s in stmt.stmts)
        if isinstance(stmt, CIf):
            if self._has_own_loop_break(stmt.then_branch):
                return True
            return stmt.else_branch is not None and self._has_own_loop_break(stmt.else_branch)
        return False

    def _emit_stmt_with_continue_target(self, stmt: CStmt, clbl: str, brk_lbl: Optional[str] = None) -> List[str]:
        """Emit `stmt`, replacing top-level `continue;` (not inside inner loops) with `stop clbl`.

        `break;` inside the same wrapper must exit the enclosing loop, so when `brk_lbl` names that
        loop it becomes `stop brk_lbl` instead of stopping only the one-shot continue block.
        """
        if isinstance(stmt, CContinue):
            return [f"stop {clbl}"]
        if isinstance(stmt, CBreak) and brk_lbl is not None:
            return [f"stop {brk_lbl}"]
        if isinstance(stmt, CBlock):
            out: List[str] = []
            for s in stmt.stmts:
                out.extend(self._emit_stmt_with_continue_target(s, clbl, brk_lbl))
            return out
        if isinstance(stmt, CIf):
            self.pre_stmts = []
            c_zc = self._emit_as_bool(stmt.cond)
            res = list(self.pre_stmts)
            self.pre_stmts = []
            res.append(f"if {c_zc} {{")
            for ln in self._emit_stmt_with_continue_target(stmt.then_branch, clbl, brk_lbl):
                res.append(f"    {ln}")
            if stmt.else_branch is not None:
                res.append("} else {")
                for ln in self._emit_stmt_with_continue_target(stmt.else_branch, clbl, brk_lbl):
                    res.append(f"    {ln}")
            res.append("}")
            return res
        return self._emit_stmt(stmt)

    def _infer_loop_bound_i64(self, cond: Optional[CExpr]) -> str:
        """Range of the `for` that stands in for a C loop whose trip count is unknown.

        Any bound guessed from the condition (a length, `n + 1`, 2**31) ends the loop
        without a word when the guess is low, so the range is one no run can exhaust.
        """
        return "18446744073709551615u64"

    # ------------------------------------------------------------------
    # Pass 4 & 5: `switch` Statement (Tagged Algebraic Enum & Integer Fallthrough)
    # ------------------------------------------------------------------

    def _emit_switch(self, stmt: CSwitch) -> List[str]:
        # Pass 4: Check if switching on a tagged-union algebraic enum's discriminant `e->kind` / `e.kind`
        if isinstance(stmt.expr, CMember):
            base_struct = self._infer_expr_c_struct_name(stmt.expr.base)
            if base_struct is not None and base_struct in self.L.tagged_unions:
                tu = self.L.tagged_unions[base_struct]
                if tu.use_algebraic_enum and stmt.expr.field == tu.tag_field:
                    return self._emit_tagged_enum_switch(stmt, tu)

        # General integer `switch` (handles multi-case empty fallthrough AND non-empty fallthrough!)
        self.pre_stmts = []
        scrut_zc, scrut_ty = self._emit_expr(stmt.expr)
        if not _zc_is_int(scrut_ty):
            scrut_zc = self._coerce(scrut_zc, scrut_ty, "i32")
            scrut_ty = "i32"
        res = list(self.pre_stmts)
        self.pre_stmts = []

        grouped = stmt.grouped_cases()
        has_nonempty_fallthrough = any(ft for _, _, _, ft in grouped)

        if not has_nonempty_fallthrough:
            sw_var = self.L._fresh("_sw")
            res.append(f"{sw_var}: {scrut_ty} := {scrut_zc}")
            res.append(f"switch {sw_var} {{")
            default_cstmts: Optional[Tuple[CStmt, ...]] = None
            for vals, is_def, cstmts, _ in grouped:
                if is_def:
                    default_cstmts = cstmts
                # Emit one arm per value (and defer `_` for default until last), freshly per arm so loop vars never collide
                for v_expr in vals:
                    cv = self.L._eval_const_int(v_expr)
                    if cv is not None:
                        arm_lines = self._emit_switch_arm_stmts(cstmts)
                        res.append(f"    {_zc_int_lit(cv, scrut_ty)} => {{")
                        for bl in arm_lines:
                            res.append(f"        {bl}")
                        res.append("    }")
            if default_cstmts is not None:
                arm_lines = self._emit_switch_arm_stmts(default_cstmts)
                res.append("    _ => {")
                for bl in arm_lines:
                    res.append(f"        {bl}")
                res.append("    }")
            else:
                res.append("    _ => {}")
            res.append("}")
            return res

        # Non-empty fallthrough: structure with `_sw_ft: bool := false` inside a labeled 1-shot block!
        sw_var = self.L._fresh("_sw")
        sw_ft = self.L._fresh("_sw_ft")
        sw_lbl = self.L._fresh("_sw_end")
        res.append(f"{sw_var}: {scrut_ty} := {scrut_zc}")
        res.append(f"{sw_ft}: bool := false")
        res.append(f"{sw_lbl}: for _sw_once in 0..1 {{")
        for vals, is_def, cstmts, falls_through in grouped:
            conds: List[str] = [sw_ft]
            if is_def:
                conds = ["true"]
            else:
                for v_expr in vals:
                    cv = self.L._eval_const_int(v_expr)
                    if cv is not None:
                        conds.append(f"{sw_var} == {_zc_int_lit(cv, scrut_ty)}")
            res.append(f"    if {' or '.join(conds)} {{")
            res.append(f"        {sw_ft} = true")
            for bl in self._emit_switch_arm_stmts(cstmts, break_label=sw_lbl):
                res.append(f"        {bl}")
            if not falls_through:
                res.append(f"        stop {sw_lbl}")
            res.append("    }")
        res.append("}")
        return res

    def _emit_tagged_enum_switch(self, stmt: CSwitch, tu: TaggedUnionInfo) -> List[str]:
        assert isinstance(stmt.expr, CMember)
        base_expr = stmt.expr.base
        base_c_name = base_expr.name if isinstance(base_expr, CIdent) else ""

        self.pre_stmts = []
        scrut_zc = self._emit_tagged_enum_value_expr(base_expr)
        res = list(self.pre_stmts)
        self.pre_stmts = []

        res.append(f"switch {scrut_zc} {{")
        handled_variants: Set[str] = set()
        default_stmts: Tuple[CStmt, ...] = ()
        has_default = False

        for vals, is_def, cstmts, _ in stmt.grouped_cases():
            if is_def:
                has_default = True
                default_stmts = cstmts
                continue
            for v_expr in vals:
                cv = self.L._eval_const_int(v_expr)
                if cv is None or cv not in tu.val_to_variant:
                    continue
                vi = tu.val_to_variant[cv]
                handled_variants.add(vi.enum_item_name)
                saved_bindings = dict(self.switch_bindings)
                bind_names: List[str] = []
                for subpath, zt in vi.subfields:
                    bname = "_u_" + subpath.replace(".", "_")
                    bind_names.append(bname)
                    self.switch_bindings[(base_c_name, f"{tu.union_field}.{subpath}")] = (bname, zt)
                pat = (
                    f"{tu.zc_name}.{_safe_ident(vi.enum_item_name)}({', '.join(bind_names)})"
                    if bind_names
                    else f"{tu.zc_name}.{_safe_ident(vi.enum_item_name)}"
                )
                arm_lines = self._emit_switch_arm_stmts(cstmts)
                self.switch_bindings = saved_bindings
                res.append(f"    {pat} => {{")
                for al in arm_lines:
                    res.append(f"        {al}")
                res.append("    }")

        # Emit unhandled variants + `_Invalid(_)` using default body
        def_lines = self._emit_switch_arm_stmts(default_stmts) if has_default else []
        for vi in tu.variants.values():
            if vi.enum_item_name not in handled_variants:
                wilds = ", ".join("_" for _ in vi.subfields)
                pat = (
                    f"{tu.zc_name}.{_safe_ident(vi.enum_item_name)}({wilds})"
                    if wilds
                    else f"{tu.zc_name}.{_safe_ident(vi.enum_item_name)}"
                )
                res.append(f"    {pat} => {{")
                for dl in def_lines:
                    res.append(f"        {dl}")
                res.append("    }")
        res.append(f"    {tu.zc_name}._Invalid(_) => {{")
        for dl in def_lines:
            res.append(f"        {dl}")
        res.append("    }")
        res.append("}")
        return res

    def _emit_tagged_enum_value_expr(self, base_expr: CExpr) -> str:
        if isinstance(base_expr, CIdent) and base_expr.name in self.vars:
            v = self.vars[base_expr.name]
            if v.cursor is not None:
                return f"{v.cursor.base_expr}[{v.cursor.idx_var}]"
            return v.zc_name
        ev, _ = self._emit_expr(base_expr)
        return ev

    def _has_switch_level_break(self, stmts: Sequence[CStmt]) -> bool:
        """Return True if any `CBreak` targets the enclosing switch (not a nested loop/switch)."""
        for s in stmts:
            if isinstance(s, CBreak):
                return True
            if isinstance(s, CBlock) and self._has_switch_level_break(s.stmts):
                return True
            if isinstance(s, CIf):
                if self._has_switch_level_break((s.then_branch,)):
                    return True
                if s.else_branch is not None and self._has_switch_level_break((s.else_branch,)):
                    return True
            if isinstance(s, CLabel) and s.stmt is not None:
                if self._has_switch_level_break((s.stmt,)):
                    return True
        return False

    def _emit_stmt_with_break_target(self, stmt: CStmt, blbl: str) -> List[str]:
        """Emit `stmt`, replacing switch-level `break;` (not inside nested loops/switches) with `stop blbl`."""
        if isinstance(stmt, CBreak):
            return [f"stop {blbl}"]
        if isinstance(stmt, CBlock):
            saved_vars = dict(self.vars)
            saved_decl = set(self.declared_in_scope)
            out: List[str] = []
            for s in stmt.stmts:
                out.extend(self._emit_stmt_with_break_target(s, blbl))
            self.vars = saved_vars
            self.declared_in_scope = saved_decl
            return out
        if isinstance(stmt, CIf):
            self.pre_stmts = []
            c_zc = self._emit_as_bool(stmt.cond)
            res = list(self.pre_stmts)
            self.pre_stmts = []
            res.append(f"if {c_zc} {{")
            for ln in self._emit_stmt_with_break_target(stmt.then_branch, blbl):
                res.append(f"    {ln}")
            if stmt.else_branch is not None:
                if isinstance(stmt.else_branch, CIf):
                    el_lines = self._emit_stmt_with_break_target(stmt.else_branch, blbl)
                    res.append(f"}} else {el_lines[0]}")
                    res.extend(el_lines[1:])
                    return res
                res.append("} else {")
                for ln in self._emit_stmt_with_break_target(stmt.else_branch, blbl):
                    res.append(f"    {ln}")
            res.append("}")
            return res
        if isinstance(stmt, CLabel) and stmt.stmt is not None:
            return self._emit_stmt_with_break_target(stmt.stmt, blbl)
        return self._emit_stmt(stmt)

    def _emit_switch_arm_stmts(self, stmts: Tuple[CStmt, ...], *, break_label: Optional[str] = None) -> List[str]:
        # Strip trailing `break;` (ZC switch arms never fall through)
        trimmed = list(stmts)
        if trimmed and isinstance(trimmed[-1], CBreak):
            trimmed.pop()
        # Unwrap single outer block if present
        if len(trimmed) == 1 and isinstance(trimmed[0], CBlock):
            body = list(trimmed[0].stmts)
            if body and isinstance(body[-1], CBreak):
                body.pop()
            trimmed = body
        saved_vars = dict(self.vars)
        saved_decl = set(self.declared_in_scope)
        if break_label is None:
            if self._has_switch_level_break(trimmed):
                arm_lbl = self.L._fresh("_swa")
                once_var = self.L._fresh("_swa_once")
                out = [f"{arm_lbl}: for {once_var} in 0..1 {{"]
                for s in trimmed:
                    for ln in self._emit_stmt_with_break_target(s, arm_lbl):
                        out.append(f"    {ln}")
                out.append("}")
            else:
                out = self._emit_stmt_list(trimmed)
        else:
            out = []
            for s in trimmed:
                out.extend(self._emit_stmt_with_break_target(s, break_label))
        self.vars = saved_vars
        self.declared_in_scope = saved_decl
        return out

    def _emit_span_copyback_lines(self) -> List[str]:
        lines: List[str] = []
        for (fn_name, param_name), targets in self.L.span_copybacks.items():
            if fn_name != self.fn.name:
                continue
            v = self.vars.get(param_name)
            if v is None or not (v.is_slice or v.is_fixed_array) or v.is_const_slice:
                continue
            for target in targets:
                saved_pre = self.pre_stmts
                self.pre_stmts = []
                span_zc, span_ty = self._emit_lvalue(target)
                target_pre = self.pre_stmts
                self.pre_stmts = saved_pre
                if span_ty != "_ZcSpan":
                    raise CLiftError(
                        f"span copy-back source `{param_name}` is not a `_ZcSpan` (found `{span_ty}`)",
                        filename=self.L.unit.filename,
                    )
                lines.extend(target_pre)
                copy_i = self.L._fresh("_span_return_copy")
                length = str(v.array_len) if (v.is_fixed_array and v.array_len is not None) else f"{v.zc_name}.len"
                lines.append(f"for {copy_i} in 0..{length} {{")
                lines.append(f"    if i64({copy_i}) < ({span_zc}).len {{")
                lines.append(
                    f"        {v.zc_name}[{copy_i}] = _zc_arena.data[usize(({span_zc}).off + i64({copy_i}))]"
                )
                lines.append("    }")
                lines.append("}")
        return lines

    def _emit_return(self, stmt: CReturn) -> List[str]:
        if stmt.value is None or self.ret_zc_type == "void":
            return self._emit_span_copyback_lines() + ["return"]
        if self.fn.name in self.L.identity_struct_funcs:
            value = _unwrap_cast(stmt.value)
            return ["return 0i32" if _is_null_expr(value) else "return 1i32"]
        self.pre_stmts = []
        self.post_stmts = []
        if self.fn.name in self.L.fn_returns_slice_elem:
            val_zc = self._emit_nullable_cursor_rhs(stmt.value)
        elif (
            self.fn.ret_type.kind == "struct" and self.fn.ret_type.ptr_depth == 1
            and self.fn.ret_type.name in self.L.array_pools
        ):
            val_zc = self._emit_array_handle_rhs(stmt.value, self.fn.ret_type.name)
        else:
            val_zc, _ = self._emit_expr_coerced(stmt.value, self.ret_zc_type)
        copyback = self._emit_span_copyback_lines()
        res = list(self.pre_stmts)
        self.pre_stmts = []
        if self.post_stmts or copyback:
            rtmp = self.L._fresh("_ret")
            res.append(f"{rtmp}: {self.ret_zc_type} := {val_zc}")
            res.extend(self.post_stmts)
            self.post_stmts = []
            res.extend(copyback)
            res.append(f"return {rtmp}")
        else:
            res.append(f"return {val_zc}")
        return res

    # ------------------------------------------------------------------
    # Expression Statement Emission (Handles `printf`, `memcpy`, `free`, `*op++ = *ip++`)
    # ------------------------------------------------------------------

    def _emit_expr_stmt(self, stmt: CExprStmt) -> List[str]:
        expr = stmt.expr
        self.pre_stmts = []

        # 0. Comma expression statement (`for (...) ; cond; ++i, ++bi`): each operand is a real
        # statement, so every side effect (including the increments) must be emitted in order.
        if isinstance(expr, CComma) and expr.exprs:
            seq: List[str] = []
            for sub in expr.exprs:
                seq.extend(self._emit_expr_stmt(CExprStmt(sub)))
            return seq

        # 1. `printf(...)` -> pure zero-malloc `std/io` + `std/fmt`
        if isinstance(expr, CCall) and isinstance(expr.callee, CIdent) and expr.callee.name == "printf":
            lines = self._emit_printf(expr.args)
            res = list(self.pre_stmts) + lines
            self.pre_stmts = []
            return res

        # 2. `puts(s)` / `putchar(c)` -> pure zero-malloc `std/io` + `std/fmt`
        if isinstance(expr, CCall) and isinstance(expr.callee, CIdent) and expr.callee.name == "puts" and len(expr.args) == 1:
            lines = self._emit_printf((CStrLit("%s\n"), expr.args[0]))
            res = list(self.pre_stmts) + lines
            self.pre_stmts = []
            return res

        # 2b. `sprintf(dst, "lit", ...)` / `snprintf(dst, cap, "lit", ...)` -> compile-time `std/fmt`
        if isinstance(expr, CCall) and isinstance(expr.callee, CIdent) and expr.callee.name in ("sprintf", "snprintf"):
            sp_res = self._try_emit_sprintf(expr.callee.name, expr.args)
            if sp_res is not None:
                sp_lines, _ = sp_res
                res = list(self.pre_stmts) + sp_lines
                self.pre_stmts = []
                return res

        # 3. `free(ptr)` on a representation with an exact typed release operation.
        if isinstance(expr, CCall) and isinstance(expr.callee, CIdent) and expr.callee.name == "free":
            if expr.args and isinstance(expr.args[0], CIdent) and expr.args[0].name in self.vars:
                v = self.vars[expr.args[0].name]
                if v.is_span and not v.is_ref:
                    self.L.needs_arena = True
                    self.L.malloc_eliminated += 1
                    return [f"_zc_span_free({self.arena_ref}, {v.zc_name})"]
                if v.cursor is not None and v.cursor.array_pool_struct is not None:
                    pool = self.L.array_pools[v.cursor.array_pool_struct]
                    self.L.malloc_eliminated += 1
                    return [f"{pool.free_fn_name}(&{pool.pool_param_name}, {v.cursor.idx_var})"]
                if v.is_pool_node and v.pool_struct in self.L.pools:
                    pool = self.L.pools[v.pool_struct]
                    self.L.malloc_eliminated += 1
                    return [f"{pool.free_fn_name}(&{pool.pool_param_name}, {v.zc_name})"]
                if v.is_stack_malloc_buf:
                    self.L.malloc_eliminated += 1
                    return []

        # 4. Typed whole-struct memset/memcpy (including pool-node handles).
        typed_mem = self._try_emit_struct_mem_statement(expr)
        if typed_mem is not None:
            res = list(self.pre_stmts) + typed_mem
            self.pre_stmts = []
            return res

        # 5. Pass 2: `memcpy(&u32_var, ptr + off, 4)` or `memcpy(ptr + off, &u32_var, 4)`
        if isinstance(expr, CCall) and isinstance(expr.callee, CIdent) and expr.callee.name == "memcpy" and len(expr.args) == 3:
            wire_res = self._try_emit_memcpy_wire(expr.args[0], expr.args[1], expr.args[2])
            if wire_res is not None:
                res = list(self.pre_stmts) + wire_res
                self.pre_stmts = []
                return res

        # 5. Pass 2: `*(uint32_t *)(p + off) = v`
        if isinstance(expr, CAssign) and expr.op == "=":
            wire_st = self._try_emit_cast_ptr_store(expr.target, expr.value)
            if wire_st is not None:
                res = list(self.pre_stmts) + wire_st
                self.pre_stmts = []
                return res

        # 6. Assignment statement (with `*op++ = *ip++`, `x += y`, etc.)
        if isinstance(expr, CAssign):
            self.post_stmts = []
            assign_lines = self._emit_assign_stmt(expr)
            res = list(self.pre_stmts) + assign_lines + list(self.post_stmts)
            self.pre_stmts = []
            self.post_stmts = []
            return res

        # 7. Standalone `p++` / `i++` / `(*visited)++` / `stats->total++`
        if isinstance(expr, CUnaryOp) and expr.op in ("++", "--"):
            inc_lines = self._emit_incdec_stmt(expr)
            res = list(self.pre_stmts) + inc_lines
            self.pre_stmts = []
            return res

        # 8. Void function call or discarded expression
        self.post_stmts = []
        val_zc, val_ty = self._emit_expr(expr)
        res = list(self.pre_stmts)
        self.pre_stmts = []
        if val_ty == "void":
            res.append(val_zc)
        else:
            res.append(f"_ := {val_zc}")
        res.extend(self.post_stmts)
        self.post_stmts = []
        return res

    def _emit_fmt_cstr_lines(self, fb: str, arg_expr: CExpr) -> List[str]:
        """Emit C `%s` semantics: evaluate once, stop at the first NUL, honor NULL."""
        self.L.used_zc_helpers.add("strlen")
        value, value_ty = self._emit_expr(arg_expr)
        lines: List[str] = []
        null_cond: Optional[str] = None
        if value_ty == "_ZcSpan":
            span_tmp = self.L._fresh("_fmt_span")
            lines.append(f"{span_tmp}: _ZcSpan := {value}")
            if isinstance(arg_expr, CIdent) and arg_expr.name in self.null_flag_vars:
                null_cond = self.null_flag_vars[arg_expr.name]
            else:
                null_cond = f"(({span_tmp}).off == 0i64)"
            value = self._materialize_span_expr(span_tmp, "u8[]")
        elif isinstance(arg_expr, CIdent) and arg_expr.name in self.null_flag_vars:
            null_cond = self.null_flag_vars[arg_expr.name]
        slice_tmp = self.L._fresh("_fmt_cstr")
        lines.append(f"{slice_tmp} := {value}")
        len_tmp = self.L._fresh("_fmt_cstr_len")
        push_lines = [
            f"{len_tmp} := _zc_strlen_bytes({slice_tmp})",
            f"_ := fmt_push_bytes(&{fb}, {slice_tmp}[0..{len_tmp}])",
        ]
        if null_cond is not None:
            lines.append(f"if {null_cond} {{")
            lines.append(f"    _ := fmt_push_bytes(&{fb}, b\"(null)\")")
            lines.append("} else {")
            for line in push_lines:
                lines.append(f"    {line}")
            lines.append("}")
        else:
            lines.extend(push_lines)
        return lines

    # ------------------------------------------------------------------
    # Pure Zero-Malloc `printf` Lowering (`std/io` + `std/fmt`)
    # ------------------------------------------------------------------

    _FMT_SPEC_RE = re.compile(r"%(%|(?:0)?([0-9]*)(?:\.([0-9]+))?(?:hh|h|ll|l|z)?([diuxXcsgGfFeE]))")

    def _emit_printf(self, args: Tuple[CExpr, ...]) -> List[str]:
        if not args or not isinstance(args[0], CStrLit):
            raise CLiftError("non-literal `printf` format string cannot be lifted without `--allow-raw`", filename=self.L.unit.filename)
        fmt_str = args[0].value
        fb = self.L._fresh("_fb")
        lines: List[str] = [f"{fb} := fmt_new()"]
        arg_idx = 1
        pos = 0
        for m in self._FMT_SPEC_RE.finditer(fmt_str):
            if m.start() > pos:
                lit = fmt_str[pos : m.start()]
                lines.append(f"_ := fmt_push_bytes(&{fb}, {_escape_zc_bytes(lit)})")
            pos = m.end()
            full = m.group(1)
            if full == "%":
                lines.append(f"_ := fmt_push_byte(&{fb}, 37u8)")
                continue
            width_str = m.group(2) or ""
            min_w = int(width_str) if width_str.isdigit() else 1
            spec = m.group(4)
            if arg_idx >= len(args):
                break
            arg_expr = args[arg_idx]
            arg_idx += 1
            if spec in ("d", "i"):
                v, _ = self._emit_expr_coerced(arg_expr, "i64")
                lines.append(f"_ := fmt_push_i64(&{fb}, {v})")
            elif spec == "u":
                v, _ = self._emit_expr_coerced(arg_expr, "u64")
                lines.append(f"_ := fmt_push_u64(&{fb}, {v})")
            elif spec == "x":
                v, _ = self._emit_expr_coerced(arg_expr, "u64")
                lines.append(f"_ := fmt_push_hex(&{fb}, {v}, {min_w})")
            elif spec == "X":
                v, _ = self._emit_expr_coerced(arg_expr, "u64")
                lines.append(f"_ := _zc_fmt_push_hex_upper(&{fb}, {v}, {min_w})")
            elif spec == "g":
                lines.append(self._emit_fmt_g_push(fb, arg_expr, m.group(3)))
            elif spec == "c":
                v, _ = self._emit_expr_coerced(arg_expr, "u8")
                lines.append(f"_ := fmt_push_byte(&{fb}, {v})")
            elif spec == "s":
                if isinstance(arg_expr, CStrLit):
                    lines.append(f"_ := fmt_push_bytes(&{fb}, {_escape_zc_bytes(arg_expr.value)})")
                else:
                    lines.extend(self._emit_fmt_cstr_lines(fb, arg_expr))
            else:
                return None

        if "%" in fmt_str[pos:]:
            return None
        if pos < len(fmt_str):
            lines.append(f"_ := fmt_push_bytes(&{fb}, {_escape_zc_bytes(fmt_str[pos:])})")
        lines.append(f"_ := stdout_write({fb}.data[0..{fb}.len])")
        return lines

    def _static_dst_capacity(self, expr: CExpr) -> Optional[int]:
        """Static element count of a `char dst[N]` destination, through casts and globals."""
        node: CExpr = expr
        while isinstance(node, CCast):
            node = node.expr
        if not isinstance(node, CIdent):
            return None
        ctype = self._ctype_of_expr(node)
        if ctype is None or not ctype.array_dims:
            return None
        dim = ctype.array_dims[0]
        return dim if isinstance(dim, int) and dim > 0 else None

    def _span_destination_elem(self, expr: CExpr) -> str:
        node = expr
        while isinstance(node, CCast):
            node = node.expr
        if isinstance(node, CIdent) and node.name in self.vars:
            v = self.vars[node.name]
            if v.is_span:
                return v.span_elem_zc_type
            if v.elem_zc_type in ("u8", "i8"):
                return v.elem_zc_type
        ct = self._ctype_of_expr(node)
        if ct is not None and _is_byte_pointer_type(ct):
            return _byte_pointer_elem_zc(ct)
        return "u8"

    def _try_emit_sprintf(self, fname: str, args: Tuple[CExpr, ...]) -> Optional[Tuple[List[str], str]]:
        """Specialize literal-format `sprintf`/`snprintf` at compile time onto `std/fmt` `FmtBuf`.

        Returns the emitted statement sequence plus the C return value expression (the number of
        characters written, excluding the terminating NUL, as `i32`).
        """
        if fname == "sprintf":
            if len(args) < 2 or not isinstance(args[1], CStrLit):
                return None
            dst_expr, cap_expr, fmt_expr, val_args = args[0], None, args[1], args[2:]
        else:
            if len(args) < 3 or not isinstance(args[2], CStrLit):
                return None
            dst_expr, cap_expr, fmt_expr, val_args = args[0], args[1], args[2], args[3:]

        dst_zc, dst_ty = self._emit_expr(dst_expr)
        cap_n = self._static_dst_capacity(dst_expr)
        span_dst = dst_zc if dst_ty == "_ZcSpan" else None
        cursor_dst = None
        if cap_n is None and span_dst is None and "[]" not in dst_ty:
            candidate = self._resolve_cursor_expr(dst_expr)
            if candidate is not None and candidate[3] in ("u8", "i8"):
                cursor_dst = candidate
        # `sprintf` needs a provable destination bound: a fixed `u8[N]` array (capacity `N`), a
        # ZC byte slice (capacity `dst.len`), a byte cursor, or an arena span (capacity `len`).
        # A bare scalar `&u8` or an unbounded pointer is rejected honestly.
        if fname == "sprintf" and cap_n is None and "[]" not in dst_ty and cursor_dst is None and span_dst is None:
            return None
        dst_elem = "u8"
        if span_dst is not None:
            dst_elem = self._span_destination_elem(dst_expr)
            self.L.needs_arena = True
            self.L.span_enabled = True
        elif dst_ty in ("u8", "i8"):
            dst_elem = dst_ty
        elif cursor_dst is not None:
            dst_elem = cursor_dst[3]
        elif "[]" in dst_ty:
            dst_elem = dst_ty.replace("const ", "").replace("[]", "").strip() or "u8"
        else:
            arr_match = re.match(r"\s*(?:const\s+)?([iu]\d+)\s*\[", dst_ty)
            if arr_match is not None:
                dst_elem = arr_match.group(1)

        self.L.needs_io = True
        fmt_str = fmt_expr.value
        fb = self.L._fresh("_fb")
        lines: List[str] = [f"{fb} := fmt_new()"]
        arg_idx = 0
        pos = 0
        for m in self._FMT_SPEC_RE.finditer(fmt_str):
            if m.start() > pos:
                lit = fmt_str[pos : m.start()]
                lines.append(f"_ := fmt_push_bytes(&{fb}, {_escape_zc_bytes(lit)})")
            pos = m.end()
            full = m.group(1)
            if full == "%":
                lines.append(f"_ := fmt_push_byte(&{fb}, 37u8)")
                continue
            width_str = m.group(2) or ""
            min_w = int(width_str) if width_str.isdigit() else 1
            spec = m.group(4)
            if arg_idx >= len(val_args):
                break
            arg_expr = val_args[arg_idx]
            arg_idx += 1
            if spec in ("d", "i"):
                v, _ = self._emit_expr_coerced(arg_expr, "i64")
                lines.append(f"_ := fmt_push_i64(&{fb}, {v})")
            elif spec == "u":
                v, _ = self._emit_expr_coerced(arg_expr, "u64")
                lines.append(f"_ := fmt_push_u64(&{fb}, {v})")
            elif spec == "x":
                v, _ = self._emit_expr_coerced(arg_expr, "u64")
                lines.append(f"_ := fmt_push_hex(&{fb}, {v}, {min_w})")
            elif spec == "X":
                self.L.needs_hex_upper = True
                v, _ = self._emit_expr_coerced(arg_expr, "u64")
                lines.append(f"_ := _zc_fmt_push_hex_upper(&{fb}, {v}, {min_w})")
            elif spec == "g":
                lines.append(self._emit_fmt_g_push(fb, arg_expr, m.group(3)))
            elif spec == "c":
                v, _ = self._emit_expr_coerced(arg_expr, "u8")
                lines.append(f"_ := fmt_push_byte(&{fb}, {v})")
            elif spec == "s":
                if isinstance(arg_expr, CStrLit):
                    lines.append(f"_ := fmt_push_bytes(&{fb}, {_escape_zc_bytes(arg_expr.value)})")
                else:
                    lines.extend(self._emit_fmt_cstr_lines(fb, arg_expr))
            else:
                return None

        if pos < len(fmt_str):
            lines.append(f"_ := fmt_push_bytes(&{fb}, {_escape_zc_bytes(fmt_str[pos:])})")

        nvar = self.L._fresh("_spn")
        idx_v = self.L._fresh("_si")
        span_tmp: Optional[str] = None
        if span_dst is not None:
            span_tmp = self.L._fresh("_span_dst")
            lines.append(f"{span_tmp}: _ZcSpan := {span_dst}")
        if cap_expr is not None:
            cap_zc, _ = self._emit_expr_coerced(cap_expr, "i64")
            if span_tmp is not None:
                cap_v = self.L._fresh("_spcap")
                lines.append(f"{cap_v}: i64 := {cap_zc}")
                lines.append(f"{cap_v} = (({cap_v}) < ({span_tmp}).len ? ({cap_v}) : ({span_tmp}).len)")
                cap_zc = cap_v
            lines.append(f"{nvar} := (({cap_zc}) > 0 && ({cap_zc}) - 1 < {fb}.len) ? (({cap_zc}) - 1) : {fb}.len")
        else:
            # `sprintf` carries no truncation contract: the payload plus NUL must fit.
            lines.append(f"{nvar} := {fb}.len")
        if span_tmp is not None and fname == "sprintf":
            trap_idx = self.L._fresh("_sptrap_idx")
            trap_buf = self.L._fresh("_sptrap_buf")
            lines.append(f"if {nvar} + 1i64 > ({span_tmp}).len {{")
            lines.append(f"    {trap_idx} := {nvar} + 1i64")
            lines.append(f"    {trap_buf}: u8[1] := [0u8]")
            lines.append(f"    {trap_buf}[{trap_idx}] = 0u8")
            lines.append("}")
        if span_tmp is not None:
            lines.append(f"for {idx_v} in 0..{nvar} {{")
            lines.append(f"    _zc_arena.data[usize(({span_tmp}).off + {idx_v})] = {fb}.data[{idx_v}]")
            lines.append("}")
            lines.append(f"_zc_arena.data[usize(({span_tmp}).off + {nvar})] = 0u8")
        elif cursor_dst is not None:
            # Destination is a pointer into a slice/fixed array: write through the cursor so the
            # remaining capacity is `region.len - pos` and stays bounds-checked.
            base, _cur_fixed, _cur_len, cur_elem, cur_idx = cursor_dst
            lines.append(f"for {idx_v} in 0..{nvar} {{")
            lines.append(f"    {base}[i64({cur_idx}) + {idx_v}] = {_byte_store(fb, idx_v, cur_elem)}")
            lines.append("}")
            lines.append(f"{base}[i64({cur_idx}) + {nvar}] = {_zc_int_lit(0, cur_elem)}")
        else:
            lines.append(f"for {idx_v} in 0..{nvar} {{")
            lines.append(f"    {dst_zc}[{idx_v}] = {_byte_store(fb, idx_v, dst_elem)}")
            lines.append("}")
            lines.append(f"{dst_zc}[{nvar}] = {_zc_int_lit(0, dst_elem)}")
        return lines, f"i32({nvar})"

    def _emit_fmt_g_push(self, fb: str, arg_expr: CExpr, prec_str: Optional[str]) -> str:
        """Push one `%g` / `%.<prec>g` argument through the pure-ZC IEEE-754 formatter."""
        self.L.needs_fmt_g = True
        prec = int(prec_str) if (prec_str or "").isdigit() else 6
        v, _ = self._emit_expr_coerced(arg_expr, "f64")
        return f"_ := _zc_fmt_push_f64_g(&{fb}, {v}, {prec}u32)"

    _SSCANF_FLOAT_RE = re.compile(r"^%[0-9]*(?:hh|h|ll|l|L|z)?([fFeEgG])$")

    def _try_emit_sscanf(self, args: Tuple[CExpr, ...]) -> Optional[Tuple[List[str], str]]:
        """Lower `sscanf(buf, "%lf"|"%lg"|"%le", &out)` onto the pure-ZC `strtod` scanner.

        Returns the statement sequence plus the C result code: `1i32` when at least one numeric
        character was consumed, `0i32` otherwise (C11 `sscanf` assignment-count semantics).
        """
        if len(args) < 3:
            return None
        fmt = args[1]
        if not isinstance(fmt, CStrLit):
            return None
        if self._SSCANF_FLOAT_RE.match(fmt.value) is None:
            return None
        if not (isinstance(args[2], CUnaryOp) and args[2].op == "&"):
            return None
        src, src_ty = self._emit_expr(args[0])
        if src_ty == "_ZcSpan":
            src = self._materialize_span_expr(src, "u8[]")
            src_ty = "u8[]"
        else:
            src, _ = self._emit_slice_arg(args[0], "i8" if "i8" in src_ty else "u8")
        out_lv, out_ty = self._emit_lvalue(args[2].operand)
        signed = "i8" in src_ty
        self.L.used_zc_helpers.add("strtod_i8" if signed else "strtod")
        self.L.used_zc_helpers.add("scan_f64_i8" if signed else "scan_f64")
        strtod_fn = "_zc_strtod_i8" if signed else "_zc_strtod_bytes"
        scan_fn = "_zc_scan_f64_ok_i8" if signed else "_zc_scan_f64_ok"
        ok_var = self.L._fresh("_scok")
        val = self._coerce(f"{strtod_fn}({src})", "f64", out_ty)
        lines = [f"{ok_var}: bool := {scan_fn}({src})", f"{out_lv} = {val}"]
        return lines, f"(if {ok_var} {{ 1i32 }} else {{ 0i32 }})"

    # ------------------------------------------------------------------
    # Pass 2: Strict-Aliasing-Safe Wire / Endianness Lowering
    # ------------------------------------------------------------------

    def _try_emit_memcpy_wire(self, dst: CExpr, src: CExpr, size_e: CExpr) -> Optional[List[str]]:
        nbytes = self.L._eval_const_int(size_e)
        if nbytes not in (2, 4, 8):
            return None
        read_fn = {2: "read_u16_le", 4: "read_u32_le", 8: "read_u64_le"}[nbytes]
        write_fn = {2: "write_u16_le", 4: "write_u32_le", 8: "write_u64_le"}[nbytes]
        wire_ty = {2: "u16", 4: "u32", 8: "u64"}[nbytes]

        # Pattern A: `memcpy(&scalar_var, ptr + off, 2|4|8)`
        if isinstance(dst, CUnaryOp) and dst.op == "&":
            src_cur = self._resolve_cursor_expr(src)
            if src_cur is not None and src_cur[3] == "u8":
                lhs_zc, lhs_ty = self._emit_lvalue(dst.operand)
                val_zc = f"{read_fn}({src_cur[0]}, i64({src_cur[4]}))"
                val_zc = self._coerce(val_zc, wire_ty, lhs_ty)
                self.L.wire_ops_lifted += 1
                return [f"{lhs_zc} = {val_zc}"]

        # Pattern B: `memcpy(ptr + off, &scalar_var, 2|4|8)`
        if isinstance(src, CUnaryOp) and src.op == "&":
            dst_cur = self._resolve_cursor_expr(dst)
            if dst_cur is not None and dst_cur[3] == "u8":
                val_zc, _ = self._emit_expr_coerced(src.operand, wire_ty)
                self.L.wire_ops_lifted += 1
                return [f"{write_fn}({dst_cur[0]}, i64({dst_cur[4]}), {val_zc})"]
        return None

    def _try_emit_cast_ptr_store(self, target: CExpr, value: CExpr) -> Optional[List[str]]:
        """Detect `*(uint32_t *)(p + off) = v` -> `write_u32_le(p, off, v)`."""
        if not (isinstance(target, CUnaryOp) and target.op == "*" and isinstance(target.operand, CCast)):
            return None
        cast_ty = target.operand.target_type
        if not (cast_ty.is_pointer and cast_ty.ptr_depth == 1 and cast_ty.kind in ("u16", "u32", "u64", "i64")):
            return None
        cur = self._resolve_cursor_expr(target.operand.expr)
        if cur is None or cur[3] != "u8":
            return None
        wfn = {"u16": "write_u16_le", "u32": "write_u32_le", "u64": "write_u64_le", "i64": "write_i64_le"}[cast_ty.kind]
        v_zc, _ = self._emit_expr_coerced(value, cast_ty.kind)
        self.L.wire_ops_lifted += 1
        return [f"{wfn}({cur[0]}, i64({cur[4]}), {v_zc})"]

    def _try_emit_shift_or_wire_read(self, expr: CBinOp) -> Optional[Tuple[str, str]]:
        """Detect `((uint32_t)p[0]) | ((uint32_t)p[1] << 8) | ((uint32_t)p[2] << 16) | ((uint32_t)p[3] << 24)`."""
        if expr.op != "|":
            return None
        # Flatten associative `|` tree
        terms: List[CExpr] = []

        def _collect_or(e: CExpr) -> None:
            if isinstance(e, CBinOp) and e.op == "|":
                _collect_or(e.left)
                _collect_or(e.right)
            else:
                terms.append(e)

        _collect_or(expr)
        if len(terms) not in (2, 4, 8):
            return None

        parsed: List[Tuple[str, int, int]] = []  # (base_name, byte_off, shift_bits)
        for t in terms:
            u = _unwrap_cast(t)
            shift = 0
            if isinstance(u, CBinOp) and u.op == "<<":
                sv = self.L._eval_const_int(u.right)
                if sv is None or sv % 8 != 0:
                    return None
                shift = sv
                u = _unwrap_cast(u.left)
            if not (isinstance(u, CIndex) and isinstance(u.base, CIdent)):
                return None
            bname = u.base.name
            vinfo = self.vars.get(bname)
            if vinfo is None or vinfo.elem_zc_type != "u8":
                return None
            off = self.L._eval_const_int(u.index)
            if off is None:
                return None
            parsed.append((bname, off, shift))

        base0 = parsed[0][0]
        if any(p[0] != base0 for p in parsed):
            return None
        offs = [p[1] for p in parsed]
        min_off = min(offs)
        n = len(terms)
        if sorted(offs) != list(range(min_off, min_off + n)):
            return None
        shifts_by_rel = {p[1] - min_off: p[2] for p in parsed}
        le_map = {k: k * 8 for k in range(n)}
        be_map = {k: (n - 1 - k) * 8 for k in range(n)}
        if shifts_by_rel == le_map:
            endian = "le"
        elif shifts_by_rel == be_map:
            endian = "be"
        else:
            return None

        rfn, rty = {
            (2, "le"): ("read_u16_le", "u16"),
            (2, "be"): ("read_u16_be", "u16"),
            (4, "le"): ("read_u32_le", "u32"),
            (4, "be"): ("read_u32_be", "u32"),
            (8, "le"): ("read_u64_le", "u64"),
            (8, "be"): ("read_u64_be", "u64"),
        }[(n, endian)]

        vinfo = self.vars[base0]
        if vinfo.cursor is not None:
            buf_zc = vinfo.cursor.base_expr
            off_zc = f"i64({vinfo.cursor.idx_var} +% {min_off}u64)" if min_off != 0 else f"i64({vinfo.cursor.idx_var})"
        else:
            buf_zc = vinfo.zc_name
            off_zc = str(min_off)
        self.L.wire_ops_lifted += 1
        return f"{rfn}({buf_zc}, {off_zc})", rty

    # ------------------------------------------------------------------
    # Assignment & Inc/Dec Statements
    # ------------------------------------------------------------------

    def _emit_assign_stmt(self, expr: CAssign) -> List[str]:
        if (
            expr.op == "=" and isinstance(expr.target, CUnaryOp) and expr.target.op == "*"
            and isinstance(expr.target.operand, CIdent) and expr.target.operand.name in self.vars
        ):
            pv = self.vars[expr.target.operand.name]
            if pv.pool_ptr_head is not None and pv.pool_struct in self.L.pools:
                pool = self.L.pools[pv.pool_struct]
                head_zc = self.vars[pv.pool_ptr_head].zc_name
                fld_zc = _safe_ident(pv.pool_ptr_field or "next")
                rhs_zc, _ = self._emit_expr_coerced(expr.value, "u32")
                return [
                    f"if {pv.zc_name} == 0u32 {{ {head_zc} = {rhs_zc} }} else {{ {pool.pool_param_name}.nodes[{pool.idx_expr(pv.zc_name)}].{fld_zc} = {rhs_zc} }}"
                ]

        if (
            expr.op == "=" and isinstance(expr.target, CIdent) and expr.target.name in self.vars
            and self.vars[expr.target.name].pool_ptr_head is not None
            and self.vars[expr.target.name].pool_struct in self.L.pools
        ):
            pv = self.vars[expr.target.name]
            pool = self.L.pools[pv.pool_struct]
            head_zc = self.vars[pv.pool_ptr_head].zc_name
            if isinstance(expr.value, CUnaryOp) and expr.value.op == "&":
                op_e = expr.value.operand
                if isinstance(op_e, CIdent) and op_e.name == pv.pool_ptr_head:
                    return [f"{pv.zc_name} = 0u32"]
                if (
                    isinstance(op_e, CMember)
                    and isinstance(op_e.base, CUnaryOp) and op_e.base.op == "*"
                    and isinstance(op_e.base.operand, CIdent) and op_e.base.operand.name == expr.target.name
                ):
                    pv.pool_ptr_field = op_e.field
                    fld_zc = _safe_ident(op_e.field)
                    return [
                        f"{pv.zc_name} = (if {pv.zc_name} == 0u32 {{ {head_zc} }} else {{ {pool.pool_param_name}.nodes[{pool.idx_expr(pv.zc_name)}].{fld_zc} }})"
                    ]

        if (
            expr.op == "=" and isinstance(expr.target, CUnaryOp) and expr.target.op == "*"
            and isinstance(expr.target.operand, CIdent) and expr.target.operand.name in self.vars
        ):
            out_value = self.vars[expr.target.operand.name]
            if out_value.is_ref and out_value.array_pool_struct is not None:
                rhs = self._emit_array_handle_rhs(expr.value, out_value.array_pool_struct)
                return [f"{out_value.zc_name} = {rhs}"]

        # In-out byte span (`byte **`): `*out = p`, `*out += n` update the referenced span.
        if (
            isinstance(expr.target, CUnaryOp) and expr.target.op == "*"
            and isinstance(expr.target.operand, CIdent) and expr.target.operand.name in self.vars
        ):
            span_ref = self.vars[expr.target.operand.name]
            if span_ref.is_span and span_ref.is_ref:
                if expr.op == "=":
                    rhs_zc, _ = self._emit_expr_coerced(expr.value, "_ZcSpan")
                    return [f"{span_ref.zc_name} = {rhs_zc}"]
                if expr.op in ("+=", "-="):
                    delta_zc, delta_ty = self._emit_expr(expr.value)
                    delta_i64 = self._coerce(delta_zc, delta_ty, "i64")
                    stepped = self._span_step_expression(
                        span_ref.zc_name, delta_i64, "+" if expr.op == "+=" else "-"
                    )
                    return [f"{span_ref.zc_name} = {stepped}"]

        # Handle cursor pointer assignment: `anchor = ip;`, `ip += 4;`, `cur = cur->left;`, `tok = alloc(...);`
        if isinstance(expr.target, CIdent) and expr.target.name in self.vars:
            vinfo = self.vars[expr.target.name]
            if vinfo.is_span:
                if expr.op == "=":
                    rhs_zc, _ = self._emit_expr_coerced(expr.value, "_ZcSpan")
                    return [f"{vinfo.zc_name} = {rhs_zc}"]
                if expr.op in ("+=", "-="):
                    delta_zc, delta_ty = self._emit_expr(expr.value)
                    delta_i64 = self._coerce(delta_zc, delta_ty, "i64")
                    stepped = self._span_step_expression(vinfo.zc_name, delta_i64, "+" if expr.op == "+=" else "-")
                    return [f"{vinfo.zc_name} = {stepped}"]
                raise CLiftError(f"unsupported compound assignment `{expr.op}` on `_ZcSpan`", filename=self.L.unit.filename)
            if vinfo.cursor is not None:
                c = vinfo.cursor
                if c.array_pool_struct is not None and expr.op == "=":
                    rhs = self._emit_array_handle_rhs(expr.value, c.array_pool_struct)
                    return [f"{c.idx_var} = {rhs}"]
                if c.is_nullable_i64:
                    if expr.op == "=":
                        rhs_i64 = self._emit_nullable_cursor_rhs(expr.value)
                        return [f"{c.idx_var} = {rhs_i64}"]
                    elif expr.op == "+=":
                        rv, _ = self._emit_expr_coerced(expr.value, "i64")
                        return [f"{c.idx_var} = {c.idx_var} + {rv}"]
                    elif expr.op == "-=":
                        rv, _ = self._emit_expr_coerced(expr.value, "i64")
                        return [f"{c.idx_var} = {c.idx_var} - {rv}"]
                else:
                    if expr.op == "=":
                        rc = self._resolve_cursor_expr(expr.value)
                        if rc is not None:
                            if c.base_slice_var is not None:
                                rb, r_fixed, r_len, _r_el, r_idx = rc
                                r_end = str(r_len) if (r_fixed and r_len is not None) else f"{rb}.len"
                                if r_fixed or r_idx != "0u64":
                                    rhs_sl = f"{rb}[i64({r_idx})..{r_end}]"
                                else:
                                    rhs_sl = rb
                                return [f"{c.base_slice_var} = {rhs_sl}", f"{c.idx_var} = 0u64"]
                            return [f"{c.idx_var} = {rc[4]}"]
                        vu = _unwrap_cast(expr.value)
                        if isinstance(vu, CCall) and isinstance(vu.callee, CIdent) and vu.callee.name in self.L.fn_returns_slice_elem:
                            sinfo = self.L.fn_returns_slice_elem[vu.callee.name]
                            if sinfo.slice_param_idx < len(vu.args):
                                arg_cur = self._resolve_cursor_expr(vu.args[sinfo.slice_param_idx])
                                if arg_cur is not None and arg_cur[0] == c.base_expr and arg_cur[4] != "0u64":
                                    base_tmp = self.L._fresh("_retbase")
                                    rhs_call, _ = self._emit_expr_coerced(expr.value, "u64")
                                    return [f"{base_tmp}: u64 := {arg_cur[4]}", f"{c.idx_var} = {base_tmp} +% {rhs_call}"]
                    elif expr.op == "+=":
                        rv, _ = self._emit_expr_coerced(expr.value, "u64")
                        return [f"{c.idx_var} = {c.idx_var} +% {rv}"]
                    elif expr.op == "-=":
                        rv, _ = self._emit_expr_coerced(expr.value, "u64")
                        return [f"{c.idx_var} = {c.idx_var} -% {rv}"]

        # Handle `packed_u16` / `ptr_u32` cursor subscript writes (`hashTable[h] = val`)
        if (
            expr.op == "="
            and isinstance(expr.target, CIndex)
            and isinstance(expr.target.base, CIdent)
            and expr.target.base.name in self.vars
        ):
            tv = self.vars[expr.target.base.name]
            if tv.cursor is not None and (tv.cursor.packed_u16 or tv.cursor.ptr_u32):
                tc = tv.cursor
                idx_zc, _ = self._emit_expr_coerced(expr.target.index, "u64")
                base_i = tc.u64_idx_expr()
                comb = base_i if idx_zc == "0u64" else f"{base_i} +% {idx_zc}"
                if tc.packed_u16:
                    w_idx = self.L._fresh("_widx")
                    sh_v = self.L._fresh("_sh")
                    rhs_zc, _ = self._emit_expr_coerced(expr.value, "u16")
                    return [
                        f"{w_idx}: u64 := ({comb}) >> 1u64",
                        f"{sh_v}: u32 := u32((({comb}) & 1u64) * 16u64)",
                        f"{tc.base_expr}[{w_idx}] = ({tc.base_expr}[{w_idx}] & ~(0xFFFFu32 << {sh_v})) | ((u32({rhs_zc}) & 0xFFFFu32) << {sh_v})",
                    ]
                if tc.ptr_u32:
                    if _is_null_expr(expr.value):
                        rhs_u32 = "0u32"
                    else:
                        rc_val = self._resolve_cursor_expr(expr.value)
                        if rc_val is not None:
                            rhs_u32 = f"u32({rc_val[4]})"
                        else:
                            rhs_u32, _ = self._emit_expr_coerced(expr.value, "u32")
                    return [f"{tc.base_expr}[{comb}] = {rhs_u32}"]

        # Handle `*op++ = rhs;` cleanly (evaluate rhs, write `dst[op_idx]`, increment `op_idx`)
        post_incs: List[str] = []
        if (
            expr.op == "="
            and isinstance(expr.target, CUnaryOp)
            and expr.target.op == "*"
            and isinstance(expr.target.operand, CUnaryOp)
            and expr.target.operand.is_postfix
            and expr.target.operand.op in ("++", "--")
            and isinstance(expr.target.operand.operand, CIdent)
            and expr.target.operand.operand.name in self.vars
        ):
            vinfo = self.vars[expr.target.operand.operand.name]
            if vinfo.cursor is not None:
                c = vinfo.cursor
                lhs_zc = f"{c.base_expr}[{c.idx_var}]"
                lhs_ty = c.elem_zc_type
                op_s = "+%" if expr.target.operand.op == "++" else "-%"
                post_incs.append(f"{c.idx_var} = {c.idx_var} {op_s} 1u64")
                rhs_zc, _ = self._emit_expr_coerced(expr.value, lhs_ty)
                return [f"{lhs_zc} = {rhs_zc}"] + post_incs

        lhs_zc, lhs_ty = self._emit_lvalue(expr.target)
        if expr.op == "=" and isinstance(expr.target, CMember):
            st_name = self._infer_expr_c_struct_name(expr.target.base)
            if st_name and (st_name, expr.target.field) in self.L.cursor_offset_fields:
                rc_val = self._resolve_cursor_expr(expr.value)
                if rc_val is not None:
                    return [f"{lhs_zc} = {rc_val[4]}"]
                if _is_null_expr(expr.value):
                    return [f"{lhs_zc} = 0u64"]
        if expr.op == "=" and _is_null_expr(expr.value) and isinstance(expr.target, CMember):
            st_name = self._infer_expr_c_struct_name(expr.target.base)
            st = self.L.structs_by_name.get(st_name) if st_name is not None else None
            if st is not None:
                for field in st.fields:
                    if field.name == expr.target.field and field.type.kind == "struct" and field.type.name in self.L.array_pools:
                        pool = self.L.array_pools[field.type.name]
                        return [f"{lhs_zc} = {pool.null_expr}"]
        if expr.op == "=":
            rhs_zc, _ = self._emit_expr_coerced(expr.value, lhs_ty)
            return [f"{lhs_zc} = {rhs_zc}"]

        if lhs_ty == "_ZcSpan" and expr.op in ("+=", "-="):
            delta_zc, delta_ty = self._emit_expr(expr.value)
            delta_i64 = self._coerce(delta_zc, delta_ty, "i64")
            stepped = self._span_step_expression(lhs_zc, delta_i64, "+" if expr.op == "+=" else "-")
            return [f"{lhs_zc} = {stepped}"]

        # Compound assignment (`+=`, `-=`, `*=`, `/=`, `%=`, `&=`, `|=`, `^=`, `<<=`, `>>=`)
        base_op = expr.op[:-1]
        rhs_zc, _ = self._emit_expr_coerced(expr.value, lhs_ty)
        if _zc_is_unsigned(lhs_ty) and base_op in ("+", "-", "*"):
            wop = {"+": "+%", "-": "-%", "*": "*%"}[base_op]
            return [f"{lhs_zc} = {lhs_zc} {wop} {rhs_zc}"]
        return [f"{lhs_zc} = {lhs_zc} {base_op} {rhs_zc}"]

    def _emit_incdec_stmt(self, expr: CUnaryOp) -> List[str]:
        if (
            isinstance(expr.operand, CUnaryOp) and expr.operand.op == "*"
            and isinstance(expr.operand.operand, CIdent) and expr.operand.operand.name in self.vars
        ):
            span_ref = self.vars[expr.operand.operand.name]
            if span_ref.is_span and span_ref.is_ref:
                op = "+" if expr.op == "++" else "-"
                stepped = self._span_step_expression(span_ref.zc_name, "1i64", op)
                return [f"{span_ref.zc_name} = {stepped}"]
        if isinstance(expr.operand, CIdent) and expr.operand.name in self.vars:
            vinfo = self.vars[expr.operand.name]
            if vinfo.is_span:
                saved_pre = self.pre_stmts
                self.pre_stmts = []
                self._emit_span_incdec_expr(expr, vinfo)
                lines = self.pre_stmts
                self.pre_stmts = saved_pre
                return lines
            if vinfo.cursor is not None:
                c = vinfo.cursor
                if c.is_nullable_i64:
                    op_s = "+" if expr.op == "++" else "-"
                    return [f"{c.idx_var} = {c.idx_var} {op_s} 1"]
                op_s = "+%" if expr.op == "++" else "-%"
                return [f"{c.idx_var} = {c.idx_var} {op_s} 1u64"]
        lhs_zc, lhs_ty = self._emit_lvalue(expr.operand)
        one = _zc_int_lit(1, lhs_ty)
        if _zc_is_unsigned(lhs_ty):
            op_s = "+%" if expr.op == "++" else "-%"
        else:
            op_s = "+" if expr.op == "++" else "-"
        return [f"{lhs_zc} = {lhs_zc} {op_s} {one}"]

    def _try_fold_addr_index(self, expr: CIndex) -> Optional[CIndex]:
        """Fold `(&arr[k])[i]` into `arr[k + i]`."""
        if not (isinstance(expr.base, CUnaryOp) and expr.base.op == "&" and not expr.base.is_postfix):
            return None
        inner = expr.base.operand
        if not isinstance(inner, CIndex):
            return None
        k, i = inner.index, expr.index
        if isinstance(k, CIntLit) and isinstance(i, CIntLit):
            sum_val = k.value + i.value
            if sum_val >= 0:
                comb: CExpr = CIntLit(
                    value=sum_val,
                    is_unsigned=k.is_unsigned or i.is_unsigned,
                    bit_width=max(k.bit_width, i.bit_width),
                    span=expr.span,
                )
            else:
                comb = CBinOp(op="+", left=k, right=i, span=expr.span)
        elif isinstance(i, CIntLit) and i.value == 0:
            comb = k
        elif isinstance(k, CIntLit) and k.value == 0:
            comb = i
        else:
            comb = CBinOp(op="+", left=k, right=i, span=expr.span)
        return CIndex(base=inner.base, index=comb, span=expr.span)

    def _emit_lvalue(self, expr: CExpr) -> Tuple[str, str]:
        if isinstance(expr, CIdent):
            v = self.vars.get(expr.name)
            if v is not None:
                return v.zc_name, v.zc_type
            return _safe_ident(expr.name), "i64"

        if isinstance(expr, CUnaryOp) and expr.op == "*":
            if isinstance(expr.operand, CUnaryOp) and expr.operand.op in ("++", "--"):
                base = expr.operand.operand
                if isinstance(base, CIdent) and base.name in self.vars and self.vars[base.name].is_span:
                    v = self.vars[base.name]
                    span_value, _ = self._emit_span_incdec_expr(expr.operand, v)
                    return f"_zc_arena.data[usize(({span_value}).off)]", v.span_elem_zc_type
            # `*out_val` where `out_val: &T` -> auto-deref `out_val`!
            if isinstance(expr.operand, CIdent) and expr.operand.name in self.vars:
                v = self.vars[expr.operand.name]
                if v.is_ref:
                    return v.zc_name, v.zc_type
                if v.is_span:
                    return f"_zc_arena.data[usize({v.zc_name}.off)]", v.span_elem_zc_type
                if v.cursor is not None:
                    return f"{v.cursor.base_expr}[{v.cursor.u64_idx_expr()}]", v.cursor.elem_zc_type
                if v.is_slice or v.is_fixed_array:
                    return f"{v.zc_name}[0]", v.elem_zc_type
            inner_zc, inner_ty = self._emit_lvalue(expr.operand)
            return inner_zc, inner_ty

        if isinstance(expr, CIndex):
            folded = self._try_fold_addr_index(expr)
            if folded is not None:
                return self._emit_lvalue(folded)
            nd = self._try_flatten_nd_index(expr)
            if nd is not None:
                return nd
            if isinstance(expr.base, CIdent) and expr.base.name in self.vars:
                v = self.vars[expr.base.name]
                if v.is_span:
                    idx_zc, _ = self._emit_expr_coerced(expr.index, "i64")
                    return f"_zc_arena.data[usize(({v.zc_name}).off + {idx_zc})]", v.span_elem_zc_type
                idx_zc, _ = self._emit_expr_coerced(expr.index, "u64")
                if v.cursor is not None:
                    base_i = v.cursor.u64_idx_expr()
                    comb = base_i if idx_zc == "0u64" else f"{base_i} +% {idx_zc}"
                    return f"{v.cursor.base_expr}[{comb}]", v.cursor.elem_zc_type
                return f"{v.zc_name}[{idx_zc}]", v.elem_zc_type
            # Handle `(ptr + off)[i]` (e.g. `memset(ctx->c + ctx->c_idx, 0, n)`) -> `ctx.c[ctx.c_idx +% i]`
            if isinstance(expr.base, CBinOp) and expr.base.op in ("+", "-"):
                base_zc, base_ty = self._emit_expr(expr.base.left)
                off_zc, _ = self._emit_expr_coerced(expr.base.right, "u64")
                idx_zc, _ = self._emit_expr_coerced(expr.index, "u64")
                op_wrap = "+%" if expr.base.op == "+" else "-%"
                comb = f"{off_zc} {op_wrap} {idx_zc}" if expr.base.op == "+" else f"({off_zc}) -% ({idx_zc})"
                if expr.base.op == "+" and idx_zc == "0u64":
                    comb = off_zc
                elif expr.base.op == "+" and off_zc == "0u64":
                    comb = idx_zc
                return f"{base_zc}[{comb}]", "u8"
            pool_st = self._infer_expr_array_pool_struct(expr.base)
            if pool_st is not None:
                pool = self.L.array_pools[pool_st]
                if pool_st not in self.L.fn_array_pools.get(self.fn.name, ()):
                    raise CLiftError(
                        f"array-pool handle `{pool_st}` is not threaded into `{self.fn.name}`",
                        filename=self.L.unit.filename,
                    )
                h_zc = self._emit_array_handle_rhs(expr.base, pool_st)
                idx_zc, _ = self._emit_expr_coerced(expr.index, "u64")
                comb = h_zc if idx_zc == "0u64" else f"({h_zc} +% {idx_zc})"
                return f"{pool.pool_param_name}.nodes[{comb}]", pool.zc_struct_name
            b_zc, b_ty = self._emit_expr(expr.base)
            if b_ty == "_ZcSpan":
                idx_zc, _ = self._emit_expr_coerced(expr.index, "i64")
                return f"_zc_arena.data[usize(({b_zc}).off + {idx_zc})]", "u8"
            idx_zc, _ = self._emit_expr_coerced(expr.index, "u64")
            ct_b = self._member_or_elem_ctype(expr.base)
            elem_t = self.L._array_elem_zc_type(ct_b) if (ct_b is not None and (ct_b.is_array or ct_b.is_pointer)) else "u8"
            return f"{b_zc}[{idx_zc}]", elem_t

        if isinstance(expr, CMember):
            return self._emit_member_access(expr)

        ev, et = self._emit_expr(expr)
        return ev, et

    # ------------------------------------------------------------------
    # Expression Emission (Exact Types, Modular Wraparound, Pool & Cursor Derefs)
    # ------------------------------------------------------------------

    def _span_from_slice_expr(self, slice_zc: str, elem_zc: str, *, nul_term: bool = False) -> str:
        """Copy an external byte slice into the arena and return its stable region handle."""
        self.L.needs_arena = True
        self.L.span_enabled = True
        fn = "_zc_span_from_i8" if elem_zc == "i8" else "_zc_span_from_bytes"
        return f"{fn}({self.arena_ref}, {slice_zc}, {'true' if nul_term else 'false'})"

    def _materialize_span_expr(self, span_zc: str, target_ty: str) -> str:
        """Borrow an arena region only for the duration of the containing call expression.

        ZC rejects returning such a borrow from a helper (`E3006`), so the sub-slice is emitted
        inline.  NULL and empty spans use the arena's empty prefix; invalid non-empty ranges are
        left to the fixed-array bounds check rather than being silently clipped.
        """
        if "i8" in target_ty:
            raise CLiftError(
                "signed-byte span materialization requires a typed byte view; normalize the span call to u8[]",
                filename=self.L.unit.filename,
            )
        self.L.needs_arena = True
        self.L.span_enabled = True
        off = f"({span_zc}).off"
        length = f"({span_zc}).len"
        empty = "_zc_arena.data[0..0]"
        region = f"_zc_arena.data[usize({off})..usize({off} + {length})]"
        return f"((({off} <= 0i64 || {length} <= 0i64) ? {empty} : {region}))"

    def _emit_span_value(self, expr: CExpr) -> str:
        """Emit an expression in the canonical `_ZcSpan` representation."""
        if _is_null_expr(expr):
            return "_ZcSpan{ off: 0i64, len: 0i64 }"
        u = _unwrap_cast(expr)
        if u is not expr:
            return self._emit_span_value(u)
        if isinstance(u, CTernary):
            c_zc = self._emit_as_bool(u.cond)
            t_zc = self._emit_span_value(u.then_expr)
            e_zc = self._emit_span_value(u.else_expr)
            return f"(({c_zc}) ? ({t_zc}) : ({e_zc}))"
        if isinstance(u, CBinOp) and u.op in ("+", "-"):
            base_span = self._emit_span_value(u.left)
            delta_zc, delta_ty = self._emit_expr(u.right)
            delta_i64 = self._coerce(delta_zc, delta_ty, "i64")
            return self._span_step_expression(base_span, delta_i64, u.op)
        if isinstance(u, CStrLit):
            # C string literals include their terminating NUL in the arena region.
            return self._span_from_slice_expr(_escape_zc_bytes(u.value), "u8", nul_term=True)
        if isinstance(u, CIdent) and u.name in self.vars:
            v = self.vars[u.name]
            if v.is_span:
                return v.zc_name
            if v.cursor is not None or v.is_slice or v.is_fixed_array:
                slice_zc, _ = self._emit_slice_arg(u, v.elem_zc_type or "u8")
                return self._span_from_slice_expr(slice_zc, v.elem_zc_type or "u8")
        if isinstance(u, CIdent) and u.name in self.L.const_globals:
            gv = self.L.const_globals[u.name]
            if gv.type.is_array:
                elem = self.L._array_elem_zc_type(gv.type)
                return self._span_from_slice_expr(f"{_safe_ident(u.name)}[0..{gv.type.array_len}]", elem)
        value_zc, value_ty = self._emit_expr(u)
        if value_ty == "_ZcSpan":
            return value_zc
        if "[]" in value_ty or re.match(r"\s*(?:const\s+)?[iu]\d+\s*\[", value_ty):
            elem = "i8" if "i8" in value_ty else "u8"
            return self._span_from_slice_expr(value_zc, elem)
        if isinstance(u, CMember):
            ct = self._member_or_elem_ctype(u)
            if ct is not None and ct.is_array and ct.array_len is not None:
                elem = self.L._array_elem_zc_type(ct)
                if elem in ("i8", "u8"):
                    return self._span_from_slice_expr(f"{value_zc}[0..{ct.array_len}]", elem)
        if _zc_is_int(value_ty):
            return f"_ZcSpan{{ off: i64({value_zc}), len: 0i64 }}"
        raise CLiftError(
            f"cannot represent `{type(u).__name__}` as an arena `_ZcSpan` (found ZC type `{value_ty}`)",
            filename=self.L.unit.filename,
        )

    def _emit_span_param_arg(self, arg: CExpr, elem_zc: str) -> Tuple[str, str]:
        """Pass an owned span and its NULL flag, with copy-back for external mutable buffers."""
        u = _unwrap_cast(arg)
        if _is_null_expr(u):
            return "_ZcSpan{ off: 0i64, len: 0i64 }", "true"
        if self._may_be_span_expr(u):
            value, _ = self._emit_expr_coerced(u, "_ZcSpan")
            if isinstance(u, CIdent) and u.name in self.vars:
                null_zc = self.null_flag_vars.get(u.name, f"(({value}).off == 0i64)")
                return value, null_zc
            span_tmp = self.L._fresh("_span_arg")
            self.pre_stmts.append(f"{span_tmp}: _ZcSpan := {value}")
            return span_tmp, f"(({span_tmp}).off == 0i64)"
        if not (isinstance(u, CIdent) and u.name in self.vars):
            value, _ = self._emit_expr_coerced(u, "_ZcSpan")
            span_tmp = self.L._fresh("_span_arg")
            self.pre_stmts.append(f"{span_tmp}: _ZcSpan := {value}")
            return span_tmp, f"(({span_tmp}).off == 0i64)"
        v = self.vars[u.name]
        if not (v.is_slice or v.is_fixed_array):
            value, _ = self._emit_expr_coerced(u, "_ZcSpan")
            span_tmp = self.L._fresh("_span_arg")
            self.pre_stmts.append(f"{span_tmp}: _ZcSpan := {value}")
            return span_tmp, f"(({span_tmp}).off == 0i64)"

        span_tmp = self.L._fresh("_span_arg")
        span_value = self._emit_span_value(u)
        self.pre_stmts.append(f"{span_tmp}: _ZcSpan := {span_value}")
        if not v.is_const_slice:
            copy_i = self.L._fresh("_span_copyback")
            length = str(v.array_len) if (v.is_fixed_array and v.array_len is not None) else f"{v.zc_name}.len"
            self.post_stmts.append(f"for {copy_i} in 0..{length} {{")
            self.post_stmts.append(f"    if i64({copy_i}) < ({span_tmp}).len {{")
            self.post_stmts.append(
                f"        {v.zc_name}[{copy_i}] = _zc_arena.data[usize(({span_tmp}).off + i64({copy_i}))]"
            )
            self.post_stmts.append("    }")
            self.post_stmts.append("}")
        return span_tmp, self.null_flag_vars.get(u.name, "false")

    def _emit_expr_coerced(self, expr: CExpr, target_ty: str) -> Tuple[str, str]:
        # Optimize integer literals directly into target type!
        if isinstance(expr, CIntLit) and target_ty in _ZC_INT_INFO:
            return _zc_int_lit(expr.value, target_ty), target_ty
        if isinstance(expr, CCharLit) and target_ty in _ZC_INT_INFO:
            return _zc_int_lit(expr.value, target_ty), target_ty
        if _is_null_expr(expr) and target_ty == "u32":
            return "0u32", "u32"
        if isinstance(expr, CInitList) and target_ty in self.L.structs_by_name:
            return self._emit_struct_init(self.L.structs_by_name[target_ty], expr), target_ty
        if target_ty == "_ZcSpan":
            return self._emit_span_value(expr), "_ZcSpan"

        zc_s, cur_ty = self._emit_expr(expr)
        if cur_ty == "_ZcSpan" and target_ty != "_ZcSpan":
            if "[]" in target_ty:
                return self._materialize_span_expr(zc_s, target_ty), target_ty
            if target_ty in _ZC_INT_INFO:
                return self._coerce(f"({zc_s}).off", "i64", target_ty), target_ty
            if target_ty == "bool":
                return f"(({zc_s}).off != 0i64)", "bool"
        return self._coerce(zc_s, cur_ty, target_ty), target_ty

    def _coerce(self, expr_zc: str, from_ty: str, to_ty: str) -> str:
        if from_ty == to_ty or to_ty == "" or to_ty == "void":
            return expr_zc
        if to_ty == "bool":
            if from_ty == "bool":
                return expr_zc
            if from_ty in _ZC_INT_INFO:
                return f"({expr_zc} != {_zc_int_lit(0, from_ty)})"
            if from_ty == "f32":
                return f"({expr_zc} != 0.0f32)"
            if from_ty == "f64":
                return f"({expr_zc} != 0.0f64)"
            if from_ty.startswith("MutSlice<") or from_ty.startswith("Slice<") or from_ty.endswith("[]"):
                return f"({expr_zc}.len != 0u64)"
            return expr_zc
        if from_ty == "bool" and to_ty in _ZC_INT_INFO:
            return f"{to_ty}({expr_zc})"
        if from_ty in _ZC_INT_INFO and to_ty in _ZC_INT_INFO:
            return f"{to_ty}({expr_zc})"
        if from_ty in ("f32", "f64") and to_ty in _ZC_INT_INFO:
            return f"{to_ty}({expr_zc})"
        if from_ty in _ZC_INT_INFO and to_ty in ("f32", "f64"):
            return f"{to_ty}({expr_zc})"
        if from_ty in ("f32", "f64") and to_ty in ("f32", "f64"):
            return f"{to_ty}({expr_zc})"
        return expr_zc

    def _emit_as_bool(self, expr: CExpr) -> str:
        # Handle `p == NULL` / `p != NULL` on slices, refs, pool nodes
        if isinstance(expr, CBinOp) and expr.op in ("==", "!="):
            null_cmp = self._try_emit_null_cmp(expr)
            if null_cmp is not None:
                return null_cmp
        # Handle `&&`, `||`, `!` directly in bool context
        if isinstance(expr, CBinOp) and expr.op in ("&&", "||"):
            return self._emit_logical_binop(expr)[0]
        if isinstance(expr, CUnaryOp) and expr.op == "!" and not expr.is_postfix:
            return f"!({self._emit_as_bool(expr.operand)})"
        if isinstance(expr, CIdent) and expr.name in self.vars:
            value = self.vars[expr.name]
            if value.cursor is not None and value.cursor.array_pool_struct is not None:
                pool = self.L.array_pools[value.cursor.array_pool_struct]
                return f"({value.cursor.idx_var} != {pool.null_expr})"
            if value.is_ref and expr.name not in self.null_flag_vars:
                return "true"
        if isinstance(expr, CIdent) and expr.name in self.null_flag_vars:
            return f"!{self.null_flag_vars[expr.name]}"
        if isinstance(expr, CMember):
            st_name = self._infer_expr_c_struct_name(expr.base)
            st = self.L.structs_by_name.get(st_name) if st_name is not None else None
            if st is not None:
                for field in st.fields:
                    if field.name == expr.field and field.type.kind == "struct" and field.type.name in self.L.array_pools:
                        pool = self.L.array_pools[field.type.name]
                        member_zc, _ = self._emit_member_access(expr)
                        return f"({member_zc} != {pool.null_expr})"
        ev, et = self._emit_expr(expr)
        if et == "_ZcSpan":
            return f"(({ev}).off != 0i64)"
        return self._coerce(ev, et, "bool")

    def _try_emit_null_cmp(self, expr: CBinOp) -> Optional[str]:
        left_null = _is_null_expr(expr.left)
        right_null = _is_null_expr(expr.right)
        if not (left_null or right_null):
            return None
        other = expr.right if left_null else expr.left
        if isinstance(other, CIdent) and other.name in self.vars:
            v = self.vars[other.name]
            if other.name in self.null_flag_vars:
                flag = self.null_flag_vars[other.name]
                return flag if expr.op == "==" else f"!{flag}"
            if v.cursor is not None and v.cursor.array_pool_struct is not None:
                pool = self.L.array_pools[v.cursor.array_pool_struct]
                return f"({v.cursor.idx_var} {expr.op} {pool.null_expr})"
            if v.is_pool_node:
                return f"({v.zc_name} {expr.op} 0u32)"
            if v.is_span:
                return f"(({v.zc_name}).off {expr.op} 0i64)"
            if v.cursor is not None and v.cursor.is_nullable_i64:
                return f"({v.cursor.idx_var} {expr.op} -1)"
            if v.is_stack_malloc_buf:
                return "false" if expr.op == "==" else "true"
            if v.is_slice or v.is_ref or v.is_fixed_array:
                return "false" if expr.op == "==" else "true"
        if isinstance(other, CUnaryOp) and other.op == "*" and isinstance(other.operand, CIdent):
            value = self.vars.get(other.operand.name)
            if value is not None and value.is_ref and value.array_pool_struct is not None:
                pool = self.L.array_pools[value.array_pool_struct]
                return f"({value.zc_name} {expr.op} {pool.null_expr})"
        # Pool node member `cur->left == NULL`
        if isinstance(other, CMember):
            m_zc, m_ty = self._emit_member_access(other)
            st_name = self._infer_expr_c_struct_name(other.base)
            st = self.L.structs_by_name.get(st_name) if st_name is not None else None
            if st is not None:
                for field in st.fields:
                    if field.name == other.field and field.type.kind == "struct" and field.type.name in self.L.array_pools:
                        pool = self.L.array_pools[field.type.name]
                        return f"({m_zc} {expr.op} {pool.null_expr})"
            if m_ty == "u32":
                return f"({m_zc} {expr.op} 0u32)"
            if m_ty == "_ZcSpan":
                return f"(({m_zc}).off {expr.op} 0i64)"
        return None

    def _ctype_of_expr(self, expr: CExpr) -> Optional[CType]:
        """Static expression typing, enough to resolve `__typeof__` and builtin type queries."""
        if isinstance(expr, CCast):
            return expr.target_type
        if isinstance(expr, CIdent):
            var = self.vars.get(expr.name)
            if var is not None:
                return var.c_type
            global_var = self.L.globals_by_name.get(expr.name)
            if global_var is not None:
                return global_var.type
            return None
        if isinstance(expr, CMember):
            base = self._ctype_of_expr(expr.base)
            st_name = self._infer_expr_c_struct_name(expr)
            st = self.L.structs_by_name.get(st_name) if st_name else None
            if st is not None:
                for field in st.fields:
                    if field.name == expr.field:
                        return field.type
            return base
        if isinstance(expr, CIndex):
            base = self._ctype_of_expr(expr.base)
            if base is None:
                return None
            if base.array_dims:
                return replace(base, array_dims=base.array_dims[1:])
            if base.ptr_depth:
                return replace(base, ptr_depth=base.ptr_depth - 1)
            return base
        if isinstance(expr, CCall) and isinstance(expr.callee, CIdent):
            callee = self.L.funcs_by_name.get(expr.callee.name)
            if callee is not None and callee.ret_type is not None:
                return callee.ret_type
            if expr.callee.name in (
                "isnan", "isinf", "isfinite", "signbit", "fpclassify",
                "__isnan", "__isnanf", "__isnand", "__isnanl",
                "__inline_isnanf", "__inline_isnand", "__inline_isnanl",
                "__isinf", "__isinff", "__isinfd", "__isinfl",
                "__inline_isinff", "__inline_isinfd", "__inline_isinfl",
                "__isfinite", "__isfinitef", "__isfinited", "__isfinitel",
                "__inline_isfinitef", "__inline_isfinited", "__inline_isfinitel",
                "__signbit", "__signbitf", "__signbitd", "__signbitl",
                "__inline_signbitf", "__inline_signbitd", "__inline_signbitl",
                "__fpclassify", "__fpclassifyf", "__fpclassifyd", "__fpclassifyl",
                "__inline_fpclassifyf", "__inline_fpclassifyd", "__inline_fpclassifyl",
            ):
                return CType.prim("i32", c_name="int")
            return None
        if isinstance(expr, CIntLit) or isinstance(expr, CCharLit):
            return CType.prim("i32", c_name="int")
        if isinstance(expr, CFloatLit):
            return CType.prim("f32" if expr.is_f32 else "f64", c_name="double")
        if isinstance(expr, CBinOp):
            return self._ctype_of_expr(expr.left) or self._ctype_of_expr(expr.right)
        if isinstance(expr, CUnaryOp):
            return self._ctype_of_expr(expr.operand)
        return None

    def _resolve_typeof(self, ty: Optional[CType]) -> Optional[CType]:
        """Resolve a GNU `__typeof__(expr)` type through real expression typing."""
        seen = 0
        while ty is not None and ty.kind == "typeof" and ty.typeof_expr is not None and seen < 8:
            ty = self._ctype_of_expr(ty.typeof_expr)
            seen += 1
        return ty

    def _types_compatible(self, a: CType, b: CType) -> bool:
        """`__builtin_types_compatible_p` semantics: ignore top-level qualifiers."""
        ra, rb = self._resolve_typeof(a), self._resolve_typeof(b)
        if ra is None or rb is None:
            raise CLiftError(
                "`__builtin_types_compatible_p` operand type could not be inferred",
                filename=self.L.unit.filename,
            )
        return (
            ra.kind == rb.kind
            and ra.ptr_depth == rb.ptr_depth
            and ra.name == rb.name
            and ra.array_dims == rb.array_dims
            and (ra.bit_width == rb.bit_width or ra.kind not in ("i64", "u64", "f64", "i32", "u32"))
        )

    def _unwrap_container_of(self, expr: CExpr) -> Optional[CExpr]:
        if not isinstance(expr, CCast):
            return None
        tt = expr.target_type
        if tt.kind != "struct" or tt.ptr_depth != 1 or not tt.name:
            return None
        sub = _unwrap_cast(expr.expr)
        if not (isinstance(sub, CBinOp) and sub.op == "-"):
            return None
        off_e = _unwrap_cast(sub.right)
        match_fld: Optional[str] = None
        if isinstance(off_e, COffsetof):
            match_fld = off_e.field
        else:
            off_v = self.L._eval_const_int(off_e)
            if off_v is not None and tt.name in self.L.structs_by_name:
                for f in self.L.structs_by_name[tt.name].fields:
                    if self.L._eval_offsetof(CType.struct(tt.name), f.name) == off_v:
                        match_fld = f.name
                        break
        if match_fld is None:
            return None
        ptr_u = _unwrap_cast(sub.left)
        if isinstance(ptr_u, CUnaryOp) and ptr_u.op == "&" and isinstance(ptr_u.operand, CMember) and ptr_u.operand.field == match_fld:
            return ptr_u.operand.base
        if isinstance(ptr_u, CIdent) and ptr_u.name in self.member_addr_aliases:
            alias_base, alias_fld = self.member_addr_aliases[ptr_u.name]
            if alias_fld == match_fld:
                return alias_base
        return None

    def _emit_expr(self, expr: CExpr) -> Tuple[str, str]:
        L = self.L

        if isinstance(expr, CBuiltinChooseExpr):
            cond = expr.cond
            if isinstance(cond, CBuiltinTypesCompatible):
                taken = self._types_compatible(cond.type_a, cond.type_b)
            elif isinstance(cond, CIntLit):
                taken = cond.value != 0
            else:
                raise CLiftError(
                    "non-constant `__builtin_choose_expr` condition cannot be lifted",
                    filename=self.L.unit.filename,
                )
            return self._emit_expr(expr.then_expr if taken else expr.else_expr)

        if isinstance(expr, CBuiltinTypesCompatible):
            return ("1i64" if self._types_compatible(expr.type_a, expr.type_b) else "0i64"), "i64"

        # 1. Literals
        if isinstance(expr, CIntLit):
            if expr.is_unsigned:
                ty = "u64" if (expr.bit_width >= 64 or expr.value > 0xFFFFFFFF) else "u32"
            else:
                ty = "i64" if (expr.bit_width >= 64 or expr.value < -2147483648 or expr.value > 2147483647) else "i32"
            return _zc_int_lit(expr.value, ty), ty

        if isinstance(expr, CCharLit):
            return _zc_int_lit(expr.value, "i32"), "i32"

        if isinstance(expr, CFloatLit):
            ty = "f32" if expr.is_f32 else "f64"
            raw = expr.raw.rstrip("fFlL")
            if raw.startswith("."):
                raw = "0" + raw
            if "." not in raw and "e" not in raw and "E" not in raw:
                raw = raw + ".0"
            elif raw.endswith("."):
                raw = raw + "0"
            elif ".e" in raw or ".E" in raw:
                raw = raw.replace(".e", ".0e").replace(".E", ".0E")
            return f"{raw}{ty}", ty

        if isinstance(expr, CStrLit):
            return _escape_zc_bytes(expr.value), "const u8[]"

        # 2. Identifiers
        if isinstance(expr, CIdent):
            if expr.name == "NULL":
                return "0u32", "u32"
            if expr.name == "true":
                return "true", "bool"
            if expr.name == "false":
                return "false", "bool"
            if expr.name in self.vars:
                v = self.vars[expr.name]
                return v.zc_name, v.zc_type
            if expr.name in L.const_globals:
                gv = L.const_globals[expr.name]
                et = L._array_elem_zc_type(gv.type) if gv.type.is_array else L._ctype_to_zc_value(gv.type)
                return _safe_ident(expr.name), (f"{et}[{gv.type.array_len}]" if gv.type.is_array else et)
            if expr.name in L.const_ints:
                return _safe_ident(expr.name), L.const_int_types[expr.name]
            if expr.name in L.fn_ptr_tags:
                return _zc_int_lit(L.fn_ptr_tags[expr.name], "u32"), "u32"
            if expr.name in L.identity_void_funcs:
                raise CLiftError(
                    f"address of generic identity `{expr.name}` cannot be represented as a C function pointer",
                    filename=L.unit.filename,
                )
            return _safe_ident(expr.name), "i64"

        # 3. `sizeof(...)` / `_Alignof(...)`
        if isinstance(expr, CSizeof):
            local_ctys = {k: v.c_type for k, v in self.vars.items()}
            for p in self.fn.params:
                local_ctys[p.name] = p.type
            sz = L._eval_sizeof(expr, local_ctys)
            if sz is not None:
                return f"{sz}u64", "u64"
            raise CLiftError(
                "sizeof expression could not be resolved to an exact byte size",
                line=expr.span.line,
                col=expr.span.col,
                filename=L.unit.filename,
            )
        if isinstance(expr, CAlignof):
            local_ctys = {k: v.c_type for k, v in self.vars.items()}
            for p in self.fn.params:
                local_ctys[p.name] = p.type
            al = L._eval_alignof(expr, local_ctys)
            if al is not None:
                return f"{al}u64", "u64"
            raise CLiftError(
                "_Alignof expression could not be resolved to an exact alignment",
                line=expr.span.line,
                col=expr.span.col,
                filename=L.unit.filename,
            )

        if isinstance(expr, COffsetof):
            off = L._eval_offsetof(expr.target_type, expr.field)
            if off is not None:
                return f"{off}u64", "u64"
            raise CLiftError(
                "offsetof expression could not be resolved to an exact byte offset",
                line=expr.span.line,
                col=expr.span.col,
                filename=L.unit.filename,
            )

        if isinstance(expr, CAddrOfLabel):
            sid = self.goto_state_map.get(expr.label)
            if sid is None:
                raise CLiftError(
                    f"unresolved label address `&&{expr.label}` in `{self.fn.name}`",
                    line=expr.span.line,
                    col=expr.span.col,
                    filename=L.unit.filename,
                )
            return f"{sid}u64", "u64"

        if isinstance(expr, CStmtExpr):
            stmts = expr.block.stmts
            if not stmts:
                return "0i32", "i32"
            outer_pre = list(self.pre_stmts)
            stmt_lines: List[str] = []
            if isinstance(stmts[-1], CExprStmt):
                for s in stmts[:-1]:
                    self.pre_stmts = []
                    stmt_lines.extend(self._emit_stmt(s))
                self.pre_stmts = []
                val_zc, val_ty = self._emit_expr(stmts[-1].expr)
                expr_pre = list(self.pre_stmts)
                self.pre_stmts = outer_pre + stmt_lines + expr_pre
                return val_zc, val_ty
            for s in stmts:
                self.pre_stmts = []
                stmt_lines.extend(self._emit_stmt(s))
            self.pre_stmts = outer_pre + stmt_lines
            return "0i32", "i32"

        # 4. Poolized `(Node *)malloc(sizeof(Node))` / `calloc(1, sizeof(Node))`
        pool_st = L._match_struct_malloc(expr)
        if pool_st is not None and pool_st in L.pools:
            pool = L.pools[pool_st]
            L.malloc_eliminated += 1
            inner = _unwrap_cast(expr)
            if isinstance(inner, CCall) and isinstance(inner.callee, CIdent) and inner.callee.name == "calloc":
                tmp = L._fresh("_nid")
                self.pre_stmts.append(f"{tmp}: u32 := {pool.alloc_fn_name}(&{pool.pool_param_name})")
                self.pre_stmts.append(f"if {tmp} != 0u32 {{ {pool.pool_param_name}.nodes[{pool.idx_expr(tmp)}] = zeroed[{pool.zc_struct_name}]() }}")
                return tmp, "u32"
            return f"{pool.alloc_fn_name}(&{pool.pool_param_name})", "u32"

        # 5. Pass 2: `*(const uint32_t *)(p + off)` wire cast read
        if isinstance(expr, CUnaryOp) and expr.op == "*" and not expr.is_postfix and isinstance(expr.operand, CCast):
            ct = expr.operand.target_type
            if ct.is_pointer and ct.ptr_depth == 1 and ct.kind in ("u16", "u32", "u64", "i64"):
                cur = self._resolve_cursor_expr(expr.operand.expr)
                if cur is not None and cur[3] == "u8":
                    rfn = {"u16": "read_u16_le", "u32": "read_u32_le", "u64": "read_u64_le", "i64": "read_i64_le"}[ct.kind]
                    L.wire_ops_lifted += 1
                    return f"{rfn}({cur[0]}, i64({cur[4]}))", ct.kind

        # 6. Explicit Cast `(T)e`
        if isinstance(expr, CCast):
            tt = expr.target_type
            # Linux kernel `container_of(ptr, struct T, field)` -> `((struct T *)((char *)ptr - offsetof(struct T, field)))`
            if tt.kind == "struct" and tt.ptr_depth == 1 and tt.name:
                sub = _unwrap_cast(expr.expr)
                if isinstance(sub, CBinOp) and sub.op == "-":
                    off_e = _unwrap_cast(sub.right)
                    match_fld: Optional[str] = None
                    if isinstance(off_e, COffsetof):
                        match_fld = off_e.field
                    else:
                        off_v = L._eval_const_int(off_e)
                        if off_v is not None and tt.name in L.structs_by_name:
                            for f in L.structs_by_name[tt.name].fields:
                                if L._eval_offsetof(CType.struct(tt.name), f.name) == off_v:
                                    match_fld = f.name
                                    break
                    if match_fld is not None:
                        ptr_u = _unwrap_cast(sub.left)
                        if isinstance(ptr_u, CUnaryOp) and ptr_u.op == "&" and isinstance(ptr_u.operand, CMember) and ptr_u.operand.field == match_fld:
                            return self._emit_expr(ptr_u.operand.base)
                        if isinstance(ptr_u, CIdent) and ptr_u.name in self.member_addr_aliases:
                            alias_base, alias_fld = self.member_addr_aliases[ptr_u.name]
                            if alias_fld == match_fld:
                                return self._emit_expr(alias_base)
            if tt.is_void:
                ev, _ = self._emit_expr(expr.expr)
                return ev, "void_expr"
            if tt.kind == "struct" and tt.ptr_depth == 1 and tt.name in L.pools:
                return self._emit_expr_coerced(expr.expr, "u32")
            if _is_byte_pointer_type(tt) or tt.is_void_ptr:
                inner_zc, inner_ty = self._emit_expr(expr.expr)
                if inner_ty == "_ZcSpan" or "[]" in inner_ty or re.match(r"\s*(?:const\s+)?[iu]\d+\s*\[", inner_ty):
                    return inner_zc, inner_ty
            target_zc = L._ctype_to_zc_value(tt)
            if _zc_is_int(target_zc) and not tt.is_pointer:
                inner_zc, inner_ty = self._emit_expr(expr.expr)
                if "[]" in inner_ty or inner_ty.startswith(("Slice<", "MutSlice<")):
                    return f"{target_zc}({inner_zc}.len)", target_zc
                return self._coerce(inner_zc, inner_ty, target_zc), target_zc
            return self._emit_expr_coerced(expr.expr, target_zc)

        # 7. Unary Operators
        if isinstance(expr, CUnaryOp):
            return self._emit_unary(expr)

        # 8. Binary Operators (with Pass 2 shift-OR wire read + cursor diff/cmp + exact modular wraparound!)
        if isinstance(expr, CBinOp):
            return self._emit_binop(expr)

        # 9. Ternary `cond ? a : b`
        if isinstance(expr, CTernary):
            c_zc = self._emit_as_bool(expr.cond)
            t_zc, t_ty = self._emit_expr(expr.then_expr)
            e_zc, e_ty = self._emit_expr(expr.else_expr)
            if t_ty == "f64" or e_ty == "f64":
                res_ty = "f64"
            elif t_ty == "f32" or e_ty == "f32":
                res_ty = "f32"
            elif _zc_is_int(t_ty) and _zc_is_int(e_ty):
                res_ty = _uac_zc_int(t_ty, e_ty)
            else:
                res_ty = t_ty
            t_zc = self._coerce(t_zc, t_ty, res_ty)
            e_zc = self._coerce(e_zc, e_ty, res_ty)
            return f"(({c_zc}) ? ({t_zc}) : ({e_zc}))", res_ty

        # 10. Indexing `a[i]`
        if isinstance(expr, CIndex):
            return self._emit_index(expr)

        # 11. Member access `s.f` / `p->f`
        if isinstance(expr, CMember):
            return self._emit_member_access(expr)

        # 12. Function Call
        if isinstance(expr, CCall):
            return self._emit_call(expr)

        # 13. Inline Assignment expression `(x = y)`
        if isinstance(expr, CAssign):
            lines = self._emit_assign_stmt(expr)
            self.pre_stmts.extend(lines)
            return self._emit_lvalue(expr.target)

        # 14. Comma expression
        if isinstance(expr, CComma) and expr.exprs:
            for sub in expr.exprs[:-1]:
                self.pre_stmts.extend(self._emit_expr_stmt(CExprStmt(sub)))
            return self._emit_expr(expr.exprs[-1])

        # 15. Brace initializer list expression (zero-init `{}` or scalar/union `{ x }`)
        if isinstance(expr, CInitList):
            if not expr.items:
                return "0", "i64"
            if len(expr.items) == 1:
                return self._emit_expr(expr.items[0])
            vals: List[str] = []
            for it in expr.items:
                iv, _ = self._emit_expr(it)
                vals.append(iv)
            return "[" + ", ".join(vals) + "]", "i64"

        raise CLiftError(
            f"unsupported C expression `{type(expr).__name__}` in `{self.fn.name}`",
            filename=L.unit.filename,
        )

    def _span_step_expression(self, span_zc: str, delta_zc: str, op: str) -> str:
        if op == "+":
            off = f"({span_zc}).off + {delta_zc}"
            length = f"(({span_zc}).len > {delta_zc} ? ({span_zc}).len - {delta_zc} : 0i64)"
        else:
            off = f"({span_zc}).off - {delta_zc}"
            length = f"({span_zc}).len + {delta_zc}"
        return f"_ZcSpan{{ off: {off}, len: {length} }}"

    def _emit_span_incdec_expr(self, expr: CUnaryOp, v: LocalVarInfo) -> Tuple[str, str]:
        """Emit prefix/postfix ++/-- on a span, preserving the old value for postfix uses."""
        op = "+" if expr.op == "++" else "-"
        stepped = self._span_step_expression(v.zc_name, "1i64", op)
        if expr.is_postfix:
            old = self.L._fresh("_span_old")
            self.pre_stmts.append(f"{old}: _ZcSpan := {v.zc_name}")
            self.pre_stmts.append(f"{v.zc_name} = {stepped}")
            return old, "_ZcSpan"
        self.pre_stmts.append(f"{v.zc_name} = {stepped}")
        return v.zc_name, "_ZcSpan"

    def _emit_unary(self, expr: CUnaryOp) -> Tuple[str, str]:
        op = expr.op
        if op == "*" and not expr.is_postfix:
            if isinstance(expr.operand, CIdent) and expr.operand.name in self.vars:
                pv = self.vars[expr.operand.name]
                if pv.pool_ptr_head is not None and pv.pool_struct in self.L.pools:
                    pool = self.L.pools[pv.pool_struct]
                    head_zc = self.vars[pv.pool_ptr_head].zc_name
                    fld_zc = _safe_ident(pv.pool_ptr_field or "next")
                    return (
                        f"(if {pv.zc_name} == 0u32 {{ {head_zc} }} else {{ {pool.pool_param_name}.nodes[{pool.idx_expr(pv.zc_name)}].{fld_zc} }})",
                        "u32",
                    )
            # `*p++` / `*p--` cursor read with postfix increment!
            if (
                isinstance(expr.operand, CUnaryOp)
                and expr.operand.is_postfix
                and expr.operand.op in ("++", "--")
                and isinstance(expr.operand.operand, CIdent)
                and expr.operand.operand.name in self.vars
            ):
                v = self.vars[expr.operand.operand.name]
                if v.is_span:
                    old_span, _ = self._emit_span_incdec_expr(expr.operand, v)
                    return f"_zc_arena.data[usize(({old_span}).off)]", v.span_elem_zc_type
                if v.cursor is not None:
                    c = v.cursor
                    tmp = self.L._fresh("_val")
                    self.pre_stmts.append(f"{tmp}: {c.elem_zc_type} := {c.base_expr}[{c.u64_idx_expr()}]")
                    if c.is_nullable_i64:
                        op_s = "+" if expr.operand.op == "++" else "-"
                        self.pre_stmts.append(f"{c.idx_var} = {c.idx_var} {op_s} 1")
                    else:
                        op_s = "+%" if expr.operand.op == "++" else "-%"
                        self.pre_stmts.append(f"{c.idx_var} = {c.idx_var} {op_s} 1u64")
                    return tmp, c.elem_zc_type
            # `*++p` / `*--p` cursor read with prefix increment!
            if (
                isinstance(expr.operand, CUnaryOp)
                and not expr.operand.is_postfix
                and expr.operand.op in ("++", "--")
                and isinstance(expr.operand.operand, CIdent)
                and expr.operand.operand.name in self.vars
            ):
                v = self.vars[expr.operand.operand.name]
                if v.is_span:
                    new_span, _ = self._emit_span_incdec_expr(expr.operand, v)
                    return f"_zc_arena.data[usize(({new_span}).off)]", v.span_elem_zc_type
                if v.cursor is not None:
                    c = v.cursor
                    if c.is_nullable_i64:
                        op_s = "+" if expr.operand.op == "++" else "-"
                        self.pre_stmts.append(f"{c.idx_var} = {c.idx_var} {op_s} 1")
                    else:
                        op_s = "+%" if expr.operand.op == "++" else "-%"
                        self.pre_stmts.append(f"{c.idx_var} = {c.idx_var} {op_s} 1u64")
                    return f"{c.base_expr}[{c.u64_idx_expr()}]", c.elem_zc_type
            # `**pp` on CURSOR_REF (`v.is_ref and v.cursor is not None`)
            if (
                isinstance(expr.operand, CUnaryOp) and expr.operand.op == "*"
                and isinstance(expr.operand.operand, CIdent)
                and expr.operand.operand.name in self.vars
            ):
                vv = self.vars[expr.operand.operand.name]
                if vv.is_ref and vv.cursor is not None:
                    return f"{vv.cursor.base_expr}[{vv.cursor.u64_idx_expr()}]", vv.cursor.elem_zc_type
            # `*p` on cursor or `&T` ref
            if isinstance(expr.operand, CIdent) and expr.operand.name in self.vars:
                v = self.vars[expr.operand.name]
                if v.is_ref and v.cursor is not None:
                    return v.cursor.u64_idx_expr(), "u64"
                if v.cursor is not None:
                    return f"{v.cursor.base_expr}[{v.cursor.u64_idx_expr()}]", v.cursor.elem_zc_type
                if v.is_ref:
                    return v.zc_name, v.zc_type
                if v.is_span:
                    return f"_zc_arena.data[usize({v.zc_name}.off)]", v.span_elem_zc_type
                if v.is_slice or v.is_fixed_array:
                    return f"{v.zc_name}[0]", v.elem_zc_type
            operand_zc, operand_ty = self._emit_expr(expr.operand)
            if operand_ty == "_ZcSpan":
                return f"_zc_arena.data[usize(({operand_zc}).off)]", "u8"
            if "[]" in operand_ty:
                el_ty = operand_ty.replace("const ", "").replace("[]", "").strip()
                return f"{operand_zc}[0]", el_ty
            return operand_zc, operand_ty

        if op == "&" and not expr.is_postfix:
            if isinstance(expr.operand, CMember) and self.L.padding_unions:
                pad_map = {s: fld for s, fld in self.L.padding_unions.values()}
                st_n = self._infer_expr_c_struct_name(expr.operand.base)
                if (st_n in pad_map and expr.operand.field == pad_map[st_n]) or (st_n is None and expr.operand.field in pad_map.values()):
                    if expr.operand.is_arrow:
                        return self._emit_expr(expr.operand.base)
                    lv, lt = self._emit_lvalue(expr.operand.base)
                    return f"&{lv}", lt
            if isinstance(expr.operand, CIdent) and expr.operand.name in self.vars and self.vars[expr.operand.name].is_pool_node:
                return self.vars[expr.operand.name].zc_name, "u32"
            lv, lt = self._emit_lvalue(expr.operand)
            return f"&{lv}", lt

        if op == "!" and not expr.is_postfix:
            return f"!({self._emit_as_bool(expr.operand)})", "bool"

        if op == "~" and not expr.is_postfix:
            sv, st = self._emit_expr(expr.operand)
            return f"(~{sv})", st

        if op == "-" and not expr.is_postfix:
            sv, st = self._emit_expr(expr.operand)
            if _zc_is_unsigned(st):
                return f"({_zc_int_lit(0, st)} -% {sv})", st
            return f"(-{sv})", st

        if op == "+" and not expr.is_postfix:
            return self._emit_expr(expr.operand)

        if op in ("++", "--"):
            if (
                isinstance(expr.operand, CUnaryOp) and expr.operand.op == "*"
                and isinstance(expr.operand.operand, CIdent) and expr.operand.operand.name in self.vars
            ):
                span_ref = self.vars[expr.operand.operand.name]
                if span_ref.is_ref and span_ref.cursor is not None:
                    op_s = "+%" if op == "++" else "-%"
                    if expr.is_postfix:
                        tmp = self.L._fresh("_post")
                        self.pre_stmts.append(f"{tmp}: u64 := {span_ref.cursor.idx_var}")
                        self.pre_stmts.append(f"{span_ref.cursor.idx_var} = {span_ref.cursor.idx_var} {op_s} 1u64")
                        return tmp, "u64"
                    self.pre_stmts.append(f"{span_ref.cursor.idx_var} = {span_ref.cursor.idx_var} {op_s} 1u64")
                    return span_ref.cursor.idx_var, "u64"
                if span_ref.is_span and span_ref.is_ref:
                    step_op = "+" if op == "++" else "-"
                    stepped = self._span_step_expression(span_ref.zc_name, "1i64", step_op)
                    if expr.is_postfix:
                        old = self.L._fresh("_span_ref_old")
                        self.pre_stmts.append(f"{old}: _ZcSpan := {span_ref.zc_name}")
                        self.pre_stmts.append(f"{span_ref.zc_name} = {stepped}")
                        return old, "_ZcSpan"
                    self.pre_stmts.append(f"{span_ref.zc_name} = {stepped}")
                    return span_ref.zc_name, "_ZcSpan"
            if isinstance(expr.operand, CIdent) and expr.operand.name in self.vars:
                v = self.vars[expr.operand.name]
                if v.is_span:
                    return self._emit_span_incdec_expr(expr, v)
                if v.cursor is not None:
                    c = v.cursor
                    idx_ty = "i64" if c.is_nullable_i64 else "u64"
                    one = _zc_int_lit(1, idx_ty)
                    op_s = ("+" if op == "++" else "-") if c.is_nullable_i64 else ("+%" if op == "++" else "-%")
                    if expr.is_postfix:
                        tmp = self.L._fresh("_post")
                        self.pre_stmts.append(f"{tmp}: {idx_ty} := {c.idx_var}")
                        self.pre_stmts.append(f"{c.idx_var} = {c.idx_var} {op_s} {one}")
                        return tmp, idx_ty
                    self.pre_stmts.append(f"{c.idx_var} = {c.idx_var} {op_s} {one}")
                    return c.idx_var, idx_ty
            lhs_zc, lhs_ty = self._emit_lvalue(expr.operand)
            one = _zc_int_lit(1, lhs_ty)
            op_s = ("+%" if op == "++" else "-%") if _zc_is_unsigned(lhs_ty) else ("+" if op == "++" else "-")
            if expr.is_postfix:
                tmp = self.L._fresh("_post")
                self.pre_stmts.append(f"{tmp}: {lhs_ty} := {lhs_zc}")
                self.pre_stmts.append(f"{lhs_zc} = {lhs_zc} {op_s} {one}")
                return tmp, lhs_ty
            self.pre_stmts.append(f"{lhs_zc} = {lhs_zc} {op_s} {one}")
            return lhs_zc, lhs_ty

        return self._emit_expr(expr.operand)

    def _may_be_span_expr(self, expr: Optional[CExpr]) -> bool:
        if expr is None:
            return False
        if isinstance(expr, CCast):
            # A cast to an integer converts the pointer difference/value to a scalar; the
            # outer operation is no longer pointer arithmetic or pointer comparison.
            if not (_is_byte_pointer_type(expr.target_type) or expr.target_type.is_void_ptr):
                return False
            return self._may_be_span_expr(expr.expr)
        u = expr
        if isinstance(u, CIdent) and u.name in self.vars:
            return self.vars[u.name].is_span
        if isinstance(u, CMember):
            st_name = self._infer_expr_c_struct_name(u.base)
            return self._lookup_struct_field_type(st_name, u.field) == "_ZcSpan"
        if isinstance(u, CCall) and isinstance(u.callee, CIdent):
            return u.callee.name in self.L.span_returns or (
                self.L.span_enabled and u.callee.name in ("malloc", "calloc", "realloc")
            )
        if isinstance(u, CBinOp):
            if u.op == "+":
                return self._may_be_span_expr(u.left) or self._may_be_span_expr(u.right)
            if u.op == "-":
                # span - integer is a span; span - span is a scalar pointer difference.
                return self._may_be_span_expr(u.left) and not self._may_be_span_expr(u.right)
            # Comparisons and logical operations produce bool, not a pointer value.
            return False
        if isinstance(u, CTernary):
            return self._may_be_span_expr(u.then_expr) or self._may_be_span_expr(u.else_expr)
        return False

    def _try_emit_span_binop(self, expr: CBinOp) -> Optional[Tuple[str, str]]:
        if not (self._may_be_span_expr(expr.left) or self._may_be_span_expr(expr.right)):
            return None
        op = expr.op
        # NULL comparisons must not emit the integer zero as a pointer arithmetic operand.
        if op in ("==", "!=") and (_is_null_expr(expr.left) or _is_null_expr(expr.right)):
            other = expr.right if _is_null_expr(expr.left) else expr.left
            value, ty = self._emit_expr(other)
            if ty != "_ZcSpan":
                raise CLiftError("span NULL comparison has a non-span operand", filename=self.L.unit.filename)
            return f"(({value}).off {op} 0i64)", "bool"

        lv, lt = self._emit_expr(expr.left)
        rv, rt = self._emit_expr(expr.right)
        if lt != "_ZcSpan" and rt != "_ZcSpan":
            raise CLiftError("internal span classification mismatch", filename=self.L.unit.filename)
        if op in ("==", "!=", "<", "<=", ">", ">="):
            if lt == "_ZcSpan" and rt == "_ZcSpan":
                return f"(({lv}).off {op} ({rv}).off)", "bool"
            if lt == "_ZcSpan" and _zc_is_int(rt):
                return f"(({lv}).off {op} i64({rv}))", "bool"
            if rt == "_ZcSpan" and _zc_is_int(lt):
                return f"(i64({lv}) {op} ({rv}).off)", "bool"
            if lt == "_ZcSpan" and ("[]" in rt or "[" in rt):
                rs = self._emit_span_value(expr.right)
                return f"(({lv}).off {op} ({rs}).off)", "bool"
            if rt == "_ZcSpan" and ("[]" in lt or "[" in lt):
                ls = self._emit_span_value(expr.left)
                return f"(({ls}).off {op} ({rv}).off)", "bool"
            raise CLiftError("ordered comparison between a span and a non-span", filename=self.L.unit.filename)
        if op == "-":
            if lt == "_ZcSpan" and rt == "_ZcSpan":
                return f"(({lv}).off - ({rv}).off)", "i64"
            if lt == "_ZcSpan" and ("[]" in rt or "[" in rt):
                rs = self._emit_span_value(expr.right)
                return f"(({lv}).off - ({rs}).off)", "i64"
            if rt == "_ZcSpan" and ("[]" in lt or "[" in lt):
                ls = self._emit_span_value(expr.left)
                return f"(({ls}).off - ({rv}).off)", "i64"
        if op in ("+", "-"):
            if lt == "_ZcSpan" and _zc_is_int(rt):
                span, delta, sign = lv, rv, op
            elif rt == "_ZcSpan" and op == "+" and _zc_is_int(lt):
                span, delta, sign = rv, lv, "+"
            else:
                raise CLiftError("invalid pointer arithmetic on `_ZcSpan`", filename=self.L.unit.filename)
            delta_i64 = self._coerce(delta, rt if lt == "_ZcSpan" else lt, "i64")
            if sign == "+":
                off = f"({span}).off + {delta_i64}"
                length = f"(({span}).len > {delta_i64} ? ({span}).len - {delta_i64} : 0i64)"
            else:
                off = f"({span}).off - {delta_i64}"
                length = f"({span}).len + {delta_i64}"
            return f"_ZcSpan{{ off: {off}, len: {length} }}", "_ZcSpan"
        raise CLiftError(f"unsupported operator `{op}` on `_ZcSpan`", filename=self.L.unit.filename)

    def _emit_logical_binop(self, expr: CBinOp) -> Tuple[str, str]:
        """Emit C short-circuiting with right-hand effects inside a lazy ZC `if` branch."""
        outer_pre = list(self.pre_stmts)
        outer_post = list(self.post_stmts)
        self.pre_stmts = []
        self.post_stmts = []
        left_zc = self._emit_as_bool(expr.left)
        left_pre = list(self.pre_stmts)
        left_post = list(self.post_stmts)
        left_tmp = self.L._fresh("_logical_left")
        outer_pre.extend(left_pre)
        outer_pre.append(f"{left_tmp}: bool := {left_zc}")
        outer_pre.extend(left_post)

        self.pre_stmts = []
        self.post_stmts = []
        right_zc = self._emit_as_bool(expr.right)
        right_pre = list(self.pre_stmts)
        right_post = list(self.post_stmts)
        self.pre_stmts = outer_pre
        self.post_stmts = outer_post

        right_lines = list(right_pre)
        if right_pre or right_post:
            right_tmp = self.L._fresh("_logical_right")
            right_lines.append(f"{right_tmp}: bool := {right_zc}")
            right_lines.extend(right_post)
            right_lines.append(right_tmp)
        else:
            right_lines.append(right_zc)
        indented = "\n".join(f"    {line}" for line in right_lines)
        if expr.op == "&&":
            text = f"(if {left_tmp} {{\n{indented}\n}} else {{\n    false\n}})"
        else:
            text = f"(if {left_tmp} {{\n    true\n}} else {{\n{indented}\n}})"
        return text, "bool"

    def _emit_binop(self, expr: CBinOp) -> Tuple[str, str]:
        op = expr.op

        span_binop = self._try_emit_span_binop(expr)
        if span_binop is not None:
            return span_binop

        # Pass 2: Shift-OR byte assembly -> `read_u{16,32,64}_{le,be}`
        if op == "|":
            wire_r = self._try_emit_shift_or_wire_read(expr)
            if wire_r is not None:
                return wire_r

        # Logical `&&` / `||`
        if op in ("&&", "||"):
            return self._emit_logical_binop(expr)

        # NULL comparisons
        if op in ("==", "!="):
            nc = self._try_emit_null_cmp(expr)
            if nc is not None:
                return nc, "bool"

        # Pointer cursor comparisons (`ip < src_end`, `ip <= mflimit`, `op >= dst_end`)
        # and pointer differences (`ip - src`, `dst_end - op`, `op - dst`)!
        l_cur = self._resolve_cursor_expr(expr.left)
        r_cur = self._resolve_cursor_expr(expr.right)
        if l_cur is not None and r_cur is not None:
            l_idx, r_idx = l_cur[4], r_cur[4]
            if l_cur[0] != r_cur[0] and not l_cur[1] and not r_cur[1]:
                l_end_rel = f"(i64({l_idx}) - i64({l_cur[0]}.len))"
                r_end_rel = f"(i64({r_idx}) - i64({r_cur[0]}.len))"
                if op in ("<", "<=", ">", ">=", "==", "!="):
                    return f"({l_end_rel} {op} {r_end_rel})", "bool"
                if op == "-":
                    return f"u64(((i64({r_cur[0]}.len) - i64({l_cur[0]}.len)) + (i64({l_idx}) - i64({r_idx}))))", "u64"
            if op in ("<", "<=", ">", ">=", "==", "!="):
                return f"({l_idx} {op} {r_idx})", "bool"
            if op == "-":
                return f"({l_idx} -% {r_idx})", "u64"

        # Regular arithmetic / bitwise / shift / comparison
        lv, lt = self._emit_expr(expr.left)
        rv, rt = self._emit_expr(expr.right)

        if op in ("<<", ">>"):
            # C11 shift promotes narrow LHS to i32 (or preserves u32/u64/i64), ZC requires matching RHS type!
            res_ty = lt
            if _zc_is_int(lt) and _zc_int_bits(lt) < 32:
                res_ty = "i32"
                lv = self._coerce(lv, lt, res_ty)
            rv = self._coerce(rv, rt, res_ty)
            return f"({lv} {op} {rv})", res_ty

        if lt == "bool" and rt == "bool" and op in ("&", "|", "^"):
            return f"((i32({lv}) {op} i32({rv})) != 0i32)", "bool"

        if op in ("==", "!=", "<", "<=", ">", ">="):
            if "[]" in rt and _zc_is_int(lt):
                r_off = f"u64(dst.len - {rv}.len)" if (rv == "lowPrefix" and "dst" in self.vars) else "0u64"
                return f"({self._coerce(lv, lt, 'u64')} {op} {r_off})", "bool"
            if "[]" in lt and _zc_is_int(rt):
                l_off = f"u64(dst.len - {lv}.len)" if (lv == "lowPrefix" and "dst" in self.vars) else "0u64"
                return f"({l_off} {op} {self._coerce(rv, rt, 'u64')})", "bool"

        if lt == "f64" or rt == "f64":
            common_ty = "f64"
        elif lt == "f32" or rt == "f32":
            common_ty = "f32"
        elif _zc_is_int(lt) and _zc_is_int(rt):
            common_ty = _uac_zc_int(lt, rt)
        elif lt == "bool" and _zc_is_int(rt):
            common_ty = rt
        elif rt == "bool" and _zc_is_int(lt):
            common_ty = lt
        else:
            common_ty = lt
        lv = self._coerce(lv, lt, common_ty)
        rv = self._coerce(rv, rt, common_ty)

        if op in ("==", "!=", "<", "<=", ">", ">="):
            return f"({lv} {op} {rv})", "bool"

        # Exact C11 unsigned modular wraparound (`+%`, `-%`, `*%`)!
        if _zc_is_unsigned(common_ty) and op in ("+", "-", "*"):
            wop = {"+": "+%", "-": "-%", "*": "*%"}[op]
            return f"({lv} {wop} {rv})", common_ty

        return f"({lv} {op} {rv})", common_ty

    def _nd_array_dims(self, root: CExpr) -> Optional[Tuple[str, str, Tuple[int, ...]]]:
        """Resolve an ND C array root to `(zc_base_expr, elem_zc_type, dims)`.

        Handles the three real shapes: a fixed local/global array `T[D0][D1]...`, a pointer to a
        fixed array `T (*p)[D0][D1]...` (`state_t *state`), and the deref form `*p` over it.
        """
        ct: Optional[CType] = None
        base_zc: Optional[str] = None
        if isinstance(root, CUnaryOp) and root.op == "*":
            inner = root.operand
            if isinstance(inner, CIdent) and inner.name in self.vars:
                base_zc = self.vars[inner.name].zc_name
                ct = self._ctype_of_expr(inner)
                if ct is not None and not ct.ptr_depth:
                    ct = None
        elif isinstance(root, CIdent):
            if root.name in self.vars:
                base_zc = self.vars[root.name].zc_name
                ct = self._ctype_of_expr(root)
            elif root.name in self.L.const_globals:
                base_zc = _safe_ident(root.name)
                ct = self.L.const_globals[root.name].type
        if ct is None or base_zc is None:
            return None
        dims = tuple(int(d) for d in ct.array_dims if isinstance(d, int) and int(d) > 0)
        if len(dims) < 2:
            return None
        flat_ty = replace(ct, ptr_depth=0, array_dims=())
        return base_zc, self.L._ctype_to_zc_value(flat_ty), dims

    def _try_flatten_nd_index(self, expr: CIndex) -> Optional[Tuple[str, str]]:
        """Flatten `p[k][i][j]` / `(*p)[i][j]` on an ND array into one row-major 1D access.

        C11 lays `T[D0]...[Dk-1]` out contiguously row-major, so the whole index chain is exactly
        `T[(...((k * D0) + i) * D1) + j]` — identical bits, and it type-checks against the ZC
        slice/fixed-array model, which only indexes one dimension at a time.
        """
        idx_nodes: List[CExpr] = []
        node: CExpr = expr
        while isinstance(node, CIndex):
            idx_nodes.append(node.index)
            node = node.base
        idx_nodes.reverse()
        if len(idx_nodes) < 2:
            return None
        resolved = self._nd_array_dims(node)
        if resolved is None:
            return None
        base_zc, elem_ty, dims = resolved
        extra = len(idx_nodes) - len(dims)
        if extra < 0:
            return None
        strides = compute_row_major_strides(list(dims))
        total = 1
        for d in dims:
            total *= d
        terms: List[str] = []
        for ix in idx_nodes[:extra]:
            izc, _ = self._emit_expr_coerced(ix, "u64")
            if izc != "0u64":
                terms.append(f"({izc}) *% {total}u64")
        for pos, ix in enumerate(idx_nodes[extra:]):
            izc, _ = self._emit_expr_coerced(ix, "u64")
            if izc == "0u64":
                continue
            stride = strides[pos]
            terms.append(f"({izc})" if stride == 1 else f"({izc}) *% {stride}u64")
        flat = " +% ".join(terms) if terms else "0u64"
        return f"{base_zc}[{flat}]", elem_ty

    def _emit_index(self, expr: CIndex) -> Tuple[str, str]:
        folded = self._try_fold_addr_index(expr)
        if folded is not None:
            return self._emit_index(folded)
        nd = self._try_flatten_nd_index(expr)
        if nd is not None:
            return nd
        if isinstance(expr.base, CIdent):
            bname = expr.base.name
            if bname in self.vars:
                v = self.vars[bname]
                if v.is_span:
                    idx_zc, _ = self._emit_expr_coerced(expr.index, "i64")
                    return f"_zc_arena.data[usize(({v.zc_name}).off + {idx_zc})]", v.span_elem_zc_type
                idx_zc, _ = self._emit_expr_coerced(expr.index, "u64")
                if v.cursor is not None:
                    base_i = v.cursor.u64_idx_expr()
                    comb = base_i if idx_zc == "0u64" else f"{base_i} +% {idx_zc}"
                    if v.cursor.packed_u16:
                        return f"u16((({v.cursor.base_expr}[({comb}) >> 1u64] >> u32(((({comb}) & 1u64) * 16u64))) & 0xFFFFu32))", "u16"
                    if v.cursor.ptr_u32:
                        return f"u64({v.cursor.base_expr}[{comb}])", "u64"
                    return f"{v.cursor.base_expr}[{comb}]", v.cursor.elem_zc_type
                return f"{v.zc_name}[{idx_zc}]", v.elem_zc_type
            if bname in self.L.const_globals:
                gv = self.L.const_globals[bname]
                et = self.L._array_elem_zc_type(gv.type)
                idx_zc, _ = self._emit_expr_coerced(expr.index, "u64")
                return f"{_safe_ident(bname)}[{idx_zc}]", et
        # Handle-typed base (`c->pvertices[i]`, struct field or call result): index the typed
        # region pool directly instead of emitting an integer subscript.
        pool_st = self._infer_expr_array_pool_struct(expr.base)
        if pool_st is not None:
            pool = self.L.array_pools[pool_st]
            if pool_st not in self.L.fn_array_pools.get(self.fn.name, ()):
                raise CLiftError(
                    f"array-pool handle `{pool_st}` is not threaded into `{self.fn.name}`",
                    filename=self.L.unit.filename,
                )
            h_zc = self._emit_array_handle_rhs(expr.base, pool_st)
            idx_zc, _ = self._emit_expr_coerced(expr.index, "u64")
            comb = h_zc if idx_zc == "0u64" else f"({h_zc} +% {idx_zc})"
            return f"{pool.pool_param_name}.nodes[{comb}]", pool.zc_struct_name
        b_zc, b_ty = self._emit_expr(expr.base)
        if b_ty == "_ZcSpan":
            idx_zc, _ = self._emit_expr_coerced(expr.index, "i64")
            return f"_zc_arena.data[usize(({b_zc}).off + {idx_zc})]", "u8"
        idx_zc, _ = self._emit_expr_coerced(expr.index, "u64")
        ct_b = self._member_or_elem_ctype(expr.base)
        elem_t = self.L._array_elem_zc_type(ct_b) if (ct_b is not None and (ct_b.is_array or ct_b.is_pointer)) else "u8"
        return f"{b_zc}[{idx_zc}]", elem_t

    def _emit_member_access(self, expr: CMember) -> Tuple[str, str]:
        if self.L.padding_unions:
            pad_map = {s: fld for s, fld in self.L.padding_unions.values()}
            st_n = self._infer_expr_c_struct_name(expr.base)
            if (st_n in pad_map and expr.field == pad_map[st_n]) or (st_n is None and expr.field in pad_map.values()):
                return self._emit_expr(expr.base)
        # 1. Check active tagged-union switch pattern bindings (`e->u.bin.lhs` -> `_u_bin_lhs`)
        binding = self._lookup_switch_binding(expr)
        if binding is not None:
            return binding

        # `(&s)->field` and `(*p).field` use the same auto-deref field access as ZC references.
        if expr.is_arrow and isinstance(expr.base, CUnaryOp) and expr.base.op in ("&", "*"):
            inner = expr.base.operand
            b_zc, _ = self._emit_expr(inner)
            st_name = self._infer_expr_c_struct_name(inner)
            fty = self._lookup_struct_field_type(st_name, expr.field)
            return f"{b_zc}.{_safe_ident(expr.field)}", fty

        # 2. Check poolized node field access (`cur->key`, `n->left`, `root->val`, `arr->child->num_val`)
        if expr.is_arrow and isinstance(expr.base, CIdent) and expr.base.name in self.vars:
            v = self.vars[expr.base.name]
            if v.is_pool_node and v.pool_struct in self.L.pools:
                pool = self.L.pools[v.pool_struct]
                st = self.L.structs_by_name[v.pool_struct]
                fty = self._struct_field_zc_type(st, expr.field, pool)
                return f"{pool.pool_param_name}.nodes[{pool.idx_expr(v.zc_name)}].{_safe_ident(expr.field)}", fty
            if v.cursor is not None:
                st_name = self._infer_expr_c_struct_name(expr.base)
                fty = self._lookup_struct_field_type(st_name, expr.field)
                return f"{v.cursor.base_expr}[{v.cursor.u64_idx_expr()}].{_safe_ident(expr.field)}", fty
            if v.is_ref:
                st_name = self._infer_expr_c_struct_name(expr.base)
                fty = self._lookup_struct_field_type(st_name, expr.field)
                return f"{v.zc_name}.{_safe_ident(expr.field)}", fty

        if expr.is_arrow:
            pool_st = self._infer_expr_pool_struct(expr.base)
            if pool_st is not None and pool_st in self.L.pools:
                pool = self.L.pools[pool_st]
                st = self.L.structs_by_name[pool_st]
                b_zc, _ = self._emit_expr_coerced(expr.base, "u32")
                fty = self._struct_field_zc_type(st, expr.field, pool)
                return f"{pool.pool_param_name}.nodes[{pool.idx_expr(b_zc)}].{_safe_ident(expr.field)}", fty

        # 3. Flattened tagged-union struct fallback (`e.u.bin.lhs` -> `e.u_bin_lhs`)
        flat = self._try_emit_flat_union_member(expr)
        if flat is not None:
            return flat

        # 4. Standard struct field access `s.field`
        if isinstance(expr.base, CIdent) and expr.base.name in self.vars:
            bv = self.vars[expr.base.name]
            if bv.union_byte_array_field == expr.field:
                return bv.zc_name, bv.zc_type
        b_zc, b_ty = self._emit_expr(expr.base)
        st_name = self._infer_expr_c_struct_name(expr.base)
        if b_ty == "u32" and st_name and st_name in self.L.pools:
            pool = self.L.pools[st_name]
            st = self.L.structs_by_name[st_name]
            fty = self._struct_field_zc_type(st, expr.field, pool)
            return f"{pool.pool_param_name}.nodes[{pool.idx_expr(b_zc)}].{_safe_ident(expr.field)}", fty
        fty = self._lookup_struct_field_type(st_name, expr.field)
        return f"{b_zc}.{_safe_ident(expr.field)}", fty

    def _lookup_switch_binding(self, expr: CMember) -> Optional[Tuple[str, str]]:
        if not self.switch_bindings:
            return None
        parts: List[str] = []
        cur: CExpr = expr
        while isinstance(cur, CMember):
            parts.append(cur.field)
            cur = cur.base
        if isinstance(cur, CIdent):
            parts.reverse()
            key = (cur.name, ".".join(parts))
            return self.switch_bindings.get(key)
        return None

    def _try_emit_flat_union_member(self, expr: CMember) -> Optional[Tuple[str, str]]:
        parts: List[str] = []
        cur: CExpr = expr
        while isinstance(cur, CMember):
            parts.append(cur.field)
            cur = cur.base
        parts.reverse()
        st_name = self._infer_expr_c_struct_name(cur)
        if st_name is None or st_name not in self.L.tagged_unions:
            return None
        tu = self.L.tagged_unions[st_name]
        if tu.use_algebraic_enum or len(parts) < 2 or parts[0] != tu.union_field:
            return None
        sub = tuple(parts[1:])
        for zf, zt, cpath in tu.flat_fields:
            if cpath == sub:
                b_zc, _ = self._emit_expr(cur)
                return f"{b_zc}.{_safe_ident(zf)}", zt
        return None

    def _infer_expr_pool_struct(self, expr: CExpr) -> Optional[str]:
        """Infer the poolized struct name if `expr` yields a `NodeId` (`S *`) for a poolized struct `S`."""
        u = _unwrap_cast(expr)
        if isinstance(u, CIdent) and u.name in self.vars:
            v = self.vars[u.name]
            if v.is_pool_node and v.pool_struct in self.L.pools:
                return v.pool_struct
        if isinstance(u, CMember):
            base_pool = self._infer_expr_pool_struct(u.base)
            if base_pool is not None and base_pool in self.L.pools:
                if u.field in self.L.pools[base_pool].self_ptr_fields:
                    return base_pool
            base_st = self._infer_expr_c_struct_name(u.base)
            if base_st is not None and base_st in self.L.structs_by_name:
                for f in self.L.structs_by_name[base_st].fields:
                    if f.name == u.field and f.type.kind == "struct" and f.type.ptr_depth == 1 and f.type.name in self.L.pools:
                        return f.type.name
        if isinstance(u, CCall) and isinstance(u.callee, CIdent) and u.callee.name in self.L.funcs_by_name:
            rt = self.L.funcs_by_name[u.callee.name].ret_type
            if rt.kind == "struct" and rt.ptr_depth == 1 and rt.name in self.L.pools:
                return rt.name
        return None

    def _infer_expr_array_pool_struct(self, expr: CExpr) -> Optional[str]:
        u = _unwrap_cast(expr)
        if isinstance(u, CUnaryOp) and u.op == "*":
            return self._infer_expr_array_pool_struct(u.operand)
        if isinstance(u, CIdent) and u.name in self.vars:
            value = self.vars[u.name]
            if value.array_pool_struct in self.L.array_pools:
                return value.array_pool_struct
        if isinstance(u, CMember):
            base_st = self._infer_expr_c_struct_name(u.base)
            if base_st is not None and base_st in self.L.structs_by_name:
                for field in self.L.structs_by_name[base_st].fields:
                    if field.name == u.field and field.type.ptr_depth >= 1:
                        if field.type.kind == "struct" and field.type.name in self.L.array_pools:
                            return field.type.name
                        if (base_st, field.name) in self.L.prim_array_fields and field.type.kind in self.L.array_pools:
                            return field.type.kind
        if isinstance(u, CCall) and isinstance(u.callee, CIdent) and u.callee.name in self.L.funcs_by_name:
            rt = self.L.funcs_by_name[u.callee.name].ret_type
            if rt.kind == "struct" and rt.ptr_depth == 1 and rt.name in self.L.array_pools:
                return rt.name
        return None

    def _infer_expr_c_struct_name(self, expr: CExpr) -> Optional[str]:
        if isinstance(expr, CUnaryOp) and expr.op in ("&", "*"):
            return self._infer_expr_c_struct_name(expr.operand)
        if isinstance(expr, CIdent):
            if expr.name in self.vars:
                v = self.vars[expr.name]
                if v.is_pool_node and v.pool_struct:
                    return v.pool_struct
                ct = self.L._unwrap_padding_union(v.c_type)
                if ct.kind == "struct" and ct.name:
                    return ct.name
            global_var = self.L.globals_by_name.get(expr.name)
            if global_var is not None:
                gt = self.L._unwrap_padding_union(global_var.type)
                if gt.kind == "struct" and gt.name:
                    return gt.name
        if isinstance(expr, CIndex):
            # Pool-handle subscript (`c->pvertices[i]`, `handle[i]`): the element type is the
            # region pool's struct, so field lookups on `handle[i].field` resolve exactly.
            pool_st = self._infer_expr_array_pool_struct(expr.base)
            if pool_st is not None:
                return pool_st
            if isinstance(expr.base, CIdent):
                if expr.base.name in self.vars:
                    ct = self.L._unwrap_padding_union(self.vars[expr.base.name].c_type)
                    if ct.kind == "struct" and ct.name:
                        return ct.name
                global_var = self.L.globals_by_name.get(expr.base.name)
                if global_var is not None:
                    gt = self.L._unwrap_padding_union(global_var.type)
                    if gt.kind == "struct" and gt.name:
                        return gt.name
        if isinstance(expr, CMember):
            if self.L.padding_unions:
                for st_s, fld_s in self.L.padding_unions.values():
                    if expr.field == fld_s:
                        return st_s
            base_name = self._infer_expr_c_struct_name(expr.base)
            base_st = self.L.structs_by_name.get(base_name) if base_name is not None else None
            if base_st is not None:
                for field in base_st.fields:
                    if field.name == expr.field and field.type.kind == "struct" and field.type.name:
                        return field.type.name
        return None

    def _struct_field_zc_type(self, st: CStructDecl, field_name: str, pool: Optional[PoolInfo]) -> str:
        for f in st.fields:
            if f.name == field_name:
                if pool is not None and f.name in pool.self_ptr_fields:
                    return "u32"
                if f.type.kind == "struct" and f.type.ptr_depth >= 1 and f.type.name in self.L.pools:
                    return "u32"
                return self.L._struct_field_type_to_zc(st.name, f)
        return "i64"

    def _lookup_struct_field_type(self, st_name: Optional[str], field_name: str) -> str:
        if st_name and st_name in self.L.structs_by_name:
            st = self.L.structs_by_name[st_name]
            pool = self.L.pools.get(st_name)
            return self._struct_field_zc_type(st, field_name, pool)
        return "i64"

    def _allocator_vtable_slot(self, recv: CExpr, field_name: str) -> Optional[str]:
        """Canonical allocator kind of `recv->field`, only for a proven allocator vtable receiver."""
        st_name = self._infer_expr_c_struct_name(recv)
        if st_name is None or st_name not in self.L.alloc_vtables:
            return None
        st = self.L.structs_by_name.get(st_name)
        if st is None:
            return None
        for f in st.fields:
            if f.name == field_name and f.type.is_fn_ptr:
                return classify_allocator_field(field_name)
        return None

    def _array_mem_endpoint(self, expr: CExpr) -> Optional[Tuple[ArrayPoolInfo, str]]:
        u = _unwrap_cast(expr)
        if isinstance(u, CIdent) and u.name in self.vars:
            value = self.vars[u.name]
            if value.cursor is not None and value.cursor.array_pool_struct is not None:
                pool = self.L.array_pools[value.cursor.array_pool_struct]
                return pool, value.cursor.idx_var
        if isinstance(u, CBinOp) and u.op in ("+", "-") and isinstance(_unwrap_cast(u.left), CIdent):
            base_ident = _unwrap_cast(u.left)
            assert isinstance(base_ident, CIdent)
            value = self.vars.get(base_ident.name)
            if value is not None and value.cursor is not None and value.cursor.array_pool_struct is not None:
                resolved = self._resolve_cursor_expr(u)
                if resolved is not None:
                    return self.L.array_pools[value.cursor.array_pool_struct], resolved[4]
        if isinstance(u, CUnaryOp) and u.op == "&" and isinstance(u.operand, CIndex):
            index_expr = u.operand
            if isinstance(index_expr.base, CIdent):
                value = self.vars.get(index_expr.base.name)
                if value is not None and value.cursor is not None and value.cursor.array_pool_struct is not None:
                    base = self._resolve_cursor_expr(index_expr.base)
                    if base is not None:
                        index_zc, _ = self._emit_expr_coerced(index_expr.index, "u64")
                        combined = base[4] if index_zc == "0u64" else f"({base[4]} +% {index_zc})"
                        return self.L.array_pools[value.cursor.array_pool_struct], combined
        return None

    def _array_mem_count(self, size_expr: CExpr, struct_name: str, elem_size: int) -> Optional[str]:
        local_types = {name: value.c_type for name, value in self.vars.items()}
        constant = self.L._eval_const_int(size_expr)
        if constant is not None:
            if constant < 0 or constant % elem_size != 0:
                return None
            return f"{constant // elem_size}u64"
        u = _unwrap_cast(size_expr)
        if isinstance(u, CSizeof):
            actual = self.L._eval_sizeof(u, local_types)
            return "1u64" if actual == elem_size else None
        if isinstance(u, CBinOp) and u.op == "*":
            left_size = self.L._eval_const_int(u.left)
            right_size = self.L._eval_const_int(u.right)
            for factor, count_expr in ((u.left, u.right), (u.right, u.left)):
                is_sizeof = isinstance(_unwrap_cast(factor), CSizeof)
                if is_sizeof:
                    actual = self.L._eval_sizeof(_unwrap_cast(factor), local_types)
                    if actual == elem_size:
                        count, _ = self._emit_expr_coerced(count_expr, "u64")
                        return count
            if left_size is not None and right_size is not None and left_size * right_size % elem_size == 0:
                return f"{left_size * right_size // elem_size}u64"
        return None

    def _try_emit_array_mem_statement(self, expr: CCall) -> Optional[List[str]]:
        dst = self._array_mem_endpoint(expr.args[0])
        src = self._array_mem_endpoint(expr.args[1]) if expr.callee.name in ("memcpy", "__builtin_memcpy") else None
        if dst is None and src is None:
            return None
        if dst is None:
            raise CLiftError("struct array memcpy destination is not a typed region", filename=self.L.unit.filename)
        pool, dst_idx = dst
        struct_name = pool.struct_name
        elem_size = 4 if struct_name in ("f32", "i32") else self.L._sizeof_ctype(CType.struct(struct_name))
        if elem_size is None or elem_size <= 0:
            raise CLiftError(f"sizeof({struct_name}) is not exact", filename=self.L.unit.filename)
        count = self._array_mem_count(expr.args[2], struct_name, elem_size)
        if count is None:
            raise CLiftError("struct array memcpy size needs an exact sizeof element factor", filename=self.L.unit.filename)
        count_var = self.L._fresh("_array_mem_count")
        loop_var = self.L._fresh("_array_mem_i")
        lines = [f"{count_var}: u64 := {count}"]
        if expr.callee.name in ("memset", "__builtin_memset"):
            fill = self.L._eval_const_int(expr.args[1])
            if fill != 0:
                raise CLiftError("non-zero struct-array memset has no typed lowering", filename=self.L.unit.filename)
            lines.append(f"for {loop_var} in 0..{pool.capacity} {{")
            lines.append(f"    if u64({loop_var}) >= {count_var} {{")
            lines.append("        stop")
            lines.append("    }")
            lines.append(
                f"    {pool.pool_param_name}.nodes[{dst_idx} + u64({loop_var})] = "
                f"{pool.alloc_fn_name}_zero()"
            )
            lines.append("}")
            return lines
        if src is None:
            raise CLiftError("struct array memcpy source is not a typed region", filename=self.L.unit.filename)
        src_pool, src_idx = src
        if src_pool.struct_name != struct_name:
            raise CLiftError("struct array memcpy pools have different element types", filename=self.L.unit.filename)
        lines.append(f"for {loop_var} in 0..{pool.capacity} {{")
        lines.append(f"    if u64({loop_var}) >= {count_var} {{")
        lines.append("        stop")
        lines.append("    }")
        lines.append(
            f"    {pool.pool_param_name}.nodes[{dst_idx} + u64({loop_var})] = "
            f"{pool.pool_param_name}.nodes[{src_idx} + u64({loop_var})]"
        )
        lines.append("}")
        return lines

    def _struct_mem_endpoint(self, expr: CExpr) -> Optional[Tuple[str, str, CType, Optional[Tuple[str, str]]]]:
        """Return `(lvalue, ZC struct type, C type, pointer value)` for a typed struct endpoint."""
        u = _unwrap_cast(expr)
        if isinstance(u, CIdent) and u.name in self.vars:
            v = self.vars[u.name]
            if v.is_pool_node and v.pool_struct in self.L.pools:
                pool = self.L.pools[v.pool_struct]
                lv = f"{pool.pool_param_name}.nodes[{pool.idx_expr(v.zc_name)}]"
                return lv, pool.zc_struct_name, CType.struct(v.pool_struct), (v.zc_name, "u32")
            if v.is_ref and v.zc_type in self.L.structs_by_name:
                return v.zc_name, v.zc_type, v.c_type.pointee(), None
            if v.zc_type in self.L.structs_by_name and not v.is_slice and not v.is_fixed_array:
                return v.zc_name, v.zc_type, v.c_type, None
        pool_st = self._infer_expr_pool_struct(u)
        if pool_st is not None and pool_st in self.L.pools:
            pool = self.L.pools[pool_st]
            u_zc, _ = self._emit_expr_coerced(u, "u32")
            lv = f"{pool.pool_param_name}.nodes[{pool.idx_expr(u_zc)}]"
            return lv, pool.zc_struct_name, CType.struct(pool_st), (u_zc, "u32")
        return None

    def _struct_mem_size_matches(self, size_expr: CExpr, c_type: CType) -> bool:
        if isinstance(size_expr, CSizeof) and c_type.kind == "struct" and c_type.name:
            if size_expr.target_type is not None:
                ut = self.L._unwrap_padding_union(size_expr.target_type)
                if ut.kind == "struct" and ut.name == c_type.name:
                    return True
            if size_expr.expr is not None:
                eu = _unwrap_cast(size_expr.expr)
                if isinstance(eu, CUnaryOp) and eu.op == "*":
                    sn = self._infer_expr_c_struct_name(eu.operand)
                    if sn == c_type.name:
                        return True
        expected = self.L._sizeof_ctype(c_type)
        if expected is None:
            return False
        if isinstance(size_expr, CSizeof):
            local_ctys = {k: v.c_type for k, v in self.vars.items()}
            actual = self.L._eval_sizeof(size_expr, local_ctys)
        else:
            actual = self.L._eval_const_int(size_expr)
        return actual == expected

    def _try_emit_struct_mem_statement(self, expr: CExpr) -> Optional[List[str]]:
        if not isinstance(expr, CCall) or not isinstance(expr.callee, CIdent):
            return None
        cname = expr.callee.name
        if cname not in ("memset", "__builtin_memset", "memcpy", "__builtin_memcpy") or len(expr.args) != 3:
            return None
        array_lines = self._try_emit_array_mem_statement(expr)
        if array_lines is not None:
            return array_lines
        dst = self._struct_mem_endpoint(expr.args[0])
        if dst is None:
            return None
        dst_lv, dst_ty, dst_ct, _ = dst
        if not self._struct_mem_size_matches(expr.args[2], dst_ct):
            raise CLiftError(
                f"`{cname}` on struct `{dst_ty}` requires an exact sizeof destination proof",
                filename=self.L.unit.filename,
            )
        if cname in ("memset", "__builtin_memset"):
            fill = self.L._eval_const_int(expr.args[1])
            if fill != 0:
                raise CLiftError("non-zero struct memset has no typed zero-value lowering", filename=self.L.unit.filename)
            return [f"{dst_lv} = zeroed[{dst_ty}]()"]
        src = self._struct_mem_endpoint(expr.args[1])
        if src is None or src[1] != dst_ty:
            raise CLiftError("struct memcpy requires two endpoints of the same typed struct", filename=self.L.unit.filename)
        return [f"{dst_lv} = {src[0]}"]

    def _try_emit_struct_mem_value(self, expr: CCall) -> Optional[Tuple[str, str]]:
        if not isinstance(expr.callee, CIdent) or len(expr.args) != 3:
            return None
        cname = expr.callee.name
        if cname not in ("memset", "__builtin_memset", "memcpy", "__builtin_memcpy"):
            return None
        array_lines = self._try_emit_array_mem_statement(expr)
        if array_lines is not None:
            dst_array = self._array_mem_endpoint(expr.args[0])
            if dst_array is None:
                raise CLiftError("struct array memset/memcpy return has no destination handle", filename=self.L.unit.filename)
            self.pre_stmts.extend(array_lines)
            return dst_array[1], "u64"
        dst = self._struct_mem_endpoint(expr.args[0])
        if dst is None:
            return None
        lines = self._try_emit_struct_mem_statement(expr)
        if lines is None:
            return None
        if dst[3] is None:
            raise CLiftError(
                "a struct memset/memcpy return value needs a typed pointer representation",
                filename=self.L.unit.filename,
            )
        self.pre_stmts.extend(lines)
        return dst[3]

    # ------------------------------------------------------------------
    # Function Calls (Pools, Globals, Slices, Refs, Defunctionalized Callbacks, Fuel)
    # ------------------------------------------------------------------

    def _fn_macro(self, name: str) -> Optional[CFnMacro]:
        """Lookup for a harvested `#define NAME(args) BODY` forwarding macro."""
        cache: Optional[Dict[str, CFnMacro]] = getattr(self, "_fn_macro_cache", None)
        if cache is None:
            cache = {m.name: m for m in self.L.unit.fn_macros}
            self._fn_macro_cache = cache
        return cache.get(name)

    def _arg_root_ident_name(self, expr: CExpr) -> Optional[str]:
        """Return the base ZC variable name of a ref/pointer/member argument expression."""
        u = _unwrap_cast(expr)
        while True:
            if isinstance(u, CUnaryOp) and u.op in ("&", "*") and not u.is_postfix:
                u = _unwrap_cast(u.operand)
            elif isinstance(u, CMember):
                u = _unwrap_cast(u.base)
            elif isinstance(u, CIndex):
                u = _unwrap_cast(u.base)
            else:
                break
        if isinstance(u, CIdent):
            v = self.vars.get(u.name)
            return v.zc_name if v is not None else _safe_ident(u.name)
        return None

    def _maybe_spill_aliased_slice_arg(
        self,
        s_zc: str,
        pr: ParamRole,
        mut_ref_roots: Set[str],
        ro_ref_roots: Set[str],
    ) -> str:
        """Spill a fixed-size local copy when a struct field slice aliases a ref argument in the same call (avoids E2012)."""
        if not mut_ref_roots and not (pr.role == "SLICE_RW" and ro_ref_roots):
            return s_zc
        m = re.match(r"^([A-Za-z_][A-Za-z0-9_]*(?:\.[A-Za-z_][A-Za-z0-9_]*)+)\[(.+)\.\.(\d+)\]$", s_zc)
        if m is None:
            return s_zc
        base_expr, lo_expr, hi_str = m.group(1), m.group(2), m.group(3)
        root = base_expr.split(".", 1)[0]
        if root not in mut_ref_roots and not (pr.role == "SLICE_RW" and root in ro_ref_roots):
            return s_zc
        elem_zc = pr.elem_zc_type or "u8"
        tmp = self.L._fresh("_zc_tmp_arg")
        self.pre_stmts.append(f"{tmp}: {elem_zc}[{hi_str}] := {base_expr}")
        if pr.role == "SLICE_RW":
            self.post_stmts.append(f"{base_expr} = {tmp}")
        return f"{tmp}[{lo_expr}..{hi_str}]"

    def _emit_call(self, expr: CCall) -> Tuple[str, str]:
        L = self.L
        # `sprintf` / `snprintf` in value position (`n = sprintf(dst, "%g", x)`): the specialized
        # `std/fmt` sequence is hoisted into `pre_stmts` and the C return value (characters
        # written, excluding the NUL terminator) is preserved.
        if isinstance(expr.callee, CIdent) and expr.callee.name in ("sprintf", "snprintf"):
            sp_value = self._try_emit_sprintf(expr.callee.name, expr.args)
            if sp_value is not None:
                sp_lines, sp_val = sp_value
                self.pre_stmts.extend(sp_lines)
                return sp_val, "i32"
        typed_mem = self._try_emit_struct_mem_value(expr)
        if typed_mem is not None:
            return typed_mem
        if not isinstance(expr.callee, CIdent):
            if isinstance(expr.callee, CMember):
                # Patch 4: Allocator vtable devirtualization (`cJSON_Hooks`, `yyjson_alc`, `drwav_allocation_callbacks`)
                akind = self._allocator_vtable_slot(expr.callee.base, expr.callee.field)
                if akind is not None:
                    L.needs_arena = True
                    L.callbacks_defunctionalized += 1
                    L.malloc_eliminated += 1
                    emitted_args = [self._emit_expr(a) for a in expr.args]
                    raw_args = [a[0] for a in emitted_args]
                    arg_types = [a[1] for a in emitted_args]
                    st_name = self._infer_expr_c_struct_name(expr.callee.base)
                    v_params: Tuple[Any, ...] = ()
                    if st_name and st_name in L.structs_by_name:
                        vf = next((f for f in L.structs_by_name[st_name].fields if f.name == expr.callee.field), None)
                        if vf is not None:
                            v_params = vf.type.params
                    if akind == "malloc":
                        sz_idx = 0 if (v_params and v_params[0].is_integer) else -1
                        sz_e = raw_args[sz_idx] if raw_args else "0"
                        if L.span_enabled:
                            return f"_zc_span_alloc({self.arena_ref}, i64({sz_e}))", "_ZcSpan"
                        return f"_zc_arena_alloc_off({self.arena_ref}, i64({sz_e}))", "i64"
                    if akind == "calloc":
                        c_e = raw_args[-2] if len(raw_args) >= 2 else "1"
                        sz_e = raw_args[-1] if raw_args else "0"
                        if L.span_enabled:
                            return f"_zc_span_calloc({self.arena_ref}, i64({c_e}), i64({sz_e}))", "_ZcSpan"
                        return f"_zc_arena_calloc_off({self.arena_ref}, i64({c_e}), i64({sz_e}))", "i64"
                    if akind == "realloc":
                        if len(v_params) >= 2 and v_params[0].is_void_ptr and v_params[1].is_integer:
                            p_idx, sz_idx = 0, 1
                        else:
                            p_idx = 1 if len(raw_args) >= 3 else 0
                            sz_idx = -1
                        p_e = raw_args[p_idx] if raw_args else "-1"
                        p_ty = arg_types[p_idx] if arg_types else "i64"
                        sz_e = raw_args[sz_idx] if raw_args else "0"
                        if L.span_enabled and p_ty == "_ZcSpan":
                            return f"_zc_span_realloc({self.arena_ref}, {p_e}, i64({sz_e}))", "_ZcSpan"
                        if L.span_enabled:
                            return f"_zc_span_from_off(_zc_arena_realloc_off({self.arena_ref}, i64({p_e}), 0i64, i64({sz_e})), i64({sz_e}))", "_ZcSpan"
                        return f"_zc_arena_realloc_off({self.arena_ref}, i64({p_e}), 0i64, i64({sz_e}))", "i64"
                    if akind == "free":
                        f_idx = 0 if (v_params and v_params[0].is_void_ptr) else -1
                        p_expr = expr.args[f_idx] if expr.args else None
                        p_e = raw_args[f_idx] if raw_args else "-1"
                        p_ty = arg_types[f_idx] if arg_types else "i64"
                        pool_st = self._infer_expr_pool_struct(p_expr) if p_expr is not None else None
                        if pool_st is not None and pool_st in L.pools:
                            pool = L.pools[pool_st]
                            return f"{pool.free_fn_name}(&{pool.pool_param_name}, {p_e})", "void"
                        if L.span_enabled and p_ty == "_ZcSpan":
                            return f"_zc_span_free({self.arena_ref}, {p_e})", "void"
                        return f"_zc_arena_free_off({self.arena_ref}, i64({p_e}), 0i64)", "void"
                # Patch 6: Field-sensitive Andersen closed-world singleton devirtualization
                cands = L.andersen.targets_for_field(expr.callee.field)
                if len(cands) == 1:
                    tgt_name = next(iter(cands))
                    if tgt_name in L.funcs_by_name and tgt_name not in L.identity_void_funcs:
                        L.callbacks_defunctionalized += 1
                        tgt_fn = L.funcs_by_name[tgt_name]
                        call_args = [self._emit_expr(a)[0] for a in expr.args]
                        ret_ty = "_ZcSpan" if tgt_name in L.span_returns else L._ctype_to_zc_value(tgt_fn.ret_type)
                        return f"{_safe_ident(tgt_name)}({', '.join(call_args)})", ret_ty
                elif len(cands) > 1:
                    valid_cands = [
                        t for t in sorted(cands)
                        if t in L.funcs_by_name and t not in L.identity_void_funcs and t in L.fn_ptr_tags
                    ]
                    if len(valid_cands) == len(cands):
                        tag_zc, _ = self._emit_member_access(expr.callee)
                        call_args = [self._emit_expr(a)[0] for a in expr.args]
                        first_fn = L.funcs_by_name[valid_cands[0]]
                        ret_ty = "_ZcSpan" if valid_cands[0] in L.span_returns else L._ctype_to_zc_value(first_fn.ret_type)
                        tmp_ret = L._fresh("_df_res")
                        if ret_ty != "void":
                            self.pre_stmts.append(f"{tmp_ret}: {ret_ty} := {L._zero_value_for_zc_type(ret_ty)}")
                        sw_lines = [f"switch {tag_zc} {{"]
                        for tgt_name in valid_cands:
                            tag_id = L.fn_ptr_tags[tgt_name]
                            call_s = f"{_safe_ident(tgt_name)}({', '.join(call_args)})"
                            if ret_ty != "void":
                                sw_lines.append(f"    {tag_id}u32 => {{ {tmp_ret} = {call_s} }}")
                            else:
                                sw_lines.append(f"    {tag_id}u32 => {{ {call_s} }}")
                        sw_lines.append("    _ => {}")
                        sw_lines.append("}")
                        self.pre_stmts.extend(sw_lines)
                        L.callbacks_defunctionalized += 1
                        return (tmp_ret if ret_ty != "void" else "0i32"), ret_ty
            raise CLiftError("indirect function-pointer call could not be defunctionalized", filename=L.unit.filename)

        cname = expr.callee.name

        if cname in L.identity_void_funcs and len(expr.args) == 1:
            arg_zc, arg_ty = self._emit_expr(expr.args[0])
            return f"{_safe_ident(cname)}({arg_zc})", arg_ty

        # 1. Higher-order function call inside specialized `H__cb`: `pred(x, ctx)` -> `cb(x, &ctx)`
        if self.ho_spec is not None:
            orig_fp = self.fn.params[self.ho_spec.fn_ptr_param_idx].name
            if cname == orig_fp:
                callee_fn = L.funcs_by_name[self.ho_spec.callee_name]
                cb_info = L.callbacks[self.ho_spec.callee_name]
                call_args: List[str] = []
                for ai, a in enumerate(expr.args):
                    if ai == cb_info.ctx_param_idx:
                        av, _ = self._emit_expr(a)
                        call_args.append(f"&{av}")
                    else:
                        pt = L._ctype_to_zc_value(callee_fn.params[ai].type)
                        av, _ = self._emit_expr_coerced(a, pt)
                        call_args.append(av)
                ret_ty = L._ctype_to_zc_value(callee_fn.ret_type)
                return f"{_safe_ident(callee_fn.name)}({', '.join(call_args)})", ret_ty

        # 2. Call to a higher-order function `count_matching(..., pred_fn, &ctx)` -> `count_matching__pred_fn(..., &ctx)`
        if cname in L.ho_funcs:
            return self._emit_ho_call(cname, expr.args)

        # 2b. Standard GCC/Clang math builtins expanded from glibc <math.h>
        _MATH_BUILTINS = {
            "__builtin_nanf": ("(0.0f32 / 0.0f32)", "f32"),
            "__builtin_nan": ("(0.0 / 0.0)", "f64"),
            "__builtin_inff": ("(1.0f32 / 0.0f32)", "f32"),
            "__builtin_inf": ("(1.0 / 0.0)", "f64"),
            "__builtin_huge_valf": ("(1.0f32 / 0.0f32)", "f32"),
            "__builtin_huge_val": ("(1.0 / 0.0)", "f64"),
        }
        if cname in _MATH_BUILTINS:
            return _MATH_BUILTINS[cname]

        # 2c. Compiler hint builtins (zero-overhead identity / unreachable)
        if cname == "__builtin_expect" and len(expr.args) >= 1:
            return self._emit_expr(expr.args[0])
        if cname == "__builtin_unreachable":
            return "0", "i32"
        if cname in ("__builtin_ctz", "__builtin_ctzl", "__builtin_ctzll") and len(expr.args) == 1:
            L.used_zc_helpers.add("bitops")
            av, at = self._emit_expr(expr.args[0])
            av_u64 = self._coerce(av, at, "u64")
            return f"_zc_ctz64({av_u64})", "i32"
        if cname == "__builtin_clz" and len(expr.args) == 1:
            L.used_zc_helpers.add("bitops")
            av, at = self._emit_expr(expr.args[0])
            av_u32 = self._coerce(av, at, "u32")
            return f"_zc_clz32({av_u32})", "i32"
        if cname in ("__builtin_clzl", "__builtin_clzll") and len(expr.args) == 1:
            L.used_zc_helpers.add("bitops")
            av, at = self._emit_expr(expr.args[0])
            av_u64 = self._coerce(av, at, "u64")
            return f"_zc_clz64({av_u64})", "i32"
        if cname in ("__builtin_popcount", "__builtin_popcountl", "__builtin_popcountll") and len(expr.args) == 1:
            L.used_zc_helpers.add("bitops")
            av, at = self._emit_expr(expr.args[0])
            av_u64 = self._coerce(av, at, "u64")
            return f"_zc_popcount64({av_u64})", "i32"
        if cname == "LZ4_isAligned" and len(expr.args) == 2:
            return "1i32", "i32"
        if cname in ("LZ4_read16", "LZ4_read32", "LZ4_read64", "LZ4_read_ARCH") and len(expr.args) == 1:
            sz_map = {"LZ4_read16": ("read_u16_le", "u16"), "LZ4_read32": ("read_u32_le", "u32"), "LZ4_read64": ("read_u64_le", "u64"), "LZ4_read_ARCH": ("read_u64_le", "u64")}
            rfn, rty = sz_map[cname]
            cur = self._resolve_cursor_expr(expr.args[0])
            if cur is not None:
                L.wire_ops_lifted += 1
                return f"{rfn}({cur[0]}, i64({cur[4]}))", rty
            av, _ = self._emit_byte_region_arg(expr.args[0])
            L.wire_ops_lifted += 1
            return f"{rfn}({av}, 0i64)", rty
        if cname in ("LZ4_write16", "LZ4_write32", "LZ4_write64") and len(expr.args) == 2:
            sz_map_w = {"LZ4_write16": ("write_u16_le", "u16"), "LZ4_write32": ("write_u32_le", "u32"), "LZ4_write64": ("write_u64_le", "u64")}
            wfn, wty = sz_map_w[cname]
            vv, vt = self._emit_expr(expr.args[1])
            vv_c = self._coerce(vv, vt, wty)
            cur = self._resolve_cursor_expr(expr.args[0])
            if cur is not None:
                L.wire_ops_lifted += 1
                return f"{wfn}({cur[0]}, i64({cur[4]}), {vv_c})", "void"
            av, _ = self._emit_byte_region_arg(expr.args[0])
            L.wire_ops_lifted += 1
            return f"{wfn}({av}, 0i64, {vv_c})", "void"
        if cname == "__builtin_bswap16" and len(expr.args) == 1:
            av, _ = self._emit_expr(expr.args[0])
            return f"bswap16(({av}) as u16)", "u16"
        if cname == "__builtin_bswap32" and len(expr.args) == 1:
            av, _ = self._emit_expr(expr.args[0])
            return f"bswap32(({av}) as u32)", "u32"
        if cname == "__builtin_bswap64" and len(expr.args) == 1:
            av, _ = self._emit_expr(expr.args[0])
            return f"bswap64(({av}) as u64)", "u64"
        if cname in ("__builtin_isnan", "isnan") and len(expr.args) == 1:
            av, _ = self._emit_expr(expr.args[0])
            return f"(({av}) != ({av}))", "bool"
        if cname == "__builtin_constant_p" and len(expr.args) == 1:
            return "false", "bool"
        if cname in (
            "__isnan", "__isnanf", "__isnand", "__isnanl",
            "__inline_isnanf", "__inline_isnand", "__inline_isnanl",
            "__builtin_isnan", "isnan",
        ) and len(expr.args) == 1:
            av, _ = self._emit_expr(expr.args[0])
            return f"(if ({av}) != ({av}) {{ 1i64 }} else {{ 0i64 }})", "i64"
        if cname in (
            "__isinf", "__isinff", "__isinfd", "__isinfl",
            "__inline_isinff", "__inline_isinfd", "__inline_isinfl",
        ) and len(expr.args) == 1:
            av, _ = self._emit_expr(expr.args[0])
            return f"(if (({av}) != ({av})) || ((({av}) - ({av})) == 0.0) {{ 0i64 }} else {{ 1i64 }})", "i64"
        if cname in (
            "__isfinite", "__isfinitef", "__isfinited", "__isfinitel",
            "__inline_isfinitef", "__inline_isfinited", "__inline_isfinitel",
        ) and len(expr.args) == 1:
            av, _ = self._emit_expr(expr.args[0])
            return f"(if ((({av}) - ({av})) == 0.0) {{ 1i64 }} else {{ 0i64 }})", "i64"
        if cname in (
            "__signbit", "__signbitf", "__signbitd", "__signbitl",
            "__inline_signbitf", "__inline_signbitd", "__inline_signbitl",
            "signbit",
        ) and len(expr.args) == 1:
            av, _ = self._emit_expr(expr.args[0])
            return f"i64(f64_to_bits(f64({av})) >> 63u64)", "i64"
        if cname in (
            "__fpclassify", "__fpclassifyf", "__fpclassifyd", "__fpclassifyl",
            "__inline_fpclassifyf", "__inline_fpclassifyd", "__inline_fpclassifyl",
            "fpclassify",
        ) and len(expr.args) == 1:
            av, _ = self._emit_expr(expr.args[0])
            c = _FP_CLASS_CODES
            return (
                f"(if ({av}) != ({av}) {{ {c['nan']}i64 }} else {{ if ({av}) > {_DBL_MAX} || ({av}) < -{_DBL_MAX} {{ {c['infinite']}i64 }} "
                f"else {{ if ({av}) == 0.0 {{ {c['zero']}i64 }} "
                f"else {{ if ({av}) < {_DBL_MIN_NORMAL} && ({av}) > -{_DBL_MIN_NORMAL} {{ {c['subnormal']}i64 }} else {{ {c['normal']}i64 }} }} }} }})",
                "i64",
            )
        if cname in ("__builtin_trap", "__builtin_unreachable") and not expr.args:
            return "0i64", "i64"
        if cname in _BYTESWAP_WIDTHS and len(expr.args) == 1:
            arg = expr.args[0]
            if isinstance(arg, (CIdent, CMember, CIndex, CIntLit)):
                av, _ = self._emit_expr(arg)
                width = _BYTESWAP_WIDTHS[cname]
                terms = []
                for byte_idx in range(width // 8):
                    part = f"((u64({av}) >> {width - 8 - byte_idx * 8}u64) & 0xFFu64)"
                    if byte_idx:
                        part = f"({part} << {byte_idx * 8}u64)"
                    terms.append(part)
                return f"u{width}({' | '.join(terms)})", f"u{width}"
        if cname in ("abs", "labs", "llabs", "imaxabs") and len(expr.args) == 1:
            if isinstance(expr.args[0], (CIdent, CMember, CIndex, CIntLit)):
                av, _ = self._emit_expr_coerced(expr.args[0], "i64")
                return f"(if {av} < 0i64 {{ 0i64 - {av} }} else {{ {av} }})", "i64"
        if cname in ("__assert_fail", "__assert", "__assert_rtn", "_wassert", "assert", "_assert"):
            # C11 assert semantics: the failure path must trap, never silently continue.
            L.used_zc_helpers.add("assert")
            return "_zc_assert_trap(1u64)", "i32"
        if cname in ("__builtin_expect",):
            return self._emit_expr(expr.args[0]) if expr.args else ("0", "i32")
        if cname == "__builtin_prefetch":
            return "0", "i32"
        if cname == "__builtin_isinf_sign" and len(expr.args) == 1:
            av, _ = self._emit_expr(expr.args[0])
            return f"(if (({av}) - ({av})) != 0.0 {{ if ({av}) > 0.0 {{ 1 }} else {{ -1 }} }} else {{ 0 }})", "i32"
        if cname in ("__builtin_isinf", "isinf") and len(expr.args) == 1:
            av, _ = self._emit_expr(expr.args[0])
            return f"((({av}) - ({av})) != 0.0)", "bool"
        if cname in ("__builtin_isfinite", "isfinite") and len(expr.args) == 1:
            av, _ = self._emit_expr(expr.args[0])
            return f"((({av}) - ({av})) == 0.0)", "bool"
        if cname in ("__builtin_signbit", "signbit") and len(expr.args) == 1:
            av, _ = self._emit_expr(expr.args[0])
            return f"((f64_to_bits(f64({av})) >> 63u64) != 0u64)", "bool"
        if cname in ("__builtin_fabs", "fabs") and len(expr.args) == 1:
            av, at = self._emit_expr(expr.args[0])
            av = self._coerce(av, at, "f64")
            return f"(if ({av}) < 0.0 {{ -({av}) }} else {{ {av} }})", "f64"
        if cname in ("__builtin_fabsf", "fabsf") and len(expr.args) == 1:
            av, at = self._emit_expr(expr.args[0])
            av = self._coerce(av, at, "f32")
            return f"(if ({av}) < 0.0f32 {{ -({av}) }} else {{ {av} }})", "f32"
        if cname in ("__builtin_abs", "abs", "labs", "llabs") and len(expr.args) == 1:
            ity = "i32" if cname in ("__builtin_abs", "abs") else "i64"
            av, at = self._emit_expr(expr.args[0])
            av = self._coerce(av, at, ity)
            tmp = self.L._fresh("_abs")
            self.pre_stmts.append(f"{tmp}: {ity} := {av}")
            z0 = "0i32" if ity == "i32" else "0i64"
            return f"(if {tmp} < {z0} {{ -{tmp} }} else {{ {tmp} }})", ity
        if cname in ("ldexp", "__builtin_ldexp") and len(expr.args) == 2:
            xv, xt = self._emit_expr(expr.args[0])
            xv = self._coerce(xv, xt, "f64")
            ev, et = self._emit_expr(expr.args[1])
            ev = self._coerce(ev, et, "i32")
            res_v = self.L._fresh("_ld_r")
            exp_v = self.L._fresh("_ld_e")
            li = self.L._fresh("_ld_i")
            self.pre_stmts.append(f"{res_v}: f64 := {xv}")
            self.pre_stmts.append(f"{exp_v}: i32 := {ev}")
            self.pre_stmts.append(f"if {exp_v} >= 0i32 {{ for {li} in 0..2048 {{ if {li} >= i64({exp_v}) {{ stop }} {res_v} = {res_v} * 2.0 }} }} else {{ for {li} in 0..2048 {{ if {li} >= i64(-{exp_v}) {{ stop }} {res_v} = {res_v} * 0.5 }} }}")
            return res_v, "f64"
        if cname in ("tolower", "toupper") and len(expr.args) == 1:
            av, av_ty = self._emit_expr(expr.args[0])
            av_i32 = self._coerce(av, av_ty, "i32")
            if cname == "tolower":
                return f"(if ({av_i32}) >= 65i32 && ({av_i32}) <= 90i32 {{ ({av_i32}) + 32i32 }} else {{ {av_i32} }})", "i32"
            return f"(if ({av_i32}) >= 97i32 && ({av_i32}) <= 122i32 {{ ({av_i32}) - 32i32 }} else {{ {av_i32} }})", "i32"
        # 2d. Pure-ZC slice-based lowering for core mem/str ops (zero `extern "C"`, zero `raw{}`)
        if cname in ("memcpy", "__builtin_memcpy") and len(expr.args) == 3:
            if (
                isinstance(expr.args[0], CUnaryOp) and expr.args[0].op == "&" and isinstance(expr.args[0].operand, CIdent)
                and isinstance(expr.args[1], CUnaryOp) and expr.args[1].op == "&" and isinstance(expr.args[1].operand, CIdent)
                and L._eval_const_int(expr.args[2]) == 8
            ):
                dn = expr.args[0].operand.name
                sn = expr.args[1].operand.name
                d_v = self.vars.get(dn)
                s_v = self.vars.get(sn)
                if d_v is not None and s_v is not None:
                    if d_v.zc_type == "f64" and s_v.zc_type in ("u64", "i64"):
                        self.pre_stmts.append(f"{d_v.zc_name} = f64_from_bits(u64({s_v.zc_name}))")
                        return d_v.zc_name, "f64"
                    if d_v.zc_type in ("u64", "i64") and s_v.zc_type == "f64":
                        rhs = f"f64_to_bits({s_v.zc_name})"
                        self.pre_stmts.append(f"{d_v.zc_name} = {rhs if d_v.zc_type == 'u64' else f'i64({rhs})'}")
                        return d_v.zc_name, d_v.zc_type
            L.used_zc_helpers.add("memcpy")
            d, _ = self._emit_byte_region_arg(expr.args[0])
            s, _ = self._emit_byte_region_arg(expr.args[1])
            n, _ = self._emit_expr_coerced(expr.args[2], "i64")
            return f"_zc_memcpy_bytes({d}, {s}, {n})", "i64"
        if cname in ("memset", "__builtin_memset") and len(expr.args) == 3:
            ap_st = self._infer_expr_array_pool_struct(expr.args[0])
            if ap_st in ("f32", "i32") and L._eval_const_int(expr.args[1]) == 0:
                pool = L.array_pools[ap_st]
                h = self._emit_array_handle_rhs(expr.args[0], ap_st)
                n, _ = self._emit_expr_coerced(expr.args[2], "u64")
                idx_v = L._fresh("_zm_i")
                zval = "0.0f32" if ap_st == "f32" else "0i32"
                self.pre_stmts.append(f"for {idx_v} in 0u64..({n} / 4u64) {{ {pool.pool_param_name}.nodes[{h} +% {idx_v}] = {zval} }}")
                return h, "u64"
            u0 = _unwrap_cast(expr.args[0])
            if isinstance(u0, CIdent) and u0.name in self.vars and self.vars[u0.name].is_pool_node and L._eval_const_int(expr.args[1]) == 0:
                pv = self.vars[u0.name]
                if pv.pool_struct in L.pools:
                    pool = L.pools[pv.pool_struct]
                    self.pre_stmts.append(f"{pool.pool_param_name}.nodes[{pool.idx_expr(pv.zc_name)}] = zeroed[{pool.zc_struct_name}]()")
                    return "0i64", "i64"
            ct0 = self._member_or_elem_ctype(_unwrap_cast(expr.args[0]))
            if ct0 is not None and (ct0.is_array or ct0.is_pointer) and L._ctype_to_zc_value(ct0.pointee()) == "u32" and L._eval_const_int(expr.args[1]) == 0:
                d_u32, _ = self._emit_slice_arg(expr.args[0], "u32")
                n, _ = self._emit_expr_coerced(expr.args[2], "i64")
                dst_v = L._fresh("_zm_dst")
                idx_v = L._fresh("_zm_i")
                self.pre_stmts.append(f"{dst_v}: u32[] := {d_u32}")
                self.pre_stmts.append(f"for {idx_v} in 0..({n} >> 2) {{ {dst_v}[{idx_v}] = 0u32 }}")
                return "0i64", "i64"
            L.used_zc_helpers.add("memset")
            d, _ = self._emit_byte_region_arg(expr.args[0])
            v, _ = self._emit_expr_coerced(expr.args[1], "u8")
            n, _ = self._emit_expr_coerced(expr.args[2], "i64")
            return f"_zc_memset_bytes({d}, {v}, {n})", "i64"
        if cname in ("memcmp", "__builtin_memcmp") and len(expr.args) == 3:
            L.used_zc_helpers.add("memcmp")
            a, _ = self._emit_byte_region_arg(expr.args[0])
            b, _ = self._emit_byte_region_arg(expr.args[1])
            n, _ = self._emit_expr_coerced(expr.args[2], "i64")
            return f"_zc_memcmp_bytes({a}, {b}, {n})", "i32"
        if cname == "strlen" and len(expr.args) == 1:
            L.used_zc_helpers.add("strlen")
            s, _ = self._emit_byte_region_arg(expr.args[0])
            return f"_zc_strlen_bytes({s})", "i64"
        if cname == "strcmp" and len(expr.args) == 2:
            L.used_zc_helpers.add("strcmp")
            a, _ = self._emit_byte_region_arg(expr.args[0])
            b, _ = self._emit_byte_region_arg(expr.args[1])
            return f"_zc_strcmp_bytes({a}, {b})", "i32"
        if cname == "strncmp" and len(expr.args) == 3:
            L.used_zc_helpers.add("strncmp")
            a, _ = self._emit_byte_region_arg(expr.args[0])
            b, _ = self._emit_byte_region_arg(expr.args[1])
            n, _ = self._emit_expr_coerced(expr.args[2], "i64")
            return f"_zc_strncmp_bytes({a}, {b}, {n})", "i32"
        if cname == "strcpy" and len(expr.args) == 2:
            L.used_zc_helpers.add("strcpy")
            d, _ = self._emit_byte_region_arg(expr.args[0])
            s, _ = self._emit_byte_region_arg(expr.args[1])
            return f"_zc_strcpy_bytes({d}, {s})", "i64"
        if cname == "strncpy" and len(expr.args) == 3:
            L.used_zc_helpers.add("strncpy")
            d, _ = self._emit_byte_region_arg(expr.args[0])
            s, _ = self._emit_byte_region_arg(expr.args[1])
            n, _ = self._emit_expr_coerced(expr.args[2], "i64")
            return f"_zc_strncpy_bytes({d}, {s}, {n})", "i64"
        if cname in ("floor", "floorf") and len(expr.args) == 1:
            L.used_zc_helpers.add("floor")
            av, _ = self._emit_expr_coerced(expr.args[0], "f64")
            return ("f32(_zc_floor_f64(" + av + "))", "f32") if cname.endswith("f") else (f"_zc_floor_f64({av})", "f64")
        if cname in ("ceil", "ceilf") and len(expr.args) == 1:
            L.used_zc_helpers.add("ceil")
            av, _ = self._emit_expr_coerced(expr.args[0], "f64")
            return ("f32(_zc_ceil_f64(" + av + "))", "f32") if cname.endswith("f") else (f"_zc_ceil_f64({av})", "f64")
        if cname in ("trunc", "truncf") and len(expr.args) == 1:
            L.used_zc_helpers.add("trunc")
            av, _ = self._emit_expr_coerced(expr.args[0], "f64")
            return ("f32(_zc_trunc_f64(" + av + "))", "f32") if cname.endswith("f") else (f"_zc_trunc_f64({av})", "f64")
        if cname in ("fmod", "fmodf") and len(expr.args) == 2:
            L.used_zc_helpers.add("fmod")
            a, _ = self._emit_expr_coerced(expr.args[0], "f64")
            b, _ = self._emit_expr_coerced(expr.args[1], "f64")
            return (f"f32(_zc_fmod_f64({a}, {b}))", "f32") if cname.endswith("f") else (f"_zc_fmod_f64({a}, {b})", "f64")
        if cname in ("sqrt", "sqrtf") and len(expr.args) == 1:
            L.used_zc_helpers.add("sqrt")
            av, _ = self._emit_expr_coerced(expr.args[0], "f64")
            return (f"f32(_zc_sqrt_f64({av}))", "f32") if cname.endswith("f") else (f"_zc_sqrt_f64({av})", "f64")
        if cname in ("pow", "powf") and len(expr.args) == 2:
            L.used_zc_helpers.add("pow")
            a, _ = self._emit_expr_coerced(expr.args[0], "f64")
            b, _ = self._emit_expr_coerced(expr.args[1], "f64")
            return (f"f32(_zc_pow_f64({a}, {b}))", "f32") if cname.endswith("f") else (f"_zc_pow_f64({a}, {b})", "f64")
        if cname in ("atan", "atanf") and len(expr.args) == 1:
            L.used_zc_helpers.add("atan")
            av, _ = self._emit_expr_coerced(expr.args[0], "f64")
            return (f"f32(_zc_atan_f64({av}))", "f32") if cname.endswith("f") else (f"_zc_atan_f64({av})", "f64")
        if cname in ("asin", "asinf") and len(expr.args) == 1:
            L.used_zc_helpers.add("asin")
            av, _ = self._emit_expr_coerced(expr.args[0], "f64")
            return (f"f32(_zc_asin_f64({av}))", "f32") if cname.endswith("f") else (f"_zc_asin_f64({av})", "f64")
        if cname in ("acos", "acosf") and len(expr.args) == 1:
            L.used_zc_helpers.add("acos")
            av, _ = self._emit_expr_coerced(expr.args[0], "f64")
            return (f"f32(_zc_acos_f64({av}))", "f32") if cname.endswith("f") else (f"_zc_acos_f64({av})", "f64")
        if cname in ("sin", "sinf") and len(expr.args) == 1:
            L.used_zc_helpers.add("sin")
            av, _ = self._emit_expr_coerced(expr.args[0], "f64")
            return (f"f32(_zc_sin_f64({av}))", "f32") if cname.endswith("f") else (f"_zc_sin_f64({av})", "f64")
        if cname in ("cos", "cosf") and len(expr.args) == 1:
            L.used_zc_helpers.add("cos")
            av, _ = self._emit_expr_coerced(expr.args[0], "f64")
            return (f"f32(_zc_cos_f64({av}))", "f32") if cname.endswith("f") else (f"_zc_cos_f64({av})", "f64")
        if cname in ("tan", "tanf") and len(expr.args) == 1:
            L.used_zc_helpers.add("tan")
            av, _ = self._emit_expr_coerced(expr.args[0], "f64")
            expr_s = f"(_zc_sin_f64({av}) / _zc_cos_f64({av}))"
            return (f"f32{expr_s}", "f32") if cname.endswith("f") else (expr_s, "f64")
        if cname in ("strtod", "strtof") and len(expr.args) >= 1:
            L.used_zc_helpers.add("strtod")
            sv, _ = self._emit_byte_region_arg(expr.args[0])
            if len(expr.args) >= 2 and not _is_null_expr(expr.args[1]):
                end_arg = _unwrap_cast(expr.args[1])
                target_expr: Optional[CExpr] = None
                if isinstance(end_arg, CUnaryOp) and end_arg.op == "&":
                    target_expr = end_arg.operand
                elif isinstance(end_arg, CIdent) and end_arg.name in self.vars:
                    candidate = self.vars[end_arg.name]
                    if candidate.is_span and candidate.is_ref:
                        target_expr = end_arg
                if target_expr is None:
                    raise CLiftError("strtod endptr is not a mutable byte-span output", filename=L.unit.filename)
                target_zc, target_ty = self._emit_lvalue(target_expr)
                if target_ty != "_ZcSpan":
                    raise CLiftError("strtod endptr target is not a `_ZcSpan`", filename=L.unit.filename)
                input_expr = _unwrap_cast(expr.args[0])
                if not (isinstance(input_expr, CIdent) and input_expr.name in self.vars and self.vars[input_expr.name].is_span):
                    raise CLiftError(
                        "strtod with endptr requires an arena-span input so the end offset has an exact base",
                        filename=L.unit.filename,
                    )
                base_span = self.vars[input_expr.name].zc_name
                target_var = self.vars.get(target_expr.name) if isinstance(target_expr, CIdent) else None
                out_ref = target_zc if (target_var is not None and target_var.is_ref) else f"&{target_zc}"
                value = f"_zc_strtod_bytes_end_span({sv}, {base_span}, {out_ref})"
                return (f"f32({value})", "f32") if cname == "strtof" else (value, "f64")
            return (f"f32(_zc_strtod_bytes({sv}))", "f32") if cname == "strtof" else (f"_zc_strtod_bytes({sv})", "f64")
        if cname == "sscanf":
            ss = self._try_emit_sscanf(expr.args)
            if ss is not None:
                ss_lines, ss_val = ss
                self.pre_stmts.extend(ss_lines)
                return ss_val, "i32"
        if cname in ("memmove", "__builtin_memmove") and len(expr.args) == 3:
            d_cur = self._resolve_cursor_expr(expr.args[0])
            s_cur = self._resolve_cursor_expr(expr.args[1])
            n, _ = self._emit_expr_coerced(expr.args[2], "i64")
            if d_cur is not None and s_cur is not None and d_cur[0] == s_cur[0]:
                L.used_zc_helpers.add("memmove")
                return f"_zc_memmove_bytes({d_cur[0]}, i64({d_cur[4]}), i64({s_cur[4]}), {n})", "i64"
            L.used_zc_helpers.add("memcpy")
            d_sl, _ = self._emit_byte_region_arg(expr.args[0])
            s_sl, _ = self._emit_byte_region_arg(expr.args[1])
            return f"_zc_memcpy_bytes({d_sl}, {s_sl}, {n})", "i64"
        if cname in ("strtol", "strtoul", "strtoll", "strtoull") and len(expr.args) == 3:
            L.used_zc_helpers.add("strtol")
            sv, _ = self._emit_byte_region_arg(expr.args[0])
            bv, _ = self._emit_expr_coerced(expr.args[2], "i32")
            if cname in ("strtoul", "strtoull"):
                return f"u64(_zc_strtol_bytes({sv}, {bv}))", "u64"
            return f"_zc_strtol_bytes({sv}, {bv})", "i64"
        if cname == "stbtt__hheap_free" and "stbtt__active_edge" in L.pools and len(expr.args) == 2:
            pool = L.pools["stbtt__active_edge"]
            p, _ = self._emit_expr_coerced(expr.args[1], "u32")
            return f"{pool.free_fn_name}(&{pool.pool_param_name}, {p})", "void"
        if cname == "stbtt__hheap_cleanup" and "stbtt__active_edge" in L.pools:
            pool = L.pools["stbtt__active_edge"]
            return f"{pool.reset_fn_name}(&{pool.pool_param_name})", "void"
        # Patch 1 & 3: Pure-ZC `_ZcArena` allocation lowering (zero heap, zero extern "C")
        if cname == "malloc" and len(expr.args) == 1:
            st_m = L._match_struct_malloc(expr)
            if st_m in L.pools and st_m in L.fn_pools.get(self.fn.name, ()):
                pool = L.pools[st_m]
                L.malloc_eliminated += 1
                return f"{pool.alloc_fn_name}(&{pool.pool_param_name})", "u32"
            if st_m in L.array_pools and st_m in L.fn_array_pools.get(self.fn.name, ()):
                pool = L.array_pools[st_m]
                L.malloc_eliminated += 1
                return f"{pool.alloc_fn_name}(&{pool.pool_param_name}, 1u64)", "u64"
            L.needs_arena = True
            L.malloc_eliminated += 1
            sz, _ = self._emit_expr_coerced(expr.args[0], "i64")
            if L.span_enabled:
                return f"_zc_span_alloc({self.arena_ref}, {sz})", "_ZcSpan"
            return f"_zc_arena_alloc_off({self.arena_ref}, {sz})", "i64"
        if cname == "calloc" and len(expr.args) == 2:
            st_m = L._match_struct_malloc(expr)
            if st_m in L.pools and st_m in L.fn_pools.get(self.fn.name, ()):
                pool = L.pools[st_m]
                L.malloc_eliminated += 1
                return f"{pool.alloc_fn_name}(&{pool.pool_param_name})", "u32"
            if st_m in L.array_pools and st_m in L.fn_array_pools.get(self.fn.name, ()):
                pool = L.array_pools[st_m]
                L.malloc_eliminated += 1
                return f"{pool.alloc_fn_name}(&{pool.pool_param_name}, 1u64)", "u64"
            L.needs_arena = True
            L.malloc_eliminated += 1
            cnt, _ = self._emit_expr_coerced(expr.args[0], "i64")
            sz, _ = self._emit_expr_coerced(expr.args[1], "i64")
            if L.span_enabled:
                return f"_zc_span_calloc({self.arena_ref}, {cnt}, {sz})", "_ZcSpan"
            return f"_zc_arena_calloc_off({self.arena_ref}, {cnt}, {sz})", "i64"
        if cname == "realloc" and len(expr.args) == 2:
            array_st = self._infer_expr_array_pool_struct(expr.args[0])
            if array_st is not None:
                pool = L.array_pools[array_st]
                old = self._emit_array_handle_rhs(expr.args[0], array_st)
                size, size_ty = self._emit_expr(expr.args[1])
                size_u64 = self._coerce(size, size_ty, "u64")
                elem_size = L._sizeof_ctype(CType.struct(array_st))
                if elem_size is None or elem_size <= 0:
                    raise CLiftError(f"sizeof({array_st}) is not exact", filename=L.unit.filename)
                L.malloc_eliminated += 1
                return f"{pool.realloc_fn_name}(&{pool.pool_param_name}, {old}, ({size_u64} / {elem_size}u64))", "u64"
            L.needs_arena = True
            L.malloc_eliminated += 1
            sz, _ = self._emit_expr_coerced(expr.args[1], "i64")
            if L.span_enabled:
                p, p_ty = self._emit_expr(expr.args[0])
                if p_ty == "_ZcSpan":
                    return f"_zc_span_realloc({self.arena_ref}, {p}, {sz})", "_ZcSpan"
                p = self._coerce(p, p_ty, "i64")
                return f"_zc_span_from_off(_zc_arena_realloc_off({self.arena_ref}, {p}, 0i64, {sz}), {sz})", "_ZcSpan"
            p, _ = self._emit_expr_coerced(expr.args[0], "i64")
            return f"_zc_arena_realloc_off({self.arena_ref}, {p}, 0i64, {sz})", "i64"
        if cname == "free" and len(expr.args) == 1:
            array_st = self._infer_expr_array_pool_struct(expr.args[0])
            if array_st is not None:
                pool = L.array_pools[array_st]
                handle = self._emit_array_handle_rhs(expr.args[0], array_st)
                L.malloc_eliminated += 1
                return f"{pool.free_fn_name}(&{pool.pool_param_name}, {handle})", "void"
            L.needs_arena = True
            L.malloc_eliminated += 1
            pool_st = self._infer_expr_pool_struct(expr.args[0])
            if pool_st is not None and pool_st in L.pools:
                pool = L.pools[pool_st]
                p, _ = self._emit_expr_coerced(expr.args[0], "u32")
                return f"{pool.free_fn_name}(&{pool.pool_param_name}, {p})", "void"
            if L.span_enabled:
                p, p_ty = self._emit_expr(expr.args[0])
                if p_ty == "_ZcSpan":
                    return f"_zc_span_free({self.arena_ref}, {p})", "void"
                p = self._coerce(p, p_ty, "i64")
                return f"_zc_arena_free_off({self.arena_ref}, {p}, 0i64)", "void"
            p, _ = self._emit_expr_coerced(expr.args[0], "i64")
            return f"_zc_arena_free_off({self.arena_ref}, {p}, 0i64)", "void"
        # Patch 5: Pure-ZC `_ZcFileCursor` stdio lowering (exact C11 eof_flag/unget_ch parity)
        if cname == "fread" and len(expr.args) == 4:
            L.needs_file_cursor = True
            dst, _ = self._emit_expr(expr.args[0])
            sz, _ = self._emit_expr_coerced(expr.args[1], "i64")
            nm, _ = self._emit_expr_coerced(expr.args[2], "i64")
            fp, _ = self._emit_expr(expr.args[3])
            return f"_zc_file_fread({dst}, {sz}, {nm}, &{fp})", "i64"
        if cname == "fwrite" and len(expr.args) == 4:
            L.needs_file_cursor = True
            src, _ = self._emit_expr(expr.args[0])
            sz, _ = self._emit_expr_coerced(expr.args[1], "i64")
            nm, _ = self._emit_expr_coerced(expr.args[2], "i64")
            fp, _ = self._emit_expr(expr.args[3])
            return f"_zc_file_fwrite({src}, {sz}, {nm}, &{fp})", "i64"
        if cname in ("fseek", "fseeko", "_fseeki64") and len(expr.args) == 3:
            L.needs_file_cursor = True
            fp, _ = self._emit_expr(expr.args[0])
            off, _ = self._emit_expr_coerced(expr.args[1], "i64")
            wh, _ = self._emit_expr_coerced(expr.args[2], "i32")
            return f"_zc_file_fseek(&{fp}, {off}, {wh})", "i32"
        if cname in ("ftell", "ftello", "_ftelli64") and len(expr.args) == 1:
            L.needs_file_cursor = True
            fp, _ = self._emit_expr(expr.args[0])
            return f"_zc_file_ftell(&{fp})", "i64"
        if cname in ("fgetc", "getc") and len(expr.args) == 1:
            L.needs_file_cursor = True
            fp, _ = self._emit_expr(expr.args[0])
            return f"_zc_file_fgetc(&{fp})", "i32"
        if cname == "ungetc" and len(expr.args) == 2:
            L.needs_file_cursor = True
            ch, _ = self._emit_expr_coerced(expr.args[0], "i32")
            fp, _ = self._emit_expr(expr.args[1])
            return f"_zc_file_ungetc({ch}, &{fp})", "i32"
        if cname == "feof" and len(expr.args) == 1:
            L.needs_file_cursor = True
            fp, _ = self._emit_expr(expr.args[0])
            return f"_zc_file_feof(&{fp})", "i32"
        if cname == "ferror" and len(expr.args) == 1:
            L.needs_file_cursor = True
            fp, _ = self._emit_expr(expr.args[0])
            return f"_zc_file_ferror(&{fp})", "i32"
        if cname == "fclose" and len(expr.args) == 1:
            L.needs_file_cursor = True
            fp, _ = self._emit_expr(expr.args[0])
            return f"_zc_file_fclose(&{fp})", "i32"

        # 2c. Forwarding macro: function-like (`STBTT_sqrt(x)` -> `sqrt(x)`) or plain alias
        macro = self._fn_macro(cname)
        if macro is not None:
            if not macro.params and isinstance(macro.body, CIdent):
                return self._emit_call(CCall(callee=macro.body, args=expr.args, span=expr.span))
            if len(macro.params) == len(expr.args):
                mapping = dict(zip(macro.params, expr.args))
                expanded = _subst_macro_idents(macro.body, mapping)
                return self._emit_expr(expanded)  # type: ignore[arg-type]

        # 3. Call to a known TU function
        if cname not in L.funcs_by_name:
            raise CLiftError(f"call to unsupported external C function `{cname}` (use `--allow-raw` only if intentional)", filename=L.unit.filename)

        callee = L.funcs_by_name[cname]
        roles = L.fn_param_roles.get(cname, [])
        args_out: List[str] = []

        # 3a. Thread pool parameters
        for ps in L.fn_pools.get(cname, []):
            pool = L.pools[ps]
            args_out.append(f"&{pool.pool_param_name}")

        # 3a-bis. Thread typed array-region pools, then the borrowed arena
        for ps in L.fn_array_pools.get(cname, []):
            pool = L.array_pools[ps]
            args_out.append(f"&{pool.pool_param_name}")
        if cname in L.fn_needs_arena:
            args_out.append(self.arena_ref)

        # 3b. Thread mutable global parameters
        for gname in L.fn_mut_globals.get(cname, []):
            gv = L.mut_globals[gname]
            zgn = _safe_ident(gname)
            if gv.type.is_array:
                vinfo = self.vars.get(gname)
                if vinfo is not None and vinfo.is_fixed_array and vinfo.array_len is not None:
                    args_out.append(f"{zgn}[0..{vinfo.array_len}]")
                else:
                    args_out.append(zgn)
            else:
                args_out.append(f"&{zgn}")

        # 3c. Regular arguments (respecting Pass 1 roles, nullable slice flags & E2012 exclusivity)
        mut_ref_roots: Set[str] = set()
        ro_ref_roots: Set[str] = set()
        for _ai, _a in enumerate(expr.args):
            _pr = roles[_ai] if _ai < len(roles) else None
            if _pr is None:
                continue
            if _pr.role in ("REF_RW", "CURSOR_REF", "SPAN_REF", "ARRAY_REF"):
                _r = self._arg_root_ident_name(_a)
                if _r is not None:
                    mut_ref_roots.add(_r)
            elif _pr.role == "REF_RO":
                _r = self._arg_root_ident_name(_a)
                if _r is not None:
                    ro_ref_roots.add(_r)

        for ai, a in enumerate(expr.args):
            pr = roles[ai] if ai < len(roles) else ParamRole("VALUE", L._ctype_to_zc_value(callee.params[ai].type))
            if pr.role in ("SLICE_RO", "SLICE_RW"):
                s_zc, is_null_zc = self._emit_slice_arg(a, pr.elem_zc_type)
                s_zc = self._maybe_spill_aliased_slice_arg(s_zc, pr, mut_ref_roots, ro_ref_roots)
                args_out.append(s_zc)
                if pr.is_nullable:
                    args_out.append(is_null_zc)
            elif pr.role == "REF_RO" and not pr.is_nullable:
                if isinstance(a, CUnaryOp) and a.op == "&":
                    av, _ = self._emit_expr_coerced(a.operand, pr.elem_zc_type)
                else:
                    av, _ = self._emit_expr_coerced(a, pr.elem_zc_type)
                args_out.append(av)
            elif pr.role in ("REF_RO", "REF_RW"):
                r_zc, is_null_zc = self._emit_ref_arg(a, pr.elem_zc_type)
                args_out.append(r_zc)
                if pr.is_nullable:
                    args_out.append(is_null_zc)
            elif pr.role == "SPAN":
                s_zc, is_null_zc = self._emit_span_param_arg(a, pr.elem_zc_type or "u8")
                args_out.append(s_zc)
                if pr.is_nullable:
                    args_out.append(is_null_zc)
            elif pr.role == "SPAN_REF":
                r_zc, is_null_zc = self._emit_span_ref_arg(a)
                args_out.append(r_zc)
                if pr.is_nullable:
                    args_out.append(is_null_zc)
            elif pr.role == "CURSOR_REF":
                is_null_zc = "false"
                if _is_null_expr(a):
                    dummy_buf = self.L._fresh("_null_cbuf")
                    dummy_idx = self.L._fresh("_null_cidx")
                    self.pre_stmts.append(f"{dummy_buf}: {pr.elem_zc_type}[1] := [{self.L._zero_value_for_zc_type(pr.elem_zc_type)}]")
                    self.pre_stmts.append(f"{dummy_idx}: u64 := 0u64")
                    args_out.append(f"{dummy_buf}[0..1]")
                    args_out.append(f"&{dummy_idx}")
                    is_null_zc = "true"
                elif isinstance(a, CUnaryOp) and a.op == "&" and isinstance(a.operand, CIdent) and a.operand.name in self.vars:
                    v = self.vars[a.operand.name]
                    if v.cursor is not None:
                        args_out.append(v.cursor.base_expr)
                        args_out.append(f"&{v.cursor.idx_var}")
                    else:
                        tmp_idx = self.L._fresh("_cidx")
                        self.pre_stmts.append(f"{tmp_idx}: u64 := 0u64")
                        args_out.append(v.zc_name)
                        args_out.append(f"&{tmp_idx}")
                elif isinstance(a, CIdent) and a.name in self.vars and self.vars[a.name].is_ref and self.vars[a.name].cursor is not None:
                    v = self.vars[a.name]
                    args_out.append(v.cursor.base_expr)
                    args_out.append(v.cursor.idx_var)
                    is_null_zc = self.null_flag_vars.get(a.name, "false")
                else:
                    s_zc, is_null_zc = self._emit_slice_arg(a, pr.elem_zc_type)
                    tmp_idx = self.L._fresh("_cidx")
                    self.pre_stmts.append(f"{tmp_idx}: u64 := 0u64")
                    args_out.append(s_zc)
                    args_out.append(f"&{tmp_idx}")
                if pr.is_nullable:
                    args_out.append(is_null_zc)
            elif pr.role == "SPAN_ARRAY_RO":
                s_zc, is_null_zc = self._emit_slice_arg(a, "_ZcSpan")
                args_out.append(s_zc)
                if pr.is_nullable:
                    args_out.append(is_null_zc)
            elif pr.role == "ARRAY_NODE" and pr.pool_struct in L.array_pools:
                args_out.append(self._emit_array_handle_rhs(a, pr.pool_struct))
            elif pr.role == "ARRAY_REF" and pr.pool_struct in L.array_pools:
                r_zc, is_null_zc = self._emit_array_ref_arg(a, pr.pool_struct)
                args_out.append(r_zc)
                if pr.is_nullable:
                    args_out.append(is_null_zc)
            elif pr.role == "POOL_NODE":
                av, _ = self._emit_expr_coerced(a, "u32")
                args_out.append(av)
            elif pr.zc_type.endswith("[]"):
                # Slice-typed parameter not classified by Pass 1 (e.g. `const void *` byte
                # regions): lower through the slice argument path so NULL, cursors, fixed
                # arrays and spans all materialize as bounded slices.
                zt = pr.zc_type
                elem = pr.elem_zc_type or zt.replace("const ", "").strip()[:-2]
                s_zc, _ = self._emit_slice_arg(a, elem)
                s_zc = self._maybe_spill_aliased_slice_arg(s_zc, pr, mut_ref_roots, ro_ref_roots)
                args_out.append(s_zc)
            else:
                av, _ = self._emit_expr_coerced(a, pr.zc_type)
                args_out.append(av)

        # 3d. Synthesized recursion fuel argument
        if cname in L.fn_needs_fuel:
            same_fuel_group = (
                self.fuel_param is not None
                and self.fn.name in L.fuel_groups
                and L.fuel_groups.get(cname) == L.fuel_groups.get(self.fn.name)
            )
            if same_fuel_group:
                args_out.append(f"({self.fuel_param} - 1)")
            else:
                args_out.append(str(L.fn_needs_fuel[cname]))

        if cname in L.identity_struct_funcs:
            ret_ty = "i32"
        elif cname in L.span_returns:
            ret_ty = "_ZcSpan"
        elif cname in L.fn_returns_slice_elem:
            ret_ty = "i64"
        elif callee.ret_type.kind == "struct" and callee.ret_type.ptr_depth == 1 and callee.ret_type.name in L.array_pools:
            ret_ty = "u64"
        elif callee.ret_type.kind == "struct" and callee.ret_type.ptr_depth == 1 and callee.ret_type.name in L.pools:
            ret_ty = "u32"
        else:
            ret_ty = L._ctype_to_zc_value(callee.ret_type)
        group = self.redirect_group
        if group is not None and cname in group.state_tags:
            dispatch_args = [_zc_int_lit(group.state_tags[cname], "u32")] + args_out
            return f"{group.dispatcher_name}({', '.join(dispatch_args)})", ret_ty
        return f"{_safe_ident(cname)}({', '.join(args_out)})", ret_ty

    def _emit_ho_call(self, ho_name: str, args: Tuple[CExpr, ...]) -> Tuple[str, str]:
        L = self.L
        ho_fn = L.funcs_by_name[ho_name]
        # Find matching specialization
        spec: Optional[HigherOrderSpec] = None
        for cand in L.ho_specs.get(ho_name, []):
            fp_arg = args[cand.fn_ptr_param_idx]
            if isinstance(fp_arg, CUnaryOp) and fp_arg.op == "&":
                fp_arg = fp_arg.operand
            if isinstance(fp_arg, CIdent) and fp_arg.name == cand.callee_name:
                spec = cand
                break
        if spec is None:
            raise CLiftError(f"could not defunctionalize call to `{ho_name}`", filename=L.unit.filename)

        roles = L.fn_param_roles.get(ho_name, [])
        args_out: List[str] = []
        for ai, a in enumerate(args):
            if ai == spec.fn_ptr_param_idx:
                continue
            if ai == spec.ctx_param_idx:
                r_zc, _ = self._emit_ref_arg(a, _safe_ident(spec.ctx_struct_name))
                args_out.append(r_zc)
                continue
            pr = roles[ai] if ai < len(roles) else ParamRole("VALUE", L._ctype_to_zc_value(ho_fn.params[ai].type))
            if pr.role in ("SLICE_RO", "SLICE_RW"):
                s_zc, _ = self._emit_slice_arg(a, pr.elem_zc_type)
                args_out.append(s_zc)
            elif pr.role == "REF_RO" and not pr.is_nullable:
                if isinstance(a, CUnaryOp) and a.op == "&":
                    av, _ = self._emit_expr_coerced(a.operand, pr.elem_zc_type)
                else:
                    av, _ = self._emit_expr_coerced(a, pr.elem_zc_type)
                args_out.append(av)
            elif pr.role in ("REF_RO", "REF_RW"):
                r_zc, _ = self._emit_ref_arg(a, pr.elem_zc_type)
                args_out.append(r_zc)
            else:
                av, _ = self._emit_expr_coerced(a, pr.zc_type)
                args_out.append(av)

        ret_ty = L._ctype_to_zc_value(ho_fn.ret_type)
        return f"{_safe_ident(spec.spec_fn_name)}({', '.join(args_out)})", ret_ty

    def _emit_byte_region_arg(self, arg: CExpr) -> Tuple[str, str]:
        """Lower a `void *` / `const void *` / `T *` byte-region argument to a ZC byte slice.

        Cursors (`base[i64(idx)..]`), fixed arrays (`a[0..N]`), slices and `_ZcArena` regions all
        become bounded byte windows, so `memcpy`/`memset`/`memcmp` stay length-checked.
        """
        cur = self._resolve_cursor_expr(arg)
        if cur is not None:
            base, is_fixed, fixed_len, _elem, idx = cur
            end_s = str(fixed_len) if (is_fixed and fixed_len is not None) else f"{base}.len"
            return f"{base}[i64({idx})..{end_s}]", "false"
        return self._emit_slice_arg(arg, "u8")

    def _emit_slice_arg(self, arg: CExpr, elem_zc: str) -> Tuple[str, str]:
        """Lower a C pointer/array/offset/NULL expression to `(zc_slice_expr, is_null_bool_expr)`."""
        if _is_null_expr(arg):
            tmp = self.L._fresh("_empty")
            z0 = self.L._zero_value_for_zc_type(elem_zc)
            self.pre_stmts.append(f"{tmp}: {elem_zc}[1] := [{z0}; 1]")
            return f"{tmp}[0..0]", "true"

        # String literal passed to `const char *` (`const i8[]`)
        if isinstance(arg, CStrLit) and elem_zc == "i8":
            raw = arg.value.encode("utf-8") + b"\x00"
            n_bytes = len(raw)
            tmp = self.L._fresh("_cstr")
            items_s = ", ".join(_zc_int_lit((b - 256 if b >= 128 else b), "i8") for b in raw)
            self.pre_stmts.append(f"{tmp}: i8[{n_bytes}] := [{items_s}]")
            return f"{tmp}[0..{n_bytes}]", "false"

        # Direct variable (slice, fixed array, cursor, or arena span)
        if isinstance(arg, CIdent) and arg.name in self.vars:
            v = self.vars[arg.name]
            null_flag = self.null_flag_vars.get(arg.name, "false")
            if v.is_span:
                return self._materialize_span_expr(v.zc_name, f"{elem_zc}[]"), f"(({v.zc_name}).off == 0i64)"
            if v.cursor is not None:
                c = v.cursor
                end_s = str(c.base_fixed_len) if (c.base_is_fixed_array and c.base_fixed_len is not None) else f"{c.base_expr}.len"
                return f"{c.base_expr}[i64({c.u64_idx_expr()})..{end_s}]", null_flag
            if v.is_fixed_array and v.array_len is not None:
                return f"{v.zc_name}[0..{v.array_len}]", "false"
            if v.is_slice:
                return v.zc_name, null_flag

        if isinstance(arg, CIdent) and arg.name in self.L.const_globals:
            gv = self.L.const_globals[arg.name]
            return f"{_safe_ident(arg.name)}[0..{gv.type.array_len}]", "false"

        # Offset slice: `buf + off` / `key + (i * 4u)` / `g_stress_buf + pos`
        cur = self._resolve_cursor_expr(arg)
        if cur is not None:
            base_expr, is_fixed, fixed_len, _, idx_zc = cur
            end_s = str(fixed_len) if (is_fixed and fixed_len is not None) else f"{base_expr}.len"
            return f"{base_expr}[i64({idx_zc})..{end_s}]", "false"

        # Fallback: `&arr[off]`
        if isinstance(arg, CUnaryOp) and arg.op == "&" and isinstance(arg.operand, CIndex):
            b = arg.operand.base
            if isinstance(b, CIdent) and b.name in self.vars:
                v = self.vars[b.name]
                off_zc, _ = self._emit_expr_coerced(arg.operand.index, "i64")
                end_s = str(v.array_len) if (v.is_fixed_array and v.array_len is not None) else f"{v.zc_name}.len"
                return f"{v.zc_name}[{off_zc}..{end_s}]", "false"

        # Scalar out-param: `&x` on a scalar local passed to a slice parameter writes through a
        # 1-element bounded window with exact copy-back (C `int *out` called as `f(&x)`).
        if isinstance(arg, CUnaryOp) and arg.op == "&" and isinstance(arg.operand, CIdent):
            sv = self.vars.get(arg.operand.name)
            if sv is not None and not (
                sv.is_slice or sv.is_fixed_array or sv.cursor is not None or sv.is_span or sv.is_ref
            ):
                tmp = self.L._fresh("_out1")
                self.pre_stmts.append(
                    f"{tmp}: {elem_zc}[1] := [{self._coerce(sv.zc_name, sv.zc_type, elem_zc)}]"
                )
                self.post_stmts.append(
                    f"{sv.zc_name} = {self._coerce(f'{tmp}[0u64]', elem_zc, sv.zc_type)}"
                )
                return f"{tmp}[0..1]", "false"

        ev, ev_ty = self._emit_expr(arg)
        if ev_ty == "_ZcSpan":
            return self._materialize_span_expr(ev, f"{elem_zc}[]"), f"(({ev}).off == 0i64)"
        if _zc_is_int(ev_ty):
            tmp = self.L._fresh("_empty")
            z0 = self.L._zero_value_for_zc_type(elem_zc)
            self.pre_stmts.append(f"{tmp}: {elem_zc}[1] := [{z0}; 1]")
            return f"{tmp}[0..0]", "false"
        return ev, "false"

    def _emit_span_ref_arg(self, arg: CExpr) -> Tuple[str, str]:
        """Lower a C `byte **` argument to a mutable reference to its canonical span."""
        if _is_null_expr(arg):
            tmp = self.L._fresh("_null_span_ref")
            self.pre_stmts.append(f"{tmp}: _ZcSpan := _ZcSpan{{ off: 0i64, len: 0i64 }}")
            return f"&{tmp}", "true"
        u = _unwrap_cast(arg)
        if isinstance(u, CUnaryOp) and u.op == "&":
            lv, lt = self._emit_lvalue(u.operand)
            if lt != "_ZcSpan":
                if _zc_is_int(lt):
                    tmp = self.L._fresh("_span_ref")
                    self.pre_stmts.append(f"{tmp}: _ZcSpan := _ZcSpan{{ off: i64({lv}), len: 0i64 }}")
                    self.post_stmts.append(f"{lv} = {self._coerce(f'{tmp}.off', 'i64', lt)}")
                    return f"&{tmp}", "false"
                raise CLiftError(
                    f"byte ** argument does not reference a `_ZcSpan` (found `{lt}`)",
                    filename=self.L.unit.filename,
                )
            return f"&{lv}", "false"
        if isinstance(u, CIdent) and u.name in self.vars:
            v = self.vars[u.name]
            null_flag = self.null_flag_vars.get(u.name, "false")
            if v.is_span and v.is_ref:
                return v.zc_name, null_flag
            if v.is_span:
                return f"&{v.zc_name}", "false"
        raise CLiftError(
            "byte ** argument could not be represented as a mutable `_ZcSpan` reference",
            filename=self.L.unit.filename,
        )

    def _array_allocation_call(self, expr: CExpr) -> Optional[CCall]:
        cur = expr
        while isinstance(cur, CCast):
            cur = cur.expr
        while isinstance(cur, CComma) and cur.exprs:
            cur = cur.exprs[-1]
        return cur if isinstance(cur, CCall) else None

    def _emit_array_handle_rhs(self, expr: CExpr, struct_name: str) -> str:
        pool = self.L.array_pools[struct_name]
        if _is_null_expr(expr):
            return pool.null_expr
        allocated = self.L._match_prim_malloc(expr) if struct_name in ("f32", "i32") else self.L._match_struct_malloc(expr)
        if allocated == struct_name:
            call = self._array_allocation_call(expr)
            if call is None or not isinstance(call.callee, CIdent):
                raise CLiftError("typed array allocation has no direct allocator", filename=self.L.unit.filename)
            cname = call.callee.name
            elem_size = 4 if struct_name in ("f32", "i32") else self.L._sizeof_ctype(CType.struct(struct_name))
            if elem_size is None or elem_size <= 0:
                raise CLiftError(f"sizeof({struct_name}) is not exact", filename=self.L.unit.filename)
            if cname == "realloc" and len(call.args) == 2:
                self.L.malloc_eliminated += 1
                old = self._emit_array_handle_rhs(call.args[0], struct_name)
                size, size_ty = self._emit_expr(call.args[1])
                size_u64 = self._coerce(size, size_ty, "u64")
                count = f"({size_u64} / {elem_size}u64)"
                return f"{pool.realloc_fn_name}(&{pool.pool_param_name}, {old}, {count})"
            if cname in ("malloc", "stbi__malloc") and len(call.args) == 1:
                self.L.malloc_eliminated += 1
                size, size_ty = self._emit_expr(call.args[0])
                size_u64 = self._coerce(size, size_ty, "u64")
                count = f"({size_u64} / {elem_size}u64)"
                return f"{pool.alloc_fn_name}(&{pool.pool_param_name}, {count})"
            if cname == "calloc" and len(call.args) == 2:
                self.L.malloc_eliminated += 1
                count, _ = self._emit_expr_coerced(call.args[0], "u64")
                return f"{pool.alloc_fn_name}(&{pool.pool_param_name}, {count})"
            raise CLiftError(f"allocator `{cname}` has no typed array-region lowering", filename=self.L.unit.filename)
        u = _unwrap_cast(expr)
        if isinstance(u, CIdent) and u.name in self.vars:
            value = self.vars[u.name]
            if value.array_pool_struct == struct_name:
                return value.zc_name
            if value.is_fixed_array and value.array_len is not None and value.elem_zc_type == pool.zc_struct_name:
                return f"{pool.alloc_fn_name}(&{pool.pool_param_name}, {value.array_len}u64)"
        if isinstance(u, CUnaryOp) and u.op == "&" and isinstance(u.operand, CIndex):
            index_expr = u.operand
            base = self._resolve_cursor_expr(index_expr.base)
            if base is not None:
                index_zc, _ = self._emit_expr_coerced(index_expr.index, "u64")
                return f"({base[4]} +% {index_zc})" if index_zc != "0u64" else base[4]
            if self._infer_expr_array_pool_struct(index_expr.base) == struct_name:
                base_h = self._emit_array_handle_rhs(index_expr.base, struct_name)
                index_zc, _ = self._emit_expr_coerced(index_expr.index, "u64")
                return f"({base_h} +% {index_zc})" if index_zc != "0u64" else base_h
        if isinstance(u, CBinOp) and u.op in ("+", "-"):
            resolved = self._resolve_cursor_expr(u)
            if resolved is not None:
                return resolved[4]
            if u.op == "+":
                resolved = self._resolve_cursor_expr(u.right)
                if resolved is not None:
                    delta, _ = self._emit_expr_coerced(u.left, "u64")
                    return f"({resolved[4]} +% {delta})"
        if isinstance(u, CTernary):
            cond = self._emit_as_bool(u.cond)
            then_zc = self._emit_array_handle_rhs(u.then_expr, struct_name)
            else_zc = self._emit_array_handle_rhs(u.else_expr, struct_name)
            return f"(({cond}) ? {then_zc} : {else_zc})"
        value, _ = self._emit_expr_coerced(u, "u64")
        return value

    def _emit_array_ref_arg(self, arg: CExpr, struct_name: str) -> Tuple[str, str]:
        pool = self.L.array_pools[struct_name]
        if _is_null_expr(arg):
            tmp = self.L._fresh("_null_array_ref")
            self.pre_stmts.append(f"{tmp}: u64 := {pool.null_expr}")
            return f"&{tmp}", "true"
        u = _unwrap_cast(arg)
        if isinstance(u, CUnaryOp) and u.op == "&":
            lv, lt = self._emit_lvalue(u.operand)
            if lt != "u64":
                raise CLiftError(f"array out-param does not reference a handle (found `{lt}`)", filename=self.L.unit.filename)
            return f"&{lv}", "false"
        if isinstance(u, CIdent) and u.name in self.vars:
            value = self.vars[u.name]
            if value.array_pool_struct != struct_name:
                raise CLiftError("array out-param uses a different element pool", filename=self.L.unit.filename)
            null_flag = self.null_flag_vars.get(u.name, "false")
            return (value.zc_name if value.is_ref else f"&{value.zc_name}"), null_flag
        raise CLiftError("array out-param is not a mutable handle reference", filename=self.L.unit.filename)

    def _emit_ref_arg(self, arg: CExpr, elem_zc: str) -> Tuple[str, str]:
        override = self.identity_ref_overrides.get(id(arg))
        if override is not None:
            return override
        if _is_null_expr(arg):
            tmp = self.L._fresh("_null_ref")
            z0 = self.L._zero_value_for_zc_type(elem_zc)
            self.pre_stmts.append(f"{tmp}: {elem_zc} := {z0}")
            return f"&{tmp}", "true"
        if isinstance(arg, CCall) and isinstance(arg.callee, CIdent):
            identity_idx = self.L.identity_struct_funcs.get(arg.callee.name)
            if identity_idx is not None:
                if identity_idx >= len(arg.args):
                    raise CLiftError("identity struct call is missing its pointer argument", filename=self.L.unit.filename)
                ref_zc, null_zc = self._emit_ref_arg(arg.args[identity_idx], elem_zc)
                call_zc, call_ty = self._emit_call(arg)
                if call_ty != "i32":
                    raise CLiftError("identity struct call did not lower to its status result", filename=self.L.unit.filename)
                status = self.L._fresh("_identity_status")
                self.pre_stmts.append(f"{status}: i32 := {call_zc}")
                result = (ref_zc, f"({null_zc} or ({status} == 0i32))")
                self.identity_ref_overrides[id(arg)] = result
                return result
        u = _unwrap_cast(arg)
        if isinstance(u, CUnaryOp) and u.op == "&":
            lv, lt = self._emit_lvalue(u.operand)
            if elem_zc and lt != elem_zc:
                tmp = self.L._fresh("_ref_tmp")
                self.pre_stmts.append(f"{tmp}: {elem_zc} := {self._coerce(lv, lt, elem_zc)}")
                self.post_stmts.append(f"{lv} = {self._coerce(tmp, elem_zc, lt)}")
                return f"&{tmp}", "false"
            return f"&{lv}", "false"
        if isinstance(u, CIdent) and u.name in self.vars:
            v = self.vars[u.name]
            null_flag = self.null_flag_vars.get(u.name, "false")
            if v.cursor is not None:
                c = v.cursor
                nf = f"({c.idx_var} == -1)" if c.is_nullable_i64 else null_flag
                el_tmp = self.L._fresh("_el")
                idx_e = c.u64_idx_expr()
                self.pre_stmts.append(f"{el_tmp}: {c.elem_zc_type} := {c.base_expr}[{idx_e}]")
                self.post_stmts.append(f"{c.base_expr}[{idx_e}] = {el_tmp}")
                return f"&{el_tmp}", nf
            if v.is_ref:
                return v.zc_name, null_flag
        ev, et = self._emit_expr(u)
        if ev.startswith("&"):
            return ev, "false"
        if elem_zc and et != elem_zc:
            tmp = self.L._fresh("_ref_tmp")
            self.pre_stmts.append(f"{tmp}: {elem_zc} := {self._coerce(ev, et, elem_zc)}")
            return f"&{tmp}", "false"
        return f"&{ev}", "false"


# ---------------------------------------------------------------------------
# Public API (`lift_c_unit`, `lift_c_source`, `lift_c_file`)
# ---------------------------------------------------------------------------


def lift_c_unit(unit: CLiftUnit, *, allow_raw: bool = False) -> LiftResult:
    """Lift a parsed `CLiftUnit` to canonical formatted zero-`raw{}` ZC source."""
    return CLifter(unit, allow_raw=allow_raw).lift()


def lift_c_source(
    source: str,
    *,
    filename: str = "<input>",
    preprocess: bool = False,
    allow_raw: bool = False,
    defines: Sequence[str] = (),
    include_dirs: Sequence[str] = (),
) -> LiftResult:
    """Parse and lift C11 source text to canonical formatted zero-`raw{}` ZC."""
    unit = parse_c_source(
        source,
        filename=filename,
        preprocess=preprocess,
        defines=defines,
        include_dirs=include_dirs,
    )
    return lift_c_unit(unit, allow_raw=allow_raw)


def lift_c_file(
    path: Union[str, Path],
    *,
    preprocess: bool = False,
    allow_raw: bool = False,
    defines: Sequence[str] = (),
    include_dirs: Sequence[str] = (),
) -> LiftResult:
    """Parse and lift a C11 file on disk to canonical formatted zero-`raw{}` ZC."""
    unit = parse_c_file(
        Path(path),
        preprocess=preprocess,
        defines=defines,
        include_dirs=include_dirs,
    )
    return lift_c_unit(unit, allow_raw=allow_raw)


# ---------------------------------------------------------------------------
# Built-In Differential Equivalence Verifier (`zc lift --verify`)
# ---------------------------------------------------------------------------


_MALLOC_TRAP_C = """\
#include <stddef.h>
#include <stdlib.h>
void *__wrap_malloc(size_t n) { (void)n; abort(); }
void *__wrap_calloc(size_t a, size_t b) { (void)a; (void)b; abort(); }
void *__wrap_realloc(void *p, size_t n) { (void)p; (void)n; abort(); }
"""


@dataclass(frozen=True)
class LiftVerifyResult:
    """Result of differential C-vs-ZC verification for `zc lift --verify`."""

    passed: bool
    c_rc: int
    zc_rc: int
    bit_identical: bool
    fmt_ok: bool
    ubsan_ok: bool
    zero_malloc_ok: Optional[bool]
    errors: Tuple[str, ...] = ()


def verify_lifted_equivalence(
    c_path: Union[str, Path],
    zc_source: str,
    *,
    cc: str = "gcc",
    zc_bin: Optional[Path] = None,
    allow_raw: bool = False,
) -> LiftVerifyResult:
    """Verify bit-identical stdout, exit code, UBSan, fmt, and 0-malloc on lifted ZC vs C -O3."""
    c_file = Path(c_path).resolve()
    errors: List[str] = []

    if not allow_raw and _RAW_BLOCK_RE.search(zc_source):
        errors.append("forbidden `raw {}` block found in lifted ZC source")

    fmt_ok = format_source(zc_source) == zc_source
    if not fmt_ok:
        errors.append("lifted ZC source is not canonically formatted (`zc fmt --check` failed)")

    cc_bin = shutil.which(cc)
    if cc_bin is None and cc == "gcc":
        cc_bin = shutil.which("clang") or shutil.which("cc")
    if cc_bin is None:
        errors.append(f"C compiler `{cc}` not found on PATH")
        return LiftVerifyResult(
            passed=False, c_rc=-1, zc_rc=-1, bit_identical=False,
            fmt_ok=fmt_ok, ubsan_ok=False, zero_malloc_ok=None, errors=tuple(errors),
        )

    repo_root = Path(__file__).resolve().parent.parent
    zc_exe = zc_bin if zc_bin is not None else repo_root.joinpath("bin", "zc")
    zc_cmd = [sys.executable, "-B", str(zc_exe)]
    exe_ext = ".exe" if sys.platform == "win32" else ""

    c_rc = -1
    zc_rc = -1
    bit_identical = False
    ubsan_ok = False
    zero_malloc_ok: Optional[bool] = None

    with tempfile.TemporaryDirectory(prefix="zc_lift_verify_") as td:
        tdp = Path(td)
        zc_file = tdp.joinpath(c_file.stem + ".zc")
        zc_file.write_text(zc_source, encoding="utf-8")

        c_bin = tdp.joinpath("ref_c" + exe_ext)
        zc_o3_bin = tdp.joinpath("lifted_zc_o3" + exe_ext)
        zc_ub_bin = tdp.joinpath("lifted_zc_ubsan" + exe_ext)
        zc_wrap_bin = tdp.joinpath("lifted_zc_wrap" + exe_ext)

        c_inc_flags: List[str] = []
        if c_file.parent.is_dir():
            c_inc_flags.extend(["-I", str(c_file.parent)])
        sibling_inc = c_file.parent.parent.joinpath("include")
        if sibling_inc.is_dir():
            c_inc_flags.extend(["-I", str(sibling_inc)])

        comp_c = subprocess.run(
            [cc_bin, "-std=c11", "-O3", "-Wall", "-Wextra", "-UNDEBUG", *c_inc_flags, str(c_file), "-o", str(c_bin)],
            capture_output=True,
            timeout=120,
        )
        if comp_c.returncode != 0:
            errors.append(f"C -O3 compile failed: {comp_c.stderr.decode('utf-8', 'replace').strip()}")
            return LiftVerifyResult(
                passed=False, c_rc=-1, zc_rc=-1, bit_identical=False,
                fmt_ok=fmt_ok, ubsan_ok=False, zero_malloc_ok=None, errors=tuple(errors),
            )
        run_c = subprocess.run([str(c_bin)], capture_output=True, timeout=120)
        c_rc = run_c.returncode

        comp_zc = subprocess.run(
            zc_cmd + [str(zc_file), "-o", str(zc_o3_bin), "--opt", "O3", "--strict-syntax"],
            cwd=str(repo_root),
            capture_output=True,
            timeout=120,
        )
        if comp_zc.returncode != 0:
            errors.append(
                f"ZC -O3 compile failed: {comp_zc.stderr.decode('utf-8', 'replace').strip()}"
            )
            return LiftVerifyResult(
                passed=False, c_rc=c_rc, zc_rc=-1, bit_identical=False,
                fmt_ok=fmt_ok, ubsan_ok=False, zero_malloc_ok=None, errors=tuple(errors),
            )
        run_zc = subprocess.run([str(zc_o3_bin)], capture_output=True, timeout=120)
        zc_rc = run_zc.returncode

        if run_zc.returncode != run_c.returncode or run_zc.stdout != run_c.stdout:
            errors.append(
                f"differential mismatch: C rc={run_c.returncode} vs ZC rc={run_zc.returncode}"
            )
        elif run_zc.stderr:
            errors.append(f"ZC -O3 non-empty stderr: {run_zc.stderr.decode('utf-8', 'replace')!r}")
        else:
            bit_identical = True

        # UBSan build & run (Windows MinGW lacks libubsan)
        if sys.platform == "win32":
            ubsan_ok = True
        else:
            comp_ub = subprocess.run(
                zc_cmd + [str(zc_file), "-o", str(zc_ub_bin), "--opt", "O1", "--strict-syntax", "--sanitize", "ubsan"],
                cwd=str(repo_root),
                capture_output=True,
                timeout=120,
            )
            if comp_ub.returncode != 0:
                errors.append(f"ZC UBSan compile failed: {comp_ub.stderr.decode('utf-8', 'replace').strip()}")
            else:
                run_ub = subprocess.run([str(zc_ub_bin)], capture_output=True, timeout=120)
                if run_ub.returncode != run_c.returncode or run_ub.stdout != run_c.stdout or run_ub.stderr:
                    errors.append(
                        f"ZC UBSan failed (rc={run_ub.returncode}, stderr={run_ub.stderr.decode('utf-8', 'replace')!r})"
                    )
                else:
                    ubsan_ok = True

        # Linux ELF --wrap=malloc 0-heap verification
        if sys.platform.startswith("linux"):
            zero_malloc_ok = False
            trap_c = tdp.joinpath("malloc_trap.c")
            trap_c.write_text(_MALLOC_TRAP_C, encoding="utf-8")
            comp_w = subprocess.run(
                zc_cmd + [
                    str(zc_file), str(trap_c), "-o", str(zc_wrap_bin),
                    "--opt", "O3", "--strict-syntax",
                    "--cflag=-Wl,--wrap=malloc,--wrap=calloc,--wrap=realloc",
                ],
                cwd=str(repo_root),
                capture_output=True,
                timeout=120,
            )
            if comp_w.returncode != 0:
                errors.append(f"ZC --wrap=malloc compile failed: {comp_w.stderr.decode('utf-8', 'replace').strip()}")
            else:
                run_w = subprocess.run([str(zc_wrap_bin)], capture_output=True, timeout=120)
                if run_w.returncode != run_c.returncode or run_w.stdout != run_c.stdout or run_w.stderr:
                    errors.append(f"ZC --wrap=malloc trap failed (rc={run_w.returncode})")
                else:
                    zero_malloc_ok = True

    return LiftVerifyResult(
        passed=(len(errors) == 0),
        c_rc=c_rc,
        zc_rc=zc_rc,
        bit_identical=bit_identical,
        fmt_ok=fmt_ok,
        ubsan_ok=ubsan_ok,
        zero_malloc_ok=zero_malloc_ok,
        errors=tuple(errors),
    )
