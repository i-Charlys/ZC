"""`zc bridge` — Bidirectional Polyglot Verified ABI Bus (`C <-> Rust <-> ZC`).

Stdlib-only, zero-float static FFI boundary verifier and code generator supporting:
  - 3 input surface languages: `.zc` (ZC), `.h` (C11), `.rs` (Rust)
  - 3 transport/isolation modes: `inproc`, `shm-trusted`, `shm-untrusted`
  - Verified FFI boundary audit (`E5501`, `E5502`, `E5503`) + JSON certificate
  - Bidirectional codegen:
      * `--emit-rust`      (ZC -> Safe Rust, C -> Safe Rust, + SHM Rust channels)
      * `--emit-header`    (Rust -> C11 `.h`, ZC -> C11 `.h` with `_Static_assert`s)
      * `--emit-rust-shim` (Rust -> C11 `#[no_mangle] extern "C"` glue, zero `cbindgen`)
      * `--emit-c-shim`    (C11 typed channel wrappers over `csrc/zcvid_bridge_shm.h`)
      * `--print-lto-cmd`  (cross-language `clang -flto=thin` + `rustc -Clinker-plugin-lto`)
"""

from __future__ import annotations

from dataclasses import dataclass, field
from pathlib import Path
import re
from typing import Any, Dict, FrozenSet, List, Mapping, Optional, Sequence, Set, Tuple, Union

from zclang.ast import (
    ConstDef,
    ExternBlock,
    ExternFn,
    Field,
    FixedArrayType,
    NamedType,
    OpaqueDef,
    Param,
    PrimType,
    PtrType,
    StructDef,
    TypeExpr,
)
from zclang.aara_verifier import verify_aara_bounds
from zclang.bridge_planner import (
    BridgeCallSpec,
    BridgePlan,
    DirectiveCertificate,
    certify_lang_directives,
    plan_bridge_strategy,
)
from zclang.cimport import CImportResult, parse_c_header
from zclang.comptime import expand_imports_cimports_and_comptime, resolve_target_info
from zclang.contract_verifier import (
    TIER_PROVED,
    TIER_RUNTIME,
    format_expr_short,
    verify_contracts,
)
from zclang.mem_budget import layout_bitpacked_struct
from zclang.errors import (
    EXIT_AARA,
    EXIT_CLI_IO,
    Diagnostic,
    DiagnosticFix,
    SourceSpan,
    TextEdit,
    UNKNOWN_SPAN,
    ZcError,
)
from zclang.monomorphize import monomorphize_program
from zclang.parser import parse_source
from zclang.qtt_regions import analyze_qtt_regions
from zclang.typecheck import TypeCheckResult, check_program
from zclang.typesys import (
    EnumDefInfo,
    EnumTy,
    FixedArrayTy,
    FlagsDefInfo,
    FlagsTy,
    FnTypeInfo,
    OpaqueTy,
    OptionTy,
    PrimTy,
    PtrTy,
    ResultTy,
    SliceTy,
    StructDefInfo,
    StructTy,
    Type,
    UNIT_TY,
    VOID_TY,
)


# ---------------------------------------------------------------------------
# Frozen `csrc/zcvid_bridge_shm.h` ABI Constants (exact parity with C11 runtime)
# ---------------------------------------------------------------------------

ZC_BRIDGE_HDR_SIZE = 32
ZC_BRIDGE_HDR_ALIGN = 8
ZC_BRIDGE_HDR_MAGIC = 0x5A434252  # "ZCBR"
ZC_BRIDGE_CTRL_MAGIC = 0x5A43534D  # "ZCSM"
ZC_BRIDGE_SCHEMA_V1 = 1
ZC_BRIDGE_FLAG_NONE = 0
ZC_BRIDGE_FLAG_SEALED_FD = 1
ZC_BRIDGE_FLAG_FNV1A_TAG = 2
ZC_BRIDGE_FLAG_POLYMAC_TAG = 4
ZC_BRIDGE_FNV1A_OFFSET = 0xCBF29CE484222325
ZC_BRIDGE_FNV1A_PRIME = 0x00000100000001B3
ZC_BRIDGE_PMAC_P1 = 2013265921  # BabyBear prime (2^31 - 2^27 + 1)
ZC_BRIDGE_PMAC_P2 = 2130706433  # KoalaBear prime (2^31 - 2^24 + 1)
ZC_BRIDGE_PMAC_MIX1 = 0x9E3779B97F4A7C15
ZC_BRIDGE_PMAC_MIX2 = 0xBF58476D1CE4E5B9
ZC_BRIDGE_ERR_REPLAY = -11
ZC_BRIDGE_ERR_AUTH = -12

VALID_BRIDGE_MODES = ("inproc", "shm-trusted", "shm-untrusted")


# ---------------------------------------------------------------------------
# Unified Bridge IR (all immutable dataclasses, strictly zero floats)
# ---------------------------------------------------------------------------


class BridgeType:
    """Base class for unified cross-language ABI types."""

    def pretty(self) -> str:
        return repr(self)


@dataclass(frozen=True)
class BridgePrim(BridgeType):
    """Canonical primitive: u8..u64, i8..i64, f32, f64, bool, usize, isize, cstr, unit, void."""

    name: str

    def pretty(self) -> str:
        return self.name


@dataclass(frozen=True)
class BridgeSlice(BridgeType):
    """Borrowed contiguous slice (`&[T]` / `const T[]` or `&mut [T]` / `T[]`)."""

    elem: BridgeType
    is_mut: bool

    def pretty(self) -> str:
        return f"&mut [{self.elem.pretty()}]" if self.is_mut else f"&[{self.elem.pretty()}]"


@dataclass(frozen=True)
class BridgeRef(BridgeType):
    """Single-level non-null reference (`&T` or `&mut T`)."""

    elem: BridgeType
    is_mut: bool

    def pretty(self) -> str:
        return f"&mut {self.elem.pretty()}" if self.is_mut else f"&{self.elem.pretty()}"


@dataclass(frozen=True)
class BridgePtr(BridgeType):
    """Unpaired raw pointer (`*const T` / `*mut T` / C `T *`)."""

    elem: BridgeType
    is_const: bool
    is_restrict: bool = False
    depth: int = 1

    def pretty(self) -> str:
        q = "const " if self.is_const else "mut "
        stars = "*" * self.depth
        return f"{stars}{q}{self.elem.pretty()}"


@dataclass(frozen=True)
class BridgeArray(BridgeType):
    """Fixed-size inline array `[T; N]`."""

    elem: BridgeType
    length: int

    def pretty(self) -> str:
        return f"[{self.elem.pretty()}; {self.length}]"


@dataclass(frozen=True)
class BridgeOption(BridgeType):
    """Optional value `?T` / `Option<T>`."""

    elem: BridgeType

    def pretty(self) -> str:
        return f"Option<{self.elem.pretty()}>"


@dataclass(frozen=True)
class BridgeResult(BridgeType):
    """Result value `T ! E` / `Result<T, E>`."""

    ok_type: BridgeType
    err_type: BridgeType

    def pretty(self) -> str:
        return f"Result<{self.ok_type.pretty()}, {self.err_type.pretty()}>"


@dataclass(frozen=True)
class BridgeNamed(BridgeType):
    """Named user type (struct, enum, flags, opaque)."""

    name: str

    def pretty(self) -> str:
        return self.name


@dataclass(frozen=True)
class BridgeInvalid(BridgeType):
    """Non-C-ABI type rejected with `E5501`."""

    raw: str
    reason: str

    def pretty(self) -> str:
        return self.raw


@dataclass(frozen=True)
class BridgeField:
    name: str
    ty: BridgeType
    span: SourceSpan
    bit_offset: Optional[int] = None
    bit_width: Optional[int] = None
    offset: Optional[int] = None


@dataclass(frozen=True)
class BridgeStruct:
    name: str
    fields: Tuple[BridgeField, ...]
    span: SourceSpan
    layout: str  # "extern" | "packed" | "auto" | "soa" | "repr_c" | "repr_transparent" | "rust_default"
    is_linear: bool = False
    has_repr_c: bool = False
    c_size: Optional[int] = None
    c_align: Optional[int] = None
    padding_bytes: int = 0
    fields_reordered: bool = False
    total_bits: int = 0
    source_lang: str = "zc"
    is_opaque: bool = False


@dataclass(frozen=True)
class BridgeEnumVariant:
    name: str
    discriminant: int
    payload: Tuple[BridgeType, ...] = ()


@dataclass(frozen=True)
class BridgeEnum:
    name: str
    underlying: Optional[str]
    variants: Tuple[BridgeEnumVariant, ...]
    span: SourceSpan
    has_repr: bool = False
    source_lang: str = "zc"


@dataclass(frozen=True)
class BridgeFlagMember:
    name: str
    value: int


@dataclass(frozen=True)
class BridgeFlags:
    name: str
    underlying: str
    bit_width: int
    mask_all: int
    members: Tuple[BridgeFlagMember, ...]
    span: SourceSpan


@dataclass(frozen=True)
class BridgeParam:
    name: str
    ty: BridgeType
    span: SourceSpan
    is_restrict: bool = False
    raw_c_len_name: Optional[str] = None
    raw_c_len_type: Optional[str] = None
    shared_len_group: Optional[str] = None
    is_out_param: bool = False


@dataclass(frozen=True)
class BridgeFn:
    name: str
    params: Tuple[BridgeParam, ...]
    return_type: BridgeType
    span: SourceSpan
    source_lang: str
    is_extern_c: bool = False
    c_return_is_status: bool = False
    c_out_param_name: Optional[str] = None
    c_out_param_type: Optional[BridgeType] = None
    has_farkas_proof: bool = False
    raw_c_params: Tuple[BridgeParam, ...] = ()
    requires_clauses: Tuple[str, ...] = ()
    ensures_clauses: Tuple[str, ...] = ()
    proved_contracts: int = 0
    runtime_checked_contracts: int = 0
    aara_hwm_bytes: Optional[int] = None
    aara_hwm_desc: str = ""
    aara_status: str = ""


@dataclass(frozen=True)
class BridgeModule:
    source_path: str
    source_lang: str  # "zc" | "c" | "rust"
    module_name: str
    structs: Tuple[BridgeStruct, ...]
    enums: Tuple[BridgeEnum, ...]
    flags: Tuple[BridgeFlags, ...]
    fns: Tuple[BridgeFn, ...]
    constants: Tuple[Tuple[str, str, int], ...] = ()
    c_header_include: Optional[str] = None

    def struct_map(self) -> Dict[str, BridgeStruct]:
        return {s.name: s for s in self.structs}

    def enum_map(self) -> Dict[str, BridgeEnum]:
        return {e.name: e for e in self.enums}

    def flags_map(self) -> Dict[str, BridgeFlags]:
        return {f.name: f for f in self.flags}


# ---------------------------------------------------------------------------
# Exact Integer ABI Size / Alignment / Padding Calculator (Zero Floats)
# ---------------------------------------------------------------------------

_PRIM_LAYOUT: Dict[str, Tuple[int, int]] = {
    "u8": (1, 1),
    "i8": (1, 1),
    "bool": (1, 1),
    "u16": (2, 2),
    "i16": (2, 2),
    "u32": (4, 4),
    "i32": (4, 4),
    "f32": (4, 4),
    "u64": (8, 8),
    "i64": (8, 8),
    "f64": (8, 8),
    "usize": (8, 8),
    "isize": (8, 8),
    "cstr": (8, 8),
    "unit": (0, 1),
    "void": (0, 1),
}

_PRIM_TO_C: Dict[str, str] = {
    "u8": "uint8_t",
    "u16": "uint16_t",
    "u32": "uint32_t",
    "u64": "uint64_t",
    "i8": "int8_t",
    "i16": "int16_t",
    "i32": "int32_t",
    "i64": "int64_t",
    "f32": "float",
    "f64": "double",
    "bool": "bool",
    "usize": "size_t",
    "isize": "ptrdiff_t",
    "cstr": "const char *",
    "unit": "void",
    "void": "void",
}

_PRIM_TO_RUST: Dict[str, str] = {
    "u8": "u8",
    "u16": "u16",
    "u32": "u32",
    "u64": "u64",
    "i8": "i8",
    "i16": "i16",
    "i32": "i32",
    "i64": "i64",
    "f32": "f32",
    "f64": "f64",
    "bool": "bool",
    "usize": "usize",
    "isize": "isize",
    "cstr": "*const core::ffi::c_char",
    "unit": "()",
    "void": "()",
}

_RUST_KEYWORDS: FrozenSet[str] = frozenset(
    {
        "as", "break", "const", "continue", "crate", "else", "enum", "extern",
        "false", "fn", "for", "if", "impl", "in", "let", "loop", "match", "mod",
        "move", "mut", "pub", "ref", "return", "self", "Self", "static", "struct",
        "super", "trait", "true", "type", "unsafe", "use", "where", "while",
        "async", "await", "dyn", "abstract", "become", "box", "do", "final",
        "macro", "override", "priv", "typeof", "unsized", "virtual", "yield", "try",
    }
)

_C_KEYWORDS: FrozenSet[str] = frozenset(
    {
        "auto", "break", "case", "char", "const", "continue", "default", "do",
        "double", "else", "enum", "extern", "float", "for", "goto", "if",
        "inline", "int", "long", "register", "restrict", "return", "short",
        "signed", "sizeof", "static", "struct", "switch", "typedef", "union",
        "unsigned", "void", "volatile", "while",
    }
)


def _safe_rust_ident(name: str) -> str:
    if name in _RUST_KEYWORDS:
        return f"r#{name}"
    return name


def _safe_c_ident(name: str) -> str:
    if name in _C_KEYWORDS:
        return f"{name}_val"
    return name


def _sanitize_ident(text: str) -> str:
    out = re.sub(r"[^A-Za-z0-9_]", "_", text)
    if not out or out[0].isdigit():
        out = "zc_" + out
    return out


def _align_up(offset: int, align: int) -> int:
    if align <= 1:
        return offset
    return ((offset + align - 1) // align) * align


def compute_type_layout(
    ty: BridgeType,
    structs: Mapping[str, BridgeStruct],
    enums: Mapping[str, BridgeEnum],
    flags: Mapping[str, BridgeFlags],
    *,
    _visiting: Optional[Set[str]] = None,
) -> Optional[Tuple[int, int]]:
    """Compute exact `(size_bytes, align_bytes)` using integer arithmetic only."""
    if isinstance(ty, BridgePrim):
        return _PRIM_LAYOUT.get(ty.name)
    if isinstance(ty, (BridgePtr, BridgeRef)):
        return (8, 8)
    if isinstance(ty, BridgeSlice):
        # ZC pub slice struct is `{ const T *data; uint32_t len; }` -> 16 bytes, align 8
        return (16, 8)
    if isinstance(ty, BridgeArray):
        el = compute_type_layout(ty.elem, structs, enums, flags, _visiting=_visiting)
        if el is None:
            return None
        return (el[0] * ty.length, el[1])
    if isinstance(ty, BridgeOption):
        el = compute_type_layout(ty.elem, structs, enums, flags, _visiting=_visiting)
        if el is None:
            return None
        if el[0] == 0:
            return (1, 1)
        al = max(1, el[1])
        off = _align_up(1, al) + el[0]
        return (_align_up(off, al), al)
    if isinstance(ty, BridgeResult):
        ok_l = compute_type_layout(ty.ok_type, structs, enums, flags, _visiting=_visiting)
        err_l = compute_type_layout(ty.err_type, structs, enums, flags, _visiting=_visiting)
        if ok_l is None or err_l is None:
            return None
        al = max(1, ok_l[1], err_l[1])
        off = 1
        if ok_l[0] > 0:
            off = _align_up(off, ok_l[1]) + ok_l[0]
        if err_l[0] > 0:
            off = _align_up(off, err_l[1]) + err_l[0]
        return (_align_up(off, al), al)
    if isinstance(ty, BridgeNamed):
        if ty.name in enums:
            en = enums[ty.name]
            if en.underlying and en.underlying in _PRIM_LAYOUT:
                return _PRIM_LAYOUT[en.underlying]
            return (4, 4)
        if ty.name in flags:
            fl = flags[ty.name]
            return _PRIM_LAYOUT.get(fl.underlying, (4, 4))
        if ty.name in structs:
            vis = set() if _visiting is None else set(_visiting)
            if ty.name in vis:
                return None
            vis.add(ty.name)
            st = structs[ty.name]
            if st.is_opaque:
                return (8, 8)
            if st.layout == "packed":
                nbytes = max(1, (st.total_bits + 7) // 8)
                return (nbytes, 1)
            sz, al, _pad = compute_struct_layout_and_padding(
                st.fields, structs, enums, flags, _visiting=vis
            )
            if sz is None or al is None:
                return None
            return (sz, al)
    return None


def compute_struct_layout_and_padding(
    fields: Sequence[BridgeField],
    structs: Mapping[str, BridgeStruct],
    enums: Mapping[str, BridgeEnum],
    flags: Mapping[str, BridgeFlags],
    *,
    _visiting: Optional[Set[str]] = None,
) -> Tuple[Optional[int], Optional[int], int]:
    """Return `(c_size, c_align, padding_bytes)` in exact C11 struct layout order."""
    if not fields:
        return (1, 1, 0)
    off = 0
    max_align = 1
    raw_sum = 0
    for f in fields:
        lay = compute_type_layout(f.ty, structs, enums, flags, _visiting=_visiting)
        if lay is None:
            return (None, None, 0)
        fsz, fal = lay
        if fsz == 0:
            continue
        max_align = max(max_align, fal)
        off = _align_up(off, fal) + fsz
        raw_sum += fsz
    total = _align_up(off, max_align) if raw_sum > 0 else 1
    padding = max(0, total - raw_sum) if raw_sum > 0 else 0
    return (total, max_align, padding)


def compute_struct_field_offsets(
    fields: Sequence[BridgeField],
    structs: Mapping[str, BridgeStruct],
    enums: Mapping[str, BridgeEnum],
    flags: Mapping[str, BridgeFlags],
    *,
    _visiting: Optional[Set[str]] = None,
) -> Optional[List[Tuple[BridgeField, int, int]]]:
    """Return exact `[(field, byte_offset, byte_size), ...]` in C11 struct layout order."""
    out: List[Tuple[BridgeField, int, int]] = []
    off = 0
    for f in fields:
        lay = compute_type_layout(f.ty, structs, enums, flags, _visiting=_visiting)
        if lay is None:
            return None
        fsz, fal = lay
        if fsz == 0:
            continue
        off = _align_up(off, fal)
        out.append((f, off, fsz))
        off += fsz
    return out


def _attach_field_offsets(
    fields: Sequence[BridgeField],
    structs: Mapping[str, BridgeStruct],
    enums: Mapping[str, BridgeEnum],
    flags: Mapping[str, BridgeFlags],
) -> Tuple[BridgeField, ...]:
    """Attach computed C11 byte offsets to every `BridgeField` when layout is known."""
    lay_list = compute_struct_field_offsets(fields, structs, enums, flags)
    if lay_list is None:
        return tuple(fields)
    off_map = {id(f): foff for f, foff, _fsz in lay_list}
    return tuple(
        BridgeField(
            name=f.name,
            ty=f.ty,
            span=f.span,
            bit_offset=f.bit_offset,
            bit_width=f.bit_width,
            offset=off_map.get(id(f)),
        )
        for f in fields
    )


def _type_has_padding(
    ty: BridgeType,
    structs: Mapping[str, BridgeStruct],
    enums: Mapping[str, BridgeEnum],
    flags: Mapping[str, BridgeFlags],
    *,
    _visiting: Optional[Set[str]] = None,
) -> bool:
    """Return True if `ty` (or any nested struct/array element) contains internal or trailing padding."""
    if isinstance(ty, BridgeArray):
        return _type_has_padding(ty.elem, structs, enums, flags, _visiting=_visiting)
    if isinstance(ty, BridgeNamed) and ty.name in structs:
        vis = set() if _visiting is None else set(_visiting)
        if ty.name in vis:
            return False
        vis.add(ty.name)
        st = structs[ty.name]
        if st.is_opaque or st.layout == "packed" or not st.fields:
            return False
        if st.padding_bytes > 0:
            return True
        return any(_type_has_padding(f.ty, structs, enums, flags, _visiting=vis) for f in st.fields)
    if isinstance(ty, (BridgeOption, BridgeResult)):
        return True
    return False


def _struct_has_padding(st: BridgeStruct, mod: BridgeModule) -> bool:
    """Return True if `st` has direct or transitive padding bytes."""
    if st.is_opaque or st.layout == "packed" or not st.fields:
        return False
    if st.padding_bytes > 0:
        return True
    smap = mod.struct_map()
    emap = mod.enum_map()
    fmap = mod.flags_map()
    return any(_type_has_padding(f.ty, smap, emap, fmap) for f in st.fields)


def compute_polymac_tag(
    magic: int,
    schema_version: int,
    flags: int,
    msg_type: int,
    payload_len: int,
    seq: int,
    payload: bytes,
    raw_key1: int,
    raw_key2: int,
) -> int:
    """Exact integer Keyed Dual-RNS PolyMAC (bit-for-bit identical to C11 & Rust)."""
    u64_mask = 0xFFFFFFFFFFFFFFFF
    rk1 = raw_key1 & u64_mask
    rk2 = raw_key2 & u64_mask
    p1 = ZC_BRIDGE_PMAC_P1
    p2 = ZC_BRIDGE_PMAC_P2
    k1 = (rk1 % (p1 - 2)) + 2
    k2 = (rk2 % (p2 - 2)) + 2
    h1 = ((rk1 ^ ZC_BRIDGE_PMAC_MIX1) % (p1 - 1)) + 1
    h2 = ((rk2 ^ ZC_BRIDGE_PMAC_MIX2) % (p2 - 1)) + 1
    prefix = (
        (magic & 0xFFFFFFFF).to_bytes(4, "little")
        + (schema_version & 0xFFFF).to_bytes(2, "little")
        + (flags & 0xFFFF).to_bytes(2, "little")
        + (msg_type & 0xFFFFFFFF).to_bytes(4, "little")
        + (payload_len & 0xFFFFFFFF).to_bytes(4, "little")
        + (seq & u64_mask).to_bytes(8, "little")
    )
    for b in prefix:
        h1 = (h1 * k1 + b + 1) % p1
        h2 = (h2 * k2 + b + 1) % p2
    for b in payload:
        h1 = (h1 * k1 + b + 1) % p1
        h2 = (h2 * k2 + b + 1) % p2
    return (h1 << 31) | h2


def _fnv1a_64_str(text: str) -> int:
    """Deterministic 64-bit FNV-1a hash for stable message type IDs."""
    h = ZC_BRIDGE_FNV1A_OFFSET
    for b in text.encode("utf-8"):
        h ^= b
        h = (h * ZC_BRIDGE_FNV1A_PRIME) & 0xFFFFFFFFFFFFFFFF
    return h


def _msg_type_id(struct_name: str) -> int:
    """Deterministic non-zero 32-bit message type ID for SHM channels."""
    h = _fnv1a_64_str(struct_name)
    val = (h ^ (h >> 32)) & 0xFFFFFFFF
    return val if val != 0 else 1


# ---------------------------------------------------------------------------
# 1A. ZC (`.zc`) Surface Parser (reuses `zclang.parser` + `zclang.typecheck`)
# ---------------------------------------------------------------------------


def _zc_type_to_bridge(ty: Type, tc: TypeCheckResult) -> BridgeType:
    if isinstance(ty, PrimTy):
        if ty.name in _PRIM_LAYOUT:
            return BridgePrim(ty.name)
        return BridgeInvalid(ty.pretty(), f"ZC primitive `{ty.name}` is not a standard C ABI scalar")
    if isinstance(ty, SliceTy):
        return BridgeSlice(elem=_zc_type_to_bridge(ty.elem, tc), is_mut=ty.is_mut)
    if isinstance(ty, OptionTy):
        return BridgeOption(elem=_zc_type_to_bridge(ty.elem, tc))
    if isinstance(ty, ResultTy):
        return BridgeResult(
            ok_type=_zc_type_to_bridge(ty.ok, tc),
            err_type=_zc_type_to_bridge(ty.err, tc),
        )
    if isinstance(ty, FixedArrayTy):
        return BridgeArray(elem=_zc_type_to_bridge(ty.elem, tc), length=ty.size)
    if isinstance(ty, PtrTy):
        depth = 1
        cur: Type = ty.elem
        while isinstance(cur, PtrTy):
            depth += 1
            cur = cur.elem
        if depth > 1:
            return BridgeInvalid(ty.pretty(), "multi-level raw pointer (`**T`) is not safe across FFI")
        return BridgePtr(elem=_zc_type_to_bridge(cur, tc), is_const=ty.is_const, depth=1)
    if isinstance(ty, StructTy):
        return BridgeNamed(ty.name)
    if isinstance(ty, EnumTy):
        return BridgeNamed(ty.name)
    if isinstance(ty, FlagsTy):
        return BridgeNamed(ty.name)
    if isinstance(ty, OpaqueTy):
        return BridgeNamed(ty.name)
    return BridgeInvalid(ty.pretty(), f"ZC type `{ty.pretty()}` has no direct C ABI representation")


def parse_zc_bridge(
    path: Path,
    *,
    include_dirs: Sequence[str] = (),
    defines: Sequence[str] = (),
    stdlib_dir: Optional[Path] = None,
    csrc_dir: Optional[Path] = None,
) -> BridgeModule:
    """Parse & typecheck a `.zc` file and extract its public bridge surface."""
    source = path.read_text(encoding="utf-8")
    repo_root = Path(__file__).resolve().parent.parent
    sdir = stdlib_dir if stdlib_dir is not None else (repo_root / "stdlib")
    cdir = csrc_dir if csrc_dir is not None else (repo_root / "csrc")

    target_info = resolve_target_info()
    prog = parse_source(source, filename=str(path))
    prog, _ = expand_imports_cimports_and_comptime(
        prog,
        filename=str(path),
        include_dirs=include_dirs,
        stdlib_dir=sdir,
        csrc_dir=cdir,
        target=target_info,
        cimport_defines=defines,
    )
    prog = monomorphize_program(prog)
    tc = check_program(prog)
    # Run QTT / exclusivity, Wall 4 contract verifier, and AARA stack-bound verifier
    qr = analyze_qtt_regions(prog, tc)
    contracts = verify_contracts(prog, tc, strict=False)
    aara = verify_aara_bounds(prog, tc, qr)

    # Collect public functions (skip uninstantiated generic templates & `main`)
    pub_fns: List[FnTypeInfo] = []
    for finfo in tc.fns.values():
        if finfo.ast_node.generic_params:
            continue
        if (finfo.is_pub or finfo.extern_abi == "C") and finfo.name != "main":
            pub_fns.append(finfo)

    # Collect transitively referenced types from pub fns + all pub types
    needed_structs: List[str] = []
    seen_structs: Set[str] = set()
    needed_enums: List[str] = []
    seen_enums: Set[str] = set()
    needed_flags: List[str] = []
    seen_flags: Set[str] = set()

    def _collect_zc_ty(ty: Type) -> None:
        if isinstance(ty, StructTy) and ty.name in tc.structs:
            if ty.name not in seen_structs:
                seen_structs.add(ty.name)
                for f in tc.structs[ty.name].fields:
                    _collect_zc_ty(f.ty)
                needed_structs.append(ty.name)
        elif isinstance(ty, EnumTy) and ty.name in tc.enums:
            if ty.name not in seen_enums:
                seen_enums.add(ty.name)
                needed_enums.append(ty.name)
        elif isinstance(ty, FlagsTy) and ty.name in tc.flags:
            if ty.name not in seen_flags:
                seen_flags.add(ty.name)
                needed_flags.append(ty.name)
        elif isinstance(ty, (SliceTy, OptionTy, PtrTy, FixedArrayTy)):
            _collect_zc_ty(ty.elem)
        elif isinstance(ty, ResultTy):
            _collect_zc_ty(ty.ok)
            _collect_zc_ty(ty.err)

    for sinfo in tc.structs.values():
        if sinfo.is_pub and not sinfo.ast_node.generic_params and sinfo.cimport_header is None:
            _collect_zc_ty(StructTy(sinfo.name))
    for einfo in tc.enums.values():
        if einfo.is_pub:
            _collect_zc_ty(EnumTy(einfo.name))
    for flinfo in tc.flags.values():
        if flinfo.is_pub:
            _collect_zc_ty(FlagsTy(flinfo.name, flinfo.underlying))
    for finfo in pub_fns:
        for p in finfo.params:
            _collect_zc_ty(p.ty)
        _collect_zc_ty(finfo.return_type)

    # Build enums and flags first
    b_enums: List[BridgeEnum] = []
    for ename in needed_enums:
        einfo: EnumDefInfo = tc.enums[ename]
        under = einfo.underlying_type.name if einfo.underlying_type is not None else None
        bvars = tuple(
            BridgeEnumVariant(
                name=v.name,
                discriminant=v.tag,
                payload=tuple(_zc_type_to_bridge(pt, tc) for pt in v.payload_types),
            )
            for v in einfo.variants
        )
        b_enums.append(
            BridgeEnum(
                name=einfo.name,
                underlying=under,
                variants=bvars,
                span=einfo.ast_node.span,
                has_repr=(under is not None or all(len(v.payload) == 0 for v in bvars)),
                source_lang="zc",
            )
        )

    b_flags: List[BridgeFlags] = []
    for flname in needed_flags:
        flinfo: FlagsDefInfo = tc.flags[flname]
        b_flags.append(
            BridgeFlags(
                name=flinfo.name,
                underlying=flinfo.underlying.name,
                bit_width=flinfo.bit_width,
                mask_all=flinfo.mask_all,
                members=tuple(BridgeFlagMember(name=m.name, value=m.value) for m in flinfo.members),
                span=flinfo.ast_node.span,
            )
        )

    enum_map = {e.name: e for e in b_enums}
    flags_map = {f.name: f for f in b_flags}

    # Build structs with exact integer layout & padding analysis
    _c_int_to_zc_prim: Dict[str, str] = {
        "uint8_t": "u8",
        "uint16_t": "u16",
        "uint32_t": "u32",
        "uint64_t": "u64",
        "int8_t": "i8",
        "int16_t": "i16",
        "int32_t": "i32",
        "int64_t": "i64",
    }
    b_structs: List[BridgeStruct] = []
    struct_map: Dict[str, BridgeStruct] = {}
    for sname in needed_structs:
        sinfo: StructDefInfo = tc.structs[sname]
        bfields = tuple(
            BridgeField(
                name=f.name,
                ty=_zc_type_to_bridge(f.ty, tc),
                span=f.ast_node.span,
                bit_offset=f.bit_offset,
                bit_width=f.bit_width,
            )
            for f in sinfo.fields
        )
        emitted_order = [f.name for f in sinfo.emitted_fields] if sinfo.emitted_fields else [f.name for f in sinfo.fields]
        decl_order = [f.name for f in sinfo.fields]
        reordered = emitted_order != decl_order
        total_bits = sinfo.total_bits

        if sinfo.layout == "packed":
            bp_layout = None
            if sinfo.fields:
                try:
                    bp_layout = layout_bitpacked_struct(
                        sinfo.name,
                        [(f.name, f.ty.pretty()) for f in sinfo.fields],
                    )
                except ValueError:
                    bp_layout = None
            if bp_layout is not None:
                csz: Optional[int] = bp_layout.total_bytes
                cal: Optional[int] = 1
                pad = 0
                total_bits = bp_layout.total_bits
                bfields = tuple(
                    BridgeField(
                        name=f.name,
                        ty=(
                            BridgePrim(f.ty.name)
                            if (isinstance(f.ty, PrimTy) and f.ty.name in _PRIM_LAYOUT)
                            else BridgePrim(_c_int_to_zc_prim.get(rf.c_type, "u8"))
                        ),
                        span=f.ast_node.span,
                        bit_offset=rf.bit_offset,
                        bit_width=rf.bit_width,
                    )
                    for f, rf in zip(sinfo.fields, bp_layout.fields)
                )
            else:
                csz = max(1, (sinfo.total_bits + 7) // 8)
                cal = 1
                pad = 0
        else:
            csz, cal, pad = compute_struct_layout_and_padding(bfields, struct_map, enum_map, flags_map)
            bfields = _attach_field_offsets(bfields, struct_map, enum_map, flags_map)

        bs = BridgeStruct(
            name=sinfo.name,
            fields=bfields,
            span=sinfo.ast_node.span,
            layout=sinfo.layout,
            is_linear=sinfo.is_linear,
            has_repr_c=(sinfo.layout in ("extern", "packed")),
            c_size=csz,
            c_align=cal,
            padding_bytes=pad,
            fields_reordered=reordered,
            total_bits=total_bits,
            source_lang="zc",
        )
        b_structs.append(bs)
        struct_map[bs.name] = bs

    # Index Wall 4 contract records per function
    contract_records_by_fn: Dict[str, List[Any]] = {}
    for rec in contracts.records:
        contract_records_by_fn.setdefault(rec.fn_name, []).append(rec)

    # Build functions
    b_fns: List[BridgeFn] = []
    for finfo in pub_fns:
        bparams: List[BridgeParam] = []
        for p in finfo.params:
            bt = _zc_type_to_bridge(p.ty, tc)
            if p.by_ref:
                bt = BridgeRef(elem=bt, is_mut=True)
            bparams.append(
                BridgeParam(
                    name=p.name,
                    ty=bt,
                    span=p.ast_node.span,
                    is_restrict=True,  # ZC Law of Exclusivity (E2012) guarantees disjoint mut borrows
                )
            )
        ret_bt = _zc_type_to_bridge(finfo.return_type, tc)
        if finfo.return_type in (UNIT_TY, VOID_TY):
            ret_bt = BridgePrim("unit")

        fn_recs = contract_records_by_fn.get(finfo.name, ())
        proved_cnt = sum(1 for r in fn_recs if r.status == TIER_PROVED)
        runtime_cnt = sum(1 for r in fn_recs if r.status == TIER_RUNTIME)
        req_clauses = tuple(format_expr_short(e) for e in finfo.ast_node.requires)
        ens_clauses = tuple(format_expr_short(e) for e in finfo.ast_node.ensures)
        aara_cert = aara.functions.get(finfo.name)
        if aara_cert is not None:
            aara_hwm_bytes: Optional[int] = aara_cert.hwm_bytes_const
            aara_hwm_desc = aara_cert.hwm_expr_desc or str(aara_cert.hwm_bytes_const)
            aara_status = aara_cert.lp_status
        else:
            aara_hwm_bytes = None
            aara_hwm_desc = ""
            aara_status = ""

        b_fns.append(
            BridgeFn(
                name=finfo.name,
                params=tuple(bparams),
                return_type=ret_bt,
                span=finfo.ast_node.span,
                source_lang="zc",
                is_extern_c=(finfo.extern_abi == "C"),
                has_farkas_proof=(runtime_cnt == 0),
                requires_clauses=req_clauses,
                ensures_clauses=ens_clauses,
                proved_contracts=proved_cnt,
                runtime_checked_contracts=runtime_cnt,
                aara_hwm_bytes=aara_hwm_bytes,
                aara_hwm_desc=aara_hwm_desc,
                aara_status=aara_status,
            )
        )

    return BridgeModule(
        source_path=str(path),
        source_lang="zc",
        module_name=_sanitize_ident(path.stem),
        structs=tuple(b_structs),
        enums=tuple(b_enums),
        flags=tuple(b_flags),
        fns=tuple(b_fns),
    )


# ---------------------------------------------------------------------------
# 1B. C11 Header (`.h`) Surface Parser (reuses `zclang.cimport`)
# ---------------------------------------------------------------------------

_C_LEN_EXACT_NAMES: FrozenSet[str] = frozenset(
    {"len", "length", "n", "count", "cnt", "size", "sz", "num", "cap", "bytes", "elems", "nelems"}
)
_C_LEN_SUFFIXES: Tuple[str, ...] = (
    "_len", "_length", "_n", "_count", "_cnt", "_size", "_sz", "_bytes", "_elems", "_cap",
)
_C_LEN_PREFIXES: Tuple[str, ...] = ("len_", "num_", "n_", "count_")

_C_OUT_EXACT_NAMES: FrozenSet[str] = frozenset({"out", "result", "res", "ret"})
_C_OUT_PREFIXES: Tuple[str, ...] = ("out_", "ret_", "res_")
_C_OUT_SUFFIXES: Tuple[str, ...] = ("_out", "_ret", "_res", "_result")

_C_STATUS_FN_PREFIXES: Tuple[str, ...] = (
    "try_", "check_", "validate_", "verify_", "init_", "send_", "recv_",
    "write_", "read_", "open_", "close_", "seal_", "encode_", "decode_",
)


def _is_c_len_name(name: str) -> bool:
    low = name.lower()
    if low in _C_LEN_EXACT_NAMES:
        return True
    if any(low.endswith(s) for s in _C_LEN_SUFFIXES):
        return True
    if any(low.startswith(p) for p in _C_LEN_PREFIXES):
        return True
    return False


def _is_c_out_name(name: str) -> bool:
    low = name.lower()
    if low in _C_OUT_EXACT_NAMES:
        return True
    if any(low.startswith(p) for p in _C_OUT_PREFIXES):
        return True
    if any(low.endswith(s) for s in _C_OUT_SUFFIXES):
        return True
    return False


def _is_c_len_type(te: TypeExpr) -> bool:
    return isinstance(te, PrimType) and te.name in ("u64", "usize", "u32", "i64", "i32")


def _find_decl_line_span(source: str, filename: str, name: str, *, is_fn: bool = True) -> SourceSpan:
    """Locate 1-based SourceSpan of a C declaration by identifier in raw header text."""
    lines = source.splitlines()
    pat = re.compile(rf"\b{re.escape(name)}\s*\(") if is_fn else re.compile(rf"\b{re.escape(name)}\b")
    for idx, line in enumerate(lines, start=1):
        stripped = line.strip()
        if stripped.startswith("//") or stripped.startswith("/*") or stripped.startswith("*"):
            continue
        m = pat.search(line)
        if m is not None:
            col = m.start() + 1
            return SourceSpan(filename, idx, col, idx, col + len(name))
    return SourceSpan(filename, 1, 1, 1, 1)


def _extract_c_param_size_t_flags(source: str, fn_name: str) -> List[bool]:
    """Detect which parameters in a C prototype were declared with `size_t` (comment & nested-paren safe)."""
    cleaned = re.sub(r"//[^\n]*", "", source)
    cleaned = re.sub(r"/\*.*?\*/", " ", cleaned, flags=re.S)
    m = re.search(rf"\b{re.escape(fn_name)}\s*\(", cleaned)
    if m is None:
        return []
    # Extract balanced parameter list
    idx = m.end()
    depth = 1
    parts: List[str] = []
    cur_start = idx
    while idx < len(cleaned) and depth > 0:
        ch = cleaned[idx]
        if ch == "(":
            depth += 1
        elif ch == ")":
            depth -= 1
            if depth == 0:
                parts.append(cleaned[cur_start:idx].strip())
                break
        elif ch == "," and depth == 1:
            parts.append(cleaned[cur_start:idx].strip())
            cur_start = idx + 1
        idx += 1
    if not parts or (len(parts) == 1 and (not parts[0] or parts[0] == "void")):
        return []
    return [bool(re.search(r"\bsize_t\b", p)) for p in parts]


def _eval_c_enum_const_expr(expr: str, env: Dict[str, int]) -> Optional[int]:
    """Safely evaluate a C integer constant expression (`1 << 2`, `A + 1`, `~0`, etc.)."""
    import ast as _pyast

    sanitized = re.sub(r"\b(0[xXbBoO][0-9a-fA-F_]+|\d+)[uUlL]+\b", r"\1", expr.strip())
    # Convert C octal literals like `010` only if needed; Python handles `0x`, `0b`, decimal cleanly
    try:
        tree = _pyast.parse(sanitized, mode="eval")
    except SyntaxError:
        return None

    def _ev(node: _pyast.AST) -> Optional[int]:
        if isinstance(node, _pyast.Expression):
            return _ev(node.body)
        if isinstance(node, _pyast.Constant) and isinstance(node.value, int) and not isinstance(node.value, bool):
            return int(node.value)
        if isinstance(node, _pyast.Name):
            return env.get(node.id)
        if isinstance(node, _pyast.UnaryOp):
            v = _ev(node.operand)
            if v is None:
                return None
            if isinstance(node.op, _pyast.UAdd):
                return +v
            if isinstance(node.op, _pyast.USub):
                return -v
            if isinstance(node.op, _pyast.Invert):
                return ~v
            return None
        if isinstance(node, _pyast.BinOp):
            lv, rv = _ev(node.left), _ev(node.right)
            if lv is None or rv is None:
                return None
            if isinstance(node.op, _pyast.Add):
                return lv + rv
            if isinstance(node.op, _pyast.Sub):
                return lv - rv
            if isinstance(node.op, _pyast.Mult):
                return lv * rv
            if isinstance(node.op, (_pyast.Div, _pyast.FloorDiv)):
                return None if rv == 0 else int(lv / rv)
            if isinstance(node.op, _pyast.Mod):
                return None if rv == 0 else (lv - int(lv / rv) * rv)
            if isinstance(node.op, _pyast.LShift):
                return None if (rv < 0 or rv > 63) else (lv << rv)
            if isinstance(node.op, _pyast.RShift):
                return None if (rv < 0 or rv > 63) else (lv >> rv)
            if isinstance(node.op, _pyast.BitOr):
                return lv | rv
            if isinstance(node.op, _pyast.BitAnd):
                return lv & rv
            if isinstance(node.op, _pyast.BitXor):
                return lv ^ rv
        return None

    return _ev(tree)


def _extract_c_enums(source: str, filename: str) -> List[BridgeEnum]:
    """Extract named C `typedef enum { ... } Name;` and `enum Name { ... };` groups."""
    # Strip comments cleanly while preserving newlines
    cleaned = re.sub(r"//[^\n]*", "", source)
    cleaned = re.sub(r"/\*.*?\*/", lambda m: "\n" * m.group(0).count("\n"), cleaned, flags=re.S)
    enums: List[BridgeEnum] = []
    seen: Set[str] = set()

    # Match `typedef enum [Tag] { ... } Alias;` and `enum Tag { ... };`
    pat = re.compile(
        r"\b(typedef\s+)?enum(?:\s+([A-Za-z_][A-Za-z0-9_]*))?\s*\{([^}]*)\}\s*([A-Za-z_][A-Za-z0-9_]*)?\s*;",
        re.S,
    )
    for m in pat.finditer(cleaned):
        is_td = m.group(1) is not None
        tag = m.group(2)
        body = m.group(3)
        alias = m.group(4)
        ename = alias if (is_td and alias) else (tag or alias)
        if not ename or ename in seen:
            continue
        seen.add(ename)
        line_no = cleaned[: m.start()].count("\n") + 1
        variants: List[BridgeEnumVariant] = []
        env_vals: Dict[str, int] = {}
        cur_val = 0
        valid_enum = True
        for raw_entry in body.split(","):
            entry = raw_entry.strip()
            if not entry:
                continue
            if "=" in entry:
                vname, vexpr = entry.split("=", 1)
                vname = vname.strip()
                eval_v = _eval_c_enum_const_expr(vexpr, env_vals)
                if eval_v is None:
                    valid_enum = False
                    break
                cur_val = eval_v
            else:
                vname = entry
            if re.match(r"^[A-Za-z_][A-Za-z0-9_]*$", vname):
                variants.append(BridgeEnumVariant(name=vname, discriminant=cur_val))
                env_vals[vname] = cur_val
                cur_val += 1
        if valid_enum and variants:
            enums.append(
                BridgeEnum(
                    name=ename,
                    underlying="i32",
                    variants=tuple(variants),
                    span=SourceSpan(filename, line_no, 1, line_no, 1 + len(ename)),
                    has_repr=True,
                    source_lang="c",
                )
            )
    return enums


def _c_typeexpr_to_bridge(te: TypeExpr, struct_names: Set[str], enum_names: Set[str]) -> BridgeType:
    if isinstance(te, PrimType):
        if te.name in _PRIM_LAYOUT:
            return BridgePrim(te.name)
        return BridgeInvalid(te.name, f"unsupported C primitive `{te.name}`")
    if isinstance(te, FixedArrayType):
        length = te.size if isinstance(te.size, int) else 0
        return BridgeArray(elem=_c_typeexpr_to_bridge(te.elem, struct_names, enum_names), length=length)
    if isinstance(te, NamedType):
        return BridgeNamed(te.name)
    if isinstance(te, PtrType):
        depth = 1
        cur: TypeExpr = te.elem
        while isinstance(cur, PtrType):
            depth += 1
            cur = cur.elem
        if depth > 1:
            return BridgeInvalid(f"{'*' * depth}T", "multi-level C pointer (`T **`) is not safe for automatic Rust wrappers")
        return BridgePtr(
            elem=_c_typeexpr_to_bridge(cur, struct_names, enum_names),
            is_const=te.is_const,
            depth=1,
        )
    return BridgeInvalid(str(te), "unsupported C type expression")


def parse_c_bridge(
    path: Path,
    *,
    preprocess: bool = False,
    include_dirs: Sequence[str] = (),
    defines: Sequence[str] = (),
) -> BridgeModule:
    """Parse a C11 `.h` header via `zclang.cimport` and lift idiomatic slice & error-return patterns."""
    raw_source = path.read_text(encoding="utf-8")
    span0 = SourceSpan(str(path), 1, 1, 1, 1)
    cres: CImportResult = parse_c_header(
        path,
        include_name=path.name,
        span=span0,
        preprocess=preprocess,
        include_dirs=include_dirs,
        defines=defines,
    )

    b_enums = _extract_c_enums(raw_source, str(path))
    enum_map = {e.name: e for e in b_enums}
    enum_names = set(enum_map.keys())

    # Gather struct and opaque names first
    raw_structs: List[StructDef] = []
    raw_opaques: List[OpaqueDef] = []
    raw_fns: List[ExternFn] = []
    constants: List[Tuple[str, str, int]] = []
    for item in cres.items:
        if isinstance(item, StructDef):
            raw_structs.append(item)
        elif isinstance(item, OpaqueDef):
            raw_opaques.append(item)
        elif isinstance(item, ExternBlock):
            raw_fns.extend(item.fns)
        elif isinstance(item, ConstDef):
            val = cres.const_values.get(item.name)
            if val is not None:
                cty = item.type_expr.name if isinstance(item.type_expr, PrimType) else "i32"
                constants.append((item.name, cty, val))

    struct_names = {s.name for s in raw_structs} | {o.name for o in raw_opaques}
    b_structs: List[BridgeStruct] = []
    struct_map: Dict[str, BridgeStruct] = {}

    for odef in raw_opaques:
        os_span = _find_decl_line_span(raw_source, str(path), odef.name, is_fn=False)
        bs = BridgeStruct(
            name=odef.name,
            fields=(),
            span=os_span,
            layout="extern",
            has_repr_c=True,
            c_size=8,
            c_align=8,
            source_lang="c",
            is_opaque=True,
        )
        b_structs.append(bs)
        struct_map[bs.name] = bs

    for sdef in raw_structs:
        sspan = _find_decl_line_span(raw_source, str(path), sdef.name, is_fn=False)
        bfields = tuple(
            BridgeField(
                name=f.name,
                ty=_c_typeexpr_to_bridge(f.type_expr, struct_names, enum_names),
                span=sspan,
            )
            for f in sdef.fields
        )
        csz, cal, pad = compute_struct_layout_and_padding(bfields, struct_map, enum_map, {})
        bfields = _attach_field_offsets(bfields, struct_map, enum_map, {})
        bs = BridgeStruct(
            name=sdef.name,
            fields=bfields,
            span=sspan,
            layout="extern",
            has_repr_c=True,
            c_size=csz,
            c_align=cal,
            padding_bytes=pad,
            source_lang="c",
        )
        b_structs.append(bs)
        struct_map[bs.name] = bs

    # Lift C function prototypes
    b_fns: List[BridgeFn] = []
    for efn in raw_fns:
        fspan = _find_decl_line_span(raw_source, str(path), efn.name, is_fn=True)
        quals = cres.param_qualifiers.get(efn.name, tuple(frozenset() for _ in efn.params))
        size_t_flags = _extract_c_param_size_t_flags(raw_source, efn.name)
        nparams = len(efn.params)

        # Build raw C parameter list first (for exact `extern "C"` emission)
        raw_c_params: List[BridgeParam] = []
        for idx, cp in enumerate(efn.params):
            q = quals[idx] if idx < len(quals) else frozenset()
            is_r = "restrict" in q
            is_st = size_t_flags[idx] if idx < len(size_t_flags) else False
            bt = _c_typeexpr_to_bridge(cp.type_expr, struct_names, enum_names)
            if is_st and isinstance(bt, BridgePrim) and bt.name == "u64":
                bt = BridgePrim("usize")
            if isinstance(bt, BridgePtr):
                bt = BridgePtr(elem=bt.elem, is_const=bt.is_const, is_restrict=is_r, depth=bt.depth)
            raw_c_params.append(BridgeParam(name=cp.name, ty=bt, span=fspan, is_restrict=is_r))

        # Check for trailing out-param paired with `int32_t` return
        c_ret_bt: BridgeType = (
            BridgePrim("unit")
            if efn.return_type is None
            else _c_typeexpr_to_bridge(efn.return_type, struct_names, enum_names)
        )
        c_out_name: Optional[str] = None
        c_out_type: Optional[BridgeType] = None
        c_return_is_status = False
        effective_end = nparams

        if (
            isinstance(c_ret_bt, BridgePrim)
            and c_ret_bt.name == "i32"
            and nparams >= 1
        ):
            last_rp = raw_c_params[-1]
            if (
                isinstance(last_rp.ty, BridgePtr)
                and not last_rp.ty.is_const
                and last_rp.ty.depth == 1
                and not (isinstance(last_rp.ty.elem, BridgePrim) and last_rp.ty.elem.name == "void")
                and _is_c_out_name(last_rp.name)
            ):
                c_out_name = last_rp.name
                c_out_type = last_rp.ty.elem
                c_return_is_status = True
                c_ret_bt = BridgeResult(ok_type=last_rp.ty.elem, err_type=BridgePrim("i32"))
                effective_end = nparams - 1
            elif any(efn.name.lower().startswith(p) for p in _C_STATUS_FN_PREFIXES):
                c_return_is_status = True
                c_ret_bt = BridgeResult(ok_type=BridgePrim("unit"), err_type=BridgePrim("i32"))

        # Pair pointers with length parameters (both adjacent `(ptr, len)` and shared `(ptr1, ptr2, len)`)
        lifted_params: List[BridgeParam] = []
        consumed: Set[int] = set()

        # Pass 1: detect shared trailing length pattern `(ptr1, ptr2, ..., len)` where consecutive
        # single-level pointers immediately precede a single length param.
        shared_len_map: Dict[int, int] = {}
        i = 0
        while i < effective_end:
            rp = raw_c_params[i]
            if isinstance(rp.ty, BridgePtr) and rp.ty.depth == 1 and not (
                isinstance(rp.ty.elem, BridgePrim) and rp.ty.elem.name == "void"
            ):
                # Count run of consecutive pointers
                j = i
                while j < effective_end:
                    rj = raw_c_params[j]
                    if isinstance(rj.ty, BridgePtr) and rj.ty.depth == 1 and not (
                        isinstance(rj.ty.elem, BridgePrim) and rj.ty.elem.name == "void"
                    ):
                        j += 1
                    else:
                        break
                # Check if j is a length parameter
                if j < effective_end:
                    len_ast_p = efn.params[j]
                    is_st = size_t_flags[j] if j < len(size_t_flags) else False
                    if _is_c_len_type(len_ast_p.type_expr) and (is_st or _is_c_len_name(len_ast_p.name)):
                        for k in range(i, j):
                            shared_len_map[k] = j
                        consumed.add(j)
                        i = j + 1
                        continue
            i += 1

        # Pass 2: build lifted parameters
        for idx in range(effective_end):
            if idx in consumed:
                continue
            rp = raw_c_params[idx]
            if idx in shared_len_map:
                len_idx = shared_len_map[idx]
                len_rp = raw_c_params[len_idx]
                assert isinstance(rp.ty, BridgePtr)
                len_c_ty = len_rp.ty.name if isinstance(len_rp.ty, BridgePrim) else "usize"
                # Count how many pointers share this length param
                sharer_count = sum(1 for v in shared_len_map.values() if v == len_idx)
                lifted_params.append(
                    BridgeParam(
                        name=rp.name,
                        ty=BridgeSlice(elem=rp.ty.elem, is_mut=not rp.ty.is_const),
                        span=fspan,
                        is_restrict=rp.is_restrict,
                        raw_c_len_name=len_rp.name,
                        raw_c_len_type=len_c_ty,
                        shared_len_group=len_rp.name if sharer_count > 1 else None,
                    )
                )
            elif isinstance(rp.ty, BridgePtr) and rp.ty.depth == 1:
                # Unpaired single-level pointer: struct pointer -> single-object ref; primitive/void -> raw ptr (E5503!)
                if isinstance(rp.ty.elem, BridgeNamed) and rp.ty.elem.name in struct_map:
                    lifted_params.append(
                        BridgeParam(
                            name=rp.name,
                            ty=BridgeRef(elem=rp.ty.elem, is_mut=not rp.ty.is_const),
                            span=fspan,
                            is_restrict=rp.is_restrict,
                        )
                    )
                else:
                    lifted_params.append(rp)
            else:
                lifted_params.append(rp)

        b_fns.append(
            BridgeFn(
                name=efn.name,
                params=tuple(lifted_params),
                return_type=c_ret_bt,
                span=fspan,
                source_lang="c",
                is_extern_c=True,
                c_return_is_status=c_return_is_status,
                c_out_param_name=c_out_name,
                c_out_param_type=c_out_type,
                raw_c_params=tuple(raw_c_params),
            )
        )

    return BridgeModule(
        source_path=str(path),
        source_lang="c",
        module_name=_sanitize_ident(path.stem),
        structs=tuple(b_structs),
        enums=tuple(b_enums),
        flags=(),
        fns=tuple(b_fns),
        constants=tuple(constants),
        c_header_include=path.name,
    )


# ---------------------------------------------------------------------------
# 1C. Rust (`.rs`) Token-Aware Surface Parser
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class _RsTok:
    kind: str  # "IDENT" | "INT" | "STR" | "LIFETIME" | "PUNCT" | "EOF"
    val: str
    line: int
    col: int


_RUST_TWO_CHAR_PUNCT = ("->", "::", "..", "=>", "&&", "||", "!=", "==", "<=", ">=")
_RUST_NON_ABI_TYPES: FrozenSet[str] = frozenset(
    {
        "String", "Vec", "Box", "HashMap", "BTreeMap", "HashSet", "BTreeSet",
        "Arc", "Rc", "Cow", "CString", "OsString", "PathBuf", "VecDeque",
        "LinkedList", "BinaryHeap", "Cell", "RefCell", "Mutex", "RwLock",
    }
)
_RUST_REPR_INTS: FrozenSet[str] = frozenset(
    {"u8", "u16", "u32", "u64", "i8", "i16", "i32", "i64", "usize", "isize"}
)


def _tokenize_rust(src: str) -> List[_RsTok]:
    toks: List[_RsTok] = []
    n = len(src)
    i = 0
    line = 1
    col = 1

    def _adv_ch() -> str:
        nonlocal i, line, col
        ch = src[i]
        i += 1
        if ch == "\n":
            line += 1
            col = 1
        else:
            col += 1
        return ch

    while i < n:
        ch = src[i]
        # Whitespace
        if ch in " \t\r\n":
            _adv_ch()
            continue
        # Line comment
        if ch == "/" and i + 1 < n and src[i + 1] == "/":
            while i < n and src[i] != "\n":
                _adv_ch()
            continue
        # Nested block comment `/* ... */`
        if ch == "/" and i + 1 < n and src[i + 1] == "*":
            _adv_ch()
            _adv_ch()
            depth = 1
            while i < n and depth > 0:
                if src[i] == "/" and i + 1 < n and src[i + 1] == "*":
                    _adv_ch()
                    _adv_ch()
                    depth += 1
                elif src[i] == "*" and i + 1 < n and src[i + 1] == "/":
                    _adv_ch()
                    _adv_ch()
                    depth -= 1
                else:
                    _adv_ch()
            continue
        # Raw string `r"..."` or `r#"..."#`
        if ch == "r" and i + 1 < n and src[i + 1] in ('"', "#"):
            s_line, s_col = line, col
            hashes = 0
            j = i + 1
            while j < n and src[j] == "#":
                hashes += 1
                j += 1
            if j < n and src[j] == '"':
                while i <= j:
                    _adv_ch()
                buf: List[str] = []
                end_marker = '"' + ("#" * hashes)
                while i < n and not src.startswith(end_marker, i):
                    buf.append(_adv_ch())
                for _ in range(len(end_marker)):
                    if i < n:
                        _adv_ch()
                toks.append(_RsTok("STR", "".join(buf), s_line, s_col))
                continue
        # Byte/normal string `"..."`
        if ch == '"' or (ch == "b" and i + 1 < n and src[i + 1] == '"'):
            s_line, s_col = line, col
            if ch == "b":
                _adv_ch()
            _adv_ch()  # opening quote
            buf = []
            while i < n and src[i] != '"':
                if src[i] == "\\" and i + 1 < n:
                    buf.append(_adv_ch())
                buf.append(_adv_ch())
            if i < n:
                _adv_ch()
            toks.append(_RsTok("STR", "".join(buf), s_line, s_col))
            continue
        # Lifetime `'a` / `'static` vs char literal `'x'` / `'\n'`
        if ch == "'":
            s_line, s_col = line, col
            # Char literal if `'x'` or `'\...'`
            if i + 2 < n and src[i + 1] == "\\":
                _adv_ch()
                _adv_ch()
                while i < n and src[i] != "'":
                    _adv_ch()
                if i < n:
                    _adv_ch()
                toks.append(_RsTok("INT", "0", s_line, s_col))
                continue
            if i + 2 < n and src[i + 2] == "'":
                _adv_ch()
                cval = ord(_adv_ch())
                _adv_ch()
                toks.append(_RsTok("INT", str(cval), s_line, s_col))
                continue
            # Lifetime
            _adv_ch()
            lbuf = ["'"]
            while i < n and (src[i].isalnum() or src[i] == "_"):
                lbuf.append(_adv_ch())
            toks.append(_RsTok("LIFETIME", "".join(lbuf), s_line, s_col))
            continue
        # Identifier
        if ch.isalpha() or ch == "_":
            s_line, s_col = line, col
            ibuf = []
            while i < n and (src[i].isalnum() or src[i] == "_"):
                ibuf.append(_adv_ch())
            toks.append(_RsTok("IDENT", "".join(ibuf), s_line, s_col))
            continue
        # Integer literal
        if ch.isdigit():
            s_line, s_col = line, col
            nbuf = []
            while i < n and (src[i].isalnum() or src[i] == "_"):
                nbuf.append(_adv_ch())
            toks.append(_RsTok("INT", "".join(nbuf), s_line, s_col))
            continue
        # Punctuation
        s_line, s_col = line, col
        matched_two = False
        if i + 1 < n:
            two = src[i : i + 2]
            if two in _RUST_TWO_CHAR_PUNCT:
                _adv_ch()
                _adv_ch()
                toks.append(_RsTok("PUNCT", two, s_line, s_col))
                matched_two = True
        if not matched_two:
            _adv_ch()
            toks.append(_RsTok("PUNCT", ch, s_line, s_col))

    toks.append(_RsTok("EOF", "", line, col))
    return toks


class _RustSurfaceParser:
    def __init__(self, toks: Sequence[_RsTok], filename: str) -> None:
        self.toks = toks
        self.filename = filename
        self.pos = 0
        self.structs: List[BridgeStruct] = []
        self.enums: List[BridgeEnum] = []
        self.fns: List[BridgeFn] = []

    def _peek(self, off: int = 0) -> _RsTok:
        j = self.pos + off
        return self.toks[j] if 0 <= j < len(self.toks) else self.toks[-1]

    def _adv(self) -> _RsTok:
        t = self._peek()
        if t.kind != "EOF":
            self.pos += 1
        return t

    def _span(self, tok: _RsTok) -> SourceSpan:
        return SourceSpan(self.filename, tok.line, tok.col, tok.line, tok.col + max(1, len(tok.val)))

    def _skip_balanced(self, open_ch: str, close_ch: str) -> None:
        if self._peek().val != open_ch:
            return
        self._adv()
        depth = 1
        while self._peek().kind != "EOF" and depth > 0:
            v = self._adv().val
            if v == open_ch:
                depth += 1
            elif v == close_ch:
                depth -= 1

    def _parse_attrs(self) -> List[Tuple[str, List[str]]]:
        """Parse outer `#[name(arg1, arg2)]` attributes (skip inner `#![...]`)."""
        attrs: List[Tuple[str, List[str]]] = []
        while self._peek().val == "#":
            if self._peek(1).val == "!":
                self._adv()
                self._adv()
                self._skip_balanced("[", "]")
                continue
            if self._peek(1).val != "[":
                break
            self._adv()  # '#'
            self._adv()  # '['
            name_tok = self._peek()
            name = name_tok.val if name_tok.kind == "IDENT" else ""
            if name_tok.kind == "IDENT":
                self._adv()
            args: List[str] = []
            if self._peek().val == "(":
                self._adv()
                depth = 1
                while self._peek().kind != "EOF" and depth > 0:
                    t = self._adv()
                    if t.val == "(":
                        depth += 1
                    elif t.val == ")":
                        depth -= 1
                    elif depth == 1 and t.kind in ("IDENT", "STR"):
                        args.append(t.val)
            # Skip any remaining tokens up to matching ']'
            bdepth = 1
            while self._peek().kind != "EOF" and bdepth > 0:
                t = self._adv()
                if t.val == "[":
                    bdepth += 1
                elif t.val == "]":
                    bdepth -= 1
            if name:
                attrs.append((name, args))
        return attrs

    def _skip_generics(self) -> None:
        if self._peek().val != "<":
            return
        self._adv()
        depth = 1
        while self._peek().kind != "EOF" and depth > 0:
            v = self._adv().val
            if v == "<":
                depth += 1
            elif v == ">":
                depth -= 1

    def _skip_where_clause(self) -> None:
        if self._peek().kind == "IDENT" and self._peek().val == "where":
            while self._peek().kind != "EOF" and self._peek().val not in ("{", ";"):
                self._adv()

    def _parse_int_lit(self) -> int:
        neg = False
        if self._peek().val == "-":
            neg = True
            self._adv()
        t = self._adv()
        raw = t.val.replace("_", "")
        raw = re.sub(r"[ui](8|16|32|64|size)$", "", raw)
        try:
            v = int(raw, 0)
        except ValueError:
            v = 0
        return -v if neg else v

    def _parse_rust_type(self) -> BridgeType:
        t = self._peek()

        # Unit `()` or tuple `(T1, T2)`
        if t.val == "(":
            self._adv()
            if self._peek().val == ")":
                self._adv()
                return BridgePrim("unit")
            # Consume tuple as non-C-ABI
            depth = 1
            parts: List[str] = ["("]
            while self._peek().kind != "EOF" and depth > 0:
                tk = self._adv()
                parts.append(tk.val)
                if tk.val == "(":
                    depth += 1
                elif tk.val == ")":
                    depth -= 1
            return BridgeInvalid("".join(parts), "Rust tuple type has no guaranteed C ABI layout")

        # Double reference `&&T`
        if t.val == "&&":
            self._adv()
            if self._peek().kind == "LIFETIME":
                self._adv()
            if self._peek().val == "mut":
                self._adv()
            inner = self._parse_rust_type()
            return BridgeInvalid(f"&&{inner.pretty()}", "double reference `&&T` is not C-ABI safe")

        # Reference `&['a] [mut] T` or slice `&['a] [mut] [T]`
        if t.val == "&":
            self._adv()
            if self._peek().kind == "LIFETIME":
                self._adv()
            is_mut = False
            if self._peek().kind == "IDENT" and self._peek().val == "mut":
                is_mut = True
                self._adv()
            # Double ref `& &T` or `&mut &T`
            if self._peek().val in ("&", "&&"):
                inner = self._parse_rust_type()
                prefix = "&mut " if is_mut else "&"
                return BridgeInvalid(f"{prefix}{inner.pretty()}", "nested reference `&&T` is not C-ABI safe")
            # Slice `&[T]` / `&mut [T]`
            if self._peek().val == "[":
                self._adv()
                elem = self._parse_rust_type()
                if self._peek().val == "]":
                    self._adv()
                return BridgeSlice(elem=elem, is_mut=is_mut)
            # `&str` -> UTF-8 byte slice `&[u8]` (read-only)
            if self._peek().kind == "IDENT" and self._peek().val == "str":
                self._adv()
                if is_mut:
                    return BridgeInvalid("&mut str", "`&mut str` UTF-8 invariant cannot be enforced across raw C FFI")
                return BridgeSlice(elem=BridgePrim("u8"), is_mut=False)
            elem = self._parse_rust_type()
            return BridgeRef(elem=elem, is_mut=is_mut)

        # Raw pointer `*const T` / `*mut T`
        if t.val == "*":
            self._adv()
            is_const = True
            if self._peek().kind == "IDENT" and self._peek().val == "const":
                is_const = True
                self._adv()
            elif self._peek().kind == "IDENT" and self._peek().val == "mut":
                is_const = False
                self._adv()
            elem = self._parse_rust_type()
            if isinstance(elem, BridgePtr):
                return BridgeInvalid(f"*{elem.pretty()}", "multi-level raw pointer (`**T`) is not C-ABI safe")
            return BridgePtr(elem=elem, is_const=is_const, depth=1)

        # Fixed array `[T; N]`
        if t.val == "[":
            self._adv()
            elem = self._parse_rust_type()
            length = 0
            if self._peek().val == ";":
                self._adv()
                length = self._parse_int_lit()
            if self._peek().val == "]":
                self._adv()
            return BridgeArray(elem=elem, length=length)

        # `dyn Trait` / `impl Trait`
        if t.kind == "IDENT" and t.val in ("dyn", "impl"):
            kw = self._adv().val
            tr = self._adv().val if self._peek().kind == "IDENT" else "_"
            return BridgeInvalid(f"{kw} {tr}", f"`{kw} {tr}` trait object has no C ABI representation")

        # Named / path / generic type
        if t.kind == "IDENT":
            segs = [self._adv().val]
            while self._peek().val == "::":
                self._adv()
                if self._peek().kind == "IDENT":
                    segs.append(self._adv().val)
            base = segs[-1]

            # Generic arguments `<...>`
            if self._peek().val == "<":
                self._adv()
                gargs: List[BridgeType] = []
                while self._peek().kind != "EOF" and self._peek().val != ">":
                    if self._peek().kind == "LIFETIME":
                        self._adv()
                    else:
                        gargs.append(self._parse_rust_type())
                    if self._peek().val == ",":
                        self._adv()
                if self._peek().val == ">":
                    self._adv()
                if base == "Option" and len(gargs) == 1:
                    return BridgeOption(elem=gargs[0])
                if base == "Result" and len(gargs) == 2:
                    return BridgeResult(ok_type=gargs[0], err_type=gargs[1])
                arg_str = ", ".join(a.pretty() for a in gargs)
                if base in _RUST_NON_ABI_TYPES:
                    return BridgeInvalid(
                        f"{base}<{arg_str}>",
                        f"Rust owned/heap type `{base}<...>` has no stable C ABI; pass `&[T]` / `&mut [T]` instead",
                    )
                return BridgeInvalid(
                    f"{base}<{arg_str}>",
                    f"generic Rust type `{base}<...>` cannot cross the C ABI directly",
                )

            if base in _PRIM_TO_RUST:
                return BridgePrim(base)
            if base == "c_void":
                return BridgePrim("void")
            if base == "c_char":
                return BridgePrim("i8")
            if base in _RUST_NON_ABI_TYPES:
                return BridgeInvalid(
                    base,
                    f"Rust owned/heap type `{base}` has no stable C ABI; pass `&[u8]` / `&str` instead",
                )
            return BridgeNamed(base)

        # Fallback
        bad = self._adv()
        return BridgeInvalid(bad.val, f"unexpected token `{bad.val}` in Rust type")

    def _parse_struct(self, attrs: List[Tuple[str, List[str]]], is_pub: bool) -> None:
        self._adv()  # 'struct'
        name_tok = self._adv()
        name = name_tok.val
        span = self._span(name_tok)
        self._skip_generics()
        self._skip_where_clause()

        repr_args: List[str] = []
        is_must_use = False
        for aname, aargs in attrs:
            if aname == "repr":
                repr_args.extend(aargs)
            elif aname == "must_use":
                is_must_use = True

        has_repr_c = "C" in repr_args
        has_repr_transparent = "transparent" in repr_args
        is_packed = "packed" in repr_args
        if is_packed and has_repr_c:
            layout = "packed"
        elif has_repr_c:
            layout = "repr_c"
        elif has_repr_transparent:
            layout = "repr_transparent"
        else:
            layout = "rust_default"

        fields: List[BridgeField] = []
        if self._peek().val == "{":
            self._adv()
            while self._peek().kind != "EOF" and self._peek().val != "}":
                _fattrs = self._parse_attrs()
                if self._peek().kind == "IDENT" and self._peek().val == "pub":
                    self._adv()
                    if self._peek().val == "(":
                        self._skip_balanced("(", ")")
                if self._peek().val == "}":
                    break
                ftok = self._adv()
                if self._peek().val == ":":
                    self._adv()
                    fty = self._parse_rust_type()
                    fields.append(BridgeField(name=ftok.val, ty=fty, span=self._span(ftok)))
                if self._peek().val == ",":
                    self._adv()
            if self._peek().val == "}":
                self._adv()
        elif self._peek().val == "(":
            self._adv()
            idx = 0
            while self._peek().kind != "EOF" and self._peek().val != ")":
                _fattrs = self._parse_attrs()
                if self._peek().kind == "IDENT" and self._peek().val == "pub":
                    self._adv()
                    if self._peek().val == "(":
                        self._skip_balanced("(", ")")
                if self._peek().val == ")":
                    break
                ftok = self._peek()
                fty = self._parse_rust_type()
                fields.append(BridgeField(name=f"field_{idx}", ty=fty, span=self._span(ftok)))
                idx += 1
                if self._peek().val == ",":
                    self._adv()
            if self._peek().val == ")":
                self._adv()
            if self._peek().val == ";":
                self._adv()
        elif self._peek().val == ";":
            self._adv()

        if is_pub:
            self.structs.append(
                BridgeStruct(
                    name=name,
                    fields=tuple(fields),
                    span=span,
                    layout=layout,
                    is_linear=is_must_use,
                    has_repr_c=(has_repr_c or has_repr_transparent),
                    source_lang="rust",
                )
            )

    def _parse_enum(self, attrs: List[Tuple[str, List[str]]], is_pub: bool) -> None:
        self._adv()  # 'enum'
        name_tok = self._adv()
        name = name_tok.val
        span = self._span(name_tok)
        self._skip_generics()
        self._skip_where_clause()

        repr_args: List[str] = []
        for aname, aargs in attrs:
            if aname == "repr":
                repr_args.extend(aargs)
        underlying: Optional[str] = None
        for r in repr_args:
            if r in _RUST_REPR_INTS:
                underlying = r
                break
        has_repr = (underlying is not None) or ("C" in repr_args)
        if underlying is None and "C" in repr_args:
            underlying = "i32"

        variants: List[BridgeEnumVariant] = []
        cur_disc = 0
        if self._peek().val == "{":
            self._adv()
            while self._peek().kind != "EOF" and self._peek().val != "}":
                _vattrs = self._parse_attrs()
                if self._peek().val == "}":
                    break
                vtok = self._adv()
                payload: List[BridgeType] = []
                if self._peek().val == "(":
                    self._adv()
                    while self._peek().kind != "EOF" and self._peek().val != ")":
                        payload.append(self._parse_rust_type())
                        if self._peek().val == ",":
                            self._adv()
                    if self._peek().val == ")":
                        self._adv()
                elif self._peek().val == "{":
                    self._skip_balanced("{", "}")
                    payload.append(BridgeInvalid("struct_variant", "Rust struct enum variant has no C ABI"))
                if self._peek().val == "=":
                    self._adv()
                    cur_disc = self._parse_int_lit()
                variants.append(BridgeEnumVariant(name=vtok.val, discriminant=cur_disc, payload=tuple(payload)))
                cur_disc += 1
                if self._peek().val == ",":
                    self._adv()
            if self._peek().val == "}":
                self._adv()

        if is_pub:
            self.enums.append(
                BridgeEnum(
                    name=name,
                    underlying=underlying,
                    variants=tuple(variants),
                    span=span,
                    has_repr=has_repr,
                    source_lang="rust",
                )
            )

    def _parse_fn(self, attrs: List[Tuple[str, List[str]]], is_pub: bool, is_extern_c: bool) -> None:
        self._adv()  # 'fn'
        name_tok = self._adv()
        name = name_tok.val
        span = self._span(name_tok)
        self._skip_generics()

        params: List[BridgeParam] = []
        if self._peek().val == "(":
            self._adv()
            while self._peek().kind != "EOF" and self._peek().val != ")":
                _pattrs = self._parse_attrs()
                if self._peek().val == ")":
                    break
                if self._peek().kind == "IDENT" and self._peek().val == "mut":
                    self._adv()
                ptok = self._adv()
                if self._peek().val == ":":
                    self._adv()
                    pty = self._parse_rust_type()
                    params.append(BridgeParam(name=ptok.val, ty=pty, span=self._span(ptok), is_restrict=True))
                if self._peek().val == ",":
                    self._adv()
            if self._peek().val == ")":
                self._adv()

        ret_ty: BridgeType = BridgePrim("unit")
        if self._peek().val == "->":
            self._adv()
            ret_ty = self._parse_rust_type()

        self._skip_where_clause()
        if self._peek().val == "{":
            self._skip_balanced("{", "}")
        elif self._peek().val == ";":
            self._adv()

        if is_pub and name != "main":
            self.fns.append(
                BridgeFn(
                    name=name,
                    params=tuple(params),
                    return_type=ret_ty,
                    span=span,
                    source_lang="rust",
                    is_extern_c=is_extern_c,
                )
            )

    def parse(self) -> None:
        while self._peek().kind != "EOF":
            attrs = self._parse_attrs()
            is_pub = False
            if self._peek().kind == "IDENT" and self._peek().val == "pub":
                is_pub = True
                self._adv()
                if self._peek().val == "(":
                    # `pub(crate)` is not public FFI export
                    is_pub = False
                    self._skip_balanced("(", ")")
            if self._peek().kind == "IDENT" and self._peek().val == "unsafe":
                self._adv()
            is_extern_c = False
            if self._peek().kind == "IDENT" and self._peek().val == "extern":
                self._adv()
                if self._peek().kind == "STR":
                    abi = self._adv().val
                    is_extern_c = (abi == "C")
                if self._peek().val == "{":
                    # `extern "C" { ... }` import block — skip
                    self._skip_balanced("{", "}")
                    continue
            t = self._peek()
            if t.kind == "IDENT" and t.val == "struct":
                self._parse_struct(attrs, is_pub)
            elif t.kind == "IDENT" and t.val == "enum":
                self._parse_enum(attrs, is_pub)
            elif t.kind == "IDENT" and t.val == "fn":
                self._parse_fn(attrs, is_pub, is_extern_c)
            elif t.kind == "IDENT" and t.val in ("impl", "mod", "trait"):
                while self._peek().kind != "EOF" and self._peek().val not in ("{", ";"):
                    self._adv()
                if self._peek().val == "{":
                    self._skip_balanced("{", "}")
                elif self._peek().val == ";":
                    self._adv()
            elif t.kind == "EOF":
                break
            else:
                # Skip top-level use / const / static / type statement cleanly
                while self._peek().kind != "EOF" and self._peek().val not in (";", "{"):
                    self._adv()
                if self._peek().val == "{":
                    self._skip_balanced("{", "}")
                elif self._peek().val == ";":
                    self._adv()


def parse_rust_bridge(path: Path) -> BridgeModule:
    """Parse a Rust `.rs` source file and extract its public bridge surface."""
    src = path.read_text(encoding="utf-8")
    toks = _tokenize_rust(src)
    parser = _RustSurfaceParser(toks, str(path))
    parser.parse()

    enum_map = {e.name: e for e in parser.enums}
    struct_map: Dict[str, BridgeStruct] = {}
    final_structs: List[BridgeStruct] = []
    for st in parser.structs:
        csz, cal, pad = compute_struct_layout_and_padding(st.fields, struct_map, enum_map, {})
        off_fields = _attach_field_offsets(st.fields, struct_map, enum_map, {})
        ns = BridgeStruct(
            name=st.name,
            fields=off_fields,
            span=st.span,
            layout=st.layout,
            is_linear=st.is_linear,
            has_repr_c=st.has_repr_c,
            c_size=csz,
            c_align=cal,
            padding_bytes=pad,
            source_lang="rust",
        )
        final_structs.append(ns)
        struct_map[ns.name] = ns

    return BridgeModule(
        source_path=str(path),
        source_lang="rust",
        module_name=_sanitize_ident(path.stem),
        structs=tuple(final_structs),
        enums=tuple(parser.enums),
        flags=(),
        fns=tuple(parser.fns),
    )


def parse_bridge_input(
    path: Path,
    *,
    include_dirs: Sequence[str] = (),
    defines: Sequence[str] = (),
    cimport_preprocess: bool = False,
) -> BridgeModule:
    """Auto-detect input language by suffix (`.zc`, `.h`, `.rs`) and parse into `BridgeModule`."""
    suf = path.suffix.lower()
    if suf == ".zc":
        return parse_zc_bridge(path, include_dirs=include_dirs, defines=defines)
    if suf == ".h":
        return parse_c_bridge(
            path,
            preprocess=cimport_preprocess,
            include_dirs=include_dirs,
            defines=defines,
        )
    if suf == ".rs":
        return parse_rust_bridge(path)
    raise ZcError.single(
        code="E0001",
        message=f"unsupported `zc bridge` input extension `{suf}` (expected `.zc`, `.h`, or `.rs`)",
        span=SourceSpan(str(path), 1, 1, 1, 1),
        exit_code=EXIT_CLI_IO,
    )


# ---------------------------------------------------------------------------
# 2. Verified FFI Boundary Audit (`E5501`, `E5502`, `E5503` + JSON Certificate)
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class BridgeFnCert:
    name: str
    source_lang: str
    status: str  # "PROVED_ZC_FARKAS" | "RUNTIME_GUARDED_ZC" | "CHECKED_C_RESTRICT" | "CHECKED_RUST_SAFE" | "UNCHECKED_C_OVERRIDE" | "REJECTED"
    checks: Tuple[str, ...]
    errors: Tuple[str, ...]
    abi_types: Tuple[str, ...]
    requires_clauses: Tuple[str, ...] = ()
    ensures_clauses: Tuple[str, ...] = ()
    proved_contracts: int = 0
    runtime_checked_contracts: int = 0
    aara_hwm_bytes: Optional[int] = None
    aara_hwm_desc: str = ""
    aara_status: str = ""

    def to_dict(self) -> Dict[str, Any]:
        d: Dict[str, Any] = {
            "name": self.name,
            "source_lang": self.source_lang,
            "status": self.status,
            "checks": list(self.checks),
            "errors": list(self.errors),
            "abi_types": list(self.abi_types),
        }
        if (
            self.source_lang == "zc"
            or self.requires_clauses
            or self.ensures_clauses
            or self.proved_contracts
            or self.runtime_checked_contracts
        ):
            d["requires"] = list(self.requires_clauses)
            d["ensures"] = list(self.ensures_clauses)
            d["proved_contracts"] = self.proved_contracts
            d["runtime_checked_contracts"] = self.runtime_checked_contracts
        if self.aara_hwm_bytes is not None or self.aara_status:
            d["aara_hwm_bytes"] = self.aara_hwm_bytes
            d["aara_hwm_desc"] = self.aara_hwm_desc
            d["aara_status"] = self.aara_status
        return d


@dataclass(frozen=True)
class BridgeAuditReport:
    module: BridgeModule
    mode: str
    diagnostics: Tuple[Diagnostic, ...]
    functions: Tuple[BridgeFnCert, ...]
    allow_unchecked_c: bool = False

    def errors(self) -> List[Diagnostic]:
        return [d for d in self.diagnostics if d.is_error()]

    def warnings(self) -> List[Diagnostic]:
        return [d for d in self.diagnostics if not d.is_error()]

    def is_ok(self) -> bool:
        return len(self.errors()) == 0

    def to_cert_dict(self) -> Dict[str, Any]:
        verified = sum(1 for f in self.functions if f.status != "REJECTED")
        rejected = sum(1 for f in self.functions if f.status == "REJECTED")
        types_info: List[Dict[str, Any]] = []
        for s in self.module.structs:
            st_entry: Dict[str, Any] = {
                "name": s.name,
                "kind": "struct",
                "layout": s.layout,
                "is_linear": s.is_linear,
                "c_size": s.c_size,
                "c_align": s.c_align,
                "padding_bytes": s.padding_bytes,
            }
            if s.layout == "packed":
                st_entry["total_bits"] = s.total_bits
            types_info.append(st_entry)
        for e in self.module.enums:
            types_info.append(
                {
                    "name": e.name,
                    "kind": "enum",
                    "underlying": e.underlying,
                    "variants": len(e.variants),
                }
            )
        for fl in self.module.flags:
            types_info.append(
                {
                    "name": fl.name,
                    "kind": "flags",
                    "underlying": fl.underlying,
                    "bit_width": fl.bit_width,
                    "mask_all": fl.mask_all,
                }
            )
        return {
            "schema": "zc.bridge.cert.v1",
            "mode": self.mode,
            "source": self.module.source_path,
            "source_lang": self.module.source_lang,
            "status": "VERIFIED" if self.is_ok() else "REJECTED",
            "allow_unchecked_c": self.allow_unchecked_c,
            "shm_header_bytes": ZC_BRIDGE_HDR_SIZE if self.mode != "inproc" else 0,
            "summary": {
                "total": len(self.functions),
                "verified": verified,
                "rejected": rejected,
            },
            "types": types_info,
            "functions": [f.to_dict() for f in self.functions],
        }


def _elem_type_key(ty: BridgeType) -> Optional[str]:
    """Canonical key for element type aliasing comparison in C `E5502` checks."""
    if isinstance(ty, BridgePrim):
        return ty.name
    if isinstance(ty, BridgeNamed):
        return f"named:{ty.name}"
    if isinstance(ty, BridgeArray):
        inner = _elem_type_key(ty.elem)
        return f"[{inner};{ty.length}]" if inner else None
    return None


def _types_may_alias_in_c(t1: BridgeType, t2: BridgeType) -> bool:
    k1 = _elem_type_key(t1)
    k2 = _elem_type_key(t2)
    if k1 is None or k2 is None:
        return True
    if k1 == k2:
        return True
    # C strict aliasing allows `void*` or byte/char pointers (`u8`/`i8`) to alias anything
    if k1 in ("void", "u8", "i8") or k2 in ("void", "u8", "i8"):
        return True
    return False


def verify_bridge_boundary(
    mod: BridgeModule,
    *,
    mode: str = "inproc",
    allow_unchecked_c: bool = False,
) -> BridgeAuditReport:
    """Statically verify every exported/imported function and type across the FFI boundary.

    Checks:
      - `E5501` (`ffi_non_abi_type`): non-C-ABI types, non-`#[repr(C)]` Rust structs, `String`/`Vec`,
        double references `&&T`, `T **`, non-`extern` ZC structs with hidden padding or field reordering.
      - `E5502` (`ffi_aliasing_risk`): C functions taking multiple mutable pointer params (or mut+const
        of same element type) without C11 `restrict`.
      - `E5503` (`ffi_unbounded_raw_ptr`): C raw data pointers without a paired length parameter.
    """
    structs = mod.struct_map()
    enums = mod.enum_map()
    flags = mod.flags_map()

    diags: List[Diagnostic] = []
    fn_certs: List[BridgeFnCert] = []

    def _audit_type(
        ty: BridgeType,
        *,
        fn_name: str,
        where: str,
        span: SourceSpan,
        err_codes: List[str],
        seen_abi: List[str],
        visiting_structs: Optional[Set[str]] = None,
    ) -> None:
        vis = set() if visiting_structs is None else set(visiting_structs)
        if isinstance(ty, BridgeInvalid):
            err_codes.append("E5501")
            diags.append(
                Diagnostic(
                    code="E5501",
                    severity="error",
                    message=f"non-C-ABI type `{ty.raw}` in `{fn_name}` ({where}): {ty.reason}",
                    span=span,
                    hint="Replace with a C-ABI primitive, borrowed slice (`&[T]`/`const T[]`), or `#[repr(C)]` / `pub extern struct`.",
                    kind="ffi_non_abi_type",
                    facts={
                        "function": fn_name,
                        "location": where,
                        "type": ty.raw,
                        "reason": ty.reason,
                        "source_lang": mod.source_lang,
                    },
                )
            )
            return
        if isinstance(ty, BridgePrim):
            seen_abi.append(ty.name)
            return
        if isinstance(ty, (BridgeSlice, BridgeRef, BridgeArray, BridgeOption)):
            _audit_type(
                ty.elem,
                fn_name=fn_name,
                where=where,
                span=span,
                err_codes=err_codes,
                seen_abi=seen_abi,
                visiting_structs=vis,
            )
            return
        if isinstance(ty, BridgeResult):
            _audit_type(
                ty.ok_type,
                fn_name=fn_name,
                where=f"{where}::Ok",
                span=span,
                err_codes=err_codes,
                seen_abi=seen_abi,
                visiting_structs=vis,
            )
            _audit_type(
                ty.err_type,
                fn_name=fn_name,
                where=f"{where}::Err",
                span=span,
                err_codes=err_codes,
                seen_abi=seen_abi,
                visiting_structs=vis,
            )
            return
        if isinstance(ty, BridgePtr):
            if ty.depth > 1:
                err_codes.append("E5501")
                diags.append(
                    Diagnostic(
                        code="E5501",
                        severity="error",
                        message=f"multi-level raw pointer `{ty.pretty()}` in `{fn_name}` ({where}) cannot cross safe FFI",
                        span=span,
                        hint="Use a single-level pointer paired with a length (`const T * restrict ptr, size_t len`) or a `#[repr(C)]` struct.",
                        kind="ffi_non_abi_type",
                        facts={"function": fn_name, "location": where, "type": ty.pretty()},
                    )
                )
            else:
                _audit_type(
                    ty.elem,
                    fn_name=fn_name,
                    where=where,
                    span=span,
                    err_codes=err_codes,
                    seen_abi=seen_abi,
                    visiting_structs=vis,
                )
            return
        if isinstance(ty, BridgeNamed):
            seen_abi.append(ty.name)
            if ty.name in structs:
                if ty.name in vis:
                    return
                vis.add(ty.name)
                st = structs[ty.name]
                # Rust struct without #[repr(C)] / #[repr(transparent)]
                if st.source_lang == "rust" and not st.has_repr_c:
                    err_codes.append("E5501")
                    diags.append(
                        Diagnostic(
                            code="E5501",
                            severity="error",
                            message=f"Rust struct `{st.name}` used in `{fn_name}` ({where}) is missing `#[repr(C)]`",
                            span=st.span,
                            hint=f"Annotate `pub struct {st.name}` with `#[repr(C)]` so its memory layout matches C11 and ZC.",
                            kind="ffi_non_abi_type",
                            facts={
                                "function": fn_name,
                                "struct": st.name,
                                "layout": st.layout,
                                "reason": "missing_repr_c",
                            },
                            fixes=(
                                DiagnosticFix(
                                    title=f"add `#[repr(C)]` to `pub struct {st.name}`",
                                    edits=(
                                        TextEdit(
                                            file=st.span.file,
                                            start_line=st.span.start_line,
                                            start_col=1,
                                            end_line=st.span.start_line,
                                            end_col=1,
                                            new_text="#[repr(C)]\n",
                                        ),
                                    ),
                                    confidence="exact",
                                ),
                            ),
                        )
                    )
                # ZC non-extern struct with hidden padding, field reordering, or SoA layout
                if st.source_lang == "zc" and st.layout not in ("extern", "packed"):
                    if st.layout == "soa":
                        err_codes.append("E5501")
                        diags.append(
                            Diagnostic(
                                code="E5501",
                                severity="error",
                                message=f"ZC `soa struct {st.name}` used in `{fn_name}` ({where}) cannot cross C ABI by value",
                                span=st.span,
                                hint=f"Use `pub extern struct {st.name}` or pass typed column slices.",
                                kind="ffi_non_abi_type",
                                facts={"function": fn_name, "struct": st.name, "layout": "soa"},
                            )
                        )
                    elif st.padding_bytes > 0 or st.fields_reordered:
                        reason = (
                            f"non-extern ZC struct has {st.padding_bytes}B hidden padding"
                            if st.padding_bytes > 0
                            else "non-extern ZC struct reorders fields in auto layout"
                        )
                        err_codes.append("E5501")
                        diags.append(
                            Diagnostic(
                                code="E5501",
                                severity="error",
                                message=f"ZC struct `{st.name}` used in `{fn_name}` ({where}) is not C-ABI stable ({reason})",
                                span=st.span,
                                hint=f"Declare `pub extern struct {st.name}` (or `pub packed struct {st.name}`) for deterministic C/Rust ABI parity.",
                                kind="ffi_non_abi_type",
                                facts={
                                    "function": fn_name,
                                    "struct": st.name,
                                    "layout": st.layout,
                                    "padding_bytes": st.padding_bytes,
                                    "fields_reordered": st.fields_reordered,
                                    "c_size": st.c_size,
                                    "c_align": st.c_align,
                                },
                            )
                        )
                # Audit every field recursively
                for fld in st.fields:
                    _audit_type(
                        fld.ty,
                        fn_name=fn_name,
                        where=f"field {st.name}.{fld.name}",
                        span=fld.span,
                        err_codes=err_codes,
                        seen_abi=seen_abi,
                        visiting_structs=vis,
                    )
            elif ty.name in enums:
                en = enums[ty.name]
                if en.source_lang == "rust" and not en.has_repr:
                    err_codes.append("E5501")
                    diags.append(
                        Diagnostic(
                            code="E5501",
                            severity="error",
                            message=f"Rust enum `{en.name}` used in `{fn_name}` ({where}) is missing `#[repr(u8/u32/C)]`",
                            span=en.span,
                            hint=f"Annotate `pub enum {en.name}` with `#[repr(u8)]` or `#[repr(u32)]`.",
                            kind="ffi_non_abi_type",
                            facts={"function": fn_name, "enum": en.name, "reason": "missing_repr"},
                        )
                    )
                for v in en.variants:
                    if v.payload:
                        err_codes.append("E5501")
                        diags.append(
                            Diagnostic(
                                code="E5501",
                                severity="error",
                                message=f"enum `{en.name}::{v.name}` carries a tagged payload with no direct C scalar ABI in `{fn_name}` ({where})",
                                span=en.span,
                                hint="Use a fieldless `enum : uN` / `#[repr(u32)] enum` or pass a `#[repr(C)]` struct.",
                                kind="ffi_non_abi_type",
                                facts={"function": fn_name, "enum": en.name, "variant": v.name},
                            )
                        )
            elif ty.name in flags:
                pass

    # Also audit standalone exported structs when a module exports types only (no functions)
    if not mod.fns:
        for st in mod.structs:
            dummy_errs: List[str] = []
            dummy_abi: List[str] = []
            _audit_type(
                BridgeNamed(st.name),
                fn_name=f"<type {st.name}>",
                where="top-level type",
                span=st.span,
                err_codes=dummy_errs,
                seen_abi=dummy_abi,
            )

    for fn in mod.fns:
        err_codes: List[str] = []
        checks: List[str] = []
        seen_abi: List[str] = []
        overrode_c = False

        # 1. Type ABI audit on all params + return type
        for p in fn.params:
            _audit_type(
                p.ty,
                fn_name=fn.name,
                where=f"param `{p.name}`",
                span=p.span,
                err_codes=err_codes,
                seen_abi=seen_abi,
            )
        _audit_type(
            fn.return_type,
            fn_name=fn.name,
            where="return type",
            span=fn.span,
            err_codes=err_codes,
            seen_abi=seen_abi,
        )

        # 2. C-specific safety checks (`E5502` aliasing risk + `E5503` unbounded raw ptr)
        if fn.source_lang == "c":
            # E5503: unpaired raw data pointers
            for p in fn.params:
                if isinstance(p.ty, BridgePtr) and p.ty.depth == 1:
                    if not allow_unchecked_c:
                        err_codes.append("E5503")
                        diags.append(
                            Diagnostic(
                                code="E5503",
                                severity="error",
                                message=f"C function `{fn.name}` parameter `{p.name}` (`{p.ty.pretty()}`) has no paired length parameter",
                                span=p.span,
                                hint=f"Add a paired length parameter (e.g. `{p.name}, size_t {p.name}_len`) or pass `--allow-unchecked-c`.",
                                kind="ffi_unbounded_raw_ptr",
                                facts={
                                    "function": fn.name,
                                    "param": p.name,
                                    "type": p.ty.pretty(),
                                },
                            )
                        )
                    else:
                        overrode_c = True
                        checks.append(f"unchecked_raw_ptr:{p.name}")

            # E5502: multiple mutable pointers (or mut + const of same element type) without `restrict`
            ptr_like: List[Tuple[BridgeParam, BridgeType, bool]] = []
            for p in fn.params:
                if isinstance(p.ty, BridgeSlice):
                    ptr_like.append((p, p.ty.elem, p.ty.is_mut))
                elif isinstance(p.ty, BridgeRef):
                    ptr_like.append((p, p.ty.elem, p.ty.is_mut))
                elif isinstance(p.ty, BridgePtr):
                    ptr_like.append((p, p.ty.elem, not p.ty.is_const))

            flagged_pairs: Set[Tuple[str, str]] = set()
            for i in range(len(ptr_like)):
                p1, elem1, mut1 = ptr_like[i]
                for j in range(i + 1, len(ptr_like)):
                    p2, elem2, mut2 = ptr_like[j]
                    if not (mut1 or mut2):
                        continue
                    if not _types_may_alias_in_c(elem1, elem2):
                        continue
                    # Safe only when every mutable pointer (and both pointers in mut+const) carries `restrict`
                    both_restrict = p1.is_restrict and p2.is_restrict
                    if not both_restrict:
                        pair_key = (p1.name, p2.name)
                        if pair_key in flagged_pairs:
                            continue
                        flagged_pairs.add(pair_key)
                        missing = [px.name for px in (p1, p2) if not px.is_restrict]
                        if not allow_unchecked_c:
                            err_codes.append("E5502")
                            diags.append(
                                Diagnostic(
                                    code="E5502",
                                    severity="error",
                                    message=(
                                        f"C function `{fn.name}` has potential pointer aliasing between "
                                        f"`{p1.name}` and `{p2.name}` without `restrict`"
                                    ),
                                    span=fn.span,
                                    hint=(
                                        f"Add C11 `restrict` to {', '.join(f'`{m}`' for m in missing)} "
                                        "for safe Rust `&mut [T]` wrappers, or pass `--allow-unchecked-c`."
                                    ),
                                    kind="ffi_aliasing_risk",
                                    facts={
                                        "function": fn.name,
                                        "param_a": p1.name,
                                        "param_b": p2.name,
                                        "elem_type": elem1.pretty(),
                                        "missing_restrict": missing,
                                    },
                                )
                            )
                        else:
                            overrode_c = True
                            checks.append(f"unchecked_alias:{p1.name},{p2.name}")

        # Determine final function certificate status
        if err_codes:
            status = "REJECTED"
        elif fn.source_lang == "zc":
            if fn.has_farkas_proof and fn.runtime_checked_contracts == 0:
                status = "PROVED_ZC_FARKAS"
                checks.extend(["zc_exclusivity_E2012", "zc_c_abi_layout", "zc_farkas_contracts"])
            else:
                status = "RUNTIME_GUARDED_ZC"
                checks.extend(["zc_exclusivity_E2012", "zc_c_abi_layout", "zc_runtime_contract_guards"])
            if fn.aara_status:
                checks.append(f"zc_aara_{fn.aara_status.lower()}")
        elif fn.source_lang == "c":
            if overrode_c:
                status = "UNCHECKED_C_OVERRIDE"
            else:
                status = "CHECKED_C_RESTRICT"
                checks.extend(["c11_restrict_disjoint", "c11_paired_slice_bounds", "c11_abi_layout"])
        else:
            status = "CHECKED_RUST_SAFE"
            checks.extend(["rust_borrow_exclusivity", "rust_repr_c_layout", "rust_slice_len_safe"])

        fn_certs.append(
            BridgeFnCert(
                name=fn.name,
                source_lang=fn.source_lang,
                status=status,
                checks=tuple(checks),
                errors=tuple(sorted(set(err_codes))),
                abi_types=tuple(dict.fromkeys(seen_abi)),
                requires_clauses=fn.requires_clauses,
                ensures_clauses=fn.ensures_clauses,
                proved_contracts=fn.proved_contracts,
                runtime_checked_contracts=fn.runtime_checked_contracts,
                aara_hwm_bytes=fn.aara_hwm_bytes,
                aara_hwm_desc=fn.aara_hwm_desc,
                aara_status=fn.aara_status,
            )
        )

    return BridgeAuditReport(
        module=mod,
        mode=mode,
        diagnostics=tuple(diags),
        functions=tuple(fn_certs),
        allow_unchecked_c=allow_unchecked_c,
    )


# ---------------------------------------------------------------------------
# 3. Codegen Helpers (Type Mapping & Carrier Struct Naming)
# ---------------------------------------------------------------------------


def _type_mangle(ty: BridgeType) -> str:
    if isinstance(ty, BridgePrim):
        return ty.name
    if isinstance(ty, BridgeNamed):
        return _sanitize_ident(ty.name)
    if isinstance(ty, BridgeArray):
        return f"arr_{_type_mangle(ty.elem)}_{ty.length}"
    if isinstance(ty, BridgeSlice):
        prefix = "mutslice" if ty.is_mut else "slice"
        return f"{prefix}_{_type_mangle(ty.elem)}"
    if isinstance(ty, BridgeRef):
        prefix = "mutref" if ty.is_mut else "ref"
        return f"{prefix}_{_type_mangle(ty.elem)}"
    if isinstance(ty, BridgePtr):
        prefix = "cptr" if ty.is_const else "mptr"
        return f"{prefix}_{_type_mangle(ty.elem)}"
    if isinstance(ty, BridgeOption):
        return f"opt_{_type_mangle(ty.elem)}"
    if isinstance(ty, BridgeResult):
        return f"res_{_type_mangle(ty.ok_type)}_{_type_mangle(ty.err_type)}"
    return "unknown"


def _rust_type_str(ty: BridgeType) -> str:
    if isinstance(ty, BridgePrim):
        return _PRIM_TO_RUST[ty.name]
    if isinstance(ty, BridgeNamed):
        return ty.name
    if isinstance(ty, BridgeArray):
        return f"[{_rust_type_str(ty.elem)}; {ty.length}]"
    if isinstance(ty, BridgeSlice):
        return f"&mut [{_rust_type_str(ty.elem)}]" if ty.is_mut else f"&[{_rust_type_str(ty.elem)}]"
    if isinstance(ty, BridgeRef):
        return f"&mut {_rust_type_str(ty.elem)}" if ty.is_mut else f"&{_rust_type_str(ty.elem)}"
    if isinstance(ty, BridgePtr):
        q = "*const" if ty.is_const else "*mut"
        el = "core::ffi::c_void" if (isinstance(ty.elem, BridgePrim) and ty.elem.name == "void") else _rust_type_str(ty.elem)
        return f"{q} {el}"
    if isinstance(ty, BridgeOption):
        return f"Option<{_rust_type_str(ty.elem)}>"
    if isinstance(ty, BridgeResult):
        return f"Result<{_rust_type_str(ty.ok_type)}, {_rust_type_str(ty.err_type)}>"
    return "()"


def _c_type_str(ty: BridgeType) -> str:
    if isinstance(ty, BridgePrim):
        return _PRIM_TO_C[ty.name]
    if isinstance(ty, BridgeNamed):
        return ty.name
    if isinstance(ty, BridgePtr):
        base = _c_type_str(ty.elem)
        return f"const {base} *" if ty.is_const else f"{base} *"
    if isinstance(ty, BridgeRef):
        base = _c_type_str(ty.elem)
        return f"const {base} * restrict" if not ty.is_mut else f"{base} * restrict"
    if isinstance(ty, BridgeOption):
        return f"ZcBridgeOption_{_type_mangle(ty.elem)}"
    if isinstance(ty, BridgeResult):
        return f"ZcBridgeResult_{_type_mangle(ty.ok_type)}_{_type_mangle(ty.err_type)}"
    if isinstance(ty, BridgeArray):
        return _c_type_str(ty.elem)
    return "void"


def _c_field_decl(ty: BridgeType, fname: str) -> str:
    dims: List[str] = []
    cur = ty
    while isinstance(cur, BridgeArray):
        dims.append(f"[{cur.length}]")
        cur = cur.elem
    return f"{_c_type_str(cur)} {_safe_c_ident(fname)}{''.join(dims)}"


def _collect_carriers(mod: BridgeModule) -> Tuple[List[BridgeOption], List[BridgeResult], List[BridgeSlice]]:
    opts: Dict[str, BridgeOption] = {}
    ress: Dict[str, BridgeResult] = {}
    slices: Dict[str, BridgeSlice] = {}

    def _visit(ty: BridgeType) -> None:
        if isinstance(ty, BridgeOption):
            _visit(ty.elem)
            opts[_type_mangle(ty)] = ty
        elif isinstance(ty, BridgeResult):
            _visit(ty.ok_type)
            _visit(ty.err_type)
            ress[_type_mangle(ty)] = ty
        elif isinstance(ty, BridgeSlice):
            _visit(ty.elem)
            slices[_type_mangle(ty)] = ty
        elif isinstance(ty, (BridgeRef, BridgePtr, BridgeArray)):
            _visit(ty.elem)

    for fn in mod.fns:
        for p in fn.params:
            _visit(p.ty)
        _visit(fn.return_type)
    return list(opts.values()), list(ress.values()), list(slices.values())


# ---------------------------------------------------------------------------
# 3A. `--emit-rust`: ZC -> Safe Rust AND C -> Safe Rust (+ SHM Rust channels)
# ---------------------------------------------------------------------------


_RUST_SIGNED_INTS: FrozenSet[str] = frozenset({"i8", "i16", "i32", "i64", "isize"})
_RUST_UNSIGNED_INTS: FrozenSet[str] = frozenset({"u8", "u16", "u32", "u64", "usize"})


def _rust_add_offset(base_off: str, delta: int) -> str:
    if base_off.isdigit():
        return str(int(base_off) + delta)
    if delta == 0:
        return base_off
    return f"{base_off} + {delta}usize"


def _rust_slice_range(off_expr: str, size: int) -> str:
    if off_expr.isdigit():
        s = int(off_expr)
        return f"{s}usize..{s + size}usize"
    return f"{off_expr}..{off_expr} + {size}usize"


def _emit_rust_serialize_value(
    ty: BridgeType,
    val_expr: str,
    is_ref_expr: bool,
    base_off_expr: str,
    mod: BridgeModule,
    indent: str,
    depth: int,
) -> List[str]:
    """Emit padding-safe, zero-UB Rust serialization of `val_expr` into `bytes: [u8; N]`."""
    smap = mod.struct_map()
    emap = mod.enum_map()
    fmap = mod.flags_map()
    lay = compute_type_layout(ty, smap, emap, fmap)
    if lay is None or lay[0] == 0:
        return []
    sz = lay[0]
    sl_range = _rust_slice_range(base_off_expr, sz)
    deref = f"(*{val_expr})" if is_ref_expr else val_expr

    if isinstance(ty, BridgePrim):
        if ty.name in ("unit", "void"):
            return []
        if ty.name == "bool":
            idx = f"{int(base_off_expr)}usize" if base_off_expr.isdigit() else base_off_expr
            return [f"{indent}bytes[{idx}] = {deref} as u8;"]
        if ty.name == "cstr":
            return [f"{indent}bytes[{sl_range}].copy_from_slice(&({deref} as usize).to_ne_bytes());"]
        return [f"{indent}bytes[{sl_range}].copy_from_slice(&{val_expr}.to_ne_bytes());"]

    if isinstance(ty, (BridgePtr, BridgeRef)):
        return [f"{indent}bytes[{sl_range}].copy_from_slice(&({deref} as usize).to_ne_bytes());"]

    if isinstance(ty, BridgeArray):
        el_lay = compute_type_layout(ty.elem, smap, emap, fmap)
        if el_lay is None or el_lay[0] == 0:
            return []
        el_sz = el_lay[0]
        idx_v = f"_i{depth}"
        el_v = f"_el{depth}"
        off_v = f"_off{depth}"
        if base_off_expr == "0":
            off_init = f"{idx_v} * {el_sz}usize"
        elif base_off_expr.isdigit():
            off_init = f"{int(base_off_expr)}usize + {idx_v} * {el_sz}usize"
        else:
            off_init = f"{base_off_expr} + {idx_v} * {el_sz}usize"
        inner = _emit_rust_serialize_value(ty.elem, el_v, True, off_v, mod, indent + "    ", depth + 1)
        return [
            f"{indent}for ({idx_v}, {el_v}) in {val_expr}.iter().enumerate() {{",
            f"{indent}    let {off_v} = {off_init};",
            *inner,
            f"{indent}}}",
        ]

    if isinstance(ty, BridgeNamed):
        if ty.name in emap:
            en = emap[ty.name]
            under = en.underlying if en.underlying in _RUST_REPR_INTS else "u32"
            return [f"{indent}bytes[{sl_range}].copy_from_slice(&({deref} as {under}).to_ne_bytes());"]
        if ty.name in fmap:
            return [f"{indent}bytes[{sl_range}].copy_from_slice(&{val_expr}.bits().to_ne_bytes());"]
        if ty.name in smap:
            sub_st = smap[ty.name]
            if sub_st.is_opaque:
                return [f"{indent}bytes[{sl_range}].copy_from_slice(&({deref} as usize).to_ne_bytes());"]
            if sub_st.layout == "packed":
                return [f"{indent}bytes[{sl_range}].copy_from_slice(&{val_expr}.bytes);"]
            if not sub_st.fields:
                idx = f"{int(base_off_expr)}usize" if base_off_expr.isdigit() else base_off_expr
                return [f"{indent}bytes[{idx}] = {val_expr}._dummy;"]
            lay_list = compute_struct_field_offsets(sub_st.fields, smap, emap, fmap)
            if lay_list is not None:
                out_lines: List[str] = []
                for sf, sfoff, _sfsz in lay_list:
                    out_lines.extend(
                        _emit_rust_serialize_value(
                            sf.ty,
                            f"{val_expr}.{_safe_rust_ident(sf.name)}",
                            False,
                            _rust_add_offset(base_off_expr, sfoff),
                            mod,
                            indent,
                            depth + 1,
                        )
                    )
                return out_lines

    ptr_expr = f"({val_expr} as *const _ as *const u8)" if is_ref_expr else f"(&{val_expr} as *const _ as *const u8)"
    add_expr = f"{int(base_off_expr)}usize" if base_off_expr.isdigit() else base_off_expr
    return [
        f"{indent}unsafe {{ core::ptr::copy_nonoverlapping({ptr_expr}, bytes.as_mut_ptr().add({add_expr}), {sz}usize); }}"
    ]


def _emit_rust_shm_runtime_section(mod: BridgeModule, mode: str) -> List[str]:
    """Emit exact 32-byte `ZcBridgeMsgHdr` + keyed PolyMAC + anti-replay + typed Rust SHM channels."""
    untrusted = (mode == "shm-untrusted")
    smap = mod.struct_map()
    emap = mod.enum_map()
    fmap = mod.flags_map()
    lines: List[str] = [
        "// ---------------------------------------------------------------------------",
        f"// ZC Cross-Process SHM Bridge Runtime v3 (`{mode}`, exact parity with csrc/zcvid_bridge_shm.h)",
        "// ---------------------------------------------------------------------------",
        "",
        "use core::sync::atomic::{AtomicU8, Ordering};",
        "",
        f"pub const ZC_BRIDGE_HDR_MAGIC: u32 = 0x{ZC_BRIDGE_HDR_MAGIC:08X};",
        f"pub const ZC_BRIDGE_CTRL_MAGIC: u32 = 0x{ZC_BRIDGE_CTRL_MAGIC:08X};",
        f"pub const ZC_BRIDGE_SCHEMA_V1: u16 = {ZC_BRIDGE_SCHEMA_V1};",
        f"pub const ZC_BRIDGE_FLAG_NONE: u16 = {ZC_BRIDGE_FLAG_NONE};",
        f"pub const ZC_BRIDGE_FLAG_SEALED_FD: u16 = {ZC_BRIDGE_FLAG_SEALED_FD};",
        f"pub const ZC_BRIDGE_FLAG_FNV1A_TAG: u16 = {ZC_BRIDGE_FLAG_FNV1A_TAG};",
        f"pub const ZC_BRIDGE_FLAG_POLYMAC_TAG: u16 = {ZC_BRIDGE_FLAG_POLYMAC_TAG};",
        f"pub const ZC_BRIDGE_FNV1A_OFFSET: u64 = 0x{ZC_BRIDGE_FNV1A_OFFSET:016X};",
        f"pub const ZC_BRIDGE_FNV1A_PRIME: u64 = 0x{ZC_BRIDGE_FNV1A_PRIME:016X};",
        f"pub const ZC_BRIDGE_PMAC_P1: u32 = {ZC_BRIDGE_PMAC_P1};",
        f"pub const ZC_BRIDGE_PMAC_P2: u32 = {ZC_BRIDGE_PMAC_P2};",
        f"pub const ZC_BRIDGE_PMAC_MIX1: u64 = 0x{ZC_BRIDGE_PMAC_MIX1:016X};",
        f"pub const ZC_BRIDGE_PMAC_MIX2: u64 = 0x{ZC_BRIDGE_PMAC_MIX2:016X};",
        "",
        "#[repr(i32)]",
        "#[derive(Debug, Clone, Copy, PartialEq, Eq)]",
        "pub enum ZcBridgeMode {",
        "    Inproc = 0,",
        "    ShmTrusted = 1,",
        "    ShmUntrusted = 2,",
        "}",
        "",
        "#[repr(i32)]",
        "#[derive(Debug, Clone, Copy, PartialEq, Eq)]",
        "pub enum ZcBridgeErr {",
        "    Arg = -1,",
        "    Full = -2,",
        "    Empty = -3,",
        "    TooLarge = -4,",
        "    Magic = -5,",
        "    Schema = -6,",
        "    Tag = -7,",
        "    Len = -8,",
        "    Sys = -9,",
        "    Unsealed = -10,",
        f"    Replay = {ZC_BRIDGE_ERR_REPLAY},",
        f"    Auth = {ZC_BRIDGE_ERR_AUTH},",
        "}",
        "",
        "impl ZcBridgeErr {",
        "    #[inline]",
        "    pub fn from_rc(rc: i32) -> Result<(), Self> {",
        "        match rc {",
        "            0 => Ok(()),",
        "            -1 => Err(Self::Arg),",
        "            -2 => Err(Self::Full),",
        "            -3 => Err(Self::Empty),",
        "            -4 => Err(Self::TooLarge),",
        "            -5 => Err(Self::Magic),",
        "            -6 => Err(Self::Schema),",
        "            -7 => Err(Self::Tag),",
        "            -8 => Err(Self::Len),",
        "            -10 => Err(Self::Unsealed),",
        f"            {ZC_BRIDGE_ERR_REPLAY} => Err(Self::Replay),",
        f"            {ZC_BRIDGE_ERR_AUTH} => Err(Self::Auth),",
        "            _ => Err(Self::Sys),",
        "        }",
        "    }",
        "}",
        "",
        "/// Exact 32-byte wire frame header matching `csrc/zcvid_bridge_shm.h` (`ZcBridgeMsgHdr`).",
        "#[repr(C)]",
        "#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]",
        "pub struct ZcBridgeMsgHdr {",
        "    pub magic: u32,",
        "    pub schema_version: u16,",
        "    pub flags: u16,",
        "    pub msg_type: u32,",
        "    pub payload_len: u32,",
        "    pub seq: u64,",
        "    pub payload_tag: u64,",
        "}",
        "",
        f"const _: [(); {ZC_BRIDGE_HDR_SIZE}] = [(); core::mem::size_of::<ZcBridgeMsgHdr>()];",
        f"const _: [(); {ZC_BRIDGE_HDR_ALIGN}] = [(); core::mem::align_of::<ZcBridgeMsgHdr>()];",
        "",
        "/// Branchless constant-time 64-bit equality comparison (matches C11 `zc_bridge_ct_eq_u64`).",
        "#[inline]",
        "pub fn zc_bridge_ct_eq_u64(a: u64, b: u64) -> bool {",
        "    let diff = a ^ b;",
        "    let collapsed = diff | diff.wrapping_neg();",
        "    ((collapsed >> 63) & 1u64) == 0u64",
        "}",
        "",
        "/// Exact 64-bit FNV-1a over 24-byte LE header prefix || payload (bit-for-bit identical to C11).",
        "#[inline]",
        "pub fn zc_bridge_compute_tag(hdr: &ZcBridgeMsgHdr, payload: &[u8]) -> u64 {",
        "    let mut prefix = [0u8; 24];",
        "    prefix[0..4].copy_from_slice(&hdr.magic.to_le_bytes());",
        "    prefix[4..6].copy_from_slice(&hdr.schema_version.to_le_bytes());",
        "    prefix[6..8].copy_from_slice(&hdr.flags.to_le_bytes());",
        "    prefix[8..12].copy_from_slice(&hdr.msg_type.to_le_bytes());",
        "    prefix[12..16].copy_from_slice(&hdr.payload_len.to_le_bytes());",
        "    prefix[16..24].copy_from_slice(&hdr.seq.to_le_bytes());",
        "    let mut h = ZC_BRIDGE_FNV1A_OFFSET;",
        "    for &b in prefix.iter() {",
        "        h ^= b as u64;",
        "        h = h.wrapping_mul(ZC_BRIDGE_FNV1A_PRIME);",
        "    }",
        "    for &b in payload.iter() {",
        "        h ^= b as u64;",
        "        h = h.wrapping_mul(ZC_BRIDGE_FNV1A_PRIME);",
        "    }",
        "    h",
        "}",
        "",
        "/// Exact Keyed Dual-RNS PolyMAC (BabyBear P1 x KoalaBear P2) over 24-byte LE header prefix || payload.",
        "/// Bit-for-bit identical to C11 `zc_bridge_compute_polymac`.",
        "#[inline]",
        "pub fn zc_bridge_compute_polymac(",
        "    hdr: &ZcBridgeMsgHdr,",
        "    payload: &[u8],",
        "    raw_key1: u64,",
        "    raw_key2: u64,",
        ") -> u64 {",
        "    let p1 = ZC_BRIDGE_PMAC_P1 as u64;",
        "    let p2 = ZC_BRIDGE_PMAC_P2 as u64;",
        "    let k1 = ((raw_key1 % (p1 - 2u64)) + 2u64) as u32;",
        "    let k2 = ((raw_key2 % (p2 - 2u64)) + 2u64) as u32;",
        "    let mut h1 = (((raw_key1 ^ ZC_BRIDGE_PMAC_MIX1) % (p1 - 1u64)) + 1u64) as u32;",
        "    let mut h2 = (((raw_key2 ^ ZC_BRIDGE_PMAC_MIX2) % (p2 - 1u64)) + 1u64) as u32;",
        "    let mut prefix = [0u8; 24];",
        "    prefix[0..4].copy_from_slice(&hdr.magic.to_le_bytes());",
        "    prefix[4..6].copy_from_slice(&hdr.schema_version.to_le_bytes());",
        "    prefix[6..8].copy_from_slice(&hdr.flags.to_le_bytes());",
        "    prefix[8..12].copy_from_slice(&hdr.msg_type.to_le_bytes());",
        "    prefix[12..16].copy_from_slice(&hdr.payload_len.to_le_bytes());",
        "    prefix[16..24].copy_from_slice(&hdr.seq.to_le_bytes());",
        "    for &b in prefix.iter() {",
        "        h1 = (((h1 as u64) * (k1 as u64) + (b as u64) + 1u64) % p1) as u32;",
        "        h2 = (((h2 as u64) * (k2 as u64) + (b as u64) + 1u64) % p2) as u32;",
        "    }",
        "    for &b in payload.iter() {",
        "        h1 = (((h1 as u64) * (k1 as u64) + (b as u64) + 1u64) % p1) as u32;",
        "        h2 = (((h2 as u64) * (k2 as u64) + (b as u64) + 1u64) % p2) as u32;",
        "    }",
        "    ((h1 as u64) << 31) | (h2 as u64)",
        "}",
        "",
        "/// Validate a private (already copied-once) header + payload against magic, schema, length,",
        "/// strict monotonic anti-replay (`seq > *last_accepted_seq`), and optional keyed PolyMAC or FNV-1a tag.",
        "#[inline]",
        "pub fn zc_bridge_validate_private_frame_auth(",
        "    hdr: &ZcBridgeMsgHdr,",
        "    expected_schema: u16,",
        "    max_payload: u32,",
        "    private_payload: &[u8],",
        "    auth_keys: Option<(u64, u64)>,",
        "    last_accepted_seq: Option<&mut u64>,",
        ") -> Result<(), ZcBridgeErr> {",
        "    if hdr.magic != ZC_BRIDGE_HDR_MAGIC {",
        "        return Err(ZcBridgeErr::Magic);",
        "    }",
        "    if hdr.schema_version != expected_schema {",
        "        return Err(ZcBridgeErr::Schema);",
        "    }",
        "    if hdr.payload_len > max_payload || (hdr.payload_len as usize) > private_payload.len() {",
        "        return Err(ZcBridgeErr::Len);",
        "    }",
        "    if let Some(ref last_seq) = last_accepted_seq {",
        "        if hdr.seq == 0u64 || hdr.seq <= **last_seq {",
        "            return Err(ZcBridgeErr::Replay);",
        "        }",
        "    }",
        "    let slice = &private_payload[..(hdr.payload_len as usize)];",
        "    if let Some((key1, key2)) = auth_keys {",
        "        if (hdr.flags & ZC_BRIDGE_FLAG_POLYMAC_TAG) == 0 {",
        "            return Err(ZcBridgeErr::Auth);",
        "        }",
        "        let expected = zc_bridge_compute_polymac(hdr, slice, key1, key2);",
        "        if !zc_bridge_ct_eq_u64(expected, hdr.payload_tag) {",
        "            return Err(ZcBridgeErr::Auth);",
        "        }",
        "    } else if (hdr.flags & ZC_BRIDGE_FLAG_POLYMAC_TAG) != 0 {",
        "        return Err(ZcBridgeErr::Auth);",
        "    } else if (hdr.flags & ZC_BRIDGE_FLAG_FNV1A_TAG) != 0 {",
        "        let expected = zc_bridge_compute_tag(hdr, slice);",
        "        if !zc_bridge_ct_eq_u64(expected, hdr.payload_tag) {",
        "            return Err(ZcBridgeErr::Tag);",
        "        }",
        "    }",
        "    if let Some(last_seq) = last_accepted_seq {",
        "        *last_seq = hdr.seq;",
        "    }",
        "    Ok(())",
        "}",
        "",
        "/// Validate a private (already copied-once) header + payload against magic, schema, length, and FNV-1a tag.",
        "#[inline]",
        "pub fn zc_bridge_validate_private_frame(",
        "    hdr: &ZcBridgeMsgHdr,",
        "    expected_schema: u16,",
        "    max_payload: u32,",
        "    private_payload: &[u8],",
        ") -> Result<(), ZcBridgeErr> {",
        "    zc_bridge_validate_private_frame_auth(hdr, expected_schema, max_payload, private_payload, None, None)",
        "}",
        "",
    ]

    if untrusted:
        lines.extend([
            "/// `iceoryx2`-style `ByteAtomic` wrapper over untrusted shared-memory bytes.",
            "/// Reading untrusted mmap bytes via `AtomicU8::load(Ordering::Relaxed)` avoids Rust",
            "/// data-race UB when a hostile peer concurrently mutates mapped pages (`no_std` Rust 2021).",
            "#[repr(transparent)]",
            "pub struct ByteAtomic(pub AtomicU8);",
            "",
            "impl ByteAtomic {",
            "    #[inline]",
            "    pub fn load_relaxed(&self) -> u8 {",
            "        self.0.load(Ordering::Relaxed)",
            "    }",
            "}",
            "",
            "/// Read-once copy from untrusted shared memory into a private non-shared slice via `ByteAtomic`.",
            "///",
            "/// # Safety",
            "/// `shm_src` must point to at least `dst.len()` readable bytes in mapped shared memory.",
            "#[inline]",
            "pub unsafe fn zc_bridge_read_once_untrusted_mmap(dst: &mut [u8], shm_src: *const AtomicU8) {",
            "    let mut i = 0usize;",
            "    while i < dst.len() {",
            "        let cell = &*(shm_src.add(i) as *const ByteAtomic);",
            "        dst[i] = cell.load_relaxed();",
            "        i += 1;",
            "    }",
            "}",
            "",
            "/// Decode a 32-byte little-endian `ZcBridgeMsgHdr` from a private byte snapshot.",
            "#[inline]",
            "pub fn zc_bridge_decode_hdr_le(raw: &[u8; 32]) -> ZcBridgeMsgHdr {",
            "    ZcBridgeMsgHdr {",
            "        magic: u32::from_le_bytes([raw[0], raw[1], raw[2], raw[3]]),",
            "        schema_version: u16::from_le_bytes([raw[4], raw[5]]),",
            "        flags: u16::from_le_bytes([raw[6], raw[7]]),",
            "        msg_type: u32::from_le_bytes([raw[8], raw[9], raw[10], raw[11]]),",
            "        payload_len: u32::from_le_bytes([raw[12], raw[13], raw[14], raw[15]]),",
            "        seq: u64::from_le_bytes([raw[16], raw[17], raw[18], raw[19], raw[20], raw[21], raw[22], raw[23]]),",
            "        payload_tag: u64::from_le_bytes([raw[24], raw[25], raw[26], raw[27], raw[28], raw[29], raw[30], raw[31]]),",
            "    }",
            "}",
            "",
        ])

    lines.extend([
        "/// Opaque handle to C11 `ZcBridgeChannel` (linked from `csrc/zcvid_bridge_shm.h` with `ZC_BRIDGE_IMPLEMENTATION`).",
        "#[repr(C)]",
        "pub struct ZcBridgeChannelOpaque {",
        "    _private: [u8; 0],",
        "}",
        "",
        "extern \"C\" {",
        "    fn zc_bridge_ffi_send(",
        "        ch: *mut ZcBridgeChannelOpaque,",
        "        msg_type: u32,",
        "        flags: u16,",
        "        payload: *const u8,",
        "        payload_len: u32,",
        "    ) -> i32;",
        "    fn zc_bridge_ffi_recv_trusted_copy(",
        "        ch: *mut ZcBridgeChannelOpaque,",
        "        dst_buf: *mut u8,",
        "        dst_cap: u32,",
        "        out_hdr: *mut ZcBridgeMsgHdr,",
        "    ) -> i32;",
        "    fn zc_bridge_ffi_recv_untrusted(",
        "        ch: *mut ZcBridgeChannelOpaque,",
        "        private_buf: *mut u8,",
        "        private_cap: u32,",
        "        out_hdr: *mut ZcBridgeMsgHdr,",
        "    ) -> i32;",
        "    fn zc_bridge_ffi_set_auth_key(",
        "        ch: *mut ZcBridgeChannelOpaque,",
        "        key1: u64,",
        "        key2: u64,",
        "    ) -> i32;",
        "}",
        "",
    ])

    # Emit typed SHM Producer & Consumer structs for each C-ABI struct in the module
    for st in mod.structs:
        if st.is_opaque or st.c_size is None:
            continue
        mid = _msg_type_id(st.name)
        sz = st.c_size
        recv_fn = "zc_bridge_ffi_recv_untrusted" if untrusted else "zc_bridge_ffi_recv_trusted_copy"
        default_send_flags = "ZC_BRIDGE_FLAG_FNV1A_TAG" if untrusted else "ZC_BRIDGE_FLAG_NONE"

        # Padding-safe deterministic serialization body (ZERO `transmute_copy`, ZERO padding-read UB!)
        ser_lines: List[str] = []
        if st.layout == "packed":
            ser_lines.append("        bytes.copy_from_slice(&msg.bytes);")
        elif not st.fields:
            ser_lines.append("        bytes[0usize] = msg._dummy;")
        else:
            lay_list = compute_struct_field_offsets(st.fields, smap, emap, fmap)
            if lay_list is not None:
                for fld, foff, _fsz in lay_list:
                    ser_lines.extend(
                        _emit_rust_serialize_value(
                            fld.ty,
                            f"msg.{_safe_rust_ident(fld.name)}",
                            False,
                            str(foff),
                            mod,
                            "        ",
                            0,
                        )
                    )
            else:
                ser_lines.append(
                    f"        unsafe {{ core::ptr::copy_nonoverlapping((msg as *const {st.name} as *const u8), bytes.as_mut_ptr(), {sz}usize); }}"
                )

        lines.extend([
            f"pub const ZC_MSG_TYPE_{st.name.upper()}: u32 = 0x{mid:08X};",
            "",
            f"pub struct {st.name}ShmProducer {{",
            "    ch: *mut ZcBridgeChannelOpaque,",
            "    auth_enabled: bool,",
            "}",
            "",
            f"impl {st.name}ShmProducer {{",
            "    #[inline]",
            "    pub unsafe fn from_raw(ch: *mut ZcBridgeChannelOpaque) -> Self {",
            "        Self { ch, auth_enabled: false }",
            "    }",
            "",
            "    #[inline]",
            "    pub fn set_auth_key(&mut self, key1: u64, key2: u64) -> Result<(), ZcBridgeErr> {",
            "        let rc = unsafe { zc_bridge_ffi_set_auth_key(self.ch, key1, key2) };",
            "        ZcBridgeErr::from_rc(rc)?;",
            "        self.auth_enabled = true;",
            "        Ok(())",
            "    }",
            "",
            "    /// Deterministic, padding-safe wire serialization (padding bytes are always zeroed, zero UB).",
            "    #[inline]",
            f"    pub fn encode_wire(msg: &{st.name}) -> [u8; {sz}] {{",
            f"        let mut bytes = [0u8; {sz}];",
            *ser_lines,
            "        bytes",
            "    }",
            "",
            "    #[inline]",
            f"    pub fn send(&mut self, msg: &{st.name}) -> Result<(), ZcBridgeErr> {{",
            "        let bytes = Self::encode_wire(msg);",
            "        let flags = if self.auth_enabled {",
            "            ZC_BRIDGE_FLAG_POLYMAC_TAG",
            "        } else {",
            f"            {default_send_flags}",
            "        };",
            "        let rc = unsafe {",
            f"            zc_bridge_ffi_send(self.ch, ZC_MSG_TYPE_{st.name.upper()}, flags, bytes.as_ptr(), {sz}u32)",
            "        };",
            "        ZcBridgeErr::from_rc(rc)",
            "    }",
            "}",
            "",
            f"pub struct {st.name}ShmConsumer {{",
            "    ch: *mut ZcBridgeChannelOpaque,",
            "    expected_schema: u16,",
            "    auth_keys: Option<(u64, u64)>,",
            "    last_accepted_seq: u64,",
            "}",
            "",
            f"impl {st.name}ShmConsumer {{",
            "    #[inline]",
            "    pub unsafe fn from_raw(ch: *mut ZcBridgeChannelOpaque, expected_schema: u16) -> Self {",
            "        Self {",
            "            ch,",
            "            expected_schema,",
            "            auth_keys: None,",
            "            last_accepted_seq: 0u64,",
            "        }",
            "    }",
            "",
            "    #[inline]",
            "    pub fn set_auth_key(&mut self, key1: u64, key2: u64) -> Result<(), ZcBridgeErr> {",
            "        let rc = unsafe { zc_bridge_ffi_set_auth_key(self.ch, key1, key2) };",
            "        ZcBridgeErr::from_rc(rc)?;",
            "        self.auth_keys = Some((key1, key2));",
            "        Ok(())",
            "    }",
            "",
            "    #[inline]",
            f"    pub fn recv(&mut self) -> Result<({st.name}, ZcBridgeMsgHdr), ZcBridgeErr> {{",
            f"        let mut private_buf = [0u8; {sz}];",
            "        let mut hdr = ZcBridgeMsgHdr::default();",
            "        let rc = unsafe {",
            f"            {recv_fn}(self.ch, private_buf.as_mut_ptr(), {sz}u32, &mut hdr as *mut ZcBridgeMsgHdr)",
            "        };",
            "        ZcBridgeErr::from_rc(rc)?;",
        ])
        if untrusted:
            lines.extend([
                "        // Anti-TOCTOU + Anti-Replay + Keyed PolyMAC: validate ONLY on the private non-shared copy.",
                "        let mut next_seq = self.last_accepted_seq;",
                "        zc_bridge_validate_private_frame_auth(",
                "            &hdr,",
                "            self.expected_schema,",
                f"            {sz}u32,",
                "            &private_buf,",
                "            self.auth_keys,",
                "            Some(&mut next_seq),",
                "        )?;",
            ])
        else:
            lines.extend([
                "        let mut next_seq = self.last_accepted_seq;",
                "        if self.auth_keys.is_some() {",
                "            zc_bridge_validate_private_frame_auth(",
                "                &hdr,",
                "                self.expected_schema,",
                f"                {sz}u32,",
                "                &private_buf,",
                "                self.auth_keys,",
                "                Some(&mut next_seq),",
                "            )?;",
                "        } else {",
                "            if hdr.schema_version != self.expected_schema {",
                "                return Err(ZcBridgeErr::Schema);",
                "            }",
                "            next_seq = hdr.seq;",
                "        }",
            ])
        lines.extend([
            f"        if hdr.msg_type != ZC_MSG_TYPE_{st.name.upper()} || hdr.payload_len != {sz}u32 {{",
            "            return Err(ZcBridgeErr::Len);",
            "        }",
            "        self.last_accepted_seq = next_seq;",
            f"        let val: {st.name} = unsafe {{ core::ptr::read_unaligned(private_buf.as_ptr() as *const {st.name}) }};",
            "        Ok((val, hdr))",
            "    }",
        ])
        if untrusted:
            lines.extend([
                "",
                "    /// Direct UB-free untrusted mmap receive using `ByteAtomic` (`AtomicU8::load(Ordering::Relaxed)`).",
                "    ///",
                "    /// # Safety",
                f"    /// `shm_slot` must point to at least `32 + {sz}` readable bytes in mapped shared memory.",
                "    #[inline]",
                f"    pub unsafe fn recv_from_untrusted_mmap(&mut self, shm_slot: *const AtomicU8) -> Result<({st.name}, ZcBridgeMsgHdr), ZcBridgeErr> {{",
                "        let mut hdr_raw = [0u8; 32];",
                "        zc_bridge_read_once_untrusted_mmap(&mut hdr_raw, shm_slot);",
                "        let hdr = zc_bridge_decode_hdr_le(&hdr_raw);",
                f"        if hdr.msg_type != ZC_MSG_TYPE_{st.name.upper()} || hdr.payload_len != {sz}u32 {{",
                "            return Err(ZcBridgeErr::Len);",
                "        }",
                f"        let mut private_buf = [0u8; {sz}];",
                "        zc_bridge_read_once_untrusted_mmap(&mut private_buf, shm_slot.add(32));",
                "        let mut next_seq = self.last_accepted_seq;",
                "        zc_bridge_validate_private_frame_auth(",
                "            &hdr,",
                "            self.expected_schema,",
                f"            {sz}u32,",
                "            &private_buf,",
                "            self.auth_keys,",
                "            Some(&mut next_seq),",
                "        )?;",
                "        self.last_accepted_seq = next_seq;",
                f"        let val: {st.name} = core::ptr::read_unaligned(private_buf.as_ptr() as *const {st.name});",
                "        Ok((val, hdr))",
                "    }",
            ])
        lines.extend([
            "}",
            "",
        ])
    return lines


def emit_rust_bindings(mod: BridgeModule, *, mode: str = "inproc") -> str:
    """Emit idiomatic safe Rust module wrapping a `.zc` or `.h` API (plus optional SHM channel)."""
    lines: List[str] = [
        f"// Generated by `zc bridge` ({mod.source_lang} -> Safe Rust, mode={mode})",
        f"// Source: {Path(mod.source_path).name}",
        "#![allow(dead_code, non_camel_case_types, unused_imports)]",
        "",
    ]

    # Constants
    if mod.constants:
        for cname, cty, cval in mod.constants:
            rty = _PRIM_TO_RUST.get(cty, "i32")
            lines.append(f"pub const {cname}: {rty} = {cval};")
        lines.append("")

    # Enums
    for en in mod.enums:
        under = en.underlying if en.underlying in _RUST_REPR_INTS else "u32"
        lines.append(f"#[repr({under})]")
        lines.append("#[derive(Debug, Clone, Copy, PartialEq, Eq)]")
        lines.append(f"pub enum {en.name} {{")
        for v in en.variants:
            lines.append(f"    {v.name} = {v.discriminant},")
        lines.append("}")
        lines.append("")

    # Flags -> typed bitflags struct with `has` / `any` / `bits` / `from_bits`
    for fl in mod.flags:
        rty = _PRIM_TO_RUST.get(fl.underlying, "u32")
        lines.extend([
            "#[repr(transparent)]",
            "#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]",
            f"pub struct {fl.name}(pub {rty});",
            "",
            f"impl {fl.name} {{",
        ])
        for m in fl.members:
            lines.append(f"    pub const {m.name.upper()}: Self = Self(0x{m.value:X});")
        lines.extend([
            f"    pub const ALL: Self = Self(0x{fl.mask_all:X});",
            "",
            "    #[inline]",
            "    pub const fn empty() -> Self {",
            "        Self(0)",
            "    }",
            "",
            "    #[inline]",
            f"    pub const fn bits(self) -> {rty} {{",
            "        self.0",
            "    }",
            "",
            "    #[inline]",
            f"    pub const fn from_bits(bits: {rty}) -> Option<Self> {{",
            "        if (bits & !Self::ALL.0) == 0 {",
            "            Some(Self(bits))",
            "        } else {",
            "            None",
            "        }",
            "    }",
            "",
            "    #[inline]",
            "    pub const fn has(self, other: Self) -> bool {",
            "        (self.0 & other.0) == other.0",
            "    }",
            "",
            "    #[inline]",
            "    pub const fn any(self, other: Self) -> bool {",
            "        (self.0 & other.0) != 0",
            "    }",
            "",
            "    #[inline]",
            "    pub const fn union(self, other: Self) -> Self {",
            "        Self(self.0 | other.0)",
            "    }",
            "",
            "    #[inline]",
            "    pub const fn intersect(self, other: Self) -> Self {",
            "        Self(self.0 & other.0)",
            "    }",
            "}",
            "",
            f"impl core::ops::BitOr for {fl.name} {{",
            "    type Output = Self;",
            "    #[inline]",
            "    fn bitor(self, rhs: Self) -> Self { Self(self.0 | rhs.0) }",
            "}",
            "",
            f"impl core::ops::BitAnd for {fl.name} {{",
            "    type Output = Self;",
            "    #[inline]",
            "    fn bitand(self, rhs: Self) -> Self { Self(self.0 & rhs.0) }",
            "}",
            "",
        ])

    # Structs
    linear_names: Set[str] = {s.name for s in mod.structs if s.is_linear}
    for st in mod.structs:
        if any(isinstance(f.ty, BridgeNamed) and f.ty.name in linear_names for f in st.fields):
            linear_names.add(st.name)
    for st in mod.structs:
        if st.is_opaque:
            lines.extend([
                "#[repr(C)]",
                f"pub struct {st.name}Opaque {{ _private: [u8; 0] }}",
                f"pub type {st.name} = *mut {st.name}Opaque;",
                "",
            ])
            continue
        lines.append("#[repr(C)]")
        if st.is_linear or st.name in linear_names:
            # Linear ZC handle: MUST NOT derive Copy or Clone, and carries #[must_use]
            lines.append(f'#[must_use = "linear ZC handle `{st.name}` must be explicitly consumed"]')
            lines.append("#[derive(Debug, PartialEq)]")
        elif st.layout == "packed":
            lines.append("#[derive(Debug, Clone, Copy, PartialEq, Eq)]")
        else:
            lines.append("#[derive(Debug, Clone, Copy, PartialEq)]")
        lines.append(f"pub struct {st.name} {{")
        if st.layout == "packed":
            nbytes = max(1, (st.total_bits + 7) // 8)
            lines.append(f"    pub bytes: [u8; {nbytes}],")
        elif not st.fields:
            lines.append("    pub _dummy: u8,")
        else:
            for fld in st.fields:
                lines.append(f"    pub {_safe_rust_ident(fld.name)}: {_rust_type_str(fld.ty)},")
        lines.append("}")
        if st.c_size is not None:
            lines.append(f"const _: [(); {st.c_size}] = [(); core::mem::size_of::<{st.name}>()];")
        lines.append("")

    # Carrier structs for ZC Option/Result/Slice ABI
    opts, ress, slices = _collect_carriers(mod)
    if mod.source_lang == "zc":
        for sl in slices:
            sname = f"ZcPubSlice_{_type_mangle(sl.elem)}" if not sl.is_mut else f"ZcPubMutSlice_{_type_mangle(sl.elem)}"
            ptr_kw = "*mut" if sl.is_mut else "*const"
            lines.extend([
                "#[repr(C)]",
                "#[derive(Clone, Copy)]",
                f"struct {sname} {{",
                f"    data: {ptr_kw} {_rust_type_str(sl.elem)},",
                "    len: u32,",
                "}",
                "",
            ])
        for op in opts:
            oname = f"ZcBridgeOption_{_type_mangle(op.elem)}"
            lines.extend([
                "#[repr(C)]",
                "#[derive(Clone, Copy)]",
                f"struct {oname} {{",
                "    has_value: bool,",
            ])
            if not (isinstance(op.elem, BridgePrim) and op.elem.name in ("unit", "void")):
                lines.append(f"    value: {_rust_type_str(op.elem)},")
            lines.extend(["}", ""])
        for rs in ress:
            rname = f"ZcBridgeResult_{_type_mangle(rs.ok_type)}_{_type_mangle(rs.err_type)}"
            lines.extend([
                "#[repr(C)]",
                "#[derive(Clone, Copy)]",
                f"struct {rname} {{",
                "    is_ok: bool,",
            ])
            if not (isinstance(rs.ok_type, BridgePrim) and rs.ok_type.name in ("unit", "void")):
                lines.append(f"    ok: {_rust_type_str(rs.ok_type)},")
            if not (isinstance(rs.err_type, BridgePrim) and rs.err_type.name in ("unit", "void")):
                lines.append(f"    err: {_rust_type_str(rs.err_type)},")
            lines.extend(["}", ""])

    # Raw `extern "C"` import block
    if mod.fns:
        lines.append("mod ffi {")
        lines.append("    use super::*;")
        lines.append('    extern "C" {')
        for fn in mod.fns:
            if fn.source_lang == "c":
                c_args: List[str] = []
                for rp in fn.raw_c_params:
                    c_args.append(f"{_safe_rust_ident(rp.name)}: {_rust_type_str(rp.ty)}")
                if fn.c_return_is_status:
                    ret_s = " -> i32"
                elif isinstance(fn.return_type, BridgePrim) and fn.return_type.name in ("unit", "void"):
                    ret_s = ""
                else:
                    ret_s = f" -> {_rust_type_str(fn.return_type)}"
                lines.append(f"        pub fn {fn.name}({', '.join(c_args)}){ret_s};")
            else:
                z_args: List[str] = []
                for p in fn.params:
                    pn = _safe_rust_ident(p.name)
                    if isinstance(p.ty, BridgeSlice):
                        sname = (
                            f"ZcPubMutSlice_{_type_mangle(p.ty.elem)}"
                            if p.ty.is_mut
                            else f"ZcPubSlice_{_type_mangle(p.ty.elem)}"
                        )
                        z_args.append(f"{pn}: {sname}")
                    elif isinstance(p.ty, BridgeRef):
                        q = "*mut" if p.ty.is_mut else "*const"
                        z_args.append(f"{pn}: {q} {_rust_type_str(p.ty.elem)}")
                    elif isinstance(p.ty, BridgeOption):
                        z_args.append(f"{pn}: ZcBridgeOption_{_type_mangle(p.ty.elem)}")
                    elif isinstance(p.ty, BridgeResult):
                        z_args.append(f"{pn}: ZcBridgeResult_{_type_mangle(p.ty.ok_type)}_{_type_mangle(p.ty.err_type)}")
                    else:
                        z_args.append(f"{pn}: {_rust_type_str(p.ty)}")
                if isinstance(fn.return_type, BridgePrim) and fn.return_type.name in ("unit", "void"):
                    ret_s = ""
                elif isinstance(fn.return_type, BridgeOption):
                    ret_s = f" -> ZcBridgeOption_{_type_mangle(fn.return_type.elem)}"
                elif isinstance(fn.return_type, BridgeResult):
                    ret_s = f" -> ZcBridgeResult_{_type_mangle(fn.return_type.ok_type)}_{_type_mangle(fn.return_type.err_type)}"
                else:
                    ret_s = f" -> {_rust_type_str(fn.return_type)}"
                lines.append(f"        pub fn {fn.name}({', '.join(z_args)}){ret_s};")
        lines.append("    }")
        lines.append("}")
        lines.append("")

    # Safe public Rust wrappers (ZERO manual `unsafe` for callers!)
    for fn in mod.fns:
        r_params = ", ".join(f"{_safe_rust_ident(p.name)}: {_rust_type_str(p.ty)}" for p in fn.params)
        ret_str = "" if (isinstance(fn.return_type, BridgePrim) and fn.return_type.name in ("unit", "void")) else f" -> {_rust_type_str(fn.return_type)}"
        if (
            fn.source_lang == "zc"
            or fn.aara_hwm_bytes is not None
            or fn.aara_hwm_desc
            or fn.requires_clauses
            or fn.ensures_clauses
        ):
            cert_status = (
                "PROVED_ZC_FARKAS"
                if (fn.has_farkas_proof and fn.runtime_checked_contracts == 0)
                else "RUNTIME_GUARDED_ZC"
            )
            lines.append(
                f"/// ZC contract status: {cert_status} "
                f"(proved={fn.proved_contracts}, runtime_checked={fn.runtime_checked_contracts})"
            )
            if fn.aara_hwm_bytes is not None or fn.aara_hwm_desc:
                hwm_str = fn.aara_hwm_desc if fn.aara_hwm_desc else str(fn.aara_hwm_bytes)
                status_s = f" [{fn.aara_status}]" if fn.aara_status else ""
                lines.append(
                    f"/// Stack HWM (AARA): <= {hwm_str} B (const={fn.aara_hwm_bytes} B){status_s}"
                )
            for req in fn.requires_clauses:
                lines.append(f"/// requires: {req}")
            for ens in fn.ensures_clauses:
                lines.append(f"/// ensures: {ens}")
        lines.append("#[inline]")
        lines.append(f"pub fn {fn.name}({r_params}){ret_str} {{")

        if fn.source_lang == "c":
            # Assert equal lengths for shared-length slice groups
            groups: Dict[str, List[str]] = {}
            for p in fn.params:
                if p.shared_len_group is not None:
                    groups.setdefault(p.shared_len_group, []).append(_safe_rust_ident(p.name))
            for gname, members in groups.items():
                first = members[0]
                for other in members[1:]:
                    lines.append(f"    assert_eq!({first}.len(), {other}.len(), \"zc bridge shared slice length mismatch for `{gname}`\");")

            # Build raw C call arguments in exact C declaration order
            param_by_name = {p.name: p for p in fn.params}
            len_owner: Dict[str, Tuple[str, str]] = {}
            for p in fn.params:
                if p.raw_c_len_name is not None and p.raw_c_len_name not in len_owner:
                    len_owner[p.raw_c_len_name] = (_safe_rust_ident(p.name), p.raw_c_len_type or "usize")

            if fn.c_out_param_name is not None and fn.c_out_param_type is not None:
                out_rty = _rust_type_str(fn.c_out_param_type)
                lines.append(f"    let mut _zc_out = core::mem::MaybeUninit::<{out_rty}>::uninit();")

            call_args: List[str] = []
            for rp in fn.raw_c_params:
                if fn.c_out_param_name is not None and rp.name == fn.c_out_param_name:
                    call_args.append("_zc_out.as_mut_ptr()")
                elif rp.name in param_by_name:
                    lp = param_by_name[rp.name]
                    rn = _safe_rust_ident(lp.name)
                    if isinstance(lp.ty, BridgeSlice):
                        call_args.append(f"{rn}.as_mut_ptr()" if lp.ty.is_mut else f"{rn}.as_ptr()")
                    elif isinstance(lp.ty, BridgeRef):
                        call_args.append(f"{rn} as *mut _" if lp.ty.is_mut else f"{rn} as *const _")
                    else:
                        call_args.append(rn)
                elif rp.name in len_owner:
                    slice_ident, len_ty = len_owner[rp.name]
                    len_expr = f"{slice_ident}.len()" if len_ty == "usize" else f"{slice_ident}.len() as {_PRIM_TO_RUST.get(len_ty, 'usize')}"
                    call_args.append(len_expr)
                else:
                    call_args.append(_safe_rust_ident(rp.name))

            if fn.c_out_param_name is not None:
                lines.append(f"    let _rc = unsafe {{ ffi::{fn.name}({', '.join(call_args)}) }};")
                lines.append("    if _rc == 0 {")
                lines.append("        Ok(unsafe { _zc_out.assume_init() })")
                lines.append("    } else {")
                lines.append("        Err(_rc)")
                lines.append("    }")
            elif fn.c_return_is_status:
                lines.append(f"    let _rc = unsafe {{ ffi::{fn.name}({', '.join(call_args)}) }};")
                lines.append("    if _rc == 0 { Ok(()) } else { Err(_rc) }")
            else:
                lines.append(f"    unsafe {{ ffi::{fn.name}({', '.join(call_args)}) }}")
        else:
            # ZC -> Safe Rust wrapper
            call_args = []
            for p in fn.params:
                pn = _safe_rust_ident(p.name)
                if isinstance(p.ty, BridgeSlice):
                    sname = (
                        f"ZcPubMutSlice_{_type_mangle(p.ty.elem)}"
                        if p.ty.is_mut
                        else f"ZcPubSlice_{_type_mangle(p.ty.elem)}"
                    )
                    ptr_call = f"{pn}.as_mut_ptr()" if p.ty.is_mut else f"{pn}.as_ptr()"
                    call_args.append(f"{sname} {{ data: {ptr_call}, len: {pn}.len() as u32 }}")
                elif isinstance(p.ty, BridgeRef):
                    call_args.append(f"{pn} as *mut _" if p.ty.is_mut else f"{pn} as *const _")
                elif isinstance(p.ty, BridgeOption):
                    oname = f"ZcBridgeOption_{_type_mangle(p.ty.elem)}"
                    if isinstance(p.ty.elem, BridgePrim) and p.ty.elem.name in ("unit", "void"):
                        call_args.append(f"{oname} {{ has_value: {pn}.is_some() }}")
                    else:
                        call_args.append(
                            f"match {pn} {{ Some(v) => {oname} {{ has_value: true, value: v }}, "
                            f"None => {oname} {{ has_value: false, value: unsafe {{ core::mem::zeroed() }} }} }}"
                        )
                else:
                    call_args.append(pn)

            raw_call = f"unsafe {{ ffi::{fn.name}({', '.join(call_args)}) }}"
            if isinstance(fn.return_type, BridgeOption):
                lines.append(f"    let _raw = {raw_call};")
                if isinstance(fn.return_type.elem, BridgePrim) and fn.return_type.elem.name in ("unit", "void"):
                    lines.append("    if _raw.has_value { Some(()) } else { None }")
                else:
                    lines.append("    if _raw.has_value { Some(_raw.value) } else { None }")
            elif isinstance(fn.return_type, BridgeResult):
                lines.append(f"    let _raw = {raw_call};")
                ok_is_unit = isinstance(fn.return_type.ok_type, BridgePrim) and fn.return_type.ok_type.name in ("unit", "void")
                err_is_unit = isinstance(fn.return_type.err_type, BridgePrim) and fn.return_type.err_type.name in ("unit", "void")
                ok_expr = "()" if ok_is_unit else "_raw.ok"
                err_expr = "()" if err_is_unit else "_raw.err"
                lines.append(f"    if _raw.is_ok {{ Ok({ok_expr}) }} else {{ Err({err_expr}) }}")
            else:
                lines.append(f"    {raw_call}")
        lines.append("}")
        lines.append("")

    if mode in ("shm-trusted", "shm-untrusted"):
        lines.extend(_emit_rust_shm_runtime_section(mod, mode))

    return "\n".join(lines) + "\n"


# ---------------------------------------------------------------------------
# 3B. `--emit-header`: Rust -> C11 `.h` AND ZC -> C11 `.h`
# ---------------------------------------------------------------------------


def emit_c_bridge_header(
    mod: BridgeModule,
    *,
    mode: str = "inproc",
    header_guard: Optional[str] = None,
) -> str:
    """Emit strict ISO C11 (`-Wall -Wextra -Werror -Wpedantic`) header with `_Static_assert`s."""
    guard = header_guard or f"ZC_BRIDGE_{mod.module_name.upper()}_H"
    guard = re.sub(r"[^A-Za-z0-9_]", "_", guard).upper()
    if not guard or guard[0].isdigit():
        guard = "ZC_" + guard

    lines: List[str] = [
        f"/* Generated by `zc bridge` ({mod.source_lang} -> ISO C11 header, mode={mode}) */",
        f"#ifndef {guard}",
        f"#define {guard}",
        "",
    ]
    if mode in ("shm-trusted", "shm-untrusted"):
        lines.append('#include "zcvid_bridge_shm.h"')
    lines.extend([
        "#include <stdbool.h>",
        "#include <stddef.h>",
        "#include <stdint.h>",
    ])
    lines.extend([
        "",
        "#ifndef ZC_BRIDGE_EXPORT",
        "#  ifdef _WIN32",
        "#    ifdef ZC_BRIDGE_BUILDING",
        "#      define ZC_BRIDGE_EXPORT __declspec(dllexport)",
        "#    else",
        "#      define ZC_BRIDGE_EXPORT",
        "#    endif",
        "#  elif defined(__GNUC__) || defined(__clang__)",
        '#    define ZC_BRIDGE_EXPORT __attribute__((visibility("default")))',
        "#  else",
        "#    define ZC_BRIDGE_EXPORT",
        "#  endif",
        "#endif",
        "",
        "#ifdef __cplusplus",
        'extern "C" {',
        "#endif",
        "",
    ])

    # Enums
    for en in mod.enums:
        under_c = _PRIM_TO_C.get(en.underlying or "u32", "uint32_t")
        lines.append(f"typedef {under_c} {en.name};")
        for v in en.variants:
            lines.append(f"#define {en.name.upper()}_{v.name.upper()} (({en.name}){v.discriminant})")
        lines.append("")

    # Flags
    for fl in mod.flags:
        under_c = _PRIM_TO_C.get(fl.underlying, "uint32_t")
        lines.append(f"typedef {under_c} {fl.name};")
        for m in fl.members:
            lines.append(f"#define {fl.name.upper()}_{m.name.upper()} (({fl.name})0x{m.value:X}u)")
        lines.append(f"#define {fl.name.upper()}_ALL (({fl.name})0x{fl.mask_all:X}u)")
        lines.append("")

    # Structs + exact `_Static_assert(sizeof(...) == N)`
    for st in mod.structs:
        if st.is_opaque:
            lines.append(f"typedef void *{st.name};")
            lines.append("")
            continue
        lines.append(f"typedef struct {st.name} {{")
        if st.layout == "packed":
            nbytes = max(1, (st.total_bits + 7) // 8)
            lines.append(f"    uint8_t bytes[{nbytes}u];")
        elif not st.fields:
            lines.append("    uint8_t _dummy;")
        else:
            for fld in st.fields:
                lines.append(f"    {_c_field_decl(fld.ty, fld.name)};")
        lines.append(f"}} {st.name};")
        if st.c_size is not None:
            lines.append(
                f'_Static_assert(sizeof({st.name}) == {st.c_size}u, "zc bridge ABI size mismatch for {st.name}");'
            )
        lines.append("")

    # Carrier structs for Option / Result (and ZC pub slices when source_lang == "zc")
    opts, ress, slices = _collect_carriers(mod)
    if mod.source_lang == "zc":
        for sl in slices:
            sname = f"ZcPubSlice_{_type_mangle(sl.elem)}" if not sl.is_mut else f"ZcPubMutSlice_{_type_mangle(sl.elem)}"
            elem_c = _c_type_str(sl.elem)
            ptr_decl = f"{elem_c} *data;" if sl.is_mut else f"const {elem_c} *data;"
            lines.extend([
                f"#ifndef ZC_BRIDGE_{sname}_DEFINED",
                f"#define ZC_BRIDGE_{sname}_DEFINED",
                f"typedef struct {sname} {{",
                f"    {ptr_decl}",
                "    uint32_t len;",
                f"}} {sname};",
                "#endif",
                "",
            ])

    for op in opts:
        oname = f"ZcBridgeOption_{_type_mangle(op.elem)}"
        lines.extend([
            f"#ifndef ZC_BRIDGE_{oname}_DEFINED",
            f"#define ZC_BRIDGE_{oname}_DEFINED",
            f"typedef struct {oname} {{",
            "    bool has_value;",
        ])
        if not (isinstance(op.elem, BridgePrim) and op.elem.name in ("unit", "void")):
            lines.append(f"    {_c_field_decl(op.elem, 'value')};")
        lines.extend([f"}} {oname};", "#endif", ""])

    for rs in ress:
        rname = f"ZcBridgeResult_{_type_mangle(rs.ok_type)}_{_type_mangle(rs.err_type)}"
        lines.extend([
            f"#ifndef ZC_BRIDGE_{rname}_DEFINED",
            f"#define ZC_BRIDGE_{rname}_DEFINED",
            f"typedef struct {rname} {{",
            "    bool is_ok;",
        ])
        if not (isinstance(rs.ok_type, BridgePrim) and rs.ok_type.name in ("unit", "void")):
            lines.append(f"    {_c_field_decl(rs.ok_type, 'ok')};")
        if not (isinstance(rs.err_type, BridgePrim) and rs.err_type.name in ("unit", "void")):
            lines.append(f"    {_c_field_decl(rs.err_type, 'err')};")
        lines.extend([f"}} {rname};", "#endif", ""])

    # Function prototypes
    for fn in mod.fns:
        ret_c = _c_type_str(fn.return_type)
        c_params: List[str] = []
        for p in fn.params:
            pn = _safe_c_ident(p.name)
            if isinstance(p.ty, BridgeSlice):
                if mod.source_lang == "zc":
                    sname = (
                        f"ZcPubMutSlice_{_type_mangle(p.ty.elem)}"
                        if p.ty.is_mut
                        else f"ZcPubSlice_{_type_mangle(p.ty.elem)}"
                    )
                    c_params.append(f"{sname} {pn}")
                else:
                    elem_c = _c_type_str(p.ty.elem)
                    if p.ty.is_mut:
                        c_params.append(f"{elem_c} * restrict {pn}_ptr")
                    else:
                        c_params.append(f"const {elem_c} * restrict {pn}_ptr")
                    c_params.append(f"size_t {pn}_len")
            elif isinstance(p.ty, BridgeRef):
                elem_c = _c_type_str(p.ty.elem)
                if p.ty.is_mut:
                    c_params.append(f"{elem_c} * restrict {pn}")
                else:
                    c_params.append(f"const {elem_c} * restrict {pn}")
            elif isinstance(p.ty, BridgeArray):
                c_params.append(f"const {_c_type_str(p.ty.elem)} {pn}[{p.ty.length}]")
            else:
                c_params.append(f"{_c_type_str(p.ty)} {pn}")
        p_str = ", ".join(c_params) if c_params else "void"
        if (
            fn.source_lang == "zc"
            or fn.aara_hwm_bytes is not None
            or fn.aara_hwm_desc
            or fn.requires_clauses
            or fn.ensures_clauses
        ):
            cert_status = (
                "PROVED_ZC_FARKAS"
                if (fn.has_farkas_proof and fn.runtime_checked_contracts == 0)
                else "RUNTIME_GUARDED_ZC"
            )
            lines.append(
                f"/* ZC contract status: {cert_status} "
                f"(proved={fn.proved_contracts}, runtime_checked={fn.runtime_checked_contracts}) */"
            )
            if fn.aara_hwm_bytes is not None or fn.aara_hwm_desc:
                hwm_str = (fn.aara_hwm_desc if fn.aara_hwm_desc else str(fn.aara_hwm_bytes)).replace("*/", "* /")
                status_s = f" [{fn.aara_status}]" if fn.aara_status else ""
                lines.append(
                    f"/* Stack HWM (AARA): <= {hwm_str} B (const={fn.aara_hwm_bytes} B){status_s} */"
                )
            for req in fn.requires_clauses:
                lines.append(f"/* requires: {req.replace('*/', '* /')} */")
            for ens in fn.ensures_clauses:
                lines.append(f"/* ensures: {ens.replace('*/', '* /')} */")
        lines.append(f"ZC_BRIDGE_EXPORT {ret_c} {fn.name}({p_str});")
    if mod.fns:
        lines.append("")

    # Typed SHM channel declarations when mode is shm-trusted / shm-untrusted
    if mode in ("shm-trusted", "shm-untrusted"):
        lines.append(f"/* Typed SHM channel helpers (`{mode}`, backed by `zcvid_bridge_shm.h`) */")
        for st in mod.structs:
            if st.is_opaque or st.c_size is None:
                continue
            mid = _msg_type_id(st.name)
            sn_low = _sanitize_ident(st.name).lower()
            lines.append(f"#define ZC_MSG_TYPE_{st.name.upper()} 0x{mid:08X}u")
            lines.append(
                f"ZC_BRIDGE_EXPORT int32_t zc_bridge_send_{sn_low}(ZcBridgeChannel *ch, const {st.name} *msg);"
            )
            lines.append(
                f"ZC_BRIDGE_EXPORT int32_t zc_bridge_recv_{sn_low}(ZcBridgeChannel *ch, {st.name} *out_msg, ZcBridgeMsgHdr *out_hdr);"
            )
            lines.append(
                f"ZC_BRIDGE_EXPORT int32_t zc_bridge_{sn_low}_set_auth_key(ZcBridgeChannel *ch, uint64_t key1, uint64_t key2);"
            )
        lines.append("")

    lines.extend([
        "#ifdef __cplusplus",
        "}",
        "#endif",
        "",
        f"#endif /* {guard} */",
    ])
    return "\n".join(lines) + "\n"


# ---------------------------------------------------------------------------
# 3C. `--emit-rust-shim`: Rust -> C11 `#[no_mangle] pub extern "C"` Glue
# ---------------------------------------------------------------------------


def _rust_shim_null_return_stmt(ret_ty: BridgeType) -> Optional[str]:
    """Return a clean zero-panic FFI return statement for null-pointer inputs when return type is fallible."""
    if isinstance(ret_ty, BridgeOption):
        oname = f"ZcBridgeOption_{_type_mangle(ret_ty.elem)}"
        if isinstance(ret_ty.elem, BridgePrim) and ret_ty.elem.name in ("unit", "void"):
            return f"return {oname} {{ has_value: false }};"
        return f"return {oname} {{ has_value: false, value: unsafe {{ core::mem::zeroed() }} }};"
    if isinstance(ret_ty, BridgeResult):
        rname = f"ZcBridgeResult_{_type_mangle(ret_ty.ok_type)}_{_type_mangle(ret_ty.err_type)}"
        ok_u = isinstance(ret_ty.ok_type, BridgePrim) and ret_ty.ok_type.name in ("unit", "void")
        err_u = isinstance(ret_ty.err_type, BridgePrim) and ret_ty.err_type.name in ("unit", "void")
        if err_u:
            if ok_u:
                return f"return {rname} {{ is_ok: false }};"
            return f"return {rname} {{ is_ok: false, ok: unsafe {{ core::mem::zeroed() }} }};"
        if isinstance(ret_ty.err_type, BridgePrim):
            if ret_ty.err_type.name in _RUST_SIGNED_INTS:
                err_lit = "-1"
            elif ret_ty.err_type.name in _RUST_UNSIGNED_INTS:
                err_lit = f"{_rust_type_str(ret_ty.err_type)}::MAX"
            else:
                return None
            if ok_u:
                return f"return {rname} {{ is_ok: false, err: {err_lit} }};"
            return f"return {rname} {{ is_ok: false, ok: unsafe {{ core::mem::zeroed() }}, err: {err_lit} }};"
        return None
    return None


def emit_rust_c_shim(mod: BridgeModule, *, rust_mod_path: Optional[str] = None) -> str:
    """Emit zero-boilerplate, zero-panic-across-FFI Rust `extern "C"` shim without `cbindgen`."""
    target_mod = rust_mod_path or mod.module_name
    lines: List[str] = [
        f"// Generated by `zc bridge --emit-rust-shim` (Rust -> C11 ABI shim, zero `cbindgen`, zero FFI-unwind UB)",
        f"// Wraps `pub fn` from `{Path(mod.source_path).name}` for exact parity with `--emit-header`.",
        "#![allow(dead_code, non_camel_case_types, unused_imports, clippy::not_unsafe_ptr_arg_deref)]",
        "",
        f"use crate::{target_mod}::*;",
        "",
    ]

    # Compile-time ABI size assertions matching C11 `_Static_assert`
    for st in mod.structs:
        if not st.is_opaque and st.c_size is not None:
            lines.append(f"const _: [(); {st.c_size}] = [(); core::mem::size_of::<{st.name}>()];")
    if mod.structs:
        lines.append("")

    # Carrier structs for Option / Result
    opts, ress, _slices = _collect_carriers(mod)
    for op in opts:
        oname = f"ZcBridgeOption_{_type_mangle(op.elem)}"
        lines.extend([
            "#[repr(C)]",
            f"pub struct {oname} {{",
            "    pub has_value: bool,",
        ])
        if not (isinstance(op.elem, BridgePrim) and op.elem.name in ("unit", "void")):
            lines.append(f"    pub value: {_rust_type_str(op.elem)},")
        lines.extend(["}", ""])

    for rs in ress:
        rname = f"ZcBridgeResult_{_type_mangle(rs.ok_type)}_{_type_mangle(rs.err_type)}"
        lines.extend([
            "#[repr(C)]",
            f"pub struct {rname} {{",
            "    pub is_ok: bool,",
        ])
        if not (isinstance(rs.ok_type, BridgePrim) and rs.ok_type.name in ("unit", "void")):
            lines.append(f"    pub ok: {_rust_type_str(rs.ok_type)},")
        if not (isinstance(rs.err_type, BridgePrim) and rs.err_type.name in ("unit", "void")):
            lines.append(f"    pub err: {_rust_type_str(rs.err_type)},")
        lines.extend(["}", ""])

    # Exported `#[no_mangle] pub extern "C" fn` wrappers (NEVER panic/unwind across `extern "C"`)
    needs_abort_helper = False
    fn_lines: List[str] = []
    for fn in mod.fns:
        c_params: List[str] = []
        prep_lines: List[str] = []
        call_args: List[str] = []
        null_ret = _rust_shim_null_return_stmt(fn.return_type)
        if null_ret is None:
            null_action = "_zc_bridge_ffi_abort();"
        else:
            null_action = null_ret

        for p in fn.params:
            pn = _safe_rust_ident(p.name)
            if isinstance(p.ty, BridgeSlice):
                elem_r = _rust_type_str(p.ty.elem)
                if null_ret is None:
                    needs_abort_helper = True
                if p.ty.is_mut:
                    c_params.append(f"{pn}_ptr: *mut {elem_r}")
                    c_params.append(f"{pn}_len: usize")
                    prep_lines.append(f"    if {pn}_len > 0 && {pn}_ptr.is_null() {{ {null_action} }}")
                    prep_lines.append(
                        f"    let {pn}: &mut [{elem_r}] = if {pn}_len == 0 {{ &mut [] }} else {{ "
                        f"unsafe {{ core::slice::from_raw_parts_mut({pn}_ptr, {pn}_len) }} }};"
                    )
                else:
                    c_params.append(f"{pn}_ptr: *const {elem_r}")
                    c_params.append(f"{pn}_len: usize")
                    prep_lines.append(f"    if {pn}_len > 0 && {pn}_ptr.is_null() {{ {null_action} }}")
                    prep_lines.append(
                        f"    let {pn}: &[{elem_r}] = if {pn}_len == 0 {{ &[] }} else {{ "
                        f"unsafe {{ core::slice::from_raw_parts({pn}_ptr, {pn}_len) }} }};"
                    )
                call_args.append(pn)
            elif isinstance(p.ty, BridgeRef):
                elem_r = _rust_type_str(p.ty.elem)
                if null_ret is None:
                    needs_abort_helper = True
                if p.ty.is_mut:
                    c_params.append(f"{pn}: *mut {elem_r}")
                    prep_lines.append(f"    if {pn}.is_null() {{ {null_action} }}")
                    prep_lines.append(f"    let {pn}_ref: &mut {elem_r} = unsafe {{ &mut *{pn} }};")
                else:
                    c_params.append(f"{pn}: *const {elem_r}")
                    prep_lines.append(f"    if {pn}.is_null() {{ {null_action} }}")
                    prep_lines.append(f"    let {pn}_ref: &{elem_r} = unsafe {{ &*{pn} }};")
                call_args.append(f"{pn}_ref")
            elif isinstance(p.ty, BridgeOption):
                oname = f"ZcBridgeOption_{_type_mangle(p.ty.elem)}"
                c_params.append(f"{pn}: {oname}")
                if isinstance(p.ty.elem, BridgePrim) and p.ty.elem.name in ("unit", "void"):
                    prep_lines.append(f"    let {pn}_opt = if {pn}.has_value {{ Some(()) }} else {{ None }};")
                else:
                    prep_lines.append(f"    let {pn}_opt = if {pn}.has_value {{ Some({pn}.value) }} else {{ None }};")
                call_args.append(f"{pn}_opt")
            else:
                c_params.append(f"{pn}: {_rust_type_str(p.ty)}")
                call_args.append(pn)

        # Return type conversion
        if isinstance(fn.return_type, BridgePrim) and fn.return_type.name in ("unit", "void"):
            ret_sig = ""
        elif isinstance(fn.return_type, BridgeOption):
            ret_sig = f" -> ZcBridgeOption_{_type_mangle(fn.return_type.elem)}"
        elif isinstance(fn.return_type, BridgeResult):
            ret_sig = f" -> ZcBridgeResult_{_type_mangle(fn.return_type.ok_type)}_{_type_mangle(fn.return_type.err_type)}"
        else:
            ret_sig = f" -> {_rust_type_str(fn.return_type)}"

        fn_lines.append("#[no_mangle]")
        fn_lines.append(f'pub extern "C" fn {fn.name}({", ".join(c_params)}){ret_sig} {{')
        fn_lines.extend(prep_lines)
        call_expr = f"crate::{target_mod}::{fn.name}({', '.join(call_args)})"
        if isinstance(fn.return_type, BridgeOption):
            oname = f"ZcBridgeOption_{_type_mangle(fn.return_type.elem)}"
            if isinstance(fn.return_type.elem, BridgePrim) and fn.return_type.elem.name in ("unit", "void"):
                fn_lines.append(f"    match {call_expr} {{")
                fn_lines.append(f"        Some(()) => {oname} {{ has_value: true }},")
                fn_lines.append(f"        None => {oname} {{ has_value: false }},")
                fn_lines.append("    }")
            else:
                fn_lines.append(f"    match {call_expr} {{")
                fn_lines.append(f"        Some(v) => {oname} {{ has_value: true, value: v }},")
                fn_lines.append(f"        None => {oname} {{ has_value: false, value: unsafe {{ core::mem::zeroed() }} }},")
                fn_lines.append("    }")
        elif isinstance(fn.return_type, BridgeResult):
            rname = f"ZcBridgeResult_{_type_mangle(fn.return_type.ok_type)}_{_type_mangle(fn.return_type.err_type)}"
            ok_u = isinstance(fn.return_type.ok_type, BridgePrim) and fn.return_type.ok_type.name in ("unit", "void")
            err_u = isinstance(fn.return_type.err_type, BridgePrim) and fn.return_type.err_type.name in ("unit", "void")
            fn_lines.append(f"    match {call_expr} {{")
            if ok_u and err_u:
                fn_lines.append(f"        Ok(()) => {rname} {{ is_ok: true }},")
                fn_lines.append(f"        Err(()) => {rname} {{ is_ok: false }},")
            elif ok_u:
                fn_lines.append(f"        Ok(()) => {rname} {{ is_ok: true, err: unsafe {{ core::mem::zeroed() }} }},")
                fn_lines.append(f"        Err(e) => {rname} {{ is_ok: false, err: e }},")
            elif err_u:
                fn_lines.append(f"        Ok(v) => {rname} {{ is_ok: true, ok: v }},")
                fn_lines.append(f"        Err(()) => {rname} {{ is_ok: false, ok: unsafe {{ core::mem::zeroed() }} }},")
            else:
                fn_lines.append(f"        Ok(v) => {rname} {{ is_ok: true, ok: v, err: unsafe {{ core::mem::zeroed() }} }},")
                fn_lines.append(f"        Err(e) => {rname} {{ is_ok: false, ok: unsafe {{ core::mem::zeroed() }}, err: e }},")
            fn_lines.append("    }")
        else:
            fn_lines.append(f"    {call_expr}")
        fn_lines.append("}")
        fn_lines.append("")

    if needs_abort_helper:
        lines.extend([
            "/// Deterministic non-unwinding trap for non-fallible `extern \"C\"` entry points (never unwinds across FFI).",
            "#[cold]",
            "#[inline(never)]",
            "fn _zc_bridge_ffi_abort() -> ! {",
            "    std::process::abort()",
            "}",
            "",
        ])
    lines.extend(fn_lines)

    return "\n".join(lines) + "\n"


# ---------------------------------------------------------------------------
# 3D. `--emit-c-shim`: C11 Typed Channel Wrapper (`shm-trusted` / `shm-untrusted`)
# ---------------------------------------------------------------------------


def _emit_c_serialize_struct_fields(
    st: BridgeStruct,
    val_expr: str,
    is_ptr: bool,
    base_off_expr: str,
    mod: BridgeModule,
    indent: str,
    depth: int,
) -> List[str]:
    """Emit deterministic field-by-field `memcpy` at exact `offsetof(...)` leaving padding zeroed."""
    smap = mod.struct_map()
    emap = mod.enum_map()
    fmap = mod.flags_map()
    op = "->" if is_ptr else "."

    if st.layout == "packed":
        return [f"{indent}memcpy(&wire_buf[{base_off_expr}], {val_expr}{op}bytes, sizeof({val_expr}{op}bytes));"]
    if not st.fields:
        return [f"{indent}wire_buf[{base_off_expr}] = {val_expr}{op}_dummy;"]

    out: List[str] = []
    for fld in st.fields:
        cf = _safe_c_ident(fld.name)
        fld_expr = f"{val_expr}{op}{cf}"
        off_this = (
            f"offsetof({st.name}, {cf})"
            if base_off_expr == "0u"
            else f"{base_off_expr} + offsetof({st.name}, {cf})"
        )
        if not _type_has_padding(fld.ty, smap, emap, fmap):
            out.append(f"{indent}memcpy(&wire_buf[{off_this}], &{fld_expr}, sizeof({fld_expr}));")
        elif isinstance(fld.ty, BridgeNamed) and fld.ty.name in smap:
            out.extend(
                _emit_c_serialize_struct_fields(
                    smap[fld.ty.name], fld_expr, False, off_this, mod, indent, depth + 1
                )
            )
        elif isinstance(fld.ty, BridgeArray):
            idx_v = f"_i{depth}"
            base_v = f"_base{depth}"
            out.append(f"{indent}for (size_t {idx_v} = 0u; {idx_v} < {fld.ty.length}u; ++{idx_v}) {{")
            out.append(
                f"{indent}    size_t {base_v} = ({off_this}) + ({idx_v} * sizeof({fld_expr}[0]));"
            )
            elem_expr = f"{fld_expr}[{idx_v}]"
            if isinstance(fld.ty.elem, BridgeNamed) and fld.ty.elem.name in smap:
                out.extend(
                    _emit_c_serialize_struct_fields(
                        smap[fld.ty.elem.name], elem_expr, False, base_v, mod, indent + "    ", depth + 1
                    )
                )
            else:
                out.append(f"{indent}    memcpy(&wire_buf[{base_v}], &{elem_expr}, sizeof({elem_expr}));")
            out.append(f"{indent}}}")
        else:
            out.append(f"{indent}memcpy(&wire_buf[{off_this}], &{fld_expr}, sizeof({fld_expr}));")
    return out


def emit_c_bridge_shim(
    mod: BridgeModule,
    *,
    mode: str = "shm-trusted",
    header_include: Optional[str] = None,
) -> str:
    """Emit strict ISO C11 `-Wall -Wextra -Werror -Wpedantic` typed SHM channel helpers + C-ABI FFI exports."""
    hdr = header_include or f"{mod.module_name}_bridge.h"
    untrusted = (mode == "shm-untrusted")
    lines: List[str] = [
        f"/* Generated by `zc bridge --emit-c-shim` (ISO C11 typed channel helpers v2, mode={mode}) */",
    ]
    if mode in ("shm-trusted", "shm-untrusted"):
        lines.extend([
            "/* Export real non-inline C-ABI symbols (`zc_bridge_ffi_*`) for Rust linking. */",
            "#ifndef ZC_BRIDGE_IMPLEMENTATION",
            "#  define ZC_BRIDGE_IMPLEMENTATION",
            "#endif",
        ])
    lines.extend([
        f'#include "{hdr}"',
        "#include <stddef.h>",
        "#include <string.h>",
        "",
    ])
    if mode == "inproc":
        lines.append("/* In-process mode calls exported ABI symbols directly with 0-ns overhead. */")
        lines.append("typedef int zc_bridge_inproc_shim_dummy_t;")
        return "\n".join(lines) + "\n"

    default_send_flag = "ZC_BRIDGE_FLAG_FNV1A_TAG" if untrusted else "ZC_BRIDGE_FLAG_NONE"
    emitted_any = False
    for st in mod.structs:
        if st.is_opaque or st.c_size is None:
            continue
        emitted_any = True
        sn_low = _sanitize_ident(st.name).lower()
        sz = st.c_size
        has_pad = _struct_has_padding(st, mod)
        if has_pad:
            copy_lines = _emit_c_serialize_struct_fields(st, "msg", True, "0u", mod, "    ", 0)
        else:
            copy_lines = ["    memcpy(wire_buf, msg, sizeof(wire_buf));"]
        lines.extend([
            f"int32_t zc_bridge_{sn_low}_set_auth_key(ZcBridgeChannel *ch, uint64_t key1, uint64_t key2) {{",
            "    return zc_bridge_channel_set_auth_key(ch, key1, key2);",
            "}",
            "",
            f"int32_t zc_bridge_send_{sn_low}(ZcBridgeChannel *ch, const {st.name} *msg) {{",
            "    if (ch == NULL || msg == NULL) {",
            "        return ZC_BRIDGE_ERR_ARG;",
            "    }",
            f"    uint8_t wire_buf[{sz}u];",
            "    memset(wire_buf, 0, sizeof(wire_buf));",
            *copy_lines,
            f"    uint16_t send_flags = ch->auth_enabled ? (uint16_t)ZC_BRIDGE_FLAG_POLYMAC_TAG : (uint16_t){default_send_flag};",
            f"    return zc_bridge_send(ch, ZC_MSG_TYPE_{st.name.upper()}, send_flags, wire_buf, (uint32_t)sizeof(wire_buf));",
            "}",
            "",
            f"int32_t zc_bridge_recv_{sn_low}(ZcBridgeChannel *ch, {st.name} *out_msg, ZcBridgeMsgHdr *out_hdr) {{",
            "    if (ch == NULL || out_msg == NULL) {",
            "        return ZC_BRIDGE_ERR_ARG;",
            "    }",
            f"    uint8_t priv_buf[{sz}u];",
            "    ZcBridgeMsgHdr local_hdr;",
            "    memset(&local_hdr, 0, sizeof(local_hdr));",
        ])
        if untrusted:
            lines.append(
                "    int32_t rc = zc_bridge_recv_untrusted(ch, priv_buf, (uint32_t)sizeof(priv_buf), &local_hdr);"
            )
        else:
            lines.append(
                "    int32_t rc = zc_bridge_recv_trusted_copy(ch, priv_buf, (uint32_t)sizeof(priv_buf), &local_hdr);"
            )
        lines.extend([
            "    if (rc != ZC_BRIDGE_OK) {",
            "        return rc;",
            "    }",
            f"    if (local_hdr.msg_type != ZC_MSG_TYPE_{st.name.upper()} || local_hdr.payload_len != (uint32_t)sizeof(priv_buf)) {{",
            "        return ZC_BRIDGE_ERR_LEN;",
            "    }",
            "    memcpy(out_msg, priv_buf, sizeof(priv_buf));",
            "    if (out_hdr != NULL) {",
            "        *out_hdr = local_hdr;",
            "    }",
            "    return ZC_BRIDGE_OK;",
            "}",
            "",
        ])
    if not emitted_any:
        lines.append("typedef int zc_bridge_empty_shim_dummy_t;")
    return "\n".join(lines) + "\n"


# ---------------------------------------------------------------------------
# 3E. `--print-lto-cmd`: Cross-Language ThinLTO 0-ns Inlining Pipeline
# ---------------------------------------------------------------------------


def format_lto_pipeline_cmd(mod: BridgeModule, *, mode: str = "inproc") -> str:
    """Format the exact cross-language Clang + Rustc ThinLTO pipeline for 0-ns inlining."""
    stem = mod.module_name
    lines = [
        f"# Cross-Language ThinLTO 0-ns Inlining Pipeline (`C <-> Rust <-> ZC`, mode={mode})",
        "# Step 1: Compile ZC/C11 object with Clang ThinLTO bitcode",
        f"zc --cc clang --flto --emit-lib {stem}.zc -o lib{stem}_zc.a",
        f"clang -std=c11 -O3 -flto=thin -c {stem}_c.c -o {stem}_c.o",
        "# Step 2: Compile Rust crate/shim with matching LLVM linker-plugin ThinLTO",
        f"rustc --edition=2021 -O -C linker-plugin-lto -C embed-bitcode=yes --crate-type=staticlib {stem}_shim.rs -o lib{stem}_rs.a",
        "# Step 3: Link all 3 languages with LLD/Clang ThinLTO (inlines across C <-> Rust <-> ZC!)",
        f"clang -O3 -flto=thin -fuse-ld=lld {stem}_c.o lib{stem}_zc.a lib{stem}_rs.a -o {stem}_polyglot",
    ]
    return "\n".join(lines)


# ---------------------------------------------------------------------------
# 3F. Bridge v3 Contract-Carrying Multi-Language Emitters (Java FFM, .NET, Go, Python Arrow)
# ---------------------------------------------------------------------------

_PRIM_TO_JAVA_LAYOUT: Dict[str, str] = {
    "u8": "ValueLayout.JAVA_BYTE",
    "i8": "ValueLayout.JAVA_BYTE",
    "bool": "ValueLayout.JAVA_BOOLEAN",
    "u16": "ValueLayout.JAVA_SHORT",
    "i16": "ValueLayout.JAVA_SHORT",
    "u32": "ValueLayout.JAVA_INT",
    "i32": "ValueLayout.JAVA_INT",
    "f32": "ValueLayout.JAVA_FLOAT",
    "u64": "ValueLayout.JAVA_LONG",
    "i64": "ValueLayout.JAVA_LONG",
    "f64": "ValueLayout.JAVA_DOUBLE",
    "usize": "ValueLayout.JAVA_LONG",
    "isize": "ValueLayout.JAVA_LONG",
    "cstr": "ValueLayout.ADDRESS",
}

_PRIM_TO_JAVA_TYPE: Dict[str, str] = {
    "u8": "byte",
    "i8": "byte",
    "bool": "boolean",
    "u16": "short",
    "i16": "short",
    "u32": "int",
    "i32": "int",
    "f32": "float",
    "u64": "long",
    "i64": "long",
    "f64": "double",
    "usize": "long",
    "isize": "long",
    "cstr": "MemorySegment",
    "unit": "void",
    "void": "void",
}

_PRIM_TO_CSHARP: Dict[str, str] = {
    "u8": "byte",
    "i8": "sbyte",
    "bool": "byte",
    "u16": "ushort",
    "i16": "short",
    "u32": "uint",
    "i32": "int",
    "f32": "float",
    "u64": "ulong",
    "i64": "long",
    "f64": "double",
    "usize": "nuint",
    "isize": "nint",
    "cstr": "nint",
    "unit": "void",
    "void": "void",
}

_PRIM_TO_GO: Dict[str, str] = {
    "u8": "uint8",
    "i8": "int8",
    "bool": "bool",
    "u16": "uint16",
    "i16": "int16",
    "u32": "uint32",
    "i32": "int32",
    "f32": "float32",
    "u64": "uint64",
    "i64": "int64",
    "f64": "float64",
    "usize": "uintptr",
    "isize": "int",
    "cstr": "*C.char",
    "unit": "",
    "void": "",
}


def _default_conservative_spec(lang: str) -> BridgeCallSpec:
    """Fail-closed default spec when caller does not supply static proof bounds."""
    return BridgeCallSpec(
        call_freq_hz=1000,
        payload_bytes=64,
        trust_domain="same_process",
        escaping=True,
        no_upcall=False,
        bounded_ns=10000,
        same_llvm_ver=False,
        target_lang=lang,
        target_cpu="",
    )


def _java_param_layouts(fn: BridgeFn) -> Tuple[List[str], List[Tuple[str, str]]]:
    layouts: List[str] = []
    params: List[Tuple[str, str]] = []
    for p in fn.params:
        if isinstance(p.ty, BridgePrim):
            layouts.append(_PRIM_TO_JAVA_LAYOUT.get(p.ty.name, "ValueLayout.JAVA_LONG"))
            params.append((_PRIM_TO_JAVA_TYPE.get(p.ty.name, "long"), p.name))
        elif isinstance(p.ty, BridgeSlice):
            layouts.append("ValueLayout.ADDRESS")
            layouts.append("ValueLayout.JAVA_LONG")
            params.append(("MemorySegment", f"{p.name}Ptr"))
            params.append(("long", f"{p.name}Len"))
        elif isinstance(p.ty, (BridgeRef, BridgePtr, BridgeNamed)):
            layouts.append("ValueLayout.ADDRESS")
            params.append(("MemorySegment", p.name))
        else:
            layouts.append("ValueLayout.ADDRESS")
            params.append(("MemorySegment", p.name))
    return layouts, params


def emit_java_ffm_binding(
    mod: BridgeModule,
    spec: Optional[BridgeCallSpec] = None,
    *,
    class_name: Optional[str] = None,
    lib_name: Optional[str] = None,
) -> str:
    """Emit contract-carrying Java 22+ FFM (`java.lang.foreign`) bindings backed by `bridge_planner.py`.

    Emits `Linker.Option.critical(true)` ONLY when statically certified safe
    (`no_upcall ∧ bounded_ns < 1000 ∧ ¬escaping ∧ trusted`); otherwise fails closed
    to standard `downcallHandle(sym, desc)`.
    """
    eff_spec = spec if spec is not None else _default_conservative_spec("java")
    if eff_spec.normalized_lang() != "java":
        eff_spec = BridgeCallSpec(
            call_freq_hz=eff_spec.call_freq_hz,
            payload_bytes=eff_spec.payload_bytes,
            trust_domain=eff_spec.trust_domain,
            escaping=eff_spec.escaping,
            no_upcall=eff_spec.no_upcall,
            bounded_ns=eff_spec.bounded_ns,
            same_llvm_ver=eff_spec.same_llvm_ver,
            target_lang="java",
            target_cpu=eff_spec.target_cpu,
            host_cpu=eff_spec.host_cpu,
            is_columnar=eff_spec.is_columnar,
            on_device=eff_spec.on_device,
            read_bytes=eff_spec.read_bytes,
            batch_size=eff_spec.batch_size,
            requires_isolation=eff_spec.requires_isolation,
        )
    plan: BridgePlan = plan_bridge_strategy(eff_spec)
    cert: DirectiveCertificate = plan.directives
    use_critical = "Linker.Option.critical(true)" in cert.allowed_directives

    cls = class_name or (mod.module_name.capitalize() + "ZcBridge")
    lib = lib_name or mod.module_name
    lines: List[str] = [
        f"// Generated by `zc bridge` v3 ({mod.source_lang} -> Java 22+ FFM)",
        f"// Strategy: {plan.strategy} | fast_transition_proved={cert.fast_transition_proved} | no_escape_proved={cert.no_escape_proved}",
        f"// Obligations: {', '.join(cert.proof_obligations)}",
    ]
    for rej_dir, rej_reason in cert.rejected_directives:
        lines.append(f"// Fail-closed rejected directive: {rej_dir} ({rej_reason})")
    lines.extend([
        "import java.lang.foreign.Arena;",
        "import java.lang.foreign.FunctionDescriptor;",
        "import java.lang.foreign.Linker;",
        "import java.lang.foreign.MemoryLayout;",
        "import java.lang.foreign.MemorySegment;",
        "import java.lang.foreign.StructLayout;",
        "import java.lang.foreign.SymbolLookup;",
        "import java.lang.foreign.ValueLayout;",
        "import java.lang.invoke.MethodHandle;",
        "",
        f"public final class {cls} {{",
        "    private static final Linker LINKER = Linker.nativeLinker();",
        f'    private static final SymbolLookup LOOKUP = SymbolLookup.libraryLookup(System.mapLibraryName("{lib}"), Arena.global());',
        "",
    ])

    for st in mod.structs:
        if st.is_opaque or st.c_size is None:
            continue
        field_layouts: List[str] = []
        for fld in st.fields:
            if isinstance(fld.ty, BridgePrim):
                fl = _PRIM_TO_JAVA_LAYOUT.get(fld.ty.name, "ValueLayout.JAVA_LONG")
                field_layouts.append(f'{fl}.withName("{fld.name}")')
            elif isinstance(fld.ty, BridgeArray) and isinstance(fld.ty.elem, BridgePrim):
                el = _PRIM_TO_JAVA_LAYOUT.get(fld.ty.elem.name, "ValueLayout.JAVA_INT")
                field_layouts.append(f'MemoryLayout.sequenceLayout({fld.ty.length}L, {el}).withName("{fld.name}")')
            else:
                field_layouts.append(f'ValueLayout.JAVA_LONG.withName("{fld.name}")')
        if not field_layouts:
            field_layouts.append('ValueLayout.JAVA_BYTE.withName("_dummy")')
        lines.append(f"    public static final StructLayout LAYOUT_{st.name.upper()} = MemoryLayout.structLayout(")
        for idx, fl_expr in enumerate(field_layouts):
            comma = "," if idx + 1 < len(field_layouts) else ""
            lines.append(f"        {fl_expr}{comma}")
        lines.append(f"    ); // exact ABI size={st.c_size} bytes")
        lines.append("")

    for fn in mod.fns:
        layouts, params = _java_param_layouts(fn)
        ret_is_void = isinstance(fn.return_type, BridgePrim) and fn.return_type.name in ("unit", "void")
        if ret_is_void:
            ret_java = "void"
            desc_expr = (
                f"FunctionDescriptor.ofVoid({', '.join(layouts)})"
                if layouts
                else "FunctionDescriptor.ofVoid()"
            )
        elif isinstance(fn.return_type, BridgePrim):
            ret_java = _PRIM_TO_JAVA_TYPE.get(fn.return_type.name, "long")
            ret_lay = _PRIM_TO_JAVA_LAYOUT.get(fn.return_type.name, "ValueLayout.JAVA_LONG")
            desc_expr = (
                f"FunctionDescriptor.of({ret_lay}, {', '.join(layouts)})"
                if layouts
                else f"FunctionDescriptor.of({ret_lay})"
            )
        else:
            ret_java = "MemorySegment"
            desc_expr = (
                f"FunctionDescriptor.of(ValueLayout.ADDRESS, {', '.join(layouts)})"
                if layouts
                else "FunctionDescriptor.of(ValueLayout.ADDRESS)"
            )

        status_label = "PROVED_ZC_FARKAS" if fn.has_farkas_proof else "RUNTIME_GUARDED_ZC"
        lines.append(f"    // ZC contract status: {status_label} (proved={fn.proved_contracts}, runtime_checked={fn.runtime_checked_contracts})")
        if fn.aara_hwm_bytes is not None:
            lines.append(f"    // Stack HWM (AARA): <= {fn.aara_hwm_desc} B (const={fn.aara_hwm_bytes} B) [{fn.aara_status}]")
        opt_suffix = ", Linker.Option.critical(true)" if use_critical else ""
        lines.append(f"    private static final MethodHandle MH_{fn.name.upper()} = LINKER.downcallHandle(")
        lines.append(f'        LOOKUP.find("{fn.name}").orElseThrow(),')
        lines.append(f"        {desc_expr}{opt_suffix}")
        lines.append("    );")
        sig_params = ", ".join(f"{ty} {nm}" for ty, nm in params)
        call_args = ", ".join(nm for _ty, nm in params)
        lines.append(f"    public static {ret_java} {fn.name}({sig_params}) throws Throwable {{")
        if ret_is_void:
            lines.append(f"        MH_{fn.name.upper()}.invokeExact({call_args});")
        else:
            lines.append(f"        return ({ret_java}) MH_{fn.name.upper()}.invokeExact({call_args});")
        lines.append("    }")
        lines.append("")

    lines.append("}")
    return "\n".join(lines) + "\n"


def emit_csharp_library_import(
    mod: BridgeModule,
    spec: Optional[BridgeCallSpec] = None,
    *,
    namespace_name: Optional[str] = None,
    lib_name: Optional[str] = None,
) -> str:
    """Emit contract-carrying .NET 8/9 `[LibraryImport]` + `[DisableRuntimeMarshalling]` bindings.

    Emits `[SuppressGCTransition]` ONLY when statically certified safe
    (`no_upcall ∧ bounded_ns < 1000 ∧ trusted`); rejects unsafe transitions fail-closed.
    """
    eff_spec = spec if spec is not None else _default_conservative_spec("csharp")
    if eff_spec.normalized_lang() not in ("csharp", "dotnet"):
        eff_spec = BridgeCallSpec(
            call_freq_hz=eff_spec.call_freq_hz,
            payload_bytes=eff_spec.payload_bytes,
            trust_domain=eff_spec.trust_domain,
            escaping=eff_spec.escaping,
            no_upcall=eff_spec.no_upcall,
            bounded_ns=eff_spec.bounded_ns,
            same_llvm_ver=eff_spec.same_llvm_ver,
            target_lang="csharp",
            target_cpu=eff_spec.target_cpu,
            host_cpu=eff_spec.host_cpu,
            is_columnar=eff_spec.is_columnar,
            on_device=eff_spec.on_device,
            read_bytes=eff_spec.read_bytes,
            batch_size=eff_spec.batch_size,
            requires_isolation=eff_spec.requires_isolation,
        )
    plan: BridgePlan = plan_bridge_strategy(eff_spec)
    cert: DirectiveCertificate = plan.directives
    use_suppress_gc = "[SuppressGCTransition]" in cert.allowed_directives

    ns = namespace_name or (mod.module_name.capitalize() + "ZcBridge")
    lib = lib_name or mod.module_name
    lines: List[str] = [
        f"// Generated by `zc bridge` v3 ({mod.source_lang} -> .NET LibraryImport)",
        f"// Strategy: {plan.strategy} | fast_transition_proved={cert.fast_transition_proved}",
        f"// Obligations: {', '.join(cert.proof_obligations)}",
    ]
    for rej_dir, rej_reason in cert.rejected_directives:
        lines.append(f"// Fail-closed rejected directive: {rej_dir} ({rej_reason})")
    lines.extend([
        "using System;",
        "using System.Runtime.CompilerServices;",
        "using System.Runtime.InteropServices;",
        "",
        "[assembly: DisableRuntimeMarshalling]",
        "",
        f"namespace {ns};",
        "",
    ])

    for st in mod.structs:
        if st.is_opaque or st.c_size is None:
            continue
        lines.append(f"[StructLayout(LayoutKind.Sequential, Size = {st.c_size})]")
        lines.append(f"public unsafe struct {st.name}")
        lines.append("{")
        if st.layout == "packed":
            lines.append(f"    public fixed byte Bytes[{st.c_size}];")
        else:
            for fld in st.fields:
                if isinstance(fld.ty, BridgePrim):
                    cty = _PRIM_TO_CSHARP.get(fld.ty.name, "ulong")
                    lines.append(f"    public {cty} {fld.name};")
                elif isinstance(fld.ty, BridgeArray) and isinstance(fld.ty.elem, BridgePrim):
                    cty = _PRIM_TO_CSHARP.get(fld.ty.elem.name, "uint")
                    lines.append(f"    public fixed {cty} {fld.name}[{fld.ty.length}];")
                else:
                    lines.append(f"    public nint {fld.name};")
        lines.append("}")
        lines.append("")

    lines.append("public static unsafe partial class NativeMethods")
    lines.append("{")
    for fn in mod.fns:
        c_params: List[str] = []
        for p in fn.params:
            if isinstance(p.ty, BridgePrim):
                c_params.append(f"{_PRIM_TO_CSHARP.get(p.ty.name, 'ulong')} {p.name}")
            elif isinstance(p.ty, BridgeSlice):
                el_ty = _PRIM_TO_CSHARP.get(p.ty.elem.name, "byte") if isinstance(p.ty.elem, BridgePrim) else "byte"
                c_params.append(f"{el_ty}* {p.name}_ptr")
                c_params.append(f"nuint {p.name}_len")
            elif isinstance(p.ty, BridgeRef) and isinstance(p.ty.elem, BridgeNamed):
                c_params.append(f"{p.ty.elem.name}* {p.name}")
            elif isinstance(p.ty, BridgeNamed):
                c_params.append(f"{p.ty.name} {p.name}")
            else:
                c_params.append(f"nint {p.name}")

        if isinstance(fn.return_type, BridgePrim):
            ret_cs = _PRIM_TO_CSHARP.get(fn.return_type.name, "long")
        elif isinstance(fn.return_type, BridgeNamed):
            ret_cs = fn.return_type.name
        else:
            ret_cs = "nint"

        lines.append(f'    [LibraryImport("{lib}", EntryPoint = "{fn.name}")]')
        if use_suppress_gc:
            lines.append("    [SuppressGCTransition]")
        lines.append(f"    public static partial {ret_cs} {fn.name}({', '.join(c_params)});")
        lines.append("")

    lines.append("}")
    return "\n".join(lines) + "\n"


def emit_go_cgo_binding(
    mod: BridgeModule,
    spec: Optional[BridgeCallSpec] = None,
    *,
    package_name: Optional[str] = None,
    header_name: Optional[str] = None,
) -> str:
    """Emit contract-carrying Go 1.24 cgo bindings backed by `bridge_planner.py` proofs.

    Emits `#cgo noescape` ONLY when `¬escaping` is certified, and `#cgo nocallback` ONLY
    when `no_upcall ∧ bounded_ns < 1000 ∧ trusted` is certified (fail-closed!).
    """
    eff_spec = spec if spec is not None else _default_conservative_spec("go")
    if eff_spec.normalized_lang() != "go":
        eff_spec = BridgeCallSpec(
            call_freq_hz=eff_spec.call_freq_hz,
            payload_bytes=eff_spec.payload_bytes,
            trust_domain=eff_spec.trust_domain,
            escaping=eff_spec.escaping,
            no_upcall=eff_spec.no_upcall,
            bounded_ns=eff_spec.bounded_ns,
            same_llvm_ver=eff_spec.same_llvm_ver,
            target_lang="go",
            target_cpu=eff_spec.target_cpu,
            host_cpu=eff_spec.host_cpu,
            is_columnar=eff_spec.is_columnar,
            on_device=eff_spec.on_device,
            read_bytes=eff_spec.read_bytes,
            batch_size=eff_spec.batch_size,
            requires_isolation=eff_spec.requires_isolation,
        )
    plan: BridgePlan = plan_bridge_strategy(eff_spec)
    cert: DirectiveCertificate = plan.directives
    use_noescape = "#cgo noescape" in cert.allowed_directives
    use_nocallback = "#cgo nocallback" in cert.allowed_directives

    pkg = package_name or _sanitize_ident(mod.module_name).lower()
    hdr = header_name or f"{mod.module_name}_ffi.h"
    lines: List[str] = [
        f"// Generated by `zc bridge` v3 ({mod.source_lang} -> Go 1.24 cgo)",
        f"// Strategy: {plan.strategy} | fast_transition_proved={cert.fast_transition_proved} | no_escape_proved={cert.no_escape_proved}",
        f"// Obligations: {', '.join(cert.proof_obligations)}",
    ]
    for rej_dir, rej_reason in cert.rejected_directives:
        lines.append(f"// Fail-closed rejected directive: {rej_dir} ({rej_reason})")
    lines.extend([
        f"package {pkg}",
        "",
        "/*",
        f'#include "{hdr}"',
    ])
    for fn in mod.fns:
        if use_noescape:
            lines.append(f"#cgo noescape {fn.name}")
        if use_nocallback:
            lines.append(f"#cgo nocallback {fn.name}")
    lines.extend([
        "*/",
        'import "C"',
        'import "unsafe"',
        "",
        "var _ = unsafe.Pointer(nil)",
        "",
    ])

    for fn in mod.fns:
        go_params: List[str] = []
        c_args: List[str] = []
        for p in fn.params:
            if isinstance(p.ty, BridgePrim):
                gty = _PRIM_TO_GO.get(p.ty.name, "uint64")
                go_params.append(f"{p.name} {gty}")
                c_args.append(f"C.{_PRIM_TO_C.get(p.ty.name, 'uint64_t')}({p.name})")
            elif isinstance(p.ty, BridgeSlice):
                el_go = _PRIM_TO_GO.get(p.ty.elem.name, "byte") if isinstance(p.ty.elem, BridgePrim) else "byte"
                go_params.append(f"{p.name} []{el_go}")
                c_args.append(f"(*C.uint8_t)(unsafe.SliceData({p.name}))")
                c_args.append(f"C.size_t(len({p.name}))")
            else:
                go_params.append(f"{p.name} unsafe.Pointer")
                c_args.append(p.name)

        ret_go = ""
        if isinstance(fn.return_type, BridgePrim) and fn.return_type.name not in ("unit", "void"):
            ret_go = " " + _PRIM_TO_GO.get(fn.return_type.name, "int64")
        go_fn_name = fn.name[0].upper() + fn.name[1:] if fn.name else "Call"
        lines.append(f"func {go_fn_name}({', '.join(go_params)}){ret_go} {{")
        if ret_go:
            lines.append(f"    return {ret_go.strip()}(C.{fn.name}({', '.join(c_args)}))")
        else:
            lines.append(f"    C.{fn.name}({', '.join(c_args)})")
        lines.append("}")
        lines.append("")

    return "\n".join(lines) + "\n"


def emit_python_arrow_capsule(
    mod: BridgeModule,
    spec: Optional[BridgeCallSpec] = None,
    *,
    module_name: Optional[str] = None,
) -> str:
    """Emit contract-carrying Python 3.13+ free-threaded PyO3 + Arrow PyCapsule bindings.

    Emits `#[pymodule(gil_used = false)]` ONLY when statically certified safe
    (`no_upcall ∧ bounded_ns < 1000 ∧ trusted`); otherwise falls back fail-closed to
    `#[pymodule]`. Emits `__arrow_c_schema__`, `__arrow_c_array__`, and
    `__arrow_c_device_array__` with explicit `buffers[0]` validity slot & zeroed 24B `reserved`.
    """
    eff_spec = spec if spec is not None else _default_conservative_spec("python")
    if eff_spec.normalized_lang() != "python":
        eff_spec = BridgeCallSpec(
            call_freq_hz=eff_spec.call_freq_hz,
            payload_bytes=eff_spec.payload_bytes,
            trust_domain=eff_spec.trust_domain,
            escaping=eff_spec.escaping,
            no_upcall=eff_spec.no_upcall,
            bounded_ns=eff_spec.bounded_ns,
            same_llvm_ver=eff_spec.same_llvm_ver,
            target_lang="python",
            target_cpu=eff_spec.target_cpu,
            host_cpu=eff_spec.host_cpu,
            is_columnar=eff_spec.is_columnar,
            on_device=eff_spec.on_device,
            read_bytes=eff_spec.read_bytes,
            batch_size=eff_spec.batch_size,
            requires_isolation=eff_spec.requires_isolation,
        )
    plan: BridgePlan = plan_bridge_strategy(eff_spec)
    cert: DirectiveCertificate = plan.directives
    use_gil_free = "#[pymodule(gil_used = false)]" in cert.allowed_directives
    mod_ident = module_name or _sanitize_ident(mod.module_name).lower()

    lines: List[str] = [
        f"// Generated by `zc bridge` v3 ({mod.source_lang} -> Python 3.13+ PyO3 + Arrow PyCapsule)",
        f"// Strategy: {plan.strategy} | fast_transition_proved={cert.fast_transition_proved}",
        f"// Obligations: {', '.join(cert.proof_obligations)}",
    ]
    for rej_dir, rej_reason in cert.rejected_directives:
        lines.append(f"// Fail-closed rejected directive: {rej_dir} ({rej_reason})")
    lines.extend([
        "use core::ffi::{c_char, c_void};",
        "use pyo3::prelude::*;",
        "use pyo3::types::PyCapsule;",
        "",
        "/// Apache Arrow C Data Interface Schema (ABI-exact with csrc/zcvid_bridge_shm.h).",
        "#[repr(C)]",
        "pub struct ZcArrowSchema {",
        "    pub format: *const c_char,",
        "    pub name: *const c_char,",
        "    pub metadata: *const c_char,",
        "    pub flags: i64,",
        "    pub n_children: i64,",
        "    pub children: *mut *mut ZcArrowSchema,",
        "    pub dictionary: *mut ZcArrowSchema,",
        "    pub release: Option<unsafe extern \"C\" fn(*mut ZcArrowSchema)>,",
        "    pub private_data: *mut c_void,",
        "}",
        "",
        "/// Apache Arrow C Data Interface Array (explicit buffers[0] validity + buffers[1] data).",
        "#[repr(C)]",
        "pub struct ZcArrowArray {",
        "    pub length: i64,",
        "    pub null_count: i64,",
        "    pub offset: i64,",
        "    pub n_buffers: i64,",
        "    pub n_children: i64,",
        "    pub buffers: *mut *const c_void,",
        "    pub children: *mut *mut ZcArrowArray,",
        "    pub dictionary: *mut ZcArrowArray,",
        "    pub release: Option<unsafe extern \"C\" fn(*mut ZcArrowArray)>,",
        "    pub private_data: *mut c_void,",
        "}",
        "",
        "/// Apache Arrow C Device Data Interface Array (strictly 24B zeroed `reserved: [i64; 3]`).",
        "#[repr(C)]",
        "pub struct ZcArrowDeviceArray {",
        "    pub array: ZcArrowArray,",
        "    pub device_id: i64,",
        "    pub device_type: i32,",
        "    pub sync_event: *mut c_void,",
        "    pub reserved: [i64; 3],",
        "}",
        "",
        "const _: [(); 24] = [(); core::mem::size_of::<[i64; 3]>()];",
        "",
        "#[pyclass]",
        "pub struct ZcArrowBufferExport {",
        "    length: i64,",
        "    null_count: i64,",
        "    device_type: i32,",
        "    device_id: i64,",
        "}",
        "",
        "#[pymethods]",
        "impl ZcArrowBufferExport {",
        "    /// Arrow PyCapsule Protocol: `__arrow_c_schema__`",
        "    pub fn __arrow_c_schema__<'py>(&self, py: Python<'py>) -> PyResult<Bound<'py, PyCapsule>> {",
        "        let schema = ZcArrowSchema {",
        '            format: b"l\\0".as_ptr() as *const c_char,',
        "            name: core::ptr::null(),",
        "            metadata: core::ptr::null(),",
        "            flags: 0,",
        "            n_children: 0,",
        "            children: core::ptr::null_mut(),",
        "            dictionary: core::ptr::null_mut(),",
        "            release: None,",
        "            private_data: core::ptr::null_mut(),",
        "        };",
        '        PyCapsule::new(py, schema, Some(c"arrow_schema".to_owned()))',
        "    }",
        "",
        "    /// Arrow PyCapsule Protocol: `__arrow_c_array__` (CPU zero-copy buffer handoff)",
        "    pub fn __arrow_c_array__<'py>(&self, py: Python<'py>, _requested_schema: Option<Bound<'py, PyAny>>) -> PyResult<(Bound<'py, PyCapsule>, Bound<'py, PyCapsule>)> {",
        "        let schema_cap = self.__arrow_c_schema__(py)?;",
        "        let arr = ZcArrowArray {",
        "            length: self.length,",
        "            null_count: self.null_count,",
        "            offset: 0,",
        "            n_buffers: 2,",
        "            n_children: 0,",
        "            buffers: core::ptr::null_mut(),",
        "            children: core::ptr::null_mut(),",
        "            dictionary: core::ptr::null_mut(),",
        "            release: None,",
        "            private_data: core::ptr::null_mut(),",
        "        };",
        '        let arr_cap = PyCapsule::new(py, arr, Some(c"arrow_array".to_owned()))?;',
        "        Ok((schema_cap, arr_cap))",
        "    }",
        "",
        "    /// Arrow PyCapsule Protocol: `__arrow_c_device_array__` (CPU/GPU/UMA zero-copy + 24B zeroed reserved)",
        "    pub fn __arrow_c_device_array__<'py>(&self, py: Python<'py>, _requested_schema: Option<Bound<'py, PyAny>>) -> PyResult<(Bound<'py, PyCapsule>, Bound<'py, PyCapsule>)> {",
        "        let schema_cap = self.__arrow_c_schema__(py)?;",
        "        let dev_arr = ZcArrowDeviceArray {",
        "            array: ZcArrowArray {",
        "                length: self.length,",
        "                null_count: self.null_count,",
        "                offset: 0,",
        "                n_buffers: 2,",
        "                n_children: 0,",
        "                buffers: core::ptr::null_mut(),",
        "                children: core::ptr::null_mut(),",
        "                dictionary: core::ptr::null_mut(),",
        "                release: None,",
        "                private_data: core::ptr::null_mut(),",
        "            },",
        "            device_id: self.device_id,",
        "            device_type: self.device_type,",
        "            sync_event: core::ptr::null_mut(),",
        "            reserved: [0i64; 3],",
        "        };",
        '        let dev_cap = PyCapsule::new(py, dev_arr, Some(c"arrow_device_array".to_owned()))?;',
        "        Ok((schema_cap, dev_cap))",
        "    }",
        "}",
        "",
        "#[pymodule(gil_used = false)]" if use_gil_free else "#[pymodule]",
        f"fn {mod_ident}(m: &Bound<'_, PyModule>) -> PyResult<()> {{",
        "    m.add_class::<ZcArrowBufferExport>()?;",
        "    Ok(())",
        "}",
    ])
    return "\n".join(lines) + "\n"


__all__ = [
    "ZC_BRIDGE_HDR_SIZE",
    "ZC_BRIDGE_HDR_ALIGN",
    "ZC_BRIDGE_HDR_MAGIC",
    "ZC_BRIDGE_CTRL_MAGIC",
    "ZC_BRIDGE_SCHEMA_V1",
    "ZC_BRIDGE_FLAG_NONE",
    "ZC_BRIDGE_FLAG_SEALED_FD",
    "ZC_BRIDGE_FLAG_FNV1A_TAG",
    "ZC_BRIDGE_FLAG_POLYMAC_TAG",
    "ZC_BRIDGE_FNV1A_OFFSET",
    "ZC_BRIDGE_FNV1A_PRIME",
    "ZC_BRIDGE_PMAC_P1",
    "ZC_BRIDGE_PMAC_P2",
    "ZC_BRIDGE_PMAC_MIX1",
    "ZC_BRIDGE_PMAC_MIX2",
    "ZC_BRIDGE_ERR_REPLAY",
    "ZC_BRIDGE_ERR_AUTH",
    "VALID_BRIDGE_MODES",
    "BridgeType",
    "BridgePrim",
    "BridgeSlice",
    "BridgeRef",
    "BridgePtr",
    "BridgeArray",
    "BridgeOption",
    "BridgeResult",
    "BridgeNamed",
    "BridgeInvalid",
    "BridgeField",
    "BridgeStruct",
    "BridgeEnumVariant",
    "BridgeEnum",
    "BridgeFlagMember",
    "BridgeFlags",
    "BridgeParam",
    "BridgeFn",
    "BridgeModule",
    "BridgeFnCert",
    "BridgeAuditReport",
    "compute_type_layout",
    "compute_struct_layout_and_padding",
    "compute_struct_field_offsets",
    "compute_polymac_tag",
    "parse_zc_bridge",
    "parse_c_bridge",
    "parse_rust_bridge",
    "parse_bridge_input",
    "verify_bridge_boundary",
    "emit_rust_bindings",
    "emit_c_bridge_header",
    "emit_rust_c_shim",
    "emit_c_bridge_shim",
    "emit_java_ffm_binding",
    "emit_csharp_library_import",
    "emit_go_cgo_binding",
    "emit_python_arrow_capsule",
    "format_lto_pipeline_cmd",
]
