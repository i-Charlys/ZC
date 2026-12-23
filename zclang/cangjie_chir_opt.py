"""cangjie_chir_opt.py — CHIR-inspired High-Level Optimizer & `.zcm` Cache (stdlib only).

Harvests Huawei Cangjie's 3 highest-ROI compiler ideas (excluding its GC) for ZC:
  1. Zero-copy binary module interface cache (`.zcm`, inspired by FlatBuffers `.cjo`),
     byte-compatible with `csrc/zc_module_cjo.h` (magic, version, SHA-256 fingerprint,
     capsule digest, symbols, `#[repr(C)]` layouts, escape summaries, strtab, IEEE CRC-32).
  2. CHIR-style devirtualization: folds closed-world / single-impl / final indirect
     vtable or fn-ptr dispatch calls into direct calls.
  3. Zero-GC escape analysis & allocation tiering:
       - `NO_ESCAPE` (0)     -> stack / scalar replacement (SROA)
       - `ARG_ESCAPE` (1)    -> caller linear AARA arena
       - `GLOBAL_ESCAPE` (2) -> lock-free generational slab
     Paired with an SHA-256-keyed incremental `.zcm` cache that skips re-analysis
     when source + dependency fingerprints match.

Pure Python stdlib only: zero numpy, zero floating-point decisions.
"""

from __future__ import annotations

from dataclasses import dataclass, field
import hashlib
import os
import struct
from typing import Dict, List, Optional, Sequence, Tuple
import zlib

# Binary format constants — must match csrc/zc_module_cjo.h exactly.
ZCM_MAGIC = 0x004D435A  # b"ZCM\x00" LE
ZCM_VERSION = 1
ZCM_HEADER_SIZE = 128
ZCM_SYMBOL_SIZE = 24
ZCM_LAYOUT_SIZE = 24
ZCM_ESCAPE_SIZE = 16
ZCM_CRC_OFFSET = 124
ZCM_SECTION_ALIGN = 8

# Module flags
ZCM_FLAG_CLOSED_WORLD = 1 << 0
ZCM_FLAG_HAS_CAPSULE = 1 << 1

# Symbol kinds
ZCM_SYM_FN = 1
ZCM_SYM_STRUCT = 2
ZCM_SYM_CONST = 3
ZCM_SYM_TRAIT_IMPL = 4

# Symbol flags
ZCM_SYM_FLAG_EXPORTED = 1 << 0
ZCM_SYM_FLAG_FINAL = 1 << 1
ZCM_SYM_FLAG_PURE = 1 << 2
ZCM_SYM_FLAG_INLINE_HINT = 1 << 3
ZCM_SYM_FLAG_SINGLE_IMPL = 1 << 4

# Layout repr flags
ZCM_LAYOUT_REPR_C = 1 << 0
ZCM_LAYOUT_PACKED = 1 << 1
ZCM_LAYOUT_TRIVIAL_COPY = 1 << 2
ZCM_LAYOUT_NO_RAW_PTR = 1 << 3

# Escape tiers (Zero-GC)
ZCM_ESC_NO_ESCAPE = 0      # Stack / SROA
ZCM_ESC_ARG_ESCAPE = 1     # Caller linear AARA arena
ZCM_ESC_GLOBAL_ESCAPE = 2  # Lock-free generational slab

ZCM_ESC_FLAG_SROA_OK = 1 << 0
ZCM_ESC_FLAG_ZERO_LEAK = 1 << 1

_HEADER_STRUCT = struct.Struct("<IHHII32s32sIIIIIIIIIIII")
_SYMBOL_STRUCT = struct.Struct("<IIIIII")
_LAYOUT_STRUCT = struct.Struct("<IIIIII")
_ESCAPE_STRUCT = struct.Struct("<IIII")

assert _HEADER_STRUCT.size == ZCM_HEADER_SIZE
assert _SYMBOL_STRUCT.size == ZCM_SYMBOL_SIZE
assert _LAYOUT_STRUCT.size == ZCM_LAYOUT_SIZE
assert _ESCAPE_STRUCT.size == ZCM_ESCAPE_SIZE


def _align8(n: int) -> int:
    return (n + 7) & ~7


def _is_pow2(n: int) -> bool:
    return n > 0 and (n & (n - 1)) == 0


def fnv1a_32(data: bytes) -> int:
    h = 0x811C9DC5
    for b in data:
        h ^= b
        h = (h * 0x01000193) & 0xFFFFFFFF
    return h


def compute_module_fingerprint(
    source_bytes: bytes,
    dep_fingerprints: Sequence[bytes] = (),
) -> bytes:
    """Compute canonical SHA-256 fingerprint over module source + sorted deps."""
    h = hashlib.sha256()
    h.update(b"ZC-ZCM-FP-v1\x00")
    h.update(struct.pack("<Q", len(source_bytes)))
    h.update(source_bytes)
    sorted_deps = sorted(dep_fingerprints)
    h.update(struct.pack("<I", len(sorted_deps)))
    for dep in sorted_deps:
        if len(dep) != 32:
            raise ValueError(f"dependency fingerprint must be 32 bytes, got {len(dep)}")
        h.update(dep)
    return h.digest()


def compute_zcm_crc32(buf: bytes) -> int:
    """Compute IEEE CRC-32 matching `zc_zcm_compute_crc32` in C11."""
    crc = zlib.crc32(buf[:ZCM_CRC_OFFSET])
    if len(buf) > ZCM_HEADER_SIZE:
        crc = zlib.crc32(buf[ZCM_HEADER_SIZE:], crc)
    return crc & 0xFFFFFFFF


@dataclass(frozen=True)
class ZcmSymbol:
    name: str
    kind: int = ZCM_SYM_FN
    flags: int = 0
    sig_hash: int = 0
    target_id: int = 0


@dataclass(frozen=True)
class ZcmLayout:
    name: str
    size_bytes: int
    align_bytes: int
    field_count: int
    repr_flags: int = ZCM_LAYOUT_REPR_C | ZCM_LAYOUT_NO_RAW_PTR


@dataclass(frozen=True)
class ZcmEscapeSummary:
    sym_index: int
    tier: int
    max_bytes: int
    flags: int = 0


@dataclass(frozen=True)
class ZcmModule:
    source_sha256: bytes
    capsule_sha256: bytes = b"\x00" * 32
    flags: int = 0
    symbols: Tuple[ZcmSymbol, ...] = ()
    layouts: Tuple[ZcmLayout, ...] = ()
    escapes: Tuple[ZcmEscapeSummary, ...] = ()
    payload: bytes = b""


class ZcmValidationError(ValueError):
    """Raised when a `.zcm` binary buffer fails structural or CRC validation."""


_HEADER_FLAGS_MASK = ZCM_FLAG_CLOSED_WORLD | ZCM_FLAG_HAS_CAPSULE
_SYM_FLAGS_MASK = (
    ZCM_SYM_FLAG_EXPORTED
    | ZCM_SYM_FLAG_FINAL
    | ZCM_SYM_FLAG_PURE
    | ZCM_SYM_FLAG_INLINE_HINT
    | ZCM_SYM_FLAG_SINGLE_IMPL
)
_LAYOUT_REPR_FLAGS_MASK = (
    ZCM_LAYOUT_REPR_C
    | ZCM_LAYOUT_PACKED
    | ZCM_LAYOUT_TRIVIAL_COPY
    | ZCM_LAYOUT_NO_RAW_PTR
)
_ESC_FLAGS_MASK = ZCM_ESC_FLAG_SROA_OK | ZCM_ESC_FLAG_ZERO_LEAK


def encode_zcm(mod: ZcmModule) -> bytes:
    """Encode a `ZcmModule` into a byte-compatible `.zcm` binary image."""
    if len(mod.source_sha256) != 32:
        raise ValueError("source_sha256 must be 32 bytes")
    if len(mod.capsule_sha256) != 32:
        raise ValueError("capsule_sha256 must be 32 bytes")
    if mod.flags & ~_HEADER_FLAGS_MASK:
        raise ValueError(f"unknown header flag bits: {mod.flags:#x}")

    strtab = bytearray()
    str_cache: Dict[str, Tuple[int, int]] = {}

    def intern(s: str) -> Tuple[int, int]:
        if s in str_cache:
            return str_cache[s]
        raw = s.encode("utf-8")
        if b"\x00" in raw:
            raise ValueError(f"string contains interior NUL byte: {s!r}")
        off = len(strtab)
        strtab.extend(raw)
        strtab.append(0)
        entry = (off, len(raw))
        str_cache[s] = entry
        return entry

    sym_bytes = bytearray()
    seen_sym_names: set[str] = set()
    for sym in mod.symbols:
        if sym.kind < ZCM_SYM_FN or sym.kind > ZCM_SYM_TRAIT_IMPL:
            raise ValueError(f"invalid symbol kind: {sym.kind}")
        if sym.flags & ~_SYM_FLAGS_MASK:
            raise ValueError(f"unknown symbol flag bits: {sym.flags:#x}")
        if sym.name in seen_sym_names:
            raise ValueError(f"duplicate symbol name: {sym.name!r}")
        seen_sym_names.add(sym.name)
        off, slen = intern(sym.name)
        sig = sym.sig_hash if sym.sig_hash else fnv1a_32(sym.name.encode("utf-8"))
        sym_bytes.extend(
            _SYMBOL_STRUCT.pack(off, slen, sym.kind, sym.flags, sig, sym.target_id)
        )

    lay_bytes = bytearray()
    for lay in mod.layouts:
        if lay.repr_flags & ~_LAYOUT_REPR_FLAGS_MASK:
            raise ValueError(f"unknown layout repr flags: {lay.repr_flags:#x}")
        if not _is_pow2(lay.align_bytes):
            raise ValueError(f"layout alignment must be power of two, got {lay.align_bytes}")
        if not (lay.repr_flags & ZCM_LAYOUT_PACKED) and (lay.size_bytes % lay.align_bytes) != 0:
            raise ValueError(
                f"non-packed layout {lay.name!r} size {lay.size_bytes} not a multiple of align {lay.align_bytes}"
            )
        off, slen = intern(lay.name)
        lay_bytes.extend(
            _LAYOUT_STRUCT.pack(
                off, slen, lay.size_bytes, lay.align_bytes, lay.field_count, lay.repr_flags
            )
        )

    esc_bytes = bytearray()
    seen_esc_syms: set[int] = set()
    for esc in mod.escapes:
        if esc.sym_index < 0 or esc.sym_index >= len(mod.symbols):
            raise ValueError(f"escape sym_index out of range: {esc.sym_index}")
        if esc.tier < ZCM_ESC_NO_ESCAPE or esc.tier > ZCM_ESC_GLOBAL_ESCAPE:
            raise ValueError(f"invalid escape tier: {esc.tier}")
        if esc.flags & ~_ESC_FLAGS_MASK:
            raise ValueError(f"unknown escape flag bits: {esc.flags:#x}")
        if esc.sym_index in seen_esc_syms:
            raise ValueError(f"duplicate escape entry for sym_index: {esc.sym_index}")
        seen_esc_syms.add(esc.sym_index)
        esc_bytes.extend(_ESCAPE_STRUCT.pack(esc.sym_index, esc.tier, esc.max_bytes, esc.flags))

    cursor = ZCM_HEADER_SIZE

    def place(data: bytes | bytearray) -> int:
        nonlocal cursor
        if not data:
            return 0
        cursor = _align8(cursor)
        off = cursor
        cursor += len(data)
        return off

    sym_off = place(sym_bytes)
    lay_off = place(lay_bytes)
    esc_off = place(esc_bytes)
    str_off = place(strtab)
    pay_off = place(mod.payload)
    total_size = cursor

    buf = bytearray(total_size)
    for off, sec in (
        (sym_off, sym_bytes),
        (lay_off, lay_bytes),
        (esc_off, esc_bytes),
        (str_off, strtab),
        (pay_off, mod.payload),
    ):
        if sec:
            buf[off : off + len(sec)] = sec

    flags = mod.flags
    if mod.payload or mod.capsule_sha256 != b"\x00" * 32:
        flags |= ZCM_FLAG_HAS_CAPSULE

    hdr = _HEADER_STRUCT.pack(
        ZCM_MAGIC,
        ZCM_VERSION,
        flags,
        total_size,
        ZCM_SECTION_ALIGN,
        mod.source_sha256,
        mod.capsule_sha256,
        sym_off,
        len(mod.symbols),
        lay_off,
        len(mod.layouts),
        esc_off,
        len(mod.escapes),
        str_off,
        len(strtab),
        pay_off,
        len(mod.payload),
        0,  # reserved
        0,  # crc32 placeholder
    )
    buf[:ZCM_HEADER_SIZE] = hdr
    crc = compute_zcm_crc32(bytes(buf))
    struct.pack_into("<I", buf, ZCM_CRC_OFFSET, crc)
    return bytes(buf)


def _range_ok(off: int, count: int, elem_size: int, total_len: int) -> bool:
    if count == 0:
        return off == 0
    if elem_size <= 0 or off < ZCM_HEADER_SIZE:
        return False
    span = count * elem_size
    return off <= total_len and span <= total_len - off


def decode_zcm(data: bytes) -> ZcmModule:
    """Validate and decode a `.zcm` buffer in linear O(n) time."""
    if len(data) < ZCM_HEADER_SIZE:
        raise ZcmValidationError("buffer too small")

    (
        magic,
        version,
        flags,
        total_size,
        section_align,
        source_sha,
        capsule_sha,
        sym_off,
        sym_cnt,
        lay_off,
        lay_cnt,
        esc_off,
        esc_cnt,
        str_off,
        str_sz,
        pay_off,
        pay_sz,
        reserved,
        crc_field,
    ) = _HEADER_STRUCT.unpack_from(data, 0)

    if magic != ZCM_MAGIC:
        raise ZcmValidationError("bad magic")
    if version != ZCM_VERSION:
        raise ZcmValidationError("bad version")
    if total_size != len(data):
        raise ZcmValidationError("total_size mismatch")
    if section_align != ZCM_SECTION_ALIGN or reserved != 0 or (flags & ~_HEADER_FLAGS_MASK):
        raise ZcmValidationError("bad section_align, flags, or reserved field")
    if (
        (sym_cnt and (sym_off & 7))
        or (lay_cnt and (lay_off & 7))
        or (esc_cnt and (esc_off & 7))
        or (str_sz and (str_off & 7))
        or (pay_sz and (pay_off & 7))
    ):
        raise ZcmValidationError("unaligned section offset")

    if not (
        _range_ok(sym_off, sym_cnt, ZCM_SYMBOL_SIZE, len(data))
        and _range_ok(lay_off, lay_cnt, ZCM_LAYOUT_SIZE, len(data))
        and _range_ok(esc_off, esc_cnt, ZCM_ESCAPE_SIZE, len(data))
        and _range_ok(str_off, str_sz, 1, len(data))
        and _range_ok(pay_off, pay_sz, 1, len(data))
    ):
        raise ZcmValidationError("section range out of bounds")

    spans: List[Tuple[int, int]] = []
    if sym_cnt:
        spans.append((sym_off, sym_off + sym_cnt * ZCM_SYMBOL_SIZE))
    if lay_cnt:
        spans.append((lay_off, lay_off + lay_cnt * ZCM_LAYOUT_SIZE))
    if esc_cnt:
        spans.append((esc_off, esc_off + esc_cnt * ZCM_ESCAPE_SIZE))
    if str_sz:
        spans.append((str_off, str_off + str_sz))
    if pay_sz:
        spans.append((pay_off, pay_off + pay_sz))
    for i in range(len(spans)):
        for j in range(i + 1, len(spans)):
            if spans[i][0] < spans[j][1] and spans[j][0] < spans[i][1]:
                raise ZcmValidationError("overlapping sections")

    expected_crc = compute_zcm_crc32(data)
    if crc_field != expected_crc:
        raise ZcmValidationError("CRC-32 mismatch")

    def read_str(off: int, slen: int) -> str:
        if off >= str_sz or slen >= str_sz - off:
            raise ZcmValidationError("string range out of bounds")
        start = str_off + off
        end = start + slen
        if data[end] != 0:
            raise ZcmValidationError("string missing NUL terminator")
        raw = data[start:end]
        if b"\x00" in raw:
            raise ZcmValidationError("string contains interior NUL")
        return raw.decode("utf-8")

    symbols: List[ZcmSymbol] = []
    seen_sym_names: set[str] = set()
    for i in range(sym_cnt):
        n_off, n_len, kind, s_flags, sig_hash, target_id = _SYMBOL_STRUCT.unpack_from(
            data, sym_off + i * ZCM_SYMBOL_SIZE
        )
        if kind < ZCM_SYM_FN or kind > ZCM_SYM_TRAIT_IMPL or (s_flags & ~_SYM_FLAGS_MASK):
            raise ZcmValidationError("invalid symbol kind or flags")
        name = read_str(n_off, n_len)
        if name in seen_sym_names:
            raise ZcmValidationError("duplicate symbol name")
        seen_sym_names.add(name)
        symbols.append(
            ZcmSymbol(
                name=name,
                kind=kind,
                flags=s_flags,
                sig_hash=sig_hash,
                target_id=target_id,
            )
        )

    layouts: List[ZcmLayout] = []
    for i in range(lay_cnt):
        n_off, n_len, sz, align, fc, rflags = _LAYOUT_STRUCT.unpack_from(
            data, lay_off + i * ZCM_LAYOUT_SIZE
        )
        if (rflags & ~_LAYOUT_REPR_FLAGS_MASK) or not _is_pow2(align):
            raise ZcmValidationError("invalid layout flags or alignment")
        if not (rflags & ZCM_LAYOUT_PACKED) and (sz % align) != 0:
            raise ZcmValidationError("non-packed layout size not aligned")
        layouts.append(
            ZcmLayout(
                name=read_str(n_off, n_len),
                size_bytes=sz,
                align_bytes=align,
                field_count=fc,
                repr_flags=rflags,
            )
        )

    escapes: List[ZcmEscapeSummary] = []
    seen_esc_syms: set[int] = set()
    for i in range(esc_cnt):
        s_idx, tier, max_b, e_flags = _ESCAPE_STRUCT.unpack_from(
            data, esc_off + i * ZCM_ESCAPE_SIZE
        )
        if s_idx >= sym_cnt or tier > ZCM_ESC_GLOBAL_ESCAPE or (e_flags & ~_ESC_FLAGS_MASK):
            raise ZcmValidationError("invalid escape entry")
        if s_idx in seen_esc_syms:
            raise ZcmValidationError("duplicate escape entry")
        seen_esc_syms.add(s_idx)
        escapes.append(ZcmEscapeSummary(sym_index=s_idx, tier=tier, max_bytes=max_b, flags=e_flags))

    payload = data[pay_off : pay_off + pay_sz] if pay_sz > 0 else b""
    return ZcmModule(
        source_sha256=source_sha,
        capsule_sha256=capsule_sha,
        flags=flags,
        symbols=tuple(symbols),
        layouts=tuple(layouts),
        escapes=tuple(escapes),
        payload=payload,
    )


def is_canonical_zcm_layout(data: bytes) -> bool:
    """Single-pass sweep-line check matching C11 `zc_zcm_is_canonical_layout`.

    Verifies that a valid `.zcm` buffer places all non-empty sections in strict
    canonical order (`symbols < layouts < escapes < strtab < payload`) with exact
    8-byte alignment, zero inter-section slack, and zero trailing bytes.
    """
    try:
        decode_zcm(data)
    except ZcmValidationError:
        return False
    (
        _magic,
        _version,
        _flags,
        total_size,
        _section_align,
        _source_sha,
        _capsule_sha,
        sym_off,
        sym_cnt,
        lay_off,
        lay_cnt,
        esc_off,
        esc_cnt,
        str_off,
        str_sz,
        pay_off,
        pay_sz,
        _reserved,
        _crc_field,
    ) = _HEADER_STRUCT.unpack_from(data, 0)

    cursor = ZCM_HEADER_SIZE
    for off, size in (
        (sym_off, sym_cnt * ZCM_SYMBOL_SIZE),
        (lay_off, lay_cnt * ZCM_LAYOUT_SIZE),
        (esc_off, esc_cnt * ZCM_ESCAPE_SIZE),
        (str_off, str_sz),
        (pay_off, pay_sz),
    ):
        if size == 0:
            if off != 0:
                return False
            continue
        aligned = _align8(cursor)
        if off != aligned:
            return False
        cursor = aligned + size
    return cursor == total_size


# ---------------------------------------------------------------------------
# CHIR-inspired High-Level IR Passes (Devirtualization + Zero-GC Escape Analysis)
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class ChirCallSite:
    """Represents a call instruction inside a CHIR / ZcCapsule v3 function."""

    site_id: str
    kind: str  # "direct" | "vtable" | "fn_ptr"
    iface_or_slot: str
    target: Optional[str] = None
    is_final: bool = False


@dataclass(frozen=True)
class ChirAlloc:
    """Represents an object/buffer allocation inside a CHIR function."""

    alloc_id: str
    sym_name: str
    size_bytes: int
    returned: bool = False
    passed_to_unknown_arg: bool = False
    stored_to_global: bool = False
    stored_to_escaping_ref: bool = False
    captured_by_spawn: bool = False
    sroa_compatible: bool = True


@dataclass(frozen=True)
class ChirFunction:
    name: str
    target_id: int
    calls: Tuple[ChirCallSite, ...] = ()
    allocs: Tuple[ChirAlloc, ...] = ()
    is_final: bool = False
    is_pure: bool = False
    is_exported: bool = True


@dataclass(frozen=True)
class DevirtResult:
    functions: Tuple[ChirFunction, ...]
    folded_count: int
    folded_sites: Tuple[Tuple[str, str], ...]  # (site_id, resolved_target)


def devirtualize_ir(
    functions: Sequence[ChirFunction],
    impl_map: Dict[str, Sequence[str]],
    closed_world: bool = True,
) -> DevirtResult:
    """CHIR-style devirtualization pass.

    Folds `vtable` / `fn_ptr` calls into `direct` calls when:
      - the call site is marked `is_final` with a known target, OR
      - `closed_world` is True and `impl_map[iface_or_slot]` has a unique implementation.
    """
    folded: List[Tuple[str, str]] = []
    out_fns: List[ChirFunction] = []

    for fn in functions:
        new_calls: List[ChirCallSite] = []
        for cs in fn.calls:
            if cs.kind == "direct":
                new_calls.append(cs)
                continue
            resolved: Optional[str] = None
            if cs.is_final and cs.target:
                resolved = cs.target
            elif closed_world:
                impls = impl_map.get(cs.iface_or_slot, ())
                if len(impls) == 1:
                    resolved = impls[0]
            if resolved is not None:
                new_calls.append(
                    ChirCallSite(
                        site_id=cs.site_id,
                        kind="direct",
                        iface_or_slot=cs.iface_or_slot,
                        target=resolved,
                        is_final=True,
                    )
                )
                folded.append((cs.site_id, resolved))
            else:
                new_calls.append(cs)
        out_fns.append(
            ChirFunction(
                name=fn.name,
                target_id=fn.target_id,
                calls=tuple(new_calls),
                allocs=fn.allocs,
                is_final=fn.is_final,
                is_pure=fn.is_pure,
                is_exported=fn.is_exported,
            )
        )

    return DevirtResult(
        functions=tuple(out_fns),
        folded_count=len(folded),
        folded_sites=tuple(folded),
    )


def classify_alloc_escape(alloc: ChirAlloc) -> Tuple[int, int]:
    """Classify a single allocation into a Zero-GC tier and flags.

    Returns `(tier, flags)`:
      - `NO_ESCAPE` (0)     -> stack / scalar replacement (SROA)
      - `ARG_ESCAPE` (1)    -> caller linear AARA arena
      - `GLOBAL_ESCAPE` (2) -> lock-free generational slab
    """
    if alloc.stored_to_global or alloc.stored_to_escaping_ref or alloc.captured_by_spawn:
        return ZCM_ESC_GLOBAL_ESCAPE, 0
    if alloc.returned or alloc.passed_to_unknown_arg:
        return ZCM_ESC_ARG_ESCAPE, ZCM_ESC_FLAG_ZERO_LEAK
    flags = ZCM_ESC_FLAG_ZERO_LEAK
    if alloc.sroa_compatible:
        flags |= ZCM_ESC_FLAG_SROA_OK
    return ZCM_ESC_NO_ESCAPE, flags


def analyze_escapes(
    functions: Sequence[ChirFunction],
    sym_index_by_name: Dict[str, int],
) -> Tuple[ZcmEscapeSummary, ...]:
    """Compute per-function worst-case Zero-GC escape summary entries."""
    summaries: List[ZcmEscapeSummary] = []
    for fn in functions:
        if not fn.allocs or fn.name not in sym_index_by_name:
            continue
        worst_tier = ZCM_ESC_NO_ESCAPE
        max_bytes = 0
        all_sroa = True
        all_zero_leak = True
        for alloc in fn.allocs:
            tier, flags = classify_alloc_escape(alloc)
            if tier > worst_tier:
                worst_tier = tier
            if alloc.size_bytes > max_bytes:
                max_bytes = alloc.size_bytes
            if not (flags & ZCM_ESC_FLAG_SROA_OK):
                all_sroa = False
            if not (flags & ZCM_ESC_FLAG_ZERO_LEAK):
                all_zero_leak = False
        agg_flags = 0
        if worst_tier == ZCM_ESC_NO_ESCAPE and all_sroa:
            agg_flags |= ZCM_ESC_FLAG_SROA_OK
        if all_zero_leak:
            agg_flags |= ZCM_ESC_FLAG_ZERO_LEAK
        summaries.append(
            ZcmEscapeSummary(
                sym_index=sym_index_by_name[fn.name],
                tier=worst_tier,
                max_bytes=max_bytes,
                flags=agg_flags,
            )
        )
    return tuple(summaries)


class ZcmModuleCache:
    """SHA-256-keyed incremental `.zcm` disk cache."""

    def __init__(self, cache_dir: str) -> None:
        self.cache_dir = cache_dir
        os.makedirs(cache_dir, exist_ok=True)
        self.hits = 0
        self.misses = 0

    def _path_for(self, module_name: str) -> str:
        safe = module_name.replace("/", "_").replace("\\", "_")
        return os.path.join(self.cache_dir, f"{safe}.zcm")

    def load_if_fresh(self, module_name: str, expected_sha256: bytes) -> Optional[ZcmModule]:
        path = self._path_for(module_name)
        if not os.path.isfile(path):
            self.misses += 1
            return None
        try:
            with open(path, "rb") as f:
                data = f.read()
            mod = decode_zcm(data)
        except (OSError, ZcmValidationError):
            self.misses += 1
            return None
        if mod.source_sha256 != expected_sha256:
            self.misses += 1
            return None
        self.hits += 1
        return mod

    def store(self, module_name: str, mod: ZcmModule) -> str:
        path = self._path_for(module_name)
        tmp = path + ".tmp"
        blob = encode_zcm(mod)
        with open(tmp, "wb") as f:
            f.write(blob)
        os.replace(tmp, path)
        return path

    def get_or_build(
        self,
        module_name: str,
        source_bytes: bytes,
        dep_fingerprints: Sequence[bytes],
        functions: Sequence[ChirFunction],
        impl_map: Dict[str, Sequence[str]],
        layouts: Sequence[ZcmLayout] = (),
        closed_world: bool = True,
        capsule_payload: bytes = b"",
    ) -> Tuple[ZcmModule, bool]:
        """Return `(module, cache_hit)`. Skips CHIR analysis on fingerprint hit."""
        fp = compute_module_fingerprint(source_bytes, dep_fingerprints)
        cached = self.load_if_fresh(module_name, fp)
        if cached is not None:
            return cached, True

        devirt = devirtualize_ir(functions, impl_map, closed_world=closed_world)
        symbols: List[ZcmSymbol] = []
        sym_idx: Dict[str, int] = {}
        for i, fn in enumerate(devirt.functions):
            s_flags = 0
            if fn.is_exported:
                s_flags |= ZCM_SYM_FLAG_EXPORTED
            if fn.is_final:
                s_flags |= ZCM_SYM_FLAG_FINAL
            if fn.is_pure:
                s_flags |= ZCM_SYM_FLAG_PURE
            if any(cs.kind == "direct" and cs.is_final for cs in fn.calls):
                s_flags |= ZCM_SYM_FLAG_SINGLE_IMPL
            symbols.append(
                ZcmSymbol(
                    name=fn.name,
                    kind=ZCM_SYM_FN,
                    flags=s_flags,
                    sig_hash=fnv1a_32(fn.name.encode("utf-8")),
                    target_id=fn.target_id,
                )
            )
            sym_idx[fn.name] = i

        escapes = analyze_escapes(devirt.functions, sym_idx)
        cap_sha = hashlib.sha256(capsule_payload).digest() if capsule_payload else b"\x00" * 32
        mod_flags = ZCM_FLAG_CLOSED_WORLD if closed_world else 0
        if capsule_payload:
            mod_flags |= ZCM_FLAG_HAS_CAPSULE

        mod = ZcmModule(
            source_sha256=fp,
            capsule_sha256=cap_sha,
            flags=mod_flags,
            symbols=tuple(symbols),
            layouts=tuple(layouts),
            escapes=escapes,
            payload=capsule_payload,
        )
        self.store(module_name, mod)
        return mod, False
