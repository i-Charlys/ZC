"""Modular whole-TU static analysis and pure-ZC lowering passes for `zc lift`.

Pure Python 3 standard library only. Strictly enforces ZC invariants:
  - Zero dynamic heap (`malloc`/`free` eliminated via `_ZcArena` / `Pool<T>`)
  - Zero `raw {}`, zero `extern "C"` shims, zero stub bodies
  - All emitted loops are statically bounded for AARA / Farkas termination certification
  - Bit-for-bit parity verified via `./bin/zc` compile + execution against `gcc -O2`

Implements the architecture from the remediation blueprint:
  - Patch 1 & 3: Pure-ZC `_ZcArena` & `ArenaBuf` (`mark`/`restore`, align-16, overflow-checked
    `calloc`, O(1) tail-extend `realloc`, tail-reclaim `free`).
  - Patch 2: Row-major ND array linearization helpers (`T[M][N] -> T[M*N]`).
  - Patch 4: Allocator vtable detection (`cJSON_Hooks`, `yyjson_alc`, `drwav_allocation_callbacks`).
  - Patch 5: Forcrat-inspired `FILE*` origin/capability analysis + pure-ZC `_ZcFileCursor`
    with exact C11 `eof_flag` and `unget_ch` semantics.
  - Patch 6: Field-sensitive Andersen points-to analysis (Python `int` bitsets) for
    closed-world callback defunctionalization.
"""

from __future__ import annotations

from collections import defaultdict
from dataclasses import dataclass, field
from enum import Enum, auto
from typing import Dict, Iterable, List, Optional, Sequence, Set, Tuple

from zclang.c_lift_ast import (
    CAlignof,
    CAssign,
    CBinOp,
    CBlock,
    CCall,
    CCase,
    CCast,
    CDoWhile,
    CExpr,
    CExprStmt,
    CFor,
    CFuncDecl,
    CGoto,
    CIdent,
    CIf,
    CIndex,
    CInitList,
    CIntLit,
    CLabel,
    CLiftUnit,
    CMember,
    CReturn,
    CSizeof,
    CStmt,
    CStrLit,
    CSwitch,
    CTernary,
    CType,
    CUnaryOp,
    CVarDecl,
    CWhile,
)


# ---------------------------------------------------------------------------
# Pure-ZC Runtime Helper Emitters (Zero extern "C", Zero raw{}, AARA-verified)
# ---------------------------------------------------------------------------


def emit_zc_arena_helpers(capacity: int = 65536) -> str:
    """Emit pure-ZC `_ZcArena` with mark/restore, calloc, tail-extend realloc, and tail-reclaim free."""
    cap = int(capacity)
    return "\n".join(
        [
            f"const _ZC_ARENA_CAP: i64 := {cap}i64",
            "",
            "struct _ZcArena {",
            f"    data: u8[{cap}]",
            "    bump: i64",
            "    peak: i64",
            "}",
            "",
            "fn _zc_arena_align16(n: i64) -> i64 {",
            "    if n <= 0i64 {",
            "        return 0i64",
            "    }",
            "    ((n + 15i64) / 16i64) * 16i64",
            "}",
            "",
            "fn _zc_arena_mark(a: &_ZcArena) -> i64 {",
            "    a.bump",
            "}",
            "",
            "fn _zc_arena_restore(a: &_ZcArena, mark: i64) {",
            "    if mark >= 0i64 && mark <= a.bump {",
            "        a.bump = mark",
            "    }",
            "}",
            "",
            "fn _zc_arena_alloc_off(a: &_ZcArena, size: i64) -> i64 {",
            "    if size <= 0i64 {",
            "        return -1i64",
            "    }",
            "    aligned := _zc_arena_align16(size)",
            "    if aligned > _ZC_ARENA_CAP - a.bump {",
            "        return -1i64",
            "    }",
            "    off := a.bump",
            "    a.bump = a.bump + aligned",
            "    if a.bump > a.peak {",
            "        a.peak = a.bump",
            "    }",
            "    off",
            "}",
            "",
            "fn _zc_arena_calloc_off(a: &_ZcArena, count: i64, size: i64) -> i64 {",
            "    if count <= 0i64 || size <= 0i64 {",
            "        return -1i64",
            "    }",
            "    if count > _ZC_ARENA_CAP / size {",
            "        return -1i64",
            "    }",
            "    total := count * size",
            "    off := _zc_arena_alloc_off(a, total)",
            "    if off < 0i64 {",
            "        return -1i64",
            "    }",
            "    for i in 0..total {",
            "        a.data[off + i] = 0u8",
            "    }",
            "    off",
            "}",
            "",
            "fn _zc_arena_realloc_off(a: &_ZcArena, old_off: i64, old_sz: i64, new_sz: i64) -> i64 {",
            "    if new_sz <= 0i64 {",
            "        return -1i64",
            "    }",
            "    if old_off < 0i64 {",
            "        return _zc_arena_alloc_off(a, new_sz)",
            "    }",
            "    old_al := _zc_arena_align16(old_sz)",
            "    new_al := _zc_arena_align16(new_sz)",
            "    if new_al <= old_al {",
            "        return old_off",
            "    }",
            "    if old_off + old_al == a.bump && (new_al - old_al) <= _ZC_ARENA_CAP - a.bump {",
            "        a.bump = a.bump + (new_al - old_al)",
            "        if a.bump > a.peak {",
            "            a.peak = a.bump",
            "        }",
            "        return old_off",
            "    }",
            "    noff := _zc_arena_alloc_off(a, new_sz)",
            "    if noff < 0i64 {",
            "        return -1i64",
            "    }",
            "    n := (old_sz < new_sz) ? old_sz : new_sz",
            "    for i in 0..n {",
            "        a.data[noff + i] = a.data[old_off + i]",
            "    }",
            "    noff",
            "}",
            "",
            "fn _zc_arena_free_off(a: &_ZcArena, off: i64, sz: i64) {",
            "    if off < 0i64 || sz <= 0i64 {",
            "        return",
            "    }",
            "    al := _zc_arena_align16(sz)",
            "    if off + al == a.bump {",
            "        a.bump = off",
            "    }",
            "}",
            "",
            "// A span is an arena region, not a borrowed slice.  Offset zero is the NULL niche;",
            "// keeping the region as two integers allows it to be stored in structs without an",
            "// escaping borrow.  The length is the accessible byte capacity of the region.",
            "struct _ZcSpan {",
            "    off: i64",
            "    len: i64",
            "}",
            "",
            "fn _zc_span_from_off(off: i64, len: i64) -> _ZcSpan {",
            "    if off <= 0i64 {",
            "        return _ZcSpan{ off: 0i64, len: 0i64 }",
            "    }",
            "    _ZcSpan{ off: off, len: len }",
            "}",
            "",
            "fn _zc_span_prepare(a: &_ZcArena) {",
            "    if a.bump <= 0i64 {",
            "        a.bump = 16i64",
            "    }",
            "}",
            "",
            "fn _zc_span_alloc(a: &_ZcArena, size: i64) -> _ZcSpan {",
            "    _zc_span_prepare(a)",
            "    off := _zc_arena_alloc_off(a, size)",
            "    _zc_span_from_off(off, size)",
            "}",
            "",
            "fn _zc_span_calloc(a: &_ZcArena, count: i64, size: i64) -> _ZcSpan {",
            "    _zc_span_prepare(a)",
            "    off := _zc_arena_calloc_off(a, count, size)",
            "    _zc_span_from_off(off, count * size)",
            "}",
            "",
            "fn _zc_span_realloc(a: &_ZcArena, old: _ZcSpan, new_size: i64) -> _ZcSpan {",
            "    _zc_span_prepare(a)",
            "    if old.off <= 0i64 {",
            "        return _zc_span_alloc(a, new_size)",
            "    }",
            "    off := _zc_arena_realloc_off(a, old.off, old.len, new_size)",
            "    _zc_span_from_off(off, new_size)",
            "}",
            "",
            "fn _zc_span_free(a: &_ZcArena, s: _ZcSpan) {",
            "    if s.off > 0i64 {",
            "        _zc_arena_free_off(a, s.off, s.len)",
            "    }",
            "}",
            "",
            "fn _zc_span_from_bytes(a: &_ZcArena, s: const u8[], nul_term: bool) -> _ZcSpan {",
            "    _zc_span_prepare(a)",
            "    extra := (nul_term ? 1i64 : 0i64)",
            "    total := s.len + extra",
            "    off := _zc_arena_alloc_off(a, total)",
            "    if off <= 0i64 {",
            "        return _ZcSpan{ off: 0i64, len: 0i64 }",
            "    }",
            "    for i in 0..s.len {",
            "        a.data[off + i] = s[i]",
            "    }",
            "    if nul_term {",
            "        a.data[off + s.len] = 0u8",
            "    }",
            "    _ZcSpan{ off: off, len: total }",
            "}",
            "",
            "fn _zc_span_from_i8(a: &_ZcArena, s: const i8[], nul_term: bool) -> _ZcSpan {",
            "    _zc_span_prepare(a)",
            "    extra := (nul_term ? 1i64 : 0i64)",
            "    total := s.len + extra",
            "    off := _zc_arena_alloc_off(a, total)",
            "    if off <= 0i64 {",
            "        return _ZcSpan{ off: 0i64, len: 0i64 }",
            "    }",
            "    for i in 0..s.len {",
            "        a.data[off + i] = u8(s[i])",
            "    }",
            "    if nul_term {",
            "        a.data[off + s.len] = 0u8",
            "    }",
            "    _ZcSpan{ off: off, len: total }",
            "}",
            "",
            "fn _zc_span_memset(a: &_ZcArena, s: _ZcSpan, val: u8, n: i64) -> _ZcSpan {",
            "    if s.off <= 0i64 || n <= 0i64 {",
            "        return s",
            "    }",
            "    cnt := (n < s.len) ? n : s.len",
            "    if cnt > _ZC_ARENA_CAP - s.off {",
            "        cnt = _ZC_ARENA_CAP - s.off",
            "    }",
            "    if cnt < 0i64 {",
            "        cnt = 0i64",
            "    }",
            "    for i in 0..cnt {",
            "        a.data[s.off + i] = val",
            "    }",
            "    s",
            "}",
            "",
            "fn _zc_span_memcpy(a: &_ZcArena, dst: _ZcSpan, src: _ZcSpan, n: i64) -> _ZcSpan {",
            "    if dst.off <= 0i64 || src.off <= 0i64 || n <= 0i64 {",
            "        return dst",
            "    }",
            "    cnt := (n < dst.len) ? n : dst.len",
            "    if src.len < cnt {",
            "        cnt = src.len",
            "    }",
            "    if cnt > _ZC_ARENA_CAP - dst.off {",
            "        cnt = _ZC_ARENA_CAP - dst.off",
            "    }",
            "    if cnt > _ZC_ARENA_CAP - src.off {",
            "        cnt = _ZC_ARENA_CAP - src.off",
            "    }",
            "    if cnt < 0i64 {",
            "        cnt = 0i64",
            "    }",
            "    for i in 0..cnt {",
            "        a.data[dst.off + i] = a.data[src.off + i]",
            "    }",
            "    dst",
            "}",
            "",
            "struct _ZcArenaBuf {",
            "    off: i64",
            "    len: i64",
            "    cap: i64",
            "}",
            "",
            "fn _zc_arenabuf_init(a: &_ZcArena, cap: i64) -> _ZcArenaBuf {",
            "    _zc_span_prepare(a)",
            "    want := (cap < 16i64) ? 16i64 : cap",
            "    off := _zc_arena_alloc_off(a, want)",
            "    if off <= 0i64 {",
            "        return _ZcArenaBuf{ off: 0i64, len: 0i64, cap: 0i64 }",
            "    }",
            "    _ZcArenaBuf{ off: off, len: 0i64, cap: want }",
            "}",
            "",
            "fn _zc_arenabuf_reserve(a: &_ZcArena, b: &_ZcArenaBuf, need: i64) -> bool {",
            "    if need <= b.cap {",
            "        return true",
            "    }",
            "    ncap := (b.cap > 0i64) ? (b.cap * 2i64) : 16i64",
            "    if ncap < need {",
            "        ncap = need",
            "    }",
            "    if b.off <= 0i64 {",
            "        noff := _zc_arena_alloc_off(a, ncap)",
            "        if noff <= 0i64 {",
            "            return false",
            "        }",
            "        b.off = noff",
            "        b.cap = ncap",
            "        return true",
            "    }",
            "    noff := _zc_arena_realloc_off(a, b.off, b.cap, ncap)",
            "    if noff <= 0i64 {",
            "        return false",
            "    }",
            "    b.off = noff",
            "    b.cap = ncap",
            "    true",
            "}",
            "",
            "fn _zc_arenabuf_push_byte(a: &_ZcArena, b: &_ZcArenaBuf, byte: u8) -> bool {",
            "    if !_zc_arenabuf_reserve(a, b, b.len + 1i64) {",
            "        return false",
            "    }",
            "    a.data[b.off + b.len] = byte",
            "    b.len = b.len + 1i64",
            "    true",
            "}",
            "",
            "fn _zc_arenabuf_append(a: &_ZcArena, b: &_ZcArenaBuf, src: const u8[]) -> bool {",
            "    if src.len <= 0i64 {",
            "        return true",
            "    }",
            "    if !_zc_arenabuf_reserve(a, b, b.len + src.len) {",
            "        return false",
            "    }",
            "    for i in 0..src.len {",
            "        a.data[b.off + b.len + i] = src[i]",
            "    }",
            "    b.len = b.len + src.len",
            "    true",
            "}",
            "",
            "fn _zc_arenabuf_clear(b: &_ZcArenaBuf) {",
            "    b.len = 0i64",
            "}",
        ]
    )


def emit_zc_file_cursor_helpers(capacity: int = 65536) -> str:
    """Emit pure-ZC `_ZcFileCursor` with exact C11 `eof_flag` and `unget_ch` semantics."""
    cap = int(capacity)
    return "\n".join(
        [
            f"const _ZC_FILE_CAP: i64 := {cap}i64",
            "",
            "struct _ZcFileCursor {",
            f"    data: u8[{cap}]",
            "    pos: i64",
            "    len: i64",
            "    cap: i64",
            "    eof_flag: bool",
            "    err_flag: bool",
            "    unget_ch: i32",
            "    writable: bool",
            "    active: bool",
            "}",
            "",
            "fn _zc_file_init(f: &_ZcFileCursor, writable: bool) {",
            "    f.pos = 0i64",
            "    f.len = 0i64",
            "    f.cap = _ZC_FILE_CAP",
            "    f.eof_flag = false",
            "    f.err_flag = false",
            "    f.unget_ch = -1i32",
            "    f.writable = writable",
            "    f.active = true",
            "}",
            "",
            "fn _zc_file_fread(dst: u8[], sz: i64, nmemb: i64, f: &_ZcFileCursor) -> i64 {",
            "    if !f.active || sz <= 0i64 || nmemb <= 0i64 {",
            "        return 0i64",
            "    }",
            "    if nmemb > _ZC_FILE_CAP / sz {",
            "        f.err_flag = true",
            "        return 0i64",
            "    }",
            "    want := sz * nmemb",
            "    got := 0i64",
            "    if f.unget_ch >= 0i32 && want > 0i64 && dst.len > 0i64 {",
            "        dst[0] = u8(f.unget_ch)",
            "        f.unget_ch = -1i32",
            "        got = 1i64",
            "    }",
            "    rem := (f.pos < f.len) ? (f.len - f.pos) : 0i64",
            "    need := want - got",
            "    take := (need < rem) ? need : rem",
            "    take2 := (take < dst.len - got) ? take : (dst.len - got)",
            "    if take2 < 0i64 {",
            "        take2 = 0i64",
            "    }",
            "    for i in 0..take2 {",
            "        dst[got + i] = f.data[f.pos + i]",
            "    }",
            "    f.pos = f.pos + take2",
            "    got = got + take2",
            "    if got < want {",
            "        f.eof_flag = true",
            "    }",
            "    got / sz",
            "}",
            "",
            "fn _zc_file_fwrite(src: const u8[], sz: i64, nmemb: i64, f: &_ZcFileCursor) -> i64 {",
            "    if !f.active || !f.writable || sz <= 0i64 || nmemb <= 0i64 {",
            "        return 0i64",
            "    }",
            "    want := sz * nmemb",
            "    room := (f.pos < f.cap) ? (f.cap - f.pos) : 0i64",
            "    put := (want < room) ? want : room",
            "    put2 := (put < src.len) ? put : src.len",
            "    if put2 < 0i64 {",
            "        put2 = 0i64",
            "    }",
            "    for i in 0..put2 {",
            "        f.data[f.pos + i] = src[i]",
            "    }",
            "    f.pos = f.pos + put2",
            "    if f.pos > f.len {",
            "        f.len = f.pos",
            "    }",
            "    if put2 < want {",
            "        f.err_flag = true",
            "    }",
            "    put2 / sz",
            "}",
            "",
            "fn _zc_file_fseek(f: &_ZcFileCursor, off: i64, whence: i32) -> i32 {",
            "    if !f.active {",
            "        return -1i32",
            "    }",
            "    base := 0i64",
            "    if whence == 0i32 {",
            "        base = 0i64",
            "    } else if whence == 1i32 {",
            "        base = f.pos - ((f.unget_ch >= 0i32) ? 1i64 : 0i64)",
            "    } else if whence == 2i32 {",
            "        base = f.len",
            "    } else {",
            "        return -1i32",
            "    }",
            "    npos := base + off",
            "    if npos < 0i64 {",
            "        return -1i32",
            "    }",
            "    f.pos = npos",
            "    f.eof_flag = false",
            "    f.unget_ch = -1i32",
            "    0i32",
            "}",
            "",
            "fn _zc_file_ftell(f: &_ZcFileCursor) -> i64 {",
            "    if !f.active {",
            "        return -1i64",
            "    }",
            "    f.pos - ((f.unget_ch >= 0i32) ? 1i64 : 0i64)",
            "}",
            "",
            "fn _zc_file_fgetc(f: &_ZcFileCursor) -> i32 {",
            "    if !f.active {",
            "        return -1i32",
            "    }",
            "    if f.unget_ch >= 0i32 {",
            "        ch := f.unget_ch",
            "        f.unget_ch = -1i32",
            "        return ch",
            "    }",
            "    if f.pos >= f.len {",
            "        f.eof_flag = true",
            "        return -1i32",
            "    }",
            "    b := i32(f.data[f.pos])",
            "    f.pos = f.pos + 1i64",
            "    b",
            "}",
            "",
            "fn _zc_file_ungetc(ch: i32, f: &_ZcFileCursor) -> i32 {",
            "    if !f.active || ch < 0i32 {",
            "        return -1i32",
            "    }",
            "    f.unget_ch = ch",
            "    f.eof_flag = false",
            "    ch",
            "}",
            "",
            "fn _zc_file_feof(f: &_ZcFileCursor) -> i32 {",
            "    f.eof_flag ? 1i32 : 0i32",
            "}",
            "",
            "fn _zc_file_ferror(f: &_ZcFileCursor) -> i32 {",
            "    f.err_flag ? 1i32 : 0i32",
            "}",
            "",
            "fn _zc_file_fclose(f: &_ZcFileCursor) -> i32 {",
            "    f.active = false",
            "    0i32",
            "}",
            "",
            "fn _zc_file_init_bytes(f: &_ZcFileCursor, src: const u8[]) {",
            "    _zc_file_init(f, false)",
            "    take := (src.len < _ZC_FILE_CAP) ? src.len : _ZC_FILE_CAP",
            "    if take < 0i64 {",
            "        take = 0i64",
            "    }",
            "    for i in 0..take {",
            "        f.data[i] = src[i]",
            "    }",
            "    f.len = take",
            "}",
            "",
            "fn _zc_file_fputc(ch: i32, f: &_ZcFileCursor) -> i32 {",
            "    if !f.active || !f.writable || f.pos < 0i64 {",
            "        return -1i32",
            "    }",
            "    if f.pos >= f.cap {",
            "        f.err_flag = true",
            "        return -1i32",
            "    }",
            "    b := u8(ch)",
            "    f.data[f.pos] = b",
            "    f.pos = f.pos + 1i64",
            "    if f.pos > f.len {",
            "        f.len = f.pos",
            "    }",
            "    i32(b)",
            "}",
            "",
            "fn _zc_file_fgets(dst: u8[], n: i32, f: &_ZcFileCursor) -> i64 {",
            "    if !f.active || n <= 0i32 || dst.len <= 0i64 {",
            "        return 0i64",
            "    }",
            "    limit := i64(n) - 1i64",
            "    if limit > dst.len - 1i64 {",
            "        limit = dst.len - 1i64",
            "    }",
            "    if limit < 0i64 {",
            "        limit = 0i64",
            "    }",
            "    got := 0i64",
            "    hit_nl := false",
            "    if limit > 0i64 && f.unget_ch >= 0i32 {",
            "        b := u8(f.unget_ch)",
            "        f.unget_ch = -1i32",
            "        dst[0] = b",
            "        got = 1i64",
            "        if b == 10u8 {",
            "            hit_nl = true",
            "        }",
            "    }",
            "    rem := (f.pos < f.len) ? (f.len - f.pos) : 0i64",
            "    need := limit - got",
            "    take := (need < rem) ? need : rem",
            "    if take < 0i64 || hit_nl {",
            "        take = 0i64",
            "    }",
            "    for i in 0..take {",
            "        if !hit_nl {",
            "            b := f.data[f.pos]",
            "            f.pos = f.pos + 1i64",
            "            dst[got] = b",
            "            got = got + 1i64",
            "            if b == 10u8 {",
            "                hit_nl = true",
            "            }",
            "        }",
            "    }",
            "    if got == 0i64 && f.pos >= f.len {",
            "        f.eof_flag = true",
            "        return 0i64",
            "    }",
            "    dst[got] = 0u8",
            "    got",
            "}",
            "",
            "fn _zc_file_rewind(f: &_ZcFileCursor) {",
            "    if !f.active {",
            "        return",
            "    }",
            "    f.pos = 0i64",
            "    f.eof_flag = false",
            "    f.err_flag = false",
            "    f.unget_ch = -1i32",
            "}",
            "",
            "fn _zc_file_clearerr(f: &_ZcFileCursor) {",
            "    if !f.active {",
            "        return",
            "    }",
            "    f.eof_flag = false",
            "    f.err_flag = false",
            "}",
        ]
    )


# ---------------------------------------------------------------------------
# Patch 2: Row-Major Multidimensional Array Linearization Helpers
# ---------------------------------------------------------------------------


def compute_row_major_strides(dims: Sequence[int]) -> List[int]:
    """Compute row-major strides for constant dims: `[4, 4]` -> `[4, 1]`, `[2, 3, 4]` -> `[12, 4, 1]`."""
    n = len(dims)
    strides = [1] * n
    acc = 1
    for i in range(n - 1, -1, -1):
        strides[i] = acc
        acc *= int(dims[i])
    return strides


# ---------------------------------------------------------------------------
# Patch 4: Allocator Vtable Recognition
# ---------------------------------------------------------------------------

def classify_allocator_field(field_name: str) -> Optional[str]:
    """Map a struct allocator callback field name to canonical kind: malloc|calloc|realloc|free."""
    low = field_name.lower()
    if low in ("malloc", "allocate", "alloc", "malloc_fn", "onmalloc"):
        return "malloc"
    if low in ("calloc", "calloc_fn", "oncalloc"):
        return "calloc"
    if low in ("realloc", "reallocate", "realloc_fn", "onrealloc"):
        return "realloc"
    if low in ("free", "deallocate", "dealloc", "free_fn", "onfree"):
        return "free"
    return None


def _is_allocator_slot_signature(kind: str, ftype: CType) -> bool:
    """Require the canonical C11 allocator callback shape for `kind`, not only its field name."""
    ret = ftype.ret
    if ret is None:
        return False
    if kind == "free":
        return ret.is_void and any(p.ptr_depth > 0 for p in ftype.params)
    return ret.ptr_depth > 0 and any(p.is_integer for p in ftype.params)


def classify_allocator_vtable_slots(unit: CLiftUnit) -> Dict[str, Dict[str, str]]:
    """Map detected allocator vtable struct names to `{field_name: canonical_kind}`."""
    found: Dict[str, Dict[str, str]] = {}
    for st in unit.structs:
        if st.is_forward or not st.fields:
            continue
        fn_fields = [f for f in st.fields if f.type.is_fn_ptr]
        if not fn_fields:
            continue
        slots: Dict[str, str] = {}
        is_vtable = True
        for f in fn_fields:
            kind = classify_allocator_field(f.name)
            if kind is None or not _is_allocator_slot_signature(kind, f.type):
                is_vtable = False
                break
            slots[f.name] = kind
        if is_vtable:
            found[st.name] = slots
    return found


def classify_allocator_vtables(unit: CLiftUnit) -> Set[str]:
    """Detect allocator vtable structs (`cJSON_Hooks`, `yyjson_alc`, `drwav_allocation_callbacks`, ...)."""
    return set(classify_allocator_vtable_slots(unit).keys())


# ---------------------------------------------------------------------------
# Patch 5: Forcrat-Inspired FILE* Origin & Capability Analysis
# ---------------------------------------------------------------------------


class FileOrigin(Enum):
    FOPEN_RO = auto()
    FOPEN_WO = auto()
    PARAM_EXTERNAL = auto()
    UNSUPPORTED = auto()


class FileCap(Enum):
    READ = auto()
    WRITE = auto()
    SEEK = auto()
    TELL = auto()
    EOF_CHECK = auto()
    ERR_CHECK = auto()
    UNGETC = auto()
    CLOSE = auto()


@dataclass
class FileAnalysisResult:
    origins: Dict[str, Set[FileOrigin]] = field(default_factory=lambda: defaultdict(set))
    caps: Dict[str, Set[FileCap]] = field(default_factory=lambda: defaultdict(set))

    def is_pure_cursor_eligible(self, key: str) -> bool:
        orig = self.origins.get(key)
        return bool(orig) and FileOrigin.UNSUPPORTED not in orig


def _walk_stmts_local(stmt: CStmt) -> Iterable[CStmt]:
    yield stmt
    if isinstance(stmt, CBlock):
        for s in stmt.stmts:
            yield from _walk_stmts_local(s)
    elif isinstance(stmt, CIf):
        yield from _walk_stmts_local(stmt.then_branch)
        if stmt.else_branch is not None:
            yield from _walk_stmts_local(stmt.else_branch)
    elif isinstance(stmt, (CWhile, CDoWhile)):
        yield from _walk_stmts_local(stmt.body)
    elif isinstance(stmt, CFor):
        if isinstance(stmt.init, CStmt):
            yield from _walk_stmts_local(stmt.init)
        yield from _walk_stmts_local(stmt.body)
    elif isinstance(stmt, CSwitch):
        if stmt.body is not None:
            yield from _walk_stmts_local(stmt.body)
        for c in stmt.cases:
            for s in c.stmts:
                yield from _walk_stmts_local(s)
    elif isinstance(stmt, CLabel) and stmt.stmt is not None:
        yield from _walk_stmts_local(stmt.stmt)
    elif isinstance(stmt, CCase):
        for s in stmt.stmts:
            yield from _walk_stmts_local(s)


def _walk_exprs_in_expr_local(expr: Optional[CExpr]) -> Iterable[CExpr]:
    if expr is None:
        return
    yield expr
    if isinstance(expr, CCast):
        yield from _walk_exprs_in_expr_local(expr.expr)
    elif isinstance(expr, CUnaryOp):
        yield from _walk_exprs_in_expr_local(expr.operand)
    elif isinstance(expr, CCall):
        yield from _walk_exprs_in_expr_local(expr.callee)
        for a in expr.args:
            yield from _walk_exprs_in_expr_local(a)
    elif isinstance(expr, CAssign):
        yield from _walk_exprs_in_expr_local(expr.target)
        yield from _walk_exprs_in_expr_local(expr.value)
    elif isinstance(expr, CBinOp):
        yield from _walk_exprs_in_expr_local(expr.left)
        yield from _walk_exprs_in_expr_local(expr.right)
    elif isinstance(expr, CMember):
        yield from _walk_exprs_in_expr_local(expr.base)
    elif isinstance(expr, CIndex):
        yield from _walk_exprs_in_expr_local(expr.base)
        yield from _walk_exprs_in_expr_local(expr.index)
    elif isinstance(expr, CTernary):
        yield from _walk_exprs_in_expr_local(expr.cond)
        yield from _walk_exprs_in_expr_local(expr.then_expr)
        yield from _walk_exprs_in_expr_local(expr.else_expr)
    elif isinstance(expr, CInitList):
        for it in expr.items:
            yield from _walk_exprs_in_expr_local(it)
    elif isinstance(expr, (CSizeof, CAlignof)):
        yield from _walk_exprs_in_expr_local(expr.expr)


def _walk_exprs_in_stmt(stmt: CStmt) -> Iterable[CExpr]:
    for st in _walk_stmts_local(stmt):
        if isinstance(st, CVarDecl):
            yield from _walk_exprs_in_expr_local(st.init)
        elif isinstance(st, CExprStmt):
            yield from _walk_exprs_in_expr_local(st.expr)
        elif isinstance(st, CReturn):
            yield from _walk_exprs_in_expr_local(st.value)
        elif isinstance(st, CIf):
            yield from _walk_exprs_in_expr_local(st.cond)
        elif isinstance(st, (CWhile, CDoWhile)):
            yield from _walk_exprs_in_expr_local(st.cond)
        elif isinstance(st, CFor):
            if isinstance(st.init, CExpr):
                yield from _walk_exprs_in_expr_local(st.init)
            yield from _walk_exprs_in_expr_local(st.cond)
            yield from _walk_exprs_in_expr_local(st.step)
        elif isinstance(st, CSwitch):
            yield from _walk_exprs_in_expr_local(st.expr)
            for c in st.cases:
                yield from _walk_exprs_in_expr_local(c.value)
        elif isinstance(st, CCase):
            yield from _walk_exprs_in_expr_local(st.value)


def _unwrap_cast_local(expr: Optional[CExpr]) -> Optional[CExpr]:
    cur = expr
    while isinstance(cur, CCast):
        cur = cur.expr
    return cur


def _is_file_ptr_type(ty: CType) -> bool:
    if ty.ptr_depth < 1:
        return False
    if ty.name == "FILE":
        return True
    return "FILE" in (ty.c_name or "")


def _classify_fopen_mode(mode_e: Optional[CExpr], str_consts: Dict[str, str]) -> FileOrigin:
    u = _unwrap_cast_local(mode_e)
    val: Optional[str] = None
    if isinstance(u, CStrLit):
        val = u.value
    elif isinstance(u, CIdent) and u.name in str_consts:
        val = str_consts[u.name]
    if val in ("r", "rb"):
        return FileOrigin.FOPEN_RO
    if val in ("w", "wb"):
        return FileOrigin.FOPEN_WO
    return FileOrigin.UNSUPPORTED


def _extract_file_ident(expr: Optional[CExpr]) -> Tuple[Optional[str], bool]:
    """Return `(var_name, was_cast_to_file)` for a FILE* argument expression."""
    was_file_cast = False
    cur = expr
    while isinstance(cur, CCast):
        if _is_file_ptr_type(cur.target_type):
            was_file_cast = True
        cur = cur.expr
    if isinstance(cur, CIdent):
        return cur.name, was_file_cast
    if isinstance(cur, CUnaryOp) and cur.op == "*" and isinstance(cur.operand, CIdent):
        return cur.operand.name, was_file_cast
    return None, was_file_cast


def analyze_stdio_origins(unit: CLiftUnit) -> FileAnalysisResult:
    """Forcrat-inspired origin & capability analysis across the TU."""
    res = FileAnalysisResult()
    for fn in unit.functions:
        param_names: Set[str] = set()
        for p in fn.params:
            param_names.add(p.name)
            if _is_file_ptr_type(p.type):
                res.origins[f"{fn.name}.{p.name}"].add(FileOrigin.PARAM_EXTERNAL)
        if fn.body is None:
            continue

        str_consts: Dict[str, str] = {}
        for st in _walk_stmts_local(fn.body):
            if isinstance(st, CVarDecl):
                init_u = _unwrap_cast_local(st.init)
                if isinstance(init_u, CStrLit):
                    str_consts[st.name] = init_u.value
                elif isinstance(init_u, CCall) and isinstance(init_u.callee, CIdent):
                    if init_u.callee.name == "fopen" and len(init_u.args) >= 2:
                        res.origins[f"{fn.name}.{st.name}"].add(_classify_fopen_mode(init_u.args[1], str_consts))

        for ex in _walk_exprs_in_stmt(fn.body):
            if isinstance(ex, CAssign) and ex.op == "=":
                val_u = _unwrap_cast_local(ex.value)
                if isinstance(val_u, CCall) and isinstance(val_u.callee, CIdent) and val_u.callee.name == "fopen":
                    if len(val_u.args) >= 2:
                        tname, _ = _extract_file_ident(ex.target)
                        if tname is not None:
                            res.origins[f"{fn.name}.{tname}"].add(_classify_fopen_mode(val_u.args[1], str_consts))
            elif isinstance(ex, CCall) and isinstance(ex.callee, CIdent):
                cname = ex.callee.name
                cap: Optional[FileCap] = None
                farg: Optional[CExpr] = None
                if cname in ("fread", "fgetc", "getc", "fgets") and ex.args:
                    cap = FileCap.READ
                    farg = ex.args[-1]
                elif cname == "ungetc" and len(ex.args) >= 2:
                    cap = FileCap.UNGETC
                    farg = ex.args[1]
                elif cname in ("fwrite", "fputc", "putc", "fputs") and ex.args:
                    cap = FileCap.WRITE
                    farg = ex.args[-1]
                elif cname == "fprintf" and ex.args:
                    cap = FileCap.WRITE
                    farg = ex.args[0]
                elif cname in ("fseek", "fseeko", "_fseeki64", "rewind") and ex.args:
                    cap = FileCap.SEEK
                    farg = ex.args[0]
                elif cname in ("ftell", "ftello", "_ftelli64") and ex.args:
                    cap = FileCap.TELL
                    farg = ex.args[0]
                elif cname == "feof" and ex.args:
                    cap = FileCap.EOF_CHECK
                    farg = ex.args[0]
                elif cname in ("ferror", "clearerr") and ex.args:
                    cap = FileCap.ERR_CHECK
                    farg = ex.args[0]
                elif cname == "fclose" and ex.args:
                    cap = FileCap.CLOSE
                    farg = ex.args[0]

                if cap is not None and farg is not None:
                    vname, was_file_cast = _extract_file_ident(farg)
                    if vname is not None:
                        key = f"{fn.name}.{vname}"
                        res.caps[key].add(cap)
                        if was_file_cast and vname in param_names and key not in res.origins:
                            res.origins[key].add(FileOrigin.PARAM_EXTERNAL)
    return res


# ---------------------------------------------------------------------------
# Patch 6: Field-Sensitive Andersen Points-To Analysis (Python int bitsets)
# ---------------------------------------------------------------------------


@dataclass
class AndersenResult:
    """Maps AST variable / field node names to resolved sets of target function names."""

    fn_targets: Dict[str, Set[str]] = field(default_factory=lambda: defaultdict(set))
    field_targets: Dict[str, Set[str]] = field(default_factory=lambda: defaultdict(set))
    struct_field_targets: Dict[Tuple[str, str], Set[str]] = field(default_factory=lambda: defaultdict(set))
    null_nodes: Set[str] = field(default_factory=set)

    def targets_for_field(self, field_name: str) -> Set[str]:
        return set(self.field_targets.get(field_name, set()))

    def targets_for_var(self, fn_name: str, var_name: str) -> Set[str]:
        return set(self.fn_targets.get(f"var:{fn_name}.{var_name}", set()))

    def targets_for_struct_field(self, struct_name: str, field_name: str) -> Set[str]:
        return set(self.struct_field_targets.get((struct_name, field_name), set()))


def run_field_sensitive_andersen(unit: CLiftUnit) -> AndersenResult:
    """Field-sensitive Andersen inclusion solver using Python `int` bitvectors.

    Bit 0 is reserved for NULL. Bits 1..K encode known TU functions whose address is assigned
    or passed into variables, return values, or struct fields (including struct-copy
    assignments such as `s->io = *clbk`, nested struct copies, and ternary/cast flows).
    """
    all_fn_names: Set[str] = {fn.name for fn in unit.functions}
    fn_to_bit: Dict[str, int] = {}
    bit_to_fn: Dict[int, str] = {}
    next_bit = 1

    def get_fn_bit(name: str) -> int:
        nonlocal next_bit
        b = fn_to_bit.get(name)
        if b is None:
            b = 1 << next_bit
            fn_to_bit[name] = b
            bit_to_fn[b] = name
            next_bit += 1
        return b

    pts: Dict[str, int] = defaultdict(int)
    edges: Dict[str, Set[str]] = defaultdict(set)

    structs_by_name = {s.name: s for s in unit.structs if not s.is_forward}
    for s in unit.structs:
        if s.name not in structs_by_name:
            structs_by_name[s.name] = s
    funcs_by_name = {f.name: f for f in unit.functions}
    global_types: Dict[str, CType] = {gv.name: gv.type for gv in unit.globals}

    def _extract_fn_ref(e: Optional[CExpr]) -> Optional[str]:
        if e is None:
            return None
        if isinstance(e, CIdent) and e.name in all_fn_names:
            return e.name
        if isinstance(e, CUnaryOp) and e.op == "&" and isinstance(e.operand, CIdent) and e.operand.name in all_fn_names:
            return e.operand.name
        if isinstance(e, CCast):
            return _extract_fn_ref(e.expr)
        return None

    def _is_null(e: Optional[CExpr]) -> bool:
        if e is None:
            return False
        if isinstance(e, CIdent) and e.name == "NULL":
            return True
        if isinstance(e, CCast) and e.target_type.is_pointer:
            if isinstance(e.expr, CIntLit) and e.expr.value == 0:
                return True
            return _is_null(e.expr)
        return False

    def _infer_expr_ctype(expr: Optional[CExpr], local_types: Dict[str, CType]) -> Optional[CType]:
        if expr is None:
            return None
        if isinstance(expr, CIdent):
            return local_types.get(expr.name) or global_types.get(expr.name)
        if isinstance(expr, CCast):
            tt = expr.target_type
            if tt.kind == "struct" and tt.name:
                return tt
            inner = _infer_expr_ctype(expr.expr, local_types)
            return inner if inner is not None else tt
        if isinstance(expr, CUnaryOp):
            inner = _infer_expr_ctype(expr.operand, local_types)
            if inner is None:
                return None
            if expr.op == "*" and inner.ptr_depth > 0:
                return CType(
                    kind=inner.kind,
                    bit_width=inner.bit_width,
                    is_signed=inner.is_signed,
                    ptr_depth=inner.ptr_depth - 1,
                    name=inner.name,
                    inline_fields=inner.inline_fields,
                    params=inner.params,
                    ret=inner.ret,
                    is_variadic=inner.is_variadic,
                    c_name=inner.c_name,
                )
            if expr.op == "&":
                return inner.with_ptr()
            return inner
        if isinstance(expr, CMember):
            base_ty = _infer_expr_ctype(expr.base, local_types)
            if base_ty is not None and base_ty.kind == "struct" and base_ty.name in structs_by_name:
                st_decl = structs_by_name[base_ty.name]
                for f in st_decl.fields:
                    if f.name == expr.field:
                        return f.type
            return None
        if isinstance(expr, CCall) and isinstance(expr.callee, CIdent) and expr.callee.name in funcs_by_name:
            return funcs_by_name[expr.callee.name].ret_type
        if isinstance(expr, CTernary):
            return _infer_expr_ctype(expr.then_expr, local_types) or _infer_expr_ctype(expr.else_expr, local_types)
        return None

    def _var_node(fn_scope: str, name: str, local_types: Dict[str, CType]) -> str:
        if name not in local_types and name in global_types:
            return f"var:__global__.{name}"
        return f"var:{fn_scope}.{name}"

    def _nodes_for_lvalue(fn_name: str, e: CExpr, local_types: Dict[str, CType]) -> List[str]:
        if isinstance(e, CIdent):
            return [_var_node(fn_name, e.name, local_types)]
        if isinstance(e, CMember):
            nodes = [f"fld:{e.field}"]
            base_ty = _infer_expr_ctype(e.base, local_types)
            if base_ty is not None and base_ty.kind == "struct" and base_ty.name:
                nodes.append(f"sf:{base_ty.name}.{e.field}")
            return nodes
        if isinstance(e, (CUnaryOp, CCast)) and (isinstance(e, CCast) or e.op == "*"):
            inner = e.expr if isinstance(e, CCast) else e.operand
            return _nodes_for_lvalue(fn_name, inner, local_types)
        if isinstance(e, CIndex):
            return _nodes_for_lvalue(fn_name, e.base, local_types)
        return []

    def _wire_expr_to_nodes(
        fn_scope: str,
        expr: Optional[CExpr],
        dsts: Sequence[str],
        local_types: Dict[str, CType],
    ) -> None:
        if expr is None or not dsts:
            return
        fn_ref = _extract_fn_ref(expr)
        if fn_ref is not None:
            b = get_fn_bit(fn_ref)
            for d in dsts:
                pts[d] |= b
            return
        if _is_null(expr):
            for d in dsts:
                pts[d] |= 1
            return
        if isinstance(expr, CIdent):
            src = _var_node(fn_scope, expr.name, local_types)
            for d in dsts:
                edges[src].add(d)
        elif isinstance(expr, CMember):
            src_fld = f"fld:{expr.field}"
            for d in dsts:
                edges[src_fld].add(d)
            base_ty = _infer_expr_ctype(expr.base, local_types)
            if base_ty is not None and base_ty.kind == "struct" and base_ty.name:
                src_sf = f"sf:{base_ty.name}.{expr.field}"
                for d in dsts:
                    edges[src_sf].add(d)
        elif isinstance(expr, CUnaryOp) and expr.op in ("*", "&"):
            _wire_expr_to_nodes(fn_scope, expr.operand, dsts, local_types)
        elif isinstance(expr, CCast):
            _wire_expr_to_nodes(fn_scope, expr.expr, dsts, local_types)
        elif isinstance(expr, CTernary):
            _wire_expr_to_nodes(fn_scope, expr.then_expr, dsts, local_types)
            _wire_expr_to_nodes(fn_scope, expr.else_expr, dsts, local_types)
        elif isinstance(expr, CCall) and isinstance(ex_callee := expr.callee, CIdent) and ex_callee.name in funcs_by_name:
            src_ret = f"ret:{ex_callee.name}"
            for d in dsts:
                edges[src_ret].add(d)
        elif isinstance(expr, CIndex):
            _wire_expr_to_nodes(fn_scope, expr.base, dsts, local_types)

    def _expr_prefix_node(fn_scope: str, expr: Optional[CExpr], local_types: Dict[str, CType]) -> Optional[str]:
        if expr is None:
            return None
        if isinstance(expr, CIdent):
            return _var_node(fn_scope, expr.name, local_types)
        if isinstance(expr, (CCast, CUnaryOp)) and (isinstance(expr, CCast) or expr.op in ("*", "&")):
            inner = expr.expr if isinstance(expr, CCast) else expr.operand
            return _expr_prefix_node(fn_scope, inner, local_types)
        if isinstance(expr, CMember):
            base_p = _expr_prefix_node(fn_scope, expr.base, local_types)
            if base_p is not None:
                return f"{base_p}.{expr.field}"
            return f"fld:{expr.field}"
        return None

    def _propagate_struct_copy(
        fn_scope: str,
        st_name: str,
        dst_prefix: Optional[str],
        src_prefix: Optional[str],
        seen: Optional[Set[str]] = None,
    ) -> None:
        if st_name not in structs_by_name:
            return
        if seen is None:
            seen = set()
        if st_name in seen:
            return
        seen.add(st_name)
        st_decl = structs_by_name[st_name]
        for f in st_decl.fields:
            if f.type.kind == "struct" and f.type.ptr_depth == 0 and f.type.name:
                sub_dst = f"{dst_prefix}.{f.name}" if dst_prefix else None
                sub_src = f"{src_prefix}.{f.name}" if src_prefix else None
                _propagate_struct_copy(fn_scope, f.type.name, sub_dst, sub_src, seen)
            else:
                sf_node = f"sf:{st_name}.{f.name}"
                fld_node = f"fld:{f.name}"
                edges[sf_node].add(fld_node)
                if src_prefix and dst_prefix and src_prefix != dst_prefix:
                    s_n = f"{src_prefix}.{f.name}"
                    d_n = f"{dst_prefix}.{f.name}"
                    edges[s_n].add(d_n)
                    edges[s_n].add(sf_node)
                    edges[s_n].add(fld_node)
                    edges[sf_node].add(d_n)

    def _record_struct_init(
        fn_scope: str,
        st_name: Optional[str],
        init: CInitList,
        local_types: Dict[str, CType],
        prefix: Optional[str] = None,
    ) -> None:
        if not st_name or st_name not in structs_by_name:
            return
        st_decl = structs_by_name[st_name]
        pos = 0
        for idx, val in enumerate(init.items):
            desig = init.designators[idx] if idx < len(init.designators) else None
            fld_obj = None
            if desig and desig.startswith("."):
                fname = desig[1:].split(".", 1)[0].split("[", 1)[0]
                for fi, f in enumerate(st_decl.fields):
                    if f.name == fname:
                        fld_obj = f
                        pos = fi + 1
                        break
            elif pos < len(st_decl.fields):
                fld_obj = st_decl.fields[pos]
                pos += 1
            if fld_obj is None:
                continue
            sub_prefix = f"{prefix}.{fld_obj.name}" if prefix else None
            if isinstance(val, CInitList) and fld_obj.type.kind == "struct" and fld_obj.type.name:
                _record_struct_init(fn_scope, fld_obj.type.name, val, local_types, sub_prefix)
            elif fld_obj.type.kind == "struct" and fld_obj.type.ptr_depth == 0 and fld_obj.type.name:
                src_p = _expr_prefix_node(fn_scope, val, local_types)
                _propagate_struct_copy(fn_scope, fld_obj.type.name, sub_prefix, src_p)
            else:
                dsts = [f"fld:{fld_obj.name}", f"sf:{st_name}.{fld_obj.name}"]
                if sub_prefix:
                    dsts.append(sub_prefix)
                _wire_expr_to_nodes(fn_scope, val, dsts, local_types)

    for gv in unit.globals:
        if isinstance(gv.init, CInitList) and gv.type.kind == "struct":
            _record_struct_init("__global__", gv.type.name, gv.init, {}, f"var:__global__.{gv.name}")
        elif gv.init is not None:
            _wire_expr_to_nodes("__global__", gv.init, [f"var:__global__.{gv.name}"], {})

    for fn in unit.functions:
        if fn.body is None:
            continue
        local_types: Dict[str, CType] = {p.name: p.type for p in fn.params}
        for st in _walk_stmts_local(fn.body):
            if isinstance(st, CVarDecl):
                local_types[st.name] = st.type

        for st in _walk_stmts_local(fn.body):
            if isinstance(st, CVarDecl) and st.init is not None:
                if isinstance(st.init, CInitList) and st.type.kind == "struct":
                    _record_struct_init(fn.name, st.type.name, st.init, local_types, f"var:{fn.name}.{st.name}")
                else:
                    _wire_expr_to_nodes(fn.name, st.init, [f"var:{fn.name}.{st.name}"], local_types)
                    if st.type.kind == "struct" and st.type.ptr_depth == 0 and st.type.name:
                        src_p = _expr_prefix_node(fn.name, st.init, local_types)
                        _propagate_struct_copy(fn.name, st.type.name, f"var:{fn.name}.{st.name}", src_p)
            elif isinstance(st, CReturn) and st.value is not None:
                _wire_expr_to_nodes(fn.name, st.value, [f"ret:{fn.name}"], local_types)

        for ex in _walk_exprs_in_stmt(fn.body):
            if isinstance(ex, CAssign) and ex.op == "=":
                dsts = _nodes_for_lvalue(fn.name, ex.target, local_types)
                tgt_ty = _infer_expr_ctype(ex.target, local_types)
                src_ty = _infer_expr_ctype(ex.value, local_types)
                st_ty = tgt_ty if (tgt_ty is not None and tgt_ty.kind == "struct" and tgt_ty.ptr_depth == 0) else src_ty
                if isinstance(ex.value, CInitList) and st_ty is not None and st_ty.kind == "struct" and st_ty.name:
                    _record_struct_init(
                        fn.name,
                        st_ty.name,
                        ex.value,
                        local_types,
                        _expr_prefix_node(fn.name, ex.target, local_types),
                    )
                else:
                    if dsts:
                        _wire_expr_to_nodes(fn.name, ex.value, dsts, local_types)
                    if st_ty is not None and st_ty.kind == "struct" and st_ty.ptr_depth == 0 and st_ty.name:
                        dst_p = _expr_prefix_node(fn.name, ex.target, local_types)
                        if isinstance(ex.value, CTernary):
                            _propagate_struct_copy(fn.name, st_ty.name, dst_p, _expr_prefix_node(fn.name, ex.value.then_expr, local_types))
                            _propagate_struct_copy(fn.name, st_ty.name, dst_p, _expr_prefix_node(fn.name, ex.value.else_expr, local_types))
                        else:
                            _propagate_struct_copy(fn.name, st_ty.name, dst_p, _expr_prefix_node(fn.name, ex.value, local_types))
            elif isinstance(ex, CCall) and isinstance(ex.callee, CIdent) and ex.callee.name in funcs_by_name:
                callee = funcs_by_name[ex.callee.name]
                for ai, arg in enumerate(ex.args):
                    if ai < len(callee.params):
                        param = callee.params[ai]
                        _wire_expr_to_nodes(fn.name, arg, [f"var:{callee.name}.{param.name}"], local_types)

    # Fixpoint propagation (inclusion edges: pts[u] ⊆ pts[v])
    changed = True
    while changed:
        changed = False
        for u, nbrs in edges.items():
            pu = pts.get(u, 0)
            if not pu:
                continue
            for v in nbrs:
                new_pv = pts[v] | pu
                if new_pv != pts[v]:
                    pts[v] = new_pv
                    changed = True

    res = AndersenResult()
    for node, mask in pts.items():
        if mask & 1:
            res.null_nodes.add(node)
        fn_mask = mask & ~1
        if not fn_mask:
            continue
        names: Set[str] = set()
        m = fn_mask
        while m:
            lsb = m & -m
            fn_nm = bit_to_fn.get(lsb)
            if fn_nm is not None:
                names.add(fn_nm)
            m ^= lsb
        if node.startswith("fld:"):
            res.field_targets[node[4:]].update(names)
        elif node.startswith("sf:"):
            rest = node[3:]
            if "." in rest:
                st_nm, fld_nm = rest.split(".", 1)
                res.struct_field_targets[(st_nm, fld_nm)].update(names)
                res.field_targets[fld_nm].update(names)
        else:
            res.fn_targets[node].update(names)
    return res


# ---------------------------------------------------------------------------
# Witness-Validated Little-Endian Byte-Load Merge (`byte_load_opt`, Blood)
# ---------------------------------------------------------------------------


def _bl_match_lane(expr: CExpr) -> Optional[Tuple[int, str, Optional[str], int]]:
    """Match `((uint{32,64}_t)buf[idx]) << (8*k)` (or unshifted `k=0`).

    Returns `(lane_k, buf_name, base_var_or_none, const_offset)` or `None`.
    """
    k = 0
    inner: CExpr = expr
    if isinstance(expr, CBinOp) and expr.op == "<<":
        if not isinstance(expr.right, CIntLit):
            return None
        sh = int(expr.right.value)
        if sh < 8 or sh % 8 != 0 or sh > 56:
            return None
        k = sh // 8
        inner = expr.left

    # Unwrap integer cast(s) around `buf[idx]`
    while isinstance(inner, CCast) and inner.target_type.is_integer:
        inner = inner.expr
    if not isinstance(inner, CIndex) or not isinstance(inner.base, CIdent):
        return None
    buf_name = inner.base.name
    idx = inner.index
    if isinstance(idx, CIntLit):
        return (k, buf_name, None, int(idx.value))
    if isinstance(idx, CIdent):
        return (k, buf_name, idx.name, 0)
    if isinstance(idx, CBinOp) and idx.op == "+":
        if isinstance(idx.left, CIdent) and isinstance(idx.right, CIntLit):
            return (k, buf_name, idx.left.name, int(idx.right.value))
        if isinstance(idx.right, CIdent) and isinstance(idx.left, CIntLit):
            return (k, buf_name, idx.right.name, int(idx.left.value))
    return None


def _try_fold_c_bitor_le(expr: CBinOp) -> Optional[CCall]:
    if expr.op != "|":
        return None
    lanes: List[CExpr] = []
    stack: List[CExpr] = [expr]
    while stack:
        cur = stack.pop()
        if isinstance(cur, CBinOp) and cur.op == "|":
            stack.append(cur.right)
            stack.append(cur.left)
        else:
            lanes.append(cur)
            if len(lanes) > 8:
                return None
    width = len(lanes)
    if width not in (4, 8):
        return None

    buf_name: Optional[str] = None
    base_var: Optional[str] = None
    saw_base = False
    offsets: Dict[int, int] = {}
    for le in lanes:
        m = _bl_match_lane(le)
        if m is None:
            return None
        k, bn, bv, off = m
        if k < 0 or k >= width or k in offsets:
            return None
        if buf_name is None:
            buf_name = bn
        elif bn != buf_name:
            return None
        if not saw_base:
            saw_base = True
            base_var = bv
        elif bv != base_var:
            return None
        offsets[k] = off

    if len(offsets) != width or buf_name is None:
        return None
    min_off = offsets[0]
    if any(offsets[k] != min_off + k for k in range(width)):
        return None

    helper = "zc_rt_read_u32_le_u" if width == 4 else "zc_rt_read_u64_le_u"
    if base_var is None:
        idx_expr: CExpr = CIntLit(value=min_off, span=expr.span)
    elif min_off == 0:
        idx_expr = CIdent(name=base_var, span=expr.span)
    else:
        idx_expr = CBinOp(
            op="+",
            left=CIdent(name=base_var, span=expr.span),
            right=CIntLit(value=min_off, span=expr.span),
            span=expr.span,
        )
    ptr_expr = CUnaryOp(
        op="&",
        operand=CIndex(
            base=CIdent(name=buf_name, span=expr.span),
            index=idx_expr,
            span=expr.span,
        ),
        is_postfix=False,
        span=expr.span,
    )
    return CCall(
        callee=CIdent(name=helper, span=expr.span),
        args=(ptr_expr,),
        span=expr.span,
    )


def fold_c_byte_loads_le(unit: CLiftUnit) -> Tuple[CLiftUnit, int]:
    """Fold 4/8-byte little-endian `|` shift-or byte-load trees into `zc_rt_read_u{32,64}_le_u`.

    Uses a zero-allocation prefilter (`|` count >= 3) per function and returns `(unit, fold_count)`.
    """
    from dataclasses import replace

    total_folds = 0

    def _rw_expr(e: Optional[CExpr]) -> Optional[CExpr]:
        nonlocal total_folds
        if e is None:
            return None
        if isinstance(e, CBinOp):
            if e.op == "|":
                folded = _try_fold_c_bitor_le(e)
                if folded is not None:
                    total_folds += 1
                    return folded
            nl = _rw_expr(e.left)
            nr = _rw_expr(e.right)
            if nl is e.left and nr is e.right:
                return e
            assert nl is not None and nr is not None
            return replace(e, left=nl, right=nr)
        if isinstance(e, CUnaryOp):
            no = _rw_expr(e.operand)
            return e if no is e.operand else replace(e, operand=no)  # type: ignore[arg-type]
        if isinstance(e, CCast):
            ne = _rw_expr(e.expr)
            return e if ne is e.expr else replace(e, expr=ne)  # type: ignore[arg-type]
        if isinstance(e, CCall):
            nc = _rw_expr(e.callee)
            nargs = tuple(_rw_expr(a) for a in e.args)
            if nc is e.callee and all(na is a for na, a in zip(nargs, e.args)):
                return e
            return replace(e, callee=nc, args=nargs)  # type: ignore[arg-type]
        if isinstance(e, CIndex):
            nb = _rw_expr(e.base)
            ni = _rw_expr(e.index)
            if nb is e.base and ni is e.index:
                return e
            return replace(e, base=nb, index=ni)  # type: ignore[arg-type]
        if isinstance(e, CMember):
            nb = _rw_expr(e.base)
            return e if nb is e.base else replace(e, base=nb)  # type: ignore[arg-type]
        if isinstance(e, CTernary):
            nc = _rw_expr(e.cond)
            nt = _rw_expr(e.then_expr)
            ne = _rw_expr(e.else_expr)
            if nc is e.cond and nt is e.then_expr and ne is e.else_expr:
                return e
            return replace(e, cond=nc, then_expr=nt, else_expr=ne)  # type: ignore[arg-type]
        if isinstance(e, CAssign):
            nt = _rw_expr(e.target)
            nv = _rw_expr(e.value)
            if nt is e.target and nv is e.value:
                return e
            return replace(e, target=nt, value=nv)  # type: ignore[arg-type]
        if isinstance(e, CInitList):
            nitems = tuple(_rw_expr(it) for it in e.items)
            if all(ni is it for ni, it in zip(nitems, e.items)):
                return e
            return replace(e, items=nitems)  # type: ignore[arg-type]
        return e

    def _rw_stmt(st: CStmt) -> CStmt:
        if isinstance(st, CBlock):
            ns = tuple(_rw_stmt(s) for s in st.stmts)
            return st if all(a is b for a, b in zip(ns, st.stmts)) else replace(st, stmts=ns)
        if isinstance(st, CIf):
            nc = _rw_expr(st.cond)
            nt = _rw_stmt(st.then_branch)
            ne = _rw_stmt(st.else_branch) if st.else_branch is not None else None
            if nc is st.cond and nt is st.then_branch and ne is st.else_branch:
                return st
            return replace(st, cond=nc, then_branch=nt, else_branch=ne)  # type: ignore[arg-type]
        if isinstance(st, CFor):
            if isinstance(st.init, CStmt):
                ninit: object = _rw_stmt(st.init)
            else:
                ninit = _rw_expr(st.init)
            nc = _rw_expr(st.cond)
            nst = _rw_expr(st.step)
            nb = _rw_stmt(st.body)
            if ninit is st.init and nc is st.cond and nst is st.step and nb is st.body:
                return st
            return replace(st, init=ninit, cond=nc, step=nst, body=nb)  # type: ignore[arg-type]
        if isinstance(st, (CWhile, CDoWhile)):
            nc = _rw_expr(st.cond)
            nb = _rw_stmt(st.body)
            if nc is st.cond and nb is st.body:
                return st
            return replace(st, cond=nc, body=nb)  # type: ignore[arg-type]
        if isinstance(st, CSwitch):
            ne = _rw_expr(st.expr)
            ncases = tuple(_rw_stmt(c) for c in st.cases)
            nbody = _rw_stmt(st.body) if st.body is not None else None
            if ne is st.expr and all(a is b for a, b in zip(ncases, st.cases)) and nbody is st.body:
                return st
            return replace(st, expr=ne, cases=ncases, body=nbody)  # type: ignore[arg-type]
        if isinstance(st, CCase):
            nv = _rw_expr(st.value)
            ns = tuple(_rw_stmt(s) for s in st.stmts)
            if nv is st.value and all(a is b for a, b in zip(ns, st.stmts)):
                return st
            return replace(st, value=nv, stmts=ns)  # type: ignore[arg-type]
        if isinstance(st, CLabel):
            ns = _rw_stmt(st.stmt)
            return st if ns is st.stmt else replace(st, stmt=ns)
        if isinstance(st, CVarDecl):
            ni = _rw_expr(st.init)
            return st if ni is st.init else replace(st, init=ni)
        if isinstance(st, CAssign):
            nt = _rw_expr(st.target)
            nv = _rw_expr(st.value)
            if nt is st.target and nv is st.value:
                return st
            return replace(st, target=nt, value=nv)  # type: ignore[arg-type]
        if isinstance(st, CExprStmt):
            ne = _rw_expr(st.expr)
            return st if ne is st.expr else replace(st, expr=ne)  # type: ignore[arg-type]
        if isinstance(st, CReturn):
            nv = _rw_expr(st.value)
            return st if nv is st.value else replace(st, value=nv)
        return st

    new_funcs: List[CFuncDecl] = []
    changed_any = False
    for fn in unit.functions:
        if fn.body is None:
            new_funcs.append(fn)
            continue
        # Zero-alloc prefilter (Blood `qo_has_byte_load_candidate` analogue)
        or_count = 0
        for st in _walk_stmts_local(fn.body):
            for ex in _walk_exprs_in_stmt(st):
                if isinstance(ex, CBinOp) and ex.op == "|":
                    or_count += 1
                    if or_count >= 3:
                        break
            if or_count >= 3:
                break
        if or_count < 3:
            new_funcs.append(fn)
            continue
        new_body = _rw_stmt(fn.body)
        if new_body is fn.body:
            new_funcs.append(fn)
        else:
            changed_any = True
            new_funcs.append(replace(fn, body=new_body))  # type: ignore[arg-type]

    if not changed_any:
        return unit, total_folds
    return replace(unit, functions=tuple(new_funcs)), total_folds
