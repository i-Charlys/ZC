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
    CAssign,
    CBinOp,
    CBlock,
    CCall,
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
    CLabel,
    CLiftUnit,
    CMember,
    CReturn,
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


def classify_allocator_vtables(unit: CLiftUnit) -> Set[str]:
    """Detect allocator vtable structs (`cJSON_Hooks`, `yyjson_alc`, `drwav_allocation_callbacks`, ...)."""
    found: Set[str] = set()
    for st in unit.structs:
        if st.is_forward or not st.fields:
            continue
        fn_fields = [f for f in st.fields if f.type.is_fn_ptr]
        if not fn_fields:
            continue
        is_vtable = True
        for f in fn_fields:
            kind = classify_allocator_field(f.name)
            if kind is None or not _is_allocator_slot_signature(kind, f.type):
                is_vtable = False
                break
        if is_vtable:
            found.add(st.name)
    return found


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
        for c in stmt.cases:
            for s in c.stmts:
                yield from _walk_stmts_local(s)
    elif isinstance(stmt, CLabel) and stmt.stmt is not None:
        yield from _walk_stmts_local(stmt.stmt)


def _walk_exprs_in_expr_local(expr: Optional[CExpr]) -> Iterable[CExpr]:
    if expr is None:
        return
    yield expr
    if isinstance(expr, CCast):
        yield from _walk_exprs_in_expr_local(expr.expr)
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


def analyze_stdio_origins(unit: CLiftUnit) -> FileAnalysisResult:
    """Forcrat-inspired origin & capability analysis across the TU."""
    res = FileAnalysisResult()
    for fn in unit.functions:
        if fn.body is None:
            continue
        for st in _walk_stmts_local(fn.body):
            if isinstance(st, CVarDecl) and isinstance(st.init, CCall) and isinstance(st.init.callee, CIdent):
                if st.init.callee.name == "fopen" and len(st.init.args) >= 2:
                    mode_e = st.init.args[1]
                    key = f"{fn.name}.{st.name}"
                    if isinstance(mode_e, CStrLit) and mode_e.value in ("r", "rb"):
                        res.origins[key].add(FileOrigin.FOPEN_RO)
                    elif isinstance(mode_e, CStrLit) and mode_e.value in ("w", "wb"):
                        res.origins[key].add(FileOrigin.FOPEN_WO)
                    else:
                        res.origins[key].add(FileOrigin.UNSUPPORTED)
            elif isinstance(st, CExprStmt) and isinstance(st.expr, CCall) and isinstance(st.expr.callee, CIdent):
                cname = st.expr.callee.name
                if cname in ("fread", "fgetc", "getc") and st.expr.args:
                    arg = st.expr.args[-1]
                    if isinstance(arg, CIdent):
                        res.caps[f"{fn.name}.{arg.name}"].add(FileCap.READ)
                elif cname == "ungetc" and len(st.expr.args) >= 2 and isinstance(st.expr.args[1], CIdent):
                    res.caps[f"{fn.name}.{st.expr.args[1].name}"].add(FileCap.UNGETC)
                elif cname == "fwrite" and st.expr.args and isinstance(st.expr.args[-1], CIdent):
                    res.caps[f"{fn.name}.{st.expr.args[-1].name}"].add(FileCap.WRITE)
                elif cname in ("fseek", "fseeko", "_fseeki64") and st.expr.args and isinstance(st.expr.args[0], CIdent):
                    res.caps[f"{fn.name}.{st.expr.args[0].name}"].add(FileCap.SEEK)
                elif cname in ("ftell", "ftello", "_ftelli64") and st.expr.args and isinstance(st.expr.args[0], CIdent):
                    res.caps[f"{fn.name}.{st.expr.args[0].name}"].add(FileCap.TELL)
                elif cname == "feof" and st.expr.args and isinstance(st.expr.args[0], CIdent):
                    res.caps[f"{fn.name}.{st.expr.args[0].name}"].add(FileCap.EOF_CHECK)
                elif cname == "ferror" and st.expr.args and isinstance(st.expr.args[0], CIdent):
                    res.caps[f"{fn.name}.{st.expr.args[0].name}"].add(FileCap.ERR_CHECK)
                elif cname == "fclose" and st.expr.args and isinstance(st.expr.args[0], CIdent):
                    res.caps[f"{fn.name}.{st.expr.args[0].name}"].add(FileCap.CLOSE)
    return res


# ---------------------------------------------------------------------------
# Patch 6: Field-Sensitive Andersen Points-To Analysis (Python int bitsets)
# ---------------------------------------------------------------------------


@dataclass
class AndersenResult:
    """Maps AST variable / field node names to resolved sets of target function names."""

    fn_targets: Dict[str, Set[str]] = field(default_factory=lambda: defaultdict(set))
    field_targets: Dict[str, Set[str]] = field(default_factory=lambda: defaultdict(set))
    null_nodes: Set[str] = field(default_factory=set)

    def targets_for_field(self, field_name: str) -> Set[str]:
        return set(self.field_targets.get(field_name, set()))


def run_field_sensitive_andersen(unit: CLiftUnit) -> AndersenResult:
    """Lightweight field-sensitive Andersen inclusion solver using Python `int` bitvectors.

    Bit 0 is reserved for NULL. Bits 1..K encode known TU functions whose address is assigned
    or passed into variables or struct fields.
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
            return _is_null(e.expr)
        return False

    def _node_for_lvalue(fn_name: str, e: CExpr) -> Optional[str]:
        if isinstance(e, CIdent):
            return f"var:{fn_name}.{e.name}"
        if isinstance(e, CMember):
            return f"fld:{e.field}"
        return None

    structs_by_name = {s.name: s for s in unit.structs}
    funcs_by_name = {f.name: f for f in unit.functions}

    def _wire_expr_to_node(fn_scope: str, expr: Optional[CExpr], dst: str) -> None:
        if expr is None:
            return
        fn_ref = _extract_fn_ref(expr)
        if fn_ref is not None:
            pts[dst] |= get_fn_bit(fn_ref)
        elif _is_null(expr):
            pts[dst] |= 1
        elif isinstance(expr, CIdent):
            edges[f"var:{fn_scope}.{expr.name}"].add(dst)
        elif isinstance(expr, CMember):
            edges[f"fld:{expr.field}"].add(dst)

    def _record_struct_init(fn_scope: str, st_name: Optional[str], init: CInitList) -> None:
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
            if isinstance(val, CInitList) and fld_obj.type.kind == "struct":
                _record_struct_init(fn_scope, fld_obj.type.name, val)
            else:
                _wire_expr_to_node(fn_scope, val, f"fld:{fld_obj.name}")

    for gv in unit.globals:
        if isinstance(gv.init, CInitList) and gv.type.kind == "struct":
            _record_struct_init("__global__", gv.type.name, gv.init)
        elif gv.init is not None:
            _wire_expr_to_node("__global__", gv.init, f"var:__global__.{gv.name}")

    for fn in unit.functions:
        if fn.body is None:
            continue
        for st in _walk_stmts_local(fn.body):
            if isinstance(st, CVarDecl) and st.init is not None:
                if isinstance(st.init, CInitList) and st.type.kind == "struct":
                    _record_struct_init(fn.name, st.type.name, st.init)
                else:
                    _wire_expr_to_node(fn.name, st.init, f"var:{fn.name}.{st.name}")
            elif isinstance(st, CExprStmt) and isinstance(st.expr, CAssign) and st.expr.op == "=":
                dst = _node_for_lvalue(fn.name, st.expr.target)
                if dst is not None:
                    _wire_expr_to_node(fn.name, st.expr.value, dst)
        for ex in _walk_exprs_in_stmt(fn.body):
            if isinstance(ex, CCall) and isinstance(ex.callee, CIdent) and ex.callee.name in funcs_by_name:
                callee = funcs_by_name[ex.callee.name]
                for ai, arg in enumerate(ex.args):
                    if ai < len(callee.params):
                        _wire_expr_to_node(fn.name, arg, f"var:{callee.name}.{callee.params[ai].name}")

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
        else:
            res.fn_targets[node].update(names)
    return res
