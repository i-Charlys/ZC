"""Typedef-aware, ZERO-FLOAT C11/GNU C frontend parser for `zc lift` (Phase 9A).

Pure Python standard library only. Strictly enforces the zero-float policy:
- Zero float literals, zero `float()` calls, and zero `/` true-division operators.
- Exact `int` arithmetic for all integer constant evaluation, array lengths, and bit widths.

Features:
1. Pre-strip `#define` pure integer/hex/bitshift macro constant harvester (`harvest_macro_constants`).
2. Optional `gcc -E` preprocessing (`preprocess=True`) with GCC system-header linemarker filtering,
   plus optional Clang JSON AST importer (`parse_c_clang_json` / `parse_c_with_clang_ast`).
3. Direct standalone C11 parsing (`preprocess=False`) with pre-seeded `<stdint.h>`, `<stddef.h>`,
   `<stdbool.h>`, `<stdlib.h>`, `<string.h>`, `<stdio.h>`, `<inttypes.h>` types and macros.
4. Scoped typedef table with accurate C11 disambiguation (`MyInt *p;` vs `x * y;`, casts vs
   multiplication, typedef shadowing).
5. Full C11 declarators (pointers, qualifiers, arrays, function pointers, nested/abstract declarators),
   nested anonymous/named structs & unions, self-referential structs, designated initializers,
   compound literals, `for`/`while`/`do-while`/`switch` with multi-case fallthrough/`goto`/`label`,
   and all C11 operators with exact precedence and associativity.
"""

from __future__ import annotations

from dataclasses import dataclass, replace
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
from typing import Callable, Dict, List, Optional, Sequence, Set, Tuple, Union

from zclang.c_lift_ast import (
    CAsmStmt,
    CAssign,
    CAddrOfLabel,
    CBinOp,
    CBuiltinChooseExpr,
    CBuiltinTypesCompatible,
    CBlock,
    CBreak,
    CCall,
    CCase,
    CCast,
    CCharLit,
    CComma,
    CContinue,
    CDoWhile,
    CEmptyStmt,
    CEnumDecl,
    CEnumItem,
    CExpr,
    CExprStmt,
    CField,
    CFloatLit,
    CFnMacro,
    subst_macro_idents,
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
    CSpan,
    CStmt,
    CStmtExpr,
    CStrLit,
    CStructDecl,
    CSwitch,
    CTernary,
    CType,
    CTypedefDecl,
    CUnaryOp,
    CUnionDecl,
    CVarDecl,
    CWhile,
)


# ---------------------------------------------------------------------------
# Parse Error
# ---------------------------------------------------------------------------


class CLiftParseError(Exception):
    """Syntax or frontend error while parsing C11 source for `zc lift`."""

    def __init__(self, message: str, *, line: int = 1, col: int = 1, filename: str = "<input>") -> None:
        self.message = message
        self.line = line
        self.col = col
        self.filename = filename
        super().__init__(f"{filename}:{line}:{col}: {message}")


# ---------------------------------------------------------------------------
# Standard C11 Pre-Seeded Typedefs & <inttypes.h> Format Macros
# ---------------------------------------------------------------------------


def default_c11_typedefs() -> Dict[str, CType]:
    """Return pre-seeded standard C11/POSIX typedefs (`<stdint.h>`, `<stddef.h>`, `<stdbool.h>`, etc.)."""
    return {
        # <stdint.h> exact-width
        "int8_t": CType.prim("i8", c_name="int8_t"),
        "uint8_t": CType.prim("u8", c_name="uint8_t"),
        "int16_t": CType.prim("i16", c_name="int16_t"),
        "uint16_t": CType.prim("u16", c_name="uint16_t"),
        "int32_t": CType.prim("i32", c_name="int32_t"),
        "uint32_t": CType.prim("u32", c_name="uint32_t"),
        "int64_t": CType.prim("i64", c_name="int64_t"),
        "uint64_t": CType.prim("u64", c_name="uint64_t"),
        # Standard x86 SIMD vector typedefs (<immintrin.h> / <emmintrin.h>)
        "__m64": CType.prim("u64", c_name="__m64"),
        "__m128": CType.prim("u128", c_name="__m128"),
        "__m128i": CType.prim("u128", c_name="__m128i"),
        "__m128d": CType.prim("u128", c_name="__m128d"),
        "__m256": CType.prim("u128", c_name="__m256"),
        "__m256i": CType.prim("u128", c_name="__m256i"),
        "__m256d": CType.prim("u128", c_name="__m256d"),
        "__m512": CType.prim("u128", c_name="__m512"),
        "__m512i": CType.prim("u128", c_name="__m512i"),
        "__m512d": CType.prim("u128", c_name="__m512d"),
        "_MM_PERM_ENUM": CType.enum("_MM_PERM_ENUM", c_name="_MM_PERM_ENUM"),
        "_MM_CMPINT_ENUM": CType.enum("_MM_CMPINT_ENUM", c_name="_MM_CMPINT_ENUM"),
        "_MM_MANTISSA_NORM_ENUM": CType.enum("_MM_MANTISSA_NORM_ENUM", c_name="_MM_MANTISSA_NORM_ENUM"),
        "_MM_MANTISSA_SIGN_ENUM": CType.enum("_MM_MANTISSA_SIGN_ENUM", c_name="_MM_MANTISSA_SIGN_ENUM"),
        # Standard ARM NEON SIMD vector typedefs (<arm_neon.h>)
        "int8x8_t": CType.prim("u64", c_name="int8x8_t"),
        "uint8x8_t": CType.prim("u64", c_name="uint8x8_t"),
        "int16x4_t": CType.prim("u64", c_name="int16x4_t"),
        "uint16x4_t": CType.prim("u64", c_name="uint16x4_t"),
        "int32x2_t": CType.prim("u64", c_name="int32x2_t"),
        "uint32x2_t": CType.prim("u64", c_name="uint32x2_t"),
        "int64x1_t": CType.prim("i64", c_name="int64x1_t"),
        "uint64x1_t": CType.prim("u64", c_name="uint64x1_t"),
        "float32x2_t": CType.prim("u64", c_name="float32x2_t"),
        "int8x16_t": CType.prim("u128", c_name="int8x16_t"),
        "uint8x16_t": CType.prim("u128", c_name="uint8x16_t"),
        "int16x8_t": CType.prim("u128", c_name="int16x8_t"),
        "uint16x8_t": CType.prim("u128", c_name="uint16x8_t"),
        "int32x4_t": CType.prim("u128", c_name="int32x4_t"),
        "uint32x4_t": CType.prim("u128", c_name="uint32x4_t"),
        "int64x2_t": CType.prim("u128", c_name="int64x2_t"),
        "uint64x2_t": CType.prim("u128", c_name="uint64x2_t"),
        "float32x4_t": CType.prim("u128", c_name="float32x4_t"),
        "float64x2_t": CType.prim("u128", c_name="float64x2_t"),
        "int8x8x2_t": CType.struct("int8x8x2_t", c_name="int8x8x2_t"),
        "uint8x8x2_t": CType.struct("uint8x8x2_t", c_name="uint8x8x2_t"),
        "uint8x8x4_t": CType.struct("uint8x8x4_t", c_name="uint8x8x4_t"),
        "int16x4x2_t": CType.struct("int16x4x2_t", c_name="int16x4x2_t"),
        "uint16x4x2_t": CType.struct("uint16x4x2_t", c_name="uint16x4x2_t"),
        "int16x8x2_t": CType.struct("int16x8x2_t", c_name="int16x8x2_t"),
        "uint16x8x2_t": CType.struct("uint16x8x2_t", c_name="uint16x8x2_t"),
        "int32x2x2_t": CType.struct("int32x2x2_t", c_name="int32x2x2_t"),
        "uint32x2x2_t": CType.struct("uint32x2x2_t", c_name="uint32x2x2_t"),
        "int32x4x2_t": CType.struct("int32x4x2_t", c_name="int32x4x2_t"),
        "uint32x4x2_t": CType.struct("uint32x4x2_t", c_name="uint32x4x2_t"),
        "float32x4x2_t": CType.struct("float32x4x2_t", c_name="float32x4x2_t"),
        # Standard ARM SVE SIMD vector typedefs (<arm_sve.h>)
        "svbool_t": CType.prim("u64", c_name="svbool_t"),
        "svint8_t": CType.prim("u128", c_name="svint8_t"),
        "svuint8_t": CType.prim("u128", c_name="svuint8_t"),
        "svint16_t": CType.prim("u128", c_name="svint16_t"),
        "svuint16_t": CType.prim("u128", c_name="svuint16_t"),
        "svint32_t": CType.prim("u128", c_name="svint32_t"),
        "svuint32_t": CType.prim("u128", c_name="svuint32_t"),
        "svint64_t": CType.prim("u128", c_name="svint64_t"),
        "svuint64_t": CType.prim("u128", c_name="svuint64_t"),
        "svfloat32_t": CType.prim("u128", c_name="svfloat32_t"),
        "svfloat64_t": CType.prim("u128", c_name="svfloat64_t"),
        # Standard <windows.h> typedefs
        "BOOL": CType.prim("i32", c_name="BOOL"),
        "BYTE": CType.prim("u8", c_name="BYTE"),
        "WORD": CType.prim("u16", c_name="WORD"),
        "DWORD": CType.prim("u32", c_name="DWORD"),
        "QWORD": CType.prim("u64", c_name="QWORD"),
        "UINT": CType.prim("u32", c_name="UINT"),
        "ULONG": CType.prim("u32", c_name="ULONG"),
        "LONG": CType.prim("i32", c_name="LONG"),
        "HANDLE": CType.prim("void", ptr_depth=1, c_name="HANDLE"),
        "HWND": CType.prim("void", ptr_depth=1, c_name="HWND"),
        "HMODULE": CType.prim("void", ptr_depth=1, c_name="HMODULE"),
        "LPVOID": CType.prim("void", ptr_depth=1, c_name="LPVOID"),
        "LPCVOID": CType.prim("void", ptr_depth=1, is_const=True, c_name="LPCVOID"),
        "LPSTR": CType.prim("i8", ptr_depth=1, c_name="LPSTR"),
        "LPCSTR": CType.prim("i8", ptr_depth=1, is_const=True, c_name="LPCSTR"),
        "LPWSTR": CType.prim("u16", ptr_depth=1, c_name="LPWSTR"),
        "LPCWSTR": CType.prim("u16", ptr_depth=1, is_const=True, c_name="LPCWSTR"),
        "HRESULT": CType.prim("i32", c_name="HRESULT"),
        "WPARAM": CType.prim("usize", c_name="WPARAM"),
        "LPARAM": CType.prim("isize", c_name="LPARAM"),
        "LRESULT": CType.prim("isize", c_name="LRESULT"),
        "WCHAR": CType.prim("u16", c_name="WCHAR"),
        "PVOID": CType.prim("void", ptr_depth=1, c_name="PVOID"),
        "HINSTANCE": CType.prim("void", ptr_depth=1, c_name="HINSTANCE"),
        "SIZE_T": CType.prim("usize", c_name="SIZE_T"),
        "SSIZE_T": CType.prim("isize", c_name="SSIZE_T"),
        "SHORT": CType.prim("i16", c_name="SHORT"),
        "USHORT": CType.prim("u16", c_name="USHORT"),
        "LONGLONG": CType.prim("i64", c_name="LONGLONG"),
        "ULONGLONG": CType.prim("u64", c_name="ULONGLONG"),
        "GUID": CType.struct("GUID", c_name="GUID"),
        "IID": CType.struct("IID", c_name="IID"),
        "CLSID": CType.struct("CLSID", c_name="CLSID"),
        "REFIID": CType.struct("IID", ptr_depth=1, is_const=True, c_name="REFIID"),
        "REFCLSID": CType.struct("CLSID", ptr_depth=1, is_const=True, c_name="REFCLSID"),
        "LARGE_INTEGER": CType.struct("LARGE_INTEGER", c_name="LARGE_INTEGER"),
        "ULARGE_INTEGER": CType.struct("ULARGE_INTEGER", c_name="ULARGE_INTEGER"),
        # Standard macOS CoreAudio / MacTypes scalar typedefs
        "UInt8": CType.prim("u8", c_name="UInt8"),
        "SInt8": CType.prim("i8", c_name="SInt8"),
        "UInt16": CType.prim("u16", c_name="UInt16"),
        "SInt16": CType.prim("i16", c_name="SInt16"),
        "UInt32": CType.prim("u32", c_name="UInt32"),
        "SInt32": CType.prim("i32", c_name="SInt32"),
        "UInt64": CType.prim("u64", c_name="UInt64"),
        "SInt64": CType.prim("i64", c_name="SInt64"),
        "Float32": CType.prim("f32", c_name="Float32"),
        "Float64": CType.prim("f64", c_name="Float64"),
        "OSStatus": CType.prim("i32", c_name="OSStatus"),
        "Boolean": CType.prim("u8", c_name="Boolean"),
        "CFIndex": CType.prim("isize", c_name="CFIndex"),
        "AudioUnit": CType.prim("void", ptr_depth=1, c_name="AudioUnit"),
        "AudioObjectID": CType.prim("u32", c_name="AudioObjectID"),
        "AudioDeviceID": CType.prim("u32", c_name="AudioDeviceID"),
        "AudioBufferList": CType.struct("AudioBufferList", c_name="AudioBufferList"),
        "AudioStreamBasicDescription": CType.struct("AudioStreamBasicDescription", c_name="AudioStreamBasicDescription"),
        "AudioChannelLayout": CType.struct("AudioChannelLayout", c_name="AudioChannelLayout"),
        "AudioChannelDescription": CType.struct("AudioChannelDescription", c_name="AudioChannelDescription"),
        "CFStringRef": CType.prim("void", ptr_depth=1, is_const=True, c_name="CFStringRef"),
        "CFArrayRef": CType.prim("void", ptr_depth=1, is_const=True, c_name="CFArrayRef"),
        "CFDictionaryRef": CType.prim("void", ptr_depth=1, is_const=True, c_name="CFDictionaryRef"),
        # <stdint.h> least/fast/max/ptr
        "int_least8_t": CType.prim("i8", c_name="int_least8_t"),
        "uint_least8_t": CType.prim("u8", c_name="uint_least8_t"),
        "int_least16_t": CType.prim("i16", c_name="int_least16_t"),
        "uint_least16_t": CType.prim("u16", c_name="uint_least16_t"),
        "int_least32_t": CType.prim("i32", c_name="int_least32_t"),
        "uint_least32_t": CType.prim("u32", c_name="uint_least32_t"),
        "int_least64_t": CType.prim("i64", c_name="int_least64_t"),
        "uint_least64_t": CType.prim("u64", c_name="uint_least64_t"),
        "int_fast8_t": CType.prim("i8", c_name="int_fast8_t"),
        "uint_fast8_t": CType.prim("u8", c_name="uint_fast8_t"),
        "int_fast16_t": CType.prim("i16", c_name="int_fast16_t"),
        "uint_fast16_t": CType.prim("u16", c_name="uint_fast16_t"),
        "int_fast32_t": CType.prim("i32", c_name="int_fast32_t"),
        "uint_fast32_t": CType.prim("u32", c_name="uint_fast32_t"),
        "int_fast64_t": CType.prim("i64", c_name="int_fast64_t"),
        "uint_fast64_t": CType.prim("u64", c_name="uint_fast64_t"),
        "intmax_t": CType.prim("i64", c_name="intmax_t"),
        "uintmax_t": CType.prim("u64", c_name="uintmax_t"),
        "intptr_t": CType.prim("isize", c_name="intptr_t"),
        "uintptr_t": CType.prim("usize", c_name="uintptr_t"),
        # <stddef.h> / <sys/types.h> / <wchar.h>
        "size_t": CType.prim("usize", c_name="size_t"),
        "ssize_t": CType.prim("isize", c_name="ssize_t"),
        "ptrdiff_t": CType.prim("isize", c_name="ptrdiff_t"),
        "wchar_t": CType.prim("i32", c_name="wchar_t"),
        "wint_t": CType.prim("u32", c_name="wint_t"),
        "off_t": CType.prim("i64", c_name="off_t"),
        "max_align_t": CType.prim("i64", c_name="max_align_t"),
        # <stdbool.h> / C11
        "bool": CType.prim("bool", c_name="bool"),
        "_Bool": CType.prim("bool", c_name="_Bool"),
        # GNU / MinGW / MSVC compiler built-ins & CRT typedefs
        "__builtin_va_list": CType.prim("i8", ptr_depth=1, c_name="__builtin_va_list"),
        "__gnuc_va_list": CType.prim("i8", ptr_depth=1, c_name="__gnuc_va_list"),
        "va_list": CType.prim("i8", ptr_depth=1, c_name="va_list"),
        "__int8": CType.prim("i8", c_name="__int8"),
        "__int16": CType.prim("i16", c_name="__int16"),
        "__int32": CType.prim("i32", c_name="__int32"),
        "__int64": CType.prim("i64", c_name="__int64"),
        "errno_t": CType.prim("i32", c_name="errno_t"),
        "rsize_t": CType.prim("usize", c_name="rsize_t"),
        "__time32_t": CType.prim("i32", c_name="__time32_t"),
        "__time64_t": CType.prim("i64", c_name="__time64_t"),
        # <stdatomic.h>
        "atomic_bool": CType.prim("bool", c_name="atomic_bool"),
        "atomic_char": CType.prim("i8", c_name="atomic_char"),
        "atomic_schar": CType.prim("i8", c_name="atomic_schar"),
        "atomic_uchar": CType.prim("u8", c_name="atomic_uchar"),
        "atomic_short": CType.prim("i16", c_name="atomic_short"),
        "atomic_ushort": CType.prim("u16", c_name="atomic_ushort"),
        "atomic_int": CType.prim("i32", c_name="atomic_int"),
        "atomic_uint": CType.prim("u32", c_name="atomic_uint"),
        "atomic_long": CType.prim("i64", c_name="atomic_long"),
        "atomic_ulong": CType.prim("u64", c_name="atomic_ulong"),
        "atomic_llong": CType.prim("i64", c_name="atomic_llong"),
        "atomic_ullong": CType.prim("u64", c_name="atomic_ullong"),
        "atomic_size_t": CType.prim("usize", c_name="atomic_size_t"),
        "atomic_intptr_t": CType.prim("isize", c_name="atomic_intptr_t"),
        "atomic_uintptr_t": CType.prim("usize", c_name="atomic_uintptr_t"),
        "atomic_uint_fast32_t": CType.prim("u32", c_name="atomic_uint_fast32_t"),
        "atomic_uint_fast64_t": CType.prim("u64", c_name="atomic_uint_fast64_t"),
        "atomic_int_fast64_t": CType.prim("i64", c_name="atomic_int_fast64_t"),
        # <stdio.h> / POSIX
        "FILE": CType.struct("FILE", c_name="FILE"),
        "socklen_t": CType.prim("u32", c_name="socklen_t"),
        "pid_t": CType.prim("i32", c_name="pid_t"),
        "uid_t": CType.prim("u32", c_name="uid_t"),
        "gid_t": CType.prim("u32", c_name="gid_t"),
        "mode_t": CType.prim("u32", c_name="mode_t"),
        "time_t": CType.prim("i64", c_name="time_t"),
        "clockid_t": CType.prim("i32", c_name="clockid_t"),
        "pthread_t": CType.prim("u64", c_name="pthread_t"),
        "pthread_mutex_t": CType.struct("pthread_mutex_t", c_name="pthread_mutex_t"),
        "cpu_set_t": CType.struct("cpu_set_t", c_name="cpu_set_t"),
        # BSD / POSIX shorthand
        "u_char": CType.prim("u8", c_name="u_char"),
        "u_short": CType.prim("u16", c_name="u_short"),
        "u_int": CType.prim("u32", c_name="u_int"),
        "u_long": CType.prim("u64", c_name="u_long"),
        "u_int8_t": CType.prim("u8", c_name="u_int8_t"),
        "u_int16_t": CType.prim("u16", c_name="u_int16_t"),
        "u_int32_t": CType.prim("u32", c_name="u_int32_t"),
        "u_int64_t": CType.prim("u64", c_name="u_int64_t"),
        "ushort": CType.prim("u16", c_name="ushort"),
        "uint": CType.prim("u32", c_name="uint"),
        "ulong": CType.prim("u64", c_name="ulong"),
    }


_INTTYPES_FMT_MACROS: Dict[str, str] = {
    "PRId8": "d",
    "PRIi8": "i",
    "PRIu8": "u",
    "PRIx8": "x",
    "PRIX8": "X",
    "PRId16": "d",
    "PRIi16": "i",
    "PRIu16": "u",
    "PRIx16": "x",
    "PRIX16": "X",
    "PRId32": "d",
    "PRIi32": "i",
    "PRIu32": "u",
    "PRIx32": "x",
    "PRIX32": "X",
    "PRId64": "lld",
    "PRIi64": "lli",
    "PRIu64": "llu",
    "PRIx64": "llx",
    "PRIX64": "llX",
    "PRIdPTR": "ld",
    "PRIuPTR": "lu",
    "PRIxPTR": "lx",
    "PRIXPTR": "lX",
    "PRIdMAX": "lld",
    "PRIuMAX": "llu",
    "PRIxMAX": "llx",
    "PRIXMAX": "llX",
}


# ---------------------------------------------------------------------------
# Exact Integer Arithmetic Helpers (ZERO FLOATS, ZERO `/`)
# ---------------------------------------------------------------------------


def _c_div_trunc(a: int, b: int) -> int:
    """C11 truncating integer division toward zero using pure `int` `//`."""
    q = abs(a) // abs(b)
    if (a < 0) != (b < 0):
        return -q
    return q


def _c_rem_trunc(a: int, b: int) -> int:
    """C11 integer remainder matching truncating division."""
    return a - _c_div_trunc(a, b) * b


def _eval_const_int_expr(
    expr: CExpr,
    const_env: Dict[str, int],
    var_type_lookup: Optional[Callable[[str], Optional[CType]]] = None,
) -> Optional[Tuple[int, bool, int]]:
    """Evaluate a pure integer constant C expression.

    Returns `(value, is_unsigned, bit_width)` or `None` if not a pure integer constant.
    """
    if isinstance(expr, CIntLit):
        bw = expr.bit_width if expr.bit_width > 0 else (64 if abs(expr.value) >= (1 << 31) else 32)
        return (expr.value, expr.is_unsigned, bw)
    if isinstance(expr, CCharLit):
        return (expr.value, False, 32)
    if isinstance(expr, CIdent):
        if expr.name == "true":
            return (1, False, 8)
        if expr.name == "false":
            return (0, False, 8)
        if expr.name in const_env:
            val = const_env[expr.name]
            return (val, val >= 0 and val >= (1 << 31), 64 if abs(val) >= (1 << 31) else 32)
        return None
    if isinstance(expr, CCall) and isinstance(expr.callee, CIdent) and len(expr.args) == 1:
        # Handle <stdint.h> UINT32_C(x), UINT64_C(x), INT64_C(x), etc.
        cname = expr.callee.name
        c_macros: Dict[str, Tuple[bool, int]] = {
            "INT8_C": (False, 8),
            "UINT8_C": (True, 8),
            "INT16_C": (False, 16),
            "UINT16_C": (True, 16),
            "INT32_C": (False, 32),
            "UINT32_C": (True, 32),
            "INT64_C": (False, 64),
            "UINT64_C": (True, 64),
            "INTMAX_C": (False, 64),
            "UINTMAX_C": (True, 64),
        }
        if cname in c_macros:
            inner = _eval_const_int_expr(expr.args[0], const_env, var_type_lookup)
            if inner is None:
                return None
            is_u, bw = c_macros[cname]
            return (inner[0], is_u, bw)
        return None
    if isinstance(expr, CUnaryOp) and not expr.is_postfix:
        inner = _eval_const_int_expr(expr.operand, const_env, var_type_lookup)
        if inner is None:
            return None
        val, is_u, bw = inner
        if expr.op == "+":
            return (val, is_u, bw)
        if expr.op == "-":
            return (-val, is_u, bw)
        if expr.op == "~":
            if is_u and bw in (8, 16, 32, 64):
                mask = (1 << bw) - 1
                return ((~val) & mask, True, bw)
            return (~val, is_u, bw)
        if expr.op == "!":
            return (1 if val == 0 else 0, False, 32)
        return None
    if isinstance(expr, CCast):
        if expr.target_type.is_integer:
            inner = _eval_const_int_expr(expr.expr, const_env, var_type_lookup)
            if inner is None:
                return None
            val = inner[0]
            bw = expr.target_type.bit_width or 32
            is_u = expr.target_type.is_signed is False
            if is_u and bw in (8, 16, 32, 64):
                val = val & ((1 << bw) - 1)
            return (val, is_u, bw)
        return None
    if isinstance(expr, CBinOp):
        lv = _eval_const_int_expr(expr.left, const_env, var_type_lookup)
        rv = _eval_const_int_expr(expr.right, const_env, var_type_lookup)
        if lv is None or rv is None:
            return None
        a, lu, lbw = lv
        b, ru, rbw = rv
        op = expr.op
        out_u = lu or ru
        out_bw = max(lbw, rbw)
        if op == "+":
            return (a + b, out_u, out_bw)
        if op == "-":
            return (a - b, out_u, out_bw)
        if op == "*":
            return (a * b, out_u, out_bw)
        if op == "/":
            if b == 0:
                return None
            return (_c_div_trunc(a, b), out_u, out_bw)
        if op == "%":
            if b == 0:
                return None
            return (_c_rem_trunc(a, b), out_u, out_bw)
        if op == "<<":
            if b < 0 or b > 128:
                return None
            res = a << b
            return (res, lu, max(lbw, 64 if abs(res) >= (1 << 31) else lbw))
        if op == ">>":
            if b < 0 or b > 128:
                return None
            return (a >> b, lu, lbw)
        if op == "&":
            return (a & b, out_u, out_bw)
        if op == "|":
            return (a | b, out_u, out_bw)
        if op == "^":
            return (a ^ b, out_u, out_bw)
        if op == "==":
            return (1 if a == b else 0, False, 32)
        if op == "!=":
            return (1 if a != b else 0, False, 32)
        if op == "<":
            return (1 if a < b else 0, False, 32)
        if op == "<=":
            return (1 if a <= b else 0, False, 32)
        if op == ">":
            return (1 if a > b else 0, False, 32)
        if op == ">=":
            return (1 if a >= b else 0, False, 32)
        if op == "&&":
            return (1 if (a != 0 and b != 0) else 0, False, 32)
        if op == "||":
            return (1 if (a != 0 or b != 0) else 0, False, 32)
        return None
    if isinstance(expr, CTernary):
        cv = _eval_const_int_expr(expr.cond, const_env, var_type_lookup)
        if cv is None:
            return None
        return _eval_const_int_expr(expr.then_expr if cv[0] != 0 else expr.else_expr, const_env, var_type_lookup)
    if isinstance(expr, CSizeof):
        if expr.target_type is not None:
            sz = expr.target_type.sizeof_bytes()
            if sz is not None:
                return (sz, True, 64)
        elif isinstance(expr.expr, CIdent) and var_type_lookup is not None:
            vt = var_type_lookup(expr.expr.name)
            if vt is not None:
                sz = vt.sizeof_bytes()
                if sz is not None:
                    return (sz, True, 64)
    return None


# ---------------------------------------------------------------------------
# Lexer
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class _Tok:
    kind: str
    value: str
    line: int
    col: int


_C_KEYWORDS: Set[str] = {
    "auto",
    "break",
    "case",
    "char",
    "const",
    "continue",
    "default",
    "do",
    "double",
    "else",
    "enum",
    "extern",
    "float",
    "for",
    "goto",
    "if",
    "inline",
    "int",
    "long",
    "register",
    "restrict",
    "return",
    "short",
    "signed",
    "sizeof",
    "static",
    "struct",
    "switch",
    "typedef",
    "union",
    "unsigned",
    "void",
    "volatile",
    "while",
    "_Bool",
    "_Alignas",
    "_Alignof",
    "_Atomic",
    "_Generic",
    "_Noreturn",
    "_Static_assert",
    "_Thread_local",
    # GNU / MinGW / MSVC extensions & calling conventions
    "__const",
    "__const__",
    "__restrict",
    "__restrict__",
    "__inline",
    "__inline__",
    "__forceinline",
    "__volatile",
    "__volatile__",
    "__signed",
    "__signed__",
    "__extension__",
    "__attribute__",
    "__attribute",
    "__declspec",
    "__declspec__",
    "__cdecl",
    "__cdecl__",
    "__stdcall",
    "__stdcall__",
    "__fastcall",
    "__fastcall__",
    "__thiscall",
    "__vectorcall",
    "__clrcall",
    "__unaligned",
    "__int8",
    "__int16",
    "__int32",
    "__int64",
    "__int128",
    "__int128_t",
    "__uint128_t",
    "__asm__",
    "__asm",
    "asm",
    "__typeof__",
    "__typeof",
    "typeof",
    "typeof_unqual",
    "__typeof_unqual__",
    "_Generic",
    "__alignof__",
    "__alignof",
    "_Static_assert",
    "static_assert",
    "_Nullable",
    "_Nonnull",
    "_Null_unspecified",
    "__nullable",
    "__nonnull",
    # GCC/Clang named address-space qualifiers & Linux sparse address spaces
    "__seg_gs",
    "__seg_fs",
    "__user",
    "__iomem",
    "__rcu",
}

_THREE_CHAR_OPS = {"<<=", ">>=", "..."}
_TWO_CHAR_OPS = {
    "->",
    "++",
    "--",
    "<<",
    ">>",
    "<=",
    ">=",
    "==",
    "!=",
    "&&",
    "||",
    "+=",
    "-=",
    "*=",
    "/=",
    "%=",
    "&=",
    "|=",
    "^=",
}
_ONE_CHAR_OPS = set("+-*/%&|^~!<>=?:.,;()[]{}")


def _decode_c_escape(s: str, idx: int) -> Tuple[int, int]:
    """Decode a C escape sequence starting right after `\\` at `idx`.

    Returns `(char_code: int, next_idx: int)`.
    """
    n = len(s)
    if idx >= n:
        return (ord("\\"), idx)
    ch = s[idx]
    simple = {
        "n": 10,
        "r": 13,
        "t": 9,
        "v": 11,
        "f": 12,
        "b": 8,
        "a": 7,
        "\\": 92,
        "'": 39,
        '"': 34,
        "?": 63,
    }
    if ch in simple:
        return (simple[ch], idx + 1)
    if ch == "x":
        j = idx + 1
        while j < n and s[j] in "0123456789abcdefABCDEF":
            j += 1
        if j > idx + 1:
            return (int(s[idx + 1 : j], 16) & 0xFF, j)
        return (ord("x"), idx + 1)
    if ch in "01234567":
        j = idx
        end = min(n, idx + 3)
        while j < end and s[j] in "01234567":
            j += 1
        return (int(s[idx:j], 8) & 0xFF, j)
    return (ord(ch), idx + 1)


def _unescape_c_string(raw_inner: str) -> str:
    out: List[str] = []
    i = 0
    n = len(raw_inner)
    while i < n:
        if raw_inner[i] == "\\" and i + 1 < n:
            code, nxt = _decode_c_escape(raw_inner, i + 1)
            out.append(chr(code))
            i = nxt
        else:
            ch = raw_inner[i]
            if ord(ch) > 127:
                out.extend(chr(b) for b in ch.encode("utf-8"))
            else:
                out.append(ch)
            i += 1
    return "".join(out)


def _decode_c_char_lit(raw_inner: str) -> int:
    if not raw_inner:
        return 0
    if raw_inner[0] == "\\" and len(raw_inner) > 1:
        code, _ = _decode_c_escape(raw_inner, 1)
        return code
    return ord(raw_inner[0])


def _tokenize_c(src: str, filename: str = "<input>") -> List[_Tok]:
    """Tokenize cleaned C11 source into `_Tok` list (zero floats)."""
    tokens: List[_Tok] = []
    i = 0
    n = len(src)
    line = 1
    col = 1

    while i < n:
        ch = src[i]

        # Whitespace
        if ch in " \t\r\f\v":
            i += 1
            col += 1
            continue
        if ch == "\n":
            i += 1
            line += 1
            col = 1
            continue

        # Line comment
        if ch == "/" and i + 1 < n and src[i + 1] == "/":
            i += 2
            col += 2
            while i < n and src[i] != "\n":
                i += 1
                col += 1
            continue

        # Block comment
        if ch == "/" and i + 1 < n and src[i + 1] == "*":
            start_line, start_col = line, col
            i += 2
            col += 2
            closed = False
            while i + 1 < n:
                if src[i] == "*" and src[i + 1] == "/":
                    i += 2
                    col += 2
                    closed = True
                    break
                if src[i] == "\n":
                    line += 1
                    col = 1
                else:
                    col += 1
                i += 1
            if not closed:
                raise CLiftParseError(
                    "Unterminated block comment", line=start_line, col=start_col, filename=filename
                )
            continue

        # Preprocessor directive line (skip if any remains)
        if ch == "#":
            while i < n and src[i] != "\n":
                i += 1
                col += 1
            continue

        start_line, start_col = line, col

        # Wide / UTF string or char prefixes: L"...", u8"...", u"...", U"...", L'...'
        if ch in ("L", "u", "U"):
            pref_len = 0
            if ch == "u" and i + 2 < n and src[i + 1] == "8" and src[i + 2] in ('"', "'"):
                pref_len = 2
            elif i + 1 < n and src[i + 1] in ('"', "'"):
                pref_len = 1
            if pref_len > 0:
                quote = src[i + pref_len]
                i += pref_len + 1
                col += pref_len + 1
                buf: List[str] = []
                while i < n and src[i] != quote:
                    if src[i] == "\\" and i + 1 < n:
                        buf.append(src[i])
                        buf.append(src[i + 1])
                        if src[i + 1] == "\n":
                            line += 1
                            col = 1
                        else:
                            col += 2
                        i += 2
                        continue
                    if src[i] == "\n":
                        raise CLiftParseError(
                            "Unterminated string/char literal", line=start_line, col=start_col, filename=filename
                        )
                    buf.append(src[i])
                    i += 1
                    col += 1
                if i >= n:
                    raise CLiftParseError(
                        "Unterminated string/char literal", line=start_line, col=start_col, filename=filename
                    )
                i += 1
                col += 1
                kind = "STR" if quote == '"' else "CHAR"
                tokens.append(_Tok(kind, "".join(buf), start_line, start_col))
                continue

        # String literal
        if ch == '"':
            i += 1
            col += 1
            buf = []
            while i < n and src[i] != '"':
                if src[i] == "\\" and i + 1 < n:
                    buf.append(src[i])
                    buf.append(src[i + 1])
                    if src[i + 1] == "\n":
                        line += 1
                        col = 1
                    else:
                        col += 2
                    i += 2
                    continue
                if src[i] == "\n":
                    raise CLiftParseError(
                        "Unterminated string literal", line=start_line, col=start_col, filename=filename
                    )
                buf.append(src[i])
                i += 1
                col += 1
            if i >= n:
                raise CLiftParseError(
                    "Unterminated string literal", line=start_line, col=start_col, filename=filename
                )
            i += 1
            col += 1
            tokens.append(_Tok("STR", "".join(buf), start_line, start_col))
            continue

        # Char literal
        if ch == "'":
            i += 1
            col += 1
            buf = []
            while i < n and src[i] != "'":
                if src[i] == "\\" and i + 1 < n:
                    buf.append(src[i])
                    buf.append(src[i + 1])
                    i += 2
                    col += 2
                    continue
                if src[i] == "\n":
                    raise CLiftParseError(
                        "Unterminated char literal", line=start_line, col=start_col, filename=filename
                    )
                buf.append(src[i])
                i += 1
                col += 1
            if i >= n:
                raise CLiftParseError(
                    "Unterminated char literal", line=start_line, col=start_col, filename=filename
                )
            i += 1
            col += 1
            tokens.append(_Tok("CHAR", "".join(buf), start_line, start_col))
            continue

        # Identifiers / Keywords
        if ch.isalpha() or ch == "_" or ch == "$":
            j = i + 1
            while j < n and (src[j].isalnum() or src[j] == "_" or src[j] == "$"):
                j += 1
            word = src[i:j]
            col += j - i
            i = j
            if word in _C_KEYWORDS:
                tokens.append(_Tok("KW", word, start_line, start_col))
            else:
                tokens.append(_Tok("IDENT", word, start_line, start_col))
            continue

        # Numbers (integer or float — floats kept strictly as raw strings!)
        if ch.isdigit() or (ch == "." and i + 1 < n and src[i + 1].isdigit()):
            j = i
            is_float = False
            if src[j] == "0" and j + 1 < n and src[j + 1] in ("x", "X"):
                j += 2
                while j < n and (src[j] in "0123456789abcdefABCDEF'"):
                    j += 1
                if j < n and src[j] == "." and src[j : j + 3] != "...":
                    is_float = True
                    j += 1
                    while j < n and (src[j] in "0123456789abcdefABCDEF'"):
                        j += 1
                if j < n and src[j] in ("p", "P"):
                    is_float = True
                    j += 1
                    if j < n and src[j] in ("+", "-"):
                        j += 1
                    while j < n and src[j].isdigit():
                        j += 1
            elif src[j] == "0" and j + 1 < n and src[j + 1] in ("b", "B"):
                j += 2
                while j < n and src[j] in "01'":
                    j += 1
            else:
                while j < n and (src[j].isdigit() or src[j] == "'"):
                    j += 1
                if j < n and src[j] == "." and src[j : j + 3] != "...":
                    is_float = True
                    j += 1
                    while j < n and (src[j].isdigit() or src[j] == "'"):
                        j += 1
                if j < n and src[j] in ("e", "E"):
                    is_float = True
                    j += 1
                    if j < n and src[j] in ("+", "-"):
                        j += 1
                    while j < n and src[j].isdigit():
                        j += 1
            # Trailing suffix (u, l, ll, ul, ull, f, F, L, etc.)
            while j < n and (src[j].isalnum() or src[j] == "_"):
                if src[j] in ("f", "F") and not (src[i : i + 2] in ("0x", "0X") and not is_float):
                    is_float = True
                j += 1
            raw = src[i:j]
            col += j - i
            i = j
            tokens.append(_Tok("FLOAT" if is_float else "INT", raw, start_line, start_col))
            continue

        # Multi-char operators
        if i + 3 <= n and src[i : i + 3] in _THREE_CHAR_OPS:
            op = src[i : i + 3]
            tokens.append(_Tok("OP", op, start_line, start_col))
            i += 3
            col += 3
            continue
        if i + 2 <= n and src[i : i + 2] in _TWO_CHAR_OPS:
            op = src[i : i + 2]
            tokens.append(_Tok("OP", op, start_line, start_col))
            i += 2
            col += 2
            continue
        if ch in _ONE_CHAR_OPS:
            tokens.append(_Tok("OP", ch, start_line, start_col))
            i += 1
            col += 1
            continue

        raise CLiftParseError(f"Unexpected character {ch!r}", line=start_line, col=start_col, filename=filename)

    tokens.append(_Tok("EOF", "", line, col))
    return tokens


def _parse_int_literal(tok: _Tok, filename: str) -> CIntLit:
    """Parse C integer literal token into exact `CIntLit` (zero floats)."""
    raw = tok.value
    cleaned = raw.replace("'", "")
    # Split numeric body from suffix (u/U/l/L)
    if cleaned.startswith(("0x", "0X")):
        base = 16
        k = 2
        while k < len(cleaned) and cleaned[k] in "0123456789abcdefABCDEF":
            k += 1
        digits = cleaned[:k]
        suffix = cleaned[k:]
        value = int(digits, 16)
    elif cleaned.startswith(("0b", "0B")):
        base = 2
        k = 2
        while k < len(cleaned) and cleaned[k] in "01":
            k += 1
        digits = cleaned[:k]
        suffix = cleaned[k:]
        value = int(digits, 2)
    else:
        k = 0
        while k < len(cleaned) and cleaned[k].isdigit():
            k += 1
        digits = cleaned[:k]
        suffix = cleaned[k:]
        if len(digits) > 1 and digits[0] == "0":
            base = 8
            try:
                value = int(digits, 8)
            except ValueError as exc:
                raise CLiftParseError(
                    f"Invalid octal literal {raw!r}", line=tok.line, col=tok.col, filename=filename
                ) from exc
        else:
            base = 10
            value = int(digits, 10)

    suf_low = suffix.lower()
    is_unsigned = "u" in suf_low
    l_count = suf_low.count("l")
    if l_count >= 1:
        bit_width = 64
    elif is_unsigned:
        bit_width = 64 if value >= (1 << 32) else 32
    else:
        bit_width = 64 if value >= (1 << 31) else 0

    return CIntLit(
        value=value,
        raw=raw,
        is_unsigned=is_unsigned,
        bit_width=bit_width,
        base=base,
        suffix=suffix,
        span=CSpan(tok.line, tok.col, tok.line, tok.col + len(raw), filename),
    )


# ---------------------------------------------------------------------------
# Preprocessor Front: Macro Constant Harvester + Standalone / GCC -E Cleaner
# ---------------------------------------------------------------------------


def _join_line_continuations_preserve_lines(src: str) -> str:
    """Normalize line endings and join backslash-newline continuations."""
    src = src.replace("\r\n", "\n").replace("\r", "\n")
    return re.sub(r"\\\n", "", src)


def _strip_comments_from_line(text: str) -> str:
    """Strip `//...` and `/*...*/` comments from a single macro RHS expression."""
    out: List[str] = []
    i = 0
    n = len(text)
    in_q: Optional[str] = None
    while i < n:
        ch = text[i]
        if in_q is not None:
            out.append(ch)
            if ch == "\\" and i + 1 < n:
                out.append(text[i + 1])
                i += 2
                continue
            if ch == in_q:
                in_q = None
            i += 1
            continue
        if ch in ('"', "'"):
            in_q = ch
            out.append(ch)
            i += 1
            continue
        if ch == "/" and i + 1 < n and text[i + 1] == "/":
            break
        if ch == "/" and i + 1 < n and text[i + 1] == "*":
            i += 2
            while i + 1 < n and not (text[i] == "*" and text[i + 1] == "/"):
                i += 1
            i += 2
            out.append(" ")
            continue
        out.append(ch)
        i += 1
    return "".join(out).strip()


_INCLUDE_RE = re.compile(r'^\s*#\s*include\s*[<"]([^>"]+)[>"]')
_DEFINE_RE = re.compile(r"^\s*#\s*define\s+([A-Za-z_][A-Za-z0-9_]*)(.*)$")


def harvest_macro_constants(
    source: str,
    *,
    filename: str = "<input>",
    extra_typedefs: Optional[Dict[str, CType]] = None,
) -> Tuple[Tuple[str, ...], Tuple[CMacroConst, ...]]:
    """Harvest `#include` headers and pure integer/hex/bitshift `#define NAME EXPR` constants.

    Runs BEFORE `#` directives are stripped or expanded by `gcc -E` so constants like
    `#define MASK 0xFFFFFFFFu` or `#define SHIFT (1u << 16)` are preserved in `CLiftUnit.macro_consts`.
    """
    joined = _join_line_continuations_preserve_lines(source)
    includes: List[str] = []
    macro_consts: List[CMacroConst] = []
    const_env: Dict[str, int] = {}

    typedefs = default_c11_typedefs()
    if extra_typedefs:
        typedefs.update(extra_typedefs)

    in_block_comment = False
    for lineno, raw_line in enumerate(joined.split("\n"), start=1):
        # Track multi-line block comments outside directives
        line = raw_line
        if in_block_comment:
            end_idx = line.find("*/")
            if end_idx == -1:
                continue
            line = line[end_idx + 2 :]
            in_block_comment = False
        # Quick check if line opens an unclosed block comment before '#'
        stripped = line.lstrip()
        if stripped.startswith("/*"):
            if "*/" not in stripped[2:]:
                in_block_comment = True
            continue

        inc_m = _INCLUDE_RE.match(line)
        if inc_m:
            includes.append(inc_m.group(1))
            continue

        def_m = _DEFINE_RE.match(line)
        if not def_m:
            continue

        name = def_m.group(1)
        rest = def_m.group(2)
        # Skip function-like macros: `#define FOO(x) ...` (no whitespace before '(')
        if rest.startswith("("):
            continue
        rhs = _strip_comments_from_line(rest)
        if not rhs:
            continue

        # Attempt to parse RHS as a single C expression and evaluate as pure integer constant
        try:
            toks = _tokenize_c(rhs, filename=filename)
            parser = _CParser(toks, filename=filename, typedefs=typedefs, const_env=const_env)
            expr = parser.parse_assignment_expr()
            if parser.cur.kind != "EOF":
                continue
        except CLiftParseError:
            continue

        ev = _eval_const_int_expr(expr, const_env)
        if ev is None:
            continue
        val, is_u, bw = ev
        const_env[name] = val
        macro_consts.append(
            CMacroConst(
                name=name,
                raw_expr=rhs,
                value=val,
                expr=expr,
                is_unsigned=is_u,
                bit_width=bw,
                span=CSpan(lineno, 1, lineno, len(raw_line) + 1, filename),
            )
        )

    return tuple(includes), tuple(macro_consts)


def _define_type_aliases(source: str) -> Dict[str, CType]:
    """Harvest object-like `#define NAME <builtin type>` aliases (`#define stbtt_vertex_type short`)."""
    aliases: Dict[str, CType] = {}
    pattern = re.compile(
        r"^[ \t]*#[ \t]*define[ \t]+([A-Za-z_]\w*)[ \t]+"
        r"((?:(?:unsigned|signed|short|long|int|char|float|double|void)\b[ \t]*)+)"
        r"(?://.*|/\*.*?\*/)?[ \t]*$",
        flags=re.M,
    )
    for match in pattern.finditer(source):
        aliases[match.group(1)] = _CParser._resolve_builtin_specifiers(match.group(2).split())
    return aliases


def _macro_body_idents(node: object) -> Set[str]:
    """Collect every identifier referenced by a parsed macro body."""
    if isinstance(node, CIdent):
        return {node.name}
    if isinstance(node, CType):
        return set()
    if isinstance(node, tuple):
        names: Set[str] = set()
        for item in node:
            names |= _macro_body_idents(item)
        return names
    if hasattr(node, "__dataclass_fields__"):
        names = set()
        for fname in node.__dataclass_fields__:
            names |= _macro_body_idents(getattr(node, fname))
        return names
    return set()


_FN_MACRO_TARGETS = frozenset(
    {
        "malloc", "calloc", "realloc", "free",
        "memcpy", "memmove", "memset", "memcmp",
        "strlen", "strcmp", "strncmp", "strcpy", "strncpy",
        "strtol", "strtoul", "strtod",
        "floor", "ceil", "trunc", "fmod", "sqrt", "pow", "exp", "log",
        "sin", "cos", "tan", "atan", "asin", "acos", "abs", "labs", "fabs",
        "assert", "__assert_fail",
    }
)

_MACRO_BODY_ALLOWED = frozenset({"NULL", "true", "false", "nullptr"})

_FN_MACRO_RE = re.compile(
    r"^[ \t]*#[ \t]*define[ \t]+([A-Za-z_]\w*)\(([^()]*)\)[ \t]*([^\n]+)$", flags=re.M
)

_OBJECT_ALIAS_RE = re.compile(
    r"^[ \t]*#[ \t]*define[ \t]+([A-Za-z_]\w*)[ \t]+([A-Za-z_]\w*)[ \t]*(?://.*)?$", flags=re.M
)


def harvest_fn_macros(
    source: str,
    *,
    typedefs: Dict[str, CType],
    const_env: Dict[str, int],
) -> Tuple[CFnMacro, ...]:
    """Harvest `#define NAME(args) BODY` macros that only forward to a lifted callee.

    `STBTT_sqrt(x)` -> `sqrt(x)`, `STBTT_malloc(x,u)` -> `((void)(u),malloc(x))`, and plain
    aliases like `#define STBTT_memset memset`: without a preprocessor these hide every call
    behind a macro name, so the body is parsed once and substituted at the call site. Bodies
    referencing more than one identifier outside their parameters are left alone.
    """
    found: List[CFnMacro] = []
    for match in _FN_MACRO_RE.finditer(source):
        params = tuple(p.strip() for p in match.group(2).split(",") if p.strip())
        body_src = re.sub(r"/\*.*?\*/", "", match.group(3))
        body_src = re.sub(r"//.*$", "", body_src).strip()
        if not params or not body_src or body_src.endswith("\\"):
            continue
        try:
            parser = _CParser(
                _tokenize_c(f"({body_src})"), typedefs=typedefs, const_env=const_env
            )
            parser.expect("OP", "(")
            body = parser._parse_expr()
            parser.expect("OP", ")")
        except (CLiftParseError, RecursionError):
            continue
        found.append(CFnMacro(name=match.group(1), params=params, body=body))

    for match in _OBJECT_ALIAS_RE.finditer(source):
        target = match.group(2)
        if target not in _FN_MACRO_TARGETS:
            continue
        found.append(CFnMacro(name=match.group(1), params=(), body=CIdent(target)))

    return tuple(found)



def harvest_init_macros(
    source: str,
    *,
    typedefs: Dict[str, CType],
    const_env: Dict[str, int],
) -> Dict[str, CFnMacro]:
    """Harvest `#define NAME(args) {...}` struct-initializer macros (`STBTT__CSCTX_INIT(bounds)`)."""
    found: Dict[str, CFnMacro] = {}
    for match in _FN_MACRO_RE.finditer(source):
        body_src = re.sub(r"/\*.*?\*/", "", match.group(3))
        body_src = re.sub(r"//.*$", "", body_src).strip()
        params = tuple(p.strip() for p in match.group(2).split(",") if p.strip())
        if not params or not body_src.startswith("{") or body_src.endswith("\\"):
            continue
        try:
            parser = _CParser(_tokenize_c(body_src), typedefs=typedefs, const_env=const_env)
            body = parser._parse_init_list()
        except (CLiftParseError, RecursionError):
            continue
        if parser.cur.kind != "EOF" or _macro_body_idents(body) - set(params) - _MACRO_BODY_ALLOWED:
            continue
        found[match.group(1)] = CFnMacro(name=match.group(1), params=params, body=body)
    return found


def harvest_stmt_macros(
    source: str,
    *,
    typedefs: Dict[str, CType],
    const_env: Dict[str, int],
) -> Dict[str, CFnMacro]:
    """Harvest `#define NAME(args) for(...)` control macros (`cJSON_ArrayForEach(el, arr)`)."""
    found: Dict[str, CFnMacro] = {}
    for match in _FN_MACRO_RE.finditer(source):
        body_src = re.sub(r"/\*.*?\*/", "", match.group(3))
        body_src = re.sub(r"//.*$", "", body_src).strip()
        params = tuple(p.strip() for p in match.group(2).split(",") if p.strip())
        if not params or not body_src or body_src.endswith("\\"):
            continue
        try:
            stmt_src = body_src if body_src.endswith((";", "}")) else body_src + " ;"
            parser = _CParser(_tokenize_c(stmt_src), typedefs=typedefs, const_env=const_env)
            body = parser._parse_stmt()
        except (CLiftParseError, RecursionError):
            continue
        if parser.cur.kind != "EOF":
            continue
        if not isinstance(body, (CFor, CWhile)) or not isinstance(body.body, CEmptyStmt):
            continue
        if _macro_body_idents(body) - set(params) - _MACRO_BODY_ALLOWED:
            continue
        found[match.group(1)] = CFnMacro(name=match.group(1), params=params, body=body)
    return found

def _strip_preprocessor_standalone(source: str) -> str:
    """Clean C source for standalone parsing (`preprocess=False`), preserving line numbers.

    - Handles `#if 0 ... (#else ...)? #endif` dead blocks cleanly.
    - Blanks out remaining `#...` directive lines (preserving newlines so line numbers stay accurate).
    """
    src = source.replace("\r\n", "\n").replace("\r", "\n")
    lines = src.split("\n")
    out_lines: List[str] = []

    # Stack entries: (is_active: bool, is_if_zero: bool)
    cond_stack: List[Tuple[bool, bool]] = []
    in_block_comment = False
    in_objc_block = False
    objc_brace_depth = 0
    in_objc_brace_block = False
    i = 0
    n = len(lines)

    while i < n:
        line = lines[i]
        # Join backslash-continued directive lines while preserving line count
        if not in_block_comment and line.lstrip().startswith("#"):
            joined_count = 1
            full_dir = line
            while full_dir.endswith("\\") and i + joined_count < n:
                full_dir = full_dir[:-1] + lines[i + joined_count]
                joined_count += 1
            stripped = full_dir.lstrip()[1:].lstrip()
            parent_active = all(a for a, _ in cond_stack)

            if re.match(r"^if\s+0(?:\s*&&|\s*(?:/\*.*\*/|//.*)?$)", stripped):
                cond_stack.append((False, True))
            elif re.match(r"^(?:if|ifdef|ifndef)\b", stripped):
                cond_stack.append((parent_active, False))
            elif re.match(r"^else\b", stripped):
                if cond_stack:
                    _, was_if_zero = cond_stack.pop()
                    outer_active = all(a for a, _ in cond_stack)
                    cond_stack.append((outer_active and was_if_zero, False))
            elif re.match(r"^elif\b", stripped):
                if cond_stack:
                    _, was_if_zero = cond_stack.pop()
                    outer_active = all(a for a, _ in cond_stack)
                    cond_stack.append((outer_active and was_if_zero, False))
            elif re.match(r"^endif\b", stripped):
                if cond_stack:
                    cond_stack.pop()

            for _ in range(joined_count):
                out_lines.append("")
            i += joined_count
            continue

        # Track multi-line comments for non-directive lines
        active = all(a for a, _ in cond_stack)
        if not active:
            out_lines.append("")
            i += 1
            continue

        if not in_block_comment:
            lstripped = line.lstrip()
            if in_objc_block:
                if lstripped.startswith("@end"):
                    in_objc_block = False
                out_lines.append("")
                i += 1
                continue
            if in_objc_brace_block:
                objc_brace_depth += line.count("{") - line.count("}")
                if objc_brace_depth <= 0:
                    in_objc_brace_block = False
                    objc_brace_depth = 0
                out_lines.append("")
                i += 1
                continue
            if lstripped.startswith(("@interface", "@implementation", "@protocol")):
                in_objc_block = True
                out_lines.append("")
                i += 1
                continue
            if lstripped.startswith(("@autoreleasepool", "@try", "@catch", "@finally", "@synchronized")):
                objc_brace_depth = line.count("{") - line.count("}")
                if objc_brace_depth > 0 or "{" not in line:
                    in_objc_brace_block = True
                out_lines.append("")
                i += 1
                continue

        # Update block comment state accurately on active code lines
        j = 0
        ln = len(line)
        in_str: Optional[str] = None
        while j < ln:
            if in_block_comment:
                if line[j] == "*" and j + 1 < ln and line[j + 1] == "/":
                    in_block_comment = False
                    j += 2
                    continue
                j += 1
                continue
            if in_str is not None:
                if line[j] == "\\" and j + 1 < ln:
                    j += 2
                    continue
                if line[j] == in_str:
                    in_str = None
                j += 1
                continue
            if line[j] in ('"', "'"):
                in_str = line[j]
                j += 1
                continue
            if line[j] == "/" and j + 1 < ln and line[j + 1] == "/":
                break
            if line[j] == "/" and j + 1 < ln and line[j + 1] == "*":
                in_block_comment = True
                j += 2
                continue
            j += 1

        out_lines.append(line)
        i += 1

    return "\n".join(out_lines)


_LINEMARKER_RE = re.compile(r'^#\s+(?:line\s+)?(\d+)\s+"((?:[^"\\]|\\.)*)"(.*)$')
_WIN_DRIVE_RE = re.compile(r"^[A-Za-z]:[\\/]")
_MINGW_SYS_PATH_RE = re.compile(
    r"(?:^|/)(?:msys(?:64|32)/)?(?:mingw64|mingw32|ucrt64|clang64|clangarm64|mingw|cygwin64|cygwin)/"
    r"(?:include|lib|x86_64-w64-mingw32|i686-w64-mingw32|aarch64-w64-mingw32)/"
)
_MSYS_USR_SYS_RE = re.compile(r"(?:^|/)msys(?:64|32)/usr/(?:include|lib)/")
_TOOLCHAIN_SYS_RE = re.compile(
    r"/(?:lib/gcc|lib/clang|x86_64-w64-mingw32|i686-w64-mingw32|aarch64-w64-mingw32)/"
)


_SYS_TYPEDEF_RE = re.compile(r"\btypedef\b[^;{}]*?\b([A-Za-z_][A-Za-z0-9_]*)\s*(?:\[[^\]]*\])*\s*;")


def _which_non_elan(name: str) -> Optional[str]:
    """Locate an executable on PATH, skipping `.elan` bundled clang stubs."""
    path_env = os.environ.get("PATH", "")
    for entry in path_env.split(os.pathsep):
        if not entry or ".elan" in entry:
            continue
        found = shutil.which(name, path=entry)
        if found:
            return found
    found = shutil.which(name)
    if found and ".elan" not in found:
        return found
    return None


def _is_pseudo_linemarker_path(hdr_path: str) -> bool:
    """Return True for compiler pseudo-paths such as `<built-in>`, `<command-line>`, or localized variants."""
    return hdr_path == "" or (hdr_path.startswith("<") and hdr_path.endswith(">"))


def _normalize_linemarker_path(raw_path: str) -> str:
    """Unescape GCC/MinGW C-escaped linemarker paths and normalize separators to `/`."""
    unescaped = raw_path.replace("\\\\", "\\").replace('\\"', '"')
    return unescaped.replace("\\", "/")


def _is_system_header_path(norm_path: str) -> bool:
    """Return True if a normalized linemarker path belongs to POSIX, macOS, MSYS2/MinGW, or MSVC system headers."""
    p = norm_path.lower()
    if p.startswith(("/usr/include/", "/usr/lib/", "/library/developer/", "/applications/xcode.app/")):
        return True
    no_drive = p[2:] if (len(p) >= 3 and p[1] == ":" and p[0].isalpha() and p[2] == "/") else p
    if _MINGW_SYS_PATH_RE.search(no_drive):
        return True
    if _MSYS_USR_SYS_RE.search(no_drive):
        return True
    if _TOOLCHAIN_SYS_RE.search(no_drive):
        return True
    if "/windows kits/" in no_drive or "/microsoft visual studio/" in no_drive:
        return True
    return False


def _norm_fs_path(raw_path: str) -> str:
    """Normalize a filesystem path (including Windows drive letters & backslashes) for equality checks."""
    norm = _normalize_linemarker_path(raw_path)
    if _WIN_DRIVE_RE.match(norm) and os.name != "nt":
        return norm.lower()
    try:
        resolved = os.path.realpath(norm)
    except OSError:
        resolved = os.path.abspath(norm)
    return os.path.normcase(resolved).replace("\\", "/")


def _resolve_include_dirs(filename: str, include_dirs: Sequence[str]) -> List[str]:
    """Build deduplicated `-I` include dirs, auto-adding source parent and sibling `../include` when present."""
    out: List[str] = []
    seen: Set[str] = set()

    def _add(d: str) -> None:
        if d and d not in seen:
            seen.add(d)
            out.append(d)

    for inc in include_dirs:
        _add(str(inc))

    if filename and filename != "<input>" and not _is_pseudo_linemarker_path(filename):
        try:
            src_path = Path(filename).resolve()
        except OSError:
            src_path = Path(filename)
        parent = src_path.parent
        if parent.is_dir():
            _add(str(parent))
        sibling_inc = parent.parent.joinpath("include")
        if sibling_inc.is_dir():
            _add(str(sibling_inc))
    return out


def _filter_gcc_e_output_with_sys_typedefs(
    pp_text: str,
    target_path: Optional[str] = None,
    user_include_dirs: Sequence[str] = (),
) -> Tuple[str, Set[str]]:
    """Filter `gcc -E` output using GCC/MinGW linemarker include-stack flags (`1`=enter, `2`=return, `3`=system).

    Handles POSIX, macOS, and Windows/MSYS2/MinGW drive-letter & backslash paths cleanly.
    Skips declarations originating from system `#include <...>` headers while preserving
    all macro expansions (such as `NULL`, `SIZE_MAX`, `true`, `false`) emitted inside user code,
    and harvests simple system typedef names so user code referencing platform typedefs parses cleanly.
    """
    out_lines: List[str] = []
    sys_lines: List[str] = []
    include_stack: List[bool] = []
    in_builtin = False
    in_current_sys_marker = False
    sys_keep_active = False
    sys_keep_depth = 0
    target_norm: Optional[str] = _norm_fs_path(target_path) if target_path else None
    _sys_roots = {"/usr/include", "/usr/local/include"}
    explicit_user_prefixes: Tuple[str, ...] = tuple(
        pref
        for d in user_include_dirs
        for pref in (_norm_fs_path(str(d)).rstrip("/"),)
        if pref and pref not in _sys_roots
    )

    for line in pp_text.replace("\r\n", "\n").split("\n"):
        m = _LINEMARKER_RE.match(line)
        if m:
            raw_hdr_path = m.group(2)
            norm_hdr_path = _normalize_linemarker_path(raw_hdr_path)
            flags = m.group(3).split()
            is_pseudo = _is_pseudo_linemarker_path(norm_hdr_path)
            cur_hdr_norm = _norm_fs_path(norm_hdr_path) if (not is_pseudo and explicit_user_prefixes) else ""
            is_explicit_user = bool(
                cur_hdr_norm
                and any(cur_hdr_norm == pref or cur_hdr_norm.startswith(pref + "/") for pref in explicit_user_prefixes)
            )
            is_sys_path = (not is_pseudo) and (not is_explicit_user) and _is_system_header_path(norm_hdr_path)
            # Always process include push/pop flags first — even on `<command-line> 2`
            # returning from implicit `-include /usr/include/stdc-predef.h`!
            if "1" in flags:
                is_sys = is_pseudo if is_explicit_user else ("3" in flags or is_pseudo or is_sys_path)
                include_stack.append(is_sys)
                in_current_sys_marker = is_sys
            elif "2" in flags:
                if include_stack:
                    include_stack.pop()
                in_current_sys_marker = is_sys_path
            else:
                # Note: GCC emits `# N "user.c" 3 4` (without flag `1`) for system-header
                # macro expansions like `NULL` / `SIZE_MAX` inside user code — preserve those!
                in_current_sys_marker = is_sys_path

            if is_pseudo:
                in_builtin = True
            else:
                in_builtin = False
                if (
                    target_norm is not None
                    and "1" not in flags
                    and "2" not in flags
                    and "3" not in flags
                    and not is_sys_path
                ):
                    cur_norm = cur_hdr_norm or _norm_fs_path(norm_hdr_path)
                    if cur_norm == target_norm:
                        include_stack.clear()
                        in_current_sys_marker = False
            out_lines.append("")
            continue
        if line.lstrip().startswith("#"):
            out_lines.append("")
            continue
        in_system_header = in_builtin or in_current_sys_marker or any(include_stack)
        if not in_system_header:
            sys_keep_active = False
            sys_keep_depth = 0
            out_lines.append(line)
            continue
        sys_lines.append(line)
        stripped = line.strip()
        if not sys_keep_active:
            # System headers contribute type information only: keep `typedef` and
            # `struct`/`union`/`enum` declarations so `size_t`/`FILE`/`uint8_t` resolve,
            # drop their function declarations and definitions.
            if not (stripped.startswith("typedef") or re.match(r"^(struct|union|enum)(?:\s|\{|$)", stripped)):
                out_lines.append("")
                continue
            sys_keep_active = True
            sys_keep_depth = 0
        sys_keep_depth += (
            line.count("{")
            - line.count("}")
            + line.count("(")
            - line.count(")")
        )
        out_lines.append(line)
        if sys_keep_depth <= 0 and stripped.endswith((";", "}")):
            sys_keep_active = False
            sys_keep_depth = 0

    sys_td_names: Set[str] = set()
    sys_blob = "\n".join(sys_lines)
    for tm in _SYS_TYPEDEF_RE.finditer(sys_blob):
        name = tm.group(1)
        if name not in _C_KEYWORDS:
            sys_td_names.add(name)
    return "\n".join(out_lines), sys_td_names


def _filter_gcc_e_output(pp_text: str, target_path: Optional[str] = None) -> str:
    """Filter `gcc -E` output using GCC linemarker include-stack flags."""
    cleaned, _ = _filter_gcc_e_output_with_sys_typedefs(pp_text, target_path=target_path)
    return cleaned


def _preprocess_c_source_internal(
    source: str,
    *,
    filename: str = "<input>",
    include_dirs: Sequence[str] = (),
    defines: Sequence[str] = (),
    compiler: Optional[str] = None,
) -> Tuple[str, Set[str]]:
    """Run `gcc -E -std=c11` and return `(filtered_user_source, system_typedef_names)`."""
    cc = compiler or _which_non_elan("gcc") or _which_non_elan("clang") or _which_non_elan("cc")
    if not cc:
        raise CLiftParseError(
            "preprocess=True requested but no C compiler (`gcc`/`clang`/`cc`) was found on PATH",
            filename=filename,
        )
    resolved_incs = _resolve_include_dirs(filename, include_dirs)
    with tempfile.TemporaryDirectory(prefix="zc_lift_pp_") as tmpdir:
        norm_name = filename.replace("\\", "/") if filename else ""
        base_name = os.path.basename(norm_name) if norm_name and norm_name != "<input>" else "unit.c"
        if not base_name.endswith((".c", ".h")):
            base_name = base_name + ".c"
        tmp_path = os.path.join(tmpdir, base_name)
        with open(tmp_path, "w", encoding="utf-8") as fh:
            fh.write(source)
        cmd: List[str] = [cc, "-E", "-std=c11", "-U_FORTIFY_SOURCE", "-D_FORTIFY_SOURCE=0"]
        for inc in resolved_incs:
            cmd.extend(["-I", str(inc)])
        for d in defines:
            cmd.append(f"-D{d}")
        cmd.append(tmp_path)
        proc = subprocess.run(cmd, capture_output=True, text=True, check=False)
        if proc.returncode != 0:
            raise CLiftParseError(
                f"Preprocessor failed ({cc} -E exited {proc.returncode}): {proc.stderr.strip()}",
                filename=filename,
            )
        return _filter_gcc_e_output_with_sys_typedefs(
            proc.stdout, target_path=tmp_path, user_include_dirs=include_dirs
        )


def preprocess_c_source(
    source: str,
    *,
    filename: str = "<input>",
    include_dirs: Sequence[str] = (),
    defines: Sequence[str] = (),
    compiler: Optional[str] = None,
) -> str:
    """Run `gcc -E -std=c11` (or specified compiler) on C source and strip system-header clutter."""
    cleaned, _ = _preprocess_c_source_internal(
        source, filename=filename, include_dirs=include_dirs, defines=defines, compiler=compiler
    )
    return cleaned


# ---------------------------------------------------------------------------
# Declarator Modifier Helpers (Inside-Out C Declarator Engine)
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class _PtrMod:
    is_const: bool = False
    is_restrict: bool = False
    is_volatile: bool = False
    address_space: Optional[str] = None


@dataclass(frozen=True)
class _ArrayMod:
    length: Optional[int] = None


@dataclass(frozen=True)
class _FuncMod:
    params: Tuple[CParam, ...]
    is_variadic: bool = False


_DeclMod = Union[_PtrMod, _ArrayMod, _FuncMod]


def _apply_declarator_mods(
    base_type: CType,
    mods: Sequence[_DeclMod],
) -> Tuple[CType, Optional[Tuple[CParam, ...]], bool]:
    """Apply C declarator modifiers from outermost to innermost onto `base_type`.

    Returns `(final_type, top_func_params_if_direct_fn, top_func_is_variadic)`.
    """
    cur = base_type
    i = 0
    n = len(mods)
    while i < n:
        mod = mods[i]
        if isinstance(mod, _PtrMod):
            cur = cur.with_ptr(
                is_const=mod.is_const,
                is_restrict=mod.is_restrict,
                is_volatile=mod.is_volatile,
                address_space=mod.address_space,
            )
            i += 1
        elif isinstance(mod, _ArrayMod):
            cur = cur.with_array(mod.length)
            i += 1
        elif isinstance(mod, _FuncMod):
            param_types = tuple(p.type for p in mod.params)
            # If the next modifier (inner) is a pointer, this is a function pointer!
            if i + 1 < n and isinstance(mods[i + 1], _PtrMod):
                ptr_mod = mods[i + 1]
                cur = CType.fn_ptr(
                    ret=cur,
                    params=param_types,
                    is_variadic=mod.is_variadic,
                    ptr_depth=1,
                    is_const=ptr_mod.is_const,
                )
                i += 2
            elif i == n - 1:
                # Outermost function declarator (actual function definition or prototype)
                return (cur, mod.params, mod.is_variadic)
            else:
                # Function type (e.g. typedef int Fn(int); or fn param decaying to fn_ptr)
                cur = CType.fn_ptr(
                    ret=cur,
                    params=param_types,
                    is_variadic=mod.is_variadic,
                    ptr_depth=0,
                )
                i += 1
    return (cur, None, False)


# ---------------------------------------------------------------------------
# Recursive-Descent Typedef-Aware C11 Parser
# ---------------------------------------------------------------------------


_STORAGE_KWS = {"typedef", "extern", "static", "register", "auto", "_Thread_local"}
_FUNC_SPEC_KWS = {"inline", "__inline", "__inline__", "__forceinline", "_Noreturn"}
_DECL_DECORATOR_KWS = {
    "__declspec",
    "__declspec__",
    "__attribute__",
    "__attribute",
    "__extension__",
    "__cdecl",
    "__cdecl__",
    "__stdcall",
    "__stdcall__",
    "__fastcall",
    "__fastcall__",
    "__thiscall",
    "__vectorcall",
    "__unaligned",
    "__asm__",
    "__asm",
}
_TYPEOF_KWS = {"typeof", "__typeof", "__typeof__", "typeof_unqual", "__typeof_unqual__"}
_ADDR_SPACE_KWS = {"__seg_gs", "__seg_fs", "__user", "__iomem", "__rcu"}
_COM_CALLCONV_MACROS = {
    "STDMETHODCALLTYPE",
    "WINAPI",
    "APIENTRY",
    "CALLBACK",
    "PASCAL",
    "CDECL",
    "CONST_VTBL",
}
_QUAL_KWS = {
    "const",
    "__const",
    "__const__",
    "volatile",
    "__volatile",
    "__volatile__",
    "restrict",
    "__restrict",
    "__restrict__",
    "_Atomic",
    "_Nullable",
    "_Nonnull",
    "_Null_unspecified",
    "__nullable",
    "__nonnull",
    *_ADDR_SPACE_KWS,
}
_TYPE_SPEC_KWS = {
    "void",
    "char",
    "short",
    "int",
    "long",
    "float",
    "double",
    "signed",
    "__signed",
    "__signed__",
    "unsigned",
    "_Bool",
    "__int8",
    "__int16",
    "__int32",
    "__int64",
    "__int128",
    "__int128_t",
    "__uint128_t",
    "struct",
    "union",
    "enum",
}
_ASSIGN_OPS = {"=", "+=", "-=", "*=", "/=", "%=", "<<=", ">>=", "&=", "^=", "|="}


@dataclass
class _DeclSpecs:
    base_type: CType
    is_typedef: bool = False
    is_static: bool = False
    is_extern: bool = False
    is_inline: bool = False
    is_const: bool = False
    is_register: bool = False
    anon_struct_fields: Optional[Tuple[CField, ...]] = None
    anon_union_fields: Optional[Tuple[CField, ...]] = None
    anon_enum_items: Optional[Tuple[CEnumItem, ...]] = None
    tag_name: Optional[str] = None
    defined_aggregate: bool = False
    link_section: str = ""


class _CParser:
    """Scoped, typedef-aware recursive-descent C11/GNU C parser."""

    def __init__(
        self,
        tokens: List[_Tok],
        *,
        filename: str = "<input>",
        typedefs: Optional[Dict[str, CType]] = None,
        const_env: Optional[Dict[str, int]] = None,
        init_macros: Optional[Dict[str, CFnMacro]] = None,
        stmt_macros: Optional[Dict[str, CFnMacro]] = None,
    ) -> None:
        self.tokens = tokens
        self.init_macros: Dict[str, CFnMacro] = init_macros if init_macros is not None else {}
        self.stmt_macros: Dict[str, CFnMacro] = stmt_macros if stmt_macros is not None else {}
        self.pos = 0
        self.filename = filename
        # Scoped symbol tables: value is CType for typedef, None for shadowed local variable
        base_td: Dict[str, Optional[CType]] = {}
        for k, v in (typedefs if typedefs is not None else default_c11_typedefs()).items():
            base_td[k] = v
        self.scopes: List[Dict[str, Optional[CType]]] = [base_td]
        self.var_type_scopes: List[Dict[str, CType]] = [{}]
        self.const_env: Dict[str, int] = dict(const_env) if const_env else {}

        # Collected top-level declarations
        self.typedefs: List[CTypedefDecl] = []
        self.enums: List[CEnumDecl] = []
        self.structs: List[CStructDecl] = []
        self.unions: List[CUnionDecl] = []
        self.globals: List[CGlobalVar] = []
        self.functions: List[CFuncDecl] = []

    # --- Token Navigation ---------------------------------------------------

    @property
    def cur(self) -> _Tok:
        return self.tokens[self.pos]

    def peek(self, offset: int = 1) -> _Tok:
        idx = self.pos + offset
        if idx >= len(self.tokens):
            return self.tokens[-1]
        return self.tokens[idx]

    def advance(self) -> _Tok:
        tok = self.tokens[self.pos]
        if self.pos + 1 < len(self.tokens):
            self.pos += 1
        return tok

    def match(self, kind: str, value: Optional[str] = None) -> Optional[_Tok]:
        tok = self.cur
        if tok.kind == kind and (value is None or tok.value == value):
            self.advance()
            return tok
        return None

    def expect(self, kind: str, value: Optional[str] = None) -> _Tok:
        tok = self.cur
        if tok.kind == kind and (value is None or tok.value == value):
            self.advance()
            return tok
        wanted = f"{kind}({value!r})" if value is not None else kind
        raise CLiftParseError(
            f"Expected {wanted}, got {tok.kind}({tok.value!r})",
            line=tok.line,
            col=tok.col,
            filename=self.filename,
        )

    def _span(self, start: _Tok, end: Optional[_Tok] = None) -> CSpan:
        e = end if end is not None else self.tokens[max(0, self.pos - 1)]
        return CSpan(start.line, start.col, e.line, e.col + len(e.value), self.filename)

    # --- Scoped Typedef Management ------------------------------------------

    def push_scope(self) -> None:
        self.scopes.append({})
        self.var_type_scopes.append({})

    def pop_scope(self) -> None:
        if len(self.scopes) > 1:
            self.scopes.pop()
            self.var_type_scopes.pop()

    def register_typedef(self, name: str, ctype: CType) -> None:
        self.scopes[-1][name] = ctype

    def register_local_var(self, name: str, ctype: Optional[CType] = None) -> None:
        # Shadow any outer typedef of the same name in inner block scopes
        if len(self.scopes) > 1:
            self.scopes[-1][name] = None
        if ctype is not None:
            self.var_type_scopes[-1][name] = ctype

    def _lookup_var_type(self, name: str) -> Optional[CType]:
        for scope in reversed(self.var_type_scopes):
            if name in scope:
                return scope[name]
        return None

    def lookup_typedef(self, name: str) -> Optional[CType]:
        for scope in reversed(self.scopes):
            if name in scope:
                return scope[name]
        return None

    def is_typedef_name(self, name: str) -> bool:
        return self.lookup_typedef(name) is not None

    # --- GNU / MinGW / MSVC Extensions & Skip Helpers -----------------------

    def _consume_section_attr_arg(self, section_out: Optional[List[str]] = None) -> bool:
        """Consume `("sec" ...)` string literal argument of a section attribute."""
        if not (self.cur.kind == "OP" and self.cur.value == "("):
            return False
        saved = self.pos
        self.advance()  # '('
        parts: List[str] = []
        while self.cur.kind == "STR":
            parts.append(_unescape_c_string(self.advance().value))
        if not parts or not self.match("OP", ")"):
            self.pos = saved
            return False
        if section_out is not None:
            section_out.append("".join(parts))
        return True

    def _consume_address_space_attr_arg(self, address_space_out: Optional[List[str]] = None) -> bool:
        """Consume `(N)` integer constant argument of an `address_space(N)` attribute."""
        if not (self.cur.kind == "OP" and self.cur.value == "("):
            return False
        saved = self.pos
        self.advance()  # '('
        if self.cur.kind == "INT":
            tok = self.advance()
            lit = _parse_int_literal(tok, self.filename)
            if self.match("OP", ")"):
                if address_space_out is not None:
                    address_space_out.append(f"address_space({lit.value})")
                return True
        self.pos = saved
        return False

    def _skip_attribute_parens(
        self,
        section_out: Optional[List[str]] = None,
        address_space_out: Optional[List[str]] = None,
    ) -> None:
        """Skip balanced `(...)` after `__attribute__`/`__attribute`, harvesting `section(...)` and `address_space(N)`."""
        self.expect("OP", "(")
        depth = 1
        while depth > 0 and self.cur.kind != "EOF":
            tok = self.cur
            if tok.kind == "OP" and tok.value == "(":
                depth += 1
                self.advance()
                continue
            if tok.kind == "OP" and tok.value == ")":
                depth -= 1
                self.advance()
                continue
            if (
                depth == 2
                and tok.kind in ("IDENT", "KW")
                and tok.value in ("section", "__section", "__section__")
                and self.peek(1).kind == "OP"
                and self.peek(1).value == "("
            ):
                self.advance()
                if self._consume_section_attr_arg(section_out):
                    continue
                continue
            if (
                depth == 2
                and tok.kind in ("IDENT", "KW")
                and tok.value in ("address_space", "__address_space", "__address_space__")
                and self.peek(1).kind == "OP"
                and self.peek(1).value == "("
            ):
                self.advance()
                if self._consume_address_space_attr_arg(address_space_out):
                    continue
                continue
            self.advance()

    def _skip_gnu_junk(
        self,
        *,
        keep_asm: bool = False,
        section_out: Optional[List[str]] = None,
        address_space_out: Optional[List[str]] = None,
        asm_reg_out: Optional[List[str]] = None,
    ) -> None:
        """Skip GNU/MinGW/MSVC/Linux decorators: `__extension__`, `__attribute__((...))`, `__declspec(...)`,
        calling conventions, `_Alignas(...)`, optional kernel section tags, and (unless `keep_asm=True`) `__asm__(...)`."""
        _LINUX_DECOR = {
            "__init", "__exit", "__kernel", "__percpu",
            "__force", "__bitwise", "__must_check", "__always_inline",
            "noinline", "asmlinkage", "notrace", "__cold", "__hot", "__initdata",
            "__read_mostly", "__ro_after_init", "__ref", "__latent_entropy",
        }
        while True:
            tok = self.cur
            if (
                tok.kind == "IDENT"
                and tok.value in ("__section__", "__section")
                and not self.is_typedef_name(tok.value)
                and self.peek(1).kind == "OP"
                and self.peek(1).value == "("
            ):
                saved_sec = self.pos
                self.advance()
                if self._consume_section_attr_arg(section_out):
                    continue
                self.pos = saved_sec
            if tok.kind == "IDENT" and tok.value in _LINUX_DECOR:
                nxt = self.peek(1)
                if nxt.kind in ("KW", "IDENT") or (nxt.kind == "OP" and nxt.value == "*"):
                    self.advance()
                    continue
            if tok.kind == "KW" and tok.value in (
                "__extension__",
                "__cdecl",
                "__cdecl__",
                "__stdcall",
                "__stdcall__",
                "__fastcall",
                "__fastcall__",
                "__thiscall",
                "__vectorcall",
                "__clrcall",
                "__unaligned",
            ):
                self.advance()
                continue
            if tok.kind == "KW" and tok.value in (
                "__attribute__",
                "__attribute",
                "_Alignas",
                "__declspec",
                "__declspec__",
            ):
                is_attr = tok.value in ("__attribute__", "__attribute")
                self.advance()
                if self.cur.kind == "OP" and self.cur.value == "(":
                    if is_attr:
                        self._skip_attribute_parens(
                            section_out=section_out,
                            address_space_out=address_space_out,
                        )
                    else:
                        self._skip_balanced_parens()
                continue
            if not keep_asm and tok.kind == "KW" and tok.value in ("__asm__", "__asm", "asm"):
                self.advance()
                while self.cur.kind == "KW" and self.cur.value in (
                    "volatile",
                    "__volatile",
                    "__volatile__",
                    "inline",
                    "__inline",
                    "__inline__",
                    "goto",
                ):
                    self.advance()
                if self.cur.kind == "OP" and self.cur.value == "(":
                    if asm_reg_out is not None:
                        saved_asm = self.pos
                        self.advance()  # '('
                        parts: List[str] = []
                        while self.cur.kind == "STR":
                            parts.append(_unescape_c_string(self.advance().value))
                        if parts and self.match("OP", ")"):
                            asm_reg_out.append("".join(parts))
                            continue
                        self.pos = saved_asm
                    self._skip_balanced_parens()
                elif self.cur.kind == "OP" and self.cur.value == "{":
                    self.advance()
                    depth = 1
                    while depth > 0 and self.cur.kind != "EOF":
                        if self.cur.kind == "OP" and self.cur.value == "{":
                            depth += 1
                        elif self.cur.kind == "OP" and self.cur.value == "}":
                            depth -= 1
                        self.advance()
                continue
            break

    def _is_counted_by_attr_ident(self, tok: _Tok) -> bool:
        """GCC/Clang/vkd3d counted-by / sized-by macro attribute annotations (`vkd3d_counted_by(n)`, `__counted_by(n)`)."""
        if tok.kind != "IDENT" or self.is_typedef_name(tok.value):
            return False
        v = tok.value
        return v.endswith(("_counted_by", "_counted_by_or_null", "_sized_by", "_sized_by_or_null"))

    def _skip_trailing_attr_macros(
        self,
        *,
        section_out: Optional[List[str]] = None,
        asm_reg_out: Optional[List[str]] = None,
    ) -> None:
        """Skip trailing ALL_CAPS or `*_counted_by(...)` attribute macros after a declarator."""
        self._skip_gnu_junk(section_out=section_out, asm_reg_out=asm_reg_out)
        while self._is_macro_prefix_ident(self.cur) or self._is_counted_by_attr_ident(self.cur):
            nxt = self.peek(1)
            if nxt.kind == "OP" and nxt.value in (";", ",", "{", "=", ")", ":"):
                self.advance()
                self._skip_gnu_junk(section_out=section_out, asm_reg_out=asm_reg_out)
                continue
            if nxt.kind == "OP" and nxt.value == "(":
                self.advance()
                self._skip_balanced_parens()
                self._skip_gnu_junk(section_out=section_out, asm_reg_out=asm_reg_out)
                continue
            break

    def _is_macro_prefix_ident(self, tok: _Tok) -> bool:
        """Uppercase, non-typedef identifiers used as declaration decorators (`STBTT_DEF`, `DRWAV_API`)."""
        if tok.kind != "IDENT" or len(tok.value) < 2 or self.is_typedef_name(tok.value):
            return False
        return all(c.isupper() or c.isdigit() or c == "_" for c in tok.value) and any(c.isalpha() for c in tok.value)

    def _is_decl_prefix_macro(self, tok: _Tok, nxt: _Tok, *, has_type: bool = False) -> bool:
        """True when `tok` decorates a declaration instead of naming its type."""
        if tok.kind != "IDENT" or self.is_typedef_name(tok.value):
            return False
        if self._is_counted_by_attr_ident(tok) and nxt.kind == "OP" and nxt.value == "(":
            return True
        if tok.value in _COM_CALLCONV_MACROS:
            return True
        if not has_type and nxt.kind == "IDENT" and nxt.value in _COM_CALLCONV_MACROS and not self.is_typedef_name(nxt.value):
            return False
        if nxt.kind == "KW" and (
            nxt.value in _TYPE_SPEC_KWS
            or nxt.value in _QUAL_KWS
            or nxt.value in _STORAGE_KWS
            or nxt.value in _FUNC_SPEC_KWS
            or (
                nxt.value in _DECL_DECORATOR_KWS
                and not (has_type and nxt.value in ("__asm__", "__asm", "asm", "__attribute__", "__attribute"))
            )
        ):
            return True
        if has_type:
            return self._is_macro_prefix_ident(tok) and (
                nxt.kind == "IDENT" or (nxt.kind == "OP" and nxt.value == "*")
            )
        return self._is_macro_prefix_ident(tok) and (
            (nxt.kind == "OP" and nxt.value == "(")
            or nxt.line > tok.line
            or nxt.kind == "IDENT"
        )

    def _skip_declarator_convention_macros(
        self,
        *,
        before_ident: bool = False,
        section_out: Optional[List[str]] = None,
        address_space_out: Optional[List[str]] = None,
    ) -> None:
        """Drop `CJSON_CDECL` / `STDMETHODCALLTYPE` / `__cdecl` / `*_counted_by(...)` decorators inside a declarator."""
        while True:
            tok = self.cur
            if tok.kind == "KW" and tok.value in _DECL_DECORATOR_KWS:
                is_attr = tok.value in ("__attribute__", "__attribute")
                self.advance()
                if self.cur.kind == "OP" and self.cur.value == "(":
                    if is_attr:
                        self._skip_attribute_parens(
                            section_out=section_out,
                            address_space_out=address_space_out,
                        )
                    else:
                        self._skip_balanced_parens()
                continue
            nxt = self.peek(1)
            if self._is_counted_by_attr_ident(tok) and nxt.kind == "OP" and nxt.value == "(":
                self.advance()
                self._skip_balanced_parens()
                continue
            if tok.kind == "IDENT" and tok.value in _COM_CALLCONV_MACROS and not self.is_typedef_name(tok.value):
                self.advance()
                continue
            if self._is_macro_prefix_ident(tok) and (
                (nxt.kind == "OP" and (nxt.value == "*" or (not before_ident and nxt.value == ")")))
                or (
                    before_ident
                    and (nxt.kind == "IDENT" or (nxt.kind == "KW" and nxt.value in _QUAL_KWS))
                )
            ):
                self.advance()
                continue
            return

    def _skip_decl_macro_prefixes(self, *, has_type: bool = False) -> None:
        """Drop build macros standing in for declaration specifiers, since sources reach us un-preprocessed.

        Covers `STBTT_DEF int f(...)`, `CJSON_PUBLIC(const char *) f(void)`, a bare
        `LZ4_FORCE_INLINE` on its own line and `stbi_inline static u8 f(...)`, without
        touching an unknown `TYPE name;` pair.
        """
        while True:
            tok = self.cur
            nxt = self.peek(1)
            if not self._is_decl_prefix_macro(tok, nxt, has_type=has_type):
                return
            self.advance()
            if self.cur.kind == "OP" and self.cur.value == "(":
                self._skip_balanced_parens()

    def _match_extern_linkage_block(self) -> bool:
        """Consume `extern "C" { ... }` and `extern "C" decl`, unwrapping the linkage specification."""
        if not (self.cur.kind == "KW" and self.cur.value == "extern") or self.peek(1).kind != "STR":
            return False
        self.advance()
        self.advance()
        if not (self.cur.kind == "OP" and self.cur.value == "{"):
            return True
        self.advance()
        while self.cur.kind != "EOF" and not (self.cur.kind == "OP" and self.cur.value == "}"):
            leading_sec: List[str] = []
            self._skip_gnu_junk(section_out=leading_sec)
            if self.cur.kind == "EOF" or (self.cur.kind == "OP" and self.cur.value == "}"):
                break
            if self.match("OP", ";"):
                continue
            if self.cur.kind == "KW" and self.cur.value in ("_Static_assert", "static_assert"):
                self._skip_static_assert()
                continue
            self._parse_external_decl(leading_section=leading_sec[-1] if leading_sec else "")
        self.match("OP", "}")
        return True

    def _skip_balanced_parens(self) -> None:
        self.expect("OP", "(")
        depth = 1
        while depth > 0 and self.cur.kind != "EOF":
            if self.cur.kind == "OP" and self.cur.value == "(":
                depth += 1
            elif self.cur.kind == "OP" and self.cur.value == ")":
                depth -= 1
            self.advance()

    def _skip_static_assert(self) -> None:
        self.advance()
        if self.cur.kind == "OP" and self.cur.value == "(":
            self._skip_balanced_parens()
        self.match("OP", ";")

    # --- Lookahead Predicates -----------------------------------------------

    def _is_decl_start(self) -> bool:
        """Return True if current position begins a C11 declaration (typedef-aware!)."""
        saved = self.pos
        self._skip_gnu_junk()
        tok = self.cur
        res = False
        if tok.kind == "KW":
            if (
                tok.value in _STORAGE_KWS
                or tok.value in _FUNC_SPEC_KWS
                or tok.value in _QUAL_KWS
                or tok.value in _TYPE_SPEC_KWS
                or tok.value in _TYPEOF_KWS
                or tok.value in ("_Static_assert", "static_assert")
            ):
                res = True
        elif tok.kind == "IDENT":
            # A label `IDENT :` is never a declaration even if IDENT matches a typedef name!
            if self.peek(1).kind == "OP" and self.peek(1).value == ":":
                res = False
            elif self.is_typedef_name(tok.value):
                # Guard against calling a function/variable shadowed or casting:
                # If followed by `(` and NOT `(*` and NOT a declarator like `T (x);`,
                # check carefully: `MyInt *p;` -> next is `*` (True); `MyInt x;` -> next is IDENT (True).
                nxt = self.peek(1)
                if nxt.kind == "OP" and nxt.value in (".", "->", "[", "++", "--", "=", "+=", "-=", "*=", "/=", "%=", "&=", "|=", "^=", "<<=", ">>=", "?", ",", ";", "==", "!=", "<", "<=", ">", ">=", "+", "-", "/", "%", "&", "|", "^", "&&", "||", "<<", ">>"):
                    res = False
                else:
                    res = True
            elif self.peek(1).kind == "IDENT" and (
                not self._is_macro_prefix_ident(tok) or self.peek(1).line == tok.line
            ):
                res = True
        self.pos = saved
        return res

    def _is_type_name_start(self) -> bool:
        """Return True if current token can begin a C type-name (inside cast or sizeof)."""
        tok = self.cur
        if tok.kind == "KW":
            return tok.value in _QUAL_KWS or tok.value in _TYPE_SPEC_KWS or tok.value in _TYPEOF_KWS
        if tok.kind == "IDENT":
            return self.is_typedef_name(tok.value)
        return False

    # --- Top-Level Translation Unit -----------------------------------------

    def parse_translation_unit(self) -> None:
        while self.cur.kind != "EOF":
            leading_sec: List[str] = []
            self._skip_gnu_junk(section_out=leading_sec)
            if self.cur.kind == "EOF":
                break
            if self.match("OP", ";"):
                continue
            if self.cur.kind == "KW" and self.cur.value in ("_Static_assert", "static_assert"):
                self._skip_static_assert()
                continue
            if self._match_extern_linkage_block():
                continue
            self._parse_external_decl(leading_section=leading_sec[-1] if leading_sec else "")

    def _parse_external_decl(self, *, leading_section: str = "") -> None:
        start_tok = self.cur
        specs = self._parse_decl_specifiers(is_top_level=True)

        # Standalone `struct Foo { ... };` / `enum Kind { ... };` / `union U { ... };`
        if self.match("OP", ";"):
            return

        # Parse first declarator (may be a function definition if followed by `{`)
        first_decl_start = self.cur
        decl_sec: List[str] = []
        decl_asm_reg: List[str] = []
        name, final_type, fn_params, is_variadic = self._parse_declarator(
            specs.base_type,
            allow_abstract=False,
            section_out=decl_sec,
            asm_reg_out=decl_asm_reg if specs.is_register else None,
        )
        self._skip_trailing_attr_macros(
            section_out=decl_sec,
            asm_reg_out=decl_asm_reg if specs.is_register else None,
        )
        decl_link_section = decl_sec[-1] if decl_sec else (specs.link_section or leading_section)

        # Function definition: `ret fn(params) { ... }`
        if fn_params is not None and self.cur.kind == "OP" and self.cur.value == "{":
            self.push_scope()
            for p in fn_params:
                if p.name:
                    self.register_local_var(p.name, p.type)
            body = self._parse_block_no_scope()
            self.pop_scope()
            self.functions.append(
                CFuncDecl(
                    name=name,
                    ret_type=final_type,
                    params=fn_params,
                    body=body,
                    is_static=specs.is_static,
                    is_inline=specs.is_inline,
                    is_extern=specs.is_extern,
                    is_variadic=is_variadic,
                    span=self._span(start_tok),
                    link_section=decl_link_section,
                )
            )
            return

        # Otherwise: typedefs, function prototypes, or global variable declarations (possibly comma-separated)
        is_first = True
        while True:
            if not is_first:
                first_decl_start = self.cur
                decl_sec = []
                decl_asm_reg = []
                name, final_type, fn_params, is_variadic = self._parse_declarator(
                    specs.base_type,
                    allow_abstract=False,
                    section_out=decl_sec,
                    asm_reg_out=decl_asm_reg if specs.is_register else None,
                )
                self._skip_trailing_attr_macros(
                    section_out=decl_sec,
                    asm_reg_out=decl_asm_reg if specs.is_register else None,
                )
                decl_link_section = decl_sec[-1] if decl_sec else (specs.link_section or leading_section)
            is_first = False

            if specs.is_typedef:
                td_type = self._finalize_typedef_target(name, final_type, specs, first_decl_start)
                if fn_params is not None:
                    td_type = CType.fn_ptr(
                        ret=final_type,
                        params=tuple(p.type for p in fn_params),
                        name=name,
                        is_variadic=is_variadic,
                        ptr_depth=0,
                        c_name=name,
                    )
                self.register_typedef(name, td_type)
                self.typedefs.append(CTypedefDecl(name=name, target=td_type, span=self._span(start_tok)))
            elif fn_params is not None:
                self.functions.append(
                    CFuncDecl(
                        name=name,
                        ret_type=final_type,
                        params=fn_params,
                        body=None,
                        is_static=specs.is_static,
                        is_inline=specs.is_inline,
                        is_extern=specs.is_extern,
                        is_variadic=is_variadic,
                        span=self._span(start_tok),
                        link_section=decl_link_section,
                    )
                )
            else:
                init_expr: Optional[CExpr] = None
                if self.match("OP", "="):
                    init_expr = self._parse_initializer()
                    self._skip_gnu_junk()
                if name:
                    self.var_type_scopes[0][name] = final_type
                self.globals.append(
                    CGlobalVar(
                        name=name,
                        type=final_type,
                        init=init_expr,
                        is_static=specs.is_static,
                        is_extern=specs.is_extern,
                        is_const=specs.is_const or final_type.is_const,
                        is_register=specs.is_register,
                        asm_reg=decl_asm_reg[-1] if (specs.is_register and decl_asm_reg) else None,
                        span=self._span(start_tok),
                        link_section=decl_link_section,
                    )
                )

            if self.match("OP", ","):
                continue
            self.expect("OP", ";")
            break

    def _finalize_typedef_target(
        self,
        td_name: str,
        final_type: CType,
        specs: _DeclSpecs,
        span_tok: _Tok,
    ) -> CType:
        """Promote anonymous `typedef struct/union/enum { ... } Name;` to named top-level decl."""
        if (
            specs.anon_struct_fields is not None
            and final_type.kind == "struct"
            and final_type.name is None
            and final_type.ptr_depth == 0
            and not final_type.array_dims
        ):
            self.structs.append(
                CStructDecl(
                    name=td_name,
                    fields=specs.anon_struct_fields,
                    is_forward=False,
                    is_typedef=True,
                    span=self._span(span_tok),
                )
            )
            promoted = CType.struct(td_name, is_const=final_type.is_const, c_name=td_name)
            specs.base_type = promoted
            specs.anon_struct_fields = None
            return promoted

        if (
            specs.anon_union_fields is not None
            and final_type.kind == "union"
            and final_type.name is None
            and final_type.ptr_depth == 0
            and not final_type.array_dims
        ):
            self.unions.append(
                CUnionDecl(
                    name=td_name,
                    fields=specs.anon_union_fields,
                    is_forward=False,
                    is_typedef=True,
                    span=self._span(span_tok),
                )
            )
            promoted = CType.union(td_name, is_const=final_type.is_const, c_name=td_name)
            specs.base_type = promoted
            specs.anon_union_fields = None
            return promoted

        if (
            specs.anon_enum_items is not None
            and final_type.kind == "enum"
            and final_type.name is None
            and final_type.ptr_depth == 0
            and not final_type.array_dims
        ):
            self.enums.append(
                CEnumDecl(
                    name=td_name,
                    items=specs.anon_enum_items,
                    is_typedef=True,
                    span=self._span(span_tok),
                )
            )
            promoted = CType.enum(td_name, is_const=final_type.is_const, c_name=td_name)
            specs.base_type = promoted
            specs.anon_enum_items = None
            return promoted

        if final_type.kind == "fn_ptr" and final_type.name is None:
            return CType(
                kind="fn_ptr",
                bit_width=final_type.bit_width,
                is_signed=final_type.is_signed,
                ptr_depth=final_type.ptr_depth,
                is_const=final_type.is_const,
                is_restrict=final_type.is_restrict,
                is_volatile=final_type.is_volatile,
                ptr_const=final_type.ptr_const,
                ptr_restrict=final_type.ptr_restrict,
                array_dims=final_type.array_dims,
                name=td_name,
                params=final_type.params,
                ret=final_type.ret,
                is_variadic=final_type.is_variadic,
                c_name=td_name,
            )

        return CType(
            kind=final_type.kind,
            bit_width=final_type.bit_width,
            is_signed=final_type.is_signed,
            ptr_depth=final_type.ptr_depth,
            is_const=final_type.is_const,
            is_restrict=final_type.is_restrict,
            is_volatile=final_type.is_volatile,
            ptr_const=final_type.ptr_const,
            ptr_restrict=final_type.ptr_restrict,
            array_dims=final_type.array_dims,
            name=final_type.name,
            inline_fields=final_type.inline_fields,
            params=final_type.params,
            ret=final_type.ret,
            is_variadic=final_type.is_variadic,
            c_name=td_name,
        )

    # --- Declaration Specifiers ---------------------------------------------

    def _parse_decl_specifiers(
        self,
        *,
        is_top_level: bool = False,
        allow_unknown_ptr_typedef: bool = False,
        allow_unknown_scalar_cast: bool = False,
    ) -> _DeclSpecs:
        is_typedef = False
        is_static = False
        is_extern = False
        is_inline = False
        is_const = False
        is_volatile = False
        is_restrict = False
        is_register = False
        address_space: Optional[str] = None

        spec_words: List[str] = []
        resolved_type: Optional[CType] = None
        anon_struct_fields: Optional[Tuple[CField, ...]] = None
        anon_union_fields: Optional[Tuple[CField, ...]] = None
        anon_enum_items: Optional[Tuple[CEnumItem, ...]] = None
        tag_name: Optional[str] = None
        defined_agg = False
        sec_out: List[str] = []
        as_out: List[str] = []

        while True:
            self._skip_decl_macro_prefixes(
                has_type=(resolved_type is not None or bool(spec_words))
            )
            self._skip_gnu_junk(section_out=sec_out, address_space_out=as_out)
            if as_out:
                address_space = as_out[-1]
                as_out.clear()
            tok = self.cur
            if tok.kind == "KW":
                w = tok.value
                if w == "typedef":
                    is_typedef = True
                    self.advance()
                    continue
                if w == "static":
                    is_static = True
                    self.advance()
                    continue
                if w == "extern":
                    is_extern = True
                    self.advance()
                    continue
                if w in ("register", "auto", "_Thread_local"):
                    if w == "register":
                        is_register = True
                    self.advance()
                    continue
                if w in _FUNC_SPEC_KWS:
                    if w in ("inline", "__inline", "__inline__", "__forceinline"):
                        is_inline = True
                    self.advance()
                    continue
                if w in ("const", "__const", "__const__"):
                    is_const = True
                    self.advance()
                    continue
                if w in ("volatile", "__volatile", "__volatile__"):
                    is_volatile = True
                    self.advance()
                    continue
                if w in ("restrict", "__restrict", "__restrict__"):
                    is_restrict = True
                    self.advance()
                    continue
                if w in _ADDR_SPACE_KWS:
                    address_space = w
                    self.advance()
                    continue
                if w == "_Atomic":
                    self.advance()
                    if self.cur.kind == "OP" and self.cur.value == "(":
                        atomic_ty = self._try_parse_paren_type_name()
                        if atomic_ty is not None:
                            resolved_type = atomic_ty
                    continue
                if w in _TYPEOF_KWS:
                    self.advance()
                    ty = self._try_parse_paren_type_name()
                    if ty is None:
                        self.expect("OP", "(")
                        typeof_expr = self._parse_expr()
                        self.expect("OP", ")")
                        ty = CType(kind="typeof", c_name="__typeof__", typeof_expr=typeof_expr)
                    resolved_type = ty
                    continue
                if w in ("struct", "union"):
                    agg_ty, agg_fields, agg_tag, agg_def = self._parse_struct_or_union_spec(
                        is_top_level=is_top_level, is_typedef_ctx=is_typedef
                    )
                    resolved_type = agg_ty
                    tag_name = agg_tag
                    defined_agg = agg_def
                    if w == "struct" and agg_tag is None and agg_fields is not None:
                        anon_struct_fields = agg_fields
                    elif w == "union" and agg_tag is None and agg_fields is not None:
                        anon_union_fields = agg_fields
                    continue
                if w == "enum":
                    enum_ty, enum_items, enum_tag, enum_def = self._parse_enum_spec(
                        is_top_level=is_top_level, is_typedef_ctx=is_typedef
                    )
                    resolved_type = enum_ty
                    tag_name = enum_tag
                    defined_agg = enum_def
                    if enum_tag is None and enum_items is not None:
                        anon_enum_items = enum_items
                    continue
                if w in _TYPE_SPEC_KWS:
                    norm = "signed" if w in ("__signed", "__signed__") else w
                    spec_words.append(norm)
                    self.advance()
                    continue
                break

            # Typedef name ONLY if no type specifier has been seen yet!
            if tok.kind == "IDENT" and resolved_type is None and not spec_words:
                td = self.lookup_typedef(tok.value)
                if td is not None:
                    resolved_type = td
                    self.advance()
                    continue
                nxt = self.peek(1)
                if (
                    nxt.kind == "IDENT"
                    or (allow_unknown_scalar_cast and nxt.kind == "OP" and nxt.value == ")")
                    or (
                        (is_top_level or allow_unknown_ptr_typedef)
                        and (
                            (nxt.kind == "OP" and nxt.value == "*")
                            or (
                                nxt.kind == "OP"
                                and nxt.value == "("
                                and self.peek(2).kind == "OP"
                                and self.peek(2).value == "*"
                            )
                        )
                    )
                ):
                    resolved_type = CType.struct(tok.value, c_name=tok.value)
                    if is_top_level and self.scopes:
                        self.scopes[0][tok.value] = resolved_type
                    self.advance()
                    continue
            break

        if resolved_type is None:
            resolved_type = self._resolve_builtin_specifiers(spec_words)

        final_base = resolved_type.with_qualifiers(
            is_const=is_const,
            is_restrict=is_restrict,
            is_volatile=is_volatile,
            address_space=address_space,
        )
        return _DeclSpecs(
            base_type=final_base,
            is_typedef=is_typedef,
            is_static=is_static,
            is_extern=is_extern,
            is_inline=is_inline,
            is_const=is_const or final_base.is_const,
            is_register=is_register,
            anon_struct_fields=anon_struct_fields,
            anon_union_fields=anon_union_fields,
            anon_enum_items=anon_enum_items,
            tag_name=tag_name,
            defined_aggregate=defined_agg,
            link_section=sec_out[-1] if sec_out else "",
        )

    @staticmethod
    def _resolve_builtin_specifiers(words: List[str]) -> CType:
        if not words:
            return CType.prim("i32", c_name="int")
        has_unsigned = "unsigned" in words
        has_signed = "signed" in words
        long_count = words.count("long")
        has_short = "short" in words
        has_char = "char" in words
        has_void = "void" in words
        has_float = "float" in words
        has_double = "double" in words
        has_bool = "_Bool" in words
        raw_name = " ".join(words)

        if has_void:
            return CType.prim("void", c_name=raw_name)
        if has_bool:
            return CType.prim("bool", c_name=raw_name)
        if "__int8" in words:
            return CType.prim("u8" if has_unsigned else "i8", c_name=raw_name)
        if "__int16" in words:
            return CType.prim("u16" if has_unsigned else "i16", c_name=raw_name)
        if "__int32" in words:
            return CType.prim("u32" if has_unsigned else "i32", c_name=raw_name)
        if "__int64" in words:
            return CType.prim("u64" if has_unsigned else "i64", c_name=raw_name)
        if "__int128" in words or "__int128_t" in words:
            return CType.prim("u128" if has_unsigned else "i128", c_name=raw_name)
        if "__uint128_t" in words:
            return CType.prim("u128", c_name=raw_name)
        if has_float:
            return CType.prim("f32", c_name=raw_name)
        if has_double:
            return CType.prim("f64", c_name=raw_name)
        if has_char:
            return CType.prim("u8" if has_unsigned else "i8", c_name=raw_name)
        if has_short:
            return CType.prim("u16" if has_unsigned else "i16", c_name=raw_name)
        if long_count >= 1:
            return CType.prim("u64" if has_unsigned else "i64", c_name=raw_name)
        if has_unsigned:
            return CType.prim("u32", c_name=raw_name)
        if has_signed or "int" in words:
            return CType.prim("i32", c_name=raw_name)
        return CType.prim("i32", c_name=raw_name)

    # --- Struct / Union / Enum Specifiers -----------------------------------

    def _parse_struct_or_union_spec(
        self, *, is_top_level: bool, is_typedef_ctx: bool
    ) -> Tuple[CType, Optional[Tuple[CField, ...]], Optional[str], bool]:
        kw_tok = self.advance()  # "struct" or "union"
        is_union = kw_tok.value == "union"
        self._skip_gnu_junk()

        tag: Optional[str] = None
        if self.cur.kind == "IDENT":
            tag = self.advance().value
            self._skip_gnu_junk()

        fields: Optional[Tuple[CField, ...]] = None
        defined = False
        if self.match("OP", "{"):
            defined = True
            field_list: List[CField] = []
            while self.cur.kind != "EOF" and not (self.cur.kind == "OP" and self.cur.value == "}"):
                self._skip_gnu_junk()
                if self.match("OP", ";"):
                    continue
                if self.cur.kind == "KW" and self.cur.value in ("_Static_assert", "static_assert"):
                    self._skip_static_assert()
                    continue
                field_list.extend(self._parse_struct_field_decl())
            self.expect("OP", "}")
            self._skip_gnu_junk()
            fields = tuple(field_list)

            if tag is not None:
                if is_union:
                    self.unions.append(
                        CUnionDecl(
                            name=tag,
                            fields=fields,
                            is_forward=False,
                            is_typedef=is_typedef_ctx,
                            span=self._span(kw_tok),
                        )
                    )
                else:
                    self.structs.append(
                        CStructDecl(
                            name=tag,
                            fields=fields,
                            is_forward=False,
                            is_typedef=is_typedef_ctx,
                            span=self._span(kw_tok),
                        )
                    )
        elif tag is not None and is_top_level and not is_typedef_ctx and self.cur.kind == "OP" and self.cur.value == ";":
            # Pure forward declaration `struct Node;`
            if is_union:
                self.unions.append(
                    CUnionDecl(name=tag, fields=(), is_forward=True, is_typedef=False, span=self._span(kw_tok))
                )
            else:
                self.structs.append(
                    CStructDecl(name=tag, fields=(), is_forward=True, is_typedef=False, span=self._span(kw_tok))
                )

        if is_union:
            ty = CType.union(tag, inline_fields=fields if (tag is None and fields is not None) else ())
        else:
            ty = CType.struct(tag, inline_fields=fields if (tag is None and fields is not None) else ())
        return (ty, fields, tag, defined)

    def _try_parse_stdmethod_field(self) -> Optional[List[CField]]:
        """Parse COM vtable declarations `STDMETHOD_(ret, name)(params);` and `STDMETHOD(name)(params);`."""
        tok = self.cur
        if (
            tok.kind != "IDENT"
            or tok.value not in ("STDMETHOD_", "STDMETHOD")
            or self.peek(1).kind != "OP"
            or self.peek(1).value != "("
        ):
            return None
        is_typed = tok.value == "STDMETHOD_"
        self.advance()
        self.expect("OP", "(")
        if is_typed:
            ret_ty = self._parse_abstract_type_name()
            self.expect("OP", ",")
        else:
            ret_ty = CType.prim("i32", c_name="HRESULT")
        fname = self.expect("IDENT").value
        self.expect("OP", ")")
        fn_params, is_var = self._parse_param_list()
        self._skip_trailing_attr_macros()
        self.expect("OP", ";")
        ftype = CType.fn_ptr(
            ret=ret_ty,
            params=tuple(p.type for p in fn_params),
            is_variadic=is_var,
            ptr_depth=1,
        )
        return [CField(name=fname, type=ftype, span=self._span(tok))]

    def _parse_struct_field_decl(self) -> List[CField]:
        std_fields = self._try_parse_stdmethod_field()
        if std_fields is not None:
            return std_fields
        start_tok = self.cur
        specs = self._parse_decl_specifiers(is_top_level=False, allow_unknown_ptr_typedef=True)
        # C11 anonymous struct/union field: `union { int a; float b; };`
        if self.match("OP", ";"):
            return [
                CField(
                    name="",
                    type=specs.base_type,
                    is_anonymous=True,
                    span=self._span(start_tok),
                )
            ]

        fields: List[CField] = []
        while True:
            self._skip_gnu_junk()
            # Unnamed bitfield `unsigned : 4;`
            if self.cur.kind == "OP" and self.cur.value == ":":
                self.advance()
                bf_expr = self._parse_conditional_expr()
                bf_ev = _eval_const_int_expr(bf_expr, self.const_env)
                bf_w = bf_ev[0] if bf_ev is not None else None
                self._skip_trailing_attr_macros()
                fields.append(
                    CField(name="", type=specs.base_type, bitfield_width=bf_w, is_anonymous=True, span=self._span(start_tok))
                )
            else:
                fname, ftype, fn_params, is_var = self._parse_declarator(specs.base_type, allow_abstract=False)
                if fn_params is not None:
                    ftype = CType.fn_ptr(
                        ret=ftype,
                        params=tuple(p.type for p in fn_params),
                        is_variadic=is_var,
                        ptr_depth=1,
                    )
                self._skip_trailing_attr_macros()
                bf_w = None
                if self.match("OP", ":"):
                    bf_expr = self._parse_conditional_expr()
                    bf_ev = _eval_const_int_expr(bf_expr, self.const_env)
                    bf_w = bf_ev[0] if bf_ev is not None else None
                    self._skip_trailing_attr_macros()
                fields.append(CField(name=fname, type=ftype, bitfield_width=bf_w, span=self._span(start_tok)))
            if self.match("OP", ","):
                continue
            self.expect("OP", ";")
            break
        return fields

    def _parse_enum_spec(
        self, *, is_top_level: bool, is_typedef_ctx: bool
    ) -> Tuple[CType, Optional[Tuple[CEnumItem, ...]], Optional[str], bool]:
        kw_tok = self.advance()  # "enum"
        self._skip_gnu_junk()

        tag: Optional[str] = None
        if self.cur.kind == "IDENT":
            tag = self.advance().value
            self._skip_gnu_junk()

        items: Optional[Tuple[CEnumItem, ...]] = None
        defined = False
        if self.match("OP", "{"):
            defined = True
            item_list: List[CEnumItem] = []
            next_val: Optional[int] = 0
            while self.cur.kind != "EOF" and not (self.cur.kind == "OP" and self.cur.value == "}"):
                it_tok = self.expect("IDENT")
                self._skip_gnu_junk()
                val_expr: Optional[CExpr] = None
                resolved_val: Optional[int] = next_val
                if self.match("OP", "="):
                    val_expr = self._parse_conditional_expr()
                    ev = _eval_const_int_expr(val_expr, self.const_env)
                    resolved_val = ev[0] if ev is not None else None
                if resolved_val is not None:
                    self.const_env[it_tok.value] = resolved_val
                    next_val = resolved_val + 1
                else:
                    next_val = None
                item_list.append(
                    CEnumItem(
                        name=it_tok.value,
                        value=val_expr,
                        resolved_value=resolved_val,
                        span=self._span(it_tok),
                    )
                )
                self._skip_gnu_junk()
                if not self.match("OP", ","):
                    break
            self.expect("OP", "}")
            self._skip_gnu_junk()
            items = tuple(item_list)
            if tag is not None or (is_top_level and not is_typedef_ctx):
                self.enums.append(
                    CEnumDecl(
                        name=tag or "",
                        items=items,
                        is_typedef=is_typedef_ctx,
                        span=self._span(kw_tok),
                    )
                )

        return (CType.enum(tag), items, tag, defined)

    # --- Declarators (Pointers, Arrays, Function Pointers, Abstract) --------

    def _parse_declarator(
        self,
        base_type: CType,
        *,
        allow_abstract: bool,
        section_out: Optional[List[str]] = None,
        asm_reg_out: Optional[List[str]] = None,
    ) -> Tuple[str, CType, Optional[Tuple[CParam, ...]], bool]:
        name, mods = self._parse_declarator_mods(
            allow_abstract=allow_abstract,
            section_out=section_out,
            asm_reg_out=asm_reg_out,
        )
        final_type, fn_params, is_variadic = _apply_declarator_mods(base_type, mods)
        return (name, final_type, fn_params, is_variadic)

    def _parse_declarator_mods(
        self,
        *,
        allow_abstract: bool,
        section_out: Optional[List[str]] = None,
        asm_reg_out: Optional[List[str]] = None,
    ) -> Tuple[str, List[_DeclMod]]:
        # 1. Leading pointer qualifiers: `[__cdecl|__attribute__]* * [const|volatile|restrict]*`
        self._skip_gnu_junk(section_out=section_out)
        ptr_mods: List[_DeclMod] = []
        while self.match("OP", "*"):
            p_const = False
            p_restrict = False
            p_volatile = False
            p_as_out: List[str] = []
            p_address_space: Optional[str] = None
            self._skip_declarator_convention_macros(
                before_ident=True,
                section_out=section_out,
                address_space_out=p_as_out,
            )
            if p_as_out:
                p_address_space = p_as_out[-1]
                p_as_out.clear()
            while True:
                self._skip_gnu_junk(section_out=section_out, address_space_out=p_as_out)
                if p_as_out:
                    p_address_space = p_as_out[-1]
                    p_as_out.clear()
                if self.cur.kind == "KW" and self.cur.value in ("const", "__const", "__const__"):
                    p_const = True
                    self.advance()
                elif self.cur.kind == "KW" and self.cur.value in ("restrict", "__restrict", "__restrict__"):
                    p_restrict = True
                    self.advance()
                elif self.cur.kind == "KW" and self.cur.value in ("volatile", "__volatile", "__volatile__"):
                    p_volatile = True
                    self.advance()
                elif self.cur.kind == "KW" and self.cur.value in _ADDR_SPACE_KWS:
                    p_address_space = self.cur.value
                    self.advance()
                elif self.cur.kind == "KW" and self.cur.value in (
                    "_Nullable",
                    "_Nonnull",
                    "_Null_unspecified",
                    "__nullable",
                    "__nonnull",
                    "_Atomic",
                ):
                    self.advance()
                else:
                    break
            ptr_mods.append(
                _PtrMod(
                    is_const=p_const,
                    is_restrict=p_restrict,
                    is_volatile=p_volatile,
                    address_space=p_address_space,
                )
            )

        self._skip_gnu_junk(section_out=section_out)

        # 2. Direct-declarator core: `(` inner-declarator `)` | IDENT | empty (abstract)
        inner_name = ""
        inner_mods: List[_DeclMod] = []

        if self.cur.kind == "OP" and self.cur.value == "(":
            # Distinguish grouped nested declarator `(*fn)` / `(*arr[4])` from abstract fn param list `(int, void *)`
            if self._is_grouped_declarator_paren(allow_abstract=allow_abstract):
                self.advance()  # '('
                self._skip_declarator_convention_macros()
                inner_name, inner_mods = self._parse_declarator_mods(
                    allow_abstract=allow_abstract, section_out=section_out
                )
                self.expect("OP", ")")
        elif self.cur.kind == "IDENT":
            inner_name = self.advance().value
        elif not allow_abstract:
            tok = self.cur
            raise CLiftParseError(
                f"Expected declarator identifier, got {tok.kind}({tok.value!r})",
                line=tok.line,
                col=tok.col,
                filename=self.filename,
            )

        # 3. Postfix suffixes: `[len?]` and `(params)`
        suffix_mods: List[_DeclMod] = []
        while True:
            self._skip_gnu_junk(section_out=section_out, asm_reg_out=asm_reg_out)
            if self.match("OP", "["):
                # Optional C99 `static` / type qualifiers inside array declarator `[static const 4]`
                while self.cur.kind == "KW" and (self.cur.value == "static" or self.cur.value in _QUAL_KWS):
                    self.advance()
                arr_len: Optional[int] = None
                if self.match("OP", "*"):
                    arr_len = None
                elif not (self.cur.kind == "OP" and self.cur.value == "]"):
                    len_expr = self._parse_assignment_expr()
                    ev = _eval_const_int_expr(len_expr, self.const_env, self._lookup_var_type)
                    arr_len = ev[0] if ev is not None else None
                self.expect("OP", "]")
                suffix_mods.append(_ArrayMod(length=arr_len))
            elif self.cur.kind == "OP" and self.cur.value == "(":
                params, is_var = self._parse_param_list()
                suffix_mods.append(_FuncMod(params=params, is_variadic=is_var))
            else:
                break

        # Combine outermost -> innermost: ptr_mods, then suffix_mods, then inner_mods
        combined: List[_DeclMod] = []
        combined.extend(ptr_mods)
        combined.extend(suffix_mods)
        combined.extend(inner_mods)
        return (inner_name, combined)

    def _is_grouped_declarator_paren(self, *, allow_abstract: bool) -> bool:
        """Check whether `(` opens a grouped declarator like `(*fp)` or `(__cdecl *fp)` rather than a parameter list."""
        saved = self.pos
        self.advance()  # '('
        self._skip_gnu_junk()
        nxt = self.cur
        self.pos = saved
        if nxt.kind == "OP" and nxt.value in ("*", "(", "["):
            return True
        if nxt.kind == "OP" and nxt.value == ")":
            return False  # `()` is empty parameter list
        if not allow_abstract:
            # In a concrete declarator without an identifier yet, `(` MUST be a grouped declarator
            # unless it's starting a param list (which cannot happen before the name).
            return True
        # In an abstract declarator, if `(` is followed by a type specifier/qualifier or typedef,
        # it is a function parameter list `(int, void *)`, NOT a grouped declarator.
        if nxt.kind == "KW" and (nxt.value in _QUAL_KWS or nxt.value in _TYPE_SPEC_KWS or nxt.value in _STORAGE_KWS):
            return False
        if nxt.kind == "IDENT" and self.is_typedef_name(nxt.value):
            return False
        return True

    def _parse_param_list(self) -> Tuple[Tuple[CParam, ...], bool]:
        self.expect("OP", "(")
        params: List[CParam] = []
        is_variadic = False

        if self.match("OP", ")"):
            return ((), False)

        # Single `(void)` means 0 parameters in C11
        if (
            self.cur.kind == "KW"
            and self.cur.value == "void"
            and self.peek(1).kind == "OP"
            and self.peek(1).value == ")"
        ):
            self.advance()
            self.advance()
            return ((), False)

        # COM `THIS` / `THIS_` parameter prefix macros
        if self.cur.kind == "IDENT" and self.cur.value in ("THIS", "THIS_"):
            this_tok = self.advance()
            this_ty = CType.prim("void", ptr_depth=1, c_name="void *")
            params.append(CParam(name=this_tok.value, type=this_ty, span=self._span(this_tok)))
            if this_tok.value == "THIS":
                if self.match("OP", ")"):
                    return (tuple(params), False)
                self.match("OP", ",")
            elif self.match("OP", ")"):
                return (tuple(params), False)
            else:
                self.match("OP", ",")

        while True:
            self._skip_gnu_junk()
            if self.match("OP", "..."):
                is_variadic = True
                break
            p_start = self.cur
            p_specs = self._parse_decl_specifiers(is_top_level=False, allow_unknown_ptr_typedef=True)
            p_name, p_type, fn_params, fn_var = self._parse_declarator(p_specs.base_type, allow_abstract=True)
            self._skip_trailing_attr_macros()
            if fn_params is not None:
                # Parameter declared with function type decays to function pointer in C11
                p_type = CType.fn_ptr(
                    ret=p_type,
                    params=tuple(pp.type for pp in fn_params),
                    is_variadic=fn_var,
                    ptr_depth=1,
                )
            params.append(CParam(name=p_name, type=p_type, span=self._span(p_start)))
            if self.match("OP", ","):
                continue
            break

        self.expect("OP", ")")
        return (tuple(params), is_variadic)

    def _parse_abstract_type_name(self) -> CType:
        """Parse a bare type-name (`double`, `long double`, `uint8_t`) used as a builtin argument."""
        self._skip_gnu_junk()
        specs = self._parse_decl_specifiers(is_top_level=False, allow_unknown_ptr_typedef=True)
        _, ty, _, _ = self._parse_declarator(specs.base_type, allow_abstract=True)
        return ty

    def _try_parse_paren_type_name(self, *, allow_unknown_scalar_cast: bool = False) -> Optional[CType]:
        """Try parsing `( TypeName )` at current `(`. Backtracks cleanly on failure."""
        if not (self.cur.kind == "OP" and self.cur.value == "("):
            return None
        saved = self.pos
        saved_structs = len(self.structs)
        saved_unions = len(self.unions)
        saved_enums = len(self.enums)
        try:
            self.advance()  # '('
            self._skip_gnu_junk()
            self._skip_decl_macro_prefixes(has_type=False)
            self._skip_gnu_junk()
            is_unknown_ptr_cast = (
                self.cur.kind == "IDENT"
                and not self.is_typedef_name(self.cur.value)
                and self.peek(1).kind == "OP"
                and self.peek(1).value == "*"
                and (
                    (self.peek(2).kind == "OP" and self.peek(2).value in (")", "*"))
                    or (self.peek(2).kind == "KW" and self.peek(2).value in _QUAL_KWS)
                )
            )
            is_unknown_scalar_cast = (
                allow_unknown_scalar_cast
                and self.cur.kind == "IDENT"
                and not self.is_typedef_name(self.cur.value)
                and self.peek(1).kind == "OP"
                and self.peek(1).value == ")"
                and (
                    self.peek(2).kind in ("IDENT", "INT", "FLOAT", "CHAR", "STR")
                    or (self.peek(2).kind == "OP" and self.peek(2).value in ("!", "~", "{"))
                    or (self.peek(2).kind == "KW" and self.peek(2).value in ("sizeof", "_Alignof"))
                )
            )
            if not self._is_type_name_start() and not is_unknown_ptr_cast and not is_unknown_scalar_cast:
                self.pos = saved
                return None
            specs = self._parse_decl_specifiers(
                is_top_level=False,
                allow_unknown_ptr_typedef=is_unknown_ptr_cast,
                allow_unknown_scalar_cast=is_unknown_scalar_cast,
            )
            name, ty, fn_params, fn_var = self._parse_declarator(specs.base_type, allow_abstract=True)
            if name != "":
                self.pos = saved
                return None
            if fn_params is not None:
                ty = CType.fn_ptr(
                    ret=ty,
                    params=tuple(p.type for p in fn_params),
                    is_variadic=fn_var,
                    ptr_depth=0,
                )
            if not self.match("OP", ")"):
                self.pos = saved
                return None
            return ty
        except CLiftParseError:
            self.pos = saved
            del self.structs[saved_structs:]
            del self.unions[saved_unions:]
            del self.enums[saved_enums:]
            return None

    # --- Statements ---------------------------------------------------------

    def _parse_block(self) -> CBlock:
        self.push_scope()
        blk = self._parse_block_no_scope()
        self.pop_scope()
        return blk

    def _parse_block_no_scope(self) -> CBlock:
        open_tok = self.expect("OP", "{")
        stmts: List[CStmt] = []
        while self.cur.kind != "EOF" and not (self.cur.kind == "OP" and self.cur.value == "}"):
            self._skip_gnu_junk(keep_asm=True)
            if self.cur.kind == "OP" and self.cur.value == "}":
                break
            if self.cur.kind == "KW" and self.cur.value in ("_Static_assert", "static_assert"):
                self._skip_static_assert()
                continue
            if self._is_decl_start():
                stmts.extend(self._parse_local_decl())
            elif (
                self._is_macro_prefix_ident(self.cur)
                and self.peek(1).line > self.cur.line
                and (
                    self.peek(1).kind in ("IDENT", "KW")
                    or (self.peek(1).kind == "OP" and self.peek(1).value == "}")
                )
            ):
                self.advance()
            else:
                dm = self._try_parse_decl_macro_stmt()
                if dm is not None:
                    stmts.extend(dm)
                else:
                    stmts.append(self._parse_stmt())
        close_tok = self.expect("OP", "}")
        return CBlock(stmts=tuple(stmts), span=self._span(open_tok, close_tok))

    def _try_parse_decl_macro_stmt(self) -> Optional[List[CStmt]]:
        """Parse declaration-wrapper macros such as `STBI__SIMD_ALIGN(short, data[64]);`."""
        t2 = self.peek(2)
        if not (
            self.cur.kind == "IDENT"
            and self._is_macro_prefix_ident(self.cur)
            and self.peek(1).kind == "OP"
            and self.peek(1).value == "("
            and (
                (t2.kind == "KW" and (t2.value in _TYPE_SPEC_KWS or t2.value in _QUAL_KWS))
                or (t2.kind == "IDENT" and self.is_typedef_name(t2.value))
            )
        ):
            return None
        saved = self.pos
        try:
            start_tok = self.advance()
            self.expect("OP", "(")
            specs = self._parse_decl_specifiers(is_top_level=False)
            self.expect("OP", ",")
            name, ftype, _, _ = self._parse_declarator(specs.base_type, allow_abstract=False)
            self.expect("OP", ")")
            self.expect("OP", ";")
            self.register_local_var(name, ftype)
            return [
                CVarDecl(
                    name=name,
                    type=ftype,
                    init=None,
                    is_static=specs.is_static,
                    is_const=specs.is_const or ftype.is_const,
                    span=self._span(start_tok),
                )
            ]
        except CLiftParseError:
            self.pos = saved
            return None

    def _parse_local_decl(self, *, consume_semi: bool = True) -> List[CStmt]:
        start_tok = self.cur
        specs = self._parse_decl_specifiers(is_top_level=False)
        if consume_semi and self.match("OP", ";"):
            return []

        decls: List[CStmt] = []
        while True:
            decl_tok = self.cur
            decl_asm_reg: List[str] = []
            name, ftype, fn_params, fn_var = self._parse_declarator(
                specs.base_type,
                allow_abstract=False,
                asm_reg_out=decl_asm_reg if specs.is_register else None,
            )
            self._skip_trailing_attr_macros(
                asm_reg_out=decl_asm_reg if specs.is_register else None,
            )
            if specs.is_typedef:
                td_type = self._finalize_typedef_target(name, ftype, specs, decl_tok)
                if fn_params is not None:
                    td_type = CType.fn_ptr(
                        ret=ftype,
                        params=tuple(p.type for p in fn_params),
                        name=name,
                        is_variadic=fn_var,
                        ptr_depth=0,
                        c_name=name,
                    )
                self.register_typedef(name, td_type)
            else:
                init_expr: Optional[CExpr] = None
                if self.match("OP", "="):
                    init_expr = self._parse_initializer()
                    self._skip_gnu_junk()
                self.register_local_var(name, ftype)
                decls.append(
                    CVarDecl(
                        name=name,
                        type=ftype,
                        init=init_expr,
                        is_static=specs.is_static,
                        is_const=specs.is_const or ftype.is_const,
                        is_register=specs.is_register,
                        asm_reg=decl_asm_reg[-1] if (specs.is_register and decl_asm_reg) else None,
                        span=self._span(start_tok),
                    )
                )
            if self.match("OP", ","):
                continue
            if consume_semi:
                self.expect("OP", ";")
            break
        return decls

    def _parse_asm_stmt(self) -> CAsmStmt:
        start = self.advance()  # asm / __asm / __asm__
        is_volatile = False
        is_goto = False
        while self.cur.kind == "KW" and self.cur.value in (
            "volatile", "__volatile", "__volatile__", "inline", "__inline", "__inline__", "goto"
        ):
            qv = self.advance().value
            if "volatile" in qv:
                is_volatile = True
            if qv == "goto":
                is_goto = True
        tpl_parts: List[str] = []
        raw_parts: List[str] = []
        if self.cur.kind == "OP" and self.cur.value == "(":
            self.advance()
            depth = 1
            in_tpl = True
            while depth > 0 and self.cur.kind != "EOF":
                t = self.advance()
                if t.kind == "OP" and t.value == "(":
                    depth += 1
                    raw_parts.append("(")
                elif t.kind == "OP" and t.value == ")":
                    depth -= 1
                    if depth > 0:
                        raw_parts.append(")")
                else:
                    if in_tpl and depth == 1:
                        if t.kind == "STR":
                            sv = str(t.value)
                            if len(sv) >= 2 and sv[0] == '"' and sv[-1] == '"':
                                sv = sv[1:-1]
                            tpl_parts.append(sv)
                        elif t.kind == "OP" and t.value == ":":
                            in_tpl = False
                    raw_parts.append(str(t.value))
        elif self.cur.kind == "OP" and self.cur.value == "{":
            self.advance()
            depth = 1
            while depth > 0 and self.cur.kind != "EOF":
                t = self.advance()
                if t.kind == "OP" and t.value == "{":
                    depth += 1
                elif t.kind == "OP" and t.value == "}":
                    depth -= 1
                else:
                    raw_parts.append(str(t.value))
        self.match("OP", ";")
        return CAsmStmt(
            template="".join(tpl_parts),
            is_volatile=is_volatile,
            is_goto=is_goto,
            raw_body=" ".join(raw_parts)[:240],
            span=self._span(start),
        )

    def _parse_stmt(self) -> CStmt:
        self._skip_gnu_junk(keep_asm=True)
        tok = self.cur
        if tok.kind == "KW" and tok.value in ("__asm__", "__asm", "asm"):
            return self._parse_asm_stmt()

        if tok.kind == "OP" and tok.value == "{":
            return self._parse_block()
        if tok.kind == "OP" and tok.value == ";":
            self.advance()
            return CEmptyStmt(span=self._span(tok, tok))

        # Labeled statement: `name: stmt`
        if tok.kind == "IDENT" and self.peek(1).kind == "OP" and self.peek(1).value == ":":
            lbl_tok = self.advance()
            self.advance()  # ':'
            # C23 / GCC allow label right before `}`
            if self.cur.kind == "OP" and self.cur.value == "}":
                return CLabel(name=lbl_tok.value, stmt=CEmptyStmt(span=self._span(lbl_tok)), span=self._span(lbl_tok))
            inner: CStmt
            if self._is_decl_start():
                decls = self._parse_local_decl()
                inner = decls[0] if len(decls) == 1 else CBlock(stmts=tuple(decls), span=self._span(lbl_tok))
            else:
                inner = self._parse_stmt()
            return CLabel(name=lbl_tok.value, stmt=inner, span=self._span(lbl_tok))

        if tok.kind == "KW":
            if tok.value == "if":
                return self._parse_if()
            if tok.value == "for":
                return self._parse_for()
            if tok.value == "while":
                return self._parse_while()
            if tok.value == "do":
                return self._parse_do_while()
            if tok.value == "switch":
                return self._parse_switch()
            if tok.value == "return":
                return self._parse_return()
            if tok.value == "break":
                self.advance()
                self.expect("OP", ";")
                return CBreak(span=self._span(tok))
            if tok.value == "continue":
                self.advance()
                self.expect("OP", ";")
                return CContinue(span=self._span(tok))
            if tok.value == "case":
                c_tok = self.advance()
                c_val = self._parse_conditional_expr()
                self.expect("OP", ":")
                lbl_name = f"__case_{c_tok.line}_{c_tok.col}"
                if isinstance(c_val, CIntLit):
                    lbl_name = f"__case_{c_val.value}"
                if self.cur.kind == "OP" and self.cur.value == "}":
                    return CLabel(name=lbl_name, stmt=CEmptyStmt(span=self._span(c_tok)), span=self._span(c_tok))
                if self._is_decl_start():
                    decls = self._parse_local_decl()
                    inner_c: CStmt = decls[0] if len(decls) == 1 else CBlock(stmts=tuple(decls), span=self._span(c_tok))
                else:
                    inner_c = self._parse_stmt()
                return CLabel(name=lbl_name, stmt=inner_c, span=self._span(c_tok))
            if tok.value == "default":
                d_tok = self.advance()
                self.expect("OP", ":")
                lbl_d = f"__default_{d_tok.line}_{d_tok.col}"
                if self.cur.kind == "OP" and self.cur.value == "}":
                    return CLabel(name=lbl_d, stmt=CEmptyStmt(span=self._span(d_tok)), span=self._span(d_tok))
                if self._is_decl_start():
                    decls = self._parse_local_decl()
                    inner_d: CStmt = decls[0] if len(decls) == 1 else CBlock(stmts=tuple(decls), span=self._span(d_tok))
                else:
                    inner_d = self._parse_stmt()
                return CLabel(name=lbl_d, stmt=inner_d, span=self._span(d_tok))
            if tok.value == "goto":
                self.advance()
                if self.cur.kind == "OP" and self.cur.value == "*":
                    self.advance()
                    target = self._parse_expr()
                    self.expect("OP", ";")
                    return CGotoExpr(target=target, span=self._span(tok))
                lbl = self.expect("IDENT")
                self.expect("OP", ";")
                return CGoto(label=lbl.value, span=self._span(tok))

        expr = self._parse_expr()
        # An un-preprocessed `MACRO(...)` expanding to statements is written without `;`
        # (`STBI__IDCT_1D(...)`, `cJSON_ArrayForEach(x, a) { ... }`).
        if not (self.cur.kind == "OP" and self.cur.value == ";"):
            callee = expr.callee if isinstance(expr, CCall) else None
            if isinstance(callee, CIdent):
                control = self.stmt_macros.get(callee.name)
                if control is not None and len(control.params) == len(expr.args):
                    expanded = subst_macro_idents(control.body, dict(zip(control.params, expr.args)))
                    if isinstance(expanded, (CFor, CWhile)):
                        return replace(expanded, body=self._parse_stmt())
                    return expanded  # type: ignore[return-value]
            if isinstance(callee, CIdent) and (
                callee.name.isupper() or (self.cur.kind == "OP" and self.cur.value == "{")
            ):
                return CExprStmt(expr=expr, span=self._span(tok))
        self.expect("OP", ";")
        return CExprStmt(expr=expr, span=self._span(tok))

    def _parse_if(self) -> CIf:
        start = self.expect("KW", "if")
        self.expect("OP", "(")
        cond = self._parse_expr()
        self.expect("OP", ")")
        then_br = self._parse_stmt()
        else_br: Optional[CStmt] = None
        if self.match("KW", "else"):
            else_br = self._parse_stmt()
        return CIf(cond=cond, then_branch=then_br, else_branch=else_br, span=self._span(start))

    def _parse_for(self) -> CFor:
        start = self.expect("KW", "for")
        self.expect("OP", "(")
        self.push_scope()

        init: Optional[Union[CStmt, CExpr]] = None
        if self.match("OP", ";"):
            init = None
        elif self._is_decl_start():
            decls = self._parse_local_decl(consume_semi=True)
            if len(decls) == 1:
                init = decls[0]
            elif len(decls) > 1:
                init = CBlock(stmts=tuple(decls), span=self._span(start))
        else:
            init = self._parse_expr()
            self.expect("OP", ";")

        cond: Optional[CExpr] = None
        if not (self.cur.kind == "OP" and self.cur.value == ";"):
            cond = self._parse_expr()
        self.expect("OP", ";")

        step: Optional[CExpr] = None
        if not (self.cur.kind == "OP" and self.cur.value == ")"):
            step = self._parse_expr()
        self.expect("OP", ")")

        body = self._parse_stmt()
        self.pop_scope()
        return CFor(init=init, cond=cond, step=step, body=body, span=self._span(start))

    def _parse_while(self) -> CWhile:
        start = self.expect("KW", "while")
        self.expect("OP", "(")
        cond = self._parse_expr()
        self.expect("OP", ")")
        body = self._parse_stmt()
        return CWhile(cond=cond, body=body, span=self._span(start))

    def _parse_do_while(self, *, expect_semi: bool = True) -> CDoWhile:
        start = self.expect("KW", "do")
        body = self._parse_stmt()
        self.expect("KW", "while")
        self.expect("OP", "(")
        cond = self._parse_expr()
        self.expect("OP", ")")
        if expect_semi:
            self.expect("OP", ";")
        return CDoWhile(body=body, cond=cond, span=self._span(start))

    def _parse_return(self) -> CReturn:
        start = self.expect("KW", "return")
        if self.match("OP", ";"):
            return CReturn(value=None, span=self._span(start))
        val = self._parse_expr()
        self.expect("OP", ";")
        return CReturn(value=val, span=self._span(start))

    def _parse_switch(self) -> CSwitch:
        start = self.expect("KW", "switch")
        self.expect("OP", "(")
        expr = self._parse_expr()
        self.expect("OP", ")")
        open_tok = self.expect("OP", "{")
        self.push_scope()

        raw_cases: List[Tuple[Optional[CExpr], bool, List[CStmt], _Tok]] = []
        preamble_stmts: List[CStmt] = []

        while self.cur.kind != "EOF" and not (self.cur.kind == "OP" and self.cur.value == "}"):
            self._skip_gnu_junk(keep_asm=True)
            if self.cur.kind == "OP" and self.cur.value == "}":
                break
            if self.cur.kind == "KW" and self.cur.value == "case":
                c_tok = self.advance()
                val = self._parse_conditional_expr()
                if self.match("OP", "..."):
                    hi_val = self._parse_conditional_expr()
                    self.expect("OP", ":")
                    def _const_i(e: CExpr) -> Optional[int]:
                        if isinstance(e, CIntLit):
                            return e.value
                        if isinstance(e, CCharLit):
                            return int(e.value) if isinstance(e.value, int) else (ord(e.value[0]) if e.value else 0)
                        if isinstance(e, CUnaryOp) and e.op == "-":
                            iv = _const_i(e.operand)
                            return -iv if iv is not None else None
                        return None
                    lo_i, hi_i = _const_i(val), _const_i(hi_val)
                    if lo_i is not None and hi_i is not None and 0 <= (hi_i - lo_i) <= 255:
                        for kv in range(lo_i, hi_i + 1):
                            raw_cases.append((CIntLit(value=kv, span=self._span(c_tok)), False, [], c_tok))
                    else:
                        raw_cases.append((val, False, [], c_tok))
                    continue
                self.expect("OP", ":")
                raw_cases.append((val, False, [], c_tok))
                continue
            if self.cur.kind == "KW" and self.cur.value == "default":
                d_tok = self.advance()
                self.expect("OP", ":")
                raw_cases.append((None, True, [], d_tok))
                continue
            # Regular statement or declaration inside switch arm
            if self._is_decl_start():
                items = self._parse_local_decl()
            else:
                items = [self._parse_stmt()]
            if raw_cases:
                raw_cases[-1][2].extend(items)
            else:
                preamble_stmts.extend(items)

        close_tok = self.expect("OP", "}")
        self.pop_scope()

        cases: List[CCase] = []
        num_cases = len(raw_cases)
        for idx, (val, is_def, stmts, c_tok) in enumerate(raw_cases):
            stmts_t = tuple(stmts)
            is_last = idx == num_cases - 1
            falls_through = (not is_last) and (not _stmts_terminate(stmts_t))
            cases.append(
                CCase(
                    value=val,
                    stmts=stmts_t,
                    is_default=is_def,
                    falls_through=falls_through,
                    span=self._span(c_tok),
                )
            )

        body_blk = CBlock(stmts=tuple(preamble_stmts), span=self._span(open_tok, close_tok)) if preamble_stmts else None
        return CSwitch(expr=expr, cases=tuple(cases), body=body_blk, span=self._span(start, close_tok))

    # --- Initializers -------------------------------------------------------

    def _parse_initializer(self, *, target_type: Optional[CType] = None) -> CExpr:
        self._skip_gnu_junk()
        if self.cur.kind == "OP" and self.cur.value == "{":
            return self._parse_init_list(target_type=target_type)
        macro = self.init_macros.get(self.cur.value) if self.cur.kind == "IDENT" else None
        if macro is not None and self.peek(1).kind == "OP" and self.peek(1).value == "(":
            self.advance()
            self.expect("OP", "(")
            args: List[CExpr] = []
            if not (self.cur.kind == "OP" and self.cur.value == ")"):
                while True:
                    args.append(self._parse_initializer())
                    if not self.match("OP", ","):
                        break
            self.expect("OP", ")")
            if len(args) == len(macro.params):
                return subst_macro_idents(macro.body, dict(zip(macro.params, args)))  # type: ignore[return-value]
        return self._parse_assignment_expr()

    def _parse_init_list(self, *, target_type: Optional[CType] = None) -> CInitList:
        open_tok = self.expect("OP", "{")
        items: List[CExpr] = []
        designators: List[Optional[str]] = []
        range_designators: List[Optional[Tuple[CExpr, CExpr]]] = []
        has_any_desig = False
        has_any_range = False

        while self.cur.kind != "EOF" and not (self.cur.kind == "OP" and self.cur.value == "}"):
            desig_parts: List[str] = []
            item_range: Optional[Tuple[CExpr, CExpr]] = None
            while True:
                if self.cur.kind == "OP" and self.cur.value == ".":
                    self.advance()
                    fld = self.expect("IDENT")
                    desig_parts.append("." + fld.value)
                elif self.cur.kind == "OP" and self.cur.value == "[":
                    self.advance()
                    idx_expr = self._parse_conditional_expr()
                    ev_lo = _eval_const_int_expr(idx_expr, self.const_env, self._lookup_var_type)
                    if self.match("OP", "..."):
                        hi_expr = self._parse_conditional_expr()
                        self.expect("OP", "]")
                        ev_hi = _eval_const_int_expr(hi_expr, self.const_env, self._lookup_var_type)
                        lo_s = str(ev_lo[0]) if ev_lo is not None else "?"
                        hi_s = str(ev_hi[0]) if ev_hi is not None else "?"
                        desig_parts.append(f"[{lo_s}...{hi_s}]")
                        item_range = (idx_expr, hi_expr)
                        has_any_range = True
                    else:
                        self.expect("OP", "]")
                        if ev_lo is not None:
                            desig_parts.append(f"[{ev_lo[0]}]")
                        else:
                            desig_parts.append("[?]")
                else:
                    break
            if desig_parts:
                self.expect("OP", "=")
                has_any_desig = True
                designators.append("".join(desig_parts))
            else:
                designators.append(None)
            range_designators.append(item_range)

            items.append(self._parse_initializer())
            if not self.match("OP", ","):
                break

        close_tok = self.expect("OP", "}")
        return CInitList(
            items=tuple(items),
            designators=tuple(designators) if has_any_desig else (),
            target_type=target_type,
            span=self._span(open_tok, close_tok),
            range_designators=tuple(range_designators) if has_any_range else (),
        )

    # --- Expressions (Full C11 Precedence Hierarchy) ------------------------

    def _parse_expr(self) -> CExpr:
        """Parse comma expression `e1, e2, ...`."""
        start = self.cur
        first = self._parse_assignment_expr()
        if not (self.cur.kind == "OP" and self.cur.value == ","):
            return first
        exprs = [first]
        while self.match("OP", ","):
            exprs.append(self._parse_assignment_expr())
        return CComma(exprs=tuple(exprs), span=self._span(start))

    def parse_assignment_expr(self) -> CExpr:
        """Public helper for parsing a single assignment-level expression."""
        return self._parse_assignment_expr()

    def _parse_assignment_expr(self) -> CExpr:
        start = self.cur
        lhs = self._parse_conditional_expr()
        if self.cur.kind == "OP" and self.cur.value in _ASSIGN_OPS:
            op = self.advance().value
            rhs = self._parse_assignment_expr()  # right-associative
            return CAssign(op=op, target=lhs, value=rhs, span=self._span(start))
        return lhs

    def _parse_conditional_expr(self) -> CExpr:
        start = self.cur
        cond = self._parse_logical_or()
        if self.match("OP", "?"):
            if self.match("OP", ":"):
                # GNU C Elvis ternary `a ?: b`
                else_expr = self._parse_conditional_expr()
                return CTernary(cond=cond, then_expr=cond, else_expr=else_expr, span=self._span(start))
            then_expr = self._parse_expr()
            self.expect("OP", ":")
            else_expr = self._parse_conditional_expr()
            return CTernary(cond=cond, then_expr=then_expr, else_expr=else_expr, span=self._span(start))
        return cond

    def _parse_logical_or(self) -> CExpr:
        start = self.cur
        lhs = self._parse_logical_and()
        while self.match("OP", "||"):
            rhs = self._parse_logical_and()
            lhs = CBinOp(op="||", left=lhs, right=rhs, span=self._span(start))
        return lhs

    def _parse_logical_and(self) -> CExpr:
        start = self.cur
        lhs = self._parse_bit_or()
        while self.match("OP", "&&"):
            rhs = self._parse_bit_or()
            lhs = CBinOp(op="&&", left=lhs, right=rhs, span=self._span(start))
        return lhs

    def _parse_bit_or(self) -> CExpr:
        start = self.cur
        lhs = self._parse_bit_xor()
        while self.match("OP", "|"):
            rhs = self._parse_bit_xor()
            lhs = CBinOp(op="|", left=lhs, right=rhs, span=self._span(start))
        return lhs

    def _parse_bit_xor(self) -> CExpr:
        start = self.cur
        lhs = self._parse_bit_and()
        while self.match("OP", "^"):
            rhs = self._parse_bit_and()
            lhs = CBinOp(op="^", left=lhs, right=rhs, span=self._span(start))
        return lhs

    def _parse_bit_and(self) -> CExpr:
        start = self.cur
        lhs = self._parse_equality()
        while self.match("OP", "&"):
            rhs = self._parse_equality()
            lhs = CBinOp(op="&", left=lhs, right=rhs, span=self._span(start))
        return lhs

    def _parse_equality(self) -> CExpr:
        start = self.cur
        lhs = self._parse_relational()
        while self.cur.kind == "OP" and self.cur.value in ("==", "!="):
            op = self.advance().value
            rhs = self._parse_relational()
            lhs = CBinOp(op=op, left=lhs, right=rhs, span=self._span(start))
        return lhs

    def _parse_relational(self) -> CExpr:
        start = self.cur
        lhs = self._parse_shift()
        while self.cur.kind == "OP" and self.cur.value in ("<", "<=", ">", ">="):
            op = self.advance().value
            rhs = self._parse_shift()
            lhs = CBinOp(op=op, left=lhs, right=rhs, span=self._span(start))
        return lhs

    def _parse_shift(self) -> CExpr:
        start = self.cur
        lhs = self._parse_additive()
        while self.cur.kind == "OP" and self.cur.value in ("<<", ">>"):
            op = self.advance().value
            rhs = self._parse_additive()
            lhs = CBinOp(op=op, left=lhs, right=rhs, span=self._span(start))
        return lhs

    def _parse_additive(self) -> CExpr:
        start = self.cur
        lhs = self._parse_multiplicative()
        while self.cur.kind == "OP" and self.cur.value in ("+", "-"):
            op = self.advance().value
            rhs = self._parse_multiplicative()
            lhs = CBinOp(op=op, left=lhs, right=rhs, span=self._span(start))
        return lhs

    def _parse_multiplicative(self) -> CExpr:
        start = self.cur
        lhs = self._parse_cast()
        while self.cur.kind == "OP" and self.cur.value in ("*", "/", "%"):
            op = self.advance().value
            rhs = self._parse_cast()
            lhs = CBinOp(op=op, left=lhs, right=rhs, span=self._span(start))
        return lhs

    def _parse_cast(self) -> CExpr:
        self._skip_gnu_junk()
        start = self.cur
        if self.cur.kind == "OP" and self.cur.value == "(":
            cast_ty = self._try_parse_paren_type_name(allow_unknown_scalar_cast=True)
            if cast_ty is not None:
                # C99 compound literal `(Type){ ... }` (followed by optional postfix ops!)
                if self.cur.kind == "OP" and self.cur.value == "{":
                    lit = self._parse_init_list(target_type=cast_ty)
                    return self._parse_postfix_tail(lit, start)
                operand = self._parse_cast()
                return CCast(target_type=cast_ty, expr=operand, span=self._span(start))
        return self._parse_unary()

    def _parse_unary(self) -> CExpr:
        self._skip_gnu_junk()
        start = self.cur

        if self.cur.kind == "KW" and self.cur.value in ("sizeof", "_Alignof", "__alignof__", "__alignof"):
            self.advance()
            if self.cur.kind == "OP" and self.cur.value == "(":
                ty = self._try_parse_paren_type_name()
                if ty is not None:
                    return CSizeof(target_type=ty, expr=None, span=self._span(start))
                # `sizeof(expr)` (including ISO C `sizeof(arr)[0]`)
                self.expect("OP", "(")
                inner_expr = self._parse_expr()
                self.expect("OP", ")")
                inner_expr = self._parse_postfix_tail(inner_expr, start)
                return CSizeof(target_type=None, expr=inner_expr, span=self._span(start))
            operand = self._parse_unary()
            return CSizeof(target_type=None, expr=operand, span=self._span(start))

        if self.cur.kind == "OP" and self.cur.value in ("++", "--"):
            op = self.advance().value
            operand = self._parse_unary()
            return CUnaryOp(op=op, operand=operand, is_postfix=False, span=self._span(start))

        if self.cur.kind == "OP" and self.cur.value == "&&":
            self.advance()
            lbl = self.expect("IDENT")
            return CAddrOfLabel(label=lbl.value, span=self._span(start, lbl))

        if self.cur.kind == "OP" and self.cur.value in ("&", "*", "+", "-", "~", "!"):
            op = self.advance().value
            operand = self._parse_cast()
            return CUnaryOp(op=op, operand=operand, is_postfix=False, span=self._span(start))

        return self._parse_postfix()

    def _parse_postfix(self) -> CExpr:
        start = self.cur
        expr = self._parse_primary()
        return self._parse_postfix_tail(expr, start)

    def _parse_postfix_tail(self, expr: CExpr, start: _Tok) -> CExpr:
        while True:
            if self.match("OP", "["):
                idx = self._parse_expr()
                self.expect("OP", "]")
                expr = CIndex(base=expr, index=idx, span=self._span(start))
            elif self.match("OP", "("):
                callee_name = expr.name if isinstance(expr, CIdent) else ""
                if callee_name == "__builtin_types_compatible_p":
                    ta = self._parse_abstract_type_name()
                    self.expect("OP", ",")
                    tb = self._parse_abstract_type_name()
                    self.expect("OP", ")")
                    expr = CBuiltinTypesCompatible(type_a=ta, type_b=tb, span=self._span(start))
                    continue
                if callee_name in ("__builtin_choose_expr", "__mingw_choose_expr"):
                    cond = self._parse_assignment_expr()
                    self.expect("OP", ",")
                    then_expr = self._parse_assignment_expr()
                    self.expect("OP", ",")
                    else_expr = self._parse_assignment_expr()
                    self.expect("OP", ")")
                    expr = CBuiltinChooseExpr(
                        cond=cond, then_expr=then_expr, else_expr=else_expr, span=self._span(start)
                    )
                    continue
                if callee_name in ("__builtin_va_arg", "va_arg"):
                    ap_expr = self._parse_assignment_expr()
                    self.expect("OP", ",")
                    ty = self._parse_abstract_type_name()
                    self.expect("OP", ")")
                    sp = self._span(start)
                    expr = CCall(
                        callee=expr,
                        args=(ap_expr, CCast(target_type=ty, expr=CIntLit(value=0, span=sp), span=sp)),
                        span=sp,
                    )
                    continue
                args: List[CExpr] = []
                if not (self.cur.kind == "OP" and self.cur.value == ")"):
                    while True:
                        arg_tok = self.cur
                        saved_arg = self.pos
                        if arg_tok.kind == "OP" and arg_tok.value == "{":
                            try:
                                args.append(self._parse_init_list())
                            except CLiftParseError:
                                self.pos = saved_arg
                                self.advance()
                                depth = 1
                                while depth > 0 and self.cur.kind != "EOF":
                                    if self.cur.kind == "OP" and self.cur.value == "{":
                                        depth += 1
                                    elif self.cur.kind == "OP" and self.cur.value == "}":
                                        depth -= 1
                                    self.advance()
                                args.append(CIdent(name="__macro_block_arg", span=self._span(arg_tok)))
                        else:
                            try:
                                args.append(self._parse_assignment_expr())
                            except CLiftParseError:
                                self.pos = saved_arg
                                if self._is_type_name_start():
                                    ty = self._parse_abstract_type_name()
                                    if self.cur.kind == "OP" and self.cur.value in (",", ")"):
                                        args.append(CIdent(name=ty.c_name or ty.kind, span=self._span(arg_tok)))
                                    else:
                                        self.pos = saved_arg
                                        raise
                                else:
                                    raise
                        if not self.match("OP", ","):
                            break
                self.expect("OP", ")")
                expr = CCall(callee=expr, args=tuple(args), span=self._span(start))
            elif self.match("OP", "."):
                fld = self.expect("IDENT")
                expr = CMember(base=expr, field=fld.value, is_arrow=False, span=self._span(start))
            elif self.match("OP", "->"):
                fld = self.expect("IDENT")
                expr = CMember(base=expr, field=fld.value, is_arrow=True, span=self._span(start))
            elif self.cur.kind == "OP" and self.cur.value in ("++", "--"):
                op = self.advance().value
                expr = CUnaryOp(op=op, operand=expr, is_postfix=True, span=self._span(start))
            else:
                break
        return expr

    def _parse_primary(self) -> CExpr:
        tok = self.cur
        if tok.kind == "INT":
            self.advance()
            return _parse_int_literal(tok, self.filename)
        if tok.kind == "FLOAT":
            self.advance()
            raw = tok.value
            is_f32 = raw.endswith(("f", "F"))
            return CFloatLit(raw=raw, is_f32=is_f32, span=self._span(tok, tok))
        if tok.kind == "CHAR":
            self.advance()
            return CCharLit(
                value=_decode_c_char_lit(tok.value),
                raw=tok.value,
                span=self._span(tok, tok),
            )
        if tok.kind == "STR":
            return self._parse_string_lit()
        if tok.kind == "KW" and tok.value == "_Generic":
            self.advance()
            self.expect("OP", "(")
            ctrl_expr = self._parse_assignment_expr()
            default_expr: Optional[CExpr] = None
            first_expr: Optional[CExpr] = None
            while self.match("OP", ","):
                self._skip_gnu_junk()
                if self.cur.kind == "KW" and self.cur.value == "default":
                    self.advance()
                    self.expect("OP", ":")
                    default_expr = self._parse_assignment_expr()
                else:
                    # Parse C11 association type-name up to `:`
                    _ = self._parse_abstract_type_name()
                    self.expect("OP", ":")
                    arm_expr = self._parse_assignment_expr()
                    if first_expr is None:
                        first_expr = arm_expr
            self.expect("OP", ")")
            return default_expr if default_expr is not None else (first_expr if first_expr is not None else ctrl_expr)
        if tok.kind == "IDENT":
            # Support `<inttypes.h>` format macros and UPPER_CASE string macros adjacent to strings
            # (e.g. `PRId64 "\n"`, `SONAME_D3D12CORE " suffix"`, `PREFIX_STR "fmt" SUFFIX_STR`)
            if (tok.value in _INTTYPES_FMT_MACROS or self._is_macro_prefix_ident(tok)) and self.peek(1).kind == "STR":
                return self._parse_string_lit()
            if tok.value in ("__builtin_offsetof", "offsetof") and self.peek(1).kind == "OP" and self.peek(1).value == "(":
                self.advance()
                self.expect("OP", "(")
                self._skip_gnu_junk()
                specs = self._parse_decl_specifiers(is_top_level=False)
                _, ty, _, _ = self._parse_declarator(specs.base_type, allow_abstract=True)
                self.expect("OP", ",")
                fld = self.expect("IDENT")
                fld_parts = [fld.value]
                while True:
                    if self.match("OP", "."):
                        sub_f = self.expect("IDENT")
                        fld_parts.append("." + sub_f.value)
                        fld = sub_f
                    elif self.match("OP", "["):
                        idx_expr = self._parse_expr()
                        self.expect("OP", "]")
                        if isinstance(idx_expr, CIntLit):
                            fld_parts.append(f"[{idx_expr.value}]")
                        else:
                            fld_parts.append("[0]")
                    else:
                        break
                self.expect("OP", ")")
                return COffsetof(target_type=ty, field="".join(fld_parts), span=self._span(tok, fld))
            self.advance()
            return CIdent(name=tok.value, span=self._span(tok, tok))
        if tok.kind == "OP" and tok.value == "(":
            self.advance()
            # GNU statement expression `({ ... })` (also allow `(__extension__ ({ ... }))`)
            if self.cur.kind == "KW" and self.cur.value == "__extension__":
                self.advance()
            if self.cur.kind == "OP" and self.cur.value == "{":
                blk = self._parse_block()
                self.expect("OP", ")")
                return CStmtExpr(block=blk, span=self._span(tok))
            expr = self._parse_expr()
            self.expect("OP", ")")
            return expr

        if tok.kind == "KW" and tok.value == "do":
            dw = self._parse_do_while(expect_semi=False)
            return CStmtExpr(block=CBlock(stmts=(dw,), span=dw.span), span=dw.span)

        if tok.kind == "OP" and tok.value == "[":
            self.advance()
            depth = 1
            while depth > 0 and self.cur.kind != "EOF":
                if self.cur.kind == "OP" and self.cur.value == "[":
                    depth += 1
                elif self.cur.kind == "OP" and self.cur.value == "]":
                    depth -= 1
                self.advance()
            return CIdent(name="__objc_msg", span=self._span(tok))

        raise CLiftParseError(
            f"Unexpected token in expression: {tok.kind}({tok.value!r})",
            line=tok.line,
            col=tok.col,
            filename=self.filename,
        )

    def _parse_string_lit(self) -> CStrLit:
        start = self.cur
        parts: List[str] = []
        raw_parts: List[str] = []
        seen_str = False
        while True:
            if self.cur.kind == "STR":
                t = self.advance()
                parts.append(_unescape_c_string(t.value))
                raw_parts.append(t.value)
                seen_str = True
            elif self.cur.kind == "IDENT" and self.cur.value in _INTTYPES_FMT_MACROS:
                t = self.advance()
                fmt_val = _INTTYPES_FMT_MACROS[t.value]
                parts.append(fmt_val)
                raw_parts.append(fmt_val)
            elif (
                self.cur.kind == "IDENT"
                and self._is_macro_prefix_ident(self.cur)
                and (
                    self.peek(1).kind == "STR"
                    or (
                        seen_str
                        and self.peek(1).kind == "OP"
                        and self.peek(1).value in (")", ",", ";", "}", "]", ":")
                    )
                )
            ):
                t = self.advance()
                parts.append(t.value)
                raw_parts.append(t.value)
            else:
                break
        return CStrLit(value="".join(parts), raw="".join(raw_parts), span=self._span(start))


def _stmts_terminate(stmts: Tuple[CStmt, ...]) -> bool:
    """Return True if control flow cannot fall through the end of `stmts`."""
    if not stmts:
        return False
    last = stmts[-1]
    if isinstance(last, (CBreak, CReturn, CGoto, CContinue)):
        return True
    if isinstance(last, CBlock):
        return _stmts_terminate(last.stmts)
    if isinstance(last, CLabel) and last.stmt is not None:
        return _stmts_terminate((last.stmt,))
    if isinstance(last, CIf) and last.else_branch is not None:
        return _stmts_terminate((last.then_branch,)) and _stmts_terminate((last.else_branch,))
    return False


# ---------------------------------------------------------------------------
# Optional Clang `-Xclang -ast-dump=json` Importer
# ---------------------------------------------------------------------------


def _clang_qualtype_to_ctype(qual_type: str, typedefs: Dict[str, CType]) -> CType:
    """Parse a Clang `qualType` string (e.g. `const uint8_t *restrict`) via our C type parser."""
    qt = qual_type.strip()
    if not qt:
        return CType.prim("void")
    try:
        toks = _tokenize_c(f"({qt})")
        parser = _CParser(toks, typedefs=typedefs)
        ty = parser._try_parse_paren_type_name()
        if ty is not None:
            return ty
    except CLiftParseError:
        pass
    return CType.prim("i32", c_name=qt)


def parse_c_clang_json(
    ast_json: Dict[str, object],
    *,
    filename: str = "<clang-ast>",
    macro_consts: Tuple[CMacroConst, ...] = (),
    includes: Tuple[str, ...] = (),
) -> CLiftUnit:
    """Convert a Clang `-Xclang -ast-dump=json` TranslationUnitDecl dictionary into `CLiftUnit`."""
    typedefs_map = default_c11_typedefs()
    typedefs_out: List[CTypedefDecl] = []
    enums_out: List[CEnumDecl] = []
    structs_out: List[CStructDecl] = []
    unions_out: List[CUnionDecl] = []
    globals_out: List[CGlobalVar] = []
    funcs_out: List[CFuncDecl] = []

    inner_nodes = ast_json.get("inner")
    if not isinstance(inner_nodes, list):
        return CLiftUnit(filename=filename, includes=includes, macro_consts=macro_consts)

    for node in inner_nodes:
        if not isinstance(node, dict):
            continue
        if node.get("isImplicit"):
            continue
        kind = str(node.get("kind", ""))
        name = str(node.get("name", ""))

        if kind == "TypedefDecl" and name:
            tinfo = node.get("type")
            qt = str(tinfo.get("qualType", "")) if isinstance(tinfo, dict) else ""
            cty = _clang_qualtype_to_ctype(qt, typedefs_map)
            typedefs_map[name] = cty
            typedefs_out.append(CTypedefDecl(name=name, target=cty))
        elif kind == "EnumDecl":
            eitems: List[CEnumItem] = []
            nxt = 0
            for child in node.get("inner", []) if isinstance(node.get("inner"), list) else []:
                if isinstance(child, dict) and child.get("kind") == "EnumConstantDecl":
                    cname = str(child.get("name", ""))
                    eitems.append(CEnumItem(name=cname, resolved_value=nxt))
                    nxt += 1
            enums_out.append(CEnumDecl(name=name, items=tuple(eitems)))
        elif kind == "RecordDecl" and name:
            tag_used = str(node.get("tagUsed", "struct"))
            flds: List[CField] = []
            for child in node.get("inner", []) if isinstance(node.get("inner"), list) else []:
                if isinstance(child, dict) and child.get("kind") == "FieldDecl":
                    fname = str(child.get("name", ""))
                    ftinfo = child.get("type")
                    fqt = str(ftinfo.get("qualType", "")) if isinstance(ftinfo, dict) else ""
                    flds.append(CField(name=fname, type=_clang_qualtype_to_ctype(fqt, typedefs_map)))
            is_fwd = not bool(node.get("completeDefinition", False))
            if tag_used == "union":
                unions_out.append(CUnionDecl(name=name, fields=tuple(flds), is_forward=is_fwd))
            else:
                structs_out.append(CStructDecl(name=name, fields=tuple(flds), is_forward=is_fwd))
        elif kind == "VarDecl" and name:
            tinfo = node.get("type")
            qt = str(tinfo.get("qualType", "")) if isinstance(tinfo, dict) else ""
            cty = _clang_qualtype_to_ctype(qt, typedefs_map)
            storage = str(node.get("storageClass", ""))
            globals_out.append(
                CGlobalVar(
                    name=name,
                    type=cty,
                    is_static=(storage == "static"),
                    is_extern=(storage == "extern"),
                    is_const=cty.is_const,
                )
            )
        elif kind == "FunctionDecl" and name:
            tinfo = node.get("type")
            qt = str(tinfo.get("qualType", "")) if isinstance(tinfo, dict) else ""
            ret_qt = qt.split("(", 1)[0].strip() if "(" in qt else qt
            ret_ty = _clang_qualtype_to_ctype(ret_qt, typedefs_map)
            params: List[CParam] = []
            for child in node.get("inner", []) if isinstance(node.get("inner"), list) else []:
                if isinstance(child, dict) and child.get("kind") == "ParmVarDecl":
                    pname = str(child.get("name", ""))
                    ptinfo = child.get("type")
                    pqt = str(ptinfo.get("qualType", "")) if isinstance(ptinfo, dict) else ""
                    params.append(CParam(name=pname, type=_clang_qualtype_to_ctype(pqt, typedefs_map)))
            storage = str(node.get("storageClass", ""))
            funcs_out.append(
                CFuncDecl(
                    name=name,
                    ret_type=ret_ty,
                    params=tuple(params),
                    body=None,
                    is_static=(storage == "static"),
                    is_extern=(storage == "extern"),
                    is_inline=bool(node.get("inline", False)),
                    is_variadic=bool(node.get("variadic", False)),
                )
            )

    return CLiftUnit(
        filename=filename,
        includes=includes,
        macro_consts=macro_consts,
        typedefs=tuple(typedefs_out),
        enums=tuple(enums_out),
        structs=tuple(structs_out),
        unions=tuple(unions_out),
        globals=tuple(globals_out),
        functions=tuple(funcs_out),
    )


def parse_c_with_clang_ast(
    source: str,
    *,
    filename: str = "<input>",
    include_dirs: Sequence[str] = (),
    defines: Sequence[str] = (),
) -> CLiftUnit:
    """Invoke `clang -Xclang -ast-dump=json -fsyntax-only` and convert to `CLiftUnit`."""
    clang = _which_non_elan("clang")
    if not clang:
        raise CLiftParseError(
            "`clang` not found on PATH for `-Xclang -ast-dump=json`", filename=filename
        )
    includes, macro_consts = harvest_macro_constants(source, filename=filename)
    resolved_incs = _resolve_include_dirs(filename, include_dirs)
    with tempfile.TemporaryDirectory(prefix="zc_lift_clang_") as tmpdir:
        tmp_path = os.path.join(tmpdir, "unit.c")
        with open(tmp_path, "w", encoding="utf-8") as fh:
            fh.write(source)
        cmd: List[str] = [clang, "-Xclang", "-ast-dump=json", "-fsyntax-only", "-std=c11"]
        for inc in resolved_incs:
            cmd.extend(["-I", str(inc)])
        for d in defines:
            cmd.append(f"-D{d}")
        cmd.append(tmp_path)
        proc = subprocess.run(cmd, capture_output=True, text=True, check=False)
        if proc.returncode != 0:
            raise CLiftParseError(
                f"clang AST dump failed ({proc.returncode}): {proc.stderr.strip()}",
                filename=filename,
            )
        data = json.loads(proc.stdout)
        return parse_c_clang_json(data, filename=filename, macro_consts=macro_consts, includes=includes)


# ---------------------------------------------------------------------------
# Public Entry Points
# ---------------------------------------------------------------------------


def parse_c_source(
    source: str,
    *,
    filename: str = "<input>",
    preprocess: bool = False,
    include_dirs: Sequence[str] = (),
    defines: Sequence[str] = (),
    extra_typedefs: Optional[Dict[str, CType]] = None,
    compiler: Optional[str] = None,
) -> CLiftUnit:
    """Parse C11/GNU C source text into a frozen, typed `CLiftUnit` (ZERO FLOATS).

    1. Always harvests `#include`s and pure integer `#define NAME EXPR` constants BEFORE
       stripping or preprocessing `#` directives.
    2. When `preprocess=True`, runs `gcc -E -std=c11` (filtering system-header clutter).
       When `preprocess=False`, parses directly with standard C11/POSIX typedefs pre-seeded.
    """
    sys.setrecursionlimit(max(sys.getrecursionlimit(), 20000))
    includes, macro_consts = harvest_macro_constants(
        source, filename=filename, extra_typedefs=extra_typedefs
    )

    sys_typedef_names: Set[str] = set()
    if preprocess:
        cleaned, sys_typedef_names = _preprocess_c_source_internal(
            source,
            filename=filename,
            include_dirs=include_dirs,
            defines=defines,
            compiler=compiler,
        )
    else:
        cleaned = _strip_preprocessor_standalone(source)

    typedefs = default_c11_typedefs()
    typedefs.update(_define_type_aliases(source))
    for sys_td in sys_typedef_names:
        if sys_td not in typedefs:
            typedefs[sys_td] = CType.struct(sys_td, c_name=sys_td)
    if extra_typedefs:
        typedefs.update(extra_typedefs)

    const_env: Dict[str, int] = {}
    for mc in macro_consts:
        if mc.value is not None:
            const_env[mc.name] = mc.value

    tokens = _tokenize_c(cleaned, filename=filename)
    parser = _CParser(
        tokens,
        filename=filename,
        typedefs=typedefs,
        const_env=const_env,
        init_macros=harvest_init_macros(source, typedefs=typedefs, const_env=const_env),
        stmt_macros=harvest_stmt_macros(source, typedefs=typedefs, const_env=const_env),
    )
    parser.parse_translation_unit()

    return CLiftUnit(
        filename=filename,
        includes=includes,
        macro_consts=macro_consts,
        fn_macros=harvest_fn_macros(
            source,
            typedefs={**typedefs, **{td.name: td.target for td in parser.typedefs}},
            const_env=const_env,
        ),
        typedefs=tuple(parser.typedefs),
        enums=tuple(parser.enums),
        structs=tuple(parser.structs),
        unions=tuple(parser.unions),
        globals=tuple(parser.globals),
        functions=tuple(parser.functions),
    )


def parse_c_file(
    path: Union[str, Path],
    *,
    preprocess: bool = False,
    include_dirs: Sequence[str] = (),
    defines: Sequence[str] = (),
    extra_typedefs: Optional[Dict[str, CType]] = None,
    compiler: Optional[str] = None,
) -> CLiftUnit:
    """Read and parse a C11 `.c` or `.h` file into a frozen, typed `CLiftUnit`."""
    p = Path(path)
    src = p.read_text(encoding="utf-8")
    inc_dirs = _resolve_include_dirs(str(p), include_dirs)
    return parse_c_source(
        src,
        filename=str(p),
        preprocess=preprocess,
        include_dirs=tuple(inc_dirs),
        defines=defines,
        extra_typedefs=extra_typedefs,
        compiler=compiler,
    )
