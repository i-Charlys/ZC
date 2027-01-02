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
    CAlignof,
    CArrayNode,
    CAsmStmt,
    CAssign,
    CAddrOfLabel,
    CBaseTypeNode,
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
    CFuncNode,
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
    CPtrNode,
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
    CTypeNode,
    CTypedefDecl,
    CUnaryOp,
    CUnionDecl,
    CVarDecl,
    CWhile,
    rename_declarator_base,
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
        # Linux kernel standard __-prefixed and _t-suffixed scalar typedefs
        "__u8": CType.prim("u8", c_name="__u8"),
        "__u16": CType.prim("u16", c_name="__u16"),
        "__u32": CType.prim("u32", c_name="__u32"),
        "__u64": CType.prim("u64", c_name="__u64"),
        "__s8": CType.prim("i8", c_name="__s8"),
        "__s16": CType.prim("i16", c_name="__s16"),
        "__s32": CType.prim("i32", c_name="__s32"),
        "__s64": CType.prim("i64", c_name="__s64"),
        "__le16": CType.prim("u16", c_name="__le16"),
        "__le32": CType.prim("u32", c_name="__le32"),
        "__le64": CType.prim("u64", c_name="__le64"),
        "__be16": CType.prim("u16", c_name="__be16"),
        "__be32": CType.prim("u32", c_name="__be32"),
        "__be64": CType.prim("u64", c_name="__be64"),
        "__kernel_size_t": CType.prim("usize", c_name="__kernel_size_t"),
        "__kernel_ssize_t": CType.prim("isize", c_name="__kernel_ssize_t"),
        "__kernel_loff_t": CType.prim("i64", c_name="__kernel_loff_t"),
        "gfp_t": CType.prim("u32", c_name="gfp_t"),
        "phys_addr_t": CType.prim("u64", c_name="phys_addr_t"),
        "dma_addr_t": CType.prim("u64", c_name="dma_addr_t"),
        "sector_t": CType.prim("u64", c_name="sector_t"),
        "loff_t": CType.prim("i64", c_name="loff_t"),
        "umode_t": CType.prim("u16", c_name="umode_t"),
        "ktime_t": CType.prim("i64", c_name="ktime_t"),
        "atomic_t": CType.struct("atomic_t", c_name="atomic_t"),
        "atomic64_t": CType.struct("atomic64_t", c_name="atomic64_t"),
        # Win32 / MinGW standard scalar & pointer typedefs
        "LONG64": CType.prim("i64", c_name="LONG64"),
        "ULONG64": CType.prim("u64", c_name="ULONG64"),
        "INT64": CType.prim("i64", c_name="INT64"),
        "UINT64": CType.prim("u64", c_name="UINT64"),
        "DWORD64": CType.prim("u64", c_name="DWORD64"),
        "UINT_PTR": CType.prim("usize", c_name="UINT_PTR"),
        "INT_PTR": CType.prim("isize", c_name="INT_PTR"),
        "ULONG_PTR": CType.prim("usize", c_name="ULONG_PTR"),
        "LONG_PTR": CType.prim("isize", c_name="LONG_PTR"),
        "DWORD_PTR": CType.prim("usize", c_name="DWORD_PTR"),
        "NTSTATUS": CType.prim("i32", c_name="NTSTATUS"),
        "BOOLEAN": CType.prim("u8", c_name="BOOLEAN"),
        "UCHAR": CType.prim("u8", c_name="UCHAR"),
        "LUID": CType.struct("LUID", c_name="LUID"),
        "PBYTE": CType.prim("u8", ptr_depth=1, c_name="PBYTE"),
        "PCHAR": CType.prim("i8", ptr_depth=1, c_name="PCHAR"),
        "PDWORD": CType.prim("u32", ptr_depth=1, c_name="PDWORD"),
        "PUINT": CType.prim("u32", ptr_depth=1, c_name="PUINT"),
        "PULONG": CType.prim("u32", ptr_depth=1, c_name="PULONG"),
        "PWCHAR": CType.prim("u16", ptr_depth=1, c_name="PWCHAR"),
        "PCSTR": CType.prim("i8", ptr_depth=1, is_const=True, c_name="PCSTR"),
        "PCWSTR": CType.prim("u16", ptr_depth=1, is_const=True, c_name="PCWSTR"),
        "PSTR": CType.prim("i8", ptr_depth=1, c_name="PSTR"),
        "PWSTR": CType.prim("u16", ptr_depth=1, c_name="PWSTR"),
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
            is_u = val >= 0 and val >= (1 << 31)
            bw = 64 if abs(val) >= (1 << 32) else 32
            return (val, is_u, bw)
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
            if bw in (8, 16, 32, 64):
                mask = (1 << bw) - 1
                val = val & mask
                if not is_u and (val & (1 << (bw - 1))):
                    val -= 1 << bw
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
        if out_u and out_bw in (8, 16, 32, 64):
            u_mask = (1 << out_bw) - 1
            a_u = a & u_mask
            b_u = b & u_mask
        else:
            u_mask = 0
            a_u = a
            b_u = b
        if op == "+":
            res = (a_u + b_u) & u_mask if u_mask else (a + b)
            return (res, out_u, out_bw)
        if op == "-":
            res = (a_u - b_u) & u_mask if u_mask else (a - b)
            return (res, out_u, out_bw)
        if op == "*":
            res = (a_u * b_u) & u_mask if u_mask else (a * b)
            return (res, out_u, out_bw)
        if op == "/":
            if (b_u if u_mask else b) == 0:
                return None
            res = (a_u // b_u) if u_mask else _c_div_trunc(a, b)
            return (res, out_u, out_bw)
        if op == "%":
            if (b_u if u_mask else b) == 0:
                return None
            res = (a_u % b_u) if u_mask else _c_rem_trunc(a, b)
            return (res, out_u, out_bw)
        if op == "<<":
            if b < 0 or b > 128:
                return None
            if lu and lbw in (8, 16, 32, 64):
                lmask = (1 << lbw) - 1
                return (((a & lmask) << b) & lmask, True, lbw)
            res = a << b
            return (res, lu, max(lbw, 64 if abs(res) >= (1 << 31) else lbw))
        if op == ">>":
            if b < 0 or b > 128:
                return None
            if lu and lbw in (8, 16, 32, 64):
                return ((a & ((1 << lbw) - 1)) >> b, True, lbw)
            return (a >> b, lu, lbw)
        if op == "&":
            return ((a_u & b_u) if u_mask else (a & b), out_u, out_bw)
        if op == "|":
            return ((a_u | b_u) if u_mask else (a | b), out_u, out_bw)
        if op == "^":
            return ((a_u ^ b_u) if u_mask else (a ^ b), out_u, out_bw)
        ca, cb = (a_u, b_u) if u_mask else (a, b)
        if op == "==":
            return (1 if ca == cb else 0, False, 32)
        if op == "!=":
            return (1 if ca != cb else 0, False, 32)
        if op == "<":
            return (1 if ca < cb else 0, False, 32)
        if op == "<=":
            return (1 if ca <= cb else 0, False, 32)
        if op == ">":
            return (1 if ca > cb else 0, False, 32)
        if op == ">=":
            return (1 if ca >= cb else 0, False, 32)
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
    if isinstance(expr, CAlignof):
        if expr.target_type is not None:
            al = expr.target_type.alignof_bytes()
            if al is not None:
                return (al, True, 64)
        elif isinstance(expr.expr, CIdent) and var_type_lookup is not None:
            vt = var_type_lookup(expr.expr.name)
            if vt is not None:
                al = vt.alignof_bytes()
                if al is not None:
                    return (al, True, 64)
    return None


# ---------------------------------------------------------------------------
# Lexer
# ---------------------------------------------------------------------------


@dataclass(frozen=True, slots=True)
class _Tok:
    kind: str
    value: str
    line: int
    col: int


_C_KEYWORDS: frozenset[str] = frozenset({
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
    "__thread",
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
    "_int64",
    "__int128",
    "__int128_t",
    "__uint128_t",
    "_Float16",
    "_Float32",
    "_Float64",
    "_Float128",
    "_Float32x",
    "_Float64x",
    "_Complex",
    "__complex__",
    "_Imaginary",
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
    # Note: `__user` is intentionally contextual (IDENT) so local variables named `__user` remain valid.
    "__seg_gs",
    "__seg_fs",
    "__iomem",
    "__rcu",
})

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
    if ch == "u" and idx + 5 <= n:
        hex_part = s[idx + 1 : idx + 5]
        if all(c in "0123456789abcdefABCDEF" for c in hex_part):
            return (int(hex_part, 16), idx + 5)
    if ch == "U" and idx + 9 <= n:
        hex_part = s[idx + 1 : idx + 9]
        if all(c in "0123456789abcdefABCDEF" for c in hex_part):
            return (int(hex_part, 16), idx + 9)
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
            if raw_inner[i + 1] == "\n":
                i += 2
                continue
            if raw_inner[i + 1] == "\r" and i + 2 < n and raw_inner[i + 2] == "\n":
                i += 3
                continue
            code, nxt = _decode_c_escape(raw_inner, i + 1)
            if code < 0 or code > 0x10FFFF:
                raise CLiftParseError(f"Universal character name out of range: 0x{code:X}")
            if raw_inner[i + 1] in ("u", "U"):
                out.extend(chr(b) for b in chr(code).encode("utf-8", errors="surrogatepass"))
            else:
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
    i = 0
    n = len(raw_inner)
    val = 0
    count = 0
    while i < n:
        if raw_inner[i] == "\\" and i + 1 < n:
            if raw_inner[i + 1] == "\n":
                i += 2
                continue
            if raw_inner[i + 1] == "\r" and i + 2 < n and raw_inner[i + 2] == "\n":
                i += 3
                continue
            code, nxt = _decode_c_escape(raw_inner, i + 1)
            if code < 0 or code > 0x10FFFF:
                raise CLiftParseError(f"Universal character name out of range: 0x{code:X}")
            i = nxt
        else:
            code = ord(raw_inner[i])
            i += 1
        if count == 0:
            val = code & 0xFF if code <= 0xFF else code
        else:
            val = ((val << 8) | (code & 0xFF)) & 0xFFFFFFFF
        count += 1
    return val


_DIGRAPH_MAP = {
    "<%": "{",
    "%>": "}",
    "<:": "[",
    ":>": "]",
}

_C_TOKEN_RE = re.compile(
    r"(?P<WS>[ \t\r\f\v]+)"
    r"|(?P<NL>\n)"
    r"|(?P<CONT>\\\r?\n)"
    r"|(?P<LCOMMENT>//[^\n]*)"
    r"|(?P<BCOMMENT>/\*[\s\S]*?\*/)"
    r"|(?P<BAD_BCOMMENT>/\*)"
    r"|(?P<PP>#[^\n]*)"
    r"|(?P<STR>(?:u8|[LuU])?\"(?:\\[\s\S]|[^\"\\\n])*\")"
    r"|(?P<BAD_STR>(?:u8|[LuU])?\")"
    r"|(?P<CHAR>(?:u8|[LuU])?'(?:\\[\s\S]|[^'\\\n])*')"
    r"|(?P<BAD_CHAR>(?:u8|[LuU])?')"
    r"|(?P<HEX_FLOAT>0[xX](?:[0-9a-fA-F']*\.(?!\.\.)[0-9a-fA-F']*(?:[pP][+-]?[0-9]+)?|[0-9a-fA-F']+[pP][+-]?[0-9]+)[A-Za-z0-9_]*)"
    r"|(?P<HEX_INT>0[xX][0-9a-fA-F']+[A-Za-z0-9_]*)"
    r"|(?P<BIN_INT>0[bB][01']+[A-Za-z0-9_]*)"
    r"|(?P<DEC_FLOAT>(?:[0-9][0-9']*\.(?!\.\.)[0-9']*(?:[eE][+-]?[0-9]+)?|\.[0-9][0-9']*(?:[eE][+-]?[0-9]+)?|[0-9][0-9']*[eE][+-]?[0-9]+)[A-Za-z0-9_]*)"
    r"|(?P<DEC_INT>[0-9][0-9']*[A-Za-z0-9_]*)"
    r"|(?P<IDENT>[A-Za-z_$][A-Za-z0-9_$]*)"
    r"|(?P<OP><<=|>>=|<%|%>|<:|:>|\.\.\.|->|\+\+|--|<<|>>|<=|>=|==|!=|&&|\|\||[+\-*/%&|^]=|[+\-*/%&|^~!<>=?:.,;()\[\]{}])"
    r"|(?P<BAD>.)"
)


def _splice_phase2_continuations(src: str) -> Tuple[str, Optional[List[int]]]:
    """Apply C translation phase 2 (`\\\\\\r?\\n` splicing) with exact line-number tracking."""
    if "\\\n" not in src and "\\\r\n" not in src:
        return src, None
    out: List[str] = []
    # List of spliced positions in the output string (each represents +1 original newline)
    splice_positions: List[int] = []
    out_len = 0
    i = 0
    n = len(src)
    while i < n:
        ch = src[i]
        if ch == "\\" and i + 1 < n:
            if src[i + 1] == "\n":
                splice_positions.append(out_len)
                i += 2
                continue
            if src[i + 1] == "\r" and i + 2 < n and src[i + 2] == "\n":
                splice_positions.append(out_len)
                i += 3
                continue
        out.append(ch)
        out_len += 1
        i += 1
    return "".join(out), (splice_positions if splice_positions else None)


def _tokenize_c(src: str, filename: str = "<input>") -> List[_Tok]:
    """Tokenize cleaned C11 source into `_Tok` list via compiled regex (zero floats)."""
    src, splice_positions = _splice_phase2_continuations(src)
    tokens: List[_Tok] = []
    append = tokens.append
    kw_set = _C_KEYWORDS
    digraph_map = _DIGRAPH_MAP
    line = 1
    line_start = 0
    sp_idx = 0
    sp_len = len(splice_positions) if splice_positions else 0

    for m in _C_TOKEN_RE.finditer(src):
        if sp_idx < sp_len:
            ms = m.start()
            while sp_idx < sp_len and splice_positions[sp_idx] <= ms:  # type: ignore[index]
                line += 1
                line_start = splice_positions[sp_idx]  # type: ignore[index]
                sp_idx += 1
        kind = m.lastgroup
        if kind == "WS" or kind == "LCOMMENT" or kind == "PP":
            continue
        if kind == "NL":
            line += 1
            line_start = m.end()
            continue
        if kind == "CONT":
            line += 1
            line_start = m.end()
            continue
        if kind == "IDENT":
            val = m.group()
            col = m.start() - line_start + 1
            append(_Tok("KW" if val in kw_set else "IDENT", val, line, col))
            continue
        if kind == "OP":
            val = m.group()
            if val in digraph_map:
                val = digraph_map[val]
            col = m.start() - line_start + 1
            append(_Tok("OP", val, line, col))
            continue
        if kind == "DEC_INT":
            val = m.group()
            col = m.start() - line_start + 1
            tok_kind = "FLOAT" if ("f" in val or "F" in val) else "INT"
            append(_Tok(tok_kind, val, line, col))
            continue
        if kind == "HEX_INT" or kind == "BIN_INT":
            val = m.group()
            col = m.start() - line_start + 1
            append(_Tok("INT", val, line, col))
            continue
        if kind == "HEX_FLOAT" or kind == "DEC_FLOAT":
            val = m.group()
            col = m.start() - line_start + 1
            append(_Tok("FLOAT", val, line, col))
            continue
        if kind == "STR":
            val = m.group()
            col = m.start() - line_start + 1
            qpos = val.find('"')
            append(_Tok("STR", val[qpos + 1 : -1], line, col))
            if "\n" in val:
                line += val.count("\n")
                line_start = m.end() - (len(val) - val.rfind("\n") - 1)
            continue
        if kind == "CHAR":
            val = m.group()
            col = m.start() - line_start + 1
            qpos = val.find("'")
            append(_Tok("CHAR", val[qpos + 1 : -1], line, col))
            if "\n" in val:
                line += val.count("\n")
                line_start = m.end() - (len(val) - val.rfind("\n") - 1)
            continue
        if kind == "BCOMMENT":
            val = m.group()
            if "\n" in val:
                line += val.count("\n")
                line_start = m.end() - (len(val) - val.rfind("\n") - 1)
            continue
        col = m.start() - line_start + 1
        if kind == "BAD_BCOMMENT":
            raise CLiftParseError(
                "Unterminated block comment", line=line, col=col, filename=filename
            )
        if kind == "BAD_STR":
            raise CLiftParseError(
                "Unterminated string literal", line=line, col=col, filename=filename
            )
        if kind == "BAD_CHAR":
            raise CLiftParseError(
                "Unterminated char literal", line=line, col=col, filename=filename
            )
        raise CLiftParseError(
            f"Unexpected character {m.group()!r}", line=line, col=col, filename=filename
        )

    append(_Tok("EOF", "", line, len(src) - line_start + 1))
    return tokens


def _is_inttypes_fmt_macro(name: str) -> bool:
    if name in _INTTYPES_FMT_MACROS or name in ("PRItime", "SCNt"):
        return True
    if "PRI" in name or "_FMT_" in name or name.startswith(("FMT_", "SCN")):
        if len(name) >= 4 and (name.startswith("PRI") or name.startswith("SCN")):
            return name[3] in "diouxX" or "_" in name
        return True
    return False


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
        if len(digits) <= 2:
            raise CLiftParseError(
                f"Invalid hexadecimal literal {raw!r}", line=tok.line, col=tok.col, filename=filename
            )
        value = int(digits, 16)
    elif cleaned.startswith(("0b", "0B")):
        base = 2
        k = 2
        while k < len(cleaned) and cleaned[k] in "01":
            k += 1
        digits = cleaned[:k]
        suffix = cleaned[k:]
        if len(digits) <= 2:
            raise CLiftParseError(
                f"Invalid binary literal {raw!r}", line=tok.line, col=tok.col, filename=filename
            )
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
            try:
                value = int(digits, 10)
            except ValueError as exc:
                raise CLiftParseError(
                    f"Integer literal exceeds parser limit ({len(digits)} digits)",
                    line=tok.line,
                    col=tok.col,
                    filename=filename,
                ) from exc

    suf_low = suffix.lower()
    is_unsigned = "u" in suf_low
    l_count = suf_low.count("l")
    if l_count >= 1:
        bit_width = 64
    elif is_unsigned:
        bit_width = 64 if value >= (1 << 32) else 32
    elif base in (8, 16) and (1 << 31) <= value < (1 << 32):
        # C11 6.4.4.1: unsuffixed hex/octal in [2^31, 2^32) is unsigned int (32-bit)
        is_unsigned = True
        bit_width = 32
    elif base in (8, 16) and value >= (1 << 63):
        is_unsigned = True
        bit_width = 64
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


_PP_FALSE_COND_RE = re.compile(
    r"^(?:0|\(\s*0\s*\)|!\s*1|!\s*\(\s*1\s*\))(?:\s*&&|\s*(?:/\*[\s\S]*?\*/|//.*)?$)"
)
_PP_TRUE_COND_RE = re.compile(
    r"^(?:1|\(\s*1\s*\)|!\s*0|!\s*\(\s*0\s*\))(?:\s*(?:/\*[\s\S]*?\*/|//.*)?$)"
)


def _strip_pp_cond_comments_head(cond: str) -> str:
    """Strip inline `/* ... */` and trailing `//...` comments from a `#if`/`#elif` condition."""
    c = re.sub(r"/\*[\s\S]*?\*/", " ", cond)
    # Also handle an unclosed `/*` comment opened on `#if 0 /* start\n*/`
    open_bc = c.find("/*")
    if open_bc != -1:
        c = c[:open_bc]
    sl = c.find("//")
    if sl != -1:
        c = c[:sl]
    return c.strip()


def _pp_is_definitely_false(cond: str) -> bool:
    c = _strip_pp_cond_comments_head(cond)
    return bool(_PP_FALSE_COND_RE.match(c))


def _pp_is_definitely_true(cond: str) -> bool:
    c = _strip_pp_cond_comments_head(cond)
    return bool(_PP_TRUE_COND_RE.match(c))


def _pp_strip_leading_block_comments(line: str) -> Tuple[str, int]:
    """Strip leading whitespace and complete `/* ... */` comments at start of line.

    Returns `(rest, leading_len)` where `rest` starts at the first non-comment char (e.g. `#`).
    """
    n = len(line)
    i = 0
    while i < n:
        while i < n and line[i] in " \t":
            i += 1
        if i + 1 < n and line[i] == "/" and line[i + 1] == "*":
            end = line.find("*/", i + 2)
            if end == -1:
                break
            i = end + 2
            continue
        break
    return line[i:], i


def _pp_dir_has_cont(s: str) -> bool:
    return bool(re.search(r"\\[ \t]*$", s))


def _pp_dir_strip_cont(s: str) -> str:
    return re.sub(r"\\[ \t]*$", "", s)


def _iter_active_pp_lines(source: str) -> List[Tuple[int, str, bool]]:
    """Yield `(lineno_1based, joined_line, is_directive)` for active, non-comment lines.

    Tracks `#if 0` / `#if (0)` / `#if !1` / `#elif` / `#else` / `#endif` and block comments
    (including those opened mid-line or on `#define` lines), preserving original line numbers.
    """
    src = source.replace("\r\n", "\n").replace("\r", "\n")
    lines = src.split("\n")
    out: List[Tuple[int, str, bool]] = []
    # (is_active, branch_taken)
    cond_stack: List[Tuple[bool, bool]] = []
    in_block_comment = False
    directive_opened_comment = False
    i = 0
    n = len(lines)
    while i < n:
        line = lines[i]
        if directive_opened_comment:
            end_idx = line.find("*/")
            if end_idx == -1:
                i += 1
                continue
            directive_opened_comment = False
            in_block_comment = False
            line = line[end_idx + 2 :]
        if in_block_comment:
            end_idx = line.find("*/")
            if end_idx == -1:
                i += 1
                continue
            in_block_comment = False
            line = line[end_idx + 2 :]

        lead_rest, _ = _pp_strip_leading_block_comments(line)
        if lead_rest.startswith("#"):
            joined_count = 1
            full_dir = lead_rest
            while _pp_dir_has_cont(full_dir) and i + joined_count < n:
                full_dir = _pp_dir_strip_cont(full_dir) + lines[i + joined_count]
                joined_count += 1
            stripped = full_dir[1:].lstrip()
            parent_active = all(a for a, _ in cond_stack)
            if stripped.startswith(("if ", "if\t", "if(")):
                cond = stripped[2:].lstrip()
                if not parent_active:
                    cond_stack.append((False, True))
                elif _pp_is_definitely_false(cond):
                    cond_stack.append((False, False))
                else:
                    cond_stack.append((True, True))
            elif re.match(r"^(?:ifdef|ifndef)\b", stripped):
                cond_stack.append((parent_active, parent_active))
            elif re.match(r"^elif\b", stripped):
                if cond_stack:
                    _, taken = cond_stack.pop()
                    outer_active = all(a for a, _ in cond_stack)
                    cond = stripped[4:].lstrip()
                    if not outer_active or taken:
                        cond_stack.append((False, True))
                    elif _pp_is_definitely_false(cond):
                        cond_stack.append((False, False))
                    else:
                        cond_stack.append((True, True))
            elif re.match(r"^else\b", stripped):
                if cond_stack:
                    _, taken = cond_stack.pop()
                    outer_active = all(a for a, _ in cond_stack)
                    cond_stack.append((outer_active and not taken, True))
            elif re.match(r"^endif\b", stripped):
                if cond_stack:
                    cond_stack.pop()
            elif parent_active:
                out.append((i + 1, full_dir, True))

            in_block_comment = _update_block_comment_state(full_dir, False)
            if in_block_comment:
                directive_opened_comment = True
            i += joined_count
            continue

        in_block_comment = _update_block_comment_state(line, in_block_comment)
        i += 1
    return out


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
    includes: List[str] = []
    macro_consts_map: Dict[str, CMacroConst] = {}
    const_env: Dict[str, int] = {}

    typedefs = default_c11_typedefs()
    if extra_typedefs:
        typedefs.update(extra_typedefs)

    for lineno, line, is_dir in _iter_active_pp_lines(source):
        if not is_dir:
            continue
        um = _PP_UNDEF_HEAD_RE.match(line)
        if um:
            uname = um.group(1)
            const_env.pop(uname, None)
            macro_consts_map.pop(uname, None)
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
        except (CLiftParseError, RecursionError):
            continue

        ev = _eval_const_int_expr(expr, const_env)
        if ev is None:
            continue
        val, is_u, bw = ev
        const_env[name] = val
        macro_consts_map[name] = CMacroConst(
            name=name,
            raw_expr=rhs,
            value=val,
            expr=expr,
            is_unsigned=is_u,
            bit_width=bw,
            span=CSpan(lineno, 1, lineno, len(line) + 1, filename),
        )

    return tuple(includes), tuple(macro_consts_map.values())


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


_STR_MACRO_RE = re.compile(
    r"^[ \t]*#[ \t]*define[ \t]+([A-Za-z_]\w*)[ \t]+"
    r"((?:(?:u8|[LuU])?\"(?:\\.|[^\"\\\n])*\"[ \t]*)+)"
    r"(?://.*|/\*.*?\*/)?[ \t]*$",
    flags=re.M,
)
_STR_LIT_PART_RE = re.compile(r"(?:u8|[LuU])?\"((?:\\.|[^\"\\\n])*)\"")


def _define_string_macros(source: str) -> Dict[str, str]:
    """Harvest object-like `#define NAME "str1" "str2"` string constants (comment & `#if 0` aware)."""
    macros: Dict[str, str] = {}
    for _, line, is_dir in _iter_active_pp_lines(source):
        if not is_dir:
            continue
        um = _PP_UNDEF_HEAD_RE.match(line)
        if um:
            macros.pop(um.group(1), None)
            continue
        def_m = _DEFINE_RE.match(line)
        if not def_m:
            continue
        name = def_m.group(1)
        rest = def_m.group(2)
        if rest.startswith("("):
            continue
        rhs = _strip_comments_from_line(rest).strip()
        if not rhs or not _STR_MACRO_RHS_ONLY_RE.match(rhs):
            continue
        parts = [_unescape_c_string(m.group(1)) for m in _STR_LIT_PART_RE.finditer(rhs)]
        if parts:
            macros[name] = "".join(parts)
    return macros


_STR_MACRO_RHS_ONLY_RE = re.compile(r"^(?:(?:u8|[LuU])?\"(?:\\.|[^\"\\\n])*\"[ \t]*)+$")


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

def _update_block_comment_state(text: str, in_block_comment: bool) -> bool:
    """Track multi-line `/* ... */` comment state across a line or joined directive."""
    if not in_block_comment and "/*" not in text:
        return False
    ln = len(text)
    j = 0
    if in_block_comment:
        end_idx = text.find("*/")
        if end_idx == -1:
            return True
        j = end_idx + 2
        in_block_comment = False
    in_str: Optional[str] = None
    while j < ln:
        ch = text[j]
        if in_block_comment:
            end_idx = text.find("*/", j)
            if end_idx == -1:
                return True
            j = end_idx + 2
            in_block_comment = False
            continue
        if in_str is not None:
            if ch == "\\" and j + 1 < ln:
                j += 2
                continue
            if ch == in_str:
                in_str = None
            j += 1
            continue
        if ch in ('"', "'"):
            in_str = ch
            j += 1
            continue
        if ch == "/" and j + 1 < ln:
            nxt = text[j + 1]
            if nxt == "/":
                break
            if nxt == "*":
                in_block_comment = True
                j += 2
                continue
        j += 1
    return in_block_comment


def _strip_preprocessor_standalone(source: str) -> str:
    """Clean C source for standalone parsing (`preprocess=False`), preserving line numbers.

    - Handles `#if 0 ... (#else ...)? #endif` dead blocks cleanly.
    - Tracks multi-line block comments opened on `#` directive lines.
    - Blanks out remaining `#...` directive lines (preserving newlines so line numbers stay accurate).
    """
    src = source.replace("\r\n", "\n").replace("\r", "\n")
    lines = src.split("\n")
    out_lines: List[str] = []

    # Stack entries: (is_active: bool, is_if_zero: bool)
    cond_stack: List[Tuple[bool, bool]] = []
    in_block_comment = False
    directive_opened_comment = False
    in_objc_block = False
    objc_brace_depth = 0
    in_objc_brace_block = False
    i = 0
    n = len(lines)

    while i < n:
        line = lines[i]
        # Join backslash-continued directive lines while preserving line count
        lead_rest, lead_len = ("", 0) if in_block_comment else _pp_strip_leading_block_comments(line)
        if not in_block_comment and lead_rest.startswith("#"):
            joined_count = 1
            full_dir = lead_rest
            while _pp_dir_has_cont(full_dir) and i + joined_count < n:
                full_dir = _pp_dir_strip_cont(full_dir) + lines[i + joined_count]
                joined_count += 1
            stripped = full_dir[1:].lstrip()
            parent_active = all(a for a, _ in cond_stack)

            if stripped.startswith(("if ", "if\t", "if(")):
                cond = stripped[2:].lstrip()
                if not parent_active:
                    cond_stack.append((False, True))
                elif _pp_is_definitely_false(cond):
                    cond_stack.append((False, False))
                else:
                    cond_stack.append((True, True))
            elif re.match(r"^(?:ifdef|ifndef)\b", stripped):
                cond_stack.append((parent_active, parent_active))
            elif re.match(r"^else\b", stripped):
                if cond_stack:
                    _, taken = cond_stack.pop()
                    outer_active = all(a for a, _ in cond_stack)
                    cond_stack.append((outer_active and not taken, True))
            elif re.match(r"^elif\b", stripped):
                if cond_stack:
                    _, taken = cond_stack.pop()
                    outer_active = all(a for a, _ in cond_stack)
                    cond = stripped[4:].lstrip()
                    if not outer_active or taken:
                        cond_stack.append((False, True))
                    elif _pp_is_definitely_false(cond):
                        cond_stack.append((False, False))
                    else:
                        cond_stack.append((True, True))
            elif re.match(r"^endif\b", stripped):
                if cond_stack:
                    cond_stack.pop()

            in_block_comment = _update_block_comment_state(full_dir, in_block_comment)
            if in_block_comment:
                directive_opened_comment = True
            for _ in range(joined_count):
                out_lines.append("")
            i += joined_count
            continue

        # Continuation lines of a `/*` comment opened on a blanked `#` directive line
        if directive_opened_comment:
            end_idx = line.find("*/")
            if end_idx == -1:
                out_lines.append("")
                i += 1
                continue
            directive_opened_comment = False
            in_block_comment = False
            line = " " * (end_idx + 2) + line[end_idx + 2 :]

        # Track multi-line comments for non-directive lines
        active = all(a for a, _ in cond_stack)
        if not active:
            if in_block_comment:
                in_block_comment = _update_block_comment_state(line, in_block_comment)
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

        # Fast-path block comment state tracking on active code lines
        if in_block_comment or "/*" in line:
            in_block_comment = _update_block_comment_state(line, in_block_comment)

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
_SYS_TYPEDEF_AGG_RE = re.compile(r"\btypedef\s+(?:struct|union|enum)\b[^{;]*\{[^{}]*\}\s*([A-Za-z_][A-Za-z0-9_]*)\s*;")
_SYS_TYPEDEF_FNPTR_RE = re.compile(r"\btypedef\b[^;{}]*?\(\s*\*+\s*([A-Za-z_][A-Za-z0-9_]*)\s*\)\s*\([^;]*\)\s*;")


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


def _scan_c_line_delims(line: str) -> Tuple[int, int]:
    """Compute net `(brace_delta, paren_delta)` ignoring characters inside string/char literals."""
    if '"' not in line and "'" not in line:
        return (line.count("{") - line.count("}"), line.count("(") - line.count(")"))
    bd = 0
    pd = 0
    in_q: Optional[str] = None
    i = 0
    n = len(line)
    while i < n:
        ch = line[i]
        if in_q is not None:
            if ch == "\\" and i + 1 < n:
                i += 2
                continue
            if ch == in_q:
                in_q = None
            i += 1
            continue
        if ch in ('"', "'"):
            in_q = ch
        elif ch == "{":
            bd += 1
        elif ch == "}":
            bd -= 1
        elif ch == "(":
            pd += 1
        elif ch == ")":
            pd -= 1
        i += 1
    return (bd, pd)


_PURE_TAG_SKIP_ATTRS = frozenset({
    "__extension__",
    "__packed",
    "__aligned",
    "__may_alias__",
    "__transparent_union__",
    "__designated_init__",
    "__randomize_layout",
    "__no_randomize_layout",
})


def _is_pure_tag_decl(joined_stmt: str) -> bool:
    """Return True iff `joined_stmt` is a pure `struct`/`union`/`enum` definition or forward decl.

    Rejects variable definitions (`struct S s = ...;`, `struct S { int x; } g;`) and function
    prototypes returning a struct/union/enum (`struct tm *gmtime(...);`).
    """
    n = len(joined_stmt)
    i = 0
    brace_depth = 0
    paren_depth = 0
    saw_brace = False
    after_last_brace = False
    tag_words = 0  # 0: expecting struct/union/enum, 1: got kw, 2: got tag name
    in_q: Optional[str] = None
    while i < n:
        ch = joined_stmt[i]
        if in_q is not None:
            if ch == "\\" and i + 1 < n:
                i += 2
                continue
            if ch == in_q:
                in_q = None
            i += 1
            continue
        if ch in ('"', "'"):
            in_q = ch
            i += 1
            continue
        if ch.isalpha() or ch == "_":
            j = i + 1
            while j < n and (joined_stmt[j].isalnum() or joined_stmt[j] == "_"):
                j += 1
            word = joined_stmt[i:j]
            i = j
            if brace_depth == 0 and paren_depth == 0:
                if word in ("__attribute__", "__attribute", "__declspec", "__declspec__", "_Alignas", "__aligned"):
                    k = i
                    while k < n and joined_stmt[k] in " \t\r\n":
                        k += 1
                    if k < n and joined_stmt[k] == "(":
                        d = 1
                        k += 1
                        while k < n and d > 0:
                            c2 = joined_stmt[k]
                            if c2 == "(":
                                d += 1
                            elif c2 == ")":
                                d -= 1
                            k += 1
                        i = k
                    continue
                if word in _PURE_TAG_SKIP_ATTRS:
                    continue
                if after_last_brace:
                    # Declarator identifier after closing `}` (e.g. `struct S { int x; } g;`)
                    return False
                if not saw_brace:
                    if tag_words == 0 and word in ("struct", "union", "enum"):
                        tag_words = 1
                    elif tag_words == 1:
                        tag_words = 2
                    elif tag_words >= 2:
                        # Declarator identifier without body (e.g. `struct foo bar;`)
                        return False
            continue
        if ch == "{":
            brace_depth += 1
            saw_brace = True
            after_last_brace = False
            i += 1
            continue
        if ch == "}":
            brace_depth = max(0, brace_depth - 1)
            if brace_depth == 0:
                after_last_brace = True
            i += 1
            continue
        if ch == "(":
            if brace_depth == 0 and paren_depth == 0 and not saw_brace:
                return False
            paren_depth += 1
            i += 1
            continue
        if ch == ")":
            paren_depth = max(0, paren_depth - 1)
            i += 1
            continue
        if brace_depth == 0 and paren_depth == 0:
            if ch == "=":
                return False
            if ch == "*" and not saw_brace:
                return False
            if after_last_brace and ch == "*":
                return False
        i += 1
    return True


def _filter_gcc_e_output_with_sys_typedefs(
    pp_text: str,
    target_path: Optional[str] = None,
    user_include_dirs: Sequence[str] = (),
) -> Tuple[str, Set[str]]:
    """Filter `gcc -E` output using GCC/MinGW linemarker include-stack flags (`1`=enter, `2`=return, `3`=system).

    Handles POSIX, macOS, and Windows/MSYS2/MinGW drive-letter & backslash paths cleanly.
    Tracks full brace/paren depth inside system headers so multi-line prototypes and inline
    function bodies never leak middle lines (e.g. `struct file_handle *__handle`,
    `union { _Float16 _Complex __a; } __u = { ... };`), while keeping pure `typedef` and
    `struct`/`union`/`enum` definitions/forward declarations for type resolution.
    """
    out_lines: List[str] = []
    sys_lines: List[str] = []
    include_stack: List[bool] = []
    in_builtin = False
    in_current_sys_marker = False
    sys_brace_depth = 0
    sys_paren_depth = 0
    sys_state = "idle"  # "idle" | "keep_td" | "cand_tag" | "drop"
    sys_saw_brace = False
    sys_cand_indices: List[int] = []
    sys_cand_lines: List[str] = []

    def _flush_sys_cand(accept: bool) -> None:
        if accept:
            for idx, text in zip(sys_cand_indices, sys_cand_lines):
                out_lines[idx] = text
        sys_cand_indices.clear()
        sys_cand_lines.clear()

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
            cur_hdr_norm = _norm_fs_path(norm_hdr_path) if not is_pseudo else ""
            is_target_hdr = bool(target_norm is not None and cur_hdr_norm == target_norm)
            is_explicit_user = is_target_hdr or bool(
                cur_hdr_norm
                and any(cur_hdr_norm == pref or cur_hdr_norm.startswith(pref + "/") for pref in explicit_user_prefixes)
            )
            is_sys_path = (not is_pseudo) and (not is_explicit_user) and _is_system_header_path(norm_hdr_path)
            has_sys_flag = "3" in flags and not is_explicit_user
            if "1" in flags:
                is_sys = is_pseudo if is_explicit_user else (has_sys_flag or is_pseudo or is_sys_path)
                include_stack.append(is_sys)
                in_current_sys_marker = is_sys
            elif "2" in flags:
                if include_stack:
                    include_stack.pop()
                in_current_sys_marker = has_sys_flag or is_sys_path
            else:
                in_current_sys_marker = has_sys_flag or is_sys_path

            if is_pseudo:
                in_builtin = True
            else:
                in_builtin = False
                if (
                    target_norm is not None
                    and "1" not in flags
                    and "2" not in flags
                    and not has_sys_flag
                    and not is_sys_path
                    and is_target_hdr
                ):
                    include_stack.clear()
                    in_current_sys_marker = False
            out_lines.append("")
            continue
        if line.lstrip().startswith("#"):
            out_lines.append("")
            continue
        in_system_header = in_builtin or in_current_sys_marker or any(include_stack)
        if not in_system_header:
            if sys_cand_indices:
                _flush_sys_cand(False)
            sys_state = "idle"
            sys_brace_depth = 0
            sys_paren_depth = 0
            sys_saw_brace = False
            out_lines.append(line)
            continue

        sys_lines.append(line)
        stripped = line.strip()
        if sys_state == "idle":
            if not stripped:
                out_lines.append("")
                continue
            no_ext = re.sub(r"^(?:__extension__\s+)+", "", stripped)
            if re.match(r"^typedef\b", no_ext):
                sys_state = "keep_td"
                out_lines.append(line)
            elif re.match(r"^(?:struct|union|enum)\b", no_ext):
                sys_state = "cand_tag"
                sys_cand_indices.append(len(out_lines))
                sys_cand_lines.append(line)
                out_lines.append("")
            else:
                sys_state = "drop"
                out_lines.append("")
        elif sys_state == "keep_td":
            out_lines.append(line)
        elif sys_state == "cand_tag":
            sys_cand_indices.append(len(out_lines))
            sys_cand_lines.append(line)
            out_lines.append("")
        else:
            out_lines.append("")

        bd, pd = _scan_c_line_delims(line)
        if bd > 0 or "{" in line:
            sys_saw_brace = True
        sys_brace_depth = max(0, sys_brace_depth + bd)
        sys_paren_depth = max(0, sys_paren_depth + pd)

        if sys_brace_depth == 0 and sys_paren_depth == 0:
            if stripped.endswith(";") or (sys_state == "drop" and sys_saw_brace and stripped.endswith("}")):
                if sys_state == "cand_tag":
                    _flush_sys_cand(_is_pure_tag_decl("\n".join(sys_cand_lines)))
                sys_state = "idle"
                sys_saw_brace = False

    if sys_cand_indices:
        _flush_sys_cand(False)

    sys_td_names: Set[str] = set()
    sys_blob = "\n".join(sys_lines)
    for rx in (_SYS_TYPEDEF_RE, _SYS_TYPEDEF_AGG_RE, _SYS_TYPEDEF_FNPTR_RE):
        for tm in rx.finditer(sys_blob):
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
                    ptr_depth=0,
                ).with_ptr(
                    is_const=ptr_mod.is_const,
                    is_restrict=ptr_mod.is_restrict,
                    is_volatile=ptr_mod.is_volatile,
                    address_space=ptr_mod.address_space,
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
# C11 Type Matching & Lvalue Conversion Engine (for `_Generic`)
# ---------------------------------------------------------------------------


_DISTINCT_CHAR_NAMES = frozenset({"char", "signed char", "unsigned char"})
_LONG_NAMES = frozenset({"long", "signed long", "long int"})
_LLONG_NAMES = frozenset({"long long", "signed long long", "long long int"})
_ULONG_NAMES = frozenset({"unsigned long", "unsigned long int"})
_ULLONG_NAMES = frozenset({"unsigned long long", "unsigned long long int"})

_FIXED_WIDTH_LP64_CANON: Dict[str, str] = {
    "int8_t": "signed char",
    "uint8_t": "unsigned char",
    "int16_t": "short",
    "uint16_t": "unsigned short",
    "int32_t": "int",
    "uint32_t": "unsigned int",
    "int64_t": "long",
    "uint64_t": "unsigned long",
    "size_t": "unsigned long",
    "ssize_t": "long",
    "ptrdiff_t": "long",
    "intptr_t": "long",
    "uintptr_t": "unsigned long",
}


def _normalize_c_type_name(raw: str) -> str:
    """Canonicalize C11 integer specifier word order and LP64 stdint aliases."""
    s = raw.strip()
    if s in _FIXED_WIDTH_LP64_CANON:
        return _FIXED_WIDTH_LP64_CANON[s]
    if " " not in s:
        return s
    parts = s.split()
    n_long = parts.count("long")
    has_short = "short" in parts
    has_unsigned = "unsigned" in parts
    has_signed = "signed" in parts
    has_char = "char" in parts
    has_int = "int" in parts
    known_only = all(p in ("signed", "unsigned", "short", "long", "int", "char") for p in parts)
    if not known_only:
        return s
    if has_char:
        if has_unsigned:
            return "unsigned char"
        if has_signed:
            return "signed char"
        return "char"
    if has_short:
        return "unsigned short" if has_unsigned else "short"
    if n_long >= 2:
        return "unsigned long long" if has_unsigned else "long long"
    if n_long == 1:
        return "unsigned long" if has_unsigned else "long"
    if has_int or has_signed or has_unsigned:
        return "unsigned int" if has_unsigned else "int"
    return s


def _c11_strip_top_quals(node: CTypeNode) -> CTypeNode:
    """Drop top-level qualifiers (used for C11 §6.7.6.3p15 parameter compatibility)."""
    if isinstance(node, CPtrNode):
        if not (node.is_const or node.is_volatile or node.is_restrict or node.address_space):
            return node
        return CPtrNode(inner=node.inner)
    if isinstance(node, CBaseTypeNode):
        if not (node.is_const or node.is_volatile or node.is_restrict or node.address_space):
            return node
        return CBaseTypeNode(
            kind=node.kind,
            bit_width=node.bit_width,
            is_signed=node.is_signed,
            name=node.name,
            c_name=node.c_name,
            typeof_expr=node.typeof_expr,
        )
    return node


def _c11_is_null_ptr_const(expr: CExpr) -> bool:
    if isinstance(expr, CIntLit) and expr.value == 0:
        return True
    if isinstance(expr, CCast) and expr.target_type.is_void_ptr and isinstance(expr.expr, CIntLit) and expr.expr.value == 0:
        return True
    return False


def _c11_merge_ptr_quals(a: CType, b: CType) -> Optional[CType]:
    """Composite pointer type for ternary expressions with compatible pointees."""
    na = a._ensure_declarator()
    nb = b._ensure_declarator()
    if not (isinstance(na, CPtrNode) and isinstance(nb, CPtrNode)):
        return None
    ia = na.inner
    ib = nb.inner
    # Strip top-level qualifiers on the immediate pointee to check compatibility,
    # then union const/volatile/restrict qualifiers per C11 §6.5.15p6.
    if isinstance(ia, CBaseTypeNode) and isinstance(ib, CBaseTypeNode):
        ua = _c11_strip_top_quals(ia)
        ub = _c11_strip_top_quals(ib)
        if not _c11_decl_node_compatible(ua, ub):
            return None
        merged_inner: CTypeNode = CBaseTypeNode(
            kind=ia.kind,
            bit_width=ia.bit_width,
            is_signed=ia.is_signed,
            is_const=ia.is_const or ib.is_const,
            is_volatile=ia.is_volatile or ib.is_volatile,
            is_restrict=ia.is_restrict or ib.is_restrict,
            address_space=ia.address_space if ia.address_space is not None else ib.address_space,
            name=ia.name,
            c_name=ia.c_name,
            typeof_expr=ia.typeof_expr,
        )
        return replace(
            a,
            is_const=a.is_const or b.is_const,
            is_volatile=a.is_volatile or b.is_volatile,
            is_restrict=a.is_restrict or b.is_restrict,
            address_space=a.address_space if a.address_space is not None else b.address_space,
            declarator=CPtrNode(inner=merged_inner),
        )
    if _c11_decl_node_compatible(ia, ib):
        return a
    return None


def _c11_lvalue_convert(ty: CType) -> CType:
    """Apply C11 §6.5.1.1p2 lvalue conversion + array/function decay for `_Generic`."""
    node = ty._ensure_declarator()
    # Array-to-pointer decay: `T[N]` -> `T *`
    if isinstance(node, CArrayNode):
        elem_node = node.inner
        new_decl: CTypeNode = CPtrNode(inner=elem_node)
        return CType(
            kind=ty.kind,
            bit_width=ty.bit_width,
            is_signed=ty.is_signed,
            ptr_depth=ty.ptr_depth + 1,
            is_const=ty.is_const,
            is_restrict=ty.is_restrict,
            is_volatile=ty.is_volatile,
            address_space=ty.address_space,
            ptr_const=(False,) + ty.ptr_const,
            ptr_restrict=(False,) + ty.ptr_restrict,
            ptr_volatile=(False,) + ty.ptr_volatile,
            ptr_address_space=(None,) + ty.ptr_address_space,
            array_dims=ty.array_dims[1:],
            name=ty.name,
            inline_fields=ty.inline_fields,
            params=ty.params,
            ret=ty.ret,
            is_variadic=ty.is_variadic,
            c_name=ty.c_name,
            typeof_expr=ty.typeof_expr,
            declarator=new_decl,
        )
    # Function-to-pointer decay: `R(P...)` -> `R(*)(P...)`
    if isinstance(node, CFuncNode):
        return CType.fn_ptr(
            ret=ty.ret if ty.ret is not None else CType.prim("void"),
            params=ty.params,
            is_variadic=ty.is_variadic,
            ptr_depth=1,
        )
    # Drop top-level qualifiers on pointer itself (NOT on pointee!)
    if isinstance(node, CPtrNode):
        if not (node.is_const or node.is_volatile or node.is_restrict or node.address_space):
            return ty
        unqual = CPtrNode(inner=node.inner)
        p_const = (False,) + ty.ptr_const[1:] if ty.ptr_const else (False,)
        p_restrict = (False,) + ty.ptr_restrict[1:] if ty.ptr_restrict else (False,)
        p_volatile = (False,) + ty.ptr_volatile[1:] if ty.ptr_volatile else (False,)
        p_as = (None,) + ty.ptr_address_space[1:] if ty.ptr_address_space else (None,)
        return replace(
            ty,
            ptr_const=p_const,
            ptr_restrict=p_restrict,
            ptr_volatile=p_volatile,
            ptr_address_space=p_as,
            declarator=unqual,
        )
    # Drop top-level qualifiers on scalar/aggregate value
    if isinstance(node, CBaseTypeNode):
        if not (node.is_const or node.is_volatile or node.is_restrict or node.address_space):
            return ty
        unqual_b = CBaseTypeNode(
            kind=node.kind,
            bit_width=node.bit_width,
            is_signed=node.is_signed,
            name=node.name,
            c_name=node.c_name,
            typeof_expr=node.typeof_expr,
        )
        return replace(
            ty,
            is_const=False,
            is_restrict=False,
            is_volatile=False,
            address_space=None,
            declarator=unqual_b,
        )
    return ty


def _c11_base_compatible(a: CBaseTypeNode, b: CBaseTypeNode) -> bool:
    if (
        a.is_const != b.is_const
        or a.is_volatile != b.is_volatile
        or a.is_restrict != b.is_restrict
        or a.address_space != b.address_space
    ):
        return False
    if a.kind != b.kind:
        return False
    if a.kind in ("struct", "union", "enum"):
        if a.name is not None and b.name is not None:
            return a.name == b.name
        # Distinct anonymous structs/unions/enums are never compatible in C11.
        return a is b
    if a.is_signed != b.is_signed:
        return False
    an = _normalize_c_type_name(a.c_name)
    bn = _normalize_c_type_name(b.c_name)
    # C11 §6.2.5p15: `char`, `signed char`, and `unsigned char` are three distinct types.
    if an in _DISTINCT_CHAR_NAMES and bn in _DISTINCT_CHAR_NAMES:
        return an == bn
    # C11 §6.2.5: `long` and `long long` are distinct integer types even on LP64.
    if (an in _LONG_NAMES and bn in _LLONG_NAMES) or (an in _LLONG_NAMES and bn in _LONG_NAMES):
        return False
    if (an in _ULONG_NAMES and bn in _ULLONG_NAMES) or (an in _ULLONG_NAMES and bn in _ULONG_NAMES):
        return False
    return True


def _c11_decl_node_compatible(a: CTypeNode, b: CTypeNode) -> bool:
    if type(a) is not type(b):
        return False
    if isinstance(a, CBaseTypeNode) and isinstance(b, CBaseTypeNode):
        return _c11_base_compatible(a, b)
    if isinstance(a, CPtrNode) and isinstance(b, CPtrNode):
        if (
            a.is_const != b.is_const
            or a.is_volatile != b.is_volatile
            or a.is_restrict != b.is_restrict
            or a.address_space != b.address_space
        ):
            return False
        return _c11_decl_node_compatible(a.inner, b.inner)
    if isinstance(a, CArrayNode) and isinstance(b, CArrayNode):
        if a.length is not None and b.length is not None and a.length != b.length:
            return False
        return _c11_decl_node_compatible(a.inner, b.inner)
    if isinstance(a, CFuncNode) and isinstance(b, CFuncNode):
        if a.is_variadic != b.is_variadic or len(a.params) != len(b.params):
            return False
        if not _c11_decl_node_compatible(a.ret, b.ret):
            return False
        for pa, pb in zip(a.params, b.params):
            # C11 §6.7.6.3p15: top-level qualifiers on parameters do not affect compatibility.
            if not _c11_decl_node_compatible(
                _c11_strip_top_quals(pa._ensure_declarator()),
                _c11_strip_top_quals(pb._ensure_declarator()),
            ):
                return False
        return True
    return False


def _c11_types_compatible(a: CType, b: CType) -> bool:
    """Return True iff two `CType` objects are compatible under C11 §6.2.7 / §6.5.1.1."""
    return _c11_decl_node_compatible(a._ensure_declarator(), b._ensure_declarator())


def _c11_int_lit_type(lit: CIntLit) -> CType:
    """Compute exact C11 integer type for an integer literal (LP64)."""
    suf = lit.suffix.lower()
    has_u = "u" in suf
    has_ll = "ll" in suf
    has_l = (not has_ll) and ("l" in suf)
    val = lit.value
    if has_ll:
        if not has_u and lit.base != 10 and val > 0x7FFFFFFFFFFFFFFF:
            return CType.prim("u64", c_name="unsigned long long")
        return CType.prim("u64" if has_u else "i64", c_name="unsigned long long" if has_u else "long long")
    if has_l:
        if not has_u and lit.base != 10 and val > 0x7FFFFFFFFFFFFFFF:
            return CType.prim("u64", c_name="unsigned long")
        return CType.prim("u64" if has_u else "i64", c_name="unsigned long" if has_u else "long")
    if has_u:
        if val <= 0xFFFFFFFF:
            return CType.prim("u32", c_name="unsigned int")
        return CType.prim("u64", c_name="unsigned long")
    if val <= 0x7FFFFFFF:
        return CType.prim("i32", c_name="int")
    if lit.base != 10 and val <= 0xFFFFFFFF:
        return CType.prim("u32", c_name="unsigned int")
    if lit.base != 10 and val > 0x7FFFFFFFFFFFFFFF:
        return CType.prim("u64", c_name="unsigned long")
    return CType.prim("i64", c_name="long")


def _c11_int_rank(ty: CType) -> int:
    an = _normalize_c_type_name(ty.c_name)
    if ty.kind == "bool":
        return 1
    if ty.kind in ("i8", "u8"):
        return 2
    if ty.kind in ("i16", "u16"):
        return 3
    if ty.kind in ("i32", "u32", "enum"):
        return 4
    if ty.kind in ("i64", "u64", "usize", "isize"):
        if an in _LLONG_NAMES or an in _ULLONG_NAMES:
            return 6
        return 5
    if ty.kind in ("i128", "u128"):
        return 7
    return 0


def _c11_int_promote(ty: CType) -> CType:
    if ty.is_integer and ty.bit_width < 32:
        return CType.prim("i32", c_name="int")
    if ty.kind == "bool" and not ty.is_pointer and not ty.is_array:
        return CType.prim("i32", c_name="int")
    if ty.kind == "enum" and not ty.is_pointer and not ty.is_array:
        return CType.prim("i32", c_name="int")
    return ty


def _c11_usual_arith_type(left: CType, right: CType) -> CType:
    """Apply C11 §6.3.1.8 usual arithmetic conversions on lvalue-converted types."""
    l = _c11_lvalue_convert(left)
    r = _c11_lvalue_convert(right)
    if l.is_float or r.is_float:
        if l.kind == "f64" or r.kind == "f64":
            return CType.prim("f64", c_name="double")
        return CType.prim("f32", c_name="float")
    l = _c11_int_promote(l)
    r = _c11_int_promote(r)
    if _c11_types_compatible(l, r):
        return l
    l_uns = l.is_unsigned
    r_uns = r.is_unsigned
    lr = _c11_int_rank(l)
    rr = _c11_int_rank(r)
    if l_uns == r_uns:
        return l if lr >= rr else r
    uns_t, sig_t, ur, sr = (l, r, lr, rr) if l_uns else (r, l, rr, lr)
    if ur >= sr:
        return uns_t
    if sig_t.bit_width > uns_t.bit_width:
        return sig_t
    # C11 §6.3.1.8: unsigned type corresponding to the signed operand's type (preserves `long long` rank).
    sig_cn = _normalize_c_type_name(sig_t.c_name)
    if sig_cn in _LLONG_NAMES:
        return CType.prim("u64", c_name="unsigned long long")
    return CType.prim("u64" if sig_t.bit_width >= 64 else "u32", c_name="unsigned long" if sig_t.bit_width >= 64 else "unsigned int")


# ---------------------------------------------------------------------------
# Recursive-Descent Typedef-Aware C11 Parser
# ---------------------------------------------------------------------------


_STORAGE_KWS = {"typedef", "extern", "static", "register", "auto", "_Thread_local", "__thread"}
_FUNC_SPEC_KWS = {"inline", "__inline", "__inline__", "__forceinline", "_Noreturn"}
_DECL_DECORATOR_KWS = frozenset({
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
    "_Alignas",
    "__nonnull",
})
_DECL_NON_ASM_DECORATOR_KWS = frozenset({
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
})
_DECL_PAREN_ATTR_KWS = frozenset({
    "__attribute__",
    "__attribute",
    "_Alignas",
    "__declspec",
    "__declspec__",
    "__nonnull",
})
_ASM_QUALS = frozenset({
    "volatile",
    "__volatile",
    "__volatile__",
    "inline",
    "__inline",
    "__inline__",
    "goto",
})
_LINUX_BARE_ATTRS = frozenset({
    "__init", "__exit", "__initdata", "__initconst", "__exitdata", "__exitconst",
    "__init_or_module", "__initdata_or_module", "__meminit", "__meminitdata",
    "__kernel", "__percpu", "__force", "__bitwise", "__must_check",
    "__always_inline", "__always_unused", "__maybe_unused",
    "noinline", "noinline_for_stack", "__noinline", "asmlinkage", "notrace", "nokprobe_inline",
    "__cold", "__hot", "__pure", "__weak", "__visible", "__noreturn",
    "__flatten", "__packed", "__read_mostly", "__ro_after_init",
    "__cacheline_aligned", "__cacheline_aligned_in_smp",
    "____cacheline_aligned", "____cacheline_aligned_in_smp",
    "____cacheline_internodealigned_in_smp",
    "__page_aligned_data", "__page_aligned_bss",
    "__ref", "__refdata", "__refconst", "__sched", "__kprobes",
    "__latent_entropy", "__randomize_layout", "__no_randomize_layout",
    "__must_be_array", "__fix_address", "__no_sanitize",
    "__THROW", "__THROWNL", "__LEAF", "__LEAF_ATTR", "__wur",
    "__attribute_malloc__", "__attribute_pure__", "__attribute_const__",
    "__attribute_deprecated__", "__attribute_warn_unused_result__",
    "__attribute_used__", "__attribute_noinline__", "__attribute_artificial__",
    "__nonstring", "__fallthrough", "__returns_nonnull",
    "__extern_inline", "__extern_always_inline",
    "__no_sanitize_address", "__no_sanitize_undefined", "__no_kcsan", "__no_kmsan",
    # Real-world C library/runtime qualifiers (zlib, redis, FFmpeg, postgres, CPython, mimalloc)
    "z_const", "redisAtomic",
    "av_unused", "av_always_inline", "av_cold", "av_pure", "av_const", "av_restrict", "av_noinline",
    "pg_noreturn", "pg_nodiscard", "pg_noinline", "pg_attribute_cold", "pg_attribute_hot",
    "mi_attr_noexcept",
    "Py_NO_INLINE", "_Py_HOT_FUNCTION", "Py_COLD_FUNCTION", "Py_EXTERN", "Py_ALWAYS_INLINE",
    "TABLE_CONST", "__stored_key", "__init_memblock",
    "PG_USED_FOR_ASSERTS_ONLY", "internal_function",
    "ossl_unused", "ossl_inline",
    "mi_decl_nodiscard", "mi_decl_export", "mi_decl_noinline", "mi_decl_restrict",
    "_In_", "_Out_", "_Inout_", "_In_opt_", "_Out_opt_", "_Inout_opt_", "_Outptr_", "_Reserved_",
    "__uninitialized", "ngx_inline", "ngx_cdecl", "ngx_libc_cdecl",
    "GRAPH_RDLOCK", "GRAPH_WRLOCK", "pTHX_", "aTHX_",
})
_LINUX_PAREN_ATTRS = frozenset({
    "__aligned", "__counted_by", "__counted_by_le", "__counted_by_be",
    "__counted_by_expr",
    "__sized_by", "__sized_by_le", "__sized_by_be",
    "__free", "__cleanup", "__context_unsafe", "__alias",
    "__printf", "__scanf", "__acquires", "__releases", "__must_hold",
    "__must_hold_shared", "__must_hold_exclusive", "__cond_acquires",
    "__must_not_hold", "__no_context_analysis",
    "__guarded_by", "__pt_guarded_by", "__counted_by_ptr",
    "__requires_shared", "__requires_exclusive",
    "__exclusive_lock_function", "__shared_lock_function", "__unlock_function",
    "__no_thread_safety_analysis", "__must_hold_read", "__must_hold_write",
    "__acquires_shared", "__releases_shared", "__acquire_shared", "__release_shared",
    "__acquire", "__release", "__cond_lock", "__expects", "__guards_lock",
    "__warnattr",
    "__attr_access", "__attr_access_none", "__fortified_attr_access",
    "__attr_dealloc", "__attribute_alloc_size__", "__attribute_alloc_align__",
    "__attribute_copy__", "__attribute_format_arg__", "__attribute_format_strfmon__",
    "pg_attribute_printf", "pg_attribute_format_arg", "pg_attribute_aligned",
    "av_printf_format", "av_alloc_size", "DECLSPEC_ALIGN",
})
_ALIGNED_DECL_MACROS = frozenset({
    "DECLARE_ALIGNED",
    "DECLARE_ASM_ALIGNED",
    "DECLARE_ASM_CONST",
    "DECLARE_ALIGNED_ATOMIC",
})
_STMT_STANDALONE_MACROS = frozenset({
    "Py_BEGIN_ALLOW_THREADS",
    "Py_END_ALLOW_THREADS",
    "_PySSL_FIX_ERRNO",
    "Py_UNREACHABLE",
    "Py_RETURN_NONE",
    "Py_RETURN_TRUE",
    "Py_RETURN_FALSE",
})
_STRUCT_EMBED_MACRO_SUFFIXES = (
    "_HEAD",
    "_VAR_HEAD",
    "_FIELDS",
    "_HEADER",
    "_MEMBERS",
    "_BASE",
    "_BODY",
    "_MIXIN",
)
_BINOP_PREC: Dict[str, int] = {
    "||": 1,
    "&&": 2,
    "|": 3,
    "^": 4,
    "&": 5,
    "==": 6,
    "!=": 6,
    "<": 7,
    "<=": 7,
    ">": 7,
    ">=": 7,
    "<<": 8,
    ">>": 8,
    "+": 9,
    "-": 9,
    "*": 10,
    "/": 10,
    "%": 10,
}
_TYPEOF_KWS = {"typeof", "__typeof", "__typeof__", "typeof_unqual", "__typeof_unqual__"}
_ADDR_SPACE_KWS = {"__seg_gs", "__seg_fs", "__iomem", "__rcu"}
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
    "_int64",
    "__int128",
    "__int128_t",
    "__uint128_t",
    "_Float16",
    "_Float32",
    "_Float64",
    "_Float128",
    "_Float32x",
    "_Float64x",
    "_Complex",
    "__complex__",
    "_Imaginary",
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
    has_explicit_spec: bool = False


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
        str_macros: Optional[Dict[str, str]] = None,
    ) -> None:
        self.tokens = tokens
        self.init_macros: Dict[str, CFnMacro] = init_macros if init_macros is not None else {}
        self.stmt_macros: Dict[str, CFnMacro] = stmt_macros if stmt_macros is not None else {}
        self.str_macros: Dict[str, str] = str_macros if str_macros is not None else {}
        self.pos = 0
        self.cur: _Tok = self.tokens[0]
        self.filename = filename
        # Scoped symbol tables: value is CType for typedef, None for shadowed local variable
        base_td: Dict[str, Optional[CType]] = {}
        for k, v in (typedefs if typedefs is not None else default_c11_typedefs()).items():
            base_td[k] = v
        self.scopes: List[Dict[str, Optional[CType]]] = [base_td]
        self.var_type_scopes: List[Dict[str, CType]] = [{}]
        self.const_env: Dict[str, int] = dict(const_env) if const_env else {}
        self.const_env_scopes: List[List[Tuple[str, bool, int]]] = [[]]
        self.local_const_scopes: List[Set[str]] = [set()]
        self._nested_cases_stack: List[List[CCase]] = []
        self.plain_char_unsigned = False

        # Collected top-level declarations
        self.typedefs: List[CTypedefDecl] = []
        self.enums: List[CEnumDecl] = []
        self.structs: List[CStructDecl] = []
        self.unions: List[CUnionDecl] = []
        self.globals: List[CGlobalVar] = []
        self.functions: List[CFuncDecl] = []

    # --- Token Navigation ---------------------------------------------------

    def _restore(self, pos: int) -> None:
        self.pos = pos
        self.cur = self.tokens[pos]

    def peek(self, offset: int = 1) -> _Tok:
        idx = self.pos + offset
        if idx >= len(self.tokens):
            return self.tokens[-1]
        return self.tokens[idx]

    def advance(self) -> _Tok:
        tok = self.cur
        if self.pos + 1 < len(self.tokens):
            self.pos += 1
            self.cur = self.tokens[self.pos]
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
        self.const_env_scopes.append([])
        self.local_const_scopes.append(set())

    def pop_scope(self) -> None:
        if len(self.scopes) > 1:
            self.scopes.pop()
            self.var_type_scopes.pop()
            undo = self.const_env_scopes.pop()
            for name, had_prev, prev_val in reversed(undo):
                if had_prev:
                    self.const_env[name] = prev_val
                else:
                    self.const_env.pop(name, None)
            self.local_const_scopes.pop()

    def _set_const(self, name: str, val: int) -> None:
        if len(self.const_env_scopes) > 1:
            had_prev = name in self.const_env
            prev_val = self.const_env.get(name, 0)
            self.const_env_scopes[-1].append((name, had_prev, prev_val))
            self.local_const_scopes[-1].add(name)
            # Shadow any outer typedef of the same name in inner block scopes
            self.scopes[-1][name] = None
        self.const_env[name] = val

    def _is_shadowed_by_local_const(self, name: str) -> bool:
        if len(self.local_const_scopes) <= 1:
            return False
        for s in reversed(self.local_const_scopes[1:]):
            if name in s:
                return True
        return False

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
        if len(self.scopes) == 1:
            return self.scopes[0].get(name)
        for scope in reversed(self.scopes):
            if name in scope:
                return scope[name]
        return None

    def _is_known_value_ident(self, name: str) -> bool:
        if name in self.const_env:
            return True
        for scope in reversed(self.var_type_scopes):
            if name in scope:
                return True
        if len(self.scopes) > 1:
            for scope in reversed(self.scopes[1:]):
                if name in scope and scope[name] is None:
                    return True
        return False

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
            self._restore(saved)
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
        self._restore(saved)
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
        in_decl: bool = True,
        section_out: Optional[List[str]] = None,
        address_space_out: Optional[List[str]] = None,
        asm_reg_out: Optional[List[str]] = None,
    ) -> None:
        """Skip GNU/MinGW/MSVC/Linux/glibc decorators: `__extension__`, `__attribute__((...))`,
        `__declspec(...)`, calling conventions, `_Alignas(...)`, contextual C23 `alignas(...)`,
        `__nonnull ((...))`, kernel/glibc attribute macros, and (unless `keep_asm=True`) `__asm__(...)`."""
        while True:
            tok = self.cur
            kind = tok.kind
            if kind == "OP" and tok.value == "[" and self.peek(1).kind == "OP" and self.peek(1).value == "[":
                # C23 `[[nodiscard]]`, `[[maybe_unused]]`, `[[gnu::unused]]` attribute specifier
                self.advance()  # '['
                self.advance()  # '['
                depth = 2
                while depth > 0 and self.cur.kind != "EOF":
                    if self.cur.kind == "OP" and self.cur.value == "[":
                        depth += 1
                    elif self.cur.kind == "OP" and self.cur.value == "]":
                        depth -= 1
                    self.advance()
                continue
            if kind != "KW" and kind != "IDENT":
                break
            val = tok.value
            if kind == "IDENT":
                if (
                    val in ("__section__", "__section")
                    and not self.is_typedef_name(val)
                    and self.peek(1).kind == "OP"
                    and self.peek(1).value == "("
                ):
                    saved_sec = self.pos
                    self.advance()
                    if self._consume_section_attr_arg(section_out):
                        continue
                    self._restore(saved_sec)
                if in_decl and val == "alignas" and self.peek(1).kind == "OP" and self.peek(1).value == "(":
                    saved_al = self.pos
                    self.advance()
                    self._skip_balanced_parens()
                    after_al = self.cur
                    if after_al.kind == "OP" and after_al.value in ("{", ";", ",", ":"):
                        self._restore(saved_al)
                        break
                    continue
                if in_decl and val in _LINUX_PAREN_ATTRS and not self.is_typedef_name(val):
                    nxt = self.peek(1)
                    if nxt.kind == "OP" and nxt.value == "(":
                        self.advance()
                        self._skip_balanced_parens()
                        continue
                    if val == "__aligned":
                        self.advance()
                        continue
                if in_decl and val in _LINUX_BARE_ATTRS and not self.is_typedef_name(val):
                    nxt = self.peek(1)
                    if not (nxt.kind == "OP" and nxt.value in ("(", "=", ";", ",", ":")):
                        self.advance()
                        continue
                break
            if val in _DECL_NON_ASM_DECORATOR_KWS:
                self.advance()
                continue
            if val in _DECL_PAREN_ATTR_KWS:
                is_attr = val in ("__attribute__", "__attribute")
                if val == "__nonnull" and not (self.peek(1).kind == "OP" and self.peek(1).value == "("):
                    break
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
            if not keep_asm and val in ("__asm__", "__asm", "asm"):
                self.advance()
                while self.cur.kind == "KW" and self.cur.value in _ASM_QUALS:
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
                        self._restore(saved_asm)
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
        """GCC/Clang/vkd3d/Linux counted-by / sized-by macro attribute annotations."""
        if tok.kind != "IDENT" or self.is_typedef_name(tok.value):
            return False
        v = tok.value
        return v.endswith((
            "_counted_by",
            "_counted_by_or_null",
            "_counted_by_le",
            "_counted_by_be",
            "_sized_by",
            "_sized_by_or_null",
            "_sized_by_le",
            "_sized_by_be",
        ))

    def _skip_struct_closing_attrs(self, *, is_typedef_ctx: bool) -> None:
        """Skip GNU/alignment attribute macros right after `}` of a struct/union body
        without ever swallowing an ALL_CAPS typedef or declarator name."""
        self._skip_gnu_junk()
        while True:
            tok = self.cur
            nxt = self.peek(1)
            if (
                (self._is_counted_by_attr_ident(tok) or self._is_macro_prefix_ident(tok))
                and nxt.kind == "OP"
                and nxt.value == "("
            ):
                self.advance()
                self._skip_balanced_parens()
                self._skip_gnu_junk()
                continue
            if (
                not is_typedef_ctx
                and self._is_macro_prefix_ident(tok)
                and tok.value.startswith("__")
                and (
                    (nxt.kind == "OP" and nxt.value == ";")
                    or nxt.kind == "IDENT"
                    or (nxt.kind == "OP" and nxt.value == "*")
                )
            ):
                self.advance()
                self._skip_gnu_junk()
                continue
            break

    def _skip_trailing_attr_macros(
        self,
        *,
        section_out: Optional[List[str]] = None,
        asm_reg_out: Optional[List[str]] = None,
    ) -> None:
        """Skip chained trailing ALL_CAPS, Linux/glibc, or `*_counted_by(...)` attribute macros."""
        self._skip_gnu_junk(section_out=section_out, asm_reg_out=asm_reg_out)
        while (
            self._is_macro_prefix_ident(self.cur)
            or self._is_counted_by_attr_ident(self.cur)
            or (
                self.cur.kind == "IDENT"
                and self.cur.value in _LINUX_BARE_ATTRS
                and not self.is_typedef_name(self.cur.value)
            )
            or (
                self.cur.kind == "IDENT"
                and self.cur.value in _LINUX_PAREN_ATTRS
                and not self.is_typedef_name(self.cur.value)
                and self.peek(1).kind == "OP"
                and self.peek(1).value == "("
            )
        ):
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
            if self.cur.value in _LINUX_BARE_ATTRS:
                self.advance()
                self._skip_gnu_junk(section_out=section_out, asm_reg_out=asm_reg_out)
                continue
            if self._is_macro_prefix_ident(self.cur) and (
                (nxt.kind == "KW" and nxt.value in _DECL_DECORATOR_KWS)
                or (
                    nxt.kind == "IDENT"
                    and (
                        nxt.value in _LINUX_BARE_ATTRS
                        or nxt.value in _LINUX_PAREN_ATTRS
                        or self._is_macro_prefix_ident(nxt)
                        or self._is_counted_by_attr_ident(nxt)
                    )
                )
            ):
                self.advance()
                self._skip_gnu_junk(section_out=section_out, asm_reg_out=asm_reg_out)
                continue
            break

    def _is_macro_prefix_ident(self, tok: _Tok) -> bool:
        """Uppercase, non-typedef identifiers used as declaration decorators (`STBTT_DEF`, `DRWAV_API`)."""
        v = tok.value
        return (
            tok.kind == "IDENT"
            and len(v) >= 2
            and v.isupper()
            and "$" not in v
            and not self.is_typedef_name(v)
        )

    def _is_decl_prefix_macro(self, tok: _Tok, nxt: _Tok, *, has_type: bool = False) -> bool:
        """True when `tok` decorates a declaration instead of naming its type."""
        if tok.kind != "IDENT" or self.is_typedef_name(tok.value):
            return False
        if tok.value in _ALIGNED_DECL_MACROS or tok.value == "__user":
            return False
        if self._is_counted_by_attr_ident(tok) and nxt.kind == "OP" and nxt.value == "(":
            return True
        if tok.value in _COM_CALLCONV_MACROS:
            return (
                nxt.kind in ("KW", "IDENT")
                or (nxt.kind == "OP" and nxt.value == "*")
            )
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
        if nxt.kind == "OP" and nxt.value == "(" and self.peek(2).kind == "OP" and self.peek(2).value == "*":
            # Function-pointer return type: `OSSL_TIME (*now)(void *arg);`
            return False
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
                if (
                    (nxt.kind == "OP" and nxt.value == "*")
                    or (
                        before_ident
                        and (nxt.kind == "IDENT" or (nxt.kind == "KW" and nxt.value in _QUAL_KWS))
                    )
                ):
                    self.advance()
                    continue
                return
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
        """Return True if current position begins a C11/C23 declaration (typedef-aware!)."""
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
                or tok.value in ("_Static_assert", "static_assert", "_Alignas")
            ):
                res = True
        elif tok.kind == "IDENT":
            nxt = self.peek(1)
            # A label `IDENT :` is never a declaration even if IDENT matches a typedef name!
            if nxt.kind == "OP" and nxt.value == ":":
                res = False
            elif self._is_user_addr_space_spec_pos():
                res = True
            elif tok.value == "alignas" and nxt.kind == "OP" and nxt.value == "(":
                self.advance()
                self._skip_balanced_parens()
                after_al = self.cur
                if after_al.kind == "KW" or after_al.kind == "IDENT" or (after_al.kind == "OP" and after_al.value == "*"):
                    res = True
            elif self.is_typedef_name(tok.value) and not self._is_shadowed_by_local_const(tok.value):
                if nxt.kind == "OP" and nxt.value in (
                    ".", "->", "[", "++", "--", "=", "+=", "-=", "*=", "/=", "%=",
                    "&=", "|=", "^=", "<<=", ">>=", "?", ",", ";", "==", "!=", "<",
                    "<=", ">", ">=", "+", "-", "/", "%", "&", "|", "^", "&&", "||",
                    "<<", ">>",
                ):
                    res = False
                else:
                    res = True
            elif self._is_macro_prefix_ident(tok) and nxt.kind == "OP" and nxt.value == "(":
                # Parameterized ALL_CAPS decl prefix macro: `ZC_NUMA_ALIGNAS(16) uint8_t buf[64];`
                has_nonempty_args = not (self.peek(2).kind == "OP" and self.peek(2).value == ")")
                self.advance()
                self._skip_balanced_parens()
                self._skip_gnu_junk()
                after = self.cur
                if after.kind == "KW" and (
                    after.value in _TYPE_SPEC_KWS
                    or after.value in _QUAL_KWS
                    or after.value in _STORAGE_KWS
                    or after.value in _FUNC_SPEC_KWS
                    or after.value in _TYPEOF_KWS
                    or after.value in ("_Static_assert", "static_assert", "_Alignas")
                ):
                    res = True
                elif after.kind == "OP" and after.value == "*" and has_nonempty_args:
                    # Type-constructor macro pointer decl: `STACK_OF(X509_ATTRIBUTE) *sk;`
                    after_star = self.peek(1)
                    if after_star.kind == "IDENT" and self._is_known_value_ident(after_star.value):
                        t_after = self.peek(2)
                        res = t_after.kind == "OP" and t_after.value in ("=", ",")
                    else:
                        res = True
                elif after.kind == "IDENT" and (
                    self.is_typedef_name(after.value)
                    or (after.value == "alignas" and self.peek(1).kind == "OP" and self.peek(1).value == "(")
                    or self.peek(1).kind == "IDENT"
                ):
                    res = True
            elif nxt.kind == "IDENT" and (
                not self._is_macro_prefix_ident(tok) or nxt.line == tok.line
            ):
                res = True
            elif self._is_decl_prefix_macro(tok, nxt, has_type=False) and (
                (
                    nxt.kind == "KW"
                    and (
                        nxt.value in _TYPE_SPEC_KWS
                        or nxt.value in _QUAL_KWS
                        or nxt.value in _STORAGE_KWS
                        or nxt.value in _FUNC_SPEC_KWS
                        or nxt.value in _TYPEOF_KWS
                        or nxt.value == "_Alignas"
                    )
                )
                or (
                    nxt.kind == "IDENT"
                    and (
                        self.is_typedef_name(nxt.value)
                        or (nxt.value == "alignas" and self.peek(2).kind == "OP" and self.peek(2).value == "(")
                        or (self.peek(2).kind == "IDENT" and self.peek(2).line == nxt.line)
                        or (
                            self.peek(2).kind == "OP"
                            and self.peek(2).value == "("
                            and self.peek(3).kind == "OP"
                            and self.peek(3).value == "*"
                        )
                    )
                )
            ):
                res = True
            elif (
                not self._is_known_value_ident(tok.value)
                and nxt.kind == "OP"
                and nxt.value == "*"
            ):
                # Disambiguate unknown-typedef pointer decl (`Foo *p = ...;`, `Foo *a[3] = { ... };`,
                # `Foo **pp;`, `Foo *const p;`) from multiplication (`x * y;`).
                self.advance()  # base type ident
                star_count = 0
                has_ptr_qual = False
                while self.cur.kind == "OP" and self.cur.value == "*":
                    star_count += 1
                    self.advance()
                    while True:
                        if self.cur.kind == "KW" and self.cur.value in _QUAL_KWS:
                            has_ptr_qual = True
                            self.advance()
                        elif self.cur.kind == "KW" and self.cur.value in ("__attribute__", "__attribute"):
                            has_ptr_qual = True
                            self.advance()
                            if self.cur.kind == "OP" and self.cur.value == "(":
                                self._skip_balanced_parens()
                        elif self._is_counted_by_attr_ident(self.cur) and self.peek(1).kind == "OP" and self.peek(1).value == "(":
                            has_ptr_qual = True
                            self.advance()
                            self._skip_balanced_parens()
                        else:
                            break
                if star_count > 0 and self.cur.kind == "IDENT":
                    self.advance()  # variable name
                    has_array_dim = False
                    while self.cur.kind == "OP" and self.cur.value == "[":
                        has_array_dim = True
                        self.advance()
                        depth = 1
                        while depth > 0 and self.cur.kind != "EOF":
                            if self.cur.kind == "OP" and self.cur.value == "[":
                                depth += 1
                            elif self.cur.kind == "OP" and self.cur.value == "]":
                                depth -= 1
                            self.advance()
                    term = self.cur
                    if term.kind == "OP" and term.value in ("=", ","):
                        res = True
                    elif term.kind == "OP" and term.value == ";" and (
                        star_count >= 2
                        or has_ptr_qual
                        or has_array_dim
                        or tok.value[0].isupper()
                        or tok.value.endswith(("_t", "_s"))
                    ):
                        res = True
        self._restore(saved)
        return res

    def _is_user_addr_space_spec_pos(self, offset: int = 0) -> bool:
        """Return True iff IDENT `__user` at `offset` is a Linux sparse address-space qualifier."""
        tok = self.peek(offset)
        if tok.kind != "IDENT" or tok.value != "__user" or self.is_typedef_name("__user"):
            return False
        nxt = self.peek(offset + 1)
        if nxt.kind == "OP" and nxt.value == "*":
            if any("__user" in scope for scope in self.var_type_scopes[1:]):
                return False
            if any(gv.name == "__user" for gv in self.globals):
                return False
            return True
        if nxt.kind == "OP" and nxt.value == "(" and self.peek(offset + 2).kind == "OP" and self.peek(offset + 2).value == "*":
            return True
        if nxt.kind == "KW" and (nxt.value in _QUAL_KWS or nxt.value in _TYPE_SPEC_KWS or nxt.value in _TYPEOF_KWS):
            return True
        if nxt.kind == "IDENT" and self.is_typedef_name(nxt.value):
            return True
        return False

    def _is_user_addr_space_ptr_pos(self, offset: int = 0) -> bool:
        """Return True iff IDENT `__user` immediately after `*` qualifies the pointer level."""
        tok = self.peek(offset)
        if tok.kind != "IDENT" or tok.value != "__user" or self.is_typedef_name("__user"):
            return False
        nxt = self.peek(offset + 1)
        if nxt.kind == "OP" and nxt.value == "*":
            return True
        if nxt.kind == "OP" and nxt.value == "(" and self.peek(offset + 2).kind == "OP" and self.peek(offset + 2).value == "*":
            return True
        if nxt.kind == "KW" and nxt.value in _QUAL_KWS:
            return True
        if nxt.kind == "IDENT":
            return True
        return False

    def _is_type_name_start(self) -> bool:
        """Return True if current token can begin a C type-name (inside cast or sizeof)."""
        tok = self.cur
        if tok.kind == "KW":
            return tok.value in _QUAL_KWS or tok.value in _TYPE_SPEC_KWS or tok.value in _TYPEOF_KWS
        if tok.kind == "IDENT":
            return self.is_typedef_name(tok.value) or self._is_user_addr_space_spec_pos()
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

    def _skip_balanced_braces(self) -> None:
        self.expect("OP", "{")
        depth = 1
        while depth > 0 and self.cur.kind != "EOF":
            if self.cur.kind == "OP" and self.cur.value == "{":
                depth += 1
            elif self.cur.kind == "OP" and self.cur.value == "}":
                depth -= 1
            self.advance()

    def _skip_macro_arg_balanced(self) -> None:
        """Skip one un-preprocessed macro call argument up to top-level `,` or `)`."""
        pdepth = 0
        bdepth = 0
        sdepth = 0
        while self.cur.kind != "EOF":
            if self.cur.kind == "OP":
                v = self.cur.value
                if pdepth == 0 and bdepth == 0 and sdepth == 0 and v in (",", ")"):
                    break
                if v == "(":
                    pdepth += 1
                elif v == ")":
                    pdepth = max(0, pdepth - 1)
                elif v == "{":
                    bdepth += 1
                elif v == "}":
                    bdepth = max(0, bdepth - 1)
                elif v == "[":
                    sdepth += 1
                elif v == "]":
                    sdepth = max(0, sdepth - 1)
            self.advance()

    def _try_parse_aligned_decl_macro(self) -> Optional[Tuple[CType, str, bool, bool, bool, _Tok]]:
        """Parse 3-arg aligned decl macros: `DECLARE_ALIGNED(align, type, name)`."""
        tok = self.cur
        if (
            tok.kind != "IDENT"
            or tok.value not in _ALIGNED_DECL_MACROS
            or self.peek(1).kind != "OP"
            or self.peek(1).value != "("
        ):
            return None
        saved = self.pos
        try:
            self.advance()  # macro name
            self.expect("OP", "(")
            _align_expr = self._parse_assignment_expr()
            self.expect("OP", ",")
            inner_specs = self._parse_decl_specifiers(is_top_level=False, allow_unknown_ptr_typedef=True)
            self.expect("OP", ",")
            inner_name = self.expect("IDENT").value
            self.expect("OP", ")")
            return (
                inner_specs.base_type,
                inner_name,
                inner_specs.is_static,
                inner_specs.is_const,
                inner_specs.is_extern,
                tok,
            )
        except CLiftParseError:
            self._restore(saved)
            return None

    def _parse_decl_suffix_mods(self, base_type: CType) -> CType:
        """Apply trailing `[dim]` array suffixes after an aligned-decl macro."""
        mods: List[_DeclMod] = []
        while self.match("OP", "["):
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
            mods.append(_ArrayMod(length=arr_len))
        if not mods:
            return base_type
        ty, _, _ = _apply_declarator_mods(base_type, mods)
        return ty

    def _try_skip_top_level_macro_call(self, specs: _DeclSpecs) -> bool:
        """Consume un-preprocessed top-level macro invocations with no explicit return type.

        Handles `module_exit(fn)`, `module_param_cb(a, &b, &c, 0644);`, `kunit_test_suites(&s);`,
        `ASN1_SEQUENCE_cb(A, b) = { ... } ASN1_SEQUENCE_END_cb(...)`, `StaticAssertDecl(a == b, "m");`,
        `PyDoc_STRVAR(doc, "a" "b");`, `IMPLEMENT_PEM_rw(...)` (missing trailing `;`).
        """
        if specs.has_explicit_spec or self.cur.kind != "IDENT" or self.peek(1).kind != "OP" or self.peek(1).value != "(":
            return False
        saved = self.pos
        macro_tok = self.cur
        self.advance()  # macro ident
        self._skip_balanced_parens()
        after_paren = self.pos
        self._skip_trailing_attr_macros()
        nxt = self.cur
        # Real C/K&R function definition: `foo(int x) { ... }` or `foo(a, b) int a; { ... }`
        if nxt.kind == "OP" and nxt.value == "{":
            # Only treat as macro body if macro name is ALL_CAPS (e.g. SYSCALL_DEFINE2)
            if self._is_macro_prefix_ident(macro_tok):
                self._skip_balanced_braces()
                self.match("OP", ";")
                return True
            self._restore(saved)
            return False
        # Initialized top-level macro: `ASN1_SEQUENCE_cb(...) = { ... } ASN1_SEQUENCE_END_cb(...);`
        if nxt.kind == "OP" and nxt.value == "=":
            self.advance()
            if self.cur.kind == "OP" and self.cur.value == "{":
                self._skip_balanced_braces()
            else:
                while self.cur.kind != "EOF" and not (self.cur.kind == "OP" and self.cur.value == ";"):
                    if self.cur.kind == "OP" and self.cur.value == "(":
                        self._skip_balanced_parens()
                    elif self.cur.kind == "OP" and self.cur.value == "{":
                        self._skip_balanced_braces()
                    else:
                        self.advance()
            # Optional trailing macro such as `ASN1_SEQUENCE_END_cb(A, A)`
            if self.cur.kind == "IDENT" and self._is_macro_prefix_ident(self.cur):
                self.advance()
                if self.cur.kind == "OP" and self.cur.value == "(":
                    self._skip_balanced_parens()
            self.match("OP", ";")
            return True
        # Semicolon-terminated or EOF-terminated bare call with NO return type is never valid C11
        if nxt.kind == "OP" and nxt.value == ";":
            self.advance()
            return True
        if nxt.kind == "EOF":
            return True
        # Standalone macro without `;` followed by another top-level macro or decl on a new line
        if nxt.line > macro_tok.line and (
            macro_tok.value.startswith(("module_", "MODULE_", "EXPORT_", "DECLARE_", "DEFINE_", "IMPLEMENT_", "ASN1_", "PyDoc_", "_Py_"))
            or self._is_macro_prefix_ident(nxt)
            or nxt.value.startswith(("module_", "MODULE_", "EXPORT_", "DECLARE_", "DEFINE_"))
            or (nxt.kind == "KW" and nxt.value in (_STORAGE_KWS | _FUNC_SPEC_KWS | _TYPE_SPEC_KWS))
            or (nxt.kind == "IDENT" and self.is_typedef_name(nxt.value))
        ):
            self._restore(after_paren)
            return True
        self._restore(saved)
        return False

    def _parse_external_decl(self, *, leading_section: str = "") -> None:
        aligned = self._try_parse_aligned_decl_macro()
        if aligned is not None:
            a_base, a_name, a_static, a_const, a_extern, a_tok = aligned
            a_type = self._parse_decl_suffix_mods(a_base)
            self._skip_trailing_attr_macros()
            a_init: Optional[CExpr] = None
            if self.match("OP", "="):
                a_init = self._parse_initializer()
            self.match("OP", ";")
            self.globals.append(
                CGlobalVar(
                    name=a_name,
                    type=a_type,
                    init=a_init,
                    is_static=a_static,
                    is_extern=a_extern,
                    is_const=a_const or a_type.is_const,
                    span=self._span(a_tok),
                    link_section=leading_section,
                )
            )
            return

        start_tok = self.cur
        specs = self._parse_decl_specifiers(is_top_level=True)

        # Trailing standalone macro left us at EOF (e.g. `__END_DECLS`, `__LDBL_REDIR_DECL(fn)`).
        if self.cur.kind == "EOF":
            return

        # Standalone `struct Foo { ... };` / `enum Kind { ... };` / `union U { ... };` / `EXPORT_SYMBOL(fn);`
        if self.match("OP", ";"):
            return

        # Macro-defined per-CPU / global initializer (`DEFINE_PER_CPU(int, x) = 0;`)
        if self.match("OP", "="):
            self._parse_initializer()
            self.match("OP", ";")
            return

        # Macro-defined function body (`SYSCALL_DEFINE2(...) { ... }`)
        if self.cur.kind == "OP" and self.cur.value == "{":
            self._skip_balanced_braces()
            self.match("OP", ";")
            return

        # Macro-defined `static const DECLARE_ALIGNED(16, float, name)[N] = { ... };`
        if self.cur.kind == "IDENT" and self.cur.value in _ALIGNED_DECL_MACROS and self.peek(1).kind == "OP" and self.peek(1).value == "(":
            aligned2 = self._try_parse_aligned_decl_macro()
            if aligned2 is not None:
                a_base, a_name, a_static, a_const, a_extern, a_tok = aligned2
                a_type = self._parse_decl_suffix_mods(a_base)
                self._skip_trailing_attr_macros()
                a_init2: Optional[CExpr] = None
                if self.match("OP", "="):
                    a_init2 = self._parse_initializer()
                self.match("OP", ";")
                self.globals.append(
                    CGlobalVar(
                        name=a_name,
                        type=a_type,
                        init=a_init2,
                        is_static=specs.is_static or a_static,
                        is_extern=specs.is_extern or a_extern,
                        is_const=specs.is_const or a_const or a_type.is_const,
                        span=self._span(a_tok),
                        link_section=specs.link_section or leading_section,
                    )
                )
                return

        # Un-preprocessed top-level macro call with no explicit return type
        if self._try_skip_top_level_macro_call(specs):
            return

        # Parse first declarator (may be a function definition if followed by `{`)
        first_decl_start = self.cur
        decl_sec: List[str] = []
        decl_asm_reg: List[str] = []
        name, final_type, fn_params, is_variadic, is_kr = self._parse_declarator_ex(
            specs.base_type,
            allow_abstract=False,
            allow_kr=True,
            section_out=decl_sec,
            asm_reg_out=decl_asm_reg if specs.is_register else None,
        )
        self._skip_trailing_attr_macros(
            section_out=decl_sec,
            asm_reg_out=decl_asm_reg if specs.is_register else None,
        )
        decl_link_section = decl_sec[-1] if decl_sec else (specs.link_section or leading_section)

        # K&R old-style function parameter declarations before `{`
        if fn_params is not None and is_kr and self._is_decl_start():
            kr_types: Dict[str, CType] = {}
            while self.cur.kind != "EOF" and not (self.cur.kind == "OP" and self.cur.value == "{"):
                if not self._is_decl_start():
                    break
                for kd in self._parse_local_decl(consume_semi=True):
                    if isinstance(kd, CVarDecl) and kd.name:
                        kr_types[kd.name] = kd.type
            if kr_types:
                fn_params = tuple(
                    CParam(name=p.name, type=kr_types.get(p.name, p.type), span=p.span)
                    for p in fn_params
                )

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
            if name:
                self.var_type_scopes[0].setdefault(name, final_type)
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
            promoted_base = CType.struct(
                td_name,
                is_const=specs.base_type.is_const,
                address_space=specs.base_type.address_space,
                c_name=td_name,
            )
            if specs.base_type.is_volatile:
                promoted_base = promoted_base.with_qualifiers(is_volatile=True)
            specs.base_type = promoted_base
            specs.anon_struct_fields = None
            return CType(
                kind="struct",
                bit_width=final_type.bit_width,
                is_signed=final_type.is_signed,
                ptr_depth=final_type.ptr_depth,
                is_const=final_type.is_const,
                is_restrict=final_type.is_restrict,
                is_volatile=final_type.is_volatile,
                ptr_const=final_type.ptr_const,
                ptr_restrict=final_type.ptr_restrict,
                ptr_volatile=final_type.ptr_volatile,
                array_dims=final_type.array_dims,
                name=td_name,
                c_name=td_name,
                address_space=final_type.address_space,
                ptr_address_space=final_type.ptr_address_space,
                declarator=rename_declarator_base(final_type.declarator, name=td_name, c_name=td_name),
            )

        if (
            specs.anon_union_fields is not None
            and final_type.kind == "union"
            and final_type.name is None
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
            promoted_base = CType.union(td_name, is_const=specs.base_type.is_const, c_name=td_name)
            specs.base_type = promoted_base
            specs.anon_union_fields = None
            return CType(
                kind="union",
                bit_width=final_type.bit_width,
                is_signed=final_type.is_signed,
                ptr_depth=final_type.ptr_depth,
                is_const=final_type.is_const,
                is_restrict=final_type.is_restrict,
                is_volatile=final_type.is_volatile,
                ptr_const=final_type.ptr_const,
                ptr_restrict=final_type.ptr_restrict,
                ptr_volatile=final_type.ptr_volatile,
                array_dims=final_type.array_dims,
                name=td_name,
                c_name=td_name,
                address_space=final_type.address_space,
                ptr_address_space=final_type.ptr_address_space,
                declarator=rename_declarator_base(final_type.declarator, name=td_name, c_name=td_name),
            )

        if (
            specs.anon_enum_items is not None
            and final_type.kind == "enum"
            and final_type.name is None
        ):
            self.enums.append(
                CEnumDecl(
                    name=td_name,
                    items=specs.anon_enum_items,
                    is_typedef=True,
                    span=self._span(span_tok),
                )
            )
            promoted_base = CType.enum(td_name, is_const=specs.base_type.is_const, c_name=td_name)
            specs.base_type = promoted_base
            specs.anon_enum_items = None
            return CType(
                kind="enum",
                bit_width=final_type.bit_width,
                is_signed=final_type.is_signed,
                ptr_depth=final_type.ptr_depth,
                is_const=final_type.is_const,
                is_restrict=final_type.is_restrict,
                is_volatile=final_type.is_volatile,
                ptr_const=final_type.ptr_const,
                ptr_restrict=final_type.ptr_restrict,
                ptr_volatile=final_type.ptr_volatile,
                array_dims=final_type.array_dims,
                name=td_name,
                c_name=td_name,
                address_space=final_type.address_space,
                ptr_address_space=final_type.ptr_address_space,
                declarator=rename_declarator_base(final_type.declarator, name=td_name, c_name=td_name),
            )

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
                ptr_volatile=final_type.ptr_volatile,
                array_dims=final_type.array_dims,
                name=td_name,
                params=final_type.params,
                ret=final_type.ret,
                is_variadic=final_type.is_variadic,
                c_name=td_name,
                address_space=final_type.address_space,
                ptr_address_space=final_type.ptr_address_space,
                declarator=final_type.declarator,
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
            ptr_volatile=final_type.ptr_volatile,
            array_dims=final_type.array_dims,
            name=final_type.name,
            inline_fields=final_type.inline_fields,
            params=final_type.params,
            ret=final_type.ret,
            is_variadic=final_type.is_variadic,
            c_name=td_name,
            typeof_expr=final_type.typeof_expr,
            address_space=final_type.address_space,
            ptr_address_space=final_type.ptr_address_space,
            declarator=rename_declarator_base(final_type.declarator, c_name=td_name, keep_existing_name=True),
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
                if w in ("register", "auto", "_Thread_local", "__thread"):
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

            # Contextual Linux sparse address-space qualifier `__user` (when not a variable name)
            if (
                tok.kind == "IDENT"
                and tok.value == "__user"
                and self._is_user_addr_space_spec_pos()
            ):
                address_space = "__user"
                self.advance()
                continue

            # Typedef name ONLY if no type specifier has been seen yet!
            if tok.kind == "IDENT" and resolved_type is None and not spec_words:
                if (
                    tok.value in ("_Py_ALIGNED_DEF", "ALIGNED_DEF", "AV_ALIGNED")
                    and self.peek(1).kind == "OP"
                    and self.peek(1).value == "("
                ):
                    # 2-arg alignment + type wrapper macro: `_Py_ALIGNED_DEF(64, unsigned char) buf[];`
                    self.advance()
                    self.expect("OP", "(")
                    _al = self._parse_assignment_expr()
                    self.expect("OP", ",")
                    inner_specs = self._parse_decl_specifiers(is_top_level=False, allow_unknown_ptr_typedef=True)
                    self.expect("OP", ")")
                    resolved_type = inner_specs.base_type
                    continue
                td = self.lookup_typedef(tok.value)
                if td is not None:
                    resolved_type = td
                    self.advance()
                    continue
                nxt = self.peek(1)
                if (
                    self._is_macro_prefix_ident(tok)
                    and nxt.kind == "OP"
                    and nxt.value == "("
                ):
                    # Type-constructor macro: `STACK_OF(X509_ATTRIBUTE) *sk;`
                    saved_tc = self.pos
                    self.advance()
                    self._skip_balanced_parens()
                    after_tc = self.cur
                    if after_tc.kind == "OP" and after_tc.value == "*":
                        resolved_type = CType.struct(tok.value, c_name=tok.value)
                        continue
                    self._restore(saved_tc)
                if (
                    nxt.kind == "IDENT"
                    or (allow_unknown_scalar_cast and nxt.kind == "OP" and nxt.value == ")")
                    or (
                        (is_top_level or allow_unknown_ptr_typedef)
                        and (
                            (nxt.kind == "OP" and nxt.value == "*")
                            or (
                                nxt.kind == "OP"
                                and nxt.value == "["
                                and self.peek(2).kind == "OP"
                                and self.peek(2).value == "]"
                                and self.peek(3).kind == "OP"
                                and self.peek(3).value == ")"
                                and self.peek(4).kind == "OP"
                                and self.peek(4).value == "{"
                            )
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

        has_explicit_spec = (
            resolved_type is not None
            or bool(spec_words)
            or is_typedef
            or is_static
            or is_extern
            or is_inline
            or is_const
            or is_volatile
            or is_restrict
            or is_register
        )
        if resolved_type is None:
            resolved_type = self._resolve_builtin_specifiers(spec_words)
            if self.plain_char_unsigned and "char" in spec_words and "signed" not in spec_words:
                resolved_type = CType.prim("u8", c_name=resolved_type.c_name)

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
            has_explicit_spec=has_explicit_spec,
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
        has_float = any(
            w in words for w in ("float", "_Float16", "_Float32", "_Float32x")
        )
        has_double = any(
            w in words for w in ("double", "_Float64", "_Float64x", "_Float128")
        )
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
        if "__int64" in words or "_int64" in words:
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
                if (
                    self.cur.kind == "IDENT"
                    and self.cur.value.endswith(_STRUCT_EMBED_MACRO_SUFFIXES)
                    and not self.is_typedef_name(self.cur.value)
                ):
                    nxt_em = self.peek(1)
                    if (nxt_em.kind == "OP" and nxt_em.value == "}") or (
                        nxt_em.line > self.cur.line
                        and not (nxt_em.kind == "OP" and nxt_em.value in (";", ",", "*"))
                    ):
                        self.advance()
                        continue
                    if nxt_em.kind == "OP" and nxt_em.value == "(":
                        saved_em = self.pos
                        self.advance()
                        self._skip_balanced_parens()
                        after_em = self.cur
                        if (after_em.kind == "OP" and after_em.value == "}") or (
                            after_em.line > nxt_em.line
                            and not (after_em.kind == "OP" and after_em.value in (";", ",", "*", "("))
                        ):
                            continue
                        self._restore(saved_em)
                if self._is_macro_prefix_ident(self.cur):
                    nxt_m = self.peek(1)
                    if (nxt_m.kind == "OP" and nxt_m.value == "}") or (
                        nxt_m.line > self.cur.line
                        and not (nxt_m.kind == "OP" and nxt_m.value in (";", ",", "*"))
                    ):
                        self.advance()
                        continue
                    if nxt_m.kind == "OP" and nxt_m.value == "(":
                        saved_m = self.pos
                        self.advance()
                        self._skip_balanced_parens()
                        after_m = self.cur
                        if (after_m.kind == "OP" and after_m.value == "}") or (
                            after_m.line > nxt_m.line
                            and not (after_m.kind == "OP" and after_m.value in (";", ",", "*", "("))
                        ):
                            continue
                        self._restore(saved_m)
                field_list.extend(self._parse_struct_field_decl())
            self.expect("OP", "}")
            self._skip_struct_closing_attrs(is_typedef_ctx=is_typedef_ctx)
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
        aligned = self._try_parse_aligned_decl_macro()
        if aligned is not None:
            a_base, a_name, _, _, _, a_tok = aligned
            a_type = self._parse_decl_suffix_mods(a_base)
            self._skip_trailing_attr_macros()
            self.expect("OP", ";")
            return [CField(name=a_name, type=a_type, span=self._span(a_tok))]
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

        # C23 fixed underlying type: `enum E : unsigned char { ... }`
        if self.match("OP", ":"):
            self._skip_gnu_junk()
            self._parse_decl_specifiers(is_top_level=False)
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
                    self._set_const(it_tok.value, resolved_val)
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
        name, final_type, fn_params, is_variadic, _ = self._parse_declarator_ex(
            base_type,
            allow_abstract=allow_abstract,
            allow_kr=False,
            section_out=section_out,
            asm_reg_out=asm_reg_out,
        )
        return (name, final_type, fn_params, is_variadic)

    def _parse_declarator_ex(
        self,
        base_type: CType,
        *,
        allow_abstract: bool,
        allow_kr: bool = False,
        section_out: Optional[List[str]] = None,
        asm_reg_out: Optional[List[str]] = None,
    ) -> Tuple[str, CType, Optional[Tuple[CParam, ...]], bool, bool]:
        name, mods, is_kr = self._parse_declarator_mods(
            allow_abstract=allow_abstract,
            allow_kr=allow_kr,
            section_out=section_out,
            asm_reg_out=asm_reg_out,
        )
        final_type, fn_params, is_variadic = _apply_declarator_mods(base_type, mods)
        return (name, final_type, fn_params, is_variadic, is_kr)

    def _parse_declarator_mods(
        self,
        *,
        allow_abstract: bool,
        allow_kr: bool = False,
        section_out: Optional[List[str]] = None,
        asm_reg_out: Optional[List[str]] = None,
    ) -> Tuple[str, List[_DeclMod], bool]:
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
                elif (
                    self.cur.kind == "IDENT"
                    and self.cur.value == "__user"
                    and self._is_user_addr_space_ptr_pos()
                ):
                    p_address_space = "__user"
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
        inner_kr = False

        if self.cur.kind == "OP" and self.cur.value == "(":
            # Distinguish grouped nested declarator `(*fn)` / `(*arr[4])` from abstract fn param list `(int, void *)`
            if self._is_grouped_declarator_paren(allow_abstract=allow_abstract):
                self.advance()  # '('
                self._skip_declarator_convention_macros(before_ident=not allow_abstract)
                inner_name, inner_mods, inner_kr = self._parse_declarator_mods(
                    allow_abstract=allow_abstract, allow_kr=allow_kr, section_out=section_out
                )
                self.expect("OP", ")")
        elif self.cur.kind == "IDENT":
            tok_id = self.advance()
            inner_name = tok_id.value
            if (
                self._is_macro_prefix_ident(tok_id)
                and self.cur.kind == "OP"
                and self.cur.value == "("
            ):
                # Macro-constructed declarator name: `const CodedBitstreamType CBS_FUNC(type_apv) = { ... };`
                # Restrict strictly to `=` / `[` so ALL_CAPS prototypes (`int FOO(int x);`) and
                # typedefs (`typedef int MY_FN(int);`) keep their parameter lists intact.
                saved_mn = self.pos
                self._skip_balanced_parens()
                if self.cur.kind == "OP" and self.cur.value in ("=", "["):
                    pass
                else:
                    self._restore(saved_mn)
        elif not allow_abstract:
            tok = self.cur
            raise CLiftParseError(
                f"Expected declarator identifier, got {tok.kind}({tok.value!r})",
                line=tok.line,
                col=tok.col,
                filename=self.filename,
            )

        # 3. Postfix suffixes: `[len?]`, `__flexarr`, and `(params)`
        suffix_mods: List[_DeclMod] = []
        is_kr = inner_kr
        while True:
            if self.cur.kind == "IDENT" and self.cur.value == "__flexarr" and not self.is_typedef_name("__flexarr"):
                self.advance()
                suffix_mods.append(_ArrayMod(length=None))
                continue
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
                params, is_var, fn_kr = self._parse_param_list_ex(allow_kr=allow_kr and not suffix_mods)
                if fn_kr:
                    is_kr = True
                suffix_mods.append(_FuncMod(params=params, is_variadic=is_var))
            else:
                break

        # Combine base-to-identifier: ptr_mods, then reversed suffix_mods (so `[2][3]` wraps
        # `[3]` inside `[2]`, matching C11 inside-out array semantics), then inner_mods.
        combined: List[_DeclMod] = []
        combined.extend(ptr_mods)
        combined.extend(reversed(suffix_mods))
        combined.extend(inner_mods)
        return (inner_name, combined, is_kr)

    def _is_grouped_declarator_paren(self, *, allow_abstract: bool) -> bool:
        """Check whether `(` opens a grouped declarator like `(*fp)` or `(__cdecl *fp)` rather than a parameter list."""
        saved = self.pos
        self.advance()  # '('
        self._skip_gnu_junk()
        nxt = self.cur
        self._restore(saved)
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
        params, is_var, _ = self._parse_param_list_ex(allow_kr=False)
        return (params, is_var)

    def _try_parse_kr_param_list(self) -> Optional[Tuple[CParam, ...]]:
        """Detect K&R identifier-only parameter list `(a, b)` when followed by decls or `{`."""
        saved = self.pos
        self.advance()  # '('
        names: List[_Tok] = []
        ok = True
        while True:
            tok = self.cur
            if tok.kind != "IDENT" or self.is_typedef_name(tok.value):
                ok = False
                break
            names.append(self.advance())
            if self.match("OP", ","):
                continue
            break
        if not ok or not names or not self.match("OP", ")"):
            self._restore(saved)
            return None
        after_rparen = self.pos
        self._skip_trailing_attr_macros()
        is_kr_def = (self.cur.kind == "OP" and self.cur.value == "{") or self._is_decl_start()
        if not is_kr_def and self.cur.kind == "OP" and self.cur.value == ")":
            # K&R function returning a function pointer: `int (*kr(a))(int) int a; { ... }`
            while self.cur.kind == "OP" and self.cur.value == ")":
                self.advance()
                while self.cur.kind == "OP" and self.cur.value == "(":
                    self._skip_balanced_parens()
                self._skip_trailing_attr_macros()
            is_kr_def = (self.cur.kind == "OP" and self.cur.value == "{") or self._is_decl_start()
        if not is_kr_def:
            self._restore(saved)
            return None
        self._restore(after_rparen)
        i32_ty = CType.prim("i32", c_name="int")
        return tuple(CParam(name=t.value, type=i32_ty, span=self._span(t)) for t in names)

    def _parse_param_list_ex(self, *, allow_kr: bool = False) -> Tuple[Tuple[CParam, ...], bool, bool]:
        if allow_kr and self.cur.kind == "OP" and self.cur.value == "(":
            kr_params = self._try_parse_kr_param_list()
            if kr_params is not None:
                return (kr_params, False, True)
        self.expect("OP", "(")
        params: List[CParam] = []
        is_variadic = False

        if self.match("OP", ")"):
            return ((), False, False)

        # Single `(void)` means 0 parameters in C11
        if (
            self.cur.kind == "KW"
            and self.cur.value == "void"
            and self.peek(1).kind == "OP"
            and self.peek(1).value == ")"
        ):
            self.advance()
            self.advance()
            return ((), False, False)

        # COM `THIS` / `THIS_` parameter prefix macros
        if self.cur.kind == "IDENT" and self.cur.value in ("THIS", "THIS_") and not self.is_typedef_name(self.cur.value):
            this_tok = self.advance()
            this_ty = CType.prim("void", ptr_depth=1, c_name="void *")
            params.append(CParam(name=this_tok.value, type=this_ty, span=self._span(this_tok)))
            if this_tok.value == "THIS":
                if self.match("OP", ")"):
                    return (tuple(params), False, False)
                self.match("OP", ",")
            elif self.match("OP", ")"):
                return (tuple(params), False, False)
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
        return (tuple(params), is_variadic, False)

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
            # Type-constructor macro cast BEFORE `_skip_decl_macro_prefixes` strips it:
            # `(STACK_OF(X509_ATTRIBUTE) *)expr`
            if (
                self._is_macro_prefix_ident(self.cur)
                and self.peek(1).kind == "OP"
                and self.peek(1).value == "("
            ):
                probe_tc = self.pos
                tc_name = self.advance().value
                self._skip_balanced_parens()
                if self.cur.kind == "OP" and self.cur.value == "*":
                    ptr_depth = 0
                    while self.match("OP", "*"):
                        ptr_depth += 1
                        while self.cur.kind == "KW" and self.cur.value in _QUAL_KWS:
                            self.advance()
                    if self.match("OP", ")"):
                        return CType.struct(tc_name, ptr_depth=ptr_depth, c_name=tc_name)
                self._restore(probe_tc)
            self._skip_decl_macro_prefixes(has_type=False)
            self._skip_gnu_junk()
            after_open = self.pos
            # Skip leading qualifiers to detect qualified unknown ptr casts like `(volatile LONG64 *)&a->v`
            while (self.cur.kind == "KW" and self.cur.value in _QUAL_KWS) or self._is_user_addr_space_spec_pos():
                self.advance()
                self._skip_gnu_junk()
            is_unknown_ptr_cast = (
                self.cur.kind == "IDENT"
                and not self.is_typedef_name(self.cur.value)
                and not self._is_known_value_ident(self.cur.value)
                and (
                    (
                        self.peek(1).kind == "OP"
                        and self.peek(1).value == "*"
                        and (
                            (self.peek(2).kind == "OP" and self.peek(2).value in (")", "*", "["))
                            or (
                                self.peek(2).kind == "OP"
                                and self.peek(2).value == "("
                                and self.peek(3).kind == "OP"
                                and self.peek(3).value == "*"
                            )
                            or (self.peek(2).kind == "KW" and self.peek(2).value in _QUAL_KWS)
                            or self._is_user_addr_space_ptr_pos(2)
                        )
                    )
                    or (
                        self.peek(1).kind == "KW"
                        and self.peek(1).value in _QUAL_KWS
                        and self.peek(2).kind == "OP"
                        and self.peek(2).value == "*"
                    )
                    or (
                        self._is_user_addr_space_spec_pos(1)
                        and self.peek(2).kind == "OP"
                        and self.peek(2).value == "*"
                    )
                    or (
                        self.peek(1).kind == "OP"
                        and self.peek(1).value == "["
                        and self.peek(2).kind == "OP"
                        and self.peek(2).value == "]"
                        and self.peek(3).kind == "OP"
                        and self.peek(3).value == ")"
                        and self.peek(4).kind == "OP"
                        and self.peek(4).value == "{"
                    )
                )
            )
            # Also support qualified unknown scalar casts like `(const sds) key`
            after_quals = self.pos
            is_unknown_scalar_cast = False
            if (
                allow_unknown_scalar_cast
                and self.cur.kind == "IDENT"
                and not self.is_typedef_name(self.cur.value)
                and not self._is_known_value_ident(self.cur.value)
                and self.peek(1).kind == "OP"
                and self.peek(1).value == ")"
                and after_quals != after_open
            ):
                t2 = self.peek(2)
                if (
                    t2.kind in ("IDENT", "INT", "FLOAT", "CHAR", "STR")
                    or (t2.kind == "OP" and t2.value in ("!", "~", "{", "("))
                    or (t2.kind == "KW" and t2.value in ("sizeof", "_Alignof"))
                ):
                    is_unknown_scalar_cast = True
            self._restore(after_open)
            if (
                not is_unknown_scalar_cast
                and allow_unknown_scalar_cast
                and self.cur.kind == "IDENT"
                and not self.is_typedef_name(self.cur.value)
                and not self._is_known_value_ident(self.cur.value)
                and self.peek(1).kind == "OP"
                and self.peek(1).value == ")"
            ):
                t2 = self.peek(2)
                if (
                    t2.kind in ("IDENT", "INT", "FLOAT", "CHAR", "STR")
                    or (t2.kind == "OP" and t2.value in ("!", "~", "{"))
                    or (t2.kind == "KW" and t2.value in ("sizeof", "_Alignof"))
                ):
                    is_unknown_scalar_cast = True
                elif t2.kind == "OP" and t2.value == "(":
                    # Chained cast `(UnknownType)(Type2)expr` (e.g. `(__u64)(uintptr_t)buf`)
                    probe = self.pos
                    self.advance()  # ident
                    self.advance()  # ')'
                    inner_ty = self._try_parse_paren_type_name(allow_unknown_scalar_cast=True)
                    if inner_ty is not None:
                        after_inner = self.cur
                        if not (
                            (after_inner.kind == "OP" and after_inner.value in (";", ",", ")", "]", "}"))
                            or after_inner.kind == "EOF"
                        ):
                            is_unknown_scalar_cast = True
                    self._restore(probe)
            if not self._is_type_name_start() and not is_unknown_ptr_cast and not is_unknown_scalar_cast:
                # C23 compound-literal storage class specifiers: `(static const int[]){1, 2, 3}`
                if self.cur.kind == "KW" and self.cur.value in ("static", "constexpr", "thread_local", "register"):
                    pass
                else:
                    self._restore(saved)
                    return None
            specs = self._parse_decl_specifiers(
                is_top_level=False,
                allow_unknown_ptr_typedef=is_unknown_ptr_cast,
                allow_unknown_scalar_cast=is_unknown_scalar_cast,
            )
            name, ty, fn_params, fn_var = self._parse_declarator(specs.base_type, allow_abstract=True)
            if name != "":
                self._restore(saved)
                return None
            if fn_params is not None:
                ty = CType.fn_ptr(
                    ret=ty,
                    params=tuple(p.type for p in fn_params),
                    is_variadic=fn_var,
                    ptr_depth=0,
                )
            if not self.match("OP", ")"):
                self._restore(saved)
                return None
            return ty
        except CLiftParseError:
            self._restore(saved)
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
            if self.cur.kind == "IDENT" and self.cur.value == "__label__":
                self.advance()
                while self.cur.kind != "EOF" and not self.match("OP", ";"):
                    self.advance()
                continue
            if (
                self.cur.kind == "IDENT"
                and self.cur.value in _STMT_STANDALONE_MACROS
                and not (self.peek(1).kind == "OP" and self.peek(1).value == "(")
            ):
                self.advance()
                self.match("OP", ";")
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
            self._restore(saved)
            return None

    def _parse_local_decl(self, *, consume_semi: bool = True) -> List[CStmt]:
        aligned = self._try_parse_aligned_decl_macro()
        if aligned is not None:
            a_base, a_name, a_static, a_const, _, a_tok = aligned
            a_type = self._parse_decl_suffix_mods(a_base)
            self._skip_trailing_attr_macros()
            a_init: Optional[CExpr] = None
            if self.match("OP", "="):
                a_init = self._parse_initializer()
            if consume_semi:
                self.expect("OP", ";")
            self.register_local_var(a_name, a_type)
            return [
                CVarDecl(
                    name=a_name,
                    type=a_type,
                    init=a_init,
                    is_static=a_static,
                    is_const=a_const or a_type.is_const,
                    span=self._span(a_tok),
                )
            ]
        start_tok = self.cur
        specs = self._parse_decl_specifiers(is_top_level=False, allow_unknown_ptr_typedef=True)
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
                decl_type = ftype
                if fn_params is not None:
                    decl_type = CType.fn_ptr(
                        ret=ftype,
                        params=tuple(p.type for p in fn_params),
                        is_variadic=fn_var,
                        ptr_depth=0,
                        c_name=name,
                    )
                self.register_local_var(name, decl_type)
                decls.append(
                    CVarDecl(
                        name=name,
                        type=decl_type,
                        init=init_expr,
                        is_static=specs.is_static,
                        is_const=specs.is_const or decl_type.is_const,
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
        operands = None
        if self.cur.kind == "OP" and self.cur.value == "(":
            self.advance()
            operands = self._asm_operands()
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
            raw_body=" ".join(raw_parts),
            outputs=None if operands is None else operands[0],
            inputs=() if operands is None else operands[1],
            clobbers=() if operands is None else operands[2],
            span=self._span(start),
        )

    def _asm_operands(self):
        """Look ahead over `tpl : outputs : inputs : clobbers )` without consuming it.

        Returns None for anything else (a goto label list, unknown syntax).
        """
        saved = self.pos, self.cur
        sections: List[list] = [[], [], []]
        try:
            while self.cur.kind == "STR":
                self.advance()
            index = -1
            while True:
                if self.match("OP", ":"):
                    index += 1
                elif self.match("OP", "::"):
                    index += 2
                elif self.match("OP", ")"):
                    return tuple(tuple(s) for s in sections)
                elif index < 0 or index > 2:
                    return None
                elif index == 2:
                    sections[2].append(str(self.expect("STR").value))
                    self.match("OP", ",")
                else:
                    name = None
                    if self.match("OP", "["):
                        name = str(self.advance().value)
                        self.expect("OP", "]")
                    parts = [str(self.expect("STR").value)]
                    while self.cur.kind == "STR":
                        parts.append(str(self.advance().value))
                    self.expect("OP", "(")
                    sections[index].append((name, "".join(parts), self._parse_expr()))
                    self.expect("OP", ")")
                    self.match("OP", ",")
        except CLiftParseError:
            return None
        finally:
            self.pos, self.cur = saved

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
                if self.match("OP", "..."):
                    hi_val = self._parse_conditional_expr()
                    c_val = CBinOp(op="...", left=c_val, right=hi_val, span=self._span(c_tok))
                self.expect("OP", ":")
                # Reserve slot before recursing so stacked `case 1: case 2:` keeps source order.
                nested_slot: Optional[Tuple[List[CCase], int]] = None
                if self._nested_cases_stack:
                    cur_frame = self._nested_cases_stack[-1]
                    nested_slot = (cur_frame, len(cur_frame))
                    cur_frame.append(CCase(value=c_val, stmts=(), is_default=False, falls_through=True, span=self._span(c_tok)))
                if self.cur.kind == "OP" and self.cur.value == "}":
                    inner_stmts_c: Tuple[CStmt, ...] = ()
                elif self._is_decl_start():
                    inner_stmts_c = tuple(self._parse_local_decl())
                else:
                    inner_c = self._parse_stmt()
                    inner_stmts_c = () if isinstance(inner_c, CEmptyStmt) else (inner_c,)
                case_node = CCase(
                    value=c_val,
                    stmts=inner_stmts_c,
                    is_default=False,
                    falls_through=not _stmts_terminate(inner_stmts_c),
                    span=self._span(c_tok),
                )
                if nested_slot is not None:
                    nested_slot[0][nested_slot[1]] = case_node
                return case_node
            if tok.value == "default":
                d_tok = self.advance()
                self.expect("OP", ":")
                nested_d_slot: Optional[Tuple[List[CCase], int]] = None
                if self._nested_cases_stack:
                    cur_d_frame = self._nested_cases_stack[-1]
                    nested_d_slot = (cur_d_frame, len(cur_d_frame))
                    cur_d_frame.append(CCase(value=None, stmts=(), is_default=True, falls_through=True, span=self._span(d_tok)))
                if self.cur.kind == "OP" and self.cur.value == "}":
                    inner_stmts_d: Tuple[CStmt, ...] = ()
                elif self._is_decl_start():
                    inner_stmts_d = tuple(self._parse_local_decl())
                else:
                    inner_d = self._parse_stmt()
                    inner_stmts_d = () if isinstance(inner_d, CEmptyStmt) else (inner_d,)
                def_node = CCase(
                    value=None,
                    stmts=inner_stmts_d,
                    is_default=True,
                    falls_through=not _stmts_terminate(inner_stmts_d),
                    span=self._span(d_tok),
                )
                if nested_d_slot is not None:
                    nested_d_slot[0][nested_d_slot[1]] = def_node
                return def_node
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
                callee.name.isupper()
                or (self.cur.kind == "OP" and self.cur.value == "{")
                or (
                    (
                        "for_each" in callee.name
                        or "foreach" in callee.name
                        or callee.name.startswith((
                            "run_with_period",
                            "list_for_each",
                            "hlist_for_each",
                            "xa_for_each",
                            "rb_for_each",
                            "scoped_guard",
                            "scoped_cond_guard",
                        ))
                    )
                    and (
                        (self.cur.kind == "KW" and self.cur.value in ("if", "for", "while", "do", "switch", "return", "goto", "break", "continue"))
                        or self.cur.kind == "IDENT"
                        or (self.cur.kind == "OP" and self.cur.value in ("{", "*", "("))
                    )
                )
            ):
                return CExprStmt(expr=expr, span=self._span(tok))
        if isinstance(expr, CIdent) and self.cur.kind == "OP" and self.cur.value == "{":
            # Bare statement-header macro block: `mi_atomic_do_once { ... }`
            blk = self._parse_block()
            return CBlock(stmts=(CExprStmt(expr=expr, span=self._span(tok)), blk), span=self._span(tok))
        self.expect("OP", ";")
        return CExprStmt(expr=expr, span=self._span(tok))

    def _parse_if(self) -> CIf:
        start = self.expect("KW", "if")
        if self.cur.kind == "IDENT" and self.peek(1).kind == "OP" and self.peek(1).value == "(":
            # Support `if mi_unlikely(cond)` / `if likely(cond)` macro wrappers without outer parens
            cond = self._parse_postfix()
        else:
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
        self._nested_cases_stack.append([])
        try:
            if not (self.cur.kind == "OP" and self.cur.value == "{"):
                # Braceless switch statement: `switch (x) default: return 1;` / `switch (x) case 1: return 1;`
                self.push_scope()
                raw_cases_b: List[Tuple[Optional[CExpr], bool, List[CStmt], _Tok]] = []
                preamble_b: List[CStmt] = []
                if self.cur.kind == "KW" and self.cur.value == "case":
                    c_tok = self.advance()
                    val = self._parse_conditional_expr()
                    self.expect("OP", ":")
                    arm_stmt = self._parse_stmt()
                    raw_cases_b.append((val, False, [arm_stmt], c_tok))
                elif self.cur.kind == "KW" and self.cur.value == "default":
                    d_tok = self.advance()
                    self.expect("OP", ":")
                    arm_stmt = self._parse_stmt()
                    raw_cases_b.append((None, True, [arm_stmt], d_tok))
                else:
                    preamble_b.append(self._parse_stmt())
                self.pop_scope()
                nested_b = tuple(self._nested_cases_stack[-1])
                cases_b = tuple(
                    CCase(value=v, stmts=tuple(st), is_default=is_def, falls_through=False, span=self._span(ct))
                    for v, is_def, st, ct in raw_cases_b
                )
                body_b = CBlock(stmts=tuple(preamble_b), span=self._span(start)) if preamble_b else None
                return CSwitch(expr=expr, cases=cases_b, body=body_b, nested_cases=nested_b, span=self._span(start))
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
                        lo_ev = _eval_const_int_expr(val, self.const_env, self._lookup_var_type)
                        hi_ev = _eval_const_int_expr(hi_val, self.const_env, self._lookup_var_type)
                        lo_i = lo_ev[0] if lo_ev is not None else None
                        hi_i = hi_ev[0] if hi_ev is not None else None
                        if lo_i is not None and hi_i is not None and 0 <= (hi_i - lo_i) <= 255:
                            for kv in range(lo_i, hi_i + 1):
                                raw_cases.append((CIntLit(value=kv, span=self._span(c_tok)), False, [], c_tok))
                        else:
                            raw_cases.append((CBinOp(op="...", left=val, right=hi_val, span=self._span(c_tok)), False, [], c_tok))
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
            nested = tuple(self._nested_cases_stack[-1])
        finally:
            self._nested_cases_stack.pop()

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
        return CSwitch(expr=expr, cases=tuple(cases), body=body_blk, nested_cases=nested, span=self._span(start, close_tok))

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
            gnu_colon_desig = False
            if self.cur.kind == "IDENT" and self.peek(1).kind == "OP" and self.peek(1).value == ":":
                fld = self.advance()
                self.advance()  # ':'
                desig_parts.append("." + fld.value)
                gnu_colon_desig = True
            else:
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
                if not gnu_colon_desig:
                    if desig_parts[-1].endswith("]") and not (self.cur.kind == "OP" and self.cur.value == "="):
                        pass  # GNU old-style array designator: `{ [2] 5 }`
                    else:
                        self.expect("OP", "=")
                has_any_desig = True
                designators.append("".join(desig_parts))
            else:
                designators.append(None)
            range_designators.append(item_range)

            entry_tok = self.cur
            items.append(self._parse_initializer())
            if not self.match("OP", ","):
                # Un-preprocessed macro entries in initializer lists without commas:
                # e.g. CPython `_BISECT_BISECT_RIGHT_METHODDEF` or git `FOREACH_FSCK_MSG_ID(MSG_ID)`.
                if (
                    entry_tok.kind == "IDENT"
                    and (
                        self._is_macro_prefix_ident(entry_tok)
                        or entry_tok.value.endswith(("_HEAD_INIT", "_METHODDEF", "_ENTRY", "_DEFS"))
                    )
                    and (
                        self.cur.kind == "IDENT"
                        or self.cur.kind == "STR"
                        or (self.cur.kind == "OP" and self.cur.value == "{")
                    )
                ):
                    continue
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
        cond = self._parse_binop(1)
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

    def _parse_binop(self, min_prec: int = 1) -> CExpr:
        """Table-driven precedence climbing for all C11 binary operators."""
        start = self.cur
        lhs = self._parse_cast()
        prec_table = _BINOP_PREC
        while self.cur.kind == "OP":
            prec = prec_table.get(self.cur.value)
            if prec is None or prec < min_prec:
                break
            op = self.advance().value
            rhs = self._parse_binop(prec + 1)
            lhs = CBinOp(op=op, left=lhs, right=rhs, span=self._span(start))
        return lhs

    def _parse_cast(self) -> CExpr:
        self._skip_gnu_junk(in_decl=False)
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
        self._skip_gnu_junk(in_decl=False)
        start = self.cur

        if (self.cur.kind == "KW" and self.cur.value in ("sizeof", "_Alignof", "__alignof__", "__alignof")) or (
            self.cur.kind == "IDENT"
            and self.cur.value == "alignof"
            and self.peek(1).kind == "OP"
            and self.peek(1).value == "("
            and not self._is_known_value_ident("alignof")
        ):
            op_tok = self.advance()
            node_cls = CSizeof if op_tok.value == "sizeof" else CAlignof
            if self.cur.kind == "OP" and self.cur.value == "(":
                ty = self._try_parse_paren_type_name()
                if ty is not None:
                    if self.cur.kind == "OP" and self.cur.value == "{":
                        # Compound literal operand without extra parens: `sizeof(struct S){1}.a`
                        lit = self._parse_init_list(target_type=ty)
                        expr = self._parse_postfix_tail(lit, start)
                        return node_cls(target_type=None, expr=expr, span=self._span(start))
                    return node_cls(target_type=ty, expr=None, span=self._span(start))
                # `sizeof(expr)` / `_Alignof(expr)` (including ISO C `sizeof(arr)[0]`)
                self.expect("OP", "(")
                inner_expr = self._parse_expr()
                self.expect("OP", ")")
                inner_expr = self._parse_postfix_tail(inner_expr, start)
                return node_cls(target_type=None, expr=inner_expr, span=self._span(start))
            operand = self._parse_unary()
            return node_cls(target_type=None, expr=operand, span=self._span(start))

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
                is_macro_call = isinstance(expr, CIdent) and (
                    expr.name.isupper()
                    or expr.name in (
                        "check_int",
                        "check_str",
                        "check_uint",
                        "DECLARE_BITMAP",
                        "scoped_cond_guard",
                        "scoped_guard",
                        "class_cond_guard",
                    )
                )
                if not (self.cur.kind == "OP" and self.cur.value == ")"):
                    while True:
                        arg_tok = self.cur
                        saved_arg = self.pos
                        if arg_tok.kind == "OP" and arg_tok.value in (",", ")") and (is_macro_call or arg_tok.value == ","):
                            # Empty macro argument: `CS_ENTRY(..., , ,)`, `hpel_funcs(avg_no_rnd,, 16)`
                            args.append(CIdent(name="__empty_arg", span=self._span(arg_tok)))
                            if not self.match("OP", ","):
                                break
                            continue
                        if (
                            arg_tok.kind == "OP"
                            and arg_tok.value in ("==", "!=", "<", "<=", ">", ">=", "&&", "||", "+", "-", "*", "/", "%", "&", "|", "^")
                            and self.peek(1).kind == "OP"
                            and self.peek(1).value in (",", ")")
                        ):
                            # Bare operator token passed to assertion/comparison macro:
                            # `g_assert_cmpuint(a, !=, 0)`, `timercmp(&a, &b, <)`
                            op_tok = self.advance()
                            args.append(CIdent(name=op_tok.value, span=self._span(op_tok)))
                            if not self.match("OP", ","):
                                break
                            continue
                        if arg_tok.kind == "OP" and arg_tok.value == "{":
                            try:
                                args.append(self._parse_init_list())
                            except CLiftParseError:
                                self._restore(saved_arg)
                                self.advance()
                                depth = 1
                                while depth > 0 and self.cur.kind != "EOF":
                                    if self.cur.kind == "OP" and self.cur.value == "{":
                                        depth += 1
                                    elif self.cur.kind == "OP" and self.cur.value == "}":
                                        depth -= 1
                                    self.advance()
                                args.append(CIdent(name="__macro_block_arg", span=self._span(arg_tok)))
                        elif (
                            arg_tok.kind == "OP"
                            and arg_tok.value == "."
                            and self.peek(1).kind == "IDENT"
                        ):
                            # Bare designated initializer in macro call arg, e.g.:
                            # `VKD3D_CONFIG_FLAG_INIT_STATIC(.DEBUG_UTILS = 1, .FAULT = 1)`
                            desigs: List[str] = []
                            while self.cur.kind == "OP" and self.cur.value in (".", "["):
                                if self.match("OP", "."):
                                    desigs.append("." + self.expect("IDENT").value)
                                elif self.match("OP", "["):
                                    idx_e = self._parse_expr()
                                    self.expect("OP", "]")
                                    desigs.append(f"[{getattr(idx_e, 'value', 0)}]")
                            self.expect("OP", "=")
                            val_e = self._parse_initializer()
                            args.append(
                                CInitList(
                                    items=(val_e,),
                                    designators=("".join(desigs),),
                                    span=self._span(arg_tok),
                                )
                            )
                        else:
                            try:
                                parsed_arg = self._parse_assignment_expr()
                                if is_macro_call and not (self.cur.kind == "OP" and self.cur.value in (",", ")")):
                                    raise CLiftParseError("Unconsumed tokens in macro arg", line=self.cur.line, col=self.cur.col, filename=self.filename)
                                args.append(parsed_arg)
                            except CLiftParseError:
                                self._restore(saved_arg)
                                if self._is_type_name_start():
                                    ty = self._parse_abstract_type_name()
                                    if self.cur.kind == "OP" and self.cur.value in (",", ")"):
                                        args.append(CIdent(name=ty.c_name or ty.kind, span=self._span(arg_tok)))
                                    elif is_macro_call:
                                        self._restore(saved_arg)
                                        self._skip_macro_arg_balanced()
                                        args.append(CIdent(name="__macro_arg", span=self._span(arg_tok)))
                                    else:
                                        self._restore(saved_arg)
                                        raise
                                elif (
                                    arg_tok.kind == "IDENT"
                                    and self.peek(1).kind == "OP"
                                    and self.peek(1).value == "*"
                                ):
                                    # Pointer-type arg with unknown typedef: `PyMem_New(ffi_type *, n)`
                                    tname = self.advance().value
                                    while self.match("OP", "*"):
                                        while self.cur.kind == "KW" and self.cur.value in _QUAL_KWS:
                                            self.advance()
                                    if self.cur.kind == "OP" and self.cur.value in (",", ")"):
                                        args.append(CIdent(name=tname, span=self._span(arg_tok)))
                                    elif is_macro_call:
                                        self._restore(saved_arg)
                                        self._skip_macro_arg_balanced()
                                        args.append(CIdent(name="__macro_arg", span=self._span(arg_tok)))
                                    else:
                                        self._restore(saved_arg)
                                        raise
                                elif is_macro_call:
                                    self._skip_macro_arg_balanced()
                                    args.append(CIdent(name="__macro_arg", span=self._span(arg_tok)))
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
            ctrl_ty = self._infer_expr_type(ctrl_expr)
            ctrl_conv = _c11_lvalue_convert(ctrl_ty) if ctrl_ty is not None else None
            default_expr: Optional[CExpr] = None
            first_expr: Optional[CExpr] = None
            matched_expr: Optional[CExpr] = None
            while self.match("OP", ","):
                self._skip_gnu_junk()
                if self.cur.kind == "KW" and self.cur.value == "default":
                    self.advance()
                    self.expect("OP", ":")
                    default_expr = self._parse_assignment_expr()
                else:
                    # Parse C11 association type-name up to `:`
                    arm_ty = self._parse_abstract_type_name()
                    self.expect("OP", ":")
                    arm_expr = self._parse_assignment_expr()
                    if first_expr is None:
                        first_expr = arm_expr
                    if matched_expr is None and ctrl_conv is not None and _c11_types_compatible(ctrl_conv, arm_ty):
                        matched_expr = arm_expr
            self.expect("OP", ")")
            if matched_expr is not None:
                return matched_expr
            return default_expr if default_expr is not None else (first_expr if first_expr is not None else ctrl_expr)
        if tok.kind == "IDENT":
            # Support `<inttypes.h>` format macros, `#define` string macros, and UPPER_CASE string
            # macros adjacent to strings (e.g. `PRId64 "\n"`, `PRItime`, `"lib" SONAME_CORE EXT_SO`)
            if (
                tok.value in self.str_macros
                or (
                    (
                        _is_inttypes_fmt_macro(tok.value)
                        or self._is_macro_prefix_ident(tok)
                        or tok.value.endswith(("_n", "_str", "_fmt"))
                    )
                    and self.peek(1).kind == "STR"
                )
            ):
                return self._parse_string_lit()
            if (
                (self._is_macro_prefix_ident(tok) or tok.value.lower().endswith(("stringify", "string")) or tok.value == "STR")
                and self.peek(1).kind == "OP"
                and self.peek(1).value == "("
            ):
                probe_s = self.pos
                self.advance()
                self._skip_balanced_parens()
                if self.cur.kind == "STR":
                    self._restore(probe_s)
                    return self._parse_string_lit()
                self._restore(probe_s)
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
                        elif isinstance(idx_expr, CIdent):
                            fld_parts.append(f"[{idx_expr.name}]")
                        else:
                            fld_parts.append("[?]")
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
            elif self.cur.kind == "IDENT" and _is_inttypes_fmt_macro(self.cur.value):
                t = self.advance()
                fmt_val = _INTTYPES_FMT_MACROS.get(t.value, t.value)
                parts.append(fmt_val)
                raw_parts.append(fmt_val)
            elif self.cur.kind == "IDENT" and self.cur.value in self.str_macros:
                t = self.advance()
                parts.append(self.str_macros[t.value])
                raw_parts.append(t.value)
                seen_str = True
            elif (
                self.cur.kind == "IDENT"
                and self.peek(1).kind == "OP"
                and self.peek(1).value == "("
                and (
                    self._is_macro_prefix_ident(self.cur)
                    or self.cur.value.lower().endswith(("stringify", "string"))
                    or self.cur.value == "STR"
                )
            ):
                probe_sm = self.pos
                sm_tok = self.advance()
                self._skip_balanced_parens()
                if seen_str or self.cur.kind == "STR":
                    parts.append(sm_tok.value)
                    raw_parts.append(sm_tok.value)
                    seen_str = True
                else:
                    self._restore(probe_sm)
                    break
            elif (
                self.cur.kind == "IDENT"
                and (
                    self._is_macro_prefix_ident(self.cur)
                    or _is_inttypes_fmt_macro(self.cur.value)
                    or (seen_str and self.cur.value.endswith(("_n", "_str", "_fmt")))
                )
                and (
                    self.peek(1).kind == "STR"
                    or (
                        self.peek(1).kind == "IDENT"
                        and (
                            self.peek(1).value in self.str_macros
                            or self._is_macro_prefix_ident(self.peek(1))
                            or _is_inttypes_fmt_macro(self.peek(1).value)
                        )
                    )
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


    def _lookup_field_type(self, agg_ty: CType, field_name: str) -> Optional[CType]:
        fields: Optional[Tuple[CField, ...]] = agg_ty.inline_fields if agg_ty.inline_fields else None
        if not fields and agg_ty.name:
            if agg_ty.kind == "struct":
                for st in reversed(self.structs):
                    if st.name == agg_ty.name and not st.is_forward:
                        fields = st.fields
                        break
            elif agg_ty.kind == "union":
                for un in reversed(self.unions):
                    if un.name == agg_ty.name and not un.is_forward:
                        fields = un.fields
                        break
        if not fields:
            return None
        for f in fields:
            if f.name == field_name:
                return f.type
            if f.is_anonymous and f.type.kind in ("struct", "union"):
                sub = self._lookup_field_type(f.type, field_name)
                if sub is not None:
                    return sub
        return None

    def _infer_expr_type(self, expr: CExpr) -> Optional[CType]:
        """Infer the C11 static type of an expression for `_Generic` association matching."""
        if isinstance(expr, CIntLit):
            return _c11_int_lit_type(expr)
        if isinstance(expr, CFloatLit):
            return CType.prim("f32", c_name="float") if expr.is_f32 else CType.prim("f64", c_name="double")
        if isinstance(expr, CCharLit):
            return CType.prim("i32", c_name="int")
        if isinstance(expr, CStrLit):
            return CType.prim("i8", c_name="char").with_array(len(expr.value) + 1)
        if isinstance(expr, CIdent):
            name = expr.name
            for scope in reversed(self.var_type_scopes[1:]):
                if name in scope:
                    return scope[name]
            if name in self.const_env:
                return CType.prim("i32", c_name="int")
            for gv in reversed(self.globals):
                if gv.name == name:
                    return gv.type
            for fn in reversed(self.functions):
                if fn.name == name:
                    return CType.fn_ptr(
                        ret=fn.ret_type,
                        params=tuple(p.type for p in fn.params),
                        is_variadic=fn.is_variadic,
                        ptr_depth=1,
                    )
            return self.var_type_scopes[0].get(name)
        if isinstance(expr, CCast):
            return expr.target_type
        if isinstance(expr, CInitList):
            return expr.target_type
        if isinstance(expr, (CSizeof, CAlignof, COffsetof)):
            return CType.prim("u64", c_name="unsigned long")
        if isinstance(expr, CBuiltinTypesCompatible):
            return CType.prim("i32", c_name="int")
        if isinstance(expr, CBuiltinChooseExpr):
            ev = _eval_const_int_expr(expr.cond, self.const_env, self._lookup_var_type)
            if ev is not None:
                return self._infer_expr_type(expr.then_expr if ev[0] != 0 else expr.else_expr)
            return self._infer_expr_type(expr.then_expr)
        if isinstance(expr, CUnaryOp):
            if expr.op == "!":
                return CType.prim("i32", c_name="int")
            sub = self._infer_expr_type(expr.operand)
            if sub is None:
                return None
            if expr.op == "&":
                return sub.with_ptr()
            if expr.op == "*":
                conv = _c11_lvalue_convert(sub)
                if conv.is_pointer or isinstance(conv._ensure_declarator(), CPtrNode):
                    try:
                        return conv.pointee()
                    except ValueError:
                        return None
                return None
            if expr.op in ("+", "-", "~"):
                return _c11_int_promote(_c11_lvalue_convert(sub))
            if expr.op in ("++", "--"):
                return _c11_lvalue_convert(sub)
            return sub
        if isinstance(expr, CBinOp):
            if expr.op in ("==", "!=", "<", "<=", ">", ">=", "&&", "||"):
                return CType.prim("i32", c_name="int")
            lt = self._infer_expr_type(expr.left)
            rt = self._infer_expr_type(expr.right)
            if lt is None or rt is None:
                return None
            lc = _c11_lvalue_convert(lt)
            rc = _c11_lvalue_convert(rt)
            if lc.is_pointer and rc.is_pointer and expr.op == "-":
                return CType.prim("i64", c_name="long")
            if lc.is_pointer and expr.op in ("+", "-"):
                return lc
            if rc.is_pointer and expr.op == "+":
                return rc
            if expr.op in ("<<", ">>"):
                return _c11_int_promote(lc)
            return _c11_usual_arith_type(lc, rc)
        if isinstance(expr, CIndex):
            bt = self._infer_expr_type(expr.base)
            if bt is None:
                return None
            bc = _c11_lvalue_convert(bt)
            try:
                return bc.pointee()
            except ValueError:
                return None
        if isinstance(expr, CMember):
            bt = self._infer_expr_type(expr.base)
            if bt is None:
                return None
            if expr.is_arrow:
                bc = _c11_lvalue_convert(bt)
                try:
                    bt = bc.pointee()
                except ValueError:
                    return None
            fld_ty = self._lookup_field_type(bt, expr.field)
            if fld_ty is None:
                return None
            # C11 §6.5.2.3p3: member access inherits qualifiers from the aggregate lvalue.
            if bt.is_const or bt.is_volatile:
                fld_ty = fld_ty.with_qualifiers(is_const=bt.is_const, is_volatile=bt.is_volatile)
            return fld_ty
        if isinstance(expr, CCall):
            if isinstance(expr.callee, CIdent):
                for fn in reversed(self.functions):
                    if fn.name == expr.callee.name:
                        return fn.ret_type
                local_t = self._lookup_var_type(expr.callee.name)
                if local_t is not None and local_t.ret is not None and local_t.kind == "fn_ptr":
                    return local_t.ret
            ct = self._infer_expr_type(expr.callee)
            if ct is not None and ct.ret is not None and ct.kind == "fn_ptr":
                return ct.ret
            return None
        if isinstance(expr, CTernary):
            tt = self._infer_expr_type(expr.then_expr)
            et = self._infer_expr_type(expr.else_expr)
            if tt is None:
                return et
            if et is None:
                return tt
            tc = _c11_lvalue_convert(tt)
            ec = _c11_lvalue_convert(et)
            if _c11_types_compatible(tc, ec):
                return tc
            t_null = _c11_is_null_ptr_const(expr.then_expr)
            e_null = _c11_is_null_ptr_const(expr.else_expr)
            if tc.is_pointer and e_null:
                return tc
            if ec.is_pointer and t_null:
                return ec
            if tc.is_pointer and ec.is_pointer:
                if tc.is_void_ptr:
                    return tc
                if ec.is_void_ptr:
                    return ec
                merged = _c11_merge_ptr_quals(tc, ec)
                if merged is not None:
                    return merged
                return tc
            if tc.is_pointer or ec.is_pointer:
                return tc if tc.is_pointer else ec
            return _c11_usual_arith_type(tc, ec)
        if isinstance(expr, CComma):
            return self._infer_expr_type(expr.exprs[-1]) if expr.exprs else None
        if isinstance(expr, CAssign):
            tt = self._infer_expr_type(expr.target)
            return _c11_lvalue_convert(tt) if tt is not None else None
        if isinstance(expr, CStmtExpr) and expr.block.stmts:
            last = expr.block.stmts[-1]
            if isinstance(last, CExprStmt):
                return self._infer_expr_type(last.expr)
        return None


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
    if isinstance(last, CCase):
        return _stmts_terminate(last.stmts)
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
# In-File Token-Level Partial Macro Expander (Prosser Blue-Paint Fallback)
# ---------------------------------------------------------------------------
# Inspired by Coccinelle / TypeChef / Dave Prosser's C preprocessor algorithm:
# Only invoked as an automatic fallback when standalone parsing raises
# `CLiftParseError`, so the fast path preserves 100% original macro AST names.

_PP_TOK_RE = re.compile(
    r"(?P<STR>(?:u8|[LuU])?\"(?:\\[\s\S]|[^\"\\\n])*\")"
    r"|(?P<CHAR>(?:u8|[LuU])?'(?:\\[\s\S]|[^'\\\n])*')"
    r"|(?P<IDENT>[A-Za-z_][A-Za-z0-9_]*)"
    r"|(?P<NUM>(?:0[xX][0-9a-fA-F']+|0[bB][01']+|[0-9][0-9']*(?:\.[0-9']*)?|\.[0-9][0-9']*)(?:[eEpP][+-]?[0-9]+)?[A-Za-z0-9_]*)"
    r"|(?P<OP>##|<<=|>>=|\.\.\.|->|\+\+|--|<<|>>|<=|>=|==|!=|&&|\|\||[+\-*/%&|^]=|[+\-*/%&|^~!<>=?:.,;()\[\]{}#])"
    r"|(?P<WS>[ \t\r\f\v]+)"
    r"|(?P<OTHER>.)"
)

_PP_DEFINE_HEAD_RE = re.compile(r"^[ \t]*#[ \t]*define[ \t]+([A-Za-z_][A-Za-z0-9_]*)")
_PP_UNDEF_HEAD_RE = re.compile(r"^[ \t]*#[ \t]*undef[ \t]+([A-Za-z_][A-Za-z0-9_]*)")
_PP_SKIP_EXPAND_NAMES = frozenset({
    "__FILE__", "__LINE__", "__func__", "__FUNCTION__", "__PRETTY_FUNCTION__",
    "__DATE__", "__TIME__", "__COUNTER__", "NULL", "true", "false",
})


@dataclass(slots=True)
class _PPMacro:
    name: str
    params: Optional[Tuple[str, ...]]  # None = object-like
    is_variadic: bool
    body: Tuple[Tuple[str, str], ...]  # tuple of (kind, text) without outer WS
    named_var_param: Optional[str] = None


class _PPBudgetExceeded(Exception):
    """Raised immediately when Prosser expansion exceeds safety budgets."""


def _pp_tokenize(text: str) -> List[Tuple[str, str]]:
    out: List[Tuple[str, str]] = []
    append = out.append
    for m in _PP_TOK_RE.finditer(text):
        append((m.lastgroup or "OTHER", m.group()))
    return out


def _pp_strip_comments_single(line: str) -> str:
    if "//" not in line and "/*" not in line:
        return line
    out: List[str] = []
    i = 0
    n = len(line)
    in_q: Optional[str] = None
    while i < n:
        ch = line[i]
        if in_q is not None:
            out.append(ch)
            if ch == "\\" and i + 1 < n:
                out.append(line[i + 1])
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
        if ch == "/" and i + 1 < n:
            if line[i + 1] == "/":
                break
            if line[i + 1] == "*":
                end_i = line.find("*/", i + 2)
                if end_i == -1:
                    break
                out.append(" ")
                i = end_i + 2
                continue
        out.append(ch)
        i += 1
    return "".join(out)


def _pp_trim_ws(toks: List[Tuple[str, str]]) -> List[Tuple[str, str]]:
    s = 0
    e = len(toks)
    while s < e and toks[s][0] == "WS":
        s += 1
    while e > s and toks[e - 1][0] == "WS":
        e -= 1
    return toks[s:e]


def _pp_stringify(toks: Sequence[Tuple[str, str]]) -> Tuple[str, str]:
    parts: List[str] = []
    prev_ws = False
    for kind, txt in toks:
        if kind == "WS":
            if parts and not prev_ws:
                parts.append(" ")
            prev_ws = True
            continue
        if kind in ("STR", "CHAR"):
            parts.append(txt.replace("\\", "\\\\").replace('"', '\\"'))
        else:
            parts.append(txt)
        prev_ws = False
    return ("STR", '"' + "".join(parts).strip() + '"')


def _pp_parse_define_body(name: str, rest: str) -> Optional[_PPMacro]:
    params: Optional[Tuple[str, ...]] = None
    is_variadic = False
    named_var_param: Optional[str] = None
    body_str = rest
    if rest.startswith("("):
        clean_rest = _pp_strip_comments_single(rest)
        close = clean_rest.find(")")
        if close == -1:
            return None
        raw_params = clean_rest[1:close].strip()
        plist: List[str] = []
        if raw_params:
            for item in raw_params.split(","):
                it = item.strip()
                if it == "...":
                    is_variadic = True
                elif it.endswith("..."):
                    is_variadic = True
                    pname = it[:-3].strip()
                    if pname:
                        named_var_param = pname
                elif it:
                    plist.append(it)
        params = tuple(plist)
        body_str = clean_rest[close + 1 :]
    else:
        body_str = _pp_strip_comments_single(body_str)
    body_toks = _pp_trim_ws(_pp_tokenize(body_str))
    return _PPMacro(
        name=name,
        params=params,
        is_variadic=is_variadic,
        body=tuple(body_toks),
        named_var_param=named_var_param,
    )


def _pp_collect_call_args(
    toks: Sequence[Tuple[str, str]],
    open_idx: int,
) -> Optional[Tuple[List[List[Tuple[str, str]]], int]]:
    n = len(toks)
    if open_idx >= n or toks[open_idx][1] != "(":
        return None
    idx = open_idx + 1
    args: List[List[Tuple[str, str]]] = [[]]
    depth = 0
    while idx < n:
        kind, txt = toks[idx]
        if kind == "OP" and txt == "(":
            depth += 1
            args[-1].append((kind, txt))
        elif kind == "OP" and txt == ")":
            if depth == 0:
                cleaned = [_pp_trim_ws(a) for a in args]
                return (cleaned, idx + 1)
            depth -= 1
            args[-1].append((kind, txt))
        elif kind == "OP" and txt == "," and depth == 0:
            args.append([])
        else:
            args[-1].append((kind, txt))
        idx += 1
    return None


def _expand_local_macros_source(
    source: str,
    *,
    max_expansions: int = 25000,
    max_tokens: int = 400000,
    max_depth: int = 64,
) -> Optional[str]:
    """Streaming single-pass Prosser blue-paint token expander for in-file `#define`s."""
    src = source.replace("\r\n", "\n").replace("\r", "\n")
    lines = src.split("\n")
    macros: Dict[str, _PPMacro] = {}
    cond_stack: List[Tuple[bool, bool]] = []
    in_block_comment = False
    directive_opened_comment = False
    expansions = 0
    total_emitted = 0
    out_lines: List[str] = []

    def _check_budget(extra: int = 0) -> None:
        if expansions > max_expansions or (total_emitted + extra) > max_tokens:
            raise _PPBudgetExceeded()

    def _expand_stream(
        toks: Sequence[Tuple[str, str]],
        disabled: frozenset[str],
        depth: int = 0,
    ) -> List[Tuple[str, str]]:
        nonlocal expansions, total_emitted
        if depth > max_depth:
            raise _PPBudgetExceeded()
        res: List[Tuple[str, str]] = []
        i = 0
        n = len(toks)
        while i < n:
            _check_budget(len(res))
            kind, txt = toks[i]
            if kind != "IDENT" or txt in disabled or txt in _PP_SKIP_EXPAND_NAMES or txt not in macros:
                res.append((kind, txt))
                i += 1
                continue
            mac = macros[txt]
            if mac.params is None:
                expansions += 1
                _check_budget(len(res))
                sub = _expand_stream(mac.body, disabled | {txt}, depth + 1)
                # If object-like macro expanded to a function-like macro name followed by outer `(`,
                # rescan the trailing identifier together with the remaining outer stream.
                if sub:
                    tail_idx = len(sub) - 1
                    while tail_idx >= 0 and sub[tail_idx][0] == "WS":
                        tail_idx -= 1
                    if tail_idx >= 0 and sub[tail_idx][0] == "IDENT":
                        tail_name = sub[tail_idx][1]
                        tmac = macros.get(tail_name)
                        if tmac is not None and tmac.params is not None and tail_name not in disabled:
                            j = i + 1
                            while j < n and toks[j][0] == "WS":
                                j += 1
                            if j < n and toks[j][1] == "(":
                                res.extend(sub[:tail_idx])
                                merged = list(sub[tail_idx:]) + list(toks[i + 1 :])
                                res.extend(_expand_stream(merged, disabled | {txt}, depth + 1))
                                total_emitted += len(res)
                                return res
                res.extend(sub)
                i += 1
                continue
            # Function-like macro: skip optional whitespace before '('
            j = i + 1
            while j < n and toks[j][0] == "WS":
                j += 1
            if j >= n or toks[j][1] != "(":
                res.append((kind, txt))
                i += 1
                continue
            collected = _pp_collect_call_args(toks, j)
            if collected is None:
                res.append((kind, txt))
                i += 1
                continue
            raw_args, after_idx = collected
            n_fixed = len(mac.params)
            va_omitted = False
            if not mac.is_variadic:
                if n_fixed == 0 and len(raw_args) == 1 and not raw_args[0]:
                    raw_args = []
                if len(raw_args) != n_fixed:
                    res.append((kind, txt))
                    i += 1
                    continue
                var_raw: List[Tuple[str, str]] = []
            else:
                if len(raw_args) < n_fixed:
                    res.append((kind, txt))
                    i += 1
                    continue
                if len(raw_args) == n_fixed:
                    va_omitted = True
                    var_raw = []
                else:
                    # Single explicit empty variadic arg `LOG("hi",)` is NOT omitted in GCC
                    var_raw = []
                    for va_i, va in enumerate(raw_args[n_fixed:]):
                        if va_i > 0:
                            var_raw.append(("OP", ","))
                            var_raw.append(("WS", " "))
                        var_raw.extend(va)
                    if n_fixed == 0 and len(raw_args) == 1 and not raw_args[0]:
                        va_omitted = True

            raw_map: Dict[str, List[Tuple[str, str]]] = {
                mac.params[k]: raw_args[k] for k in range(n_fixed)
            }
            exp_map: Dict[str, List[Tuple[str, str]]] = {
                k: _expand_stream(v, disabled, depth + 1) for k, v in raw_map.items()
            }
            if mac.is_variadic:
                raw_map["__VA_ARGS__"] = var_raw
                exp_map["__VA_ARGS__"] = _expand_stream(var_raw, disabled, depth + 1)
                if mac.named_var_param:
                    raw_map[mac.named_var_param] = var_raw
                    exp_map[mac.named_var_param] = exp_map["__VA_ARGS__"]
            va_names = {"__VA_ARGS__"}
            if mac.named_var_param:
                va_names.add(mac.named_var_param)

            # Substitute body with `#` stringification and `##` token pasting (placemaker-aware)
            body = mac.body
            blen = len(body)
            bi = 0
            sub_body: List[Tuple[str, str]] = []
            last_was_placemaker = False
            while bi < blen:
                bk, bt = body[bi]
                # `#param` stringification
                if bk == "OP" and bt == "#":
                    ni = bi + 1
                    while ni < blen and body[ni][0] == "WS":
                        ni += 1
                    if ni < blen and body[ni][0] == "IDENT" and body[ni][1] in raw_map:
                        sub_body.append(_pp_stringify(raw_map[body[ni][1]]))
                        last_was_placemaker = False
                        bi = ni + 1
                        continue
                # `##` token concatenation
                if bk == "OP" and bt == "##":
                    ws_before: List[Tuple[str, str]] = []
                    while sub_body and sub_body[-1][0] == "WS":
                        ws_before.append(sub_body.pop())
                    ni = bi + 1
                    while ni < blen and body[ni][0] == "WS":
                        ni += 1
                    right_raw: List[Tuple[str, str]] = []
                    right_is_va = False
                    if ni < blen:
                        rk, rt = body[ni]
                        if rk == "IDENT" and rt in raw_map:
                            right_raw = list(raw_map[rt])
                            right_is_va = rt in va_names
                        else:
                            right_raw = [(rk, rt)]
                        ni += 1
                    # GCC `, ##__VA_ARGS__` comma elision ONLY when variadic arg was omitted
                    if (
                        right_is_va
                        and va_omitted
                        and sub_body
                        and sub_body[-1] == ("OP", ",")
                        and ni <= blen
                    ):
                        sub_body.pop()
                        last_was_placemaker = False
                        bi = ni
                        continue
                    if last_was_placemaker:
                        last_was_placemaker = False
                        if ws_before:
                            sub_body.extend(reversed(ws_before))
                        if right_raw:
                            sub_body.extend(right_raw)
                        bi = ni
                        continue
                    left_tok = sub_body.pop() if sub_body else None
                    if left_tok is not None and right_raw:
                        pasted = left_tok[1] + right_raw[0][1]
                        sub_body.extend(_pp_tokenize(pasted))
                        sub_body.extend(right_raw[1:])
                    elif left_tok is not None:
                        sub_body.append(left_tok)
                    elif right_raw:
                        sub_body.extend(right_raw)
                    bi = ni
                    continue
                if bk == "IDENT" and bt in raw_map:
                    # Peek ahead for `##` (don't pre-expand LHS of `##`)
                    ni = bi + 1
                    while ni < blen and body[ni][0] == "WS":
                        ni += 1
                    if ni < blen and body[ni] == ("OP", "##"):
                        if raw_map[bt]:
                            sub_body.extend(raw_map[bt])
                            last_was_placemaker = False
                        else:
                            last_was_placemaker = True
                    else:
                        sub_body.extend(exp_map[bt])
                        last_was_placemaker = False
                    bi += 1
                    continue
                if bk != "WS":
                    last_was_placemaker = False
                sub_body.append((bk, bt))
                bi += 1

            expansions += 1
            _check_budget(len(res) + len(sub_body))
            res.extend(_expand_stream(sub_body, disabled | {txt}, depth + 1))
            i = after_idx
        total_emitted += len(res)
        return res

    def _split_line_comment_spans(text: str, start_in_bc: bool) -> Tuple[List[Tuple[bool, str]], bool]:
        """Split a line into `(is_active_code, chunk)` spans while tracking `/* ... */`."""
        spans: List[Tuple[bool, str]] = []
        in_bc = start_in_bc
        i_s = 0
        ln = len(text)
        while i_s < ln:
            if in_bc:
                end_i = text.find("*/", i_s)
                if end_i == -1:
                    spans.append((False, text[i_s:]))
                    return spans, True
                spans.append((False, text[i_s : end_i + 2]))
                i_s = end_i + 2
                in_bc = False
                continue
            # Scan active code up to next `/*` or `//` (respecting quotes)
            start_code = i_s
            in_q: Optional[str] = None
            while i_s < ln:
                ch = text[i_s]
                if in_q is not None:
                    if ch == "\\" and i_s + 1 < ln:
                        i_s += 2
                        continue
                    if ch == in_q:
                        in_q = None
                    i_s += 1
                    continue
                if ch in ('"', "'"):
                    in_q = ch
                    i_s += 1
                    continue
                if ch == "/" and i_s + 1 < ln:
                    if text[i_s + 1] == "/":
                        if i_s > start_code:
                            spans.append((True, text[start_code:i_s]))
                        spans.append((False, text[i_s:]))
                        return spans, False
                    if text[i_s + 1] == "*":
                        if i_s > start_code:
                            spans.append((True, text[start_code:i_s]))
                        in_bc = True
                        break
                i_s += 1
            else:
                if i_s > start_code:
                    spans.append((True, text[start_code:i_s]))
        return spans, in_bc

    try:
        i = 0
        n_lines = len(lines)
        any_expanded = False
        while i < n_lines:
            line = lines[i]
            lead_rest, _ = ("", 0) if in_block_comment else _pp_strip_leading_block_comments(line)
            if not in_block_comment and lead_rest.startswith("#"):
                joined_count = 1
                full_dir = lead_rest
                while _pp_dir_has_cont(full_dir) and i + joined_count < n_lines:
                    full_dir = _pp_dir_strip_cont(full_dir) + lines[i + joined_count]
                    joined_count += 1
                stripped = full_dir[1:].lstrip()
                parent_active = all(a for a, _ in cond_stack)
                if stripped.startswith(("if ", "if\t", "if(")):
                    cond = stripped[2:].lstrip()
                    if not parent_active:
                        cond_stack.append((False, True))
                    elif _pp_is_definitely_false(cond):
                        cond_stack.append((False, False))
                    else:
                        cond_stack.append((True, True))
                elif re.match(r"^(?:ifdef|ifndef)\b", stripped):
                    cond_stack.append((parent_active, parent_active))
                elif re.match(r"^else\b", stripped):
                    if cond_stack:
                        _, taken = cond_stack.pop()
                        outer_active = all(a for a, _ in cond_stack)
                        cond_stack.append((outer_active and not taken, True))
                elif re.match(r"^elif\b", stripped):
                    if cond_stack:
                        _, taken = cond_stack.pop()
                        outer_active = all(a for a, _ in cond_stack)
                        cond = stripped[4:].lstrip()
                        if not outer_active or taken:
                            cond_stack.append((False, True))
                        elif _pp_is_definitely_false(cond):
                            cond_stack.append((False, False))
                        else:
                            cond_stack.append((True, True))
                elif re.match(r"^endif\b", stripped):
                    if cond_stack:
                        cond_stack.pop()
                elif parent_active:
                    dm = _PP_DEFINE_HEAD_RE.match(full_dir)
                    if dm:
                        mname = dm.group(1)
                        if mname not in _C_KEYWORDS and mname not in _PP_SKIP_EXPAND_NAMES:
                            mac = _pp_parse_define_body(mname, full_dir[dm.end() :])
                            if mac is not None:
                                macros[mname] = mac
                    else:
                        um = _PP_UNDEF_HEAD_RE.match(full_dir)
                        if um:
                            macros.pop(um.group(1), None)

                in_block_comment = _update_block_comment_state(full_dir, in_block_comment)
                if in_block_comment:
                    directive_opened_comment = True
                for _ in range(joined_count):
                    out_lines.append("")
                i += joined_count
                continue

            if directive_opened_comment:
                end_idx = line.find("*/")
                if end_idx == -1:
                    out_lines.append("")
                    i += 1
                    continue
                directive_opened_comment = False
                in_block_comment = False
                line = " " * (end_idx + 2) + line[end_idx + 2 :]

            if not all(a for a, _ in cond_stack):
                if in_block_comment:
                    in_block_comment = _update_block_comment_state(line, in_block_comment)
                out_lines.append("")
                i += 1
                continue

            if in_block_comment or "/*" in line:
                spans, in_block_comment = _split_line_comment_spans(line, in_block_comment)
                if macros and expansions <= max_expansions:
                    rebuilt: List[str] = []
                    changed_line = False
                    for is_code, chunk in spans:
                        if not is_code:
                            rebuilt.append(chunk)
                            continue
                        toks = _pp_tokenize(chunk)
                        before_exp = expansions
                        expanded = _expand_stream(toks, frozenset())
                        if expansions != before_exp:
                            changed_line = True
                            rebuilt.append("".join(t for _, t in expanded))
                        else:
                            rebuilt.append(chunk)
                    if changed_line:
                        any_expanded = True
                        out_lines.append("".join(rebuilt))
                        i += 1
                        continue
                out_lines.append(line)
                i += 1
                continue

            if macros and expansions <= max_expansions:
                line_clean = _pp_strip_comments_single(line)
                toks = _pp_tokenize(line_clean)
                # Multi-line function-like macro call support: join continuation lines when '(' stays open
                joined_call_lines = 1
                p_depth = sum(1 if t == "(" else (-1 if t == ")" else 0) for k, t in toks if k == "OP")
                has_fn_macro = p_depth > 0 and any(
                    k == "IDENT" and t in macros and macros[t].params is not None for k, t in toks
                )
                if has_fn_macro:
                    acc_text = line_clean
                    while p_depth > 0 and (i + joined_call_lines) < n_lines and joined_call_lines < 64:
                        nxt_l = lines[i + joined_call_lines]
                        if nxt_l.lstrip().startswith("#"):
                            break
                        nxt_clean = _pp_strip_comments_single(nxt_l)
                        acc_text = acc_text + " " + nxt_clean
                        nxt_toks = _pp_tokenize(nxt_clean)
                        p_depth += sum(1 if t == "(" else (-1 if t == ")" else 0) for k, t in nxt_toks if k == "OP")
                        joined_call_lines += 1
                    toks = _pp_tokenize(acc_text)
                before_exp = expansions
                expanded = _expand_stream(toks, frozenset())
                if expansions != before_exp:
                    any_expanded = True
                    out_lines.append("".join(t for _, t in expanded))
                    for _ in range(joined_call_lines - 1):
                        out_lines.append("")
                    i += joined_call_lines
                    continue

            out_lines.append(line)
            i += 1
    except _PPBudgetExceeded:
        return None

    if not any_expanded:
        return None
    return "\n".join(out_lines)


# ---------------------------------------------------------------------------
# Public Entry Points
# ---------------------------------------------------------------------------


def _run_c_parser_on_cleaned(
    cleaned: str,
    source: str,
    *,
    filename: str,
    typedefs: Dict[str, CType],
    const_env: Dict[str, int],
    preprocess: bool,
    unsigned_char: bool = False,
) -> _CParser:
    tokens = _tokenize_c(cleaned, filename=filename)
    parser = _CParser(
        tokens,
        filename=filename,
        typedefs=typedefs,
        const_env=const_env,
        init_macros=harvest_init_macros(source, typedefs=typedefs, const_env=const_env),
        stmt_macros=harvest_stmt_macros(source, typedefs=typedefs, const_env=const_env),
        str_macros=_define_string_macros(source) if not preprocess else {},
    )
    parser.plain_char_unsigned = unsigned_char
    parser.parse_translation_unit()
    return parser


def parse_c_source(
    source: str,
    *,
    filename: str = "<input>",
    preprocess: bool = False,
    include_dirs: Sequence[str] = (),
    defines: Sequence[str] = (),
    extra_typedefs: Optional[Dict[str, CType]] = None,
    compiler: Optional[str] = None,
    unsigned_char: bool = False,
) -> CLiftUnit:
    """Parse C11/GNU C source text into a frozen, typed `CLiftUnit` (ZERO FLOATS).

    1. Always harvests `#include`s and pure integer `#define NAME EXPR` constants BEFORE
       stripping or preprocessing `#` directives.
    2. When `preprocess=True`, runs `gcc -E -std=c11` (filtering system-header clutter).
       When `preprocess=False`, parses directly with standard C11/POSIX typedefs pre-seeded.
    3. If standalone parsing fails with `CLiftParseError`, automatically retries once with
       the in-file Prosser blue-paint token-level macro expander (`#`, `##`, `#undef`).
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

    try:
        parser = _run_c_parser_on_cleaned(
            cleaned,
            source,
            filename=filename,
            typedefs=typedefs,
            const_env=const_env,
            preprocess=preprocess,
            unsigned_char=unsigned_char,
        )
    except RecursionError as exc:
        raise CLiftParseError(
            "Maximum nesting depth exceeded", filename=filename
        ) from exc
    except CLiftParseError:
        if preprocess:
            raise
        expanded_cleaned = _expand_local_macros_source(source)
        if expanded_cleaned is None:
            raise
        try:
            parser = _run_c_parser_on_cleaned(
                expanded_cleaned,
                source,
                filename=filename,
                typedefs=typedefs,
                const_env=const_env,
                preprocess=False,
                unsigned_char=unsigned_char,
            )
        except RecursionError as exc:
            raise CLiftParseError(
                "Maximum nesting depth exceeded", filename=filename
            ) from exc
        except CLiftParseError:
            raise

    return CLiftUnit(
        plain_char_unsigned=unsigned_char,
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
    unsigned_char: bool = False,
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
        unsigned_char=unsigned_char,
    )
