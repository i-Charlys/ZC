#!/usr/bin/env python3
"""Wave 12 Windows/MSYS2/MinGW Portability Verification Suite.

Verifies:
  1. `default_c11_typedefs()` pre-seeds all GNU/MinGW/MSVC built-in typedefs.
  2. `c_lift_parser.py` parses real MinGW/MSYS2/MSVC preprocessed C snippets:
     - `typedef __builtin_va_list __gnuc_va_list;`, `typedef __gnuc_va_list va_list;`
     - `__int8`/`__int16`/`__int32`/`__int64` (including `unsigned __int64`), `_Bool`, `wchar_t`, `wint_t`,
       `intptr_t`, `uintptr_t`, `ssize_t`, `off_t`
     - `__extension__`, `__attribute__((...))` (nested parens), `__declspec(dllimport/dllexport/align(16))`,
       `__cdecl`, `__stdcall`, `__fastcall`, `__inline`, `__inline__`, `__forceinline`,
       `__restrict`, `__restrict__`, `_Noreturn`, `__asm__(...)` in declarations, and `(__cdecl *fp)` fn-ptrs
  3. Windows/MSYS2/MinGW linemarker filtering (`C:/msys64/mingw64/include/stdio.h`,
     `C:\\\\mingw64\\\\include\\\\stdint.h`, `C:\\\\msys64\\\\ucrt64\\\\include\\\\crtdefs.h`)
     strips system headers while preserving user project headers (`C:/Users/dev/zcrudp/include/zcrudp/codec.h`).
  4. Multi-header auto-`-I` resolution (`[Path(filename).parent, Path(filename).parent.parent / "include"]`)
     in `preprocess_c_source`, `parse_c_source(..., preprocess=True)`, and `parse_c_file(..., preprocess=True)`
     using a realistic `zcrudp/src/codec.c` + `zcrudp/include/zcrudp/codec.h` layout.
  5. Strict zero-float / zero-`float()` / zero-`ast.Div` AST audit on `zclang/c_lift_parser.py` & `zclang/c_lift.py`.
  6. Static AST & source audit verifying ZERO bare POSIX-shebang `bin/zc` subprocess invocations remain in
     `tests/test_stage1_selfhost.py`, `tests/test_sos_ldl_cert.py`, `tests/test_c_lift.py`,
     `benchmarks/zc_vs_c_vs_rust.py`, `tests/c_lift_corpus/diff_harness.py`, and `zclang/c_lift.py`,
     plus Windows C7 `_pipe` / `.exe` / `win32` UBSan-skip guards.
"""

from __future__ import annotations

import ast
from pathlib import Path
import shutil
import sys
import tempfile

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from zclang.c_lift_parser import (
    _filter_gcc_e_output_with_sys_typedefs,
    _is_system_header_path,
    _normalize_linemarker_path,
    _resolve_include_dirs,
    default_c11_typedefs,
    parse_c_file,
    parse_c_source,
    preprocess_c_source,
)


# ============================================================================
# 1. Pre-Seeded GNU/MinGW/MSVC Built-in Typedefs
# ============================================================================


def test_default_typedefs_mingw_msvc_builtins() -> None:
    tds = default_c11_typedefs()
    required = (
        "__gnuc_va_list",
        "__builtin_va_list",
        "va_list",
        "__int8",
        "__int16",
        "__int32",
        "__int64",
        "_Bool",
        "wchar_t",
        "wint_t",
        "intptr_t",
        "uintptr_t",
        "ssize_t",
        "off_t",
    )
    missing = [name for name in required if name not in tds]
    assert not missing, f"Missing pre-seeded built-ins in default_c11_typedefs(): {missing}"
    assert tds["__int8"].kind == "i8"
    assert tds["__int16"].kind == "i16"
    assert tds["__int32"].kind == "i32"
    assert tds["__int64"].kind == "i64"
    assert tds["_Bool"].kind == "bool"
    assert tds["wint_t"].kind == "u32"
    assert tds["intptr_t"].kind == "isize"
    assert tds["uintptr_t"].kind == "usize"
    assert tds["ssize_t"].kind == "isize"
    assert tds["off_t"].kind == "i64"
    print("[PASS] 1. default_c11_typedefs() pre-seeds all GNU/MinGW/MSVC built-ins")


# ============================================================================
# 2. Real MinGW/MSVC Preprocessed Snippets & Extensions
# ============================================================================


def test_parse_mingw_msvc_extensions() -> None:
    src = r"""
    __extension__ typedef __builtin_va_list __gnuc_va_list;
    typedef __gnuc_va_list va_list;
    __extension__ typedef unsigned long long ull_t;
    typedef __int8 s8_t;
    typedef unsigned __int16 u16_ms;
    typedef signed __int32 s32_ms;
    typedef unsigned __int64 u64_ms;
    typedef int (__cdecl *WinCmpFn)(const void * __restrict a, const void * __restrict__ b);
    typedef void (__attribute__((__stdcall__)) *WinCbFn)(intptr_t ctx, uintptr_t tag);

    __declspec(dllimport) int __cdecl mingw_printf(const char * __restrict fmt, ...)
        __attribute__((__format__(__gnu_printf__, 1, 2)));

    __declspec(dllimport) _Noreturn void __stdcall win_abort_now(int code)
        __attribute__((__noreturn__));

    extern int __fastcall fast_alias(int a, int b) __asm__("_fast_alias_sym");

    struct __attribute__((packed)) __declspec(align(8)) WireHdr {
        __int64 seq;
        unsigned __int64 flags;
        wchar_t wc;
        wint_t wi;
        ssize_t delta;
        off_t pos;
        _Bool ready;
    } __attribute__((aligned(8)));

    static __inline __int64 __cdecl add_i64(__int64 a, __int64 b) {
        return a + b;
    }

    static __inline__ unsigned __int64 __stdcall mix_u64(
        const unsigned __int64 * __restrict p,
        size_t n
    ) {
        unsigned __int64 acc = __extension__ (unsigned __int64)0ULL;
        for (size_t i = 0; i < n; i++) {
            acc += p[i];
        }
        return acc;
    }

    static __forceinline int __fastcall combine_vals(
        intptr_t a,
        uintptr_t b,
        va_list ap
    ) {
        (void)ap;
        int reg_val __asm__("eax") = (int)(a + (intptr_t)b);
        return reg_val;
    }
    """
    unit = parse_c_source(src, filename="mingw_real.c", preprocess=False)

    assert unit.get_typedef("__gnuc_va_list") is not None
    assert unit.get_typedef("va_list") is not None
    assert unit.get_typedef("u64_ms") is not None
    assert unit.get_typedef("u64_ms").target.kind == "u64"
    assert unit.get_typedef("s8_t").target.kind == "i8"
    assert unit.get_typedef("u16_ms").target.kind == "u16"
    assert unit.get_typedef("s32_ms").target.kind == "i32"

    cmp_td = unit.get_typedef("WinCmpFn")
    assert cmp_td is not None and cmp_td.target.is_fn_ptr
    assert len(cmp_td.target.params) == 2

    cb_td = unit.get_typedef("WinCbFn")
    assert cb_td is not None and cb_td.target.is_fn_ptr
    assert len(cb_td.target.params) == 2

    hdr = unit.get_struct("WireHdr")
    assert hdr is not None
    fmap = {f.name: f.type for f in hdr.fields}
    assert fmap["seq"].kind == "i64"
    assert fmap["flags"].kind == "u64"
    assert fmap["wc"].kind == "i32"
    assert fmap["wi"].kind == "u32"
    assert fmap["delta"].kind == "isize"
    assert fmap["pos"].kind == "i64"
    assert fmap["ready"].kind == "bool"

    fn_add = unit.get_func("add_i64")
    assert fn_add is not None and fn_add.is_inline and fn_add.ret_type.kind == "i64"
    fn_mix = unit.get_func("mix_u64")
    assert fn_mix is not None and fn_mix.is_inline and fn_mix.ret_type.kind == "u64"
    fn_comb = unit.get_func("combine_vals")
    assert fn_comb is not None and fn_comb.is_inline
    assert unit.get_func("mingw_printf") is not None
    assert unit.get_func("win_abort_now") is not None
    assert unit.get_func("fast_alias") is not None
    print("[PASS] 2. Real MinGW/MSVC extensions (__gnuc_va_list, __declspec, __attribute__, __cdecl/__stdcall/__fastcall, __asm__)")


# ============================================================================
# 3. Windows/MSYS2/MinGW Linemarker Path Filtering
# ============================================================================


def test_windows_mingw_linemarker_filtering() -> None:
    # Direct path classification checks
    assert _is_system_header_path(_normalize_linemarker_path("C:/msys64/mingw64/include/stdio.h"))
    assert _is_system_header_path(_normalize_linemarker_path(r"C:\\mingw64\\include\\stdint.h"))
    assert _is_system_header_path(_normalize_linemarker_path(r"C:\\msys64\\ucrt64\\include\\crtdefs.h"))
    assert _is_system_header_path(
        _normalize_linemarker_path("C:/msys64/mingw64/lib/gcc/x86_64-w64-mingw32/16.2.0/include/stddef.h")
    )
    assert _is_system_header_path(_normalize_linemarker_path("/usr/include/stdio.h"))
    assert not _is_system_header_path(_normalize_linemarker_path("C:/Users/dev/zcrudp/include/zcrudp/codec.h"))
    assert not _is_system_header_path(_normalize_linemarker_path(r"C:\\Users\\dev\\zcrudp\\src\\codec.c"))

    # Full synthetic MinGW `gcc -E` stream with Windows drive letters, escaped backslashes,
    # flag-1/2/3 transitions, AND flagless system-header markers.
    pp_stream = r'''
# 0 "C:\\Users\\dev\\zcrudp\\src\\codec.c"
# 0 "<built-in>"
# 0 "<command-line>"
# 1 "C:\\Users\\dev\\zcrudp\\src\\codec.c"
# 1 "C:/msys64/mingw64/include/stdio.h" 1 3
__extension__ typedef __builtin_va_list __gnuc_va_list;
typedef struct _iobuf { char *_ptr; int _cnt; } FILE;
typedef unsigned long long mingw_custom_sys_t;
__declspec(dllimport) int __cdecl printf(const char * __restrict _Format, ...);
# 2 "C:\\Users\\dev\\zcrudp\\src\\codec.c" 2
# 1 "C:\\mingw64\\include\\stdint.h" 3
typedef signed long long int64_t;
# 1 "C:/Users/dev/zcrudp/include/zcrudp/codec.h" 1
typedef struct ZcUdpFrame {
    uint32_t seq;
    uint16_t len;
} ZcUdpFrame;
# 1 "C:\\msys64\\ucrt64\\include\\stddef.h" 1 3
typedef unsigned long long size_t;
# 8 "C:/Users/dev/zcrudp/include/zcrudp/codec.h" 2
static __inline__ uint32_t frame_magic(const ZcUdpFrame *f) { return f->seq ^ (uint32_t)f->len; }
# 5 "C:\\Users\\dev\\zcrudp\\src\\codec.c" 2
uint32_t decode_header(const ZcUdpFrame *f, mingw_custom_sys_t salt) {
    return frame_magic(f) + (uint32_t)salt;
}
'''
    cleaned, sys_tds = _filter_gcc_e_output_with_sys_typedefs(
        pp_stream, target_path=r"C:\Users\dev\zcrudp\src\codec.c"
    )
    assert "printf(" not in cleaned and "__declspec" not in cleaned, (
        f"MinGW stdio.h function decl leaked into filtered output:\n{cleaned}"
    )
    assert "FILE" in cleaned, "System FILE typedef must be preserved for downstream lifting"
    assert "mingw_printf" not in cleaned
    assert "mingw_custom_sys_t" in sys_tds, f"Expected harvested system typedef, got {sys_tds}"
    assert "ZcUdpFrame" in cleaned, "User header struct ZcUdpFrame must be preserved"
    assert "frame_magic" in cleaned, "User header inline fn must be preserved"
    assert "decode_header" in cleaned, "User source fn must be preserved"

    # Parse the cleaned stream cleanly with the harvested system typedef!
    from zclang.c_lift_ast import CType

    unit = parse_c_source(
        cleaned,
        filename=r"C:\Users\dev\zcrudp\src\codec.c",
        preprocess=False,
        extra_typedefs={td: CType.struct(td, c_name=td) for td in sys_tds if td not in default_c11_typedefs()},
    )
    assert unit.get_struct("ZcUdpFrame") is not None
    assert unit.get_func("frame_magic") is not None
    assert unit.get_func("decode_header") is not None
    print("[PASS] 3. Windows/MSYS2/MinGW linemarker filtering (`C:/msys64/...`, `C:\\\\mingw64\\\\...`)")


# ============================================================================
# 4. Auto-Added Include Paths (`parent` + `parent.parent / "include"`)
# ============================================================================


def test_auto_include_dirs_sibling_and_parent_include() -> None:
    with tempfile.TemporaryDirectory(prefix="zc_win_inc_test_") as td:
        root = Path(td) / "zcrudp"
        inc_pkg = root / "include" / "zcrudp"
        src_dir = root / "src"
        inc_pkg.mkdir(parents=True)
        src_dir.mkdir(parents=True)

        (inc_pkg / "codec.h").write_text(
            "#ifndef ZCRUDP_CODEC_H\n"
            "#define ZCRUDP_CODEC_H\n"
            "#include <stdint.h>\n"
            "#define ZCRUDP_MAGIC 0x5A43u\n"
            "typedef struct CodecHdr {\n"
            "    uint32_t magic;\n"
            "    uint32_t seq;\n"
            "} CodecHdr;\n"
            "#endif\n",
            encoding="utf-8",
        )
        (src_dir / "local_helper.h").write_text(
            "#define LOCAL_SHIFT 3u\n"
            "static inline uint32_t helper_mix(uint32_t x) { return (x << LOCAL_SHIFT) ^ ZCRUDP_MAGIC; }\n",
            encoding="utf-8",
        )
        codec_c = src_dir / "codec.c"
        codec_src = (
            '#include "zcrudp/codec.h"\n'
            '#include "local_helper.h"\n'
            "uint32_t codec_checksum(const CodecHdr *h) {\n"
            "    return helper_mix(h->magic + h->seq);\n"
            "}\n"
        )
        codec_c.write_text(codec_src, encoding="utf-8")

        inc_dirs = _resolve_include_dirs(str(codec_c), ())
        assert str(src_dir.resolve()) in inc_dirs, inc_dirs
        assert str((root / "include").resolve()) in inc_dirs, inc_dirs

        if shutil.which("gcc") or shutil.which("clang") or shutil.which("cc"):
            pp = preprocess_c_source(codec_src, filename=str(codec_c))
            assert "CodecHdr" in pp and "helper_mix" in pp and "codec_checksum" in pp
            assert "0x5A43u" in pp

            unit_src = parse_c_source(codec_src, filename=str(codec_c), preprocess=True)
            assert unit_src.get_struct("CodecHdr") is not None
            assert unit_src.get_func("helper_mix") is not None
            assert unit_src.get_func("codec_checksum") is not None

            unit_file = parse_c_file(codec_c, preprocess=True)
            assert unit_file.get_struct("CodecHdr") is not None
            assert unit_file.get_func("codec_checksum") is not None

    print("[PASS] 4. Auto `-I` sibling & `../include` header resolution (`zcrudp/src/codec.c` layout)")


# ============================================================================
# 5. Strict Zero-Float & Zero-`ast.Div` AST Audit
# ============================================================================


def test_zero_float_and_zero_div_ast_audit() -> None:
    targets = (
        "zclang/c_lift_parser.py",
        "zclang/c_lift.py",
    )
    for rel in targets:
        path = REPO_ROOT / rel
        tree = ast.parse(path.read_text(encoding="utf-8"), filename=rel)
        for node in ast.walk(tree):
            if isinstance(node, ast.Constant) and isinstance(node.value, float):
                raise AssertionError(f"float literal found in {rel}:{node.lineno}")
            if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "float":
                raise AssertionError(f"float() call found in {rel}:{node.lineno}")
            if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
                raise AssertionError(f"ast.Div `/` operator found in {rel}:{node.lineno}")
    print("[PASS] 5. Strict zero-float & zero-`ast.Div` AST audit (c_lift_parser.py, c_lift.py)")


# ============================================================================
# 6. Static Audit: ZERO Bare POSIX-Shebang `bin/zc` Invocations & Win32 Guards
# ============================================================================


def _is_zc_bin_expr(node: ast.AST) -> bool:
    """Return True if an AST expression references `BIN_ZC`, `ZC_BIN`, `zc_bin`, `zc_exe`, or `bin/zc`."""
    if isinstance(node, ast.Name) and node.id in ("BIN_ZC", "ZC_BIN", "zc_bin", "zc_exe"):
        return True
    if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "str" and len(node.args) == 1:
        return _is_zc_bin_expr(node.args[0])
    if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
        if isinstance(node.right, ast.Constant) and node.right.value == "zc":
            return True
    if isinstance(node, ast.Call) and isinstance(node.func, ast.Attribute) and node.func.attr == "joinpath":
        if any(isinstance(a, ast.Constant) and a.value == "zc" for a in node.args):
            return True
    return False


def test_zero_bare_posix_shebang_zc_invocations() -> None:
    targets = (
        "tests/test_stage1_selfhost.py",
        "tests/test_sos_ldl_cert.py",
        "tests/test_c_lift.py",
        "benchmarks/zc_vs_c_vs_rust.py",
        "tests/c_lift_corpus/diff_harness.py",
        "zclang/c_lift.py",
    )
    violations: list[str] = []
    for rel in targets:
        path = REPO_ROOT / rel
        src = path.read_text(encoding="utf-8")
        tree = ast.parse(src, filename=rel)
        for node in ast.walk(tree):
            # Any list literal whose first element is `str(BIN_ZC)` / `str(ZC_BIN)` / `str(zc_bin)` / `str(zc_exe)`
            # without leading `sys.executable` is a bare POSIX-shebang invocation!
            if isinstance(node, ast.List) and node.elts:
                first = node.elts[0]
                if _is_zc_bin_expr(first):
                    violations.append(f"{rel}:{node.lineno}: bare POSIX-shebang bin/zc list literal")
            # Direct `subprocess.run([str(BIN_ZC), ...])` already caught above; also check string command `"./bin/zc"`
            if isinstance(node, ast.Call):
                func_name = ""
                if isinstance(node.func, ast.Attribute):
                    func_name = node.func.attr
                elif isinstance(node.func, ast.Name):
                    func_name = node.func.id
                if func_name in ("run", "Popen", "check_call", "check_output") and node.args:
                    arg0 = node.args[0]
                    if isinstance(arg0, ast.Constant) and isinstance(arg0.value, str) and "bin/zc" in arg0.value:
                        violations.append(f"{rel}:{node.lineno}: bare string bin/zc subprocess call")

    assert not violations, "Bare POSIX-shebang `bin/zc` invocations found:\n  " + "\n  ".join(violations)

    # Also verify Windows portability guards in brutal benchmark & test_sos_ldl_cert
    brutal_src = (REPO_ROOT / "benchmarks" / "zc_vs_c_vs_rust.py").read_text(encoding="utf-8")
    for token in ("#ifdef _WIN32", "#include <io.h>", "#include <fcntl.h>", "_pipe(", "_write(", "_read(", "_close(", "_exe_path"):
        assert token in brutal_src, f"benchmarks/zc_vs_c_vs_rust.py missing Windows portability token: {token!r}"

    sos_src = (REPO_ROOT / "tests" / "test_sos_ldl_cert.py").read_text(encoding="utf-8")
    assert 'sys.platform == "win32"' in sos_src, "tests/test_sos_ldl_cert.py missing win32 UBSan/exe guard"

    stage1_src = (REPO_ROOT / "tests" / "test_stage1_selfhost.py").read_text(encoding="utf-8")
    assert "[sys.executable, \"-B\", str(BIN_ZC)" in stage1_src, "tests/test_stage1_selfhost.py missing sys.executable -B BIN_ZC"

    print("[PASS] 6. Static audit: ZERO bare POSIX-shebang `bin/zc` invocations + Windows C7/UBSan/.exe guards verified")


def main() -> int:
    test_default_typedefs_mingw_msvc_builtins()
    test_parse_mingw_msvc_extensions()
    test_windows_mingw_linemarker_filtering()
    test_auto_include_dirs_sibling_and_parent_include()
    test_zero_float_and_zero_div_ast_audit()
    test_zero_bare_posix_shebang_zc_invocations()
    print("\nALL WAVE 12 WINDOWS PORTABILITY TESTS PASSED (6/6)!")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
