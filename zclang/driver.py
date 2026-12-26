"""End-to-end ZcLang compiler driver & CLI (`docs/syntax.md`)."""

from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import platform
import re
import shlex
import shutil
import subprocess
import sys
import tempfile
import threading
from typing import TYPE_CHECKING, Any, Callable, Dict, List, Mapping, Optional, Sequence, Set, Tuple

from zclang.errors import (
    EXIT_C11_BACKEND,
    EXIT_CLI_IO,
    EXIT_OK,
    EXIT_SYNTAX,
    Diagnostic,
    DiagnosticFix,
    SourceSpan,
    TextEdit,
    ZcError,
    format_diagnostic_human,
    format_diagnostics_ai,
    format_diagnostics_human,
    format_diagnostics_json,
    format_diagnostics_sarif,
)

if TYPE_CHECKING:
    from zclang.aara_verifier import AaraCertificateReport
    from zclang.ast import Expr, Program, TopItem
    from zclang.comptime import TargetInfo
    from zclang.contract_verifier import ContractVerificationReport
    from zclang.dbsp_compiler import DbspPlanReport
    from zclang.loop_fusion import LoopFusionReport
    from zclang.mem_budget import RamBudgetReport
    from zclang.phase_scheduler import PhaseScheduleReport
    from zclang.qtt_regions import QttRegionReport
    from zclang.storage_coloring import StorageColorReport
    from zclang.typecheck import TypeCheckResult

_COMPILER_IMPORTS_LOADED = False


def _load_compiler_imports() -> None:
    """Lazily load heavy compiler pipeline modules on first compilation/verification call."""
    global _COMPILER_IMPORTS_LOADED
    if _COMPILER_IMPORTS_LOADED:
        return
    from zclang.aara_verifier import AaraCertificateReport, verify_aara_bounds
    from zclang.ast import (
        ArrayFillExpr,
        ArrayLitExpr,
        ArrayRepeatExpr,
        BinExpr,
        ConstDef,
        Expr,
        ImportDecl,
        LitExpr,
        Program,
        TopItem,
        UnaryExpr,
    )
    from zclang.codegen_c11 import emit_c11, emit_c11_header, emit_rust_ffi
    from zclang.comptime import (
        TargetInfo,
        expand_imports_cimports_and_comptime,
        resolve_target_info,
    )
    from zclang.contract_verifier import (
        ContractVerificationReport,
        verify_contract_cert_bundle,
        verify_contracts,
    )
    from zclang.dbsp_compiler import DbspPlanReport, analyze_dbsp_views
    from zclang.diag_explain import (
        format_explanation_ai,
        format_explanation_human,
        format_explanation_list_ai,
        format_explanation_list_human,
        get_explanation,
    )
    from zclang.diag_fix import (
        apply_verified_fixes,
        format_unified_diff,
        verify_diagnostic_fixes,
    )
    from zclang.loop_fusion import LoopFusionReport, analyze_loop_fusion
    from zclang.mem_budget import (
        RamBudgetReport,
        analyze_program_mem_budget,
        extract_program_ram_budgets,
        verify_overlay_disjoint,
    )
    from zclang.monomorphize import monomorphize_program
    from zclang.parser import parse_source
    from zclang.phase_scheduler import PhaseScheduleReport, analyze_phase_schedules
    from zclang.qtt_regions import QttRegionReport, analyze_qtt_regions
    from zclang.storage_coloring import StorageColorReport, analyze_storage_coloring
    from zclang.typecheck import TypeCheckResult, check_program

    globals().update(
        {
            "AaraCertificateReport": AaraCertificateReport,
            "verify_aara_bounds": verify_aara_bounds,
            "ArrayFillExpr": ArrayFillExpr,
            "ArrayLitExpr": ArrayLitExpr,
            "ArrayRepeatExpr": ArrayRepeatExpr,
            "BinExpr": BinExpr,
            "ConstDef": ConstDef,
            "Expr": Expr,
            "ImportDecl": ImportDecl,
            "LitExpr": LitExpr,
            "Program": Program,
            "TopItem": TopItem,
            "UnaryExpr": UnaryExpr,
            "emit_c11": emit_c11,
            "emit_c11_header": emit_c11_header,
            "emit_rust_ffi": emit_rust_ffi,
            "TargetInfo": TargetInfo,
            "expand_imports_cimports_and_comptime": expand_imports_cimports_and_comptime,
            "resolve_target_info": resolve_target_info,
            "ContractVerificationReport": ContractVerificationReport,
            "verify_contract_cert_bundle": verify_contract_cert_bundle,
            "verify_contracts": verify_contracts,
            "DbspPlanReport": DbspPlanReport,
            "analyze_dbsp_views": analyze_dbsp_views,
            "format_explanation_ai": format_explanation_ai,
            "format_explanation_human": format_explanation_human,
            "format_explanation_list_ai": format_explanation_list_ai,
            "format_explanation_list_human": format_explanation_list_human,
            "get_explanation": get_explanation,
            "apply_verified_fixes": apply_verified_fixes,
            "format_unified_diff": format_unified_diff,
            "verify_diagnostic_fixes": verify_diagnostic_fixes,
            "LoopFusionReport": LoopFusionReport,
            "analyze_loop_fusion": analyze_loop_fusion,
            "RamBudgetReport": RamBudgetReport,
            "analyze_program_mem_budget": analyze_program_mem_budget,
            "extract_program_ram_budgets": extract_program_ram_budgets,
            "verify_overlay_disjoint": verify_overlay_disjoint,
            "monomorphize_program": monomorphize_program,
            "parse_source": parse_source,
            "PhaseScheduleReport": PhaseScheduleReport,
            "analyze_phase_schedules": analyze_phase_schedules,
            "QttRegionReport": QttRegionReport,
            "analyze_qtt_regions": analyze_qtt_regions,
            "StorageColorReport": StorageColorReport,
            "analyze_storage_coloring": analyze_storage_coloring,
            "TypeCheckResult": TypeCheckResult,
            "check_program": check_program,
        }
    )
    _COMPILER_IMPORTS_LOADED = True


_LAZY_DRIVER_NAMES = frozenset(
    {
        "AaraCertificateReport",
        "verify_aara_bounds",
        "ArrayFillExpr",
        "ArrayLitExpr",
        "ArrayRepeatExpr",
        "BinExpr",
        "ConstDef",
        "Expr",
        "ImportDecl",
        "LitExpr",
        "Program",
        "TopItem",
        "UnaryExpr",
        "emit_c11",
        "emit_c11_header",
        "emit_rust_ffi",
        "TargetInfo",
        "expand_imports_cimports_and_comptime",
        "resolve_target_info",
        "ContractVerificationReport",
        "verify_contract_cert_bundle",
        "verify_contracts",
        "DbspPlanReport",
        "analyze_dbsp_views",
        "format_explanation_ai",
        "format_explanation_human",
        "format_explanation_list_ai",
        "format_explanation_list_human",
        "get_explanation",
        "apply_verified_fixes",
        "format_unified_diff",
        "verify_diagnostic_fixes",
        "LoopFusionReport",
        "analyze_loop_fusion",
        "RamBudgetReport",
        "analyze_program_mem_budget",
        "extract_program_ram_budgets",
        "verify_overlay_disjoint",
        "monomorphize_program",
        "parse_source",
        "PhaseScheduleReport",
        "analyze_phase_schedules",
        "QttRegionReport",
        "analyze_qtt_regions",
        "StorageColorReport",
        "analyze_storage_coloring",
        "TypeCheckResult",
        "check_program",
    }
)


def __getattr__(name: str) -> Any:
    if name in _LAZY_DRIVER_NAMES:
        _load_compiler_imports()
        return globals()[name]
    raise AttributeError(f"module 'zclang.driver' has no attribute {name!r}")


ZC_VERSION = "4.5.0"
ZC_VERSION_BANNER = f"zc {ZC_VERSION} (ISO C11 + Lean 4.36.0 certified runtime)"


def resolve_zc_home() -> Path:
    """Resolve ZC installation root (`ZC_HOME` env var -> repo/zipapp parent fallback)."""
    env_home = os.environ.get("ZC_HOME", "").strip()
    if env_home:
        return Path(env_home).expanduser().resolve()

    here = Path(__file__).resolve()
    repo_candidate = here.parent.parent
    if (repo_candidate / "csrc").is_dir() or (repo_candidate / "stdlib").is_dir():
        return repo_candidate

    # Support running from a packaged zipapp (e.g. `<prefix>/lib/zc.pyz/zclang/driver.py`).
    for parent in here.parents:
        if parent.is_dir() and ((parent / "csrc").is_dir() or (parent / "stdlib").is_dir()):
            return parent

    return repo_candidate


def _repo_csrc_dir() -> Path:
    return resolve_zc_home() / "csrc"


def _repo_stdlib_dir() -> Path:
    return resolve_zc_home() / "stdlib"


def _run_strict_syntax_check(source: str, filename: str) -> None:
    """Run optional `zclang.strict_syntax.check_strict_syntax` when `--strict-syntax` is active."""
    try:
        from .strict_syntax import check_strict_syntax  # type: ignore[import-not-found]
    except ImportError:
        return
    try:
        result = check_strict_syntax(source, filename=filename)
    except TypeError:
        result = check_strict_syntax(source, filename)
    if not result:
        return
    diags: List[Diagnostic] = []
    for item in result:
        if isinstance(item, ZcError):
            diags.extend(item.diagnostics)
        elif isinstance(item, Diagnostic):
            diags.append(item)
    if diags:
        raise ZcError(diags)


def is_msvc_target(target: Optional[str]) -> bool:
    """Return True if `target` triple targets Windows MSVC (e.g. `x86_64-windows-msvc`)."""
    if not target or not target.strip():
        return False
    return "msvc" in target.strip().lower()


def is_cl_compiler(cc_kind_or_path: str) -> bool:
    """Return True if compiler kind/path uses MSVC `cl.exe` / `clang-cl` CLI syntax."""
    raw = cc_kind_or_path.strip().lower()
    if raw in ("cl", "clang-cl", "cl.exe", "clang-cl.exe"):
        return True
    stem = Path(cc_kind_or_path).stem.lower()
    return stem in ("cl", "clang-cl")


def is_msvc_coff_lib_mode(
    output_path: Optional[str],
    *,
    target: Optional[str] = None,
    cc_kind: str = "",
) -> bool:
    """Return True when `--emit-lib` should emit a native MSVC COFF `.lib` static library."""
    if output_path is not None and str(output_path).strip():
        suf = Path(output_path).suffix.lower()
        if suf == ".lib":
            return True
        if suf in (".a", ".so", ".dylib", ".dll", ".o", ".obj"):
            return False
    return is_msvc_target(target) or is_cl_compiler(cc_kind)


def normalize_zig_target(target: str) -> str:
    """Normalize 4-part LLVM/Rust Windows triples (e.g. `x86_64-pc-windows-msvc`) to Zig 3-part triples."""
    t = target.strip()
    parts = t.split("-")
    if len(parts) == 4 and parts[1].lower() in ("pc", "unknown") and parts[2].lower() == "windows":
        return f"{parts[0]}-{parts[2]}-{parts[3]}"
    return t


def _version_sort_key(name: str) -> Tuple[Tuple[int, int, str], ...]:
    """Exact integer-aware version key (zero floats) for sorting MSVC / Windows SDK version dirs."""
    parts = name.split(".")
    key: List[Tuple[int, int, str]] = []
    for p in parts:
        if p.isdigit():
            key.append((1, int(p), ""))
        else:
            key.append((0, 0, p.lower()))
    return tuple(key)


def _split_env_path_list(raw: str) -> List[str]:
    """Split a Windows (`;`) or POSIX (`:`) path list without breaking Windows drive letters (`C:\\...`)."""
    s = raw.strip()
    if not s:
        return []
    if ";" in s:
        return [p.strip() for p in s.split(";") if p.strip()]
    if os.pathsep == ":" and ":" in s and not re.match(r"^[A-Za-z]:[/\\]", s):
        return [p.strip() for p in s.split(":") if p.strip()]
    return [s]


def _msvc_arch_subdir(target: Optional[str] = None) -> str:
    """Return MSVC `lib/<arch>` subdirectory (`arm64`, `x86`, or `x64`)."""
    t = (target or "").strip().lower()
    if t.startswith(("aarch64", "arm64")):
        return "arm64"
    if t.startswith(("i386", "i586", "i686", "x86-")):
        return "x86"
    if not t:
        mach = platform.machine().lower()
        if mach in ("arm64", "aarch64"):
            return "arm64"
    return "x64"


def _add_unique_dir(
    dest: List[str],
    seen: Set[str],
    candidate: Path,
    *,
    case_insensitive: bool,
) -> bool:
    if not candidate.is_dir():
        return False
    norm = str(candidate)
    key = norm.lower() if case_insensitive else norm
    if key not in seen:
        seen.add(key)
        dest.append(norm)
    return True


def discover_msvc_sdk_dirs(
    *,
    target: Optional[str] = None,
    env: Optional[Mapping[str, str]] = None,
    platform_name: Optional[str] = None,
    runner: Callable[..., subprocess.CompletedProcess[str]] = subprocess.run,
) -> Dict[str, Any]:
    """Auto-discover MSVC & Windows SDK include/lib directories for Windows MSVC targets.

    Checks in order:
    1. `INCLUDE` and `LIB` environment variables
    2. `VCToolsInstallDir` environment variable
    3. `WindowsSdkDir` + `WindowsSDKVersion` environment variables
    4. On Windows (`win32`), `vswhere.exe` (`%ProgramFiles(x86)%\\Microsoft Visual Studio\\Installer\\vswhere.exe`)
       and default `Windows Kits\\10` installation paths.
    """
    cur_env = env if env is not None else os.environ
    plat = (platform_name if platform_name is not None else sys.platform).lower()
    is_win = plat == "win32"
    arch_sub = _msvc_arch_subdir(target)

    include_dirs: List[str] = []
    lib_dirs: List[str] = []
    seen_inc: Set[str] = set()
    seen_lib: Set[str] = set()
    searched: List[str] = []

    vc_tools_dir: Optional[str] = None
    windows_sdk_dir: Optional[str] = None
    windows_sdk_version: Optional[str] = None

    # 1. `INCLUDE` / `LIB` environment variables (e.g. VS Developer Prompt)
    searched.append("env:INCLUDE")
    raw_include = cur_env.get("INCLUDE", "")
    for entry in _split_env_path_list(raw_include):
        p = Path(entry)
        searched.append(str(p))
        _add_unique_dir(include_dirs, seen_inc, p, case_insensitive=is_win)

    searched.append("env:LIB")
    raw_lib = cur_env.get("LIB", "")
    for entry in _split_env_path_list(raw_lib):
        p = Path(entry)
        _add_unique_dir(lib_dirs, seen_lib, p, case_insensitive=is_win)

    # 2. `VCToolsInstallDir`
    searched.append("env:VCToolsInstallDir")
    raw_vc = cur_env.get("VCToolsInstallDir", "").strip().rstrip("\\/")
    if raw_vc:
        vc_root = Path(raw_vc)
        searched.append(str(vc_root))
        if vc_root.is_dir():
            vc_tools_dir = str(vc_root)
            vc_inc = vc_root / "include"
            searched.append(str(vc_inc))
            _add_unique_dir(include_dirs, seen_inc, vc_inc, case_insensitive=is_win)
            vc_lib = vc_root / "lib" / arch_sub
            _add_unique_dir(lib_dirs, seen_lib, vc_lib, case_insensitive=is_win)

    # 3. `WindowsSdkDir` + `WindowsSDKVersion`
    searched.append("env:WindowsSdkDir")
    raw_sdk = cur_env.get("WindowsSdkDir", "").strip().rstrip("\\/")
    raw_sdk_ver = cur_env.get("WindowsSDKVersion", "").strip().rstrip("\\/")
    if raw_sdk:
        sdk_root = Path(raw_sdk)
        searched.append(str(sdk_root))
        if sdk_root.is_dir():
            windows_sdk_dir = str(sdk_root)
            inc_base = sdk_root / "Include"
            ver = raw_sdk_ver
            if not ver and inc_base.is_dir():
                vers = [d.name for d in inc_base.iterdir() if d.is_dir()]
                if vers:
                    vers.sort(key=_version_sort_key, reverse=True)
                    ver = vers[0]
            if ver:
                windows_sdk_version = ver
                for sub in ("ucrt", "um", "shared"):
                    cand_inc = inc_base / ver / sub
                    searched.append(str(cand_inc))
                    _add_unique_dir(include_dirs, seen_inc, cand_inc, case_insensitive=is_win)
                lib_base = sdk_root / "Lib" / ver
                for sub in ("ucrt", "um"):
                    cand_lib = lib_base / sub / arch_sub
                    _add_unique_dir(lib_dirs, seen_lib, cand_lib, case_insensitive=is_win)

    # 4. On Windows, optionally query `vswhere.exe` & default `Windows Kits\10`
    if is_win:
        pf86 = (
            cur_env.get("ProgramFiles(x86)")
            or cur_env.get("PROGRAMFILES(X86)")
            or r"C:\Program Files (x86)"
        )
        pf64 = cur_env.get("ProgramFiles") or cur_env.get("PROGRAMFILES") or ""
        vswhere_candidates: List[Path] = [
            Path(pf86) / "Microsoft Visual Studio" / "Installer" / "vswhere.exe"
        ]
        if pf64:
            vswhere_candidates.append(
                Path(pf64) / "Microsoft Visual Studio" / "Installer" / "vswhere.exe"
            )
        which_vswhere = shutil.which("vswhere.exe") or shutil.which("vswhere")
        if which_vswhere:
            vswhere_candidates.append(Path(which_vswhere))

        if vc_tools_dir is None:
            for vsw in vswhere_candidates:
                searched.append(str(vsw))
                if not vsw.is_file():
                    continue
                try:
                    proc = runner(
                        [str(vsw), "-latest", "-products", "*", "-property", "installationPath"],
                        stdout=subprocess.PIPE,
                        stderr=subprocess.PIPE,
                        text=True,
                    )
                except (OSError, subprocess.SubprocessError):
                    continue
                if proc.returncode == 0 and proc.stdout and proc.stdout.strip():
                    vs_root = Path(proc.stdout.strip().splitlines()[0].strip())
                    msvc_base = vs_root / "VC" / "Tools" / "MSVC"
                    searched.append(str(msvc_base))
                    if msvc_base.is_dir():
                        vc_vers = [d for d in msvc_base.iterdir() if d.is_dir()]
                        vc_vers.sort(key=lambda d: _version_sort_key(d.name), reverse=True)
                        for vc_cand in vc_vers:
                            vc_inc = vc_cand / "include"
                            if vc_inc.is_dir():
                                vc_tools_dir = str(vc_cand)
                                _add_unique_dir(include_dirs, seen_inc, vc_inc, case_insensitive=True)
                                _add_unique_dir(
                                    lib_dirs, seen_lib, vc_cand / "lib" / arch_sub, case_insensitive=True
                                )
                                break
                if vc_tools_dir is not None:
                    break

        if windows_sdk_dir is None:
            kits_root = Path(pf86) / "Windows Kits" / "10"
            searched.append(str(kits_root))
            inc_base = kits_root / "Include"
            if inc_base.is_dir():
                vers = [d.name for d in inc_base.iterdir() if d.is_dir()]
                if vers:
                    vers.sort(key=_version_sort_key, reverse=True)
                    ver = vers[0]
                    windows_sdk_dir = str(kits_root)
                    windows_sdk_version = ver
                    for sub in ("ucrt", "um", "shared"):
                        cand_inc = inc_base / ver / sub
                        searched.append(str(cand_inc))
                        _add_unique_dir(include_dirs, seen_inc, cand_inc, case_insensitive=True)
                    lib_base = kits_root / "Lib" / ver
                    for sub in ("ucrt", "um"):
                        _add_unique_dir(
                            lib_dirs, seen_lib, lib_base / sub / arch_sub, case_insensitive=True
                        )

    return {
        "include_dirs": include_dirs,
        "lib_dirs": lib_dirs,
        "vc_tools_dir": vc_tools_dir,
        "windows_sdk_dir": windows_sdk_dir,
        "windows_sdk_version": windows_sdk_version,
        "searched": searched,
    }


def _find_vc_lib_exe(vc_tools_dir: Optional[str], *, target: Optional[str] = None) -> Optional[str]:
    """Locate `lib.exe` inside a `VCToolsInstallDir` tree (`bin/Hostx64/x64/lib.exe`, etc.)."""
    if not vc_tools_dir:
        return None
    bin_root = Path(vc_tools_dir) / "bin"
    if not bin_root.is_dir():
        return None
    tgt_arch = _msvc_arch_subdir(target)
    mach = platform.machine().lower()
    host_order = (
        ("Hostarm64", "Hostx64", "Hostx86")
        if mach in ("arm64", "aarch64")
        else ("Hostx64", "Hostarm64", "Hostx86")
    )
    tgt_order = [tgt_arch] + [a for a in ("x64", "arm64", "x86") if a != tgt_arch]
    for h_dir in host_order:
        for t_dir in tgt_order:
            cand = bin_root / h_dir / t_dir / "lib.exe"
            if cand.is_file():
                return str(cand)
    return None


def detect_msvc_archiver(
    *,
    compiler: str = "",
    target: Optional[str] = None,
    resolve_in_path: bool = True,
    env: Optional[Mapping[str, str]] = None,
    platform_name: Optional[str] = None,
    runner: Callable[..., subprocess.CompletedProcess[str]] = subprocess.run,
) -> Tuple[str, List[str]]:
    """Auto-discover MSVC COFF `.lib` archiver in priority order:
    `lib.exe` (PATH / `VCToolsInstallDir` / `vswhere.exe`) -> `llvm-lib` -> `zig lib`.

    Returns `(archiver_kind, archiver_prefix)` where `archiver_kind` is `"lib"`, `"llvm-lib"`, or `"zig-lib"`.
    """
    plat = (platform_name if platform_name is not None else sys.platform).lower()
    is_win = plat == "win32"

    # 1. `lib.exe` on PATH (and bare `lib` on Windows)
    lib_path = shutil.which("lib.exe") or (shutil.which("lib") if is_win else None)
    if lib_path is not None:
        return "lib", [lib_path]

    # 1b. `lib.exe` via `VCToolsInstallDir` or `vswhere.exe`
    sdk_info = discover_msvc_sdk_dirs(
        target=target, env=env, platform_name=platform_name, runner=runner
    )
    vc_lib_exe = _find_vc_lib_exe(sdk_info.get("vc_tools_dir"), target=target)
    if vc_lib_exe is not None:
        return "lib", [vc_lib_exe]

    # 2. `llvm-lib` / `llvm-lib.exe` on PATH
    llvm_lib = shutil.which("llvm-lib") or shutil.which("llvm-lib.exe")
    if llvm_lib is not None:
        return "llvm-lib", [llvm_lib]

    # 3. `zig lib` (if `zig` is available and supports `lib`)
    zig_bin = shutil.which("zig")
    if zig_bin is None and compiler and Path(compiler).stem.lower() == "zig" and Path(compiler).exists():
        zig_bin = compiler
    if zig_bin is not None:
        if not resolve_in_path:
            return "zig-lib", [zig_bin, "lib"]
        try:
            probe = runner(
                [zig_bin, "lib", "--help"],
                stdout=subprocess.PIPE,
                stderr=subprocess.PIPE,
                text=True,
            )
            combined = f"{probe.stdout or ''}\n{probe.stderr or ''}".lower()
            if probe.returncode == 0 or ("/out" in combined and "unknown" not in combined):
                return "zig-lib", [zig_bin, "lib"]
        except (OSError, subprocess.SubprocessError):
            pass

    if not resolve_in_path:
        cc_stem = Path(compiler).stem.lower() if compiler else ""
        if cc_stem == "cl":
            return "lib", ["lib.exe"]
        if cc_stem in ("clang", "clang-cl"):
            return "llvm-lib", ["llvm-lib"]
        if cc_stem == "zig":
            return "zig-lib", ["zig", "lib"]
        return "lib", ["lib.exe"]

    raise ZcError.single(
        code="E6002",
        kind="missing_msvc_archiver",
        message="no MSVC COFF `.lib` archiver (`lib.exe`, `llvm-lib`, or `zig lib`) found",
        hint=(
            "Install Visual Studio Build Tools (`lib.exe`) or LLVM (`llvm-lib`), "
            "or run from a Visual Studio Developer Command Prompt, "
            "or target `--target x86_64-windows-gnu` with `.a` static library output."
        ),
        facts={
            "target": target or "windows-msvc",
            "searched": list(sdk_info.get("searched", ())),
        },
        exit_code=EXIT_C11_BACKEND,
    )


def build_msvc_archive_command(
    archiver_kind: str,
    archiver_prefix: Sequence[str],
    output_lib: str,
    obj_files: Sequence[str],
) -> List[str]:
    """Build exact MSVC COFF static library archive invocation (`lib.exe`, `llvm-lib`, or `zig lib`)."""
    cmd: List[str] = list(archiver_prefix)
    if archiver_kind == "lib":
        cmd.append("/NOLOGO")
    cmd.append(f"/OUT:{output_lib}")
    cmd.extend(str(o) for o in obj_files)
    return cmd


def detect_posix_archiver_argv(
    compiler: str,
    *,
    flto: bool = False,
    resolve_in_path: bool = True,
) -> List[str]:
    """Detect POSIX/MinGW `.a` archiver argv (`ar`, `gcc-ar`, `llvm-ar`, or `zig ar`)."""
    cc_stem = Path(compiler).stem.lower() if compiler else ""
    if not resolve_in_path:
        if cc_stem == "zig":
            zig_found = shutil.which("zig")
            return [zig_found, "ar"] if zig_found else ["zig", "ar"]
        if flto:
            if "clang" in cc_stem:
                return ["llvm-ar"]
            if "gcc" in cc_stem or cc_stem == "cc":
                return ["gcc-ar"]
        return ["ar"]

    try:
        return [detect_archiver(compiler, flto=flto)]
    except ZcError:
        if cc_stem == "zig":
            zig_bin = shutil.which("zig") or (compiler if Path(compiler).exists() else None)
            if zig_bin is not None:
                return [zig_bin, "ar"]
        raise


def build_cc_compile_obj_command(
    cc_kind: str,
    cc_prefix: Sequence[str],
    compile_flags: Sequence[str],
    c_input: str,
    obj_output: str,
) -> List[str]:
    """Build single-file compile-to-object command for GCC/Clang/Zig/CompCert or `cl`/`clang-cl`."""
    if is_cl_compiler(cc_kind):
        return [*cc_prefix, *compile_flags, "/c", str(c_input), f"/Fo{obj_output}"]
    return [*cc_prefix, *compile_flags, "-c", str(c_input), "-o", str(obj_output)]


def _raise_backend_compile_error(
    compiler_label: str,
    cc_kind: str,
    returncode: int,
    err_msg: str,
    *,
    target: Optional[str] = None,
    context_file: Optional[str] = None,
    sdk_info: Optional[Dict[str, Any]] = None,
) -> None:
    """Raise structured backend error, upgrading `zig cc` `LibCStdLibHeaderNotFound` into `E6002`."""
    if (
        cc_kind == "zig"
        and "LibCStdLibHeaderNotFound" in err_msg
    ):
        info = sdk_info if sdk_info is not None else discover_msvc_sdk_dirs(target=target)
        tgt_label = target or "windows-msvc"
        raise ZcError.single(
            code="E6002",
            kind="missing_msvc_sdk",
            message=(
                f"`zig cc` targeting `{tgt_label}` failed with `LibCStdLibHeaderNotFound`: "
                "Windows SDK / MSVC C runtime headers were not found"
            ),
            hint=(
                "Install Visual Studio Build Tools + Windows SDK and run from a Visual Studio Developer "
                "Command Prompt (or set `INCLUDE`, `VCToolsInstallDir`, and `WindowsSdkDir`), "
                "or compile with `--cc clang` / `--cc cl` with MSVC SDK installed, "
                "or use `--target x86_64-windows-gnu` for zero-SDK MinGW cross-compilation."
            ),
            facts={
                "compiler": compiler_label,
                "target": tgt_label,
                "zig_error": "LibCStdLibHeaderNotFound",
                "discovered_include_dirs": list(info.get("include_dirs", ())),
                "searched_paths": list(info.get("searched", ())),
                "vc_tools_dir": info.get("vc_tools_dir"),
                "windows_sdk_dir": info.get("windows_sdk_dir"),
            },
            exit_code=EXIT_C11_BACKEND,
        )
    on_suffix = f" on `{context_file}`" if context_file else ""
    raise ZcError.single(
        code="E6003",
        message=f"C11 backend `{compiler_label}` failed{on_suffix} (rc={returncode}):\n{err_msg}",
        exit_code=EXIT_C11_BACKEND,
    )


def _which_c_compiler(name: str) -> Optional[str]:
    """Resolve a C compiler on PATH, skipping Lean 4's internal `.elan/toolchains` clang (lacks `<stdalign.h>`)."""
    first = shutil.which(name)
    if name == "clang" and first is not None and ".elan/toolchains" in first.replace("\\", "/"):
        raw_path = os.environ.get("PATH", "")
        if raw_path:
            filtered = [
                entry
                for entry in raw_path.split(os.pathsep)
                if ".elan/toolchains" not in entry.replace("\\", "/")
            ]
            found = shutil.which("clang", path=os.pathsep.join(filtered))
            if found is not None:
                return found
    return first


def detect_c_compiler(preference: str = "auto") -> str:
    """Detect available C11 backend compiler (`gcc`, `clang`, `clang-cl`, `cl`, `zig`, or `ccomp`)."""
    pref = " ".join(preference.strip().split())
    pref_low = pref.lower()
    if pref_low.endswith(".exe"):
        pref_low = pref_low[:-4]
    if pref_low == "gcc":
        path = shutil.which("gcc")
        if path is None:
            raise ZcError.single(
                code="E6002",
                message="requested C11 compiler `gcc` not found in PATH",
            )
        return path
    if pref_low == "clang":
        path = _which_c_compiler("clang")
        if path is None:
            raise ZcError.single(
                code="E6002",
                message="requested C11 compiler `clang` not found in PATH",
            )
        return path
    if pref_low == "clang-cl":
        path = shutil.which("clang-cl") or shutil.which("clang-cl.exe")
        if path is None:
            raise ZcError.single(
                code="E6002",
                message="requested MSVC-compatible compiler `clang-cl` not found in PATH",
            )
        return path
    if pref_low == "cl":
        path = shutil.which("cl") or shutil.which("cl.exe")
        if path is None:
            raise ZcError.single(
                code="E6002",
                message="requested MSVC compiler `cl` (`cl.exe`) not found in PATH",
            )
        return path
    if pref_low in ("zig", "zig cc"):
        path = shutil.which("zig")
        if path is None:
            raise ZcError.single(
                code="E6002",
                message="requested C11 compiler `zig` (`zig cc`) not found in PATH",
            )
        return path
    if pref_low == "ccomp":
        path = shutil.which("ccomp")
        if path is None:
            raise ZcError.single(
                code="E6002",
                message="requested CompCert compiler `ccomp` not found in PATH",
            )
        return path
    for cand in ("gcc", "clang", "cc", "clang-cl", "cl"):
        path = _which_c_compiler(cand)
        if path is not None:
            return path
    raise ZcError.single(
        code="E6002",
        message="no C11 compiler (`gcc`, `clang`, `cc`, `clang-cl`, or `cl`) found in PATH",
    )


def resolve_cc_kind_and_prefix(
    cc: str = "auto",
    *,
    backend: str = "auto",
    target: Optional[str] = None,
    resolve_in_path: bool = True,
) -> Tuple[str, List[str], str]:
    """Resolve `(cc_kind, cc_argv_prefix, effective_backend)` for `gcc`, `clang`, `clang-cl`, `cl`, `zig cc`, or `ccomp`."""
    cc_norm = " ".join(cc.strip().split())
    cc_low = cc_norm.lower()
    if cc_low in ("cl.exe", "clang-cl.exe"):
        cc_low = cc_low[:-4]
    backend_norm = backend.strip().lower()
    eff_target = target.strip() if target is not None and target.strip() else None
    if backend_norm not in ("auto", "c11", "compcert"):
        raise ZcError.single(
            code="E0001",
            message=f"unknown `--backend` value `{backend}` (expected `auto`, `c11`, or `compcert`)",
            exit_code=EXIT_CLI_IO,
        )
    if cc_low not in ("auto", "gcc", "clang", "clang-cl", "cl", "zig", "zig cc", "ccomp"):
        raise ZcError.single(
            code="E0001",
            message=(
                f"unknown `--cc` compiler `{cc}` "
                "(expected `auto`, `gcc`, `clang`, `clang-cl`, `cl`, `zig`, `zig cc`, or `ccomp`)"
            ),
            exit_code=EXIT_CLI_IO,
        )

    if backend_norm == "compcert" or cc_low == "ccomp":
        if backend_norm == "compcert" and cc_low not in ("auto", "ccomp"):
            raise ZcError.single(
                code="E0001",
                message=f"`--backend compcert` cannot be combined with `--cc {cc}` (use `--cc ccomp` or `--cc auto`)",
                exit_code=EXIT_CLI_IO,
            )
        if resolve_in_path:
            ccomp_path = detect_c_compiler("ccomp")
            return "ccomp", [ccomp_path], "compcert"
        return "ccomp", ["ccomp"], "compcert"

    if cc_low in ("zig", "zig cc"):
        if resolve_in_path:
            zig_path = detect_c_compiler("zig")
            return "zig", [zig_path, "cc"], "c11"
        return "zig", ["zig", "cc"], "c11"

    if cc_low == "gcc":
        gcc_bin = detect_c_compiler("gcc") if resolve_in_path else "gcc"
        return "gcc", [gcc_bin], "c11"

    if cc_low == "clang":
        clang_bin = detect_c_compiler("clang") if resolve_in_path else "clang"
        return "clang", [clang_bin], "c11"

    if cc_low == "clang-cl":
        clang_cl_bin = detect_c_compiler("clang-cl") if resolve_in_path else "clang-cl"
        return "clang-cl", [clang_cl_bin], "c11"

    if cc_low == "cl":
        cl_bin = detect_c_compiler("cl") if resolve_in_path else "cl.exe"
        return "cl", [cl_bin], "c11"

    # Smart `--cc auto`: for cross-compilation (`--target`), auto-prefer `zig cc` if `zig` is on PATH, else `clang`.
    if eff_target is not None:
        zig_path = shutil.which("zig")
        if zig_path is not None:
            return "zig", ([zig_path, "cc"] if resolve_in_path else ["zig", "cc"]), "c11"
        clang_path = _which_c_compiler("clang")
        if clang_path is not None:
            return "clang", ([clang_path] if resolve_in_path else ["clang"]), "c11"
        if is_msvc_target(eff_target):
            clang_cl_path = shutil.which("clang-cl") or shutil.which("clang-cl.exe")
            if clang_cl_path is not None:
                return "clang-cl", ([clang_cl_path] if resolve_in_path else ["clang-cl"]), "c11"
            cl_path = shutil.which("cl") or shutil.which("cl.exe")
            if cl_path is not None:
                return "cl", ([cl_path] if resolve_in_path else ["cl.exe"]), "c11"
        if resolve_in_path:
            raise ZcError.single(
                code="E6002",
                message=(
                    f"cross-compilation `--target {eff_target}` with `--cc auto` requires `zig` or `clang` in PATH"
                ),
            )
        return "zig", ["zig", "cc"], "c11"

    if resolve_in_path:
        for cand in ("gcc", "clang", "cc"):
            auto_bin = _which_c_compiler(cand)
            if auto_bin is not None:
                stem = Path(auto_bin).stem.lower()
                kind = "clang" if "clang" in stem else ("gcc" if "gcc" in stem else "cc")
                return kind, [auto_bin], "c11"
        zig_path = shutil.which("zig")
        if zig_path is not None:
            return "zig", [zig_path, "cc"], "c11"
        for msvc_cand in ("clang-cl", "cl"):
            msvc_bin = shutil.which(msvc_cand) or shutil.which(f"{msvc_cand}.exe")
            if msvc_bin is not None:
                return msvc_cand, [msvc_bin], "c11"
        raise ZcError.single(
            code="E6002",
            message="no C11 compiler (`gcc`, `clang`, `cc`, `zig`, `clang-cl`, or `cl`) found in PATH",
        )
    return "gcc", ["gcc"], "c11"


def infer_target_os_arch(
    target: Optional[str],
    target_os: str = "auto",
    target_arch: str = "auto",
) -> Tuple[str, str]:
    """Infer compile-time `(target_os, target_arch)` metadata from a `--target` triple when set to `auto`."""
    if not target or not target.strip():
        return target_os, target_arch
    t = target.strip()
    if t.startswith("-") or any(ch.isspace() for ch in t):
        raise ZcError.single(
            code="E0001",
            message=f"invalid `--target` triple `{target}`",
            exit_code=EXIT_CLI_IO,
        )
    t_low = t.lower()
    eff_os = target_os
    eff_arch = target_arch
    if eff_os == "auto":
        if any(k in t_low for k in ("windows", "mingw", "msvc")):
            eff_os = "windows"
        elif any(k in t_low for k in ("macos", "darwin")):
            eff_os = "macos"
        elif "linux" in t_low:
            eff_os = "linux"
    if eff_arch == "auto":
        if t_low.startswith(("aarch64", "arm64")):
            eff_arch = "aarch64"
        elif t_low.startswith(("x86_64", "amd64")):
            eff_arch = "x86_64"
    return eff_os, eff_arch


def detect_archiver(compiler: str, *, flto: bool = False) -> str:
    """Detect static library archiver, preferring LTO-aware `gcc-ar`/`llvm-ar` when `flto` is enabled."""
    candidates: List[str] = []
    if flto:
        cc_stem = Path(compiler).stem.lower()
        if "clang" in cc_stem:
            candidates.append("llvm-ar")
        elif "gcc" in cc_stem or cc_stem == "cc":
            candidates.append("gcc-ar")
    candidates.append("ar")
    for cand in candidates:
        found = shutil.which(cand)
        if found is not None:
            return found
    raise ZcError.single(
        code="E6002",
        message="archiver `ar` not found in PATH for `.a` static library output",
        exit_code=EXIT_C11_BACKEND,
    )


def link_libs_for_compiler(compiler: str, *, target: Optional[str] = None) -> List[str]:
    """Return platform/compiler link flags (`-lpthread`, `-lm`) for GCC/Clang/Zig/CompCert."""
    if target is not None and target.strip():
        t_low = target.strip().lower()
        if "msvc" in t_low:
            return []
        if "windows" in t_low or "mingw" in t_low:
            return ["-lm"]
        if "linux" in t_low:
            return ["-Wl,--as-needed", "-lpthread", "-lm"]
        return ["-lpthread", "-lm"]
    cc_stem = Path(compiler).stem.lower()
    if cc_stem in ("cl", "clang-cl"):
        return []
    if sys.platform.startswith("linux") and cc_stem != "ccomp":
        return ["-Wl,--as-needed", "-lpthread", "-lm"]
    return ["-lpthread", "-lm"]


def dedupe_paths_canonical(paths: Sequence[str]) -> List[str]:
    """Deduplicate file paths by canonical resolved Path preserving first-occurrence order."""
    out: List[str] = []
    seen: Set[Path] = set()
    for p in paths:
        canon = Path(p).resolve()
        if canon not in seen:
            seen.add(canon)
            out.append(p)
    return out


def dedupe_link_libs_last(libs: Sequence[str]) -> List[str]:
    """Normalize (`-lfoo` -> `foo`) and deduplicate link libraries preserving last-occurrence order."""
    normalized: List[str] = []
    for raw in libs:
        item = raw.strip()
        if not item:
            continue
        if item.startswith("-l") and len(item) > 2:
            item = item[2:]
        normalized.append(item)
    seen: Set[str] = set()
    rev_out: List[str] = []
    for item in reversed(normalized):
        if item not in seen:
            seen.add(item)
            rev_out.append(item)
    rev_out.reverse()
    return rev_out


def _is_shared_lib_path(p: Path) -> bool:
    name_l = p.name.lower()
    suf_l = p.suffix.lower()
    return suf_l in (".so", ".dylib", ".dll") or ".so." in name_l


def partition_link_inputs(inputs: Sequence[str]) -> Tuple[List[str], List[str], List[str]]:
    """Partition extra C/linker inputs into `(sources_and_objs, static_archives, shared_libs)`."""
    sources_and_objs: List[str] = []
    seen_src: Set[Path] = set()
    raw_archives: List[str] = []
    raw_shared: List[str] = []

    for inp in inputs:
        p = Path(inp)
        suf = p.suffix.lower()
        if suf in (".a", ".lib"):
            raw_archives.append(inp)
        elif _is_shared_lib_path(p):
            raw_shared.append(inp)
        else:
            canon = p.resolve()
            if canon not in seen_src:
                seen_src.add(canon)
                sources_and_objs.append(inp)

    def _dedupe_last_paths(items: Sequence[str]) -> List[str]:
        seen: Set[Path] = set()
        rev: List[str] = []
        for it in reversed(items):
            c = Path(it).resolve()
            if c not in seen:
                seen.add(c)
                rev.append(it)
        rev.reverse()
        return rev

    return (
        sources_and_objs,
        _dedupe_last_paths(raw_archives),
        _dedupe_last_paths(raw_shared),
    )


def build_linker_tail_args(
    static_archives: Sequence[str],
    shared_libs: Sequence[str],
    lib_dirs: Sequence[str],
    libs: Sequence[str],
    compiler: str,
    *,
    platform_name: Optional[str] = None,
) -> List[str]:
    """Emit hardened linker tail args: `.a` archives (GNU `--start-group` if 2+ on Linux), shared libs, `-L`, deduped `-l`."""
    tail: List[str] = []
    cc_stem = Path(compiler).stem.lower()
    plat = (platform_name if platform_name is not None else sys.platform).lower()
    use_gnu_group = (
        len(static_archives) >= 2
        and plat.startswith("linux")
        and cc_stem not in ("cl", "clang-cl")
    )
    if use_gnu_group:
        tail.append("-Wl,--start-group")
        tail.extend(static_archives)
        tail.append("-Wl,--end-group")
    else:
        tail.extend(static_archives)

    tail.extend(shared_libs)

    deduped_libs = dedupe_link_libs_last(libs)
    if cc_stem in ("cl", "clang-cl"):
        for lb in deduped_libs:
            tail.append(lb if lb.lower().endswith(".lib") else f"{lb}.lib")
        seen_ld: Set[str] = set()
        libpath_args: List[str] = []
        for ld in lib_dirs:
            if ld not in seen_ld:
                seen_ld.add(ld)
                libpath_args.append(f"/LIBPATH:{ld}")
        if libpath_args:
            tail.append("/link")
            tail.extend(libpath_args)
        return tail

    seen_ld = set()
    for ld in lib_dirs:
        if ld not in seen_ld:
            seen_ld.add(ld)
            tail.extend(["-L", ld])

    for lb in deduped_libs:
        tail.append(lb if lb.startswith("-Wl,") else f"-l{lb}")
    return tail


def probe_tsan_supported(cc: str) -> bool:
    """Probe whether `-fsanitize=thread` compiles and links on this host."""
    with tempfile.TemporaryDirectory(prefix="zclang_tsan_") as td:
        src = Path(td) / "probe.c"
        exe = Path(td) / "probe"
        src.write_text("int main(void) { return 0; }\n", encoding="utf-8")
        proc = subprocess.run(
            [cc, "-std=c11", "-fsanitize=thread", str(src), "-o", str(exe), "-lpthread"],
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
        )
        return proc.returncode == 0


def probe_stack_usage_flag(
    cc: str,
    max_bytes: int = 32768,
    *,
    runner: Callable[..., subprocess.CompletedProcess[str]] = subprocess.run,
) -> Optional[str]:
    """Probe compiler support for `-Wstack-usage=<N>` (GCC) vs `-Wframe-larger-than=<N>` (Clang/llvm-mingw)."""
    with tempfile.TemporaryDirectory(prefix="zclang_stackflag_") as td:
        src = Path(td) / "probe.c"
        obj = Path(td) / "probe.o"
        src.write_text("int main(void) { return 0; }\n", encoding="utf-8")
        for flag in (f"-Wstack-usage={max_bytes}", f"-Wframe-larger-than={max_bytes}"):
            proc = runner(
                [cc, "-std=c11", "-O2", "-Werror", flag, "-c", str(src), "-o", str(obj)],
                stdout=subprocess.PIPE,
                stderr=subprocess.PIPE,
                text=True,
            )
            if proc.returncode == 0:
                return flag
    return None


def probe_ubasan_supported(
    cc: str,
    *,
    runner: Callable[..., subprocess.CompletedProcess[str]] = subprocess.run,
) -> bool:
    """Probe whether `-fsanitize=undefined,address` compiles and links on this host toolchain."""
    with tempfile.TemporaryDirectory(prefix="zclang_ubasan_") as td:
        src = Path(td) / "probe.c"
        exe = Path(td) / "probe"
        src.write_text("int main(void) { return 0; }\n", encoding="utf-8")
        cmd = [
            cc,
            "-std=c11",
            "-g",
            "-fsanitize=undefined,address",
            "-fno-sanitize-recover=all",
            "-Wpedantic",
            str(src),
            "-o",
            str(exe),
        ] + link_libs_for_compiler(cc)
        proc = runner(
            cmd,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
        )
        return proc.returncode == 0


def resolve_imports(
    prog: Program,
    filename: str = "<input>",
    *,
    include_dirs: Sequence[str] = (),
) -> Program:
    """Resolve top-level `import \"path.zc\";` declarations recursively with deduplication & cycle detection."""
    _load_compiler_imports()
    if not any(isinstance(it, ImportDecl) for it in prog.items):
        return prog

    merged: List[TopItem] = []
    loaded: Set[Path] = set()
    stack: List[Path] = []

    is_virtual = filename.startswith("<") and filename.endswith(">")
    if is_virtual:
        root_dir = Path.cwd().resolve()
        root_key: Optional[Path] = None
    else:
        root_key = Path(filename).resolve()
        root_dir = root_key.parent
        stack.append(root_key)

    stdlib_dir = _repo_stdlib_dir()

    def _find_import_path(rel_path: str, cur_dir: Path) -> Optional[Path]:
        candidates = [rel_path]
        if not rel_path.endswith(".zc"):
            candidates.append(f"{rel_path}.zc")
        for rel in candidates:
            cand = (cur_dir / rel).resolve()
            if cand.is_file():
                return cand
            for inc in include_dirs:
                cand_inc = (Path(inc) / rel).resolve()
                if cand_inc.is_file():
                    return cand_inc
            if stdlib_dir.is_dir():
                cand_std = (stdlib_dir / rel).resolve()
                if cand_std.is_file():
                    return cand_std
        return None

    def _process(cur_prog: Program, cur_dir: Path) -> None:
        for item in cur_prog.items:
            if isinstance(item, ImportDecl):
                target = _find_import_path(item.path, cur_dir)
                if target is None:
                    expected_p = (cur_dir / item.path).resolve()
                    raise ZcError.single(
                        code="E0002",
                        message=f"cannot find imported module `{item.path}` (looked at `{expected_p}`)",
                        span=item.span,
                        exit_code=EXIT_CLI_IO,
                    )
                if target in stack:
                    chain = " -> ".join(p.name for p in (*stack, target))
                    raise ZcError.single(
                        code="E1009",
                        message=f"circular import detected: `{chain}`",
                        span=item.span,
                    )
                if target in loaded:
                    continue
                try:
                    imp_src = target.read_text(encoding="utf-8")
                except OSError as exc:
                    raise ZcError.single(
                        code="E0002",
                        message=f"cannot read imported module `{target}`: {exc}",
                        span=item.span,
                        exit_code=EXIT_CLI_IO,
                    ) from exc
                imp_prog = parse_source(imp_src, filename=str(target))
                stack.append(target)
                _process(imp_prog, target.parent)
                stack.pop()
                loaded.add(target)
            else:
                merged.append(item)

    _process(prog, root_dir)
    if root_key is not None:
        stack.pop()
        loaded.add(root_key)
    return Program(items=tuple(merged), span=prog.span)


def build_analysis_json(
    filename: str,
    tc: TypeCheckResult,
    qr: QttRegionReport,
    sc: StorageColorReport,
    aara: AaraCertificateReport,
) -> Dict[str, Any]:
    """Build deterministic analysis report JSON dictionary for `--dump-analysis`."""
    _ = tc
    regions_dict: Dict[str, Any] = {}
    for fn_name, fn_qr in sorted(qr.functions.items()):
        regions_dict[fn_name] = {
            "max_region_depth": fn_qr.max_region_depth,
            "intervals": [
                {
                    "var_id": iv.var_id,
                    "name": iv.name,
                    "mult": iv.mult.value,
                    "is_mut": iv.is_mut,
                    "region_depth": iv.region_depth,
                    "birth": iv.birth,
                    "death": iv.death,
                    "hoisted_to_caller": iv.hoisted_to_caller,
                    "storage_hint": iv.storage_hint,
                    "is_fifo": iv.is_fifo,
                    "is_chan": iv.is_chan,
                    "is_closure": iv.is_closure,
                }
                for iv in fn_qr.intervals
            ],
            "fbip_candidates": [
                {
                    "match_expr_id": c.match_expr_id,
                    "scrutinee_name": c.scrutinee_name,
                    "scrutinee_mult": c.scrutinee_mult.value,
                    "is_unique": c.is_unique,
                    "enum_name": c.enum_name,
                }
                for c in fn_qr.fbip_candidates
            ],
            "parallel_checks": [
                {
                    "expr_id": p.expr_id,
                    "d_ro": p.d_ro,
                    "shared_names": list(p.shared_names),
                    "chan_modes": dict(p.chan_modes),
                }
                for p in fn_qr.parallel_checks
            ],
        }
    return {
        "file": filename,
        "regions": regions_dict,
        "storage": sc.to_json_dict(),
        "aara": aara.to_json_dict(),
    }


def simd_and_march_flags(
    march: Optional[str] = None,
    simd: str = "auto",
    *,
    arch: Optional[str] = None,
) -> List[str]:
    """Return C11 compiler target/SIMD flags for `--march` and `--simd`."""
    flags: List[str] = []
    if march is not None:
        m = march.strip()
        if not m or m.startswith("-") or any(ch.isspace() for ch in m):
            raise ZcError.single(
                code="E0001",
                message=f"invalid `--march` target `{march}`",
                exit_code=EXIT_CLI_IO,
            )
        flags.append(f"-march={m}")

    if simd == "auto":
        return flags
    if simd == "scalar":
        flags.append("-DZC_RT_FORCE_SCALAR_SIMD")
        return flags
    if simd == "sse2":
        flags.append("-msse2")
        return flags
    if simd == "ssse3":
        flags.append("-mssse3")
        return flags
    if simd == "avx2":
        flags.extend(["-mavx2", "-mfma"])
        return flags
    if simd == "avx512":
        flags.extend(["-mavx512f", "-mavx512bw", "-mavx512vl", "-mfma"])
        return flags
    if simd == "neon":
        cur_arch = (arch if arch is not None else platform.machine()).lower()
        if cur_arch.startswith("arm") and "64" not in cur_arch:
            flags.append("-mfpu=neon")
        return flags
    raise ZcError.single(
        code="E0001",
        message=f"unknown `--simd` mode `{simd}`",
        exit_code=EXIT_CLI_IO,
    )


def _sanitizer_flags(mode: str, cc: str) -> List[str]:
    if mode == "none":
        return []
    if mode == "ubsan":
        return ["-g", "-fsanitize=undefined", "-fno-sanitize-recover=all", "-Wpedantic"]
    if mode == "asan":
        return ["-g", "-fsanitize=address", "-fno-sanitize-recover=all"]
    if mode == "ubasan":
        return [
            "-g",
            "-fsanitize=undefined,address",
            "-fno-sanitize-recover=all",
            "-Wpedantic",
        ]
    if mode == "tsan":
        if not probe_tsan_supported(cc):
            raise ZcError.single(
                code="E6002",
                message="ThreadSanitizer (`-fsanitize=thread` / libtsan) is not available on this host",
            )
        return ["-g", "-fsanitize=thread"]
    raise ZcError.single(
        code="E0001",
        message=f"unknown sanitizer mode `{mode}`",
    )


def _platform_name_for_target(target: Optional[str]) -> str:
    if target is not None and target.strip():
        t_low = target.strip().lower()
        if any(k in t_low for k in ("windows", "mingw", "msvc")):
            return "win32"
        if any(k in t_low for k in ("macos", "darwin")):
            return "darwin"
        if "linux" in t_low:
            return "linux"
    return sys.platform


def build_cc_compile_flags(
    *,
    cc: str = "auto",
    backend: str = "auto",
    target: Optional[str] = None,
    opt: str = "O3",
    tiny: bool = False,
    debug_lines: bool = False,
    flto: bool = False,
    fast_math: bool = False,
    extra_cflags: Sequence[str] = (),
    march: Optional[str] = None,
    simd: str = "auto",
    sanitize: str = "none",
    include_dirs: Sequence[str] = (),
    defines: Sequence[str] = (),
    csrc_dir: Optional[Path] = None,
    resolve_in_path: bool = True,
    msvc_sdk_dirs: Optional[Mapping[str, Any]] = None,
) -> Tuple[str, List[str], str, List[str]]:
    """Build `(cc_kind, cc_prefix, eff_backend, compile_flags)` for GCC, Clang, `clang-cl`, `cl`, `zig cc`, or CompCert."""
    cc_kind, cc_prefix, eff_backend = resolve_cc_kind_and_prefix(
        cc, backend=backend, target=target, resolve_in_path=resolve_in_path
    )
    eff_csrc = csrc_dir if csrc_dir is not None else _repo_csrc_dir()
    eff_target = target.strip() if target is not None and target.strip() else None
    if eff_target is not None:
        if eff_target.startswith("-") or any(ch.isspace() for ch in eff_target):
            raise ZcError.single(
                code="E0001",
                message=f"invalid `--target` triple `{target}`",
                exit_code=EXIT_CLI_IO,
            )

    flags: List[str] = []
    if eff_backend == "compcert":
        if eff_target is not None:
            raise ZcError.single(
                code="E0001",
                message=(
                    f"cross-compilation `--target {eff_target}` is not supported with `--backend compcert` (`ccomp`); "
                    "use `--cc zig` or `--cc clang`"
                ),
                exit_code=EXIT_CLI_IO,
            )
        compcert_opt = "O1" if tiny else ("O2" if opt == "O3" else opt)
        flags.extend(
            [
                f"-{compcert_opt}",
                "-Wall",
                "-fstruct-passing",
                "-UNDEBUG",
                f"-I{eff_csrc}",
            ]
        )
        if debug_lines:
            flags.append("-g")
        if simd == "scalar":
            flags.append("-DZC_RT_FORCE_SCALAR_SIMD")
        for inc in include_dirs:
            flags.extend(["-I", str(inc)])
        for d_flag in defines:
            flags.append(f"-D{d_flag}")
        return cc_kind, cc_prefix, eff_backend, flags

    if is_cl_compiler(cc_kind):
        if eff_target is not None:
            if cc_kind == "clang-cl":
                flags.append(f"--target={eff_target}")
            elif not is_msvc_target(eff_target):
                raise ZcError.single(
                    code="E0001",
                    message=(
                        f"cross-compilation `--target {eff_target}` requires `--cc zig` or `--cc clang` "
                        f"(not supported with `{cc_kind}`)"
                    ),
                    exit_code=EXIT_CLI_IO,
                )
        cl_opt_map = {"O0": "/Od", "O1": "/O1", "O2": "/O2", "O3": "/O2"}
        cl_opt = "/O1" if tiny else cl_opt_map.get(opt, "/O2")
        flags.extend(
            [
                "/nologo",
                "/std:c11",
                cl_opt,
                "/UNDEBUG",
                f"/I{eff_csrc}",
            ]
        )
        if tiny:
            flags.extend(["/Gw", "/Gy"])
        if debug_lines:
            flags.append("/Zi")
        if flto:
            flags.append("/GL")
        if fast_math:
            flags.append("/fp:fast")
        if simd == "scalar":
            flags.append("/DZC_RT_FORCE_SCALAR_SIMD")
        elif simd == "avx2":
            flags.append("/arch:AVX2")
        elif simd == "avx512":
            flags.append("/arch:AVX512")
        for cf in extra_cflags:
            cf_s = str(cf).strip()
            if not cf_s or any(ch.isspace() for ch in cf_s) or not (cf_s.startswith("-") or cf_s.startswith("/")):
                raise ZcError.single(
                    code="E0001",
                    message=f"invalid `--cflag` value `{cf}` (must be a single `-flag` or `/flag` token without whitespace)",
                    exit_code=EXIT_CLI_IO,
                )
            flags.append(cf_s)
        for inc in include_dirs:
            flags.append(f"/I{inc}")
        sdk_info = (
            msvc_sdk_dirs
            if msvc_sdk_dirs is not None
            else (
                discover_msvc_sdk_dirs(target=eff_target)
                if not os.environ.get("INCLUDE", "").strip()
                else None
            )
        )
        if sdk_info is not None:
            for sdk_inc in sdk_info.get("include_dirs", ()):
                tok = f"/I{sdk_inc}"
                if tok not in flags:
                    flags.append(tok)
        for d_flag in defines:
            flags.append(f"/D{d_flag}")
        return cc_kind, cc_prefix, eff_backend, flags

    if eff_target is not None:
        if cc_kind == "zig":
            flags.extend(["-target", normalize_zig_target(eff_target)])
        elif cc_kind == "clang":
            flags.append(f"--target={eff_target}")
        else:
            raise ZcError.single(
                code="E0001",
                message=(
                    f"cross-compilation `--target {eff_target}` requires `--cc zig` or `--cc clang` "
                    f"(not supported with `{cc_kind}`)"
                ),
                exit_code=EXIT_CLI_IO,
            )
    eff_opt = "Os" if tiny else opt
    flags.extend(
        [
            "-std=c11",
            f"-{eff_opt}",
            "-Wall",
            "-Wextra",
            "-Werror",
            "-Wno-type-limits",
            "-Wno-psabi",
            "-UNDEBUG",
            f"-I{eff_csrc}",
        ]
    )
    if tiny or (cc_kind in ("gcc", "clang", "zig") and eff_opt != "O0"):
        flags.extend(["-ffunction-sections", "-fdata-sections"])
    if cc_kind in ("gcc", "clang", "zig") and eff_opt != "O0":
        # ZC follows exact non-trapping IEEE-754 semantics (like Rust/LLVM/Zig:
        # no <fenv.h> hardware FP traps and no <math.h> errno side effects).
        # Bit-identical IEEE-754 rounding/NaN/Inf/signed-zero, while unlocking
        # GCC/Clang SIMD if-conversion on FP comparisons and hardware sqrt.
        flags.extend(["-fno-trapping-math", "-fno-math-errno"])
        if not debug_lines and sanitize == "none":
            flags.extend(["-fno-asynchronous-unwind-tables", "-fno-unwind-tables", "-fmerge-all-constants"])
        if eff_opt == "O3" and not tiny:
            flags.append("-funroll-loops")
            if cc_kind == "gcc":
                flags.append("-fvect-cost-model=unlimited")
    if debug_lines:
        flags.append("-g")
    if flto:
        flags.append("-flto")
    if fast_math:
        flags.append("-ffast-math")
        if "-fno-math-errno" not in flags:
            flags.append("-fno-math-errno")
    for cf in extra_cflags:
        cf_s = str(cf).strip()
        if not cf_s or any(ch.isspace() for ch in cf_s) or not cf_s.startswith("-"):
            raise ZcError.single(
                code="E0001",
                message=f"invalid `--cflag` value `{cf}` (must be a single `-flag` token without whitespace)",
                exit_code=EXIT_CLI_IO,
            )
        flags.append(cf_s)
    # Strip incompatible host `-march=native` when cross-compiling with `--target`
    eff_march = None if (eff_target is not None and march is not None and march.strip() == "native") else march
    flags.extend(simd_and_march_flags(march=eff_march, simd=simd))
    san_flags = _sanitizer_flags(sanitize, cc_prefix[0])
    for sf in san_flags:
        if sf not in flags:
            flags.append(sf)

    for inc in include_dirs:
        flags.extend(["-I", str(inc)])

    # Auto-inject discovered MSVC / Windows SDK include dirs as `-isystem` for `zig cc` & `clang` targeting MSVC
    if cc_kind in ("zig", "clang") and is_msvc_target(eff_target):
        sdk_info = (
            msvc_sdk_dirs
            if msvc_sdk_dirs is not None
            else discover_msvc_sdk_dirs(target=eff_target)
        )
        for sdk_inc in sdk_info.get("include_dirs", ()):
            flags.extend(["-isystem", str(sdk_inc)])

    for d_flag in defines:
        flags.append(f"-D{d_flag}")
    return cc_kind, cc_prefix, eff_backend, flags


def build_cc_command(
    c_inputs: Sequence[str],
    output_path: str,
    *,
    cc: str = "auto",
    backend: str = "auto",
    target: Optional[str] = None,
    opt: str = "O3",
    tiny: bool = False,
    debug_lines: bool = False,
    flto: bool = False,
    fast_math: bool = False,
    extra_cflags: Sequence[str] = (),
    march: Optional[str] = None,
    simd: str = "auto",
    sanitize: str = "none",
    include_dirs: Sequence[str] = (),
    defines: Sequence[str] = (),
    emit_lib: bool = False,
    compile_only: bool = False,
    static_archives: Sequence[str] = (),
    shared_libs: Sequence[str] = (),
    lib_dirs: Sequence[str] = (),
    libs: Sequence[str] = (),
    csrc_dir: Optional[Path] = None,
    resolve_in_path: bool = True,
    msvc_sdk_dirs: Optional[Mapping[str, Any]] = None,
) -> List[str]:
    """Assemble exact C compiler invocation argv for `gcc`, `clang`, `clang-cl`, `cl`, `zig cc`, or CompCert."""
    cc_kind, cc_prefix, eff_backend, compile_flags = build_cc_compile_flags(
        cc=cc,
        backend=backend,
        target=target,
        opt=opt,
        tiny=tiny,
        debug_lines=debug_lines,
        flto=flto,
        fast_math=fast_math,
        extra_cflags=extra_cflags,
        march=march,
        simd=simd,
        sanitize=sanitize,
        include_dirs=include_dirs,
        defines=defines,
        csrc_dir=csrc_dir,
        resolve_in_path=resolve_in_path,
        msvc_sdk_dirs=msvc_sdk_dirs,
    )
    if is_cl_compiler(cc_kind):
        if compile_only:
            cmd_cl: List[str] = [*cc_prefix, *compile_flags, "/c"]
            cmd_cl.extend(str(p) for p in c_inputs)
            cmd_cl.append(f"/Fo{output_path}")
            return cmd_cl
        cmd_cl = [*cc_prefix, *compile_flags]
        if emit_lib:
            cmd_cl.append("/LD")
        cmd_cl.extend(str(p) for p in c_inputs)
        cmd_cl.append(f"/Fe{output_path}")
        tail_cl = build_linker_tail_args(
            static_archives=static_archives,
            shared_libs=shared_libs,
            lib_dirs=lib_dirs,
            libs=[*libs, *link_libs_for_compiler(cc_prefix[0], target=target)],
            compiler=cc_prefix[0],
            platform_name="win32",
        )
        if tiny or opt.upper() in ("O2", "O3"):
            if "/link" not in tail_cl:
                tail_cl.append("/link")
            tail_cl.extend(["/OPT:REF", "/OPT:ICF"])
        cmd_cl.extend(tail_cl)
        return cmd_cl

    cmd: List[str] = [*cc_prefix, *compile_flags]
    if compile_only:
        cmd.append("-c")
        cmd.extend(str(p) for p in c_inputs)
        cmd.extend(["-o", str(output_path)])
        return cmd

    eff_plat = _platform_name_for_target(target)
    if opt.upper() in ("O2", "O3") and cc_kind in ("gcc", "clang") and not emit_lib and eff_plat == "linux":
        cmd.append("-fno-plt")
    if emit_lib:
        if eff_plat != "win32" and eff_backend != "compcert":
            cmd.append("-fPIC")
        cmd.append("-shared")
    cmd.extend(str(p) for p in c_inputs)
    cmd.extend(["-o", str(output_path)])
    can_gc_sections = (
        eff_backend != "compcert"
        and not is_cl_compiler(cc_kind)
        and "tcc" not in cc_kind.lower()
        and not compile_only
    )
    if can_gc_sections and (tiny or (not emit_lib and sanitize in ("none", "ubsan"))):
        if eff_plat == "darwin":
            cmd.append("-Wl,-dead_strip")
        else:
            cmd.append("-Wl,--gc-sections")
            if eff_plat != "win32":
                cmd.append("-Wl,--as-needed")
    if (
        eff_plat.startswith("linux")
        and eff_backend != "compcert"
        and not compile_only
        and any(
            fl in ("-fuse-ld=lld", "-fuse-ld=mold")
            or fl.endswith(("/ld.lld", "/mold"))
            for fl in compile_flags
        )
    ):
        cmd.append("-Wl,-z,rodynamic")
    if tiny and eff_backend != "compcert" and eff_plat != "darwin":
        if not debug_lines and sanitize == "none":
            cmd.append("-s")
    cmd.extend(
        build_linker_tail_args(
            static_archives=static_archives,
            shared_libs=shared_libs,
            lib_dirs=lib_dirs,
            libs=[*libs, *link_libs_for_compiler(cc_prefix[0], target=target)],
            compiler=cc_prefix[0],
            platform_name=eff_plat,
        )
    )
    return cmd


_CACHEABLE_RT_SHIM_NAMES = frozenset({"zclang_std_shim.c", "zclang_ffi_helpers.c"})
_RT_LOCAL_INCLUDE_RE = re.compile(rb'^\s*#\s*include\s*"([^"]+)"', re.MULTILINE)


def _resolve_rt_cache_dir() -> Optional[Path]:
    """Return writable `.zc-cache/rt/` directory for cached runtime shim objects."""
    candidates: List[Path] = []
    env_dir = os.environ.get("ZC_RT_CACHE_DIR", "").strip()
    if env_dir:
        candidates.append(Path(env_dir).expanduser())
    else:
        candidates.append(resolve_zc_home() / ".zc-cache" / "rt")
    uid_tag = str(os.getuid()) if hasattr(os, "getuid") else "user"
    candidates.append(Path(tempfile.gettempdir()) / f"zc_rt_cache_{uid_tag}")
    for cand in candidates:
        try:
            cand.mkdir(parents=True, exist_ok=True)
            return cand
        except OSError:
            continue
    return None


def _collect_rt_header_deps(
    src_path: Path,
    src_bytes: bytes,
    search_dirs: Sequence[Path],
) -> List[Tuple[str, bytes]]:
    """Collect transitively `#include "..."`-ed local headers deterministically for cache hashing."""
    found: Dict[str, bytes] = {}
    visited: Set[Path] = {src_path.resolve()}
    queue: List[Tuple[Path, bytes]] = [(src_path.parent, src_bytes)]
    while queue:
        cur_dir, content = queue.pop()
        for m in _RT_LOCAL_INCLUDE_RE.finditer(content):
            try:
                inc_name = m.group(1).decode("utf-8", errors="strict")
            except UnicodeDecodeError:
                continue
            for base in (cur_dir, *search_dirs):
                cand = base / inc_name
                if cand.is_file():
                    resolved = cand.resolve()
                    if resolved not in visited:
                        visited.add(resolved)
                        try:
                            h_bytes = resolved.read_bytes()
                        except OSError:
                            break
                        found[resolved.as_posix()] = h_bytes
                        queue.append((resolved.parent, h_bytes))
                    break
    return sorted(found.items(), key=lambda kv: kv[0])


def _strip_linker_only_flags(flags: Sequence[str]) -> List[str]:
    """Remove linker-only flags (`-Wl,...`, `-Xlinker`, `-s`) before compiling a `-c` object."""
    out: List[str] = []
    it = iter(flags)
    for tok in it:
        if tok == "-Xlinker":
            next(it, None)
            continue
        if tok.startswith("-Wl,") or tok in ("-s", "/link"):
            continue
        out.append(tok)
    return out


def _get_or_compile_cached_rt_obj(
    src_path: Path,
    *,
    csrc_dir: Path,
    include_dirs: Sequence[str],
    cc_kind: str,
    cc_prefix: Sequence[str],
    eff_backend: str,
    compile_flags: Sequence[str],
    target: Optional[str],
    for_shared_lib: bool,
) -> Optional[str]:
    """Return path to cached compiled `.o`/`.obj` for a runtime shim C file, compiling atomically on miss."""
    if src_path.name not in _CACHEABLE_RT_SHIM_NAMES:
        return None
    try:
        resolved_src = src_path.resolve()
        resolved_csrc = csrc_dir.resolve()
    except OSError:
        return None
    if resolved_src.parent != resolved_csrc or not resolved_src.is_file():
        return None

    cache_dir = _resolve_rt_cache_dir()
    if cache_dir is None:
        return None

    try:
        src_bytes = resolved_src.read_bytes()
    except OSError:
        return None

    shim_flags = _strip_linker_only_flags(compile_flags)
    eff_plat = _platform_name_for_target(target)
    if for_shared_lib and eff_plat != "win32" and eff_backend != "compcert" and not is_cl_compiler(cc_kind):
        if "-fPIC" not in shim_flags:
            shim_flags.append("-fPIC")
    if eff_backend != "compcert" and not is_cl_compiler(cc_kind) and "tcc" not in cc_kind.lower():
        if "-ffunction-sections" not in shim_flags:
            shim_flags.append("-ffunction-sections")
        if "-fdata-sections" not in shim_flags:
            shim_flags.append("-fdata-sections")
    elif is_cl_compiler(cc_kind):
        if "/Gy" not in shim_flags:
            shim_flags.append("/Gy")
        if "/Gw" not in shim_flags:
            shim_flags.append("/Gw")

    search_dirs: List[Path] = [resolved_csrc, *(Path(d) for d in include_dirs)]
    header_deps = _collect_rt_header_deps(resolved_src, src_bytes, search_dirs)

    h = hashlib.sha256()
    h.update(b"zc-rt-obj-v1\0")
    h.update(cc_kind.encode("utf-8") + b"\0")
    h.update(eff_backend.encode("utf-8") + b"\0")
    h.update((target or "").encode("utf-8") + b"\0")
    for tok in cc_prefix:
        h.update(str(tok).encode("utf-8") + b"\0")
    if cc_prefix:
        cc_exe = Path(cc_prefix[0])
        try:
            st = cc_exe.stat()
            h.update(f"{st.st_size}:{st.st_mtime_ns}\0".encode("utf-8"))
        except OSError:
            pass
    for fl in shim_flags:
        h.update(str(fl).encode("utf-8") + b"\0")
    h.update(resolved_src.name.encode("utf-8") + b"\0")
    h.update(src_bytes)
    for h_path, h_bytes in header_deps:
        h.update(b"\0H:" + h_path.encode("utf-8") + b"\0")
        h.update(h_bytes)
    digest = h.hexdigest()[:24]

    obj_ext = ".obj" if (is_cl_compiler(cc_kind) or is_msvc_target(target)) else ".o"
    cached_obj = cache_dir / f"{resolved_src.stem}_{digest}{obj_ext}"
    try:
        if cached_obj.is_file() and cached_obj.stat().st_size > 0:
            return str(cached_obj)
    except OSError:
        pass

    tmp_obj = cache_dir / f".{resolved_src.stem}_{digest}_{os.getpid()}_{threading.get_ident()}.tmp{obj_ext}"
    cmd = build_cc_compile_obj_command(
        cc_kind, cc_prefix, shim_flags, str(resolved_src), str(tmp_obj)
    )
    proc = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
    if proc.returncode != 0:
        try:
            tmp_obj.unlink(missing_ok=True)
        except OSError:
            pass
        err_msg = (proc.stderr or proc.stdout or "").strip()
        _raise_backend_compile_error(
            " ".join(cc_prefix),
            cc_kind,
            proc.returncode,
            err_msg,
            target=target,
            context_file=str(resolved_src),
        )
    try:
        os.replace(tmp_obj, cached_obj)
    except OSError:
        try:
            tmp_obj.unlink(missing_ok=True)
        except OSError:
            pass
        if cached_obj.is_file() and cached_obj.stat().st_size > 0:
            return str(cached_obj)
        return None
    return str(cached_obj)


def _resolve_cached_rt_inputs(
    src_and_objs: Sequence[str],
    *,
    csrc_dir: Path,
    include_dirs: Sequence[str],
    cc_kind: str,
    cc_prefix: Sequence[str],
    eff_backend: str,
    compile_flags: Sequence[str],
    target: Optional[str],
    for_shared_lib: bool,
) -> List[str]:
    """Replace cacheable runtime shim `.c` inputs with their cached `.o`/`.obj` objects."""
    resolved: List[str] = []
    for item in src_and_objs:
        p = Path(item)
        if p.suffix.lower() == ".c" and p.name in _CACHEABLE_RT_SHIM_NAMES:
            cached = _get_or_compile_cached_rt_obj(
                p,
                csrc_dir=csrc_dir,
                include_dirs=include_dirs,
                cc_kind=cc_kind,
                cc_prefix=cc_prefix,
                eff_backend=eff_backend,
                compile_flags=compile_flags,
                target=target,
                for_shared_lib=for_shared_lib,
            )
            if cached is not None:
                resolved.append(cached)
                continue
        resolved.append(str(item))
    return resolved


def plan_emit_lib_commands(
    main_c_path: str,
    output_path: str,
    *,
    extra_c_files: Sequence[str] = (),
    cc: str = "auto",
    backend: str = "auto",
    target: Optional[str] = None,
    opt: str = "O3",
    tiny: bool = False,
    debug_lines: bool = False,
    flto: bool = False,
    fast_math: bool = False,
    extra_cflags: Sequence[str] = (),
    march: Optional[str] = None,
    simd: str = "auto",
    sanitize: str = "none",
    include_dirs: Sequence[str] = (),
    defines: Sequence[str] = (),
    lib_dirs: Sequence[str] = (),
    libs: Sequence[str] = (),
    csrc_dir: Optional[Path] = None,
    resolve_in_path: bool = False,
    obj_dir: Optional[Path] = None,
    msvc_sdk_dirs: Optional[Mapping[str, Any]] = None,
) -> Dict[str, Any]:
    """Plan exact compile + archive (or compile-only / shared-link) commands for `--emit-lib`.

    Returns a dictionary with keys:
    - `mode`: `"coff_lib"` | `"posix_a"` | `"obj"` | `"shared"`
    - `compile_cmds`: `List[List[str]]`
    - `archive_cmd`: `Optional[List[str]]`
    - `cc_kind`: `str`
    """
    cc_kind, cc_prefix, _eff_be, compile_flags = build_cc_compile_flags(
        cc=cc,
        backend=backend,
        target=target,
        opt=opt,
        tiny=tiny,
        debug_lines=debug_lines,
        flto=flto,
        fast_math=fast_math,
        extra_cflags=extra_cflags,
        march=march,
        simd=simd,
        sanitize=sanitize,
        include_dirs=include_dirs,
        defines=defines,
        csrc_dir=csrc_dir,
        resolve_in_path=resolve_in_path,
        msvc_sdk_dirs=msvc_sdk_dirs,
    )
    out_p = Path(output_path)
    out_suf = out_p.suffix.lower()
    src_and_objs, static_archives, shared_libs = partition_link_inputs(extra_c_files)

    is_coff = is_msvc_coff_lib_mode(str(out_p), target=target, cc_kind=cc_kind)
    is_posix_a = (not is_coff) and out_suf == ".a"

    if is_coff or is_posix_a:
        obj_ext = ".obj" if is_coff else ".o"
        main_obj = (
            str(obj_dir / f"{out_p.stem}{obj_ext}")
            if obj_dir is not None
            else str(out_p.with_suffix(obj_ext))
        )
        compile_cmds: List[List[str]] = [
            build_cc_compile_obj_command(cc_kind, cc_prefix, compile_flags, main_c_path, main_obj)
        ]
        ar_objs: List[str] = [main_obj]
        for idx_e, extra in enumerate(src_and_objs):
            ep = Path(extra)
            if ep.suffix.lower() in (".c", ".s"):
                e_obj = (
                    str(obj_dir / f"extra_{idx_e}_{ep.stem}{obj_ext}")
                    if obj_dir is not None
                    else str((out_p.parent if str(out_p.parent) != "" else Path(".")) / f"extra_{idx_e}_{ep.stem}{obj_ext}")
                )
                compile_cmds.append(
                    build_cc_compile_obj_command(cc_kind, cc_prefix, compile_flags, str(ep), e_obj)
                )
                ar_objs.append(e_obj)
            else:
                ar_objs.append(str(extra))

        if is_coff:
            ar_kind, ar_prefix = detect_msvc_archiver(
                compiler=cc_prefix[0],
                target=target,
                resolve_in_path=resolve_in_path,
            )
            archive_cmd = build_msvc_archive_command(ar_kind, ar_prefix, str(out_p), ar_objs)
            mode = "coff_lib"
        else:
            ar_prefix = detect_posix_archiver_argv(
                cc_prefix[0],
                flto=flto,
                resolve_in_path=resolve_in_path,
            )
            archive_cmd = [*ar_prefix, "rcs", str(out_p), *ar_objs]
            mode = "posix_a"

        return {
            "mode": mode,
            "compile_cmds": compile_cmds,
            "archive_cmd": archive_cmd,
            "cc_kind": cc_kind,
        }

    if out_suf not in (".so", ".dylib", ".dll"):
        compile_cmd = build_cc_compile_obj_command(
            cc_kind, cc_prefix, compile_flags, main_c_path, str(out_p)
        )
        return {
            "mode": "obj",
            "compile_cmds": [compile_cmd],
            "archive_cmd": None,
            "cc_kind": cc_kind,
        }

    shared_cmd = build_cc_command(
        [main_c_path, *src_and_objs],
        str(out_p),
        cc=cc,
        backend=backend,
        target=target,
        opt=opt,
        tiny=tiny,
        debug_lines=debug_lines,
        flto=flto,
        fast_math=fast_math,
        extra_cflags=extra_cflags,
        march=march,
        simd=simd,
        sanitize=sanitize,
        include_dirs=include_dirs,
        defines=defines,
        emit_lib=True,
        compile_only=False,
        static_archives=static_archives,
        shared_libs=shared_libs,
        lib_dirs=lib_dirs,
        libs=libs,
        csrc_dir=csrc_dir,
        resolve_in_path=resolve_in_path,
        msvc_sdk_dirs=msvc_sdk_dirs,
    )
    return {
        "mode": "shared",
        "compile_cmds": [shared_cmd],
        "archive_cmd": None,
        "cc_kind": cc_kind,
    }


def compile_source(
    source: str,
    *,
    filename: str = "<input>",
    out_bin: Optional[str] = None,
    emit_c_path: Optional[str] = None,
    emit_lib: bool = False,
    emit_header_path: Optional[str] = None,
    emit_cmake_dir: Optional[str] = None,
    emit_cargo_dir: Optional[str] = None,
    emit_proof_cert_path: Optional[str] = None,
    emit_lean_cert_path: Optional[str] = None,
    verify_lean_cert: bool = False,
    keep_c: bool = False,
    check_only: bool = False,
    dump_analysis: bool = False,
    print_stats: bool = False,
    cc: str = "auto",
    backend: str = "auto",
    target: Optional[str] = None,
    opt: str = "O3",
    tiny: bool = False,
    debug_lines: bool = False,
    print_cc_cmd: bool = False,
    flto: bool = False,
    fast_math: bool = False,
    extra_cflags: Sequence[str] = (),
    march: Optional[str] = None,
    simd: str = "auto",
    sanitize: str = "none",
    include_dirs: Sequence[str] = (),
    lib_dirs: Sequence[str] = (),
    libs: Sequence[str] = (),
    extra_c_files: Sequence[str] = (),
    target_os: str = "auto",
    target_arch: str = "auto",
    target_endian: str = "auto",
    cimport_preprocess: bool = False,
    strict_syntax: bool = False,
    defines: Sequence[str] = (),
    dump_fusion: bool = False,
    no_fusion: bool = False,
    dump_dbsp: bool = False,
    dump_phases: bool = False,
    contracts_mode: str = "check",
    require_proofs: bool = False,
    memcheck: bool = False,
    emit_gpu: Optional[str] = None,
    emit_gpu_dir: Optional[str] = None,
    ram_budget: Optional[int] = None,
    pgo: bool = False,
    pgo_args: str = "",
    explain_opt: bool = False,
) -> Tuple[int, Optional[str], Optional[Dict[str, Any]], List[Diagnostic]]:
    """Run all ZcLang compiler passes and optionally emit/compile C11."""
    if pgo and (emit_lib or target is not None):
        raise ZcError.single(
            code="E0001",
            message="`--pgo` requires native gcc or clang executable output (not `--emit-lib` or `--target`)",
            exit_code=EXIT_CLI_IO,
        )
    _load_compiler_imports()
    eff_target_os, eff_target_arch = infer_target_os_arch(target, target_os, target_arch)
    target_info = resolve_target_info(
        target_os=eff_target_os,
        target_arch=eff_target_arch,
        target_endian=target_endian,
    )
    # Validate backend/cc/target compatibility early
    _cc_kind_pre, _cc_prefix_pre, eff_backend = resolve_cc_kind_and_prefix(
        cc, backend=backend, target=target, resolve_in_path=False
    )
    if strict_syntax:
        _run_strict_syntax_check(source, filename)
    prog = parse_source(source, filename=filename)
    cimport_cc = detect_c_compiler(cc) if cimport_preprocess else None
    prog, cimport_inc_dirs = expand_imports_cimports_and_comptime(
        prog,
        filename=filename,
        include_dirs=include_dirs,
        stdlib_dir=_repo_stdlib_dir(),
        csrc_dir=_repo_csrc_dir(),
        target=target_info,
        cimport_preprocess=cimport_preprocess,
        cimport_cc=cimport_cc,
        cimport_defines=defines,
        strict_syntax=strict_syntax,
    )
    prog = monomorphize_program(prog)
    tc = check_program(prog)
    from zclang.ast import (
        Program as _SwarmProgram,
        SwarmInteractDef as _SwarmInteractDef,
        SwarmWireDef as _SwarmWireDef,
    )
    if any(isinstance(it, (_SwarmInteractDef, _SwarmWireDef)) for it in prog.items):
        prog = _SwarmProgram(
            items=tuple(
                it.to_fn_def() if isinstance(it, _SwarmInteractDef) else it
                for it in prog.items
                if not isinstance(it, _SwarmWireDef)
            ),
            span=prog.span,
            cimport_headers=prog.cimport_headers,
            csource_files=prog.csource_files,
            link_libs=prog.link_libs,
        )
    qr = analyze_qtt_regions(prog, tc)
    fusion_rep: Optional[LoopFusionReport] = (
        None
        if no_fusion
        else analyze_loop_fusion(prog, tc, qr, target_arch=target_info.arch)
    )
    elided_lets: Optional[Set[int]] = (
        fusion_rep.elided_let_ids if fusion_rep is not None and fusion_rep.elided_let_ids else None
    )
    sc = analyze_storage_coloring(prog, tc, qr, elided_let_ids=elided_lets)
    contract_rep = verify_contracts(
        prog,
        tc,
        strict=(contracts_mode == "strict" or require_proofs),
        require_proofs=require_proofs,
        primary_filename=filename,
    )
    aara = verify_aara_bounds(prog, tc, qr, elided_let_ids=elided_lets)
    dbsp_rep: Optional[DbspPlanReport] = (
        analyze_dbsp_views(prog, tc) if tc.incremental_views else None
    )
    phase_rep: Optional[PhaseScheduleReport] = (
        analyze_phase_schedules(prog, tc) if tc.phases else None
    )
    ram_budget_rep: Optional[RamBudgetReport] = None
    if ram_budget is not None or extract_program_ram_budgets(prog):
        ram_budget_rep = analyze_program_mem_budget(
            prog,
            tc,
            sc,
            aara,
            phase_rep=phase_rep,
            fusion_rep=fusion_rep,
            ram_budget_override=ram_budget,
            enforce=True,
        )

    warnings: List[Diagnostic] = (
        list(tc.warnings) + list(qr.warnings) + list(sc.warnings) + list(contract_rep.warnings)
    )
    analysis_dict: Optional[Dict[str, Any]] = None
    if dump_analysis:
        analysis_dict = build_analysis_json(filename, tc, qr, sc, aara)
        if fusion_rep is not None:
            analysis_dict["loop_fusion"] = fusion_rep.to_dict()
        analysis_dict["contracts"] = contract_rep.to_dict()
        if dbsp_rep is not None:
            analysis_dict["dbsp"] = dbsp_rep.to_dict()
        if phase_rep is not None:
            analysis_dict["phases"] = phase_rep.to_dict()
        if ram_budget_rep is not None:
            analysis_dict["ram_budget"] = ram_budget_rep.to_dict()

    if dump_fusion and fusion_rep is not None:
        print(json.dumps(fusion_rep.to_dict(), indent=2))

    if dump_dbsp:
        rep_d = dbsp_rep if dbsp_rep is not None else analyze_dbsp_views(prog, tc)
        print(rep_d.format_human())

    if dump_phases:
        rep_p = phase_rep if phase_rep is not None else analyze_phase_schedules(prog, tc)
        print(rep_p.format_human())

    if check_only and emit_proof_cert_path is None and emit_lean_cert_path is None and not verify_lean_cert and emit_gpu is None and not print_stats:
        return EXIT_OK, None, analysis_dict, warnings

    farkas_certs: List[Dict[str, Any]] = []
    gpu_bundles: List[Any] = []
    eff_lib_mode = emit_lib or (emit_cmake_dir is not None) or (emit_cargo_dir is not None)
    c_code = emit_c11(
        prog,
        tc,
        qr,
        sc,
        aara,
        lib_mode=eff_lib_mode,
        cert_sink=farkas_certs if (emit_proof_cert_path is not None or emit_lean_cert_path is not None or verify_lean_cert or print_stats or memcheck) else None,
        emit_line_directives=(debug_lines or memcheck),
        backend=eff_backend,
        fusion_report=fusion_rep,
        contract_report=contract_rep,
        contracts_mode=contracts_mode,
        trap_assumes=(contracts_mode == "debug" or opt == "O0" or sanitize != "none" or memcheck),
        emit_gpu=emit_gpu,
        gpu_bundles_sink=gpu_bundles if emit_gpu is not None else None,
        dbsp_report=dbsp_rep,
        phase_report=phase_rep,
        ram_budget_rep=ram_budget_rep,
    )
    if memcheck:
        mc_inject = '#define ZC_MEMCHECK 1\n#include "zc_memcheck.h"\n#include "zc_memcheck_cpu.h"\n'
        if "#include <stdlib.h>\n" in c_code:
            c_code = c_code.replace("#include <stdlib.h>\n", "#include <stdlib.h>\n" + mc_inject, 1)
        else:
            c_code = mc_inject + c_code

    if print_stats:
        from zclang.ast import Block, GhostStmt, IfExpr, ForStmt, ForEachStmt, WhileStmt, ParForStmt, DeferStmt, FnDef
        ghost_count = 0
        def _count_ghost_stmt(st: Any) -> None:
            nonlocal ghost_count
            if isinstance(st, GhostStmt):
                ghost_count += 1
            elif isinstance(st, (ForStmt, ForEachStmt, WhileStmt, ParForStmt, DeferStmt)):
                _count_ghost_block(st.body)
        def _count_ghost_block(blk: Any) -> None:
            if not isinstance(blk, Block):
                return
            for st in blk.stmts:
                _count_ghost_stmt(st)
                expr = getattr(st, "expr", None)
                if isinstance(expr, IfExpr):
                    _count_ghost_block(expr.then_block)
                    if isinstance(expr.else_branch, Block):
                        _count_ghost_block(expr.else_branch)
        for item in prog.items:
            if isinstance(item, FnDef) and item.body is not None:
                _count_ghost_block(item.body)
        c_sum = contract_rep.to_dict()
        fusion_count = len(fusion_rep.fused_groups) if (fusion_rep is not None and hasattr(fusion_rep, "fused_groups")) else 0
        linear_count = sum(1 for s in tc.structs.values() if getattr(s, "is_linear", False))
        print(f"zc stats: {filename}")
        print(f"  heap allocs       : 0 (zero malloc/calloc/realloc/free)")
        print(f"  farkas bce/par    : {len(farkas_certs)} proved & elided")
        print(f"  contracts         : {c_sum['proved_count']} proved, {c_sum['runtime_checked_count']} runtime_checked")
        print(f"  loop fusions      : {fusion_count}")
        print(f"  ghost erased      : {ghost_count}")
        print(f"  linear structs    : {linear_count}")
        print(f"  warnings          : {len(warnings)}")

    if emit_gpu is not None:
        _EXT_MAP = {"opencl": ".cl", "msl": ".metal", "wgsl": ".wgsl", "spirv": ".spv"}
        if emit_gpu_dir is not None:
            out_dir = Path(emit_gpu_dir)
            out_dir.mkdir(parents=True, exist_ok=True)
            for b in gpu_bundles:
                for d_name, d_src in b.sources.items():
                    ext = _EXT_MAP.get(d_name, f".{d_name}")
                    if d_name == "spirv" and getattr(b, "spirv_binary", None) is not None:
                        (out_dir / f"{b.kernel_name}{ext}").write_bytes(b.spirv_binary)
                    else:
                        (out_dir / f"{b.kernel_name}{ext}").write_text(d_src, encoding="utf-8")
        else:
            # Print emitted GPU shaders cleanly to stdout when no --emit-gpu-dir given
            for b in gpu_bundles:
                for d_name, d_src in b.sources.items():
                    print(f"// === GPU KERNEL {b.kernel_name} ({d_name}) ===")
                    print(d_src)

    if emit_proof_cert_path is not None or emit_lean_cert_path is not None or verify_lean_cert:
        all_certs = list(farkas_certs) + list(contract_rep.certificates)
        cert_bundle = {
            "kind": "bundle",
            "version": 2 if contract_rep.certificates else 1,
            "file": filename,
            "certificates": all_certs,
        }
        if emit_proof_cert_path is not None:
            cert_path = Path(emit_proof_cert_path)
            cert_path.parent.mkdir(parents=True, exist_ok=True)
            cert_path.write_text(json.dumps(cert_bundle, indent=2) + "\n", encoding="utf-8")
        if emit_lean_cert_path is not None or verify_lean_cert:
            from .lean_cert import emit_lean_cert_source, verify_lean_cert_file
            lean_src, n_ob = emit_lean_cert_source(cert_bundle)
            if emit_lean_cert_path is not None:
                lp = Path(emit_lean_cert_path)
                lp.parent.mkdir(parents=True, exist_ok=True)
                lp.write_text(lean_src, encoding="utf-8")
            else:
                lp = Path(tempfile.mkdtemp(prefix="zc_leancert_")) / "ZcCert.lean"
                lp.write_text(lean_src, encoding="utf-8")
            if verify_lean_cert:
                ok_lean, lean_msg = verify_lean_cert_file(lp)
                if not ok_lean:
                    raise ZCError(f"Lean 4.36.0 kernel verification failed for {n_ob} Farkas obligations:\n{lean_msg}")
                if print_stats or check_only:
                    print(f"[zc --verify-lean] PASS: {n_ob} Farkas obligations kernel-verified by Lean 4.36.0 Core")

    if check_only:
        return EXIT_OK, None, analysis_dict, warnings

    # Emit C11 public header when `--emit-header` or `--emit-lib` is requested
    resolved_header_path: Optional[Path] = None
    if emit_header_path is not None:
        resolved_header_path = Path(emit_header_path)
    elif emit_lib and not print_cc_cmd:
        if out_bin is not None:
            resolved_header_path = Path(out_bin).with_suffix(".h")
        elif emit_c_path is not None:
            resolved_header_path = Path(emit_c_path).with_suffix(".h")
    if resolved_header_path is not None:
        guard_stem = resolved_header_path.stem or "ZCLANG_LIB"
        h_code = emit_c11_header(
            prog, tc, qr, sc, aara, header_guard=f"ZCLANG_LIB_{guard_stem}_H"
        )
        resolved_header_path.parent.mkdir(parents=True, exist_ok=True)
        resolved_header_path.write_text(h_code, encoding="utf-8")

    if emit_cmake_dir is not None or emit_cargo_dir is not None:
        pkg_stem = (
            Path(filename).stem if filename and filename != "<input>" else "zc_lib"
        )
        pkg_ident = "".join(ch if (ch.isalnum() or ch == "_") else "_" for ch in pkg_stem)
        if not pkg_ident or pkg_ident[0].isdigit():
            pkg_ident = "zc_" + pkg_ident
        h_code_pkg = emit_c11_header(
            prog, tc, qr, sc, aara, header_guard=f"ZCLANG_LIB_{pkg_ident.upper()}_H"
        )
        csrc_dir_pkg = _repo_csrc_dir()

        def _copy_rt_headers(inc_dir: Path) -> None:
            inc_dir.mkdir(parents=True, exist_ok=True)
            for src_h in csrc_dir_pkg.glob("*.h"):
                if src_h.is_file():
                    shutil.copyfile(src_h, inc_dir / src_h.name)

        if emit_cmake_dir is not None:
            cm_dir = Path(emit_cmake_dir)
            cm_inc = cm_dir / "include"
            cm_src = cm_dir / "src"
            _copy_rt_headers(cm_inc)
            cm_src.mkdir(parents=True, exist_ok=True)
            (cm_inc / f"{pkg_ident}.h").write_text(h_code_pkg, encoding="utf-8")
            (cm_src / f"{pkg_ident}.c").write_text(c_code, encoding="utf-8")
            cm_lists = (
                "cmake_minimum_required(VERSION 3.16)\n"
                f"project({pkg_ident}_zc LANGUAGES C)\n\n"
                f"add_library({pkg_ident} STATIC src/{pkg_ident}.c)\n"
                f"add_library(zc::{pkg_ident} ALIAS {pkg_ident})\n"
                f"set_target_properties({pkg_ident} PROPERTIES\n"
                "  C_STANDARD 11\n"
                "  C_STANDARD_REQUIRED ON\n"
                ")\n"
                f"target_include_directories({pkg_ident} PUBLIC\n"
                "  $<BUILD_INTERFACE:${CMAKE_CURRENT_SOURCE_DIR}/include>\n"
                "  $<INSTALL_INTERFACE:include>\n"
                ")\n"
                "if(WIN32)\n"
                f"  target_link_libraries({pkg_ident} PUBLIC ws2_32)\n"
                "else()\n"
                "  find_package(Threads REQUIRED)\n"
                f"  target_link_libraries({pkg_ident} PUBLIC Threads::Threads m)\n"
                "endif()\n"
            )
            (cm_dir / "CMakeLists.txt").write_text(cm_lists, encoding="utf-8")
            cm_cfg = (
                f"# Generated by zclang --emit-cmake\n"
                f"if(NOT TARGET zc::{pkg_ident})\n"
                f'  add_subdirectory("${{CMAKE_CURRENT_LIST_DIR}}" "${{CMAKE_CURRENT_BINARY_DIR}}/{pkg_ident}_build" EXCLUDE_FROM_ALL)\n'
                f"endif()\n"
            )
            (cm_dir / f"{pkg_ident}Config.cmake").write_text(cm_cfg, encoding="utf-8")

        if emit_cargo_dir is not None:
            cg_dir = Path(emit_cargo_dir)
            cg_inc = cg_dir / "include"
            cg_csrc = cg_dir / "csrc"
            cg_rs_src = cg_dir / "src"
            _copy_rt_headers(cg_inc)
            cg_csrc.mkdir(parents=True, exist_ok=True)
            cg_rs_src.mkdir(parents=True, exist_ok=True)
            (cg_inc / f"{pkg_ident}.h").write_text(h_code_pkg, encoding="utf-8")
            (cg_csrc / f"{pkg_ident}.c").write_text(c_code, encoding="utf-8")
            rs_ffi = emit_rust_ffi(prog, tc, qr, sc, aara)
            (cg_rs_src / "lib.rs").write_text(rs_ffi, encoding="utf-8")
            crate_name = f"{pkg_ident.replace('_', '-')}-sys"
            cargo_toml = (
                "[package]\n"
                f'name = "{crate_name}"\n'
                'version = "0.1.0"\n'
                'edition = "2021"\n'
                'build = "build.rs"\n'
            )
            (cg_dir / "Cargo.toml").write_text(cargo_toml, encoding="utf-8")
            build_rs = (
                "use std::env;\n"
                "use std::path::PathBuf;\n"
                "use std::process::Command;\n\n"
                "fn main() {\n"
                f'    println!("cargo:rerun-if-changed=csrc/{pkg_ident}.c");\n'
                f'    println!("cargo:rerun-if-changed=include/{pkg_ident}.h");\n'
                '    let out_dir = PathBuf::from(env::var("OUT_DIR").unwrap());\n'
                f'    let obj = out_dir.join("{pkg_ident}.o");\n'
                f'    let lib = out_dir.join("lib{pkg_ident}.a");\n'
                '    let cc = env::var("CC").unwrap_or_else(|_| "cc".to_string());\n'
                '    let status = Command::new(&cc)\n'
                '        .args(["-std=c11", "-O3", "-fPIC", "-Iinclude", "-c"])\n'
                f'        .arg("csrc/{pkg_ident}.c")\n'
                '        .arg("-o")\n'
                '        .arg(&obj)\n'
                '        .status()\n'
                '        .expect("failed to invoke C compiler");\n'
                '    assert!(status.success(), "C compilation failed");\n'
                '    let ar = env::var("AR").unwrap_or_else(|_| "ar".to_string());\n'
                '    let ar_status = Command::new(&ar)\n'
                '        .arg("rcs")\n'
                '        .arg(&lib)\n'
                '        .arg(&obj)\n'
                '        .status()\n'
                '        .expect("failed to invoke archiver");\n'
                '    assert!(ar_status.success(), "ar failed");\n'
                '    println!("cargo:rustc-link-search=native={}", out_dir.display());\n'
                f'    println!("cargo:rustc-link-lib=static={pkg_ident}");\n'
                "}\n"
            )
            (cg_dir / "build.rs").write_text(build_rs, encoding="utf-8")

    # Determine where to write emitted C11
    resolved_c_path: Optional[Path] = None
    temp_dir_obj: Optional[tempfile.TemporaryDirectory[str]] = None
    if emit_c_path is not None:
        resolved_c_path = Path(emit_c_path)
        resolved_c_path.parent.mkdir(parents=True, exist_ok=True)
        resolved_c_path.write_text(c_code, encoding="utf-8")
    elif keep_c and out_bin is not None:
        resolved_c_path = Path(f"{out_bin}.c")
        resolved_c_path.parent.mkdir(parents=True, exist_ok=True)
        resolved_c_path.write_text(c_code, encoding="utf-8")

    if explain_opt and (out_bin is None or print_cc_cmd):
        _emit_explain_opt_report(c_code)

    # If neither `-o` nor compilation is requested (e.g. `--emit-c` or `--dump-analysis` alone)
    if out_bin is None and not print_cc_cmd:
        return EXIT_OK, c_code, analysis_dict, warnings

    csrc_dir = _repo_csrc_dir()
    eff_extra_c_files: List[str] = dedupe_paths_canonical(
        [*prog.csource_files, *extra_c_files]
    )
    eff_libs: List[str] = list(prog.link_libs) + list(libs)
    if tc.gpu_loops and (eff_target_os == "linux" or (target is None and sys.platform.startswith("linux"))):
        if "dl" not in eff_libs:
            eff_libs.append("dl")
    uses_std_shim = any(name.startswith("zc_std_") for name in tc.extern_fns)
    if uses_std_shim:
        shim_path = csrc_dir / "zclang_std_shim.c"
        if shim_path.is_file():
            shim_resolved = shim_path.resolve()
            already = any(Path(p).resolve() == shim_resolved for p in eff_extra_c_files if Path(p).exists())
            if not already:
                eff_extra_c_files.append(str(shim_path))
        if eff_target_os == "windows" or (target is None and os.name == "nt"):
            if "ws2_32" not in eff_libs:
                eff_libs.append("ws2_32")

    all_inc_dirs: List[str] = [*(str(inc) for inc in include_dirs), *(str(c_inc) for c_inc in cimport_inc_dirs)]

    if print_cc_cmd:
        dry_c = str(resolved_c_path) if resolved_c_path is not None else "out.c"
        if out_bin is not None:
            dry_out = str(out_bin)
        elif emit_lib:
            dry_out = (
                "out.lib"
                if is_msvc_coff_lib_mode(None, target=target, cc_kind=_cc_kind_pre)
                else "out.o"
            )
        else:
            dry_out = "a.out"

        if emit_lib:
            plan = plan_emit_lib_commands(
                dry_c,
                dry_out,
                extra_c_files=eff_extra_c_files,
                cc=cc,
                backend=backend,
                target=target,
                opt=opt,
                tiny=tiny,
                debug_lines=debug_lines,
                flto=flto,
                fast_math=fast_math,
                extra_cflags=extra_cflags,
                march=march,
                simd=simd,
                sanitize=sanitize,
                include_dirs=all_inc_dirs,
                defines=defines,
                lib_dirs=lib_dirs,
                libs=eff_libs,
                csrc_dir=csrc_dir,
                resolve_in_path=False,
            )
            if plan["archive_cmd"] is not None:
                for c_cmd in plan["compile_cmds"]:
                    print("compile: " + " ".join(shlex.quote(tok) for tok in c_cmd))
                print("archive: " + " ".join(shlex.quote(tok) for tok in plan["archive_cmd"]))
            else:
                for c_cmd in plan["compile_cmds"]:
                    print(" ".join(shlex.quote(tok) for tok in c_cmd))
            return EXIT_OK, c_code, analysis_dict, warnings

        src_and_objs, static_archives, shared_libs = partition_link_inputs(eff_extra_c_files)
        dry_cmd = build_cc_command(
            [dry_c, *src_and_objs],
            dry_out,
            cc=cc,
            backend=backend,
            target=target,
            opt=opt,
            tiny=tiny,
            debug_lines=debug_lines,
            flto=flto,
            fast_math=fast_math,
            extra_cflags=extra_cflags,
            march=march,
            simd=simd,
            sanitize=sanitize,
            include_dirs=all_inc_dirs,
            defines=defines,
            emit_lib=False,
            compile_only=False,
            static_archives=static_archives,
            shared_libs=shared_libs,
            lib_dirs=lib_dirs,
            libs=eff_libs,
            csrc_dir=csrc_dir,
            resolve_in_path=False,
        )
        print(" ".join(shlex.quote(tok) for tok in dry_cmd))
        return EXIT_OK, c_code, analysis_dict, warnings

    assert out_bin is not None
    out_path_check = Path(out_bin)
    if (
        not eff_lib_mode
        and out_path_check.suffix.lower() not in (".o", ".obj", ".a", ".lib", ".so", ".dylib", ".dll")
        and "main" not in tc.fns
        and not eff_extra_c_files
    ):
        raise ZcError.single(
            code="E2001",
            message=f"no `fn main()` entry point defined in `{filename}`",
            span=prog.span,
            hint="define `fn main() -> i32 { ... }` or pass `--emit-lib` to build a library",
        )
    try:
        if resolved_c_path is None:
            temp_dir_obj = tempfile.TemporaryDirectory(prefix="zclang_c_")
            resolved_c_path = Path(temp_dir_obj.name) / "out.c"
            resolved_c_path.write_text(c_code, encoding="utf-8")

        cc_kind, cc_prefix, _eff_be, compile_flags = build_cc_compile_flags(
            cc=cc,
            backend=backend,
            target=target,
            opt=opt,
            tiny=tiny,
            debug_lines=debug_lines,
            flto=flto,
            fast_math=fast_math,
            extra_cflags=extra_cflags,
            march=march,
            simd=simd,
            sanitize=sanitize,
            include_dirs=all_inc_dirs,
            defines=defines,
            csrc_dir=csrc_dir,
            resolve_in_path=True,
        )
        compiler = cc_prefix[0]
        compiler_label = " ".join(cc_prefix)

        out_path = Path(out_bin)
        out_path.parent.mkdir(parents=True, exist_ok=True)
        out_suf = out_path.suffix.lower()

        is_coff_lib = bool(
            emit_lib and is_msvc_coff_lib_mode(str(out_path), target=target, cc_kind=cc_kind)
        )
        is_posix_a = bool(emit_lib and (not is_coff_lib) and out_suf == ".a")

        if is_coff_lib or is_posix_a:
            if temp_dir_obj is None:
                temp_dir_obj = tempfile.TemporaryDirectory(prefix="zclang_lib_")
            obj_ext = ".obj" if is_coff_lib else ".o"
            tmp_obj = Path(temp_dir_obj.name) / f"{out_path.stem}{obj_ext}"
            main_cmd = build_cc_compile_obj_command(
                cc_kind, cc_prefix, compile_flags, str(resolved_c_path), str(tmp_obj)
            )
            proc = subprocess.run(main_cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
            if proc.returncode != 0:
                err_msg = (proc.stderr or proc.stdout or "").strip()
                _raise_backend_compile_error(
                    compiler_label, cc_kind, proc.returncode, err_msg, target=target
                )
            ar_objs: List[str] = [str(tmp_obj)]
            src_and_objs, _static_archives, _shared_libs = partition_link_inputs(eff_extra_c_files)
            src_and_objs = _resolve_cached_rt_inputs(
                src_and_objs,
                csrc_dir=csrc_dir,
                include_dirs=all_inc_dirs,
                cc_kind=cc_kind,
                cc_prefix=cc_prefix,
                eff_backend=_eff_be,
                compile_flags=compile_flags,
                target=target,
                for_shared_lib=False,
            )
            for idx_e, extra in enumerate(src_and_objs):
                ep = Path(extra)
                if ep.suffix.lower() in (".c", ".s"):
                    e_obj = Path(temp_dir_obj.name) / f"extra_{idx_e}_{ep.stem}{obj_ext}"
                    e_cmd = build_cc_compile_obj_command(
                        cc_kind, cc_prefix, compile_flags, str(ep), str(e_obj)
                    )
                    e_proc = subprocess.run(e_cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
                    if e_proc.returncode != 0:
                        err_msg = (e_proc.stderr or e_proc.stdout or "").strip()
                        _raise_backend_compile_error(
                            compiler_label,
                            cc_kind,
                            e_proc.returncode,
                            err_msg,
                            target=target,
                            context_file=str(extra),
                        )
                    ar_objs.append(str(e_obj))
                else:
                    ar_objs.append(str(extra))
            if is_coff_lib:
                ar_kind, ar_prefix = detect_msvc_archiver(
                    compiler=compiler, target=target, resolve_in_path=True
                )
                ar_cmd = build_msvc_archive_command(ar_kind, ar_prefix, str(out_path), ar_objs)
                ar_label = " ".join(ar_prefix)
            else:
                ar_prefix = detect_posix_archiver_argv(compiler, flto=flto, resolve_in_path=True)
                ar_cmd = [*ar_prefix, "rcs", str(out_path), *ar_objs]
                ar_label = " ".join(ar_prefix)
            ar_proc = subprocess.run(ar_cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
            if ar_proc.returncode != 0:
                err_msg = (ar_proc.stderr or ar_proc.stdout or "").strip()
                raise ZcError.single(
                    code="E6003",
                    message=f"archiver `{ar_label}` failed (rc={ar_proc.returncode}):\n{err_msg}",
                    exit_code=EXIT_C11_BACKEND,
                )
        elif emit_lib and out_suf not in (".so", ".dylib", ".dll"):
            # Object file (.o / .obj) library mode: compile-only, no link flags
            obj_cmd = build_cc_compile_obj_command(
                cc_kind, cc_prefix, compile_flags, str(resolved_c_path), str(out_path)
            )
            proc = subprocess.run(obj_cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
            if proc.returncode != 0:
                err_msg = (proc.stderr or proc.stdout or "").strip()
                _raise_backend_compile_error(
                    compiler_label, cc_kind, proc.returncode, err_msg, target=target
                )
        else:
            src_and_objs, static_archives, shared_libs = partition_link_inputs(eff_extra_c_files)
            src_and_objs = _resolve_cached_rt_inputs(
                src_and_objs,
                csrc_dir=csrc_dir,
                include_dirs=all_inc_dirs,
                cc_kind=cc_kind,
                cc_prefix=cc_prefix,
                eff_backend=_eff_be,
                compile_flags=compile_flags,
                target=target,
                for_shared_lib=bool(emit_lib),
            )
            if pgo:
                if emit_lib or target is not None or cc_kind not in ("gcc", "clang"):
                    raise ZcError.single(
                        code="E0001",
                        message="`--pgo` requires native gcc or clang executable output (not `--emit-lib` or `--target`)",
                        exit_code=EXIT_CLI_IO,
                    )
                with tempfile.TemporaryDirectory(prefix="zclang_pgo_") as pgo_tmp:
                    pgo_dir = Path(pgo_tmp)
                    prof_dir = pgo_dir / "prof"
                    prof_dir.mkdir()
                    gen_bin = pgo_dir / ("pgo_gen.exe" if os.name == "nt" else "pgo_gen")
                    if cc_kind == "gcc":
                        gen_cflags = [*extra_cflags, f"-fprofile-generate={prof_dir}"]
                    else:
                        profraw = prof_dir / "default.profraw"
                        profdata = prof_dir / "default.profdata"
                        gen_cflags = [*extra_cflags, f"-fprofile-instr-generate={profraw}"]
                    gen_cmd = build_cc_command(
                        [str(resolved_c_path), *src_and_objs],
                        str(gen_bin),
                        cc=cc,
                        backend=backend,
                        target=target,
                        opt=opt,
                        tiny=tiny,
                        debug_lines=debug_lines,
                        flto=flto,
                        fast_math=fast_math,
                        extra_cflags=gen_cflags,
                        march=march,
                        simd=simd,
                        sanitize=sanitize,
                        include_dirs=all_inc_dirs,
                        defines=defines,
                        emit_lib=False,
                        compile_only=False,
                        static_archives=static_archives,
                        shared_libs=shared_libs,
                        lib_dirs=lib_dirs,
                        libs=eff_libs,
                        csrc_dir=csrc_dir,
                        resolve_in_path=True,
                    )
                    p_gen = subprocess.run(gen_cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
                    if p_gen.returncode != 0:
                        _raise_backend_compile_error(
                            compiler_label, cc_kind, p_gen.returncode, (p_gen.stderr or p_gen.stdout or "").strip(), target=target
                        )
                    run_env = dict(os.environ)
                    if cc_kind == "clang":
                        run_env["LLVM_PROFILE_FILE"] = str(profraw)
                    run_argv = [str(gen_bin), *(shlex.split(pgo_args) if pgo_args.strip() else [])]
                    p_run = subprocess.run(run_argv, stdout=subprocess.PIPE, stderr=subprocess.PIPE, env=run_env)
                    if p_run.returncode != 0:
                        raise ZcError.single(
                            code="E0001",
                            message=f"`--pgo` training run exited with code {p_run.returncode}",
                            exit_code=EXIT_CLI_IO,
                        )
                    if cc_kind == "gcc":
                        use_cflags = [*extra_cflags, f"-fprofile-use={prof_dir}", "-fprofile-correction"]
                    else:
                        prof_tool = shutil.which("llvm-profdata")
                        if not prof_tool:
                            raise ZcError.single(
                                code="E0001",
                                message="`--pgo` with `--cc clang` requires `llvm-profdata` in PATH",
                                exit_code=EXIT_CLI_IO,
                            )
                        p_mrg = subprocess.run(
                            [prof_tool, "merge", f"-output={profdata}", str(profraw)],
                            stdout=subprocess.PIPE,
                            stderr=subprocess.PIPE,
                            text=True,
                        )
                        if p_mrg.returncode != 0:
                            raise ZcError.single(
                                code="E0001",
                                message=f"`llvm-profdata merge` failed: {(p_mrg.stderr or p_mrg.stdout).strip()}",
                                exit_code=EXIT_CLI_IO,
                            )
                        use_cflags = [*extra_cflags, f"-fprofile-instr-use={profdata}"]
                    full_cmd = build_cc_command(
                        [str(resolved_c_path), *src_and_objs],
                        str(gen_bin),
                        cc=cc,
                        backend=backend,
                        target=target,
                        opt=opt,
                        tiny=tiny,
                        debug_lines=debug_lines,
                        flto=flto,
                        fast_math=fast_math,
                        extra_cflags=use_cflags,
                        march=march,
                        simd=simd,
                        sanitize=sanitize,
                        include_dirs=all_inc_dirs,
                        defines=defines,
                        emit_lib=False,
                        compile_only=False,
                        static_archives=static_archives,
                        shared_libs=shared_libs,
                        lib_dirs=lib_dirs,
                        libs=eff_libs,
                        csrc_dir=csrc_dir,
                        resolve_in_path=True,
                    )
                    proc = subprocess.run(
                        full_cmd,
                        stdout=subprocess.PIPE,
                        stderr=subprocess.PIPE,
                        text=True,
                    )
                    if proc.returncode != 0:
                        err_msg = (proc.stderr or proc.stdout or "").strip()
                        _raise_backend_compile_error(
                            compiler_label, cc_kind, proc.returncode, err_msg, target=target
                        )
                    shutil.move(str(gen_bin), str(out_path))
            else:
                opt_info_flags: List[str] = []
                if explain_opt:
                    if cc_kind == "gcc":
                        opt_info_flags = ["-fopt-info-vec-optimized"]
                    elif cc_kind == "clang":
                        opt_info_flags = ["-Rpass=loop-vectorize"]
                full_cmd = build_cc_command(
                    [str(resolved_c_path), *src_and_objs],
                    str(out_path),
                    cc=cc,
                    backend=backend,
                    target=target,
                    opt=opt,
                    tiny=tiny,
                    debug_lines=debug_lines,
                    flto=flto,
                    fast_math=fast_math,
                    extra_cflags=[*extra_cflags, *opt_info_flags],
                    march=march,
                    simd=simd,
                    sanitize=sanitize,
                    include_dirs=all_inc_dirs,
                    defines=defines,
                    emit_lib=emit_lib,
                    compile_only=False,
                    static_archives=static_archives,
                    shared_libs=shared_libs,
                    lib_dirs=lib_dirs,
                    libs=eff_libs,
                    csrc_dir=csrc_dir,
                    resolve_in_path=True,
                )

                proc = subprocess.run(
                    full_cmd,
                    stdout=subprocess.PIPE,
                    stderr=subprocess.PIPE,
                    text=True,
                )
                if proc.returncode != 0:
                    err_msg = (proc.stderr or proc.stdout or "").strip()
                    _raise_backend_compile_error(
                        compiler_label, cc_kind, proc.returncode, err_msg, target=target
                    )
                if explain_opt:
                    _emit_explain_opt_report(
                        c_code, backend_notes=(proc.stderr or proc.stdout or "")
                    )
    finally:
        if temp_dir_obj is not None:
            temp_dir_obj.cleanup()

    return EXIT_OK, c_code, analysis_dict, warnings


def _emit_explain_opt_report(c_code: str, *, backend_notes: str = "") -> None:
    counts = [
        ("Farkas BCE elided", c_code.count("/* [ZC FARKAS PROVED]")),
        ("Temporal Register-Blocked SoA", c_code.count("/* Temporal Register-Blocked SoA Loop")),
        ("Conflict-Free SoA SIMD", c_code.count("/* Brique 8: Conflict-Free SoA")),
        ("2D L1-Tile", c_code.count("/* [ZC 2D L1-TILE")),
        ("Stride-Fill 4x", c_code.count("/* [ZC STRIDE-FILL 4x]")),
        ("Butterfly Radix-8 Register-Tile", c_code.count("/* [ZC BUTTERFLY RADIX-8")),
        ("StreamCursor Coalesced Reads", c_code.count("/* [ZC CURSOR-COALESCE]")),
        ("Niche Options (1B)", c_code.count("/* niche-packed Option */")),
        (
            "Target Clones (SIMD dispatch)",
            sum(1 for ln in c_code.splitlines() if ln.startswith("ZC_TARGET_CLONES_SIMD ")) // 2,
        ),
        ("Guaranteed Tail Calls (musttail)", max(0, c_code.count("ZC_MUSTTAIL return"))),
        ("ZC_CONST", c_code.count("ZC_CONST")),
        ("ZC_PURE", c_code.count("ZC_PURE")),
        ("ZC_RESTRICT", c_code.count("ZC_RESTRICT")),
        ("ZC_ASSUME_ALIGNED", c_code.count("ZC_ASSUME_ALIGNED")),
        ("ZC_RT_UNLIKELY", c_code.count("ZC_RT_UNLIKELY")),
    ]
    print("[zc explain-opt] ZC -> C11 optimization markers:", file=sys.stderr)
    for label, count in counts:
        print(f"  - {label}: {count}", file=sys.stderr)
    notes = [line.strip() for line in backend_notes.splitlines() if line.strip()]
    if notes:
        print(f"[zc explain-opt] Backend vectorization remarks ({len(notes)}):", file=sys.stderr)
        for line in notes[:20]:
            print(f"  {line}", file=sys.stderr)
        if len(notes) > 20:
            print(f"  ... ({len(notes) - 20} more)", file=sys.stderr)


_OPTIONS_WITH_VALUE = frozenset(
    {
        "-o",
        "--output",
        "--emit-c",
        "--emit-header",
        "--emit-proof-cert",
        "--emit-gpu",
        "--emit-gpu-dir",
        "--contracts",
        "--ram-budget",
        "--cc",
        "--backend",
        "--target",
        "--opt",
        "--march",
        "--simd",
        "--cflag",
        "--sanitize",
        "--target-os",
        "--target-arch",
        "--diag",
        "--error-format",
        "-I",
        "-D",
        "-L",
        "-l",
    }
)


def _split_run_argv(raw_argv: Sequence[str]) -> Tuple[List[str], bool, List[str]]:
    """Handle `zc run [flags...] <file.zc> [extra args...]` and `--` arg separator."""
    tokens = list(raw_argv)
    run_subcmd = False
    if tokens and tokens[0] == "run":
        run_subcmd = True
        tokens = tokens[1:]

    if "--" in tokens:
        sep = tokens.index("--")
        return tokens[:sep], run_subcmd, tokens[sep + 1 :]

    if not run_subcmd:
        return tokens, False, []

    # In `zc run [compiler flags...] <file.zc> [program args...]`,
    # everything after the `.zc` file is forwarded to the compiled executable.
    compiler_args: List[str] = []
    i = 0
    while i < len(tokens):
        tok = tokens[i]
        if tok in _OPTIONS_WITH_VALUE:
            compiler_args.append(tok)
            if i + 1 < len(tokens):
                compiler_args.append(tokens[i + 1])
                i += 2
            else:
                i += 1
            continue
        if tok.startswith("-") and any(tok.startswith(opt + "=") for opt in _OPTIONS_WITH_VALUE):
            compiler_args.append(tok)
            i += 1
            continue
        if tok.startswith("-"):
            compiler_args.append(tok)
            i += 1
            continue
        # First positional argument is `<file.zc>`; everything after it goes to the binary
        compiler_args.append(tok)
        return compiler_args, True, tokens[i + 1 :]

    return compiler_args, True, []


def _parse_cli_args(argv: Sequence[str], *, prog: str = "zclang") -> argparse.Namespace:
    desc = (
        f"ZC -> Certified ISO C11 -> GCC/Clang/Zig/CompCert Compiler "
        f"(commands: `{prog} doctor [--json]`, `{prog} --version`, `{prog} init`, `{prog} build`, `{prog} run [file.zc]`, "
        f"`{prog} test`, `{prog} clean`, `{prog} verify <file.zc>`, `{prog} bridge <input> [--emit-rust|--emit-header|...]`, "
        f"`{prog} query <file.zc> <spec>`, `{prog} inspect-fn <file.zc> <fn>`, `{prog} proof-gate <file.zc> [--strict]`, "
        f"`{prog} diff-contracts <base.zc> <new.zc>`, `{prog} lean <file.zc>`, `{prog} arxiv <file.zc>`, `{prog} devtools <subcmd>`, "
        f"`{prog} fmt [--check] [--stdout] <files...>`, `{prog} explain <CODE>|--list`, "
        f"`{prog} fix <file.zc> [--dry-run]`, `{prog} holes <file.zc>`, `{prog} synth <file.zc> [--apply]`, `{prog} agent-loop <file.zc>`, "
        f"`{prog} pack <input.json> --emit-c <out.h>`, `{prog} mem-plan <spec.json|file.zc> [--ram-budget <bytes>]`, "
        f"`{prog} audit <file.zc> [--ram-budget <bytes>] [--emit-cert <out.json>]`, "
        f"`{prog} lift <file.c> [-o out.zc] [--verify] [--report] [--preprocess] [--allow-raw]`, "
        f"`{prog} selfhost [verify|build|version]`, `{prog} lsp`, "
        f"or `{prog} <file.zc> [--check-only|--emit-c <path>|-o <out>|--diag=human|ai|json|sarif]`)"
    )
    parser = argparse.ArgumentParser(
        prog=prog,
        description=desc,
    )
    parser.add_argument(
        "-V",
        "--version",
        action="version",
        version=ZC_VERSION_BANNER,
    )
    parser.add_argument("inputs", nargs="+", help="Input .zc file and optional extra .c/.o files")
    parser.add_argument("-o", "--output", dest="out_bin", default=None, help="Output native binary or library (.o/.obj/.a/.lib/.so/.dylib/.dll) path")
    parser.add_argument("--run", action="store_true", help="Compile to a temporary executable, run it, and forward exit code")
    parser.add_argument("--emit-c", dest="emit_c", default=None, help="Write emitted C11 source to path")
    parser.add_argument("--emit-lib", action="store_true", help="Compile in library mode (no main required; emits C-ABI exports + .h header)")
    parser.add_argument("--emit-header", dest="emit_header", default=None, help="Write standalone C11 public header to path (defaults to <out_stem>.h in --emit-lib)")
    parser.add_argument("--emit-cmake", dest="emit_cmake", default=None, help="Emit self-contained CMake static-library package (CMakeLists.txt, Config.cmake, .h, .c) into directory")
    parser.add_argument("--emit-cargo", dest="emit_cargo", default=None, help="Emit self-contained Cargo FFI sys-crate (Cargo.toml, build.rs, src/lib.rs, .h, .c) into directory")
    parser.add_argument("--emit-proof-cert", dest="emit_proof_cert", default=None, help="Write Farkas proof-carrying BCE/2D-stencil/disjointness/contract certificate bundle JSON to path")
    parser.add_argument("--emit-lean-cert", dest="emit_lean_cert", default=None, help="Emit Pure Lean 4.36.0 Core (zero Mathlib) proof file certifying all static Farkas obligations")
    parser.add_argument("--verify-lean", dest="verify_lean", action="store_true", help="Compile emitted Pure Lean 4.36.0 Core Farkas certificates through the Lean 4 kernel")
    parser.add_argument(
        "--emit-gpu",
        dest="emit_gpu",
        choices=["wgsl", "msl", "opencl", "spirv", "all"],
        default=None,
        help="Emit portable GPU compute shaders (`wgsl`, `msl`, `opencl`, `spirv`, or `all`)",
    )
    parser.add_argument(
        "--emit-gpu-dir",
        dest="emit_gpu_dir",
        default=None,
        help="Write emitted GPU shader files (`.cl`/`.metal`/`.wgsl`/`.spv`) into directory",
    )
    parser.add_argument(
        "--dump-fusion",
        dest="dump_fusion",
        action="store_true",
        help="Print Wall 1A inter-loop fusion & dead-temp array contraction JSON report",
    )
    parser.add_argument(
        "--dump-dbsp",
        dest="dump_dbsp",
        action="store_true",
        help="Print ZC 2.0 DBSP algebraic auto-differentiation plan (operators, complexity, invertibility)",
    )
    parser.add_argument(
        "--dump-phases",
        dest="dump_phases",
        action="store_true",
        help="Print ZC 2.0 effect-phase conflict DAG and minimal parallel wave schedule",
    )
    parser.add_argument(
        "--no-fusion",
        dest="no_fusion",
        action="store_true",
        help="Disable automatic Wall 1A inter-loop fusion pass",
    )
    parser.add_argument(
        "--contracts",
        dest="contracts_mode",
        choices=["check", "debug", "assume", "strict"],
        default="check",
        help="Wall 4 contract enforcement mode for Tier-3 unproved contracts (`check`, `debug`, `assume`, `strict`)",
    )
    parser.add_argument(
        "--require-proofs",
        "--ai-proofs",
        dest="require_proofs",
        action="store_true",
        help="AI-proof mode: require every user function to carry statically proved mathematical `requires`/`ensures` contracts (E5206 on missing, E5205 on unproved)",
    )
    parser.add_argument(
        "--memcheck",
        dest="memcheck",
        action="store_true",
        help="Enable embedded Valgrind-style shadow-memory runtime (`zc_memcheck.h`: redzones, shadow V-bits, UAF, double-free, leak summary)",
    )
    parser.add_argument(
        "--ram-budget",
        dest="ram_budget",
        type=int,
        default=None,
        help="Enforce a static RAM footprint budget in bytes (E5601 if exceeded)",
    )
    parser.add_argument("--keep-c", action="store_true", help="Keep emitted C11 source at <out_bin>.c")
    parser.add_argument("--check-only", action="store_true", help="Run static passes without compiling C11")
    parser.add_argument(
        "--selfhost",
        action="store_true",
        help="Compile via ZC's native self-hosted Stage-1 compiler (`compiler_zc/zc1.zc`, zero-malloc C11)",
    )
    parser.add_argument("--dump-analysis", action="store_true", help="Print JSON analysis report")
    parser.add_argument(
        "--stats",
        action="store_true",
        help="Print Goose-style static elimination summary (Farkas BCE/par, contracts, ghost, linear, 0 heap)",
    )
    parser.add_argument(
        "--lean",
        nargs="?",
        const="full",
        choices=["lite", "full", "ultra"],
        default=None,
        help="Run Ponytail-style anti-bloat audit after static checks (`lite`, `full`, `ultra`)",
    )
    parser.add_argument(
        "--cc",
        choices=["auto", "gcc", "clang", "clang-cl", "cl", "zig", "zig cc", "ccomp"],
        default="auto",
        help="C11 compiler (`auto`, `gcc`, `clang`, `clang-cl`, `cl`, `zig`, `zig cc`, `ccomp`)",
    )
    parser.add_argument(
        "--backend",
        choices=["auto", "c11", "compcert"],
        default="auto",
        help="C backend mode (`auto`, `c11`, or `compcert`)",
    )
    parser.add_argument(
        "--target",
        default=None,
        help="Cross-compilation target triple (e.g. x86_64-linux-musl, x86_64-windows-gnu, x86_64-windows-msvc, aarch64-macos; requires `--cc zig` or `--cc clang`)",
    )
    parser.add_argument("--opt", choices=["O0", "O1", "O2", "O3"], default="O3", help="Optimization level")
    parser.add_argument(
        "--tiny",
        action="store_true",
        help="Tiny executable mode (`-Os -ffunction-sections -fdata-sections` + GC/dead-strip, or MSVC `/O1 /Gw /Gy /OPT:REF /OPT:ICF`)",
    )
    parser.add_argument(
        "-g",
        "--debug-lines",
        dest="debug_lines",
        action="store_true",
        help="Emit C11 `#line` directives mapping back to `.zc` source and pass `-g` for DWARF debug info",
    )
    parser.add_argument(
        "--print-cc-cmd",
        dest="print_cc_cmd",
        action="store_true",
        help="Print exact C compiler command argv and exit without invoking the backend compiler",
    )
    parser.add_argument("--flto", action="store_true", help="Enable -flto")
    parser.add_argument(
        "--explain-opt",
        action="store_true",
        help="Print ZC & C11 backend optimization summary to stderr",
    )
    parser.add_argument(
        "--pgo",
        action="store_true",
        help="Run 2-step Profile-Guided Optimization (instrument, run once, recompile with profile)",
    )
    parser.add_argument(
        "--pgo-args",
        dest="pgo_args",
        default="",
        help="Arguments passed to the training run during `--pgo`",
    )
    parser.add_argument(
        "--fast-math",
        dest="fast_math",
        action="store_true",
        help="Enable -ffast-math -fno-math-errno on the C11 backend (relaxes strict IEEE-754 ordering)",
    )
    parser.add_argument(
        "--cflag",
        dest="extra_cflags",
        action="append",
        default=[],
        help="Pass an extra single-token flag (e.g. --cflag=-funroll-loops) to the C11 backend",
    )
    parser.add_argument("--march", default=None, help="Target CPU microarchitecture (e.g. native, x86-64-v3, armv8-a)")
    parser.add_argument(
        "--simd",
        choices=["auto", "scalar", "sse2", "ssse3", "avx2", "avx512", "neon"],
        default="auto",
        help="SIMD codegen mode (default: auto)",
    )
    parser.add_argument(
        "--sanitize",
        choices=["none", "ubsan", "asan", "ubasan", "tsan"],
        default="none",
        help="Sanitizer mode",
    )
    parser.add_argument(
        "--target-os",
        dest="target_os",
        choices=["auto", "linux", "windows", "macos"],
        default="auto",
        help="Compile-time target OS metadata (`target.os`)",
    )
    parser.add_argument(
        "--target-arch",
        dest="target_arch",
        choices=["auto", "aarch64", "x86_64"],
        default="auto",
        help="Compile-time target architecture metadata (`target.arch`)",
    )
    parser.add_argument(
        "--cimport-preprocess",
        dest="cimport_preprocess",
        action="store_true",
        help="Preprocess `cimport` headers via detected C compiler (`cc -E`) before parsing",
    )
    parser.add_argument(
        "--strict-syntax",
        dest="strict_syntax",
        action="store_true",
        help="Enforce canonical ZC syntax (reject deprecated legacy syntax with E4002)",
    )
    parser.add_argument(
        "--diag",
        "--error-format",
        dest="diag",
        choices=["human", "ai", "json", "sarif"],
        default="human",
        help="Diagnostic output format (`human`, `ai`, `json`, or `sarif`; default: human)",
    )
    parser.add_argument("-I", dest="include_dirs", action="append", default=[], help="Extra include directory")
    parser.add_argument("-D", dest="defines", action="append", default=[], help="Preprocessor macro definition (e.g. -DFOO or -DFOO=1)")
    parser.add_argument("-L", dest="lib_dirs", action="append", default=[], help="Extra library directory")
    parser.add_argument("-l", dest="libs", action="append", default=[], help="Extra link library")
    return parser.parse_args(list(argv))


def _default_prog_name() -> str:
    stem = Path(sys.argv[0]).stem.lower() if sys.argv else ""
    return "zc" if stem == "zc" else "zclang"


def _run_subcmd_has_zc_file(rest: Sequence[str]) -> bool:
    """Return True if `zc run ...` specifies a `.zc` file before `--` (single-file run mode)."""
    has_dd = "--" in rest
    before_dd = list(rest[: rest.index("--")]) if has_dd else list(rest)
    opts_with_val = _OPTIONS_WITH_VALUE | {"--manifest"}
    i = 0
    while i < len(before_dd):
        tok = before_dd[i]
        if tok in opts_with_val:
            i += 2
            continue
        if tok.startswith("-") and any(tok.startswith(opt + "=") for opt in opts_with_val):
            i += 1
            continue
        if tok.startswith("-"):
            i += 1
            continue
        if tok.endswith(".zc"):
            return True
        if not has_dd:
            return False
        i += 1
    return False


def _format_diagnostics_for_mode(
    diags: Sequence[Diagnostic],
    *,
    diag_mode: str,
    primary_file: str,
    source: str,
    exit_code: Optional[int] = None,
) -> str:
    sources_map = {primary_file: source}
    if diag_mode == "ai":
        return format_diagnostics_ai(
            diags, source=source, sources=sources_map, exit_code=exit_code
        )
    if diag_mode == "json":
        return format_diagnostics_json(diags, exit_code=exit_code)
    if diag_mode == "sarif":
        return format_diagnostics_sarif(diags, tool_version=ZC_VERSION)
    return format_diagnostics_human(diags, source=source, sources=sources_map)


def _frontend_check_diags(
    src: str,
    filename: str,
    *,
    include_dirs: Sequence[str] = (),
    target_os: str = "auto",
    target_arch: str = "auto",
    defines: Sequence[str] = (),
    strict_syntax: bool = False,
) -> List[Diagnostic]:
    """Run fast in-memory frontend check returning diagnostics (never invokes C compiler)."""
    try:
        _, _, _, warnings = compile_source(
            src,
            filename=filename,
            check_only=True,
            include_dirs=include_dirs,
            target_os=target_os,
            target_arch=target_arch,
            defines=defines,
            strict_syntax=strict_syntax,
        )
        return list(warnings)
    except ZcError as exc:
        return list(exc.diagnostics)


def cmd_explain(argv: Sequence[str], *, prog: str = "zc") -> int:
    """Handle `zc explain <CODE>` and `zc explain --list`."""
    _load_compiler_imports()
    parser = argparse.ArgumentParser(
        prog=f"{prog} explain",
        description="Explain a ZC diagnostic code (e.g. `zc explain E2012` or `zc explain --list`).",
    )
    parser.add_argument("code", nargs="?", default=None, help="Diagnostic code (e.g. E2012, E5101)")
    parser.add_argument("--list", dest="list_all", action="store_true", help="List all diagnostic codes")
    parser.add_argument(
        "--diag",
        "--error-format",
        dest="diag",
        choices=["human", "ai", "json"],
        default="human",
        help="Output format (`human`, `ai`, or `json`)",
    )
    try:
        ns = parser.parse_args(list(argv))
    except SystemExit as exc:
        return EXIT_CLI_IO if exc.code != 0 else EXIT_OK

    ai_mode = ns.diag in ("ai", "json")
    if ns.list_all:
        print(format_explanation_list_ai() if ai_mode else format_explanation_list_human())
        return EXIT_OK

    if not ns.code:
        print(
            f"{prog} explain: error[E0001]: expected a diagnostic code (e.g. `E2012`) or `--list`",
            file=sys.stderr,
        )
        return EXIT_CLI_IO

    exp = get_explanation(ns.code)
    if exp is None:
        if ai_mode:
            print(
                json.dumps(
                    {
                        "exit_code": EXIT_CLI_IO,
                        "error": f"unknown diagnostic code `{ns.code}`",
                    },
                    separators=(",", ":"),
                ),
                file=sys.stderr,
            )
        else:
            print(
                f"{prog} explain: error[E0001]: unknown diagnostic code `{ns.code}` (run `{prog} explain --list`)",
                file=sys.stderr,
            )
        return EXIT_CLI_IO

    if ns.diag == "ai":
        print(format_explanation_ai(exp))
    elif ns.diag == "json":
        print(json.dumps(exp.to_dict(), indent=2))
    else:
        print(format_explanation_human(exp))
    return EXIT_OK


def _collect_legacy_fix_diags(source: str, filename: str) -> List[Diagnostic]:
    """Collect auto-fixable legacy syntax diagnostics (`W4002`) as fallback for `zc fix`."""
    try:
        from zclang.strict_syntax import find_legacy_syntax
    except ImportError:
        return []
    out: List[Diagnostic] = []
    for sf in find_legacy_syntax(source, filename=filename):
        if sf.replacement is None:
            continue
        sp = SourceSpan(
            file=filename,
            start_line=sf.line,
            start_col=sf.col,
            end_line=sf.end_line,
            end_col=sf.end_col,
        )
        out.append(
            Diagnostic(
                code="W4002",
                severity="warning",
                message=sf.message,
                span=sp,
                hint=sf.hint,
                kind="legacy_syntax",
                fixes=(
                    DiagnosticFix(
                        title=sf.title,
                        edits=(TextEdit.from_span(sp, sf.replacement),),
                        confidence="exact",
                    ),
                ),
            )
        )
    return out


def cmd_fix(argv: Sequence[str], *, prog: str = "zc") -> int:
    """Handle `zc fix <file.zc> [--dry-run]` by applying speculatively verified fixes."""
    _load_compiler_imports()
    parser = argparse.ArgumentParser(
        prog=f"{prog} fix",
        description="Apply speculatively verified compiler fixes to a `.zc` file.",
    )
    parser.add_argument("file", help="Path to `.zc` file to fix")
    parser.add_argument("--dry-run", action="store_true", help="Preview verified fixes without writing to disk")
    parser.add_argument("--strict-syntax", action="store_true", help="Include strict-syntax (E4002) fixes")
    parser.add_argument(
        "--diag",
        "--error-format",
        dest="diag",
        choices=["human", "ai", "json"],
        default="human",
        help="Output format (`human`, `ai`, or `json`)",
    )
    parser.add_argument("-I", dest="include_dirs", action="append", default=[], help="Extra include directory")
    parser.add_argument("-D", dest="defines", action="append", default=[], help="Preprocessor macro definition")
    try:
        ns = parser.parse_args(list(argv))
    except SystemExit as exc:
        return EXIT_CLI_IO if exc.code != 0 else EXIT_OK

    zc_path = Path(ns.file)
    try:
        source = zc_path.read_text(encoding="utf-8")
    except OSError as exc:
        print(f"{prog} fix: error[E0002]: cannot read `{zc_path}`: {exc}", file=sys.stderr)
        return EXIT_CLI_IO

    fname = str(zc_path)
    check_fn = lambda s, fn: _frontend_check_diags(
        s,
        fn,
        include_dirs=ns.include_dirs,
        defines=ns.defines,
        strict_syntax=ns.strict_syntax,
    )
    diags = check_fn(source, fname)
    if not any(d.fixes for d in diags):
        # Also offer verified canonical-syntax migration fixes if legacy syntax is present
        legacy_diags = _collect_legacy_fix_diags(source, fname)
        if legacy_diags:
            diags = list(diags) + legacy_diags
            check_fn = lambda s, fn: _frontend_check_diags(
                s,
                fn,
                include_dirs=ns.include_dirs,
                defines=ns.defines,
                strict_syntax=True,
            )

    verified_diags = verify_diagnostic_fixes(source, fname, diags, check_fn)
    updated, applied = apply_verified_fixes(source, verified_diags, filename=fname)

    diff_text = format_unified_diff(source, updated, fname) if applied else ""
    if not ns.dry_run and applied and updated != source:
        try:
            zc_path.write_text(updated, encoding="utf-8")
        except OSError as exc:
            print(f"{prog} fix: error[E0002]: cannot write `{zc_path}`: {exc}", file=sys.stderr)
            return EXIT_CLI_IO

    if ns.diag in ("ai", "json"):
        payload = {
            "file": fname,
            "dry_run": bool(ns.dry_run),
            "applied_count": len(applied),
            "fixes": [fx.to_dict() for fx in applied],
            "diff": diff_text,
        }
        if ns.diag == "ai":
            print(json.dumps(payload, separators=(",", ":"), ensure_ascii=False))
        else:
            print(json.dumps(payload, indent=2))
    else:
        if not applied:
            print(f"{fname}: no verified fixes to apply")
        else:
            verb = "would apply" if ns.dry_run else "applied"
            print(f"{fname}: {verb} {len(applied)} verified fix(es):")
            for fx in applied:
                print(f"  - {fx.title}")
            if ns.dry_run and diff_text:
                print(diff_text, end="" if diff_text.endswith("\n") else "\n")

    return EXIT_OK


def cmd_verify(argv: Sequence[str], *, prog: str = "zc") -> int:
    """Handle `zc verify <file.zc> [--diag=ai|human|json|sarif] [--strict] [--emit-proof-cert out.json] [--check-cert c.json] [--receipt out.json]`."""
    raw_argv = list(argv)
    if any(a == "--receipt" or a.startswith("--receipt=") for a in raw_argv):
        from zclang.verify_receipt import main as verify_receipt_main

        rest: List[str] = []
        i = 0
        while i < len(raw_argv):
            tok = raw_argv[i]
            if tok == "--receipt":
                if i + 1 < len(raw_argv) and not raw_argv[i + 1].startswith("-"):
                    rest.extend(["--out", raw_argv[i + 1]])
                    i += 2
                    continue
                i += 1
                continue
            if tok.startswith("--receipt="):
                rest.extend(["--out", tok.split("=", 1)[1]])
                i += 1
                continue
            rest.append(tok)
            i += 1
        return verify_receipt_main(rest)

    _load_compiler_imports()
    import time

    parser = argparse.ArgumentParser(
        prog=f"{prog} verify",
        description="Sub-50ms static Farkas contract, QTT linearity, AARA, and proof-certificate verifier (skips C11 compilation).",
    )
    parser.add_argument("file", nargs="?", default=None, help="Path to `.zc` file to verify")
    parser.add_argument(
        "--diag",
        "--error-format",
        dest="diag",
        choices=["human", "ai", "json", "sarif"],
        default="human",
        help="Output format (`human`, `ai`, `json`, or `sarif`)",
    )
    parser.add_argument(
        "--strict",
        action="store_true",
        help="Reject Tier-3 non-linear/unproved contracts with E5205 instead of W5205",
    )
    parser.add_argument(
        "--require-proofs",
        "--ai-proofs",
        dest="require_proofs",
        action="store_true",
        help="Require every user function to carry statically proved mathematical contracts (E5206/E5205)",
    )
    parser.add_argument(
        "--strict-syntax",
        dest="strict_syntax",
        action="store_true",
        help="Also enforce canonical ZC syntax (E4002)",
    )
    parser.add_argument(
        "--emit-proof-cert",
        dest="emit_proof_cert",
        default=None,
        help="Write v2 Farkas + Chvátal-Gomory contract proof certificate bundle JSON",
    )
    parser.add_argument(
        "--check-cert",
        dest="check_cert",
        default=None,
        help="Independently audit a v1 or v2 proof certificate bundle JSON using exact integer arithmetic",
    )
    parser.add_argument("-I", dest="include_dirs", action="append", default=[], help="Extra include directory")
    parser.add_argument("-D", dest="defines", action="append", default=[], help="Preprocessor macro definition")
    try:
        ns = parser.parse_args(list(argv))
    except SystemExit as exc:
        return EXIT_CLI_IO if exc.code != 0 else EXIT_OK

    # Offline certificate audit mode: `zc verify --check-cert bundle.json`
    if ns.check_cert is not None and ns.file is None:
        cert_path = Path(ns.check_cert)
        try:
            data = json.loads(cert_path.read_text(encoding="utf-8"))
        except (OSError, json.JSONDecodeError) as exc:
            print(f"{prog} verify: error[E0002]: cannot read certificate `{cert_path}`: {exc}", file=sys.stderr)
            return EXIT_CLI_IO
        ok = verify_contract_cert_bundle(data)
        if ns.diag in ("ai", "json"):
            payload = {"file": str(cert_path), "valid": ok, "certificates": len(data.get("certificates", [])) if isinstance(data, dict) else 0}
            print(json.dumps(payload, separators=(",", ":") if ns.diag == "ai" else None))
        else:
            print(f"{cert_path}: {'VALID' if ok else 'INVALID'} proof certificate bundle")
        return EXIT_OK if ok else EXIT_CLI_IO

    if not ns.file:
        print(f"{prog} verify: error[E0001]: expected `<file.zc>` or `--check-cert <cert.json>`", file=sys.stderr)
        return EXIT_CLI_IO

    zc_path = Path(ns.file)
    try:
        source = zc_path.read_text(encoding="utf-8")
    except OSError as exc:
        print(f"{prog} verify: error[E0002]: cannot read `{zc_path}`: {exc}", file=sys.stderr)
        return EXIT_CLI_IO

    t0_ns = time.perf_counter_ns()
    try:
        if ns.strict_syntax:
            _run_strict_syntax_check(source, str(zc_path))
        target_info = resolve_target_info()
        ast_prog = parse_source(source, filename=str(zc_path))
        ast_prog, _ = expand_imports_cimports_and_comptime(
            ast_prog,
            filename=str(zc_path),
            include_dirs=ns.include_dirs,
            stdlib_dir=_repo_stdlib_dir(),
            csrc_dir=_repo_csrc_dir(),
            target=target_info,
            cimport_defines=ns.defines,
            strict_syntax=ns.strict_syntax,
        )
        ast_prog = monomorphize_program(ast_prog)
        tc = check_program(ast_prog)
        qr = analyze_qtt_regions(ast_prog, tc)
        fusion_rep = analyze_loop_fusion(ast_prog, tc, qr, target_arch=target_info.arch)
        elided_lets: Optional[Set[int]] = (
            fusion_rep.elided_let_ids if fusion_rep.elided_let_ids else None
        )
        sc = analyze_storage_coloring(ast_prog, tc, qr, elided_let_ids=elided_lets)
        contract_rep = verify_contracts(
            ast_prog,
            tc,
            strict=(bool(ns.strict) or bool(ns.require_proofs)),
            require_proofs=bool(ns.require_proofs),
            primary_filename=str(zc_path),
        )
        aara = verify_aara_bounds(ast_prog, tc, qr, elided_let_ids=elided_lets)
        dbsp_rep = analyze_dbsp_views(ast_prog, tc) if tc.incremental_views else None
        phase_rep = analyze_phase_schedules(ast_prog, tc) if tc.phases else None
        ram_budget_rep_v: Optional[RamBudgetReport] = None
        if extract_program_ram_budgets(ast_prog):
            ram_budget_rep_v = analyze_program_mem_budget(
                ast_prog,
                tc,
                sc,
                aara,
                phase_rep=phase_rep,
                fusion_rep=fusion_rep,
                enforce=True,
            )
    except ZcError as err:
        print(
            _format_diagnostics_for_mode(
                err.diagnostics,
                diag_mode=ns.diag,
                primary_file=str(zc_path),
                source=source,
                exit_code=err.exit_code,
            ),
            file=sys.stderr,
        )
        return err.exit_code

    farkas_certs: List[Dict[str, Any]] = []
    if ns.emit_proof_cert is not None:
        emit_c11(
            ast_prog,
            tc,
            qr,
            sc,
            aara,
            lib_mode=("main" not in tc.fns),
            cert_sink=farkas_certs,
            fusion_report=fusion_rep,
            contract_report=contract_rep,
            contracts_mode="strict" if ns.strict else "check",
            dbsp_report=dbsp_rep,
            phase_report=phase_rep,
            ram_budget_rep=ram_budget_rep_v,
        )
        aara_cert_summary = {
            "function_count": len(aara.functions),
            "all_dual_verified": all(c.dual_verified for c in aara.functions.values()),
            "max_hwm_bytes_const": max(
                (c.hwm_bytes_const for c in aara.functions.values()), default=0
            ),
            "functions": {
                fn_name: {
                    "hwm_bytes_const": c.hwm_bytes_const,
                    "hwm_expr_desc": c.hwm_expr_desc,
                    "lp_status": c.lp_status,
                    "dual_verified": c.dual_verified,
                    "budget_bytes": c.budget_bytes,
                }
                for fn_name, c in aara.functions.items()
            },
        }
        all_certs = list(farkas_certs) + list(contract_rep.certificates)
        bundle = {
            "kind": "bundle",
            "version": 2,
            "file": str(zc_path),
            "certificates": all_certs,
            "farkas_bce_par_count": len(farkas_certs),
            "contract_cert_count": len(contract_rep.certificates),
            "aara": aara_cert_summary,
        }
        cp = Path(ns.emit_proof_cert)
        cp.parent.mkdir(parents=True, exist_ok=True)
        cp.write_text(json.dumps(bundle, indent=2) + "\n", encoding="utf-8")

    elapsed_ms = (time.perf_counter_ns() - t0_ns) // 1_000_000

    warnings: List[Diagnostic] = (
        list(tc.warnings) + list(qr.warnings) + list(sc.warnings) + list(contract_rep.warnings)
    )
    if warnings and ns.diag == "human":
        print(
            _format_diagnostics_for_mode(
                warnings, diag_mode="human", primary_file=str(zc_path), source=source, exit_code=EXIT_OK
            ),
            file=sys.stderr,
        )

    summary = contract_rep.to_dict()
    if ns.diag in ("ai", "json"):
        payload = {
            "status": "verified",
            "file": str(zc_path),
            "elapsed_ms": elapsed_ms,
            "proved_count": summary["proved_count"],
            "runtime_checked_count": summary["runtime_checked_count"],
            "certificate_count": summary["certificate_count"],
            "warnings": [w.to_dict() for w in warnings],
        }
        if ns.diag == "ai":
            print(json.dumps(payload, separators=(",", ":"), ensure_ascii=False))
        else:
            print(json.dumps(payload, indent=2))
    elif ns.diag == "sarif":
        print(format_diagnostics_sarif(warnings, tool_version=ZC_VERSION))
    else:
        print(
            f"verified `{zc_path}` in {elapsed_ms} ms "
            f"(proved={summary['proved_count']}, runtime_checked={summary['runtime_checked_count']}, "
            f"certs={summary['certificate_count']})"
        )
    return EXIT_OK


def cmd_bridge(argv: Sequence[str], *, prog: str = "zc") -> int:
    """Handle `zc bridge <input> [--mode ...] [--auto-plan] [--emit-rust ...] [--emit-header ...] [--emit-rust-shim ...] [--emit-c-shim ...] [--emit-java ...] [--emit-csharp ...] [--emit-go ...] [--emit-python ...] [--emit-cert ...] [--print-lto-cmd]`."""
    from zclang.bridge import (
        VALID_BRIDGE_MODES,
        emit_c_bridge_header,
        emit_c_bridge_shim,
        emit_csharp_library_import,
        emit_go_cgo_binding,
        emit_java_ffm_binding,
        emit_python_arrow_capsule,
        emit_rust_bindings,
        emit_rust_c_shim,
        format_lto_pipeline_cmd,
        parse_bridge_input,
        verify_bridge_boundary,
    )
    from zclang.bridge_planner import (
        BridgeCallSpec,
        BridgePlannerError,
        plan_bridge_strategy,
    )
    from zclang.errors import EXIT_AARA

    parser = argparse.ArgumentParser(
        prog=f"{prog} bridge",
        description="Bidirectional Polyglot Verified ABI Bus (`C <-> Rust <-> ZC` + Java/C#/Go/Python).",
    )
    parser.add_argument("input", help="Path to `.zc`, `.h`, or `.rs` interface file")
    parser.add_argument(
        "--mode",
        choices=list(VALID_BRIDGE_MODES),
        default="inproc",
        help="Transport/isolation mode (`inproc`, `shm-trusted`, or `shm-untrusted`)",
    )
    parser.add_argument("--emit-rust", dest="emit_rust", default=None, help="Emit safe Rust module (`.rs`)")
    parser.add_argument("--emit-header", dest="emit_header", default=None, help="Emit ISO C11 public header (`.h`)")
    parser.add_argument(
        "--emit-rust-shim",
        dest="emit_rust_shim",
        default=None,
        help="Emit zero-cbindgen Rust `#[no_mangle] extern \"C\"` shim (`.rs`)",
    )
    parser.add_argument(
        "--emit-c-shim",
        dest="emit_c_shim",
        default=None,
        help="Emit ISO C11 SHM/inproc helper wrapper (`.c`)",
    )
    parser.add_argument(
        "--emit-java",
        dest="emit_java",
        default=None,
        help="Emit contract-carrying Java 22+ FFM bindings (`.java`)",
    )
    parser.add_argument(
        "--emit-csharp",
        dest="emit_csharp",
        default=None,
        help="Emit contract-carrying .NET `[LibraryImport]` bindings (`.cs`)",
    )
    parser.add_argument(
        "--emit-go",
        dest="emit_go",
        default=None,
        help="Emit contract-carrying Go 1.24 cgo bindings (`.go`)",
    )
    parser.add_argument(
        "--emit-python",
        dest="emit_python",
        default=None,
        help="Emit contract-carrying Python 3.13+ PyO3 + Arrow PyCapsule bindings (`.rs`)",
    )
    parser.add_argument(
        "--emit-cert",
        dest="emit_cert",
        default=None,
        help="Write FFI Boundary Verification Certificate JSON",
    )
    parser.add_argument(
        "--auto-plan",
        dest="auto_plan",
        action="store_true",
        help="Run Bridge v3 Auto-Strategy FFI Planner (`plan_bridge_strategy`) and print exact JSON plan",
    )
    parser.add_argument(
        "--target-lang",
        dest="target_lang",
        choices=["rust", "c", "zc", "java", "csharp", "dotnet", "go", "python"],
        default=None,
        help="Target host language for `--auto-plan` (inferred from `--emit-*` if omitted)",
    )
    parser.add_argument(
        "--trust-domain",
        dest="trust_domain",
        choices=["same_process", "trusted", "cross_process_trusted", "untrusted", "adversarial"],
        default=None,
        help="Trust domain for `--auto-plan` & contract-carrying emitters (inferred from `--mode` if omitted)",
    )
    parser.add_argument(
        "--call-freq-hz",
        dest="call_freq_hz",
        type=int,
        default=100000,
        help="Call frequency in Hz for `--auto-plan` (default: 100000)",
    )
    parser.add_argument(
        "--payload-bytes",
        dest="payload_bytes",
        type=int,
        default=64,
        help="Payload size in bytes for `--auto-plan` (default: 64)",
    )
    parser.add_argument(
        "--read-bytes",
        dest="read_bytes",
        type=int,
        default=None,
        help="Accessed byte subset for sparse lazy memfd handle planning",
    )
    parser.add_argument(
        "--bounded-ns",
        dest="bounded_ns",
        type=int,
        default=10000,
        help="Statically proved upper bound in ns (default: 10000, fail-closed >= 1000)",
    )
    parser.add_argument(
        "--no-upcall",
        dest="no_upcall",
        action="store_true",
        help="Assert callee performs no upcalls/callbacks into host runtime",
    )
    parser.add_argument(
        "--no-escape",
        dest="no_escape",
        action="store_true",
        help="Assert borrowed pointers do not escape callee lifetime",
    )
    parser.add_argument(
        "--same-llvm-ver",
        dest="same_llvm_ver",
        action="store_true",
        help="Assert Clang and Rustc share exact LLVM bitcode version for ThinLTO",
    )
    parser.add_argument(
        "--target-cpu",
        dest="target_cpu",
        default="",
        help="Target CPU microarchitecture (`-march=` / `-Ctarget-cpu=`) for ThinLTO verification",
    )
    parser.add_argument(
        "--host-cpu",
        dest="host_cpu",
        default=None,
        help="Host CPU microarchitecture for ThinLTO alignment (defaults to `--target-cpu`)",
    )
    parser.add_argument(
        "--columnar",
        dest="is_columnar",
        action="store_true",
        help="Mark payload as columnar Arrow data for zero-copy C Data Interface planning",
    )
    parser.add_argument(
        "--on-device",
        dest="on_device",
        action="store_true",
        help="Mark payload as device-resident (GPU/UMA) for Arrow C Device Data planning",
    )
    parser.add_argument(
        "--batch-size",
        dest="batch_size",
        type=int,
        default=1,
        help="Amortization batch size for `--auto-plan` (default: 1)",
    )
    parser.add_argument(
        "--print-lto-cmd",
        dest="print_lto_cmd",
        action="store_true",
        help="Print exact Clang + Rustc ThinLTO 0-ns cross-language inlining build pipeline",
    )
    parser.add_argument(
        "--allow-unchecked-c",
        dest="allow_unchecked_c",
        action="store_true",
        help="Allow C functions missing `restrict` or paired length params (overrides E5502/E5503)",
    )
    parser.add_argument(
        "--cimport-preprocess",
        dest="cimport_preprocess",
        action="store_true",
        help="Run C preprocessor (`cc -E -dD`) before parsing `.h` input",
    )
    parser.add_argument(
        "--diag",
        "--error-format",
        dest="diag",
        choices=["human", "ai", "json"],
        default="human",
        help="Output format (`human`, `ai`, or `json`)",
    )
    parser.add_argument("-I", dest="include_dirs", action="append", default=[], help="Extra include directory")
    parser.add_argument("-D", dest="defines", action="append", default=[], help="Preprocessor macro definition")

    try:
        ns = parser.parse_args(list(argv))
    except SystemExit as exc:
        return EXIT_CLI_IO if exc.code != 0 else EXIT_OK

    in_path = Path(ns.input)
    try:
        source = in_path.read_text(encoding="utf-8")
    except OSError as exc:
        print(f"{prog} bridge: error[E0002]: cannot read `{in_path}`: {exc}", file=sys.stderr)
        return EXIT_CLI_IO

    try:
        mod = parse_bridge_input(
            in_path,
            include_dirs=ns.include_dirs,
            defines=ns.defines,
            cimport_preprocess=bool(ns.cimport_preprocess),
        )
    except ZcError as err:
        print(
            _format_diagnostics_for_mode(
                err.diagnostics,
                diag_mode=ns.diag,
                primary_file=str(in_path),
                source=source,
                exit_code=err.exit_code,
            ),
            file=sys.stderr,
        )
        return err.exit_code

    report = verify_bridge_boundary(
        mod,
        mode=ns.mode,
        allow_unchecked_c=bool(ns.allow_unchecked_c),
    )
    cert_dict = report.to_cert_dict()

    if ns.emit_cert is not None:
        cp = Path(ns.emit_cert)
        cp.parent.mkdir(parents=True, exist_ok=True)
        cp.write_text(json.dumps(cert_dict, indent=2) + "\n", encoding="utf-8")

    if not report.is_ok():
        errs = report.errors()
        print(
            _format_diagnostics_for_mode(
                errs,
                diag_mode=ns.diag,
                primary_file=str(in_path),
                source=source,
                exit_code=EXIT_AARA,
            ),
            file=sys.stderr,
        )
        return EXIT_AARA

    mode_to_trust = {
        "inproc": "same_process",
        "shm-trusted": "cross_process_trusted",
        "shm-untrusted": "untrusted",
    }
    eff_trust = ns.trust_domain if ns.trust_domain is not None else mode_to_trust[ns.mode]
    if ns.target_lang is not None:
        eff_lang = ns.target_lang
    elif ns.emit_java is not None:
        eff_lang = "java"
    elif ns.emit_csharp is not None:
        eff_lang = "csharp"
    elif ns.emit_go is not None:
        eff_lang = "go"
    elif ns.emit_python is not None:
        eff_lang = "python"
    elif ns.emit_rust is not None:
        eff_lang = "rust"
    elif ns.emit_header is not None:
        eff_lang = "c"
    else:
        eff_lang = "rust"

    plan_spec: Optional[BridgeCallSpec] = None
    auto_plan_dict: Optional[Dict[str, Any]] = None
    needs_planner = bool(
        ns.auto_plan
        or ns.emit_java is not None
        or ns.emit_csharp is not None
        or ns.emit_go is not None
        or ns.emit_python is not None
    )
    if needs_planner:
        plan_spec = BridgeCallSpec(
            call_freq_hz=ns.call_freq_hz,
            payload_bytes=ns.payload_bytes,
            trust_domain=eff_trust,
            escaping=not bool(ns.no_escape),
            no_upcall=bool(ns.no_upcall),
            bounded_ns=ns.bounded_ns,
            same_llvm_ver=bool(ns.same_llvm_ver),
            target_lang=eff_lang,
            target_cpu=ns.target_cpu,
            host_cpu=ns.host_cpu,
            is_columnar=bool(ns.is_columnar),
            on_device=bool(ns.on_device),
            read_bytes=ns.read_bytes,
            batch_size=ns.batch_size,
            requires_isolation=(ns.mode != "inproc"),
        )
        try:
            if ns.auto_plan:
                auto_plan_dict = plan_bridge_strategy(plan_spec).to_dict()
            else:
                plan_spec.validate()
        except BridgePlannerError as exc:
            print(f"{prog} bridge: error[E0001]: invalid bridge planner specification: {exc}", file=sys.stderr)
            return EXIT_CLI_IO

    emitted: Dict[str, str] = {}
    if ns.emit_rust is not None:
        out_rs = Path(ns.emit_rust)
        out_rs.parent.mkdir(parents=True, exist_ok=True)
        out_rs.write_text(emit_rust_bindings(mod, mode=ns.mode), encoding="utf-8")
        emitted["rust"] = str(out_rs)

    if ns.emit_header is not None:
        out_h = Path(ns.emit_header)
        out_h.parent.mkdir(parents=True, exist_ok=True)
        out_h.write_text(
            emit_c_bridge_header(mod, mode=ns.mode, header_guard=f"ZC_BRIDGE_{out_h.stem.upper()}_H"),
            encoding="utf-8",
        )
        emitted["header"] = str(out_h)

    if ns.emit_rust_shim is not None:
        out_shim = Path(ns.emit_rust_shim)
        out_shim.parent.mkdir(parents=True, exist_ok=True)
        out_shim.write_text(emit_rust_c_shim(mod), encoding="utf-8")
        emitted["rust_shim"] = str(out_shim)

    if ns.emit_c_shim is not None:
        out_c = Path(ns.emit_c_shim)
        out_c.parent.mkdir(parents=True, exist_ok=True)
        hdr_inc = Path(ns.emit_header).name if ns.emit_header is not None else f"{mod.module_name}_bridge.h"
        out_c.write_text(
            emit_c_bridge_shim(mod, mode=ns.mode, header_include=hdr_inc),
            encoding="utf-8",
        )
        emitted["c_shim"] = str(out_c)

    if ns.emit_java is not None:
        out_java = Path(ns.emit_java)
        out_java.parent.mkdir(parents=True, exist_ok=True)
        out_java.write_text(emit_java_ffm_binding(mod, spec=plan_spec), encoding="utf-8")
        emitted["java"] = str(out_java)

    if ns.emit_csharp is not None:
        out_cs = Path(ns.emit_csharp)
        out_cs.parent.mkdir(parents=True, exist_ok=True)
        out_cs.write_text(emit_csharp_library_import(mod, spec=plan_spec), encoding="utf-8")
        emitted["csharp"] = str(out_cs)

    if ns.emit_go is not None:
        out_go = Path(ns.emit_go)
        out_go.parent.mkdir(parents=True, exist_ok=True)
        hdr_inc = Path(ns.emit_header).name if ns.emit_header is not None else None
        out_go.write_text(
            emit_go_cgo_binding(mod, spec=plan_spec, header_name=hdr_inc),
            encoding="utf-8",
        )
        emitted["go"] = str(out_go)

    if ns.emit_python is not None:
        out_py = Path(ns.emit_python)
        out_py.parent.mkdir(parents=True, exist_ok=True)
        out_py.write_text(emit_python_arrow_capsule(mod, spec=plan_spec), encoding="utf-8")
        emitted["python"] = str(out_py)

    lto_cmd = format_lto_pipeline_cmd(mod, mode=ns.mode) if ns.print_lto_cmd else None

    if ns.diag in ("ai", "json"):
        payload: Dict[str, Any] = {
            "certificate": cert_dict,
            "emitted": emitted,
        }
        if lto_cmd is not None:
            payload["lto_cmd"] = lto_cmd
        if auto_plan_dict is not None:
            payload["auto_plan"] = auto_plan_dict
        if ns.diag == "ai":
            print(json.dumps(payload, separators=(",", ":"), ensure_ascii=False))
        else:
            print(json.dumps(payload, indent=2))
    else:
        if auto_plan_dict is not None:
            print(json.dumps(auto_plan_dict, indent=2))
        elif lto_cmd is not None:
            print(lto_cmd)
        else:
            s = cert_dict["summary"]
            out_desc = ", ".join(f"{k}={v}" for k, v in emitted.items()) if emitted else "audit-only"
            print(
                f"zc bridge [{mod.source_lang} | {ns.mode}]: VERIFIED "
                f"(fns={s['verified']}/{s['total']}, {out_desc})"
            )
    return EXIT_OK


def cmd_holes(argv: Sequence[str], *, prog: str = "zc") -> int:
    """Handle `zc holes <file.zc> [--diag=ai|human|json]`."""
    _load_compiler_imports()
    from zclang.neurosym import inspect_holes

    parser = argparse.ArgumentParser(
        prog=f"{prog} holes",
        description="Inspect typed holes (`_?`, `hole()`, `synth()`) with exact expected types, Farkas bounds, and obligations.",
    )
    parser.add_argument("file", help="Path to `.zc` file to inspect")
    parser.add_argument(
        "--diag",
        "--error-format",
        dest="diag",
        choices=["human", "ai", "json"],
        default="human",
        help="Output format (`human`, `ai`, or `json`)",
    )
    try:
        ns = parser.parse_args(list(argv))
    except SystemExit as exc:
        return EXIT_CLI_IO if exc.code != 0 else EXIT_OK

    zc_path = Path(ns.file)
    try:
        source = zc_path.read_text(encoding="utf-8")
    except OSError as exc:
        print(f"{prog} holes: error[E0002]: cannot read `{zc_path}`: {exc}", file=sys.stderr)
        return EXIT_CLI_IO

    try:
        report = inspect_holes(source, filename=str(zc_path))
    except ZcError as err:
        print(
            _format_diagnostics_for_mode(
                err.diagnostics,
                diag_mode=ns.diag,
                primary_file=str(zc_path),
                source=source,
                exit_code=err.exit_code,
            ),
            file=sys.stderr,
        )
        return err.exit_code

    payload = report.to_dict()
    if ns.diag == "ai":
        print(json.dumps(payload, separators=(",", ":"), ensure_ascii=False))
    elif ns.diag == "json":
        print(json.dumps(payload, indent=2))
    else:
        if not report.holes:
            print(f"{zc_path}: 0 holes ({report.elapsed_ms} ms)")
        else:
            print(f"{zc_path}: {len(report.holes)} hole(s) ({report.elapsed_ms} ms)")
            for h in report.holes:
                tag = "synth" if h.is_synth else "hole"
                name_part = f' "{h.name}"' if h.name else ""
                print(f"  [{h.index}] {h.loc} ({tag}{name_part}) in `{h.enclosing_fn}`: expected `{h.expected_type}`")
                if h.in_scope:
                    scope_parts = []
                    for b in h.in_scope:
                        if b.bounds is not None:
                            scope_parts.append(f"{b.name}: {b.type_name} [{b.bounds['min']}..{b.bounds['max']}]")
                        else:
                            scope_parts.append(f"{b.name}: {b.type_name}")
                    print(f"      in_scope: {', '.join(scope_parts)}")
                if h.obligations:
                    print(f"      ensures: {'; '.join(h.obligations)}")
                if h.candidates:
                    print(f"      candidates: {', '.join(h.candidates[:5])}")
    return EXIT_OK


def cmd_synth(argv: Sequence[str], *, prog: str = "zc") -> int:
    """Handle `zc synth <file.zc> [--apply] [--dry-run] [--diag=ai|human|json]`."""
    _load_compiler_imports()
    from zclang.errors import EXIT_TYPE
    from zclang.neurosym import synthesize_source

    parser = argparse.ArgumentParser(
        prog=f"{prog} synth",
        description="Synthesize and formally prove (Farkas CEGIS) replacements for `synth()` / `_?` holes.",
    )
    parser.add_argument("file", help="Path to `.zc` file containing holes")
    parser.add_argument("--apply", action="store_true", help="Write verified synthesized replacements directly to `<file.zc>`")
    parser.add_argument("--dry-run", dest="dry_run", action="store_true", help="Preview synthesized diff without modifying `<file.zc>`")
    parser.add_argument(
        "--diag",
        "--error-format",
        dest="diag",
        choices=["human", "ai", "json"],
        default="human",
        help="Output format (`human`, `ai`, or `json`)",
    )
    try:
        ns = parser.parse_args(list(argv))
    except SystemExit as exc:
        return EXIT_CLI_IO if exc.code != 0 else EXIT_OK

    zc_path = Path(ns.file)
    try:
        source = zc_path.read_text(encoding="utf-8")
    except OSError as exc:
        print(f"{prog} synth: error[E0002]: cannot read `{zc_path}`: {exc}", file=sys.stderr)
        return EXIT_CLI_IO

    try:
        solutions, diags, patched, elapsed_ms = synthesize_source(source, filename=str(zc_path))
    except ZcError as err:
        print(
            _format_diagnostics_for_mode(
                err.diagnostics,
                diag_mode=ns.diag,
                primary_file=str(zc_path),
                source=source,
                exit_code=err.exit_code,
            ),
            file=sys.stderr,
        )
        return err.exit_code

    applied = False
    diff_text = format_unified_diff(source, patched, str(zc_path)) if patched != source else ""
    if ns.apply and not ns.dry_run and patched != source:
        try:
            zc_path.write_text(patched, encoding="utf-8")
            applied = True
        except OSError as exc:
            print(f"{prog} synth: error[E0002]: cannot write `{zc_path}`: {exc}", file=sys.stderr)
            return EXIT_CLI_IO

    has_unsat = any(d.code == "E2091" for d in diags)
    rc = EXIT_TYPE if has_unsat else EXIT_OK

    if ns.diag in ("ai", "json"):
        payload: Dict[str, Any] = {
            "status": "unsatisfiable" if has_unsat else "synthesized",
            "file": str(zc_path),
            "exit_code": rc,
            "applied": applied,
            "dry_run": bool(ns.dry_run),
            "elapsed_ms": elapsed_ms,
            "solutions": [s.to_dict() for s in solutions],
            "diagnostics": [d.to_dict() for d in diags],
            "diff": diff_text,
        }
        if ns.diag == "ai":
            print(json.dumps(payload, separators=(",", ":"), ensure_ascii=False))
        else:
            print(json.dumps(payload, indent=2))
    else:
        for sol in solutions:
            if sol.verified:
                print(
                    f"synthesized `{sol.enclosing_fn}` ({sol.hole_loc}): `{sol.code}` "
                    f"[{sol.proof_kind}, iters={sol.cegis_iters}, pruned={sol.counterexamples_pruned}, {sol.elapsed_ms} ms]"
                )
            else:
                print(
                    f"{sol.hole_loc}: error[{sol.error_code or 'E2091'}]: "
                    f"synthesis failed in `{sol.enclosing_fn}` ({sol.proof_kind}): {sol.reason}",
                    file=sys.stderr,
                )
        if applied:
            print(f"applied verified synthesis edits to `{zc_path}`")
        elif ns.dry_run and diff_text:
            print(diff_text, end="" if diff_text.endswith("\n") else "\n")
    return rc


def cmd_agent_loop(argv: Sequence[str], *, prog: str = "zc") -> int:
    """Handle `zc agent-loop <file.zc> [--diag=ai|json|human]` single-call sub-50ms oracle."""
    _load_compiler_imports()
    from zclang.neurosym import run_agent_loop

    parser = argparse.ArgumentParser(
        prog=f"{prog} agent-loop",
        description="Single-call sub-50ms JSON oracle combining diagnostics, holes, synthesized fixes, and contract verification.",
    )
    parser.add_argument("file", help="Path to `.zc` file to analyze")
    parser.add_argument(
        "--diag",
        "--error-format",
        dest="diag",
        choices=["ai", "json", "human"],
        default="ai",
        help="Output format (`ai` default, `json`, or `human`)",
    )
    parser.add_argument(
        "--strict",
        action="store_true",
        help="Reject Tier-3 non-linear contracts with E5205",
    )
    parser.add_argument(
        "--ram-budget",
        dest="ram_budget",
        type=int,
        default=None,
        help="Optional static RAM budget in bytes to verify alongside contracts/AARA",
    )
    try:
        ns = parser.parse_args(list(argv))
    except SystemExit as exc:
        return EXIT_CLI_IO if exc.code != 0 else EXIT_OK

    zc_path = Path(ns.file)
    try:
        source = zc_path.read_text(encoding="utf-8")
    except OSError as exc:
        print(f"{prog} agent-loop: error[E0002]: cannot read `{zc_path}`: {exc}", file=sys.stderr)
        return EXIT_CLI_IO

    payload = run_agent_loop(
        source,
        filename=str(zc_path),
        strict_contracts=bool(ns.strict),
        ram_budget=ns.ram_budget,
    )
    if ns.diag == "ai":
        print(json.dumps(payload, separators=(",", ":"), ensure_ascii=False))
    elif ns.diag == "json":
        print(json.dumps(payload, indent=2))
    else:
        print(
            f"agent-loop `{zc_path}`: status={payload['status']} "
            f"diags={len(payload['diagnostics'])} holes={len(payload['holes'])} "
            f"synth={len(payload['synthesized_fixes'])} "
            f"proof_cert_ready={payload['proof_cert_ready']} ({payload['elapsed_ms']} ms)"
        )
    return EXIT_OK


def cmd_pack(argv: Sequence[str], *, prog: str = "zc") -> int:
    """Handle `zc pack <input.json> --emit-c <out.h> [--emit-zc <out.zc>] [--name <ident>] [--diag=ai|human|json]`."""
    _load_compiler_imports()
    from zclang.pack_kolmogorov import (
        emit_packed_table_c11,
        emit_packed_table_zc,
        pack_table,
    )

    parser = argparse.ArgumentParser(
        prog=f"{prog} pack",
        description="Automatic `.kkrieger` Kolmogorov program-synthesis integer LUT compressor (100% bit-exact, zero float).",
    )
    parser.add_argument("input", help="Path to JSON file containing an integer list or `{values, name?, elem_bits?, signed?}`")
    parser.add_argument("--emit-c", dest="emit_c", default=None, help="Write standalone zero-malloc ISO C11 header (`.h`)")
    parser.add_argument("--emit-zc", dest="emit_zc", default=None, help="Write canonical ZC source (`.zc`)")
    parser.add_argument("--name", dest="name", default=None, help="Identifier prefix for generated LUT functions (default: stem or JSON `name`)")
    parser.add_argument("--elem-bits", dest="elem_bits", type=int, choices=[8, 16, 32, 64], default=None, help="Target integer bit width (8, 16, 32, or 64)")
    parser.add_argument("--signed", dest="force_signed", action="store_true", default=False, help="Force signed element type")
    parser.add_argument("--unsigned", dest="force_unsigned", action="store_true", default=False, help="Force unsigned element type")
    parser.add_argument(
        "--diag",
        "--error-format",
        dest="diag",
        choices=["human", "ai", "json"],
        default="human",
        help="Output format (`human`, `ai`, or `json`)",
    )
    try:
        ns = parser.parse_args(list(argv))
    except SystemExit as exc:
        return EXIT_CLI_IO if exc.code != 0 else EXIT_OK

    if ns.force_signed and ns.force_unsigned:
        print(f"{prog} pack: error[E0001]: `--signed` and `--unsigned` are mutually exclusive", file=sys.stderr)
        return EXIT_CLI_IO

    in_path = Path(ns.input)
    try:
        raw_obj = json.loads(in_path.read_text(encoding="utf-8"))
    except (OSError, json.JSONDecodeError) as exc:
        print(f"{prog} pack: error[E0002]: cannot read JSON `{in_path}`: {exc}", file=sys.stderr)
        return EXIT_CLI_IO

    if isinstance(raw_obj, list):
        values = raw_obj
        spec_name = None
        spec_bits = None
        spec_signed = None
    elif isinstance(raw_obj, dict) and isinstance(raw_obj.get("values"), list):
        values = raw_obj["values"]
        spec_name = raw_obj.get("name")
        spec_bits = raw_obj.get("elem_bits")
        spec_signed = raw_obj.get("signed")
    else:
        print(
            f"{prog} pack: error[E0001]: `{in_path}` must be a JSON list of integers or an object with a `values` list",
            file=sys.stderr,
        )
        return EXIT_CLI_IO

    eff_bits = ns.elem_bits if ns.elem_bits is not None else spec_bits
    if ns.force_signed:
        eff_signed: Optional[bool] = True
    elif ns.force_unsigned:
        eff_signed = False
    else:
        eff_signed = spec_signed if isinstance(spec_signed, bool) else None

    raw_name = ns.name or spec_name or re.sub(r"[^A-Za-z0-9_]", "_", in_path.stem)
    if not raw_name or raw_name[0].isdigit():
        raw_name = f"lut_{raw_name}"

    try:
        plan = pack_table(values, elem_bits=eff_bits, signed=eff_signed)
    except (ValueError, TypeError) as exc:
        print(f"{prog} pack: error[E0001]: {exc}", file=sys.stderr)
        return EXIT_CLI_IO

    emitted: Dict[str, str] = {}
    if ns.emit_c is not None:
        c_out = Path(ns.emit_c)
        c_out.parent.mkdir(parents=True, exist_ok=True)
        c_out.write_text(emit_packed_table_c11(plan, name=raw_name), encoding="utf-8")
        emitted["c11"] = str(c_out)

    if ns.emit_zc is not None:
        zc_out = Path(ns.emit_zc)
        zc_out.parent.mkdir(parents=True, exist_ok=True)
        zc_out.write_text(emit_packed_table_zc(plan, name=raw_name), encoding="utf-8")
        emitted["zc"] = str(zc_out)

    payload: Dict[str, Any] = {
        "status": "ok",
        "input": str(in_path),
        "name": raw_name,
        "emitted": emitted,
        "plan": plan.to_dict(),
    }
    if ns.diag == "ai":
        print(json.dumps(payload, separators=(",", ":"), ensure_ascii=False))
    elif ns.diag == "json":
        print(json.dumps(payload, indent=2))
    else:
        print(plan.format_human())
        for k, v in emitted.items():
            print(f"  emitted {k}: {v}")
    return EXIT_OK


def _eval_const_int_ast(expr: Expr) -> Optional[int]:
    """Evaluate a pure constant integer AST expression exactly (zero floats)."""
    _load_compiler_imports()
    if isinstance(expr, LitExpr) and expr.kind in ("int", "byte") and isinstance(expr.value, int):
        return int(expr.value)
    if isinstance(expr, UnaryExpr):
        v = _eval_const_int_ast(expr.operand)
        if v is None:
            return None
        if expr.op == "-":
            return -v
        if expr.op == "+":
            return v
        if expr.op == "~":
            return ~v
        return None
    if isinstance(expr, BinExpr):
        lv = _eval_const_int_ast(expr.left)
        rv = _eval_const_int_ast(expr.right)
        if lv is None or rv is None:
            return None
        if expr.op in ("+", "+%"):
            return lv + rv
        if expr.op in ("-", "-%"):
            return lv - rv
        if expr.op in ("*", "*%"):
            return lv * rv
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


def _advise_const_luts_kolmogorov(prog: Program, tc: TypeCheckResult) -> Dict[str, Any]:
    """Scan `const` integer array literals >= 64 elems and report exact Kolmogorov byte savings."""
    _load_compiler_imports()
    from zclang.pack_kolmogorov import pack_table
    from zclang.typesys import FixedArrayTy, PrimTy

    _PRIM_BITS: Dict[str, Tuple[int, bool]] = {
        "i8": (8, True),
        "u8": (8, False),
        "i16": (16, True),
        "u16": (16, False),
        "i32": (32, True),
        "u32": (32, False),
        "i64": (64, True),
        "u64": (64, False),
        "isize": (64, True),
        "usize": (64, False),
    }

    candidates: List[Dict[str, Any]] = []
    total_raw = 0
    total_packed = 0

    for item in prog.items:
        if not isinstance(item, ConstDef):
            continue
        cinfo = tc.consts.get(item.name)
        if cinfo is None or not isinstance(cinfo.ty, FixedArrayTy):
            continue
        elem_ty = cinfo.ty.elem
        if not isinstance(elem_ty, PrimTy) or elem_ty.name not in _PRIM_BITS:
            continue
        elem_bits, signed = _PRIM_BITS[elem_ty.name]
        arr_len = cinfo.ty.size
        if arr_len < 64:
            continue

        values: Optional[List[int]] = None
        init = item.init
        if isinstance(init, ArrayLitExpr) and len(init.elems) >= 64:
            parsed_vals: List[int] = []
            ok = True
            for el in init.elems:
                iv = _eval_const_int_ast(el)
                if iv is None:
                    ok = False
                    break
                parsed_vals.append(iv)
            if ok:
                values = parsed_vals
        elif isinstance(init, ArrayRepeatExpr) and arr_len >= 64:
            iv = _eval_const_int_ast(init.value)
            if iv is not None:
                values = [iv] * arr_len
        elif isinstance(init, ArrayFillExpr) and arr_len >= 64:
            fill_v = _eval_const_int_ast(init.fill) if init.fill is not None else 0
            if fill_v is not None:
                arr_vals = [fill_v] * arr_len
                ok = True
                for p_idx, pe in enumerate(init.prefix):
                    if p_idx >= arr_len:
                        ok = False
                        break
                    pv = _eval_const_int_ast(pe)
                    if pv is None:
                        ok = False
                        break
                    arr_vals[p_idx] = pv
                if ok:
                    for ent in init.entries:
                        sv = _eval_const_int_ast(ent.start)
                        ev = _eval_const_int_ast(ent.end) if ent.end is not None else sv
                        vv = _eval_const_int_ast(ent.value)
                        if sv is None or ev is None or vv is None or sv < 0 or ev >= arr_len or sv > ev:
                            ok = False
                            break
                        for k_idx in range(sv, ev + 1):
                            arr_vals[k_idx] = vv
                if ok:
                    values = arr_vals

        if values is None or len(values) < 64:
            continue

        try:
            plan = pack_table(values, elem_bits=elem_bits, signed=signed)
        except (ValueError, TypeError):
            continue

        saved = max(0, plan.raw_bytes - plan.total_bytes)
        total_raw += plan.raw_bytes
        total_packed += plan.total_bytes
        candidates.append(
            {
                "const_name": item.name,
                "length": plan.length,
                "elem_bits": plan.elem_bits,
                "signed": plan.signed,
                "family": plan.family,
                "raw_bytes": plan.raw_bytes,
                "packed_bytes": plan.total_bytes,
                "saved_bytes": saved,
                "compression_ratio_x100": plan.compression_ratio_x100,
                "exception_count": len(plan.exc_indices),
                "worth_packing": plan.total_bytes < plan.raw_bytes,
            }
        )

    return {
        "candidate_count": len(candidates),
        "total_raw_bytes": total_raw,
        "total_packed_bytes": total_packed,
        "total_saved_bytes": max(0, total_raw - total_packed),
        "candidates": candidates,
    }


def cmd_mem_plan(argv: Sequence[str], *, prog: str = "zc") -> int:
    """Handle `zc mem-plan <spec.json | file.zc> [--ram-budget <bytes>] [--sram <bytes>] [--diag=ai|human|json]`."""
    _load_compiler_imports()
    from zclang.errors import EXIT_AARA
    from zclang.mem_budget import run_mem_plan_spec

    parser = argparse.ArgumentParser(
        prog=f"{prog} mem-plan",
        description="Static phase memory overlay planner, #[ram_budget] enforcer (E5601), 4-lock guarded remat (E5602/E5603), and Treeverse checkpoint planner.",
    )
    parser.add_argument("spec", help="Path to JSON memory plan specification or `.zc` source file")
    parser.add_argument("--ram-budget", dest="ram_budget", type=int, default=None, help="Override static RAM budget in bytes")
    parser.add_argument("--sram", dest="sram", type=int, default=None, help="Override L1 SRAM threshold in bytes for Lock 4")
    parser.add_argument("-I", dest="include_dirs", action="append", default=[], help="Extra include directory (for `.zc` inputs)")
    parser.add_argument("-D", dest="defines", action="append", default=[], help="Preprocessor macro definition (for `.zc` inputs)")
    parser.add_argument(
        "--diag",
        "--error-format",
        dest="diag",
        choices=["human", "ai", "json"],
        default="human",
        help="Output format (`human`, `ai`, or `json`)",
    )
    try:
        ns = parser.parse_args(list(argv))
    except SystemExit as exc:
        return EXIT_CLI_IO if exc.code != 0 else EXIT_OK

    spec_path = Path(ns.spec)

    # Real `.zc` program analysis mode
    if spec_path.suffix == ".zc":
        try:
            source = spec_path.read_text(encoding="utf-8")
        except OSError as exc:
            print(f"{prog} mem-plan: error[E0002]: cannot read `{spec_path}`: {exc}", file=sys.stderr)
            return EXIT_CLI_IO
        try:
            target_info = resolve_target_info()
            ast_prog = parse_source(source, filename=str(spec_path))
            ast_prog, _ = expand_imports_cimports_and_comptime(
                ast_prog,
                filename=str(spec_path),
                include_dirs=ns.include_dirs,
                stdlib_dir=_repo_stdlib_dir(),
                csrc_dir=_repo_csrc_dir(),
                target=target_info,
                cimport_defines=ns.defines,
            )
            ast_prog = monomorphize_program(ast_prog)
            tc = check_program(ast_prog)
            qr = analyze_qtt_regions(ast_prog, tc)
            fusion_rep = analyze_loop_fusion(ast_prog, tc, qr, target_arch=target_info.arch)
            elided_lets: Optional[Set[int]] = (
                fusion_rep.elided_let_ids if fusion_rep.elided_let_ids else None
            )
            sc = analyze_storage_coloring(ast_prog, tc, qr, elided_let_ids=elided_lets)
            aara = verify_aara_bounds(ast_prog, tc, qr, elided_let_ids=elided_lets)
            phase_rep = analyze_phase_schedules(ast_prog, tc) if tc.phases else None
            ram_rep = analyze_program_mem_budget(
                ast_prog,
                tc,
                sc,
                aara,
                phase_rep=phase_rep,
                fusion_rep=fusion_rep,
                ram_budget_override=ns.ram_budget,
                enforce=False,
            )
        except ZcError as err:
            print(
                _format_diagnostics_for_mode(
                    err.diagnostics,
                    diag_mode=ns.diag,
                    primary_file=str(spec_path),
                    source=source,
                    exit_code=err.exit_code,
                ),
                file=sys.stderr,
            )
            return err.exit_code
        except ValueError as exc:
            print(f"{prog} mem-plan: error[E0001]: {exc}", file=sys.stderr)
            return EXIT_CLI_IO

        diags = list(ram_rep.diagnostics)
        has_err = any(d.is_error() for d in diags)
        rc = EXIT_AARA if has_err else EXIT_OK
        payload: Dict[str, Any] = {
            "status": "error" if has_err else "ok",
            "file": str(spec_path),
            "exit_code": rc,
            "overlay": ram_rep.overlay_plan.to_dict(),
            "overlay_disjoint_verified": verify_overlay_disjoint(ram_rep.overlay_plan),
            "ram_budget": ram_rep.to_dict(),
            "fusion": fusion_rep.to_dict(),
            "diagnostics": [d.to_dict() for d in diags],
        }
        if ns.diag == "ai":
            print(json.dumps(payload, separators=(",", ":"), ensure_ascii=False))
        elif ns.diag == "json":
            print(json.dumps(payload, indent=2))
        else:
            print(f"zc mem-plan `{spec_path}` (ZC program analysis):")
            print(ram_rep.format_human())
            if fusion_rep.elided_let_ids:
                print(
                    f"  fusion_elided    : {len(fusion_rep.elided_let_ids)} dead temp(s) contracted to 0 B RAM"
                )
            for d in diags:
                print(f"error[{d.code}]: {d.message}", file=sys.stderr)
        return rc

    # Existing JSON spec mode
    try:
        spec_obj = json.loads(spec_path.read_text(encoding="utf-8"))
    except (OSError, json.JSONDecodeError) as exc:
        print(f"{prog} mem-plan: error[E0002]: cannot read spec `{spec_path}`: {exc}", file=sys.stderr)
        return EXIT_CLI_IO

    if not isinstance(spec_obj, dict):
        print(f"{prog} mem-plan: error[E0001]: `{spec_path}` must contain a JSON object", file=sys.stderr)
        return EXIT_CLI_IO

    try:
        payload, diags = run_mem_plan_spec(
            spec_obj,
            ram_budget_override=ns.ram_budget,
            sram_override=ns.sram,
        )
    except (KeyError, ValueError, TypeError) as exc:
        print(f"{prog} mem-plan: error[E0001]: invalid spec `{spec_path}`: {exc}", file=sys.stderr)
        return EXIT_CLI_IO

    has_err = any(d.is_error() for d in diags)
    rc = EXIT_AARA if has_err else EXIT_OK
    payload["file"] = str(spec_path)
    payload["exit_code"] = rc

    if ns.diag == "ai":
        print(json.dumps(payload, separators=(",", ":"), ensure_ascii=False))
    elif ns.diag == "json":
        print(json.dumps(payload, indent=2))
    else:
        ov = payload["overlay"]
        print(
            f"zc mem-plan `{spec_path}`: overlay={ov['overlay_bytes']} B "
            f"(naive={ov['naive_overlay_bytes']} B, saved={ov['saved_bytes']} B, "
            f"disjoint_verified={payload['overlay_disjoint_verified']})"
        )
        if "ram_budget" in payload:
            rb = payload["ram_budget"]
            print(
                f"  ram_budget: {rb['total_bytes']} B / {rb['budget_bytes']} B "
                f"({'PASS' if rb['status'] == 'ok' else 'FAIL [E5601]'})"
            )
        if "remat" in payload:
            rm = payload["remat"]
            print(
                f"  remat: {rm['initial_ram_bytes']} B -> {rm['final_ram_bytes']} B "
                f"(saved={rm['total_saved_bytes']} B, +cycles={rm['total_added_cycles']})"
            )
        if "treeverse" in payload:
            tv = payload["treeverse"]
            print(
                f"  treeverse: N={tv['num_steps']} in S={tv['max_slots']} slots -> "
                f"min_forward_steps={tv['min_forward_steps']} (reps={tv['repetition_count']})"
            )
        for d in diags:
            print(f"error[{d.code}]: {d.message}", file=sys.stderr)
    return rc


def cmd_audit(argv: Sequence[str], *, prog: str = "zc") -> int:
    """Handle `zc audit <file.zc> [--ram-budget N] [--emit-cert out.json] [--diag=ai|json|human]`."""
    _load_compiler_imports()
    import time
    from zclang.errors import EXIT_AARA

    parser = argparse.ArgumentParser(
        prog=f"{prog} audit",
        description="Unified whole-program verification & memory audit (typecheck, QTT, fusion, storage, contracts, AARA, phases, DBSP, RAM budget, Farkas certs, Kolmogorov LUT advisor).",
    )
    parser.add_argument("file", help="Path to `.zc` file to audit")
    parser.add_argument("--ram-budget", dest="ram_budget", type=int, default=None, help="Enforce static RAM budget in bytes (E5601)")
    parser.add_argument("--emit-cert", "--emit-proof-cert", dest="emit_cert", default=None, help="Write unified v2 Farkas/contract/AARA proof certificate bundle JSON")
    parser.add_argument("--strict", action="store_true", help="Reject Tier-3 non-linear/unproved contracts with E5205")
    parser.add_argument(
        "--require-proofs",
        "--ai-proofs",
        dest="require_proofs",
        action="store_true",
        help="Require every user function (except parameterless main and #[test]) to declare statically proved requires/ensures contracts (E5206 + strict E5205)",
    )
    parser.add_argument("--strict-syntax", dest="strict_syntax", action="store_true", help="Enforce canonical ZC syntax (E4002)")
    parser.add_argument(
        "--diag",
        "--error-format",
        dest="diag",
        choices=["human", "ai", "json"],
        default="human",
        help="Output format (`human`, `ai`, or `json`)",
    )
    parser.add_argument("-I", dest="include_dirs", action="append", default=[], help="Extra include directory")
    parser.add_argument("-D", dest="defines", action="append", default=[], help="Preprocessor macro definition")
    try:
        ns = parser.parse_args(list(argv))
    except SystemExit as exc:
        return EXIT_CLI_IO if exc.code != 0 else EXIT_OK

    zc_path = Path(ns.file)
    try:
        source = zc_path.read_text(encoding="utf-8")
    except OSError as exc:
        print(f"{prog} audit: error[E0002]: cannot read `{zc_path}`: {exc}", file=sys.stderr)
        return EXIT_CLI_IO

    t0_ns = time.perf_counter_ns()
    try:
        if ns.strict_syntax:
            _run_strict_syntax_check(source, str(zc_path))
        target_info = resolve_target_info()
        ast_prog = parse_source(source, filename=str(zc_path))
        ast_prog, _ = expand_imports_cimports_and_comptime(
            ast_prog,
            filename=str(zc_path),
            include_dirs=ns.include_dirs,
            stdlib_dir=_repo_stdlib_dir(),
            csrc_dir=_repo_csrc_dir(),
            target=target_info,
            cimport_defines=ns.defines,
            strict_syntax=ns.strict_syntax,
        )
        ast_prog = monomorphize_program(ast_prog)
        tc = check_program(ast_prog)
        qr = analyze_qtt_regions(ast_prog, tc)
        fusion_rep = analyze_loop_fusion(ast_prog, tc, qr, target_arch=target_info.arch)
        elided_lets: Optional[Set[int]] = (
            fusion_rep.elided_let_ids if fusion_rep.elided_let_ids else None
        )
        sc = analyze_storage_coloring(ast_prog, tc, qr, elided_let_ids=elided_lets)
        contract_rep = verify_contracts(
            ast_prog,
            tc,
            strict=(bool(ns.strict) or bool(ns.require_proofs)),
            require_proofs=bool(ns.require_proofs),
            primary_filename=str(zc_path),
        )
        aara = verify_aara_bounds(ast_prog, tc, qr, elided_let_ids=elided_lets)
        phase_rep = analyze_phase_schedules(ast_prog, tc) if tc.phases else None
        dbsp_rep = analyze_dbsp_views(ast_prog, tc) if tc.incremental_views else None
        mem_rep = analyze_program_mem_budget(
            ast_prog,
            tc,
            sc,
            aara,
            phase_rep=phase_rep,
            fusion_rep=fusion_rep,
            ram_budget_override=ns.ram_budget,
            enforce=False,
        )
        farkas_certs: List[Dict[str, Any]] = []
        emit_c11(
            ast_prog,
            tc,
            qr,
            sc,
            aara,
            lib_mode=("main" not in tc.fns),
            cert_sink=farkas_certs,
            fusion_report=fusion_rep,
            contract_report=contract_rep,
            contracts_mode="strict" if ns.strict else "check",
            dbsp_report=dbsp_rep,
            phase_report=phase_rep,
            ram_budget_rep=mem_rep,
        )
        kolmogorov_luts = _advise_const_luts_kolmogorov(ast_prog, tc)
    except ZcError as err:
        print(
            _format_diagnostics_for_mode(
                err.diagnostics,
                diag_mode=ns.diag,
                primary_file=str(zc_path),
                source=source,
                exit_code=err.exit_code,
            ),
            file=sys.stderr,
        )
        return err.exit_code
    except ValueError as exc:
        print(f"{prog} audit: error[E0001]: {exc}", file=sys.stderr)
        return EXIT_CLI_IO

    elapsed_ms = (time.perf_counter_ns() - t0_ns) // 1_000_000
    warnings: List[Diagnostic] = (
        list(tc.warnings) + list(qr.warnings) + list(sc.warnings) + list(contract_rep.warnings)
    )
    mem_diags = list(mem_rep.diagnostics)
    all_diags = warnings + mem_diags
    has_err = any(d.is_error() for d in all_diags)
    rc = EXIT_AARA if has_err else EXIT_OK

    aara_summary: Dict[str, Any] = {
        "status": "ok",
        "function_count": len(aara.functions),
        "all_dual_verified": all(c.dual_verified for c in aara.functions.values()),
        "max_hwm_bytes_const": max(
            (c.hwm_bytes_const for c in aara.functions.values()), default=0
        ),
        "functions": {
            fn_name: {
                "hwm_bytes_const": c.hwm_bytes_const,
                "hwm_expr_desc": c.hwm_expr_desc,
                "lp_status": c.lp_status,
                "dual_verified": c.dual_verified,
                "budget_bytes": c.budget_bytes,
            }
            for fn_name, c in aara.functions.items()
        },
    }
    storage_summary: Dict[str, Any] = {
        "function_count": len(sc.functions),
        "uses_packed_compact": any(fn.uses_packed_compact for fn in sc.functions.values()),
        "uses_vm_graph": any(fn.uses_vm_graph for fn in sc.functions.values()),
        "uses_fbip_slab": any(fn.uses_fbip_slab for fn in sc.functions.values()),
        "uses_multi_bipolar": any(fn.uses_multi_bipolar for fn in sc.functions.values()),
        "warning_count": len(sc.warnings),
    }
    farkas_summary: Dict[str, Any] = {
        "bce_par_count": len(farkas_certs),
        "contract_count": len(contract_rep.certificates),
        "total_count": len(farkas_certs) + len(contract_rep.certificates),
    }

    if ns.emit_cert is not None:
        cert_bundle: Dict[str, Any] = {
            "kind": "bundle",
            "version": 2,
            "file": str(zc_path),
            "certificates": list(farkas_certs) + list(contract_rep.certificates),
            "farkas_bce_par_count": len(farkas_certs),
            "contract_cert_count": len(contract_rep.certificates),
            "aara": aara_summary,
            "mem_budget": mem_rep.to_dict(),
            "kolmogorov_luts": kolmogorov_luts,
        }
        cert_p = Path(ns.emit_cert)
        cert_p.parent.mkdir(parents=True, exist_ok=True)
        cert_p.write_text(json.dumps(cert_bundle, indent=2) + "\n", encoding="utf-8")

    payload: Dict[str, Any] = {
        "status": "error" if has_err else "ok",
        "file": str(zc_path),
        "exit_code": rc,
        "elapsed_ms": elapsed_ms,
        "typecheck": {
            "fn_count": len(tc.fns),
            "struct_count": len(tc.structs),
            "enum_count": len(tc.enums),
            "table_count": len(tc.tables),
            "const_count": len(tc.consts),
            "phase_count": len(tc.phases),
            "view_count": len(tc.incremental_views),
        },
        "loop_fusion": fusion_rep.to_dict(),
        "storage_coloring": storage_summary,
        "contracts": contract_rep.to_dict(),
        "aara": aara_summary,
        "phases": phase_rep.to_dict() if phase_rep is not None else None,
        "dbsp": dbsp_rep.to_dict() if dbsp_rep is not None else None,
        "mem_budget": mem_rep.to_dict(),
        "farkas_certs": farkas_summary,
        "kolmogorov_luts": kolmogorov_luts,
        "warnings": [w.to_dict() for w in warnings],
        "diagnostics": [d.to_dict() for d in all_diags],
    }

    if ns.diag == "ai":
        print(json.dumps(payload, separators=(",", ":"), ensure_ascii=False))
    elif ns.diag == "json":
        print(json.dumps(payload, indent=2))
    else:
        print(f"=== ZC Unified Audit `{zc_path}` ({'PASS' if not has_err else 'FAIL'}, {elapsed_ms} ms) ===")
        print(
            f"  Typecheck & QTT  : {len(tc.fns)} fn(s), {len(tc.tables)} table(s), "
            f"{len(tc.phases)} phase(s), {len(tc.incremental_views)} view(s), {len(tc.consts)} const(s)"
        )
        print(
            f"  Loop Fusion      : {len(fusion_rep.groups)} fused group(s), "
            f"{len(fusion_rep.elided_let_ids)} dead temp(s) contracted"
        )
        print(
            f"  Storage Coloring : {len(sc.functions)} fn(s), "
            f"packed_compact={storage_summary['uses_packed_compact']}, "
            f"multi_bipolar={storage_summary['uses_multi_bipolar']}"
        )
        c_dict = contract_rep.to_dict()
        print(
            f"  Contracts        : proved={c_dict['proved_count']}, "
            f"runtime_checked={c_dict['runtime_checked_count']}, certs={c_dict['certificate_count']}"
        )
        print(
            f"  AARA Stack HWM   : max={aara_summary['max_hwm_bytes_const']} B "
            f"(all_dual_verified={aara_summary['all_dual_verified']})"
        )
        if phase_rep is not None:
            print(f"  Phase Scheduler  : {len(phase_rep.phase_footprints)} phase(s), {len(phase_rep.schedules)} schedule(s)")
        if dbsp_rep is not None:
            print(f"  DBSP Views       : {len(dbsp_rep.views)} incremental view(s)")
        print(
            f"  RAM Budget       : {mem_rep.total_bytes} B / {mem_rep.budget_bytes} B "
            f"(overlay={mem_rep.overlay_bytes} B, saved={mem_rep.overlay_plan.saved_bytes} B, "
            f"{'PASS' if mem_rep.is_ok else 'FAIL [E5601]'})"
        )
        print(
            f"  Farkas Certs     : {farkas_summary['total_count']} total "
            f"(bce/par={farkas_summary['bce_par_count']}, contract={farkas_summary['contract_count']})"
        )
        if kolmogorov_luts["candidate_count"] > 0:
            print(
                f"  Kolmogorov LUTs  : {kolmogorov_luts['candidate_count']} candidate(s), "
                f"{kolmogorov_luts['total_raw_bytes']} B -> {kolmogorov_luts['total_packed_bytes']} B "
                f"(save {kolmogorov_luts['total_saved_bytes']} B)"
            )
            for cand in kolmogorov_luts["candidates"]:
                print(
                    f"    - {cand['const_name']}[{cand['length']}]: family={cand['family']}, "
                    f"{cand['raw_bytes']} B -> {cand['packed_bytes']} B (save {cand['saved_bytes']} B)"
                )
        else:
            print("  Kolmogorov LUTs  : 0 const integer arrays >= 64 elems")
        if ns.emit_cert is not None:
            print(f"  Proof Bundle     : wrote `{ns.emit_cert}`")
        for d in mem_diags:
            print(f"error[{d.code}]: {d.message}", file=sys.stderr)
    return rc


def cmd_lift(argv: Sequence[str], *, prog: str = "zc") -> int:
    """Handle `zc lift <file.c> [-o out.zc] [--verify] [--report] [--preprocess] [--allow-raw]`."""
    parser = argparse.ArgumentParser(
        prog=f"{prog} lift",
        description="Deterministic zero-LLM C11-to-ZC lifter (zero-raw{}, zero-malloc, AARA-verified, auto-formatted).",
    )
    parser.add_argument("file", help="Path to C11 `.c` source file to lift")
    parser.add_argument("-o", "--output", dest="out_zc", default=None, help="Output `.zc` file path (default: stdout)")
    parser.add_argument("--verify", action="store_true", help="Differentially verify bit-identical stdout, exit code, UBSan, and 0-malloc vs gcc -O3")
    parser.add_argument("--report", action="store_true", help="Print lifting telemetry report")
    parser.add_argument("--preprocess", action="store_true", help="Run `gcc -E` preprocessing before C11 parsing")
    parser.add_argument("--allow-raw", action="store_true", help="Allow `raw {}` blocks for genuinely unliftable constructs")
    parser.add_argument("--flat", action="store_true", help="Use agnostic linear-memory flat lifter (`c_lift_flat`) for arbitrary C11")
    parser.add_argument("-D", "--define", dest="defines", action="append", default=[], metavar="NAME[=VAL]", help="Macro definition for `--preprocess` (repeatable)")
    parser.add_argument("-I", "--include-dir", dest="include_dirs", action="append", default=[], metavar="DIR", help="Include directory for `--preprocess` (repeatable)")

    try:
        ns = parser.parse_args(list(argv))
    except SystemExit as exc:
        return EXIT_CLI_IO if exc.code != 0 else EXIT_OK

    c_path = Path(ns.file)
    if not c_path.is_file():
        print(f"{prog} lift: error[E0002]: input file not found: `{c_path}`", file=sys.stderr)
        return EXIT_CLI_IO

    if c_path.suffix.lower() == ".rs":
        from zclang.rust_lift import (
            RustLiftError,
            format_rust_lift_report,
            lift_rust_file,
            verify_rust_lifted_equivalence,
        )

        try:
            rres = lift_rust_file(c_path, allow_raw=bool(ns.allow_raw))
        except (RustLiftError, OSError) as exc:
            print(f"{prog} lift: error[E0001]: {exc}", file=sys.stderr)
            return EXIT_CLI_IO

        if ns.out_zc is not None:
            out_path = Path(ns.out_zc)
            try:
                out_path.parent.mkdir(parents=True, exist_ok=True)
                out_path.write_text(rres.zc_source, encoding="utf-8")
            except OSError as exc:
                print(f"{prog} lift: error[E0002]: cannot write `{out_path}`: {exc}", file=sys.stderr)
                return EXIT_CLI_IO
            if ns.report:
                print(format_rust_lift_report(rres.report))
        else:
            sys.stdout.write(rres.zc_source)
            if ns.report:
                print(format_rust_lift_report(rres.report), file=sys.stderr)

        if ns.verify:
            vres = verify_rust_lifted_equivalence(
                c_path,
                rres.zc_source,
                allow_raw=bool(ns.allow_raw),
            )
            v_stream = sys.stdout if ns.out_zc is not None else sys.stderr
            if vres.passed:
                print(
                    f"{prog} lift --verify: PASS (`{c_path.name}`: bit-identical rc={vres.zc_rc} vs rustc)",
                    file=v_stream,
                )
                return EXIT_OK
            for err in vres.errors:
                print(f"{prog} lift --verify: error: {err}", file=sys.stderr)
            return EXIT_CLI_IO
        return EXIT_OK

    # Strictly lazy-import `zclang.c_lift` inside `cmd_lift` so `zc --version`/`zc doctor` stay fast!
    from zclang.c_lift import (
        CLiftError,
        format_lift_report,
        lift_c_file,
        verify_lifted_equivalence,
    )
    from zclang.c_lift_parser import CLiftParseError

    if ns.flat:
        from zclang.c_lift_flat import lift_c_flat_file

        try:
            flat_src = lift_c_flat_file(
                str(c_path),
                preprocess=bool(ns.preprocess),
                defines=tuple(ns.defines),
                include_dirs=tuple(ns.include_dirs),
            )
        except (CLiftParseError, CLiftError, OSError) as exc:
            print(f"{prog} lift --flat: error[E0001]: {exc}", file=sys.stderr)
            return EXIT_CLI_IO
        if ns.out_zc is not None:
            out_path = Path(ns.out_zc)
            try:
                out_path.parent.mkdir(parents=True, exist_ok=True)
                out_path.write_text(flat_src, encoding="utf-8")
            except OSError as exc:
                print(f"{prog} lift: error[E0002]: cannot write `{out_path}`: {exc}", file=sys.stderr)
                return EXIT_CLI_IO
        else:
            sys.stdout.write(flat_src)
        if ns.verify:
            vres = verify_lifted_equivalence(c_path, flat_src, allow_raw=False)
            v_stream = sys.stdout if ns.out_zc is not None else sys.stderr
            if vres.passed:
                zm_s = "0-malloc=OK" if vres.zero_malloc_ok else "0-malloc=N/A"
                print(
                    f"{prog} lift --flat --verify: PASS (bit-identical, UBSan=OK, {zm_s}, rc={vres.zc_rc})",
                    file=v_stream,
                )
                return EXIT_OK
            for err in vres.errors:
                print(f"{prog} lift --flat --verify: error: {err}", file=sys.stderr)
            return EXIT_CLI_IO
        return EXIT_OK

    try:
        res = lift_c_file(
            c_path,
            preprocess=bool(ns.preprocess),
            allow_raw=bool(ns.allow_raw),
            defines=tuple(ns.defines),
            include_dirs=tuple(ns.include_dirs),
        )
    except (CLiftParseError, CLiftError, OSError) as exc:
        print(f"{prog} lift: error[E0001]: {exc}", file=sys.stderr)
        return EXIT_CLI_IO

    if ns.out_zc is not None:
        out_path = Path(ns.out_zc)
        try:
            out_path.parent.mkdir(parents=True, exist_ok=True)
            out_path.write_text(res.zc_source, encoding="utf-8")
        except OSError as exc:
            print(f"{prog} lift: error[E0002]: cannot write `{out_path}`: {exc}", file=sys.stderr)
            return EXIT_CLI_IO
        if ns.report:
            print(format_lift_report(res.report))
    else:
        sys.stdout.write(res.zc_source)
        if ns.report:
            print(format_lift_report(res.report), file=sys.stderr)

    if ns.verify:
        vres = verify_lifted_equivalence(
            c_path,
            res.zc_source,
            allow_raw=bool(ns.allow_raw),
        )
        v_stream = sys.stdout if ns.out_zc is not None else sys.stderr
        if vres.passed:
            zm_s = "0-malloc=OK" if vres.zero_malloc_ok else "0-malloc=N/A"
            print(
                f"{prog} lift --verify: PASS (`{c_path.name}`: bit-identical rc={vres.zc_rc}, "
                f"fmt=OK, UBSan=OK, {zm_s})",
                file=v_stream,
            )
            return EXIT_OK
        for err in vres.errors:
            print(f"{prog} lift --verify: error: {err}", file=sys.stderr)
        return EXIT_CLI_IO

    return EXIT_OK


def _selfhost_cc_compile_c(
    cc: str,
    c_path: Path,
    out_exe: Path,
    *,
    opt: str = "O3",
    extra_c_files: Sequence[str] = (),
    include_dirs: Sequence[str] = (),
    lib_dirs: Sequence[str] = (),
    libs: Sequence[str] = (),
) -> subprocess.CompletedProcess[str]:
    """Compile C11 emitted by native `zc1` into an executable (GCC/Clang/MSVC portable)."""
    cc_stem = Path(cc).stem.lower()
    if cc_stem in ("cl", "clang-cl"):
        opt_flag = "/Od" if opt == "O0" else "/O2"
        cmd = [
            cc,
            "/nologo",
            "/std:c11",
            opt_flag,
            "/W3",
            "/UNDEBUG",
            *[f"/I{d}" for d in include_dirs],
            str(c_path),
            *extra_c_files,
            f"/Fe:{out_exe}",
        ]
        if lib_dirs or libs:
            cmd.append("/link")
            cmd.extend(f"/LIBPATH:{d}" for d in lib_dirs)
            cmd.extend(libs)
    else:
        cmd = [
            cc,
            "-std=c11",
            f"-{opt}",
            "-Wall",
            "-Wextra",
            "-Wno-unused-function",
            "-UNDEBUG",
            *[f"-I{d}" for d in include_dirs],
            str(c_path),
            *extra_c_files,
            "-o",
            str(out_exe),
            *[f"-L{d}" for d in lib_dirs],
            *[f"-l{lb}" for lb in libs],
        ]
    return subprocess.run(cmd, capture_output=True, text=True)


def ensure_selfhost_zc1_binary(*, cc: Optional[str] = None, force_rebuild: bool = False) -> Path:
    """Ensure the native self-hosted `zc1` compiler binary is built & cached in `.zc-cache/zc1/`."""
    zc_home = resolve_zc_home()
    zc1_src = zc_home / "compiler_zc" / "zc1.zc"
    if not zc1_src.is_file():
        raise FileNotFoundError(f"Self-hosted compiler source not found: {zc1_src}")

    src_bytes = zc1_src.read_bytes()
    src_hash = hashlib.sha256(src_bytes).hexdigest()[:12]
    exe_suffix = ".exe" if sys.platform == "win32" else ""
    cache_dir = zc_home / ".zc-cache" / "zc1"
    cache_dir.mkdir(parents=True, exist_ok=True)
    zc1_bin = cache_dir / f"zc1_{src_hash}{exe_suffix}"
    if zc1_bin.is_file() and not force_rebuild:
        return zc1_bin

    rc, _, _, _ = compile_source(
        src_bytes.decode("utf-8"),
        filename=str(zc1_src),
        out_bin=str(zc1_bin),
        opt="O3",
        cc=cc or "auto",
        strict_syntax=True,
    )
    if rc != EXIT_OK or not zc1_bin.is_file():
        raise RuntimeError(f"Failed to bootstrap Stage-1 native zc1 binary (rc={rc})")
    return zc1_bin


def compile_via_selfhost(
    zc_path: Path,
    *,
    out_bin: Optional[str],
    emit_c_path: Optional[str] = None,
    check_only: bool = False,
    strict_syntax: bool = False,
    cc: Optional[str] = None,
    opt: str = "O3",
    extra_c_files: Sequence[str] = (),
    include_dirs: Sequence[str] = (),
    lib_dirs: Sequence[str] = (),
    libs: Sequence[str] = (),
) -> int:
    """Compile a `.zc` module using ZC's native self-hosted `zc1` compiler."""
    zc_home = resolve_zc_home()
    stdlib_dir = zc_home / "stdlib"
    try:
        zc1_bin = ensure_selfhost_zc1_binary(cc=cc)
    except Exception as exc:
        print(f"zc --selfhost: error: {exc}", file=sys.stderr)
        return EXIT_CLI_IO

    with tempfile.TemporaryDirectory(prefix="zc_selfhost_") as td:
        td_p = Path(td)
        c_out = Path(emit_c_path) if emit_c_path else (td_p / (zc_path.stem + ".c"))
        zc1_cmd = [str(zc1_bin), str(zc_path), str(c_out), "--stdlib-dir", str(stdlib_dir)]
        if strict_syntax:
            zc1_cmd.append("--strict-syntax")
        if check_only:
            zc1_cmd.append("--check")
        proc = subprocess.run(zc1_cmd, capture_output=True, text=True)
        if proc.returncode != 0:
            msg = (proc.stderr.strip() or proc.stdout.strip() or f"zc1 exited with code {proc.returncode}")
            print(msg, file=sys.stderr)
            return EXIT_SYNTAX
        if check_only or (emit_c_path and out_bin is None):
            return EXIT_OK

        cc_bin = detect_c_compiler() if (not cc or cc == "auto") else cc
        exe_path = Path(out_bin) if out_bin else zc_path.with_suffix(".exe" if sys.platform == "win32" else "")
        if sys.platform == "win32" and exe_path.suffix.lower() != ".exe":
            exe_path = exe_path.with_suffix(".exe")
        cc_res = _selfhost_cc_compile_c(
            cc_bin,
            c_out,
            exe_path,
            opt=opt,
            extra_c_files=extra_c_files,
            include_dirs=include_dirs,
            lib_dirs=lib_dirs,
            libs=libs,
        )
        if cc_res.returncode != 0:
            print(cc_res.stderr or cc_res.stdout, file=sys.stderr)
            return EXIT_C11_BACKEND
        return EXIT_OK


def cmd_memcheck(argv: Sequence[str], *, prog: str = "zc") -> int:
    """Handle `zc memcheck <file.zc> [--valgrind] [--diag=human|ai|json] [-- args...]`."""
    tokens = list(argv)
    prog_args: List[str] = []
    if "--" in tokens:
        sep = tokens.index("--")
        prog_args = tokens[sep + 1 :]
        tokens = tokens[:sep]

    parser = argparse.ArgumentParser(
        prog=f"{prog} memcheck",
        description="Run a ZC program under ZC's embedded Valgrind-style shadow-memory checker (redzones, shadow V-bits, UAF, double-free, leak summary) + optional system Valgrind.",
    )
    parser.add_argument("file", help="Path to `.zc` file to compile and memcheck")
    parser.add_argument("--valgrind", action="store_true", help="Also run system `valgrind --leak-check=full --track-origins=yes` if installed")
    parser.add_argument("--diag", "--error-format", dest="diag", choices=["human", "ai", "json"], default="human", help="Output format (`human`, `ai`, `json`)")
    parser.add_argument("--require-proofs", "--ai-proofs", dest="require_proofs", action="store_true", help="Also enforce mandatory mathematical contracts (E5206)")
    parser.add_argument("--strict-syntax", dest="strict_syntax", action="store_true", help="Enforce canonical ZC syntax (E4002)")
    parser.add_argument("-I", dest="include_dirs", action="append", default=[], help="Extra include directory")
    parser.add_argument("-D", dest="defines", action="append", default=[], help="Preprocessor macro definition")
    parser.add_argument("--cc", default="auto", help="C11 compiler override")
    try:
        ns = parser.parse_args(tokens)
    except SystemExit as exc:
        return EXIT_CLI_IO if exc.code != 0 else EXIT_OK

    zc_path = Path(ns.file)
    try:
        source = zc_path.read_text(encoding="utf-8")
    except OSError as exc:
        print(f"{prog} memcheck: error[E0002]: cannot read `{zc_path}`: {exc}", file=sys.stderr)
        return EXIT_CLI_IO

    with tempfile.TemporaryDirectory(prefix="zc_memcheck_") as td:
        exe_path = Path(td) / ("zc_mc_bin.exe" if sys.platform == "win32" else "zc_mc_bin")
        try:
            rc, _, _, _ = compile_source(
                source,
                filename=str(zc_path),
                out_bin=str(exe_path),
                opt="O1",
                debug_lines=True,
                memcheck=True,
                require_proofs=ns.require_proofs,
                strict_syntax=ns.strict_syntax,
                include_dirs=ns.include_dirs,
                defines=ns.defines,
                cc=ns.cc,
            )
        except ZcError as err:
            for d in err.diagnostics:
                print(format_diagnostic_human(d, source), file=sys.stderr)
            return err.exit_code
        if rc != EXIT_OK:
            return rc

        run_env = dict(os.environ)
        run_env["ZC_MEMCHECK_EXIT_ON_ERR"] = "1"
        if ns.diag in ("ai", "json"):
            run_env["ZC_MEMCHECK_JSON"] = "1"
        proc = subprocess.run([str(exe_path), *prog_args], env=run_env)
        if proc.returncode != 0:
            return proc.returncode

        if ns.valgrind:
            vg_bin = shutil.which("valgrind")
            if not vg_bin:
                print(f"{prog} memcheck: warning: `valgrind` not found on PATH; skipped external Valgrind pass", file=sys.stderr)
                return EXIT_OK
            vg_exe = Path(td) / "zc_vg_bin"
            rc2, _, _, _ = compile_source(
                source,
                filename=str(zc_path),
                out_bin=str(vg_exe),
                opt="O0",
                debug_lines=True,
                memcheck=False,
                require_proofs=ns.require_proofs,
                strict_syntax=ns.strict_syntax,
                include_dirs=ns.include_dirs,
                defines=ns.defines,
                cc=ns.cc,
            )
            if rc2 != EXIT_OK:
                return rc2
            vg_proc = subprocess.run(
                [vg_bin, "--leak-check=full", "--track-origins=yes", "--error-exitcode=66", str(vg_exe), *prog_args]
            )
            return vg_proc.returncode
    return EXIT_OK


def cmd_selfhost(argv: Sequence[str], *, prog: str = "zc") -> int:
    """Self-hosted ZC v1.0 native compiler commands (`verify`, `build`, `version`)."""
    parser = argparse.ArgumentParser(
        prog=f"{prog} selfhost",
        description="Manage and verify ZC's native self-hosted v1.0 compiler (`compiler_zc/zc1.zc`).",
    )
    parser.add_argument(
        "action",
        nargs="?",
        default="verify",
        choices=["verify", "build", "version"],
        help="Action: `verify` (3-stage SHA-256 bootstrap fixed point), `build` (emit native zc1 binary), or `version`.",
    )
    parser.add_argument("-o", "--output", dest="out_bin", default=None, help="Output path for `selfhost build`")
    parser.add_argument("--cc", default="auto", help="C11 compiler override")
    try:
        ns = parser.parse_args(list(argv))
    except SystemExit as exc:
        return EXIT_CLI_IO if exc.code != 0 else EXIT_OK

    zc_home = resolve_zc_home()
    zc1_src = zc_home / "compiler_zc" / "zc1.zc"
    stdlib_dir = zc_home / "stdlib"
    cc_bin = detect_c_compiler() if (not ns.cc or ns.cc == "auto") else ns.cc

    if ns.action == "version":
        try:
            zc1_bin = ensure_selfhost_zc1_binary(cc=ns.cc)
        except Exception as exc:
            print(f"{prog} selfhost: error: {exc}", file=sys.stderr)
            return EXIT_CLI_IO
        res = subprocess.run([str(zc1_bin), "--version"], capture_output=True, text=True)
        print(res.stdout.strip())
        return res.returncode

    if ns.action == "build":
        exe_suffix = ".exe" if sys.platform == "win32" else ""
        target = Path(ns.out_bin) if ns.out_bin else (zc_home / f"zc1{exe_suffix}")
        rc, _, _, _ = compile_source(
            zc1_src.read_text(encoding="utf-8"),
            filename=str(zc1_src),
            out_bin=str(target),
            opt="O3",
            cc=ns.cc or "auto",
            strict_syntax=True,
        )
        if rc == EXIT_OK:
            print(f"[PASS] Built self-hosted native compiler: {target}")
        return rc

    # `verify`: Full 3-Stage Bit-Identical SHA-256 Bootstrap Fixed-Point Proof!
    try:
        zc1_bin = ensure_selfhost_zc1_binary(cc=ns.cc, force_rebuild=False)
    except Exception as exc:
        print(f"{prog} selfhost verify: Stage-0 bootstrap failed: {exc}", file=sys.stderr)
        return EXIT_CLI_IO

    exe_suffix = ".exe" if sys.platform == "win32" else ""
    with tempfile.TemporaryDirectory(prefix="zc_bootstrap_verify_") as td:
        td_p = Path(td)
        zc2_c = td_p / "zc2.c"
        zc3_c = td_p / "zc3.c"
        zc2_bin = td_p / f"zc2{exe_suffix}"

        r1 = subprocess.run(
            [str(zc1_bin), str(zc1_src), str(zc2_c), "--strict-syntax", "--stdlib-dir", str(stdlib_dir)],
            capture_output=True,
            text=True,
        )
        if r1.returncode != 0:
            print(f"[FAIL] Stage-1 zc1 self-compile failed:\n{r1.stdout}\n{r1.stderr}", file=sys.stderr)
            return EXIT_CLI_IO

        cc_res = _selfhost_cc_compile_c(cc_bin, zc2_c, zc2_bin, opt="O3")
        if cc_res.returncode != 0:
            print(f"[FAIL] Stage-2 C11 link failed:\n{cc_res.stderr}", file=sys.stderr)
            return EXIT_C11_BACKEND

        r2 = subprocess.run(
            [str(zc2_bin), str(zc1_src), str(zc3_c), "--strict-syntax", "--stdlib-dir", str(stdlib_dir)],
            capture_output=True,
            text=True,
        )
        if r2.returncode != 0:
            print(f"[FAIL] Stage-2 zc2 self-compile failed:\n{r2.stdout}\n{r2.stderr}", file=sys.stderr)
            return EXIT_CLI_IO

        sha2 = hashlib.sha256(zc2_c.read_bytes()).hexdigest()
        sha3 = hashlib.sha256(zc3_c.read_bytes()).hexdigest()
        if sha2 != sha3:
            print(f"[FAIL] Bootstrap fixed-point mismatch!\n  SHA256(zc2.c) = {sha2}\n  SHA256(zc3.c) = {sha3}", file=sys.stderr)
            return EXIT_C11_BACKEND

        print(f"[PASS] Stage-1 zc1 -> zc2.c: {r1.stdout.strip()}")
        print(f"[PASS] Stage-2 zc2 -> zc3.c: {r2.stdout.strip()}")
        print(f"[PASS] 3-STAGE BIT-IDENTICAL FIXED POINT VERIFIED: SHA256 = {sha2}")
        return EXIT_OK


def cmd_inspect(argv: Sequence[str], *, prog: str = "zc") -> int:
    """Agent-first Sovereign Binary & `.zc.capsule` inspector (`zc inspect`)."""
    from zclang.binary_tap import inspect_binary_or_capsule

    ap = argparse.ArgumentParser(prog=f"{prog} inspect")
    ap.add_argument("input_path")
    ap.add_argument("--fn", default=None, dest="fn_name")
    ap.add_argument("--force-lift", action="store_true", dest="force_lift")
    ap.add_argument("--lens", action="store_true", dest="emit_lens")
    ap.add_argument("-o", "--output", default=None, dest="out_zcv3")
    ap.add_argument("--validate-roundtrip", default=None, dest="validate_src")
    ns = ap.parse_args(list(argv))
    try:
        rep = inspect_binary_or_capsule(
            ns.input_path,
            fn_name=ns.fn_name,
            force_lift=ns.force_lift,
            emit_lens=ns.emit_lens,
            out_zcv3=ns.out_zcv3,
            validate_src=ns.validate_src,
        )
    except Exception as exc:
        print(json.dumps({"ok": False, "error": str(exc)}, indent=2, sort_keys=True))
        return EXIT_CLI_IO
    print(json.dumps(rep, indent=2, sort_keys=True))
    return EXIT_OK if rep.get("ok") else EXIT_CLI_IO


def cmd_capsule(argv: Sequence[str], *, prog: str = "zc") -> int:
    """Unified Sovereign `ZcCapsule v3` Pullback Atlas CLI:
      zc capsule ingest <path.{c,rs,py,zc}> --fn <name> -o <out.zcv3> [--v2]
      zc capsule inspect <in.zcv3>
      zc capsule lens <in.zcv3> [--fn <name>] [-o <out.zc>]
      zc capsule simplify [expr] [--demo] [--fib-n N] [--mod M]
      zc capsule optimize [--demo] [--souper-shift N] [--arch ARCH]
      zc capsule tournament [--check]
      zc capsule audit
    """
    from zclang.capsule_v3 import (
        decode_capsule_v3,
        pack_capsule_v3_from_python_fn,
        pack_capsule_v3_from_zc_fn,
        render_capsule_v3_as_zc,
        run_sovereign_codebase_audit,
    )
    from zclang.tap_clang_ast import tap_clang_ast_to_capsule_v3
    from zclang.tap_rust_mir import tap_rust_mir_to_capsule_v3

    ap = argparse.ArgumentParser(prog=f"{prog} capsule")
    sp = ap.add_subparsers(dest="cap_cmd", required=True)

    p_ing = sp.add_parser("ingest", help="Ingest C/Rust/Python/ZC into sealed binary ZcCapsule v3 (or v2 via --v2)")
    p_ing.add_argument("input_path")
    p_ing.add_argument("--fn", required=True, dest="fn_name")
    p_ing.add_argument("-o", "--output", required=True, dest="out_path")
    p_ing.add_argument("--mem", default="", help="Python mem params e.g. dst:rw,src:ro")
    p_ing.add_argument("--mod-prime", type=int, default=0, dest="mod_prime")
    p_ing.add_argument("--v2", action="store_true", help="Emit ZcCapsule v2 via capsule_border + py_dyn_lift report (.py only)")

    p_ins = sp.add_parser("inspect", help="Inspect binary ZcCapsule v3 metadata as JSON")
    p_ins.add_argument("input_path")

    p_len = sp.add_parser("lens", help="Project binary ZcCapsule v3 back into canonical .zc")
    p_len.add_argument("input_path")
    p_len.add_argument("--fn", default="capsule_entry", dest="fn_name")
    p_len.add_argument("-o", "--output", default=None, dest="out_path")

    p_smp = sp.add_parser("simplify", help="Run nested loop-pair fixpoint simplification and algebraic law verification")
    p_smp.add_argument("expr", nargs="?", default=None)
    p_smp.add_argument("--demo", action="store_true")
    p_smp.add_argument("--fib-n", type=int, default=10, dest="fib_n")
    p_smp.add_argument("--mod", type=int, default=998244353, dest="mod_val")

    p_opt = sp.add_parser("optimize", help="Run Souper BV, NetKAT policy, Highway SIMD target selection, self-superoptimizer, and silicon dialects")
    p_opt.add_argument("--demo", action="store_true")
    p_opt.add_argument("--souper-shift", type=int, default=3, dest="souper_shift")
    p_opt.add_argument("--arch", default="", help="Override host arch for Highway SIMD target selection")
    p_opt.add_argument("--superopt-word", default="S,S,X,S", dest="superopt_word", help="Comma-separated 2x2 generator word for BFS projective superoptimization")

    p_trn = sp.add_parser("tournament", help="Discover native backends and rank deterministically via exact Q20 NNUE")
    p_trn.add_argument("--check", action="store_true")

    sp.add_parser("audit", help="Audit sovereign reachability and zero-float/Div purity")

    ns = ap.parse_args(list(argv))
    if ns.cap_cmd == "audit":
        rep = run_sovereign_codebase_audit(resolve_zc_home())
        print(json.dumps(rep, indent=2, sort_keys=True))
        return EXIT_OK if rep["ok"] else EXIT_CLI_IO

    if ns.cap_cmd == "optimize":
        import platform as _platform
        from zclang.google_harvest_opt import (
            BvBinary,
            BvConst,
            BvVar,
            Drop,
            Filter,
            Modify,
            Pass,
            Seq,
            Union as NetKatUnion,
            highway_detect_host_capability,
            highway_select_target,
            netkat_optimize,
            souper_optimize,
        )
        from zclang.silicon_dialect import load_default_dialects

        # 1. Souper bitvector optimization: x * (2^k) -> x << k, then + 0 -> simplified
        k = max(0, min(16, int(ns.souper_shift)))
        bv_in = BvBinary(
            "add",
            BvBinary("mul", BvVar("x", 64), BvConst(1 << k, 64), 64),
            BvConst(0, 64),
            64,
        )
        bv_opt, bv_rules = souper_optimize(bv_in)

        # 2. NetKAT policy optimization: redundant filter / drop elimination
        nk_in = NetKatUnion(
            Seq(Filter("port", 80), Seq(Filter("port", 80), Modify("qos", 1))),
            Seq(Drop(), Pass()),
        )
        nk_opt = netkat_optimize(nk_in)

        # 3. Highway SIMD target selection
        cap = highway_detect_host_capability()
        selected_target = highway_select_target(cap)
        arch = ns.arch.strip() or getattr(cap, "arch", _platform.machine())

        # 4. Silicon dialect registry
        dialects = load_default_dialects()
        dialect_names = sorted(str(f) for f in getattr(dialects, "loaded_files", ()))
        silicon_op_count = len(getattr(dialects, "silicon_ops", {}))

        # 5. Projective algebraic BFS self-superoptimization (zero floats / exact mod p)
        from zclang.self_superoptimizer import fmt_proj, superoptimize_word

        sup_mod = 998244353
        sup_gens = {
            "S": ((1, 1), (0, 1)),
            "X": ((0, 1), (1, 0)),
            "Z": ((1, 0), (0, sup_mod - 1)),
        }
        raw_word = [tok.strip() for tok in ns.superopt_word.split(",") if tok.strip()]
        valid_word = [tok for tok in raw_word if tok in sup_gens] or ["S", "S", "X", "S"]
        sup_scalar, sup_min_word, sup_explored = superoptimize_word(sup_gens, valid_word, max_depth=4, mod=sup_mod)

        print(json.dumps({
            "ok": True,
            "souper": {
                "input": repr(bv_in),
                "optimized": repr(bv_opt),
                "rules_applied": list(bv_rules),
            },
            "netkat": {
                "input": repr(nk_in),
                "optimized": repr(nk_opt),
            },
            "highway": {
                "arch": arch,
                "selected_target": getattr(selected_target, "name", str(selected_target)),
            },
            "self_superoptimizer": {
                "input_word": valid_word,
                "minimal_word": sup_min_word,
                "formatted": fmt_proj(sup_scalar, sup_min_word, sup_mod),
                "states_explored": sup_explored,
            },
            "silicon_dialects": {
                "count": len(dialect_names),
                "silicon_op_count": silicon_op_count,
                "files": dialect_names,
            },
        }, indent=2, sort_keys=True))
        return EXIT_OK

    if ns.cap_cmd == "simplify":
        import ast as _ast
        from zclang.auto_law_discovery import mat_pow
        from zclang.coupled_pair_blackbox import exact_fib_mod, exact_ising_sum, extract_outer_scale
        from zclang.loop_pair_simplifier import eval_arith, fmt_expr, op as lps_op, simplify_fixpoint, var as lps_var

        def _parse_lps(node: _ast.AST) -> Any:
            if isinstance(node, _ast.Name):
                return lps_var(node.id)
            if isinstance(node, _ast.Constant) and isinstance(node.value, int) and not isinstance(node.value, bool):
                return node.value
            if isinstance(node, _ast.UnaryOp) and isinstance(node.op, _ast.USub):
                v = _parse_lps(node.operand)
                if isinstance(v, int):
                    return -v
                return lps_op("neg", v)
            if isinstance(node, _ast.Call) and isinstance(node.func, _ast.Name):
                return lps_op(node.func.id, *(_parse_lps(a) for a in node.args))
            raise ValueError(f"unsupported simplify expression node: {type(node).__name__}")

        if ns.expr and not ns.demo:
            expr_ast = _parse_lps(_ast.parse(ns.expr, mode="eval").body)
        else:
            expr_ast = lps_op(
                "mul",
                5,
                lps_op("neg", lps_op("neg", lps_op("intt", lps_op("ntt", lps_op("abs", lps_op("abs", lps_var("x"))))))),
            )
        simp_expr, hist = simplify_fixpoint(expr_ast)
        scale, core = extract_outer_scale(simp_expr)
        fib_n = max(0, int(ns.fib_n))
        mod_v = int(ns.mod_val)
        fib_val = exact_fib_mod(fib_n, mod_v)
        mat_fib = mat_pow([[1, 1], [1, 0]], fib_n, mod_v)[0][1]
        ising_n = fib_n if fib_n <= 6 else 4
        ising_val = exact_ising_sum(ising_n, mod_v)
        arith_check = eval_arith(lps_op("neg", lps_op("neg", lps_var("x"))), {"x": 7})
        print(json.dumps({
            "ok": (fib_val == mat_fib and arith_check == 7),
            "input": fmt_expr(expr_ast),
            "simplified": fmt_expr(simp_expr),
            "fixpoint_steps": len(hist),
            "outer_scale": scale,
            "core": fmt_expr(core),
            "fib_n": fib_n,
            "fib_mod": fib_val,
            "mat_pow_fib_match": (fib_val == mat_fib),
            "ising_n": ising_n,
            "ising_sum_mod": ising_val,
            "eval_arith_check": arith_check,
        }, indent=2, sort_keys=True))
        return EXIT_OK

    if ns.cap_cmd == "tournament":
        from zclang.backend_tournament import discover_backends, exact_median, format_ratio_x
        from zclang.nnue_q20 import NnueQ20Model, NnueQ20State, conformal_prune, eval_q20, pack_4trits

        disc = discover_backends(verify_exec=False)
        model = NnueQ20Model(
            n_features=4,
            n_hidden=1,
            w1_packed=bytearray([pack_4trits(1, 1, 1, 0)]),
            b1_q20=[65536],
            w2_packed=bytearray([pack_4trits(1, 0, 0, 0)]),
            b2_q20=0,
        )
        name_bonus = {"gcc": 32768, "clang": 32768, "zig_cc": 16384}
        scores_q20: List[int] = []
        ranked: List[Dict[str, object]] = []
        for idx, bi in enumerate(disc.backends):
            bit = 1 << (idx if idx < 4 else 3)
            st = NnueQ20State(active_mask=bit, acc_q20=[65536 + name_bonus.get(bi.name, 0)])
            sc = eval_q20(model, st)
            scores_q20.append(sc)
            ranked.append({
                "name": bi.name,
                "executable": bi.executable,
                "score_q20": sc,
            })
        kept = conformal_prune(scores_q20, 65536) if scores_q20 else []
        med = exact_median(scores_q20) if scores_q20 else exact_median([0])
        top_score = max(scores_q20) if scores_q20 else 0
        ratio = format_ratio_x(top_score, med) if med != 0 else "0.00x"
        print(json.dumps({
            "ok": True,
            "mode": "check" if ns.check else "rank",
            "backend_count": len(disc.backends),
            "backends": ranked,
            "kept_indices": kept,
            "median_score_q20": str(med),
            "top_to_median_ratio": ratio,
        }, indent=2, sort_keys=True))
        return EXIT_OK

    in_path = Path(ns.input_path)
    if not in_path.is_file():
        print(f"error: file not found: {in_path}", file=sys.stderr)
        return EXIT_CLI_IO

    if ns.cap_cmd == "ingest":
        src = in_path.read_text(encoding="utf-8")
        ext = in_path.suffix.lower()
        if ns.v2:
            if ext != ".py":
                print("error: --v2 ingest currently supports .py files only", file=sys.stderr)
                return EXIT_CLI_IO
            from zclang.capsule_border import fnv1a64_capsule, pack_capsule_from_python_fn
            from zclang.py_dyn_lift import lift_python_fn

            blob_v2 = pack_capsule_from_python_fn(src, mod_prime=ns.mod_prime)
            lift_rep = lift_python_fn(src)
            Path(ns.out_path).write_bytes(blob_v2)
            print(json.dumps({
                "ok": True,
                "version": 2,
                "input": str(in_path),
                "output": ns.out_path,
                "bytes": len(blob_v2),
                "fnv1a64": hex(fnv1a64_capsule(blob_v2)),
                "lifted_fn_name": lift_rep.name,
                "lifted_mode": lift_rep.mode,
                "ret_mask": lift_rep.ret_mask,
                "ringed_pow_collapses": lift_rep.ringed_pow_collapses,
            }, sort_keys=True))
            return EXIT_OK
        if ext == ".c":
            blob = tap_clang_ast_to_capsule_v3(src, ns.fn_name, mod_prime=ns.mod_prime).capsule_bytes
        elif ext == ".rs":
            blob = tap_rust_mir_to_capsule_v3(src, ns.fn_name, mod_prime=ns.mod_prime).capsule_bytes
        elif ext == ".zc":
            blob = pack_capsule_v3_from_zc_fn(src, ns.fn_name, mod_prime=ns.mod_prime)
        elif ext == ".py":
            mem_map: Dict[str, Tuple[int, bool]] = {}
            if ns.mem:
                for idx, tok in enumerate(ns.mem.split(",")):
                    nm, mode = tok.strip().split(":", 1)
                    mem_map[nm.strip()] = (idx, mode.strip().lower() == "rw")
            blob = pack_capsule_v3_from_python_fn(src, mem_params=mem_map, mod_prime=ns.mod_prime)
        else:
            print(f"error: unsupported extension `{ext}` (expected .c, .rs, .py, .zc)", file=sys.stderr)
            return EXIT_CLI_IO
        Path(ns.out_path).write_bytes(blob)
        dec = decode_capsule_v3(blob)
        print(json.dumps({
            "ok": True,
            "input": str(in_path),
            "output": ns.out_path,
            "bytes": len(blob),
            "regions": dec.region_count,
            "nodes": dec.node_count,
            "link_section": dec.link_section,
            "egraph_cert_hash": hex(dec.egraph_cert_hash),
        }, sort_keys=True))
        return EXIT_OK

    blob = in_path.read_bytes()
    if ns.cap_cmd == "inspect":
        dec = decode_capsule_v3(blob)
        print(json.dumps({
            "magic": hex(dec.magic),
            "version": dec.version,
            "bytes": len(blob),
            "region_count": dec.region_count,
            "node_count": dec.node_count,
            "entry_region": dec.entry_region,
            "param_count": dec.param_count,
            "mem_region_count": dec.mem_region_count,
            "law_mask": dec.law_mask,
            "req_caps": dec.req_caps,
            "silicon_effect_mask": dec.silicon_effect_mask,
            "flags": dec.flags,
            "tap_id": (dec.flags >> 4) & 0xF,
            "egraph_cert_hash": hex(dec.egraph_cert_hash),
            "witness_hash": hex(dec.witness_hash),
            "link_section": dec.link_section,
        }, indent=2, sort_keys=True))
        return EXIT_OK

    rendered = render_capsule_v3_as_zc(blob, fn_name=ns.fn_name)
    if ns.out_path:
        Path(ns.out_path).write_text(rendered, encoding="utf-8")
    else:
        print(rendered, end="")
    return EXIT_OK


def cmd_zcm(argv: Sequence[str], *, prog: str = "zc") -> int:
    """CHIR-inspired zero-copy binary module cache (`.zcm`) CLI:
      zc zcm emit <input.zc> -o <out.zcm> [--closed-world] [--capsule <cap.zcv3>]
      zc zcm verify <file.zcm>
      zc zcm cache <input.zc> --cache-dir <dir> [--name <mod>] [--closed-world]
      zc zcm opt [--demo | <spec.json>]
    """
    import hashlib as _hashlib
    from zclang.cangjie_chir_opt import (
        ChirAlloc,
        ChirCallSite,
        ChirFunction,
        ZCM_ESC_ARG_ESCAPE,
        ZCM_ESC_GLOBAL_ESCAPE,
        ZCM_ESC_NO_ESCAPE,
        ZCM_FLAG_CLOSED_WORLD,
        ZCM_FLAG_HAS_CAPSULE,
        ZCM_SYM_FLAG_EXPORTED,
        ZCM_SYM_FN,
        ZCM_SYM_STRUCT,
        ZcmModule,
        ZcmModuleCache,
        ZcmSymbol,
        ZcmValidationError,
        analyze_escapes,
        compute_module_fingerprint,
        compute_zcm_crc32,
        decode_zcm,
        devirtualize_ir,
        encode_zcm,
        fnv1a_32,
    )

    ap = argparse.ArgumentParser(prog=f"{prog} zcm")
    sp = ap.add_subparsers(dest="zcm_cmd", required=True)

    p_emit = sp.add_parser("emit", help="Emit a CRC-32-verified .zcm module cache from a .zc source file")
    p_emit.add_argument("input_path")
    p_emit.add_argument("-o", "--output", required=True, dest="out_path")
    p_emit.add_argument("--closed-world", action="store_true", dest="closed_world")
    p_emit.add_argument("--capsule", default=None, dest="capsule_path")

    p_ver = sp.add_parser("verify", help="Decode and verify magic, bounds, and IEEE CRC-32 of a .zcm file")
    p_ver.add_argument("input_path")

    p_cache = sp.add_parser("cache", help="Incremental SHA-256-keyed .zcm cache lookup/build")
    p_cache.add_argument("input_path")
    p_cache.add_argument("--cache-dir", required=True, dest="cache_dir")
    p_cache.add_argument("--name", default=None, dest="mod_name")
    p_cache.add_argument("--closed-world", action="store_true", dest="closed_world")

    p_opt = sp.add_parser("opt", help="Run CHIR devirtualization + zero-GC escape analysis")
    p_opt.add_argument("spec_path", nargs="?", default=None)
    p_opt.add_argument("--demo", action="store_true")

    ns = ap.parse_args(list(argv))

    def _collect_zc_symbols(src_text: str, filename: str) -> Tuple[List[ZcmSymbol], List[ChirFunction]]:
        from zclang.ast import FnDef, StructDef
        from zclang.parser import parse_source

        prog_ast = parse_source(src_text, filename)
        syms: List[ZcmSymbol] = []
        chir_fns: List[ChirFunction] = []
        for idx, item in enumerate(prog_ast.items):
            if isinstance(item, FnDef):
                syms.append(ZcmSymbol(
                    name=item.name,
                    kind=ZCM_SYM_FN,
                    flags=ZCM_SYM_FLAG_EXPORTED,
                    sig_hash=fnv1a_32(item.name.encode("utf-8")),
                    target_id=idx,
                ))
                chir_fns.append(ChirFunction(name=item.name, is_exported=True, target_id=idx))
            elif isinstance(item, StructDef):
                syms.append(ZcmSymbol(
                    name=item.name,
                    kind=ZCM_SYM_STRUCT,
                    flags=ZCM_SYM_FLAG_EXPORTED,
                    sig_hash=fnv1a_32(item.name.encode("utf-8")),
                    target_id=idx,
                ))
        return syms, chir_fns

    if ns.zcm_cmd == "emit":
        in_path = Path(ns.input_path)
        if not in_path.is_file():
            print(f"error: file not found: {in_path}", file=sys.stderr)
            return EXIT_CLI_IO
        src_bytes = in_path.read_bytes()
        src_text = src_bytes.decode("utf-8")
        try:
            syms, _ = _collect_zc_symbols(src_text, str(in_path))
        except Exception as exc:
            print(f"error: failed to parse {in_path}: {exc}", file=sys.stderr)
            return EXIT_CLI_IO
        cap_payload = b""
        if ns.capsule_path:
            cp = Path(ns.capsule_path)
            if not cp.is_file():
                print(f"error: capsule file not found: {cp}", file=sys.stderr)
                return EXIT_CLI_IO
            cap_payload = cp.read_bytes()
        fp = compute_module_fingerprint(src_bytes)
        cap_sha = _hashlib.sha256(cap_payload).digest() if cap_payload else b"\x00" * 32
        mod_flags = ZCM_FLAG_CLOSED_WORLD if ns.closed_world else 0
        if cap_payload:
            mod_flags |= ZCM_FLAG_HAS_CAPSULE
        mod = ZcmModule(
            source_sha256=fp,
            capsule_sha256=cap_sha,
            flags=mod_flags,
            symbols=tuple(syms),
            payload=cap_payload,
        )
        blob = encode_zcm(mod)
        out_path = Path(ns.out_path)
        out_path.parent.mkdir(parents=True, exist_ok=True)
        out_path.write_bytes(blob)
        print(json.dumps({
            "ok": True,
            "input": str(in_path),
            "output": str(out_path),
            "bytes": len(blob),
            "crc32": hex(compute_zcm_crc32(blob)),
            "source_sha256": fp.hex(),
            "symbol_count": len(syms),
            "has_capsule": bool(cap_payload),
        }, indent=2, sort_keys=True))
        return EXIT_OK

    if ns.zcm_cmd == "verify":
        in_path = Path(ns.input_path)
        if not in_path.is_file():
            print(f"error: file not found: {in_path}", file=sys.stderr)
            return EXIT_CLI_IO
        data = in_path.read_bytes()
        try:
            mod = decode_zcm(data)
        except ZcmValidationError as exc:
            print(json.dumps({"ok": False, "path": str(in_path), "error": str(exc)}, indent=2, sort_keys=True))
            return EXIT_CLI_IO
        print(json.dumps({
            "ok": True,
            "path": str(in_path),
            "bytes": len(data),
            "crc32": hex(compute_zcm_crc32(data)),
            "source_sha256": mod.source_sha256.hex(),
            "capsule_sha256": mod.capsule_sha256.hex(),
            "flags": mod.flags,
            "symbol_count": len(mod.symbols),
            "symbols": [s.name for s in mod.symbols],
            "layout_count": len(mod.layouts),
            "escape_count": len(mod.escapes),
            "payload_bytes": len(mod.payload),
        }, indent=2, sort_keys=True))
        return EXIT_OK

    if ns.zcm_cmd == "cache":
        in_path = Path(ns.input_path)
        if not in_path.is_file():
            print(f"error: file not found: {in_path}", file=sys.stderr)
            return EXIT_CLI_IO
        src_bytes = in_path.read_bytes()
        src_text = src_bytes.decode("utf-8")
        try:
            _, chir_fns = _collect_zc_symbols(src_text, str(in_path))
        except Exception as exc:
            print(f"error: failed to parse {in_path}: {exc}", file=sys.stderr)
            return EXIT_CLI_IO
        mod_name = ns.mod_name or in_path.stem
        cache = ZcmModuleCache(ns.cache_dir)
        mod, hit = cache.get_or_build(
            module_name=mod_name,
            source_bytes=src_bytes,
            dep_fingerprints=(),
            functions=chir_fns,
            impl_map={},
            closed_world=bool(ns.closed_world),
        )
        print(json.dumps({
            "ok": True,
            "module": mod_name,
            "cache_dir": ns.cache_dir,
            "cache_hit": hit,
            "hits": cache.hits,
            "misses": cache.misses,
            "source_sha256": mod.source_sha256.hex(),
            "symbol_count": len(mod.symbols),
            "escape_count": len(mod.escapes),
        }, indent=2, sort_keys=True))
        return EXIT_OK

    # opt
    if ns.spec_path and not ns.demo:
        spec_p = Path(ns.spec_path)
        if not spec_p.is_file():
            print(f"error: spec file not found: {spec_p}", file=sys.stderr)
            return EXIT_CLI_IO
        spec = json.loads(spec_p.read_text(encoding="utf-8"))
        impl_map: Dict[str, List[str]] = {str(k): [str(v) for v in vs] for k, vs in spec.get("impl_map", {}).items()}
        closed_world = bool(spec.get("closed_world", True))
        fns: List[ChirFunction] = []
        for idx, f in enumerate(spec.get("functions", [])):
            fn_name = str(f["name"])
            calls = tuple(
                ChirCallSite(
                    site_id=str(c.get("site_id", f"{fn_name}.c{ci}")),
                    kind=str(c.get("kind", "direct")),
                    iface_or_slot=str(c.get("iface_or_slot", c.get("interface", ""))),
                    target=(str(c["target"]) if c.get("target") is not None else None),
                    is_final=bool(c.get("is_final", False)),
                )
                for ci, c in enumerate(f.get("calls", []))
            )
            allocs = tuple(
                ChirAlloc(
                    alloc_id=str(a.get("alloc_id", f"{fn_name}.a{ai}")),
                    sym_name=str(a.get("sym_name", fn_name)),
                    size_bytes=int(a.get("size_bytes", 16)),
                    returned=bool(a.get("returned", False)),
                    passed_to_unknown_arg=bool(a.get("passed_to_unknown_arg", False)),
                    stored_to_global=bool(a.get("stored_to_global", False)),
                    stored_to_escaping_ref=bool(a.get("stored_to_escaping_ref", False)),
                    captured_by_spawn=bool(a.get("captured_by_spawn", False)),
                    sroa_compatible=bool(a.get("sroa_compatible", True)),
                )
                for ai, a in enumerate(f.get("allocs", []))
            )
            fns.append(ChirFunction(
                name=fn_name,
                target_id=int(f.get("target_id", idx)),
                calls=calls,
                allocs=allocs,
                is_final=bool(f.get("is_final", False)),
                is_pure=bool(f.get("is_pure", False)),
                is_exported=bool(f.get("is_exported", True)),
            ))
    else:
        impl_map = {"Codec": ["fast_encode"]}
        closed_world = True
        fns = [
            ChirFunction(
                name="entry",
                target_id=0,
                calls=(ChirCallSite(site_id="entry.c0", kind="vtable", iface_or_slot="Codec"),),
                allocs=(
                    ChirAlloc(alloc_id="entry.a0", sym_name="entry", size_bytes=32),
                    ChirAlloc(alloc_id="entry.a1", sym_name="entry", size_bytes=64, returned=True),
                    ChirAlloc(alloc_id="entry.a2", sym_name="entry", size_bytes=128, stored_to_global=True),
                ),
                is_exported=True,
            ),
            ChirFunction(name="fast_encode", target_id=1, is_final=True, is_pure=True),
        ]

    devirt = devirtualize_ir(fns, impl_map, closed_world=closed_world)
    sym_idx = {fn.name: i for i, fn in enumerate(devirt.functions)}
    escapes = analyze_escapes(devirt.functions, sym_idx)
    tier_name = {
        ZCM_ESC_NO_ESCAPE: "NO_ESCAPE",
        ZCM_ESC_ARG_ESCAPE: "ARG_ESCAPE",
        ZCM_ESC_GLOBAL_ESCAPE: "GLOBAL_ESCAPE",
    }
    direct_calls = sum(
        1 for fn in devirt.functions for cs in fn.calls if cs.kind == "direct"
    )
    print(json.dumps({
        "ok": True,
        "closed_world": closed_world,
        "devirtualized_count": devirt.folded_count,
        "folded_sites": [list(pair) for pair in devirt.folded_sites],
        "direct_calls": direct_calls,
        "escapes": [
            {
                "sym_index": e.sym_index,
                "tier": tier_name.get(e.tier, str(e.tier)),
                "max_bytes": e.max_bytes,
                "flags": e.flags,
            }
            for e in escapes
        ],
    }, indent=2, sort_keys=True))
    return EXIT_OK


def cmd_posix(argv: Sequence[str], *, prog: str = "zc") -> int:
    """POSIX zero-syscall escape-analysis catalog & classification CLI:
      zc posix catalog
    """
    from zclang.posix_escape_lowering import POSIX_SYSCALL_CATALOG, posix_catalog_summary

    parser = argparse.ArgumentParser(prog=f"{prog} posix", description="Inspect POSIX.1-2017 zero-syscall lowering catalog.")
    sp = parser.add_subparsers(dest="posix_cmd", required=True)
    sp.add_parser("catalog", help="Print POSIX_SYSCALL_CATALOG and tier summary as JSON")
    try:
        ns = parser.parse_args(list(argv))
    except SystemExit as exc:
        return EXIT_OK if exc.code == 0 else EXIT_CLI_IO
    if ns.posix_cmd == "catalog":
        print(json.dumps({
            "summary": posix_catalog_summary(),
            "catalog": dict(sorted(POSIX_SYSCALL_CATALOG.items())),
        }, indent=2, sort_keys=True))
        return EXIT_OK
    return EXIT_CLI_IO


def cmd_zword(argv: Sequence[str], *, prog: str = "zc") -> int:
    """Binary reverse-engineering & concrete execution-verification engines (`zc zword`)."""
    from zclang.zword_harvest import (
        analyze_callee_effects,
        diff_elf64_binaries,
        emulate_elf64_function,
        index_strings_and_sigs,
        recover_jump_tables,
        sweep_elf64_provenance,
    )
    from zclang.binary_tap import decode_a64_stream, decode_x86_64_stream

    if not argv or argv[0] in ("-h", "--help"):
        print(
            f"usage: {prog} zword <inspect|diff|emulate|sigs> ...",
            file=sys.stderr,
        )
        return EXIT_OK if argv else EXIT_CLI_IO

    action = argv[0]
    rest = list(argv[1:])

    try:
        if action == "inspect":
            if len(rest) != 1:
                print(f"usage: {prog} zword inspect <elf>", file=sys.stderr)
                return EXIT_CLI_IO
            data = Path(rest[0]).read_bytes()
            sweep = sweep_elf64_provenance(data)
            effects = analyze_callee_effects(sweep)
            jump_tables: Dict[str, List[Dict[str, Any]]] = {}
            arch = sweep["arch"]
            for fn in sweep["functions"]:
                fo = fn["file_off"]
                sz = fn["size_bytes"]
                raw = data[fo : fo + sz]
                if arch == "aarch64":
                    insns = decode_a64_stream(raw, base_file_off=fo, base_vaddr=fn["vaddr"])
                elif arch == "x86_64":
                    insns = decode_x86_64_stream(raw, base_file_off=fo, base_vaddr=fn["vaddr"])
                else:
                    insns = []
                jts = recover_jump_tables(insns, arch)
                if jts:
                    jump_tables[fn["name"]] = jts
            report = {
                "effects": effects,
                "jump_tables": jump_tables,
                "sweep": sweep,
            }
            print(json.dumps(report, indent=2, sort_keys=True))
            return EXIT_OK

        if action == "diff":
            if len(rest) != 2:
                print(f"usage: {prog} zword diff <elf_a> <elf_b>", file=sys.stderr)
                return EXIT_CLI_IO
            data_a = Path(rest[0]).read_bytes()
            data_b = Path(rest[1]).read_bytes()
            report = diff_elf64_binaries(data_a, data_b)
            print(json.dumps(report, indent=2, sort_keys=True))
            return EXIT_OK

        if action == "emulate":
            if len(rest) < 2:
                print(f"usage: {prog} zword emulate <elf> <fn_name> [arg0 arg1 ...]", file=sys.stderr)
                return EXIT_CLI_IO
            data = Path(rest[0]).read_bytes()
            fn_name = rest[1]
            fn_args = [int(tok, 0) for tok in rest[2:]]
            report = emulate_elf64_function(data, fn_name, fn_args)
            print(json.dumps(report, indent=2, sort_keys=True))
            return EXIT_OK

        if action == "sigs":
            if len(rest) != 1:
                print(f"usage: {prog} zword sigs <elf>", file=sys.stderr)
                return EXIT_CLI_IO
            data = Path(rest[0]).read_bytes()
            report = index_strings_and_sigs(data)
            print(json.dumps(report, indent=2, sort_keys=True))
            return EXIT_OK

        print(f"{prog}: error: unknown zword subcommand `{action}`", file=sys.stderr)
        return EXIT_CLI_IO
    except (OSError, ValueError) as exc:
        print(f"{prog}: error: {exc}", file=sys.stderr)
        return EXIT_CLI_IO


def main(argv: Optional[Sequence[str]] = None, *, prog: Optional[str] = None) -> int:
    cli_prog = prog if prog is not None else _default_prog_name()
    raw_argv = list(sys.argv[1:] if argv is None else argv)

    if raw_argv:
        sub = raw_argv[0]
        if sub in ("--version", "-V"):
            print(ZC_VERSION_BANNER)
            return EXIT_OK
        if sub == "doctor":
            from zclang.doctor import run_doctor

            return run_doctor(raw_argv[1:])
        if sub == "explain":
            return cmd_explain(raw_argv[1:], prog=cli_prog)
        if sub == "fix":
            return cmd_fix(raw_argv[1:], prog=cli_prog)
        if sub == "verify":
            return cmd_verify(raw_argv[1:], prog=cli_prog)
        if sub == "bridge":
            return cmd_bridge(raw_argv[1:], prog=cli_prog)
        if sub == "holes":
            return cmd_holes(raw_argv[1:], prog=cli_prog)
        if sub == "synth":
            return cmd_synth(raw_argv[1:], prog=cli_prog)
        if sub == "agent-loop":
            return cmd_agent_loop(raw_argv[1:], prog=cli_prog)
        if sub == "inspect-fn":
            from zclang.oracle import cmd_inspect_fn

            return cmd_inspect_fn(raw_argv[1:], prog=cli_prog)
        if sub == "query":
            from zclang.oracle import cmd_query

            return cmd_query(raw_argv[1:], prog=cli_prog)
        if sub == "lean":
            from zclang.oracle import cmd_lean

            return cmd_lean(raw_argv[1:], prog=cli_prog)
        if sub == "arxiv":
            from zclang.oracle import cmd_arxiv

            return cmd_arxiv(raw_argv[1:], prog=cli_prog)
        if sub == "proof-gate":
            from zclang.oracle import cmd_proof_gate

            return cmd_proof_gate(raw_argv[1:], prog=cli_prog)
        if sub == "diff-contracts":
            from zclang.oracle import cmd_diff_contracts

            return cmd_diff_contracts(raw_argv[1:], prog=cli_prog)
        if sub == "pack":
            return cmd_pack(raw_argv[1:], prog=cli_prog)
        if sub == "mem-plan":
            return cmd_mem_plan(raw_argv[1:], prog=cli_prog)
        if sub == "audit":
            return cmd_audit(raw_argv[1:], prog=cli_prog)
        if sub == "devtools":
            from zclang.devtools import cmd_devtools

            return cmd_devtools(raw_argv[1:], prog=cli_prog)
        if sub == "lift":
            return cmd_lift(raw_argv[1:], prog=cli_prog)
        if sub == "pkg":
            from zclang.pkg_manager import cmd_pkg

            return cmd_pkg(raw_argv[1:], prog=cli_prog)
        if sub == "memcheck":
            return cmd_memcheck(raw_argv[1:], prog=cli_prog)
        if sub == "selfhost":
            return cmd_selfhost(raw_argv[1:], prog=cli_prog)
        if sub == "capsule":
            return cmd_capsule(raw_argv[1:], prog=cli_prog)
        if sub == "zcm":
            return cmd_zcm(raw_argv[1:], prog=cli_prog)
        if sub == "zword":
            return cmd_zword(raw_argv[1:], prog=cli_prog)
        if sub == "posix":
            return cmd_posix(raw_argv[1:], prog=cli_prog)
        if sub == "inspect":
            return cmd_inspect(raw_argv[1:], prog=cli_prog)
        if sub in ("init", "build", "test", "clean"):
            from zclang.buildsys import cmd_build, cmd_clean, cmd_init, cmd_test

            rest = raw_argv[1:]
            if sub == "init":
                return cmd_init(rest, prog=cli_prog)
            if sub == "build":
                return cmd_build(rest, prog=cli_prog)
            if sub == "test":
                return cmd_test(rest, prog=cli_prog)
            return cmd_clean(rest, prog=cli_prog)
        if sub == "fmt":
            from zclang.formatter import main as fmt_main

            try:
                return fmt_main(raw_argv[1:])
            except SystemExit as exc:
                return EXIT_CLI_IO if exc.code != 0 else EXIT_OK
        if sub == "lsp":
            from zclang.lsp_server import main as lsp_main

            try:
                return lsp_main(raw_argv[1:])
            except SystemExit as exc:
                return EXIT_CLI_IO if exc.code != 0 else EXIT_OK
        if sub == "run" and not _run_subcmd_has_zc_file(raw_argv[1:]):
            from zclang.buildsys import cmd_run

            return cmd_run(raw_argv[1:], prog=cli_prog)

    compiler_argv, run_subcmd, run_args = _split_run_argv(raw_argv)
    try:
        ns = _parse_cli_args(compiler_argv, prog=cli_prog)
    except SystemExit as exc:
        return EXIT_CLI_IO if exc.code != 0 else EXIT_OK

    run_mode = bool(run_subcmd or ns.run)

    zc_inputs = [p for p in ns.inputs if p.endswith(".zc")]
    extra_c = [p for p in ns.inputs if not p.endswith(".zc")]

    if len(zc_inputs) != 1:
        print(
            f"{cli_prog}: error[E0001]: expected exactly one `.zc` input file",
            file=sys.stderr,
        )
        return EXIT_CLI_IO

    zc_path = Path(zc_inputs[0])
    try:
        source = zc_path.read_text(encoding="utf-8")
    except OSError as exc:
        print(
            f"{cli_prog}: error[E0002]: cannot read `{zc_path}`: {exc}",
            file=sys.stderr,
        )
        return EXIT_CLI_IO

    run_tmp_dir: Optional[tempfile.TemporaryDirectory[str]] = None
    out_bin = ns.out_bin
    if run_mode:
        if out_bin is None:
            run_tmp_dir = tempfile.TemporaryDirectory(prefix="zc_run_")
            exe_suf = ".exe" if os.name == "nt" else ""
            out_bin = str(Path(run_tmp_dir.name) / f"{zc_path.stem}{exe_suf}")
    elif (
        out_bin is None
        and not ns.check_only
        and not ns.dump_analysis
        and not ns.dump_fusion
        and not ns.dump_dbsp
        and not ns.dump_phases
        and not ns.print_cc_cmd
        and ns.emit_c is None
        and ns.emit_header is None
        and ns.emit_cmake is None
        and ns.emit_cargo is None
        and ns.emit_proof_cert is None
        and ns.emit_lean_cert is None
        and not ns.verify_lean
        and ns.emit_gpu is None
    ):
        if ns.emit_lib:
            out_bin = (
                f"{zc_path.stem}.lib"
                if is_msvc_coff_lib_mode(None, target=ns.target, cc_kind=ns.cc)
                else f"{zc_path.stem}.o"
            )
        else:
            out_bin = "a.out"

    def _fmt_diags(diags: Sequence[Diagnostic], exit_code: Optional[int] = None) -> str:
        return _format_diagnostics_for_mode(
            diags,
            diag_mode=ns.diag,
            primary_file=str(zc_path),
            source=source,
            exit_code=exit_code,
        )

    def _speculative_check(patched_src: str, fname: str) -> List[Diagnostic]:
        return _frontend_check_diags(
            patched_src,
            fname,
            include_dirs=ns.include_dirs,
            target_os=ns.target_os,
            target_arch=ns.target_arch,
            defines=ns.defines,
            strict_syntax=ns.strict_syntax,
        )

    try:
        if ns.selfhost:
            rc = compile_via_selfhost(
                zc_path,
                out_bin=out_bin,
                emit_c_path=ns.emit_c,
                check_only=ns.check_only,
                strict_syntax=ns.strict_syntax,
                cc=ns.cc,
                opt=ns.opt,
                extra_c_files=extra_c,
                include_dirs=ns.include_dirs,
                lib_dirs=ns.lib_dirs,
                libs=ns.libs,
            )
            if run_mode and rc == EXIT_OK and not ns.check_only and out_bin is not None:
                run_proc = subprocess.run([str(out_bin), *run_args])
                return run_proc.returncode
            return rc

        try:
            rc, _, analysis, warnings = compile_source(
                source,
                filename=str(zc_path),
                out_bin=out_bin,
                emit_c_path=ns.emit_c,
                emit_lib=ns.emit_lib,
                emit_header_path=ns.emit_header,
                emit_cmake_dir=ns.emit_cmake,
                emit_cargo_dir=ns.emit_cargo,
                emit_proof_cert_path=ns.emit_proof_cert,
                emit_lean_cert_path=ns.emit_lean_cert,
                verify_lean_cert=ns.verify_lean,
                keep_c=ns.keep_c,
                check_only=ns.check_only,
                dump_analysis=ns.dump_analysis,
                print_stats=ns.stats,
                cc=ns.cc,
                backend=ns.backend,
                target=ns.target,
                opt=ns.opt,
                tiny=ns.tiny,
                debug_lines=ns.debug_lines,
                print_cc_cmd=ns.print_cc_cmd,
                flto=ns.flto,
                pgo=ns.pgo,
                pgo_args=ns.pgo_args,
                explain_opt=ns.explain_opt,
                fast_math=ns.fast_math,
                extra_cflags=ns.extra_cflags,
                march=ns.march,
                simd=ns.simd,
                sanitize=ns.sanitize,
                include_dirs=ns.include_dirs,
                lib_dirs=ns.lib_dirs,
                libs=ns.libs,
                extra_c_files=extra_c,
                target_os=ns.target_os,
                target_arch=ns.target_arch,
                cimport_preprocess=ns.cimport_preprocess,
                strict_syntax=ns.strict_syntax,
                defines=ns.defines,
                dump_fusion=ns.dump_fusion,
                no_fusion=ns.no_fusion,
                dump_dbsp=ns.dump_dbsp,
                dump_phases=ns.dump_phases,
                contracts_mode=ns.contracts_mode,
                require_proofs=ns.require_proofs,
                memcheck=ns.memcheck,
                emit_gpu=ns.emit_gpu,
                emit_gpu_dir=ns.emit_gpu_dir,
                ram_budget=ns.ram_budget,
            )
        except ZcError as err:
            final_diags: Sequence[Diagnostic] = err.diagnostics
            if any(
                any(fx.verified is None for fx in d.fixes) for d in final_diags
            ):
                final_diags = verify_diagnostic_fixes(
                    source, str(zc_path), final_diags, _speculative_check
                )
            print(_fmt_diags(final_diags, exit_code=err.exit_code), file=sys.stderr)
            return err.exit_code

        if warnings:
            print(_fmt_diags(warnings, exit_code=EXIT_OK), file=sys.stderr)

        if analysis is not None:
            print(json.dumps(analysis, indent=2, sort_keys=True))

        if ns.lean is not None and rc == EXIT_OK:
            from zclang.oracle import run_lean_report

            print(run_lean_report(zc_path, level=ns.lean))

        if run_mode and rc == EXIT_OK and not ns.check_only and out_bin is not None:
            run_proc = subprocess.run([str(out_bin), *run_args])
            return run_proc.returncode

        return rc
    finally:
        if run_tmp_dir is not None:
            run_tmp_dir.cleanup()


__all__ = [
    "ZC_VERSION",
    "ZC_VERSION_BANNER",
    "resolve_zc_home",
    "is_msvc_target",
    "is_cl_compiler",
    "is_msvc_coff_lib_mode",
    "normalize_zig_target",
    "discover_msvc_sdk_dirs",
    "detect_msvc_archiver",
    "detect_posix_archiver_argv",
    "build_msvc_archive_command",
    "build_cc_compile_obj_command",
    "plan_emit_lib_commands",
    "detect_c_compiler",
    "resolve_cc_kind_and_prefix",
    "infer_target_os_arch",
    "detect_archiver",
    "link_libs_for_compiler",
    "dedupe_paths_canonical",
    "dedupe_link_libs_last",
    "partition_link_inputs",
    "build_linker_tail_args",
    "build_cc_compile_flags",
    "build_cc_command",
    "simd_and_march_flags",
    "probe_tsan_supported",
    "probe_stack_usage_flag",
    "probe_ubasan_supported",
    "resolve_imports",
    "build_analysis_json",
    "compile_source",
    "cmd_explain",
    "cmd_fix",
    "cmd_verify",
    "cmd_bridge",
    "cmd_holes",
    "cmd_synth",
    "cmd_agent_loop",
    "cmd_pack",
    "cmd_mem_plan",
    "cmd_audit",
    "cmd_capsule",
    "cmd_zcm",
    "cmd_zword",
    "cmd_posix",
    "main",
]
