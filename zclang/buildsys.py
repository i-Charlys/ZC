"""Zero-CMake Project Build System & SHA-256 Incremental Cache for ZC (`zc init/build/run/test/clean`)."""

from __future__ import annotations

import argparse
from dataclasses import dataclass
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import time
from typing import Any, Dict, FrozenSet, List, Mapping, Optional, Sequence, Set, TextIO, Tuple, Union

try:
    import tomllib as _stdlib_tomllib  # Python 3.11+
except ImportError:  # pragma: no cover
    _stdlib_tomllib = None  # type: ignore[assignment]

from zclang.aara_verifier import verify_aara_bounds
from zclang.ast import ComptimeIfTop, ConstDef, FnDef, PrimType, Program, TopItem
from zclang.codegen_c11 import emit_c11, emit_c11_header
from zclang.comptime import (
    ComptimeEvaluator,
    TargetInfo,
    expand_imports_cimports_and_comptime,
    resolve_target_info,
)
from zclang.contract_verifier import verify_contracts
from zclang.dbsp_compiler import analyze_dbsp_views
from zclang.loop_fusion import analyze_loop_fusion
from zclang.mem_budget import analyze_program_mem_budget, extract_program_ram_budgets
from zclang.phase_scheduler import analyze_phase_schedules
from zclang.driver import (
    _platform_name_for_target,
    _raise_backend_compile_error,
    _repo_csrc_dir,
    _repo_stdlib_dir,
    _run_strict_syntax_check,
    _sanitizer_flags,
    build_cc_compile_flags,
    build_cc_compile_obj_command,
    build_linker_tail_args,
    build_msvc_archive_command,
    dedupe_paths_canonical,
    detect_archiver,
    detect_c_compiler,
    detect_msvc_archiver,
    detect_posix_archiver_argv,
    infer_target_os_arch,
    is_cl_compiler,
    is_msvc_coff_lib_mode,
    is_msvc_target,
    link_libs_for_compiler,
    normalize_zig_target,
    partition_link_inputs,
    resolve_cc_kind_and_prefix,
    simd_and_march_flags,
)
from zclang.errors import (
    EXIT_C11_BACKEND,
    EXIT_CLI_IO,
    EXIT_OK,
    Diagnostic,
    ZcError,
    format_diagnostic_human,
)
from zclang.monomorphize import monomorphize_program
from zclang.parser import parse_source
from zclang.qtt_regions import analyze_qtt_regions
from zclang.storage_coloring import analyze_storage_coloring
from zclang.typecheck import CAPABILITIES, check_program


# ---------------------------------------------------------------------------
# Pure Python Stdlib TOML Parser (`tomllib` + portable fallback for Python < 3.11)
# ---------------------------------------------------------------------------


def _strip_toml_comment(line: str) -> str:
    """Strip trailing `# ...` comment outside quoted strings."""
    in_dq = False
    in_sq = False
    escaped = False
    for idx, ch in enumerate(line):
        if in_dq:
            if escaped:
                escaped = False
            elif ch == "\\":
                escaped = True
            elif ch == '"':
                in_dq = False
        elif in_sq:
            if ch == "'":
                in_sq = False
        else:
            if ch == '"':
                in_dq = True
            elif ch == "'":
                in_sq = True
            elif ch == "#":
                return line[:idx]
    return line


def _scan_toml_balance(text: str) -> Tuple[bool, int, int]:
    """Return `(has_unclosed_string, sq_depth, brace_depth)` for a TOML value fragment."""
    in_dq = False
    in_sq = False
    escaped = False
    sq_depth = 0
    brace_depth = 0
    for ch in text:
        if in_dq:
            if escaped:
                escaped = False
            elif ch == "\\":
                escaped = True
            elif ch == '"':
                in_dq = False
        elif in_sq:
            if ch == "'":
                in_sq = False
        else:
            if ch == '"':
                in_dq = True
            elif ch == "'":
                in_sq = True
            elif ch == "[":
                sq_depth += 1
            elif ch == "]":
                sq_depth -= 1
            elif ch == "{":
                brace_depth += 1
            elif ch == "}":
                brace_depth -= 1
    return (in_dq or in_sq), sq_depth, brace_depth


def _brackets_balanced(text: str) -> bool:
    """Return True if `[` / `]` and `{` / `}` are balanced outside strings."""
    unclosed_str, sq_depth, brace_depth = _scan_toml_balance(text)
    return (not unclosed_str) and sq_depth == 0 and brace_depth == 0


def _split_top_level_commas(text: str) -> List[str]:
    """Split comma-separated elements respecting nested quotes, `[]`, and `{}`."""
    parts: List[str] = []
    cur: List[str] = []
    in_dq = False
    in_sq = False
    escaped = False
    sq_depth = 0
    brace_depth = 0
    for ch in text:
        if in_dq:
            cur.append(ch)
            if escaped:
                escaped = False
            elif ch == "\\":
                escaped = True
            elif ch == '"':
                in_dq = False
            continue
        if in_sq:
            cur.append(ch)
            if ch == "'":
                in_sq = False
            continue
        if ch == '"':
            in_dq = True
            cur.append(ch)
        elif ch == "'":
            in_sq = True
            cur.append(ch)
        elif ch == "[":
            sq_depth += 1
            cur.append(ch)
        elif ch == "]":
            sq_depth -= 1
            cur.append(ch)
        elif ch == "{":
            brace_depth += 1
            cur.append(ch)
        elif ch == "}":
            brace_depth -= 1
            cur.append(ch)
        elif ch == "," and sq_depth == 0 and brace_depth == 0:
            parts.append("".join(cur))
            cur = []
        else:
            cur.append(ch)
    if in_dq or in_sq or sq_depth != 0 or brace_depth != 0:
        raise ValueError("unterminated string, array, or inline table")
    parts.append("".join(cur))
    return parts


def _parse_toml_string(raw: str) -> str:
    if len(raw) < 2:
        raise ValueError(f"unterminated string literal: {raw!r}")
    quote = raw[0]
    if raw[-1] != quote:
        raise ValueError(f"unterminated string literal: {raw!r}")
    inner = raw[1:-1]
    if quote == "'":
        if "'" in inner:
            raise ValueError(f"unexpected single quote in literal string: {raw!r}")
        return inner
    out: List[str] = []
    i = 0
    n = len(inner)
    esc_map = {
        '"': '"',
        "\\": "\\",
        "n": "\n",
        "r": "\r",
        "t": "\t",
        "b": "\b",
        "f": "\f",
    }
    while i < n:
        ch = inner[i]
        if ch == '"':
            raise ValueError(f"unescaped quote in basic string: {raw!r}")
        if ch == "\\":
            if i + 1 >= n:
                raise ValueError(f"dangling escape in string: {raw!r}")
            nxt = inner[i + 1]
            if nxt in esc_map:
                out.append(esc_map[nxt])
                i += 2
                continue
            raise ValueError(f"unsupported escape `\\{nxt}` in string")
        out.append(ch)
        i += 1
    return "".join(out)


def _parse_toml_value(raw: str) -> Any:
    val = raw.strip()
    if not val:
        raise ValueError("expected value")
    if val[0] in ('"', "'"):
        return _parse_toml_string(val)
    if val == "true":
        return True
    if val == "false":
        return False
    if val.startswith("["):
        if not val.endswith("]"):
            raise ValueError(f"unterminated array: {val!r}")
        body = val[1:-1].strip()
        if not body:
            return []
        elems = _split_top_level_commas(body)
        out: List[Any] = []
        for idx, el in enumerate(elems):
            s = el.strip()
            if not s:
                if idx == len(elems) - 1:
                    continue  # trailing comma allowed in TOML arrays
                raise ValueError("empty element in array")
            out.append(_parse_toml_value(s))
        return out
    if val.startswith("{"):
        if not val.endswith("}"):
            raise ValueError(f"unterminated inline table: {val!r}")
        body = val[1:-1].strip()
        if not body:
            return {}
        tbl: Dict[str, Any] = {}
        for part in _split_top_level_commas(body):
            item = part.strip()
            if not item:
                raise ValueError("empty entry in inline table")
            eq = item.find("=")
            if eq <= 0:
                raise ValueError(f"expected `key = value` in inline table, got {item!r}")
            k = _parse_toml_key(item[:eq].strip())
            if k in tbl:
                raise ValueError(f"duplicate key `{k}` in inline table")
            tbl[k] = _parse_toml_value(item[eq + 1 :])
        return tbl
    if re.fullmatch(r"[+-]?[0-9][0-9_]*", val):
        return int(val.replace("_", ""))
    raise ValueError(f"invalid TOML value: {val!r}")


def _parse_toml_key(raw: str) -> str:
    k = raw.strip()
    if not k:
        raise ValueError("empty key")
    if k[0] in ('"', "'"):
        return _parse_toml_string(k)
    if not re.fullmatch(r"[A-Za-z0-9_-]+", k):
        raise ValueError(f"invalid TOML bare key: {k!r}")
    return k


def _parse_toml_fallback(text: str) -> Dict[str, Any]:
    """Minimal portable pure-Python TOML parser for Python < 3.11 (and tested independently)."""
    root: Dict[str, Any] = {}
    cur_table: Dict[str, Any] = root
    defined_tables: Set[Tuple[str, ...]] = set()
    raw_lines = text.replace("\r\n", "\n").replace("\r", "\n").split("\n")
    idx = 0
    n_lines = len(raw_lines)

    while idx < n_lines:
        line_no = idx + 1
        line = _strip_toml_comment(raw_lines[idx]).strip()
        idx += 1
        if not line:
            continue

        if line.startswith("["):
            if line.startswith("[["):
                raise ValueError(f"line {line_no}: array-of-tables syntax is not supported in zc.toml")
            if not line.endswith("]"):
                raise ValueError(f"line {line_no}: unterminated table header `{line}`")
            header = line[1:-1].strip()
            if not header:
                raise ValueError(f"line {line_no}: empty table header")
            segs = [_parse_toml_key(seg) for seg in header.split(".")]
            tbl_key = tuple(segs)
            if tbl_key in defined_tables:
                raise ValueError(f"line {line_no}: duplicate table header `[{'.'.join(segs)}]`")
            defined_tables.add(tbl_key)
            target = root
            for seg in segs:
                if seg in target:
                    if not isinstance(target[seg], dict):
                        raise ValueError(f"line {line_no}: key `{seg}` redefined as table")
                    target = target[seg]
                else:
                    sub: Dict[str, Any] = {}
                    target[seg] = sub
                    target = sub
            cur_table = target
            continue

        # Key = value (possibly spanning multiple lines for `[...]` arrays)
        eq = line.find("=")
        if eq <= 0:
            raise ValueError(f"line {line_no}: expected `key = value`, got `{line}`")
        key_part = line[:eq].strip()
        val_part = line[eq + 1 :].strip()

        while True:
            unclosed_str, sq_depth, brace_depth = _scan_toml_balance(val_part)
            if unclosed_str:
                raise ValueError(f"line {line_no}: unterminated string literal for `{key_part}`")
            if sq_depth < 0 or brace_depth < 0:
                raise ValueError(f"line {line_no}: unmatched closing bracket for `{key_part}`")
            if sq_depth == 0 and brace_depth == 0:
                break
            if sq_depth == 0 and brace_depth > 0:
                raise ValueError(f"line {line_no}: inline table cannot span multiple lines for `{key_part}`")
            if idx >= n_lines:
                raise ValueError(f"line {line_no}: unterminated array for `{key_part}`")
            nxt_line = _strip_toml_comment(raw_lines[idx]).strip()
            idx += 1
            if nxt_line:
                val_part = f"{val_part} {nxt_line}"

        key_segs = [_parse_toml_key(seg) for seg in re.findall(r'"(?:[^"\\]|\\.)*"|\'[^\']*\'|[^."\']+', key_part)]
        target = cur_table
        for seg in key_segs[:-1]:
            if seg not in target:
                target[seg] = {}
            elif not isinstance(target[seg], dict):
                raise ValueError(f"line {line_no}: dotted key conflicts with non-table `{seg}`")
            target = target[seg]
        leaf = key_segs[-1]
        if leaf in target:
            raise ValueError(f"line {line_no}: duplicate key `{leaf}`")
        try:
            target[leaf] = _parse_toml_value(val_part)
        except ValueError as exc:
            raise ValueError(f"line {line_no}: {exc}") from exc

    return root


def parse_toml(text: str) -> Dict[str, Any]:
    """Parse TOML using Python 3.11+ `tomllib` when available, else portable stdlib fallback."""
    if _stdlib_tomllib is not None:
        return dict(_stdlib_tomllib.loads(text))
    return _parse_toml_fallback(text)


# ---------------------------------------------------------------------------
# Manifest Schema & Discovery (`zc.toml`)
# ---------------------------------------------------------------------------

_VALID_MODES = frozenset({"bin", "lib"})
_VALID_OPTS = frozenset({"O0", "O1", "O2", "O3"})
_VALID_CCS = frozenset({"auto", "gcc", "clang", "clang-cl", "cl", "zig", "zig cc", "ccomp"})
_VALID_BACKENDS = frozenset({"auto", "c11", "compcert"})
_VALID_SIMDS = frozenset({"auto", "scalar", "sse2", "ssse3", "avx2", "neon"})
_VALID_SANITIZERS = frozenset({"none", "ubsan", "asan", "ubasan", "tsan"})


@dataclass(frozen=True)
class ZcManifest:
    """Validated `zc.toml` project manifest."""

    manifest_path: Path
    project_root: Path
    name: str
    version: str
    mode: str  # "bin" | "lib"
    entry: str
    opt: str = "O3"
    cc: str = "auto"
    backend: str = "auto"
    target: Optional[str] = None
    debug_lines: bool = False
    flto: bool = False
    march: Optional[str] = None
    simd: str = "auto"
    sanitize: str = "none"
    cimport_preprocess: bool = False
    strict_syntax: bool = False
    c_sources: Tuple[str, ...] = ()
    c_sources_by_os: Tuple[Tuple[str, Tuple[str, ...]], ...] = ()
    include_dirs: Tuple[str, ...] = ()
    lib_dirs: Tuple[str, ...] = ()
    libs: Tuple[str, ...] = ()
    links_by_os: Tuple[Tuple[str, Tuple[str, ...]], ...] = ()
    defines: Tuple[str, ...] = ()
    caps: Tuple[Tuple[str, Path, FrozenSet[str]], ...] = ()  # `[caps]`: (key, path, capabilities)

    def c_sources_for_os(self, target_os: str) -> List[str]:
        out = list(self.c_sources)
        for os_key, files in self.c_sources_by_os:
            if os_key == target_os:
                out.extend(files)
        return out

    def links_for_os(self, target_os: str) -> List[str]:
        out = list(self.libs)
        for os_key, libs in self.links_by_os:
            if os_key in ("common", target_os):
                out.extend(libs)
        return out


def _validate_pkg_name(name: str, *, code: str, context: str) -> str:
    """Validate package name against path traversal, quotes, whitespace, and control chars."""
    cleaned = name.strip()
    if (
        not cleaned
        or any(ch in cleaned for ch in ("/", "\\", '"', "'"))
        or ".." in cleaned
        or any(ch.isspace() or ord(ch) < 32 or ord(ch) == 127 for ch in cleaned)
    ):
        raise ZcError.single(
            code=code,
            message=f"{context}: invalid package name `{name}` (cannot contain whitespace, quotes, control chars, or path separators)",
            exit_code=EXIT_CLI_IO,
        )
    return cleaned


def _validate_link_libs(libs: Sequence[str], field_name: str, manifest_path: Path) -> List[str]:
    """Validate library names in `zc.toml` (`m` or `-lm`; reject arbitrary flags or whitespace)."""
    out: List[str] = []
    for raw in libs:
        item = raw.strip()
        if not item:
            continue
        bare = item[2:] if item.startswith("-l") and len(item) > 2 else item
        if not bare or bare.startswith("-") or any(ch.isspace() for ch in bare):
            raise ZcError.single(
                code="E0003",
                message=f"invalid `zc.toml` ({manifest_path}): `{field_name}` entry `{raw}` must be a library name (e.g. `m`), not a flag or whitespace",
                exit_code=EXIT_CLI_IO,
            )
        out.append(bare)
    return out


def _as_str_list(val: Any, field_name: str, manifest_path: Path) -> List[str]:
    if val is None:
        return []
    if not isinstance(val, list) or not all(isinstance(x, str) for x in val):
        raise ZcError.single(
            code="E0003",
            message=f"invalid `zc.toml` ({manifest_path}): `{field_name}` must be an array of strings",
            exit_code=EXIT_CLI_IO,
        )
    return [x.strip() for x in val if x.strip()]


def _as_bool(val: Any, field_name: str, manifest_path: Path, default: bool = False) -> bool:
    if val is None:
        return default
    if not isinstance(val, bool):
        raise ZcError.single(
            code="E0003",
            message=f"invalid `zc.toml` ({manifest_path}): `{field_name}` must be a boolean",
            exit_code=EXIT_CLI_IO,
        )
    return val


def _as_str(val: Any, field_name: str, manifest_path: Path, default: Optional[str] = None) -> Optional[str]:
    if val is None:
        return default
    if not isinstance(val, str):
        raise ZcError.single(
            code="E0003",
            message=f"invalid `zc.toml` ({manifest_path}): `{field_name}` must be a string",
            exit_code=EXIT_CLI_IO,
        )
    return val


def _load_caps(table: Any, manifest_path: Path) -> Tuple[Tuple[str, Path, FrozenSet[str]], ...]:
    """`[caps]`: `"vendor/parser" = []` limits what the code under that path may reach."""

    def bad(message: str) -> ZcError:
        return ZcError.single(
            code="E0003", message=f"invalid `zc.toml` ({manifest_path}): {message}", exit_code=EXIT_CLI_IO
        )

    if not isinstance(table, dict):
        raise bad("`[caps]` must be a table of paths")
    out = []
    for key, names in table.items():
        if not isinstance(names, list) or not all(n in CAPABILITIES for n in names):
            raise bad(f"`[caps]` entry `{key}` must be a list among " + ", ".join(CAPABILITIES))
        path = (manifest_path.parent / key).resolve()
        if not path.exists():
            raise bad(f"`[caps]` entry `{key}` names no file or directory")  # a typo would grant everything
        out.append((key, path, frozenset(names)))
    return tuple(out)


def _check_c_attachments(manifest: ZcManifest, dep_tracker: Mapping[str, Sequence[Any]]) -> None:
    """`csource`, `cimport` and `link` add C code, so a limited path needs `ffi` for them."""
    grants = sorted(manifest.caps, key=lambda g: len(g[1].parts), reverse=True)
    for file, kind, what, span in dep_tracker.get("c_attach", ()):
        resolved = Path(file).resolve()
        for key, root, allowed in grants:
            if resolved == root or root in resolved.parents:
                if "ffi" not in allowed:
                    raise ZcError.single(
                        code="E5302",
                        message=f'`{kind} "{what}"` needs the `ffi` capability, which zc.toml does not grant to `{key}`',
                        span=span,
                    )
                break


def find_manifest(manifest_arg: Optional[str] = None, cwd: Optional[Path] = None) -> Path:
    """Locate `zc.toml` via explicit `--manifest` or upward search from `cwd`."""
    if manifest_arg is not None:
        cand = Path(manifest_arg)
        if cand.is_dir():
            cand = cand / "zc.toml"
        if not cand.is_file():
            raise ZcError.single(
                code="E0002",
                message=f"manifest file not found: `{cand}`",
                exit_code=EXIT_CLI_IO,
            )
        return cand.resolve()

    start = (cwd if cwd is not None else Path.cwd()).resolve()
    for cur in (start, *start.parents):
        cand = cur / "zc.toml"
        if cand.is_file():
            return cand.resolve()
    raise ZcError.single(
        code="E0002",
        message="could not find `zc.toml` in current directory or any parent directory",
        hint="run `zc init` to create a new ZC project, or pass `--manifest <path>`",
        exit_code=EXIT_CLI_IO,
    )


def load_manifest(manifest_path: Path) -> ZcManifest:
    """Read, parse, and strictly validate a `zc.toml` manifest."""
    mpath = manifest_path.resolve()
    try:
        raw_text = mpath.read_text(encoding="utf-8")
    except (OSError, UnicodeError) as exc:
        raise ZcError.single(
            code="E0002",
            message=f"cannot read manifest `{mpath}`: {exc}",
            exit_code=EXIT_CLI_IO,
        ) from exc

    try:
        data = parse_toml(raw_text)
    except Exception as exc:
        raise ZcError.single(
            code="E0003",
            message=f"malformed `zc.toml` ({mpath}): {exc}",
            exit_code=EXIT_CLI_IO,
        ) from exc

    pkg = data.get("package")
    if not isinstance(pkg, dict):
        raise ZcError.single(
            code="E0003",
            message=f"invalid `zc.toml` ({mpath}): missing `[package]` section",
            exit_code=EXIT_CLI_IO,
        )

    name_raw = _as_str(pkg.get("name"), "package.name", mpath)
    if not name_raw or not name_raw.strip():
        raise ZcError.single(
            code="E0003",
            message=f"invalid `zc.toml` ({mpath}): `package.name` is required and cannot be empty",
            exit_code=EXIT_CLI_IO,
        )
    name = _validate_pkg_name(name_raw, code="E0003", context=f"invalid `zc.toml` ({mpath})")

    version = _as_str(pkg.get("version"), "package.version", mpath, default="0.1.0") or "0.1.0"

    build_tbl = data.get("build", {})
    if not isinstance(build_tbl, dict):
        raise ZcError.single(
            code="E0003",
            message=f"invalid `zc.toml` ({mpath}): `[build]` must be a table",
            exit_code=EXIT_CLI_IO,
        )

    mode_raw = (
        _as_str(build_tbl.get("mode"), "build.mode", mpath)
        or _as_str(build_tbl.get("kind"), "build.kind", mpath)
        or _as_str(pkg.get("kind"), "package.kind", mpath)
        or _as_str(pkg.get("mode"), "package.mode", mpath)
        or _as_str(data.get("mode"), "mode", mpath)
        or _as_str(data.get("kind"), "kind", mpath)
        or "bin"
    )
    if mode_raw not in _VALID_MODES:
        raise ZcError.single(
            code="E0003",
            message=f"invalid `zc.toml` ({mpath}): `mode`/`kind` must be `bin` or `lib`, got `{mode_raw}`",
            exit_code=EXIT_CLI_IO,
        )

    default_entry = "src/lib.zc" if mode_raw == "lib" else "src/main.zc"
    entry = (
        _as_str(pkg.get("entry"), "package.entry", mpath)
        or _as_str(build_tbl.get("entry"), "build.entry", mpath)
        or default_entry
    )

    opt = _as_str(build_tbl.get("opt"), "build.opt", mpath, default="O3") or "O3"
    if opt not in _VALID_OPTS:
        raise ZcError.single(
            code="E0003",
            message=f"invalid `zc.toml` ({mpath}): `build.opt` must be one of {sorted(_VALID_OPTS)}, got `{opt}`",
            exit_code=EXIT_CLI_IO,
        )

    cc_raw = _as_str(build_tbl.get("cc"), "build.cc", mpath, default="auto") or "auto"
    cc = " ".join(cc_raw.strip().split())
    if cc not in _VALID_CCS:
        raise ZcError.single(
            code="E0003",
            message=f"invalid `zc.toml` ({mpath}): `build.cc` must be one of {sorted(_VALID_CCS)}, got `{cc_raw}`",
            exit_code=EXIT_CLI_IO,
        )

    backend_raw = _as_str(build_tbl.get("backend"), "build.backend", mpath, default="auto") or "auto"
    backend = backend_raw.strip().lower()
    if backend not in _VALID_BACKENDS:
        raise ZcError.single(
            code="E0003",
            message=f"invalid `zc.toml` ({mpath}): `build.backend` must be one of {sorted(_VALID_BACKENDS)}, got `{backend_raw}`",
            exit_code=EXIT_CLI_IO,
        )

    target_raw = _as_str(build_tbl.get("target"), "build.target", mpath, default="")
    target = target_raw.strip() if target_raw and target_raw.strip() else None
    if target is not None and (target.startswith("-") or any(ch.isspace() for ch in target)):
        raise ZcError.single(
            code="E0003",
            message=f"invalid `zc.toml` ({mpath}): `build.target` has invalid triple `{target_raw}`",
            exit_code=EXIT_CLI_IO,
        )

    debug_lines = _as_bool(build_tbl.get("debug_lines"), "build.debug_lines", mpath, default=False)
    flto = _as_bool(build_tbl.get("flto"), "build.flto", mpath, default=False)
    march_raw = _as_str(build_tbl.get("march"), "build.march", mpath, default="")
    march = march_raw.strip() if march_raw and march_raw.strip() else None

    simd = _as_str(build_tbl.get("simd"), "build.simd", mpath, default="auto") or "auto"
    if simd not in _VALID_SIMDS:
        raise ZcError.single(
            code="E0003",
            message=f"invalid `zc.toml` ({mpath}): `build.simd` must be one of {sorted(_VALID_SIMDS)}, got `{simd}`",
            exit_code=EXIT_CLI_IO,
        )

    sanitize = _as_str(build_tbl.get("sanitize"), "build.sanitize", mpath, default="none") or "none"
    if sanitize not in _VALID_SANITIZERS:
        raise ZcError.single(
            code="E0003",
            message=f"invalid `zc.toml` ({mpath}): `build.sanitize` must be one of {sorted(_VALID_SANITIZERS)}, got `{sanitize}`",
            exit_code=EXIT_CLI_IO,
        )

    cimport_preprocess = _as_bool(
        build_tbl.get("cimport_preprocess"), "build.cimport_preprocess", mpath, default=False
    )
    strict_syntax = _as_bool(
        build_tbl.get("strict_syntax"), "build.strict_syntax", mpath, default=False
    )

    # Collect c_sources from [build].c_sources, top-level c_sources list, or [c_sources] table
    c_sources: List[str] = []
    c_sources_by_os: Dict[str, List[str]] = {}
    c_sources.extend(_as_str_list(build_tbl.get("c_sources"), "build.c_sources", mpath))
    top_cs = data.get("c_sources")
    if isinstance(top_cs, list):
        c_sources.extend(_as_str_list(top_cs, "c_sources", mpath))
    elif isinstance(top_cs, dict):
        for k, v in top_cs.items():
            if k in ("files", "common", "sources"):
                c_sources.extend(_as_str_list(v, f"c_sources.{k}", mpath))
            elif k in ("linux", "windows", "macos"):
                c_sources_by_os.setdefault(k, []).extend(_as_str_list(v, f"c_sources.{k}", mpath))
            else:
                raise ZcError.single(
                    code="E0003",
                    message=f"invalid `zc.toml` ({mpath}): unknown key `c_sources.{k}`",
                    exit_code=EXIT_CLI_IO,
                )
    elif top_cs is not None:
        raise ZcError.single(
            code="E0003",
            message=f"invalid `zc.toml` ({mpath}): `c_sources` must be an array or table",
            exit_code=EXIT_CLI_IO,
        )

    include_dirs = _as_str_list(build_tbl.get("include_dirs"), "build.include_dirs", mpath)
    if "include_dirs" in data:
        include_dirs.extend(_as_str_list(data.get("include_dirs"), "include_dirs", mpath))

    lib_dirs = _as_str_list(build_tbl.get("lib_dirs"), "build.lib_dirs", mpath)
    if "lib_dirs" in data:
        lib_dirs.extend(_as_str_list(data.get("lib_dirs"), "lib_dirs", mpath))

    libs = _validate_link_libs(
        _as_str_list(build_tbl.get("libs"), "build.libs", mpath), "build.libs", mpath
    )
    if "libs" in data:
        libs.extend(
            _validate_link_libs(
                _as_str_list(data.get("libs"), "libs", mpath), "libs", mpath
            )
        )

    defines = _as_str_list(build_tbl.get("defines"), "build.defines", mpath)

    links_by_os: Dict[str, List[str]] = {}
    links_tbl = data.get("links")
    if links_tbl is not None:
        if not isinstance(links_tbl, dict):
            raise ZcError.single(
                code="E0003",
                message=f"invalid `zc.toml` ({mpath}): `[links]` must be a table",
                exit_code=EXIT_CLI_IO,
            )
        for k, v in links_tbl.items():
            if k in ("common", "libs"):
                links_by_os.setdefault("common", []).extend(
                    _validate_link_libs(
                        _as_str_list(v, f"links.{k}", mpath), f"links.{k}", mpath
                    )
                )
            elif k in ("linux", "windows", "macos"):
                links_by_os.setdefault(k, []).extend(
                    _validate_link_libs(
                        _as_str_list(v, f"links.{k}", mpath), f"links.{k}", mpath
                    )
                )
            else:
                raise ZcError.single(
                    code="E0003",
                    message=f"invalid `zc.toml` ({mpath}): unknown key `links.{k}`",
                    exit_code=EXIT_CLI_IO,
                )

    caps = _load_caps(data.get("caps", {}), mpath)

    return ZcManifest(
        caps=caps,
        manifest_path=mpath,
        project_root=mpath.parent,
        name=name,
        version=version,
        mode=mode_raw,
        entry=entry,
        opt=opt,
        cc=cc,
        backend=backend,
        target=target,
        debug_lines=debug_lines,
        flto=flto,
        march=march,
        simd=simd,
        sanitize=sanitize,
        cimport_preprocess=cimport_preprocess,
        strict_syntax=strict_syntax,
        c_sources=tuple(c_sources),
        c_sources_by_os=tuple((k, tuple(v)) for k, v in sorted(c_sources_by_os.items())),
        include_dirs=tuple(include_dirs),
        lib_dirs=tuple(lib_dirs),
        libs=tuple(libs),
        links_by_os=tuple((k, tuple(v)) for k, v in sorted(links_by_os.items())),
        defines=tuple(defines),
    )


# ---------------------------------------------------------------------------
# SHA-256 Incremental Compilation Cache
# ---------------------------------------------------------------------------

_COMPILER_ID_CACHE: Dict[str, str] = {}
_LOCAL_INCLUDE_RE = re.compile(r'^\s*#\s*include\s*"([^"]+)"', re.MULTILINE)


def _compiler_identity(compiler: Union[str, Sequence[str]]) -> str:
    """Return deterministic identity string (resolved path + `--version` banner) for cache keys."""
    if isinstance(compiler, str):
        cc_argv = [compiler]
    else:
        cc_argv = list(compiler)
    bin_path = cc_argv[0]
    resolved_bin = str(Path(bin_path).resolve()) if Path(bin_path).exists() else bin_path
    resolved_key = " ".join([resolved_bin, *cc_argv[1:]])
    cached = _COMPILER_ID_CACHE.get(resolved_key)
    if cached is not None:
        return cached
    try:
        stem_low = Path(bin_path).stem.lower()
        ver_cmd = [bin_path] if stem_low in ("cl", "lib") else [*cc_argv, "--version"]
        proc = subprocess.run(
            ver_cmd,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
        )
        banner = (proc.stdout or proc.stderr or "").splitlines()
        first = banner[0].strip() if banner else "unknown"
    except OSError:
        first = "unknown"
    ident = f"{resolved_key}|{first}"
    _COMPILER_ID_CACHE[resolved_key] = ident
    return ident


def _strip_c_comments_for_includes(text: str) -> str:
    """Remove C `/* ... */` and `// ...` comments so commented `#include` lines are ignored."""
    text = re.sub(r"/\*.*?\*/", "", text, flags=re.DOTALL)
    text = re.sub(r"//[^\n]*", "", text)
    return text


def _collect_local_c_headers(
    source_bytes: bytes,
    source_dir: Path,
    search_dirs: Sequence[Path],
) -> List[Path]:
    """Recursively discover all local `#include \"...\"` headers referenced by a C source unit."""
    visited: Set[Path] = set()
    queue: List[Tuple[bytes, Path]] = [(source_bytes, source_dir)]

    while queue:
        cur_bytes, cur_dir = queue.pop()
        try:
            text = cur_bytes.decode("utf-8", errors="ignore")
        except Exception:
            continue
        cleaned = _strip_c_comments_for_includes(text)
        for m in _LOCAL_INCLUDE_RE.finditer(cleaned):
            inc_rel = m.group(1).strip()
            if not inc_rel:
                continue
            found: Optional[Path] = None
            cand = (cur_dir / inc_rel).resolve()
            if cand.is_file():
                found = cand
            else:
                for sd in search_dirs:
                    cand_sd = (sd / inc_rel).resolve()
                    if cand_sd.is_file():
                        found = cand_sd
                        break
            if found is not None and found not in visited:
                visited.add(found)
                try:
                    hdr_bytes = found.read_bytes()
                except OSError:
                    continue
                queue.append((hdr_bytes, found.parent))

    return sorted(visited)


def _hash_chunk(h: "hashlib._Hash", tag: str, payload: bytes) -> None:
    h.update(tag.encode("utf-8"))
    h.update(b":")
    h.update(str(len(payload)).encode("ascii"))
    h.update(b":")
    h.update(payload)
    h.update(b"\n")


def compute_c_unit_sha256(
    *,
    unit_label: str,
    source_bytes: bytes,
    headers: Sequence[Path],
    compiler_id: str,
    compile_flags: Sequence[str],
) -> str:
    """Compute SHA-256 cache key for a C11 compilation unit."""
    h = hashlib.sha256()
    _hash_chunk(h, "v", b"zc-cache-v1")
    _hash_chunk(h, "unit", unit_label.encode("utf-8"))
    _hash_chunk(h, "cc", compiler_id.encode("utf-8"))
    for fl in compile_flags:
        _hash_chunk(h, "flag", fl.encode("utf-8"))
    _hash_chunk(h, "src", source_bytes)
    for hp in headers:
        _hash_chunk(h, "hdr_path", str(hp).encode("utf-8"))
        try:
            _hash_chunk(h, "hdr_bytes", hp.read_bytes())
        except OSError:
            _hash_chunk(h, "hdr_bytes", b"<unreadable>")
    return h.hexdigest()


def _sanitize_stem(name: str) -> str:
    cleaned = re.sub(r"[^A-Za-z0-9_.-]+", "_", name).strip("_")
    return cleaned or "unit"


def _compile_c_unit_cached(
    source_input: Union[Path, bytes],
    *,
    display_name: str,
    unit_stem: str,
    source_dir: Path,
    cache_dir: Path,
    compiler: Union[str, Sequence[str]],
    compiler_id: str,
    compile_flags: Sequence[str],
    header_search_dirs: Sequence[Path],
    cc_kind: str = "",
    target: Optional[str] = None,
    is_zc_unit: bool = False,
    quiet: bool = False,
    stream: TextIO = sys.stdout,
) -> Tuple[Path, str, bool]:
    """Compile a C11 source unit to `.o` / `.obj` using `.zc-cache/` keyed by SHA-256.

    Returns `(obj_path, sha256_hex, cache_hit)`.
    """
    if isinstance(source_input, Path):
        try:
            src_bytes = source_input.read_bytes()
        except OSError as exc:
            raise ZcError.single(
                code="E0002",
                message=f"cannot read C source `{source_input}`: {exc}",
                exit_code=EXIT_CLI_IO,
            ) from exc
        unit_label = f"c:{source_input.resolve()}"
    else:
        src_bytes = source_input
        unit_label = f"zc:{unit_stem}"

    headers = _collect_local_c_headers(src_bytes, source_dir, header_search_dirs)
    key = compute_c_unit_sha256(
        unit_label=unit_label,
        source_bytes=src_bytes,
        headers=headers,
        compiler_id=compiler_id,
        compile_flags=compile_flags,
    )

    cc_argv = [compiler] if isinstance(compiler, str) else list(compiler)
    eff_cc_kind = cc_kind or Path(cc_argv[0]).stem.lower()
    use_obj_ext = is_cl_compiler(eff_cc_kind) or is_msvc_target(target)
    obj_ext = ".obj" if use_obj_ext else ".o"

    safe_stem = _sanitize_stem(unit_stem)
    obj_dir = cache_dir / "obj"
    obj_path = obj_dir / f"{safe_stem}_{key[:24]}{obj_ext}"

    if obj_path.is_file():
        if not quiet:
            print(f"[cache hit] {display_name}", file=stream)
        return obj_path, key, True

    obj_dir.mkdir(parents=True, exist_ok=True)
    if isinstance(source_input, Path):
        c_src_path = source_input
    else:
        gen_dir = cache_dir / "gen"
        gen_dir.mkdir(parents=True, exist_ok=True)
        c_src_path = gen_dir / f"{safe_stem}_{key[:24]}.c"
        c_src_path.write_bytes(src_bytes)

    if not quiet:
        tag = "[zc]" if is_zc_unit else "[cc]"
        print(f"{tag} {display_name}", file=stream)

    tmp_obj = obj_dir / f".{safe_stem}_{key[:24]}_{os.getpid()}.tmp{obj_ext}"
    cc_label = " ".join(cc_argv)
    cmd = build_cc_compile_obj_command(
        eff_cc_kind, cc_argv, compile_flags, str(c_src_path), str(tmp_obj)
    )
    proc = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
    if proc.returncode != 0:
        try:
            if tmp_obj.exists():
                tmp_obj.unlink()
        except OSError:
            pass
        err_msg = (proc.stderr or proc.stdout or "").strip()
        _raise_backend_compile_error(
            cc_label,
            eff_cc_kind,
            proc.returncode,
            err_msg,
            target=target,
            context_file=display_name,
        )
    os.replace(tmp_obj, obj_path)
    return obj_path, key, False


# ---------------------------------------------------------------------------
# Project Build (`zc build`)
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class BuildResult:
    """Result metadata returned by `build_project`."""

    mode: str
    output_path: Path
    header_path: Optional[Path]
    cache_hits: int
    compiled_units: int
    link_cache_hit: bool
    aara_fn_count: int
    warnings: Tuple[Diagnostic, ...]


def _rel_display(path: Path, root: Path) -> str:
    try:
        return path.resolve().relative_to(root.resolve()).as_posix()
    except ValueError:
        return str(path)


def _resolve_project_path(rel_or_abs: str, project_root: Path) -> Path:
    p = Path(rel_or_abs)
    if p.is_absolute():
        return p.resolve()
    return (project_root / p).resolve()


def _format_diagnostics_for_files(diags: Sequence[Diagnostic]) -> str:
    formatted: List[str] = []
    for diag in diags:
        diag_src: Optional[str] = None
        if diag.span is not None:
            try:
                p = Path(diag.span.file)
                if p.is_file():
                    diag_src = p.read_text(encoding="utf-8")
            except OSError:
                diag_src = None
        formatted.append(format_diagnostic_human(diag, source=diag_src))
    return "\n".join(formatted)


def _hash_link_step(
    *,
    mode: str,
    compiler_id: str,
    unit_keys: Sequence[Tuple[str, str]],
    raw_files: Sequence[Path],
    tail_args: Sequence[str],
    extra_link_flags: Sequence[str],
    output_path: Path,
    header_bytes: Optional[bytes] = None,
) -> str:
    h = hashlib.sha256()
    _hash_chunk(h, "v", b"zc-link-v1")
    _hash_chunk(h, "mode", mode.encode("utf-8"))
    _hash_chunk(h, "cc", compiler_id.encode("utf-8"))
    _hash_chunk(h, "out", str(output_path.resolve()).encode("utf-8"))
    for name, key in unit_keys:
        _hash_chunk(h, "obj_key", f"{name}={key}".encode("utf-8"))
    for rf in raw_files:
        _hash_chunk(h, "raw_path", str(rf.resolve()).encode("utf-8"))
        try:
            _hash_chunk(h, "raw_bytes", rf.read_bytes())
        except OSError:
            _hash_chunk(h, "raw_bytes", b"<unreadable>")
    for fl in extra_link_flags:
        _hash_chunk(h, "lflag", fl.encode("utf-8"))
    for arg in tail_args:
        _hash_chunk(h, "tail", arg.encode("utf-8"))
    if header_bytes is not None:
        _hash_chunk(h, "hdr", header_bytes)
    return h.hexdigest()


def build_project(
    manifest: ZcManifest,
    *,
    mode_override: Optional[str] = None,
    opt_override: Optional[str] = None,
    debug_info: bool = False,
    debug_lines_override: Optional[bool] = None,
    cc_override: Optional[str] = None,
    backend_override: Optional[str] = None,
    target_override: Optional[str] = None,
    flto_override: Optional[bool] = None,
    march_override: Optional[str] = None,
    simd_override: Optional[str] = None,
    sanitize_override: Optional[str] = None,
    target_os: str = "auto",
    target_arch: str = "auto",
    cimport_preprocess_override: Optional[bool] = None,
    strict_syntax_override: Optional[bool] = None,
    quiet: bool = False,
    stream: TextIO = sys.stdout,
) -> BuildResult:
    """Incrementally build a `zc.toml` project (binary or static library + C11 header)."""
    mode = mode_override if mode_override is not None else manifest.mode
    opt = opt_override if opt_override is not None else manifest.opt
    cc_pref = cc_override if cc_override is not None else manifest.cc
    backend_pref = backend_override if backend_override is not None else manifest.backend
    target = target_override if target_override is not None else manifest.target
    debug_lines = (
        debug_lines_override
        if debug_lines_override is not None
        else (debug_info or manifest.debug_lines)
    )
    eff_debug = bool(debug_info or debug_lines)
    flto = flto_override if flto_override is not None else manifest.flto
    march = march_override if march_override is not None else manifest.march
    simd = simd_override if simd_override is not None else manifest.simd
    sanitize = sanitize_override if sanitize_override is not None else manifest.sanitize
    cimport_pre = (
        cimport_preprocess_override
        if cimport_preprocess_override is not None
        else manifest.cimport_preprocess
    )
    strict_syntax = (
        strict_syntax_override
        if strict_syntax_override is not None
        else manifest.strict_syntax
    )

    project_root = manifest.project_root
    cache_dir = project_root / ".zc-cache"
    out_dir = project_root / "out"
    out_dir.mkdir(parents=True, exist_ok=True)

    entry_path = _resolve_project_path(manifest.entry, project_root)
    if not entry_path.is_file():
        raise ZcError.single(
            code="E0002",
            message=f"project entry file not found: `{entry_path}`",
            exit_code=EXIT_CLI_IO,
        )

    try:
        source = entry_path.read_text(encoding="utf-8")
    except OSError as exc:
        raise ZcError.single(
            code="E0002",
            message=f"cannot read entry file `{entry_path}`: {exc}",
            exit_code=EXIT_CLI_IO,
        ) from exc

    eff_target_os, eff_target_arch = infer_target_os_arch(target, target_os, target_arch)
    target_info = resolve_target_info(target_os=eff_target_os, target_arch=eff_target_arch)
    cc_kind, cc_prefix, eff_backend = resolve_cc_kind_and_prefix(
        cc_pref, backend=backend_pref, target=target, resolve_in_path=True, sanitize=sanitize
    )
    compiler = cc_prefix[0]
    compiler_id = _compiler_identity(cc_prefix)
    csrc_dir = _repo_csrc_dir()
    stdlib_dir = _repo_stdlib_dir()

    resolved_inc_dirs: List[str] = []
    seen_inc: Set[Path] = set()
    for inc in (*manifest.include_dirs, "src"):
        ip = _resolve_project_path(inc, project_root)
        if ip.is_dir() and ip not in seen_inc:
            seen_inc.add(ip)
            resolved_inc_dirs.append(str(ip))

    if strict_syntax:
        _run_strict_syntax_check(source, str(entry_path))
    prog = parse_source(source, filename=str(entry_path))
    dep_tracker: Dict[str, List[Path]] = {}
    prog, cimport_inc_dirs = expand_imports_cimports_and_comptime(
        prog,
        filename=str(entry_path),
        include_dirs=resolved_inc_dirs,
        stdlib_dir=stdlib_dir,
        csrc_dir=csrc_dir,
        target=target_info,
        cimport_preprocess=cimport_pre,
        cimport_cc=compiler if cimport_pre else None,
        cimport_defines=manifest.defines,
        dep_tracker=dep_tracker,
    )
    _check_c_attachments(manifest, dep_tracker)
    prog = monomorphize_program(prog)
    tc = check_program(prog, manifest.caps)
    qr = analyze_qtt_regions(prog, tc)
    fusion_rep = analyze_loop_fusion(prog, tc, qr, target_arch=target_info.arch)
    elided_lets: Optional[Set[int]] = (
        fusion_rep.elided_let_ids if fusion_rep.elided_let_ids else None
    )
    sc = analyze_storage_coloring(prog, tc, qr, elided_let_ids=elided_lets)
    contract_rep = verify_contracts(prog, tc, strict=False)
    aara = verify_aara_bounds(prog, tc, qr, elided_let_ids=elided_lets)
    dbsp_rep = analyze_dbsp_views(prog, tc) if tc.incremental_views else None
    phase_rep = analyze_phase_schedules(prog, tc) if tc.phases else None
    ram_budget_rep = None
    if extract_program_ram_budgets(prog):
        ram_budget_rep = analyze_program_mem_budget(
            prog,
            tc,
            sc,
            aara,
            phase_rep=phase_rep,
            fusion_rep=fusion_rep,
            enforce=True,
        )

    warnings: Tuple[Diagnostic, ...] = tuple(
        list(tc.warnings)
        + list(qr.warnings)
        + list(sc.warnings)
        + list(contract_rep.warnings)
        + list(aara.warnings)
    )
    is_lib = mode == "lib"
    c_code = emit_c11(
        prog,
        tc,
        qr,
        sc,
        aara,
        lib_mode=is_lib,
        emit_line_directives=eff_debug,
        backend=eff_backend,
        fusion_report=fusion_rep,
        contract_report=contract_rep,
        dbsp_report=dbsp_rep,
        phase_report=phase_rep,
        ram_budget_rep=ram_budget_rep,
    )

    # Emit header in library mode (only rewrite if changed)
    header_path: Optional[Path] = None
    header_bytes: Optional[bytes] = None
    if is_lib:
        header_path = out_dir / f"{manifest.name}.h"
        guard_stem = re.sub(r"[^A-Za-z0-9_]", "_", manifest.name).upper() or "ZCLANG_LIB"
        h_code = emit_c11_header(
            prog, tc, qr, sc, aara, header_guard=f"ZCLANG_LIB_{guard_stem}_H"
        )
        header_bytes = h_code.encode("utf-8")
        if (not header_path.is_file()) or header_path.read_bytes() != header_bytes:
            header_path.write_bytes(header_bytes)

    # Collect C sources from transitive `.zc` `csource` directives + manifest + std shim
    manifest_c_sources: List[str] = []
    for rel_cs in manifest.c_sources_for_os(target_info.os):
        p = _resolve_project_path(rel_cs, project_root)
        if not p.is_file():
            raise ZcError.single(
                code="E0002",
                message=f"C source listed in `zc.toml` not found: `{rel_cs}` (resolved to `{p}`)",
                exit_code=EXIT_CLI_IO,
            )
        manifest_c_sources.append(str(p))

    eff_extra_inputs: List[str] = dedupe_paths_canonical(
        [*prog.csource_files, *manifest_c_sources]
    )
    uses_std_shim = any(name.startswith("zc_std_") for name in tc.extern_fns)
    if uses_std_shim:
        shim_path = csrc_dir / "zclang_std_shim.c"
        if shim_path.is_file():
            eff_extra_inputs = dedupe_paths_canonical([*eff_extra_inputs, str(shim_path)])

    # Build deterministic compile flags for C11 compilation units
    all_inc_paths: List[Path] = [csrc_dir.resolve()]
    seen_inc_p: Set[Path] = {csrc_dir.resolve()}
    extra_inc_strs: List[str] = []
    for inc_s in resolved_inc_dirs:
        ip = Path(inc_s).resolve()
        if ip not in seen_inc_p:
            seen_inc_p.add(ip)
            all_inc_paths.append(ip)
            extra_inc_strs.append(str(ip))
    for c_inc in cimport_inc_dirs:
        cp = c_inc.resolve()
        if cp not in seen_inc_p:
            seen_inc_p.add(cp)
            all_inc_paths.append(cp)
            extra_inc_strs.append(str(cp))

    _cc_k, _cc_p, _eff_b, compile_flags = build_cc_compile_flags(
        cc=cc_pref,
        backend=backend_pref,
        target=target,
        opt=opt,
        debug_lines=eff_debug,
        flto=flto,
        march=march,
        simd=simd,
        sanitize=sanitize,
        include_dirs=extra_inc_strs,
        defines=manifest.defines,
        csrc_dir=csrc_dir,
        resolve_in_path=True,
    )
    san_flags = [] if eff_backend == "compcert" else _sanitizer_flags(sanitize, compiler)

    cache_hits = 0
    compiled_units = 0
    compiled_objs: List[Path] = []
    unit_keys: List[Tuple[str, str, bool]] = []
    raw_extra_objs: List[Path] = []

    # 1. Compile generated ZC C11 unit (cached by SHA-256)
    zc_obj, zc_key, zc_hit = _compile_c_unit_cached(
        c_code.encode("utf-8"),
        display_name=_rel_display(entry_path, project_root),
        unit_stem=f"zc_{manifest.name}_{mode}",
        source_dir=entry_path.parent,
        cache_dir=cache_dir,
        compiler=cc_prefix,
        compiler_id=compiler_id,
        compile_flags=compile_flags,
        header_search_dirs=all_inc_paths,
        cc_kind=cc_kind,
        target=target,
        is_zc_unit=True,
        quiet=quiet,
        stream=stream,
    )
    compiled_objs.append(zc_obj)
    unit_keys.append((zc_obj.name, zc_key))
    if zc_hit:
        cache_hits += 1
    else:
        compiled_units += 1

    # 2. Partition extra inputs and compile `.c`/`.s` units with SHA-256 cache
    src_and_objs, static_archives, shared_libs = partition_link_inputs(eff_extra_inputs)
    for extra in src_and_objs:
        ep = Path(extra)
        if ep.suffix.lower() in (".c", ".s"):
            e_obj, e_key, e_hit = _compile_c_unit_cached(
                ep,
                display_name=_rel_display(ep, project_root),
                unit_stem=ep.stem,
                source_dir=ep.parent,
                cache_dir=cache_dir,
                compiler=cc_prefix,
                compiler_id=compiler_id,
                compile_flags=compile_flags,
                header_search_dirs=all_inc_paths,
                cc_kind=cc_kind,
                target=target,
                is_zc_unit=False,
                quiet=quiet,
                stream=stream,
            )
            compiled_objs.append(e_obj)
            unit_keys.append((e_obj.name, e_key))
            if e_hit:
                cache_hits += 1
            else:
                compiled_units += 1
        else:
            compiled_objs.append(ep)
            raw_extra_objs.append(ep)

    # 3. Link binary or archive static library (also SHA-256 stamped!)
    link_dir = cache_dir / "link"
    link_dir.mkdir(parents=True, exist_ok=True)
    stamp_path = link_dir / f"{_sanitize_stem(manifest.name)}_{mode}.sha256"

    if is_lib:
        use_coff_lib = is_msvc_coff_lib_mode(None, target=target, cc_kind=cc_kind)
        if use_coff_lib:
            output_path = out_dir / f"{manifest.name}.lib"
            ar_kind, ar_prefix = detect_msvc_archiver(
                compiler=compiler, target=target, resolve_in_path=True
            )
            ar_id = _compiler_identity(ar_prefix)
            ar_label = " ".join(ar_prefix)
        else:
            output_path = out_dir / f"lib{manifest.name}.a"
            ar_kind = "ar"
            ar_prefix = detect_posix_archiver_argv(compiler, flto=flto, resolve_in_path=True)
            ar_id = _compiler_identity(ar_prefix)
            ar_label = " ".join(ar_prefix)

        link_key = _hash_link_step(
            mode="lib",
            compiler_id=ar_id,
            unit_keys=unit_keys,
            raw_files=raw_extra_objs,
            tail_args=(),
            extra_link_flags=(),
            output_path=output_path,
            header_bytes=header_bytes,
        )
        link_cache_hit = (
            output_path.is_file()
            and header_path is not None
            and header_path.is_file()
            and stamp_path.is_file()
            and stamp_path.read_text(encoding="utf-8").strip() == link_key
        )
        if link_cache_hit:
            if not quiet:
                print(f"[cache hit] {_rel_display(output_path, project_root)}", file=stream)
        else:
            if not quiet:
                print(f"[link] {_rel_display(output_path, project_root)}", file=stream)
            if use_coff_lib:
                tmp_archive = out_dir / f".{manifest.name}_{os.getpid()}.tmp.lib"
                if tmp_archive.exists():
                    tmp_archive.unlink()
                ar_cmd = build_msvc_archive_command(
                    ar_kind, ar_prefix, str(tmp_archive), [str(o) for o in compiled_objs]
                )
            else:
                tmp_archive = out_dir / f".lib{manifest.name}_{os.getpid()}.a.tmp"
                if tmp_archive.exists():
                    tmp_archive.unlink()
                ar_cmd = [*ar_prefix, "rcs", str(tmp_archive), *(str(o) for o in compiled_objs)]
            ar_proc = subprocess.run(ar_cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
            if ar_proc.returncode != 0:
                try:
                    if tmp_archive.exists():
                        tmp_archive.unlink()
                except OSError:
                    pass
                err_msg = (ar_proc.stderr or ar_proc.stdout or "").strip()
                raise ZcError.single(
                    code="E6003",
                    message=f"archiver `{ar_label}` failed (rc={ar_proc.returncode}):\n{err_msg}",
                    exit_code=EXIT_C11_BACKEND,
                )
            os.replace(tmp_archive, output_path)
            stamp_path.write_text(link_key + "\n", encoding="utf-8")
    else:
        exe_suf = ".exe" if (eff_target_os == "windows" or (target is None and os.name == "nt")) else ""
        output_path = out_dir / f"{manifest.name}{exe_suf}"
        resolved_lib_dirs = [str(_resolve_project_path(ld, project_root)) for ld in manifest.lib_dirs]
        eff_libs: List[str] = list(prog.link_libs) + manifest.links_for_os(target_info.os)
        if uses_std_shim and (eff_target_os == "windows" or (target is None and os.name == "nt")):
            eff_libs.append("ws2_32")
        eff_libs.extend(link_libs_for_compiler(compiler, target=target))

        eff_plat = _platform_name_for_target(target)
        tail_args = build_linker_tail_args(
            static_archives=static_archives,
            shared_libs=shared_libs,
            lib_dirs=resolved_lib_dirs,
            libs=eff_libs,
            compiler=compiler,
            platform_name=eff_plat,
        )
        link_flags: List[str] = []
        if target is not None:
            if cc_kind == "zig":
                link_flags.extend(["-target", normalize_zig_target(target)])
            elif cc_kind in ("clang", "clang-cl"):
                link_flags.append(f"--target={target}")
        if flto and eff_backend != "compcert" and not is_cl_compiler(cc_kind):
            link_flags.append("-flto")
        if not is_cl_compiler(cc_kind):
            link_flags.extend(san_flags)

        raw_link_files = [*raw_extra_objs, *(Path(a) for a in static_archives), *(Path(s) for s in shared_libs)]
        link_key = _hash_link_step(
            mode="bin",
            compiler_id=compiler_id,
            unit_keys=unit_keys,
            raw_files=raw_link_files,
            tail_args=tail_args,
            extra_link_flags=link_flags,
            output_path=output_path,
        )
        link_cache_hit = (
            output_path.is_file()
            and stamp_path.is_file()
            and stamp_path.read_text(encoding="utf-8").strip() == link_key
        )
        if link_cache_hit:
            if not quiet:
                print(f"[cache hit] {_rel_display(output_path, project_root)}", file=stream)
        else:
            if not quiet:
                print(f"[link] {_rel_display(output_path, project_root)}", file=stream)
            if is_cl_compiler(cc_kind):
                link_cmd = (
                    list(cc_prefix)
                    + ["/nologo"]
                    + link_flags
                    + [str(o) for o in compiled_objs]
                    + [f"/Fe{output_path}"]
                    + tail_args
                )
            else:
                link_cmd = (
                    list(cc_prefix)
                    + link_flags
                    + [str(o) for o in compiled_objs]
                    + ["-o", str(output_path)]
                    + tail_args
                )
            l_proc = subprocess.run(link_cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
            if l_proc.returncode != 0:
                err_msg = (l_proc.stderr or l_proc.stdout or "").strip()
                raise ZcError.single(
                    code="E6003",
                    message=f"C11 linker `{' '.join(cc_prefix)}` failed (rc={l_proc.returncode}):\n{err_msg}",
                    exit_code=EXIT_C11_BACKEND,
                )
            stamp_path.write_text(link_key + "\n", encoding="utf-8")

    return BuildResult(
        mode=mode,
        output_path=output_path,
        header_path=header_path,
        cache_hits=cache_hits,
        compiled_units=compiled_units,
        link_cache_hit=link_cache_hit,
        aara_fn_count=len(aara.functions),
        warnings=warnings,
    )


# ---------------------------------------------------------------------------
# Project Scaffolding (`zc init`)
# ---------------------------------------------------------------------------


def _c_ident_prefix(name: str) -> str:
    cleaned = re.sub(r"[^A-Za-z0-9_]", "_", name)
    if not cleaned or cleaned[0].isdigit():
        cleaned = f"zc_{cleaned}"
    return cleaned


def init_project(
    target_dir: Path,
    *,
    name: Optional[str] = None,
    lib: bool = False,
    force: bool = False,
    stream: TextIO = sys.stdout,
) -> Path:
    """Scaffold a new zero-CMake ZC project (`zc.toml`, `src/`, `tests/`)."""
    root = target_dir.resolve()
    manifest_path = root / "zc.toml"
    if manifest_path.exists() and not force:
        raise ZcError.single(
            code="E0002",
            message=f"`{manifest_path}` already exists (pass `--force` to overwrite)",
            exit_code=EXIT_CLI_IO,
        )

    pkg_name = _validate_pkg_name(
        (name if name is not None else root.name) or "zc_app",
        code="E0001",
        context="cannot initialize ZC project",
    )

    kind = "lib" if lib else "bin"
    entry_rel = "src/lib.zc" if lib else "src/main.zc"
    fn_prefix = _c_ident_prefix(pkg_name)

    root.mkdir(parents=True, exist_ok=True)
    (root / "src").mkdir(parents=True, exist_ok=True)
    (root / "tests").mkdir(parents=True, exist_ok=True)

    toml_text = (
        "[package]\n"
        f'name = "{pkg_name}"\n'
        'version = "0.1.0"\n'
        f'kind = "{kind}"\n'
        f'entry = "{entry_rel}"\n'
        "\n"
        "[build]\n"
        'opt = "O3"\n'
        "strict_syntax = true\n"
        'include_dirs = ["src"]\n'
        "c_sources = []\n"
        "libs = []\n"
        "\n"
        "[links]\n"
        "linux = []\n"
        "windows = []\n"
        "macos = []\n"
    )
    manifest_path.write_text(toml_text, encoding="utf-8")

    if lib:
        src_content = (
            f'pub extern "C" fn {fn_prefix}_add(a: i32, b: i32) -> i32 {{\n'
            "    a + b\n"
            "}\n"
            "\n"
            "fn test_lib_add() -> i32 {\n"
            f"    if {fn_prefix}_add(19i32, 23i32) == 42i32 {{ 0i32 }} else {{ 1i32 }}\n"
            "}\n"
        )
        test_content = (
            'import "../src/lib.zc"\n'
            "\n"
            "fn main() -> i32 {\n"
            f"    if {fn_prefix}_add(20i32, 22i32) == 42i32 {{ 0i32 }} else {{ 1i32 }}\n"
            "}\n"
        )
    else:
        src_content = (
            "fn add(a: i32, b: i32) -> i32 {\n"
            "    a + b\n"
            "}\n"
            "\n"
            "fn test_add() -> i32 {\n"
            "    if add(20i32, 22i32) == 42i32 { 0i32 } else { 1i32 }\n"
            "}\n"
            "\n"
            "fn main() -> i32 {\n"
            "    ans := add(20i32, 22i32)\n"
            "    if ans == 42i32 { 0i32 } else { 1i32 }\n"
            "}\n"
        )
        test_content = (
            "fn main() -> i32 {\n"
            "    x := 21i32 + 21i32\n"
            "    if x == 42i32 { 0i32 } else { 1i32 }\n"
            "}\n"
        )

    entry_file = root / entry_rel
    if force or not entry_file.exists():
        entry_file.write_text(src_content, encoding="utf-8")
    test_file = root / "tests" / "basic_test.zc"
    if force or not test_file.exists():
        test_file.write_text(test_content, encoding="utf-8")

    print(f"Initialized ZC {kind} project `{pkg_name}` in {root}", file=stream)
    print("  - zc.toml", file=stream)
    print(f"  - {entry_rel}", file=stream)
    print("  - tests/basic_test.zc", file=stream)
    return manifest_path


# ---------------------------------------------------------------------------
# Project Test Discovery & Execution (`zc test`)
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class _DiscoveredTest:
    name: str
    zc_file: Path
    harness_fn: Optional[str]  # None => run file's `fn main`; str => synthesize harness calling `harness_fn()`
    harness_ret_type: str = "i32"
    seeded: bool = False


@dataclass(frozen=True)
class TestOutcome:
    name: str
    passed: bool
    duration_s: float
    aara_status: str
    detail: str = ""


def _is_seeded_test_fn(item: FnDef) -> bool:
    """`fn test_*(seed: u64)`: run once per seed (idea from Blood, MIT)."""
    return (
        len(item.params) == 1
        and isinstance(item.params[0].type_expr, PrimType)
        and item.params[0].type_expr.name == "u64"
    )


def _is_test_fn(item: TopItem) -> Optional[Tuple[str, str, bool]]:
    """Return `(fn_name, ret_type_name, seeded)` for a `fn test_*()` or `fn test_*(seed: u64)`."""
    if not isinstance(item, FnDef):
        return None
    if not item.name.startswith("test_"):
        return None
    if item.is_comptime or item.generic_params:
        return None
    seeded = _is_seeded_test_fn(item)
    if item.params and not seeded:
        return None
    if item.return_type is None:
        return item.name, "unit", seeded
    if isinstance(item.return_type, PrimType) and item.return_type.name in ("i32", "i64", "unit"):
        return item.name, item.return_type.name, seeded
    return None


def _collect_test_fns_and_main(
    parsed: Program, target_info: TargetInfo
) -> Tuple[bool, List[Tuple[str, str, bool]]]:
    """Collect `(has_main, test_fns)` from top-level items, evaluating file-local `comptime if` blocks."""
    evaluator = ComptimeEvaluator(target_info)
    has_main = False
    test_fns: List[Tuple[str, str, bool]] = []

    def _walk(items: Sequence[TopItem]) -> None:
        nonlocal has_main
        for it in items:
            if isinstance(it, FnDef) and it.is_comptime:
                evaluator.comptime_fns[it.name] = it
        for item in items:
            if isinstance(item, ComptimeIfTop):
                try:
                    cond_val = evaluator.eval_bool_cond(item.cond)
                except ZcError:
                    # If condition depends on an imported const, skip during discovery
                    continue
                _walk(item.then_items if cond_val else item.else_items)
                continue
            if isinstance(item, ConstDef):
                try:
                    evaluator.reset_budget()
                    cv = evaluator.eval_expr(item.init)
                    cv = evaluator._coerce_for_type_expr(cv, item.type_expr, item.span)
                    evaluator.consts[item.name] = cv
                except ZcError:
                    pass
                continue
            if isinstance(item, FnDef) and item.name == "main":
                has_main = True
            info = _is_test_fn(item)
            if info is not None:
                test_fns.append(info)

    _walk(parsed.items)
    return has_main, test_fns


def _discover_project_tests(
    manifest: ZcManifest,
    target_info: TargetInfo,
    filter_substr: Optional[str] = None,
) -> List[_DiscoveredTest]:
    project_root = manifest.project_root
    discovered: List[_DiscoveredTest] = []

    # 1. Discover `fn test_*() -> i32` in `src/**/*.zc` and manifest entry file
    src_candidates: List[Path] = []
    seen_src: Set[Path] = set()
    entry_p = _resolve_project_path(manifest.entry, project_root)
    if entry_p.is_file():
        seen_src.add(entry_p)
        src_candidates.append(entry_p)
    src_dir = project_root / "src"
    if src_dir.is_dir():
        for p in sorted(src_dir.rglob("*.zc")):
            rp = p.resolve()
            if rp not in seen_src:
                seen_src.add(rp)
                src_candidates.append(rp)

    for sf in src_candidates:
        rel_sf = _rel_display(sf, project_root)
        try:
            src_txt = sf.read_text(encoding="utf-8")
            parsed = parse_source(src_txt, filename=str(sf))
        except (OSError, ZcError):
            # Surface parse/IO errors in `src/*.zc` as a FAIL test entry instead of silently ignoring!
            if filter_substr is None or filter_substr in rel_sf:
                discovered.append(_DiscoveredTest(name=rel_sf, zc_file=sf, harness_fn=None))
            continue
        _has_main, src_test_fns = _collect_test_fns_and_main(parsed, target_info)
        for fn_name, ret_ty, seeded in src_test_fns:
            tname = f"{rel_sf}::{fn_name}"
            if filter_substr is None or filter_substr in tname:
                discovered.append(
                    _DiscoveredTest(
                        name=tname,
                        zc_file=sf,
                        harness_fn=fn_name,
                        harness_ret_type=ret_ty,
                        seeded=seeded,
                    )
                )

    # 2. Discover `tests/**/*.zc`
    tests_dir = project_root / "tests"
    if tests_dir.is_dir():
        for tf in sorted(tests_dir.rglob("*.zc")):
            rtf = tf.resolve()
            rel_tf = _rel_display(rtf, project_root)
            has_main = False
            test_fns = []
            try:
                tf_parsed = parse_source(rtf.read_text(encoding="utf-8"), filename=str(rtf))
                has_main, test_fns = _collect_test_fns_and_main(tf_parsed, target_info)
            except (OSError, ZcError):
                # Still schedule the test file so compile/parse error is properly reported as FAIL!
                has_main = True

            if has_main or not test_fns:
                if filter_substr is None or filter_substr in rel_tf:
                    discovered.append(_DiscoveredTest(name=rel_tf, zc_file=rtf, harness_fn=None))
            else:
                for fn_name, ret_ty, seeded in test_fns:
                    tname = f"{rel_tf}::{fn_name}"
                    if filter_substr is None or filter_substr in tname:
                        discovered.append(
                            _DiscoveredTest(
                                name=tname,
                                zc_file=rtf,
                                harness_fn=fn_name,
                                harness_ret_type=ret_ty,
                                seeded=seeded,
                            )
                        )

    return discovered


# Appended to a seeded test's C unit: the harness reads the seed at run time, so
# one compiled binary serves every seed.
_TEST_SEED_C = """
#include <stdlib.h>
uint64_t zc_test_seed(void);
uint64_t zc_test_seed(void) {
    const char *s = getenv("ZC_TEST_SEED");
    return s ? (uint64_t)strtoull(s, NULL, 10) : 0u;
}
"""

DEFAULT_TEST_SEEDS = range(0, 8)


def _inject_test_harness_main(
    prog: Program, fn_name: str, ret_ty: str, *, module_filename: str, seeded: bool = False
) -> Program:
    """Replace any existing `fn main` in `prog` with a zero-malloc harness calling `fn_name()`.

    Normalizes non-zero return values so multiples of 256 (or 64-bit values) cannot wrap to POSIX exit code 0.
    """
    arg = "zc_test_seed()" if seeded else ""
    if ret_ty == "i32":
        harness_src = (
            "fn main() -> i32 {\n"
            f"    let _zc_rc: i32 = {fn_name}({arg});\n"
            "    if _zc_rc == 0i32 { 0i32 } else { if (_zc_rc % 256i32) == 0i32 { 1i32 } else { _zc_rc } }\n"
            "}\n"
        )
    elif ret_ty == "i64":
        harness_src = (
            "fn main() -> i32 {\n"
            f"    let _zc_rc: i64 = {fn_name}({arg});\n"
            "    if _zc_rc == 0i64 { 0i32 } else { 1i32 }\n"
            "}\n"
        )
    else:
        harness_src = f"fn main() -> i32 {{ {fn_name}({arg}); 0i32 }}\n"
    if seeded:
        harness_src = 'extern "C" {\n    fn zc_test_seed() -> u64\n}\n' + harness_src

    harness_prog = parse_source(harness_src, filename=module_filename)
    filtered_items = [
        it for it in prog.items if not (isinstance(it, FnDef) and it.name == "main")
    ]
    filtered_items.extend(harness_prog.items)
    return Program(
        items=tuple(filtered_items),
        span=prog.span,
        cimport_headers=prog.cimport_headers,
        csource_files=prog.csource_files,
        link_libs=prog.link_libs,
    )


def _run_single_discovered_test(
    test: _DiscoveredTest,
    manifest: ZcManifest,
    *,
    cc_pref: str,
    cc_kind: str,
    cc_prefix: Sequence[str],
    eff_backend: str,
    compiler_id: str,
    target_info: TargetInfo,
    target: Optional[str],
    opt: str,
    debug_info: bool,
    flto: bool,
    march: Optional[str],
    simd: str,
    sanitize: str,
    cimport_pre: bool,
    strict_syntax: bool = False,
    seeds: Sequence[int] = DEFAULT_TEST_SEEDS,
) -> TestOutcome:
    t0 = time.monotonic()
    compiler = cc_prefix[0]
    project_root = manifest.project_root
    cache_dir = project_root / ".zc-cache"
    csrc_dir = _repo_csrc_dir()
    stdlib_dir = _repo_stdlib_dir()

    resolved_inc_dirs: List[str] = []
    seen_inc: Set[Path] = set()
    for inc in (*manifest.include_dirs, "src", "."):
        ip = _resolve_project_path(inc, project_root)
        if ip.is_dir() and ip not in seen_inc:
            seen_inc.add(ip)
            resolved_inc_dirs.append(str(ip))

    try:
        src_text = test.zc_file.read_text(encoding="utf-8")
        if strict_syntax:
            _run_strict_syntax_check(src_text, str(test.zc_file))
        prog = parse_source(src_text, filename=str(test.zc_file))
        dep_tracker: Dict[str, List[Any]] = {}
        prog, cimport_inc_dirs = expand_imports_cimports_and_comptime(
            prog,
            filename=str(test.zc_file),
            include_dirs=resolved_inc_dirs,
            stdlib_dir=stdlib_dir,
            csrc_dir=csrc_dir,
            target=target_info,
            cimport_preprocess=cimport_pre,
            cimport_cc=compiler if cimport_pre else None,
            cimport_defines=manifest.defines,
            dep_tracker=dep_tracker,
        )
        _check_c_attachments(manifest, dep_tracker)
        if test.harness_fn is not None:
            prog = _inject_test_harness_main(
                prog,
                test.harness_fn,
                test.harness_ret_type,
                module_filename=str(test.zc_file),
                seeded=test.seeded,
            )

        prog = monomorphize_program(prog)
        tc = check_program(prog, manifest.caps)
        qr = analyze_qtt_regions(prog, tc)
        fusion_rep = analyze_loop_fusion(prog, tc, qr, target_arch=target_info.arch)
        elided_lets: Optional[Set[int]] = (
            fusion_rep.elided_let_ids if fusion_rep.elided_let_ids else None
        )
        sc = analyze_storage_coloring(prog, tc, qr, elided_let_ids=elided_lets)
        contract_rep = verify_contracts(prog, tc, strict=False)
        aara = verify_aara_bounds(prog, tc, qr, elided_let_ids=elided_lets)
        dbsp_rep = analyze_dbsp_views(prog, tc) if tc.incremental_views else None
        phase_rep = analyze_phase_schedules(prog, tc) if tc.phases else None
        ram_budget_rep_t = None
        if extract_program_ram_budgets(prog):
            ram_budget_rep_t = analyze_program_mem_budget(
                prog,
                tc,
                sc,
                aara,
                phase_rep=phase_rep,
                fusion_rep=fusion_rep,
                enforce=True,
            )
        aara_status = f"AARA: OK ({len(aara.functions)} fns)"
        c_code = emit_c11(
            prog,
            tc,
            qr,
            sc,
            aara,
            lib_mode=False,
            emit_line_directives=debug_info,
            backend=eff_backend,
            fusion_report=fusion_rep,
            contract_report=contract_rep,
            dbsp_report=dbsp_rep,
            phase_report=phase_rep,
            ram_budget_rep=ram_budget_rep_t,
        )

        if test.seeded:
            c_code += _TEST_SEED_C

        manifest_c_sources: List[str] = []
        for rel_cs in manifest.c_sources_for_os(target_info.os):
            p = _resolve_project_path(rel_cs, project_root)
            if not p.is_file():
                raise ZcError.single(
                    code="E0002",
                    message=f"C source listed in `zc.toml` not found: `{rel_cs}`",
                    exit_code=EXIT_CLI_IO,
                )
            manifest_c_sources.append(str(p))

        eff_extra = dedupe_paths_canonical([*prog.csource_files, *manifest_c_sources])
        uses_std_shim = any(name.startswith("zc_std_") for name in tc.extern_fns)
        if uses_std_shim:
            shim_path = csrc_dir / "zclang_std_shim.c"
            if shim_path.is_file():
                eff_extra = dedupe_paths_canonical([*eff_extra, str(shim_path)])

        all_inc_paths: List[Path] = [csrc_dir.resolve()]
        seen_inc_p: Set[Path] = {csrc_dir.resolve()}
        extra_inc_strs: List[str] = []
        for inc_s in resolved_inc_dirs:
            ip = Path(inc_s).resolve()
            if ip not in seen_inc_p:
                seen_inc_p.add(ip)
                all_inc_paths.append(ip)
                extra_inc_strs.append(str(ip))
        for c_inc in cimport_inc_dirs:
            cp = c_inc.resolve()
            if cp not in seen_inc_p:
                seen_inc_p.add(cp)
                all_inc_paths.append(cp)
                extra_inc_strs.append(str(cp))

        _cc_k, _cc_p, _eff_b, compile_flags = build_cc_compile_flags(
            cc=cc_pref,
            backend=eff_backend,
            target=target,
            opt=opt,
            debug_lines=debug_info,
            flto=flto,
            march=march,
            simd=simd,
            sanitize=sanitize,
            include_dirs=extra_inc_strs,
            defines=manifest.defines,
            csrc_dir=csrc_dir,
            resolve_in_path=True,
        )
        san_flags = [] if eff_backend == "compcert" else _sanitizer_flags(sanitize, compiler)

        test_objs: List[Path] = []
        zc_obj, _, _ = _compile_c_unit_cached(
            c_code.encode("utf-8"),
            display_name=test.name,
            unit_stem=f"test_{test.name}",
            source_dir=test.zc_file.parent,
            cache_dir=cache_dir,
            compiler=cc_prefix,
            compiler_id=compiler_id,
            compile_flags=compile_flags,
            header_search_dirs=all_inc_paths,
            cc_kind=cc_kind,
            target=target,
            is_zc_unit=True,
            quiet=True,
        )
        test_objs.append(zc_obj)

        src_and_objs, static_archives, shared_libs = partition_link_inputs(eff_extra)
        for extra in src_and_objs:
            ep = Path(extra)
            if ep.suffix.lower() in (".c", ".s"):
                e_obj, _, _ = _compile_c_unit_cached(
                    ep,
                    display_name=_rel_display(ep, project_root),
                    unit_stem=ep.stem,
                    source_dir=ep.parent,
                    cache_dir=cache_dir,
                    compiler=cc_prefix,
                    compiler_id=compiler_id,
                    compile_flags=compile_flags,
                    header_search_dirs=all_inc_paths,
                    cc_kind=cc_kind,
                    target=target,
                    is_zc_unit=False,
                    quiet=True,
                )
                test_objs.append(e_obj)
            else:
                test_objs.append(ep)

        resolved_lib_dirs = [str(_resolve_project_path(ld, project_root)) for ld in manifest.lib_dirs]
        eff_libs: List[str] = list(prog.link_libs) + manifest.links_for_os(target_info.os)
        if uses_std_shim and os.name == "nt":
            eff_libs.append("ws2_32")
        eff_libs.extend(link_libs_for_compiler(compiler, target=target))
        tail_args = build_linker_tail_args(
            static_archives=static_archives,
            shared_libs=shared_libs,
            lib_dirs=resolved_lib_dirs,
            libs=eff_libs,
            compiler=compiler,
            platform_name=_platform_name_for_target(target),
        )

        link_flags: List[str] = []
        if target is not None:
            if cc_kind == "zig":
                link_flags.extend(["-target", normalize_zig_target(target)])
            elif cc_kind in ("clang", "clang-cl"):
                link_flags.append(f"--target={target}")
        if flto and eff_backend != "compcert" and not is_cl_compiler(cc_kind):
            link_flags.append("-flto")
        if not is_cl_compiler(cc_kind):
            link_flags.extend(san_flags)

        with tempfile.TemporaryDirectory(prefix="zc_test_") as td:
            exe_suf = ".exe" if os.name == "nt" else ""
            exe_path = Path(td) / f"{_sanitize_stem(test.name)}{exe_suf}"
            if is_cl_compiler(cc_kind):
                link_cmd = (
                    list(cc_prefix)
                    + ["/nologo"]
                    + link_flags
                    + [str(o) for o in test_objs]
                    + [f"/Fe{exe_path}"]
                    + tail_args
                )
            else:
                link_cmd = (
                    list(cc_prefix)
                    + link_flags
                    + [str(o) for o in test_objs]
                    + ["-o", str(exe_path)]
                    + tail_args
                )
            l_proc = subprocess.run(link_cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
            if l_proc.returncode != 0:
                err_msg = (l_proc.stderr or l_proc.stdout or "").strip()
                raise ZcError.single(
                    code="E6003",
                    message=f"C11 linker `{compiler}` failed (rc={l_proc.returncode}):\n{err_msg}",
                    exit_code=EXIT_C11_BACKEND,
                )
            failed_seed: Optional[int] = None
            for seed in seeds if test.seeded else (None,):
                env = None if seed is None else {**os.environ, "ZC_TEST_SEED": str(seed)}
                r_proc = subprocess.run(
                    [str(exe_path)],
                    cwd=project_root,
                    env=env,
                    stdout=subprocess.PIPE,
                    stderr=subprocess.PIPE,
                    text=True,
                )
                if r_proc.returncode != 0:
                    failed_seed = seed
                    break
            dt = time.monotonic() - t0
            if r_proc.returncode == 0:
                return TestOutcome(name=test.name, passed=True, duration_s=dt, aara_status=aara_status)
            out_detail = "\n".join(s for s in (r_proc.stdout.strip(), r_proc.stderr.strip()) if s)
            detail = f"exit code {r_proc.returncode}" + (f"\n{out_detail}" if out_detail else "")
            if failed_seed is not None:
                detail += f"\nfailed with seed {failed_seed}; replay: zc test --filter {test.name} --seed {failed_seed}"
            return TestOutcome(
                name=test.name,
                passed=False,
                duration_s=dt,
                aara_status=aara_status,
                detail=detail,
            )
    except ZcError as err:
        dt = time.monotonic() - t0
        aara_st = "AARA: FAILED" if any(d.code.startswith("E5") for d in err.diagnostics) else "AARA: N/A"
        return TestOutcome(
            name=test.name,
            passed=False,
            duration_s=dt,
            aara_status=aara_st,
            detail=_format_diagnostics_for_files(err.diagnostics),
        )
    except OSError as exc:
        dt = time.monotonic() - t0
        return TestOutcome(
            name=test.name,
            passed=False,
            duration_s=dt,
            aara_status="AARA: N/A",
            detail=str(exc),
        )


def _failed_tests_file(manifest: ZcManifest) -> Path:
    return manifest.project_root / ".zc-cache" / "failed-tests.txt"


def _read_failed_tests(manifest: ZcManifest) -> Set[str]:
    try:
        return set(_failed_tests_file(manifest).read_text(encoding="utf-8").splitlines())  # paths may hold spaces
    except (OSError, UnicodeDecodeError):
        return set()


def _record_failed_tests(manifest: ZcManifest, outcomes: Sequence[TestOutcome]) -> None:
    """Keep earlier failures that did not run this time; forget the ones that now pass."""
    failed = {o.name for o in outcomes if not o.passed}
    failed |= _read_failed_tests(manifest) - {o.name for o in outcomes}
    path = _failed_tests_file(manifest)
    try:
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text("".join(f"{name}\n" for name in sorted(failed)), encoding="utf-8")
    except OSError:
        pass  # a read-only project still gets its test result


def test_project(
    manifest: ZcManifest,
    *,
    filter_substr: Optional[str] = None,
    opt_override: Optional[str] = None,
    debug_info: bool = False,
    debug_lines_override: Optional[bool] = None,
    cc_override: Optional[str] = None,
    backend_override: Optional[str] = None,
    target_override: Optional[str] = None,
    flto_override: Optional[bool] = None,
    march_override: Optional[str] = None,
    simd_override: Optional[str] = None,
    sanitize_override: Optional[str] = None,
    target_os: str = "auto",
    target_arch: str = "auto",
    cimport_preprocess_override: Optional[bool] = None,
    strict_syntax_override: Optional[bool] = None,
    seeds: Sequence[int] = DEFAULT_TEST_SEEDS,
    only_failed: bool = False,
    shard: Optional[Tuple[int, int]] = None,
    stream: TextIO = sys.stdout,
) -> Tuple[int, List[TestOutcome]]:
    """Discover and run all project tests (`tests/*.zc` and `src/*.zc` `fn test_*()`)."""
    opt = opt_override if opt_override is not None else manifest.opt
    cc_pref = cc_override if cc_override is not None else manifest.cc
    backend_pref = backend_override if backend_override is not None else manifest.backend
    target = target_override if target_override is not None else manifest.target
    eff_debug = (
        debug_lines_override
        if debug_lines_override is not None
        else (debug_info or manifest.debug_lines)
    )
    flto = flto_override if flto_override is not None else manifest.flto
    march = march_override if march_override is not None else manifest.march
    simd = simd_override if simd_override is not None else manifest.simd
    sanitize = sanitize_override if sanitize_override is not None else manifest.sanitize
    cimport_pre = (
        cimport_preprocess_override
        if cimport_preprocess_override is not None
        else manifest.cimport_preprocess
    )
    strict_syntax = (
        strict_syntax_override
        if strict_syntax_override is not None
        else manifest.strict_syntax
    )

    cc_kind, cc_prefix, eff_backend = resolve_cc_kind_and_prefix(
        cc_pref, backend=backend_pref, target=target, resolve_in_path=True, sanitize=sanitize
    )
    compiler_id = _compiler_identity(cc_prefix)
    eff_target_os, eff_target_arch = infer_target_os_arch(target, target_os, target_arch)
    target_info = resolve_target_info(target_os=eff_target_os, target_arch=eff_target_arch)
    tests = _discover_project_tests(manifest, target_info, filter_substr=filter_substr)
    if only_failed:
        failed_before = _read_failed_tests(manifest)
        again = [t for t in tests if t.name in failed_before]
        if again:
            tests = again
        else:
            print("no recorded failure among these tests, running all of them", file=stream)

    if shard is not None:
        index, count = shard
        tests = tests[index - 1 :: count]  # discovery order is stable, so shards never overlap
    t_start = time.monotonic()
    print(f"running {len(tests)} test{'s' if len(tests) != 1 else ''}", file=stream)
    outcomes: List[TestOutcome] = []
    for t in tests:
        outcome = _run_single_discovered_test(
            t,
            manifest,
            cc_pref=cc_pref,
            cc_kind=cc_kind,
            cc_prefix=cc_prefix,
            eff_backend=eff_backend,
            compiler_id=compiler_id,
            target_info=target_info,
            target=target,
            opt=opt,
            debug_info=eff_debug,
            flto=flto,
            march=march,
            simd=simd,
            sanitize=sanitize,
            cimport_pre=cimport_pre,
            strict_syntax=strict_syntax,
            seeds=seeds,
        )
        outcomes.append(outcome)
        status = "PASS" if outcome.passed else "FAIL"
        ms = int(round(outcome.duration_s * 1000.0))
        print(f"test {outcome.name} ... {status} ({outcome.aara_status}, {ms}ms)", file=stream)
        if not outcome.passed and outcome.detail:
            for ln in outcome.detail.splitlines():
                print(f"    {ln}", file=stream)

    _record_failed_tests(manifest, outcomes)
    total_s = time.monotonic() - t_start
    passed_cnt = sum(1 for o in outcomes if o.passed)
    failed_cnt = len(outcomes) - passed_cnt
    summary = "ok" if failed_cnt == 0 else "FAILED"
    print(
        f"\ntest result: {summary}. {passed_cnt} passed; {failed_cnt} failed; total {total_s:.2f}s",
        file=stream,
    )
    return (EXIT_OK if failed_cnt == 0 else 1), outcomes


# ---------------------------------------------------------------------------
# Project Clean (`zc clean`)
# ---------------------------------------------------------------------------


def clean_project(manifest: ZcManifest, *, stream: TextIO = sys.stdout) -> List[Path]:
    """Safely remove `.zc-cache/` and `out/` inside the `zc.toml` project directory."""
    root = manifest.project_root.resolve()
    removed: List[Path] = []
    for dirname in (".zc-cache", "out"):
        target = (root / dirname).resolve()
        if target.parent != root:
            raise ZcError.single(
                code="E0001",
                message=f"refusing to remove path outside project root: `{target}`",
                exit_code=EXIT_CLI_IO,
            )
        if target.exists():
            shutil.rmtree(target)
            removed.append(target)
            print(f"Removed {dirname}/", file=stream)
    if not removed:
        print("Already clean (nothing to remove).", file=stream)
    return removed


# ---------------------------------------------------------------------------
# CLI Subcommand Handlers (`init`, `build`, `run`, `test`, `clean`)
# ---------------------------------------------------------------------------


def _add_common_build_flags(parser: argparse.ArgumentParser, *, allow_lib: bool = False) -> None:
    prof = parser.add_mutually_exclusive_group()
    prof.add_argument("--release", action="store_true", help="Build with `-O3` optimizations")
    prof.add_argument("--debug", action="store_true", help="Build with `-O0 -g` debug info")
    if allow_lib:
        parser.add_argument(
            "--lib",
            action="store_true",
            help="Build static library `out/lib<name>.a` (or `out/<name>.lib` on MSVC) + `out/<name>.h`",
        )
    parser.add_argument("--opt", choices=["O0", "O1", "O2", "O3"], default=None, help="Override C11 optimization level")
    parser.add_argument(
        "--cc",
        choices=["auto", "gcc", "clang", "clang-cl", "cl", "zig", "zig cc", "ccomp"],
        default=None,
        help="Override C11 compiler (`auto`, `gcc`, `clang`, `clang-cl`, `cl`, `zig`, `zig cc`, `ccomp`)",
    )
    parser.add_argument(
        "--backend",
        choices=["auto", "c11", "compcert"],
        default=None,
        help="Override C backend (`auto`, `c11`, or `compcert`)",
    )
    parser.add_argument(
        "--target",
        default=None,
        help="Cross-compilation target triple (e.g. x86_64-linux-musl, x86_64-windows-gnu, aarch64-macos)",
    )
    parser.add_argument(
        "-g",
        "--debug-lines",
        dest="debug_lines",
        action="store_true",
        default=None,
        help="Emit C11 `#line` source directives + `-g` debug info",
    )
    parser.add_argument("--flto", action="store_true", default=None, help="Enable `-flto`")
    parser.add_argument("--march", default=None, help="Target CPU microarchitecture (e.g. native, x86-64-v3)")
    parser.add_argument(
        "--simd",
        choices=["auto", "scalar", "sse2", "ssse3", "avx2", "neon"],
        default=None,
        help="SIMD codegen mode",
    )
    parser.add_argument(
        "--sanitize",
        choices=["none", "ubsan", "asan", "ubasan", "tsan"],
        default=None,
        help="Sanitizer mode",
    )
    parser.add_argument(
        "--target-os",
        dest="target_os",
        choices=["auto", "linux", "windows", "macos"],
        default="auto",
        help="Compile-time `target.os`",
    )
    parser.add_argument(
        "--target-arch",
        dest="target_arch",
        choices=["auto", "aarch64", "x86_64"],
        default="auto",
        help="Compile-time `target.arch`",
    )
    parser.add_argument(
        "--cimport-preprocess",
        dest="cimport_preprocess",
        action="store_true",
        default=None,
        help="Preprocess `cimport` headers via C preprocessor (`cc -E`)",
    )
    parser.add_argument(
        "--strict-syntax",
        dest="strict_syntax",
        action="store_true",
        default=None,
        help="Enforce canonical ZC syntax (reject deprecated legacy syntax with E4002)",
    )
    parser.add_argument("--manifest", default=None, help="Path to `zc.toml` (or project directory)")


def _resolve_profile_opts(ns: argparse.Namespace) -> Tuple[Optional[str], bool]:
    if ns.opt is not None:
        return ns.opt, bool(ns.debug)
    if ns.release:
        return "O3", False
    if ns.debug:
        return "O0", True
    return None, False


def cmd_init(argv: Sequence[str], *, prog: str = "zc") -> int:
    parser = argparse.ArgumentParser(
        prog=f"{prog} init",
        description="Scaffold a new zero-CMake ZC project (`zc.toml`, `src/`, `tests/`).",
    )
    parser.add_argument("dir", nargs="?", default=".", help="Target project directory (default: `.`)")
    parser.add_argument("--name", default=None, help="Package name (defaults to directory name)")
    parser.add_argument("--lib", action="store_true", help="Initialize a library project (`src/lib.zc`)")
    parser.add_argument("--force", action="store_true", help="Overwrite existing `zc.toml` and starter files")
    try:
        ns = parser.parse_args(list(argv))
    except SystemExit as exc:
        return EXIT_CLI_IO if exc.code != 0 else EXIT_OK

    try:
        init_project(Path(ns.dir), name=ns.name, lib=ns.lib, force=ns.force)
        return EXIT_OK
    except ZcError as err:
        print(_format_diagnostics_for_files(err.diagnostics), file=sys.stderr)
        return err.exit_code


def cmd_build(argv: Sequence[str], *, prog: str = "zc") -> int:
    parser = argparse.ArgumentParser(
        prog=f"{prog} build",
        description="Incrementally build a `zc.toml` project with SHA-256 object caching.",
    )
    _add_common_build_flags(parser, allow_lib=True)
    try:
        ns = parser.parse_args(list(argv))
    except SystemExit as exc:
        return EXIT_CLI_IO if exc.code != 0 else EXIT_OK

    opt_override, debug_info = _resolve_profile_opts(ns)
    mode_override = "lib" if ns.lib else None
    try:
        manifest_path = find_manifest(ns.manifest)
        manifest = load_manifest(manifest_path)
        res = build_project(
            manifest,
            mode_override=mode_override,
            opt_override=opt_override,
            debug_info=debug_info,
            debug_lines_override=ns.debug_lines,
            cc_override=ns.cc,
            backend_override=ns.backend,
            target_override=ns.target,
            flto_override=ns.flto,
            march_override=ns.march,
            simd_override=ns.simd,
            sanitize_override=ns.sanitize,
            target_os=ns.target_os,
            target_arch=ns.target_arch,
            cimport_preprocess_override=ns.cimport_preprocess,
            strict_syntax_override=ns.strict_syntax,
        )
        if res.warnings:
            print(_format_diagnostics_for_files(res.warnings), file=sys.stderr)
        return EXIT_OK
    except ZcError as err:
        print(_format_diagnostics_for_files(err.diagnostics), file=sys.stderr)
        return err.exit_code


def cmd_run(argv: Sequence[str], *, prog: str = "zc") -> int:
    tokens = list(argv)
    if "--" in tokens:
        sep = tokens.index("--")
        build_argv = tokens[:sep]
        run_args = tokens[sep + 1 :]
    else:
        build_argv = tokens
        run_args = []

    parser = argparse.ArgumentParser(
        prog=f"{prog} run",
        description="Build and run a `zc.toml` project binary (or pass a `.zc` file: `zc run file.zc [args...]`).",
    )
    _add_common_build_flags(parser, allow_lib=False)
    try:
        ns = parser.parse_args(build_argv)
    except SystemExit as exc:
        return EXIT_CLI_IO if exc.code != 0 else EXIT_OK

    opt_override, debug_info = _resolve_profile_opts(ns)
    try:
        manifest_path = find_manifest(ns.manifest)
        manifest = load_manifest(manifest_path)
        if manifest.mode == "lib":
            raise ZcError.single(
                code="E0001",
                message=f"cannot `zc run` library project `{manifest.name}` (`kind = \"lib\"`)",
                hint="use `zc build` to produce `out/lib<name>.a` + `out/<name>.h`, or `zc test` to run tests",
                exit_code=EXIT_CLI_IO,
            )
        res = build_project(
            manifest,
            opt_override=opt_override,
            debug_info=debug_info,
            debug_lines_override=ns.debug_lines,
            cc_override=ns.cc,
            backend_override=ns.backend,
            target_override=ns.target,
            flto_override=ns.flto,
            march_override=ns.march,
            simd_override=ns.simd,
            sanitize_override=ns.sanitize,
            target_os=ns.target_os,
            target_arch=ns.target_arch,
            cimport_preprocess_override=ns.cimport_preprocess,
            strict_syntax_override=ns.strict_syntax,
            stream=sys.stderr,
        )
        if res.warnings:
            print(_format_diagnostics_for_files(res.warnings), file=sys.stderr)
    except ZcError as err:
        print(_format_diagnostics_for_files(err.diagnostics), file=sys.stderr)
        return err.exit_code

    proc = subprocess.run([str(res.output_path), *run_args])
    return proc.returncode


def _parse_seed(text: str) -> int:
    value = int(text, 10)
    if not 0 <= value < 2**64:
        raise argparse.ArgumentTypeError("seed must fit in u64")
    return value


def _parse_shard(text: str) -> Tuple[int, int]:
    index_s, sep, count_s = text.partition("/")
    try:
        index, count = int(index_s), int(count_s) if sep else 0
    except ValueError:
        index = count = 0
    if not 1 <= index <= count:
        raise argparse.ArgumentTypeError("expected I/N with 1 <= I <= N, for example 2/4")
    return index, count


def _parse_seed_range(text: str) -> range:
    start_s, sep, count_s = text.rpartition(":")
    start = _parse_seed(start_s) if sep else 0
    count = int(count_s, 10)
    if count < 1 or start + count > 2**64:
        raise argparse.ArgumentTypeError("expected [START:]COUNT with COUNT >= 1")
    return range(start, start + count)


def cmd_test(argv: Sequence[str], *, prog: str = "zc") -> int:
    parser = argparse.ArgumentParser(
        prog=f"{prog} test",
        description="Discover and execute `tests/*.zc` and `src/*.zc` `fn test_*()` tests with AARA verification.",
    )
    _add_common_build_flags(parser, allow_lib=False)
    parser.add_argument("--filter", default=None, help="Run only tests whose name contains this substring")
    parser.add_argument("--failed", action="store_true", help="Run only the tests that failed in an earlier run")
    parser.add_argument(
        "--shard", type=_parse_shard, default=None, metavar="I/N", help="Run part I of N, to split tests across machines"
    )
    seed_group = parser.add_mutually_exclusive_group()
    seed_group.add_argument("--seed", type=_parse_seed, default=None, help="Run seeded tests with this one seed")
    seed_group.add_argument(
        "--seeds",
        type=_parse_seed_range,
        default=None,
        metavar="[START:]COUNT",
        help="Seeds for `fn test_*(seed: u64)` (default: 0:8)",
    )
    try:
        ns = parser.parse_args(list(argv))
    except SystemExit as exc:
        return EXIT_CLI_IO if exc.code != 0 else EXIT_OK

    opt_override, debug_info = _resolve_profile_opts(ns)
    try:
        manifest_path = find_manifest(ns.manifest)
        manifest = load_manifest(manifest_path)
        rc, _outcomes = test_project(
            manifest,
            filter_substr=ns.filter,
            only_failed=ns.failed,
            shard=ns.shard,
            opt_override=opt_override,
            debug_info=debug_info,
            debug_lines_override=ns.debug_lines,
            cc_override=ns.cc,
            backend_override=ns.backend,
            target_override=ns.target,
            flto_override=ns.flto,
            march_override=ns.march,
            simd_override=ns.simd,
            sanitize_override=ns.sanitize,
            target_os=ns.target_os,
            target_arch=ns.target_arch,
            cimport_preprocess_override=ns.cimport_preprocess,
            strict_syntax_override=ns.strict_syntax,
            seeds=(ns.seed,) if ns.seed is not None else (ns.seeds or DEFAULT_TEST_SEEDS),
        )
        return rc
    except ZcError as err:
        print(_format_diagnostics_for_files(err.diagnostics), file=sys.stderr)
        return err.exit_code


def cmd_clean(argv: Sequence[str], *, prog: str = "zc") -> int:
    parser = argparse.ArgumentParser(
        prog=f"{prog} clean",
        description="Remove `.zc-cache/` and `out/` inside a `zc.toml` project.",
    )
    parser.add_argument("--manifest", default=None, help="Path to `zc.toml` (or project directory)")
    try:
        ns = parser.parse_args(list(argv))
    except SystemExit as exc:
        return EXIT_CLI_IO if exc.code != 0 else EXIT_OK

    try:
        manifest_path = find_manifest(ns.manifest)
        manifest = load_manifest(manifest_path)
        clean_project(manifest)
        return EXIT_OK
    except ZcError as err:
        print(_format_diagnostics_for_files(err.diagnostics), file=sys.stderr)
        return err.exit_code


__all__ = [
    "parse_toml",
    "_parse_toml_fallback",
    "ZcManifest",
    "find_manifest",
    "load_manifest",
    "compute_c_unit_sha256",
    "BuildResult",
    "build_project",
    "init_project",
    "TestOutcome",
    "test_project",
    "clean_project",
    "cmd_init",
    "cmd_build",
    "cmd_run",
    "cmd_test",
    "cmd_clean",
]
