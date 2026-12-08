#!/usr/bin/env python3
"""Package ZC into a portable runnable zipapp (`zc.pyz`) and/or standalone install prefix."""

from __future__ import annotations

import argparse
import os
from pathlib import Path
import shlex
import shutil
import stat
import sys
import tempfile
from typing import Optional, Sequence
import zipapp


_ZIPAPP_MAIN = """\"\"\"Standalone zipapp entrypoint for the ZC compiler.\"\"\"

from __future__ import annotations

import importlib.abc
import importlib.util
from pathlib import Path
import zipfile

_ARCHIVE = Path(__file__).resolve().parent
if _ARCHIVE.is_file():
    _orig_spec_from_file = importlib.util.spec_from_file_location

    class _ZipMemberLoader(importlib.abc.Loader):
        def __init__(self, archive_path: Path, member: str) -> None:
            self._archive = archive_path
            self._member = member

        def exec_module(self, module) -> None:
            with zipfile.ZipFile(self._archive, "r") as zf:
                src = zf.read(self._member).decode("utf-8")
            code = compile(src, f"{self._archive}/{self._member}", "exec")
            exec(code, module.__dict__)

    def _zip_aware_spec(name, location=None, *args, **kwargs):
        if location is not None:
            loc_str = str(location)
            prefix = str(_ARCHIVE)
            if loc_str.startswith(prefix + "/") or loc_str.startswith(prefix + "\\\\"):
                member = loc_str[len(prefix) + 1 :].replace("\\\\", "/")
                return importlib.util.spec_from_loader(
                    name, _ZipMemberLoader(_ARCHIVE, member)
                )
        return _orig_spec_from_file(name, location, *args, **kwargs)

    importlib.util.spec_from_file_location = _zip_aware_spec

from zclang.driver import main

if __name__ == "__main__":
    raise SystemExit(main(prog="zc"))
"""


def _copy_zclang_sources(src_zclang: Path, dst_zclang: Path) -> int:
    """Copy clean `.py` modules from `zclang/` without `__pycache__` or `.pyc` files."""
    if dst_zclang.exists():
        shutil.rmtree(dst_zclang)
    dst_zclang.mkdir(parents=True, exist_ok=True)
    count = 0
    for src_file in sorted(src_zclang.rglob("*.py")):
        if "__pycache__" in src_file.parts:
            continue
        rel = src_file.relative_to(src_zclang)
        dst_file = dst_zclang / rel
        dst_file.parent.mkdir(parents=True, exist_ok=True)
        shutil.copy2(src_file, dst_file)
        count += 1
    return count


def _copy_stdlib(src_stdlib: Path, dst_stdlib: Path) -> int:
    """Copy `stdlib/` (all `.zc` modules) into the install prefix."""
    if dst_stdlib.exists():
        shutil.rmtree(dst_stdlib)
    dst_stdlib.mkdir(parents=True, exist_ok=True)
    count = 0
    for src_file in sorted(src_stdlib.rglob("*.zc")):
        rel = src_file.relative_to(src_stdlib)
        dst_file = dst_stdlib / rel
        dst_file.parent.mkdir(parents=True, exist_ok=True)
        shutil.copy2(src_file, dst_file)
        count += 1
    return count


def _copy_csrc_runtime(src_csrc: Path, dst_csrc: Path) -> int:
    """Copy runtime C11 headers (`*.h`) and runtime C shims (non-`test_*.c`) into `<prefix>/csrc/`."""
    if dst_csrc.exists():
        shutil.rmtree(dst_csrc)
    dst_csrc.mkdir(parents=True, exist_ok=True)
    count = 0
    for src_file in sorted(src_csrc.iterdir()):
        if not src_file.is_file():
            continue
        suf = src_file.suffix.lower()
        if suf == ".h" or (suf == ".c" and not src_file.name.startswith("test_")):
            shutil.copy2(src_file, dst_csrc / src_file.name)
            count += 1
    return count


def _copy_vscode_ext(src_vscode: Path, dst_vscode: Path) -> bool:
    """Copy `editors/vscode-zc/` into the install prefix if present."""
    if not src_vscode.is_dir():
        return False
    if dst_vscode.exists():
        shutil.rmtree(dst_vscode)
    shutil.copytree(
        src_vscode,
        dst_vscode,
        ignore=shutil.ignore_patterns(".git", "node_modules", "__pycache__", "*.pyc"),
    )
    return True


def _copy_farkas_helper(repo_root: Path, dst_root: Path) -> bool:
    """Copy `python/verify_farkas_cert.py` needed by `zclang/codegen_c11.py`."""
    src = repo_root / "python" / "verify_farkas_cert.py"
    if not src.is_file():
        return False
    dst = dst_root / "python" / "verify_farkas_cert.py"
    dst.parent.mkdir(parents=True, exist_ok=True)
    shutil.copy2(src, dst)
    return True


def build_zipapp(repo_root: Path, out_path: Path) -> Path:
    """Build a self-contained runnable `zc.pyz` zipapp into `out_path`."""
    src_zclang = repo_root / "zclang"
    if not src_zclang.is_dir():
        raise FileNotFoundError(f"missing zclang package directory: {src_zclang}")

    resolved_out = out_path.expanduser().resolve()
    resolved_out.parent.mkdir(parents=True, exist_ok=True)

    with tempfile.TemporaryDirectory(prefix="zc_zipapp_stage_") as stage_raw:
        stage_dir = Path(stage_raw)
        _copy_zclang_sources(src_zclang, stage_dir / "zclang")
        _copy_farkas_helper(repo_root, stage_dir)
        (stage_dir / "__main__.py").write_text(_ZIPAPP_MAIN, encoding="utf-8")
        zipapp.create_archive(
            source=stage_dir,
            target=resolved_out,
            interpreter="/usr/bin/env python3",
            compressed=True,
        )

    if os.name != "nt":
        cur_mode = resolved_out.stat().st_mode
        resolved_out.chmod(cur_mode | stat.S_IXUSR | stat.S_IXGRP | stat.S_IXOTH)
    return resolved_out


def _write_posix_launcher(bin_zc: Path, prefix: Path) -> None:
    quoted_prefix = shlex.quote(str(prefix))
    script = (
        "#!/bin/sh\n"
        "set -eu\n"
        f"INSTALLED_PREFIX={quoted_prefix}\n"
        'if [ -d "$INSTALLED_PREFIX/zclang" ] || [ -f "$INSTALLED_PREFIX/lib/zc.pyz" ]; then\n'
        '    ZC_PREFIX="$INSTALLED_PREFIX"\n'
        "else\n"
        '    SCRIPT_DIR="$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)"\n'
        '    ZC_PREFIX="$(CDPATH= cd -- "$SCRIPT_DIR/.." && pwd)"\n'
        "fi\n"
        'export ZC_HOME="${ZC_HOME:-$ZC_PREFIX}"\n'
        'if [ -d "$ZC_PREFIX/zclang" ]; then\n'
        '    export PYTHONPATH="$ZC_PREFIX${PYTHONPATH:+:$PYTHONPATH}"\n'
        '    exec python3 -B -c "import sys; from zclang.driver import main; raise SystemExit(main(sys.argv[1:], prog=\'zc\'))" "$@"\n'
        "fi\n"
        'exec python3 -B "$ZC_PREFIX/lib/zc.pyz" "$@"\n'
    )
    bin_zc.write_text(script, encoding="utf-8", newline="\n")
    if os.name != "nt":
        bin_zc.chmod(0o755)


def _write_windows_launcher(bin_zc_cmd: Path) -> None:
    cmd_text = (
        "@echo off\r\n"
        "setlocal\r\n"
        'for %%I in ("%~dp0..") do set "ZC_PREFIX=%%~fI"\r\n'
        'if not defined ZC_HOME set "ZC_HOME=%ZC_PREFIX%"\r\n'
        'if exist "%ZC_PREFIX%\\zclang\\driver.py" (\r\n'
        '    set "PYTHONPATH=%ZC_PREFIX%;%PYTHONPATH%"\r\n'
        '    python -B -c "import sys; from zclang.driver import main; raise SystemExit(main(sys.argv[1:], prog=\'zc\'))" %*\r\n'
        "    exit /b %ERRORLEVEL%\r\n"
        ")\r\n"
        'python -B "%ZC_PREFIX%\\lib\\zc.pyz" %*\r\n'
        "exit /b %ERRORLEVEL%\r\n"
    )
    bin_zc_cmd.write_text(cmd_text, encoding="utf-8")


def install_prefix(
    repo_root: Path,
    prefix: Path,
    *,
    bin_dir: Optional[Path] = None,
) -> Path:
    """Install self-contained ZC prefix (`zclang/`, `lib/zc.pyz`, `stdlib/`, `csrc/`, `bin/zc`)."""
    resolved_prefix = prefix.expanduser().resolve()
    resolved_prefix.mkdir(parents=True, exist_ok=True)

    py_count = _copy_zclang_sources(repo_root / "zclang", resolved_prefix / "zclang")
    _copy_farkas_helper(repo_root, resolved_prefix)
    std_count = _copy_stdlib(repo_root / "stdlib", resolved_prefix / "stdlib")
    csrc_count = _copy_csrc_runtime(repo_root / "csrc", resolved_prefix / "csrc")
    has_vscode = _copy_vscode_ext(
        repo_root / "editors" / "vscode-zc",
        resolved_prefix / "editors" / "vscode-zc",
    )

    pyz_path = build_zipapp(repo_root, resolved_prefix / "lib" / "zc.pyz")

    prefix_bin = resolved_prefix / "bin"
    prefix_bin.mkdir(parents=True, exist_ok=True)
    posix_launcher = prefix_bin / "zc"
    win_launcher = prefix_bin / "zc.cmd"
    _write_posix_launcher(posix_launcher, resolved_prefix)
    _write_windows_launcher(win_launcher)

    if bin_dir is not None:
        resolved_bin = bin_dir.expanduser().resolve()
        resolved_bin.mkdir(parents=True, exist_ok=True)
        if os.name == "nt":
            link_target = resolved_bin / "zc.cmd"
            if link_target.resolve() != win_launcher.resolve():
                shutil.copy2(win_launcher, link_target)
        else:
            link_target = resolved_bin / "zc"
            if link_target.resolve() != posix_launcher.resolve():
                if link_target.is_symlink() or link_target.exists():
                    link_target.unlink()
                link_target.symlink_to(posix_launcher)

    print(
        f"Installed ZC to {resolved_prefix} "
        f"({py_count} compiler modules, {std_count} stdlib modules, {csrc_count} runtime C/H files, "
        f"zipapp={pyz_path.name}, vscode={'yes' if has_vscode else 'no'})"
    )
    print(f"Launcher: {win_launcher if os.name == 'nt' else posix_launcher}")
    if bin_dir is not None:
        print(f"Bin link: {bin_dir.expanduser().resolve() / ('zc.cmd' if os.name == 'nt' else 'zc')}")
    return resolved_prefix


def main(argv: Optional[Sequence[str]] = None) -> int:
    default_root = Path(__file__).resolve().parent.parent
    parser = argparse.ArgumentParser(
        prog="package_zc.py",
        description="Build portable ZC zipapp (`zc.pyz`) and/or standalone install prefix.",
    )
    parser.add_argument(
        "--out",
        default=None,
        help="Write a self-contained runnable zipapp (e.g. /tmp/zc.pyz)",
    )
    parser.add_argument(
        "--prefix",
        default=None,
        help="Install standalone ZC layout (`zclang/`, `lib/zc.pyz`, `stdlib/`, `csrc/`, `bin/zc`) into this directory",
    )
    parser.add_argument(
        "--bin-dir",
        default=None,
        help="Optional directory in PATH to symlink `zc` into (used with `--prefix`)",
    )
    parser.add_argument(
        "--repo-root",
        default=str(default_root),
        help="Path to the ZC repository root (default: auto-detected)",
    )
    ns = parser.parse_args(list(argv) if argv is not None else None)

    if ns.out is None and ns.prefix is None:
        parser.error("at least one of `--out <path>` or `--prefix <dir>` is required")

    repo_root = Path(ns.repo_root).expanduser().resolve()
    if ns.out is not None:
        out_pyz = build_zipapp(repo_root, Path(ns.out))
        print(f"Built portable zipapp: {out_pyz}")
    if ns.prefix is not None:
        install_prefix(
            repo_root,
            Path(ns.prefix),
            bin_dir=Path(ns.bin_dir) if ns.bin_dir else None,
        )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
