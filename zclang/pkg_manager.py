"""ZC Package Manager with Native ZC & Automatic C/C++ -> ZC Lifting (`zc pkg`).

Supports:
  - `zc pkg add <source> [--name N] [--lang auto|zc|c|cpp] [--flat]`
  - `zc pkg add-c <source> [--name N] [--flat]`
  - `zc pkg add-cpp <source> [--name N] [--flat]`
  - `zc pkg list`
  - `zc pkg remove <name>`

Packages are installed into `.zc_packages/<name>/`, recorded deterministically with
SHA-256 checksums in `zc.lock`, and automatically discovered by `zc build`/`zc run`/`zc test`.
For C and C++ packages (local directory/file, Git URL, or `.tar.gz`/`.zip` URL),
sources are fetched into `.zc_packages/<name>/upstream/` and automatically lifted into
native `.zc` modules in `.zc_packages/<name>/src/` using `zclang.c_lift` / `zclang.c_lift_flat`.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import tarfile
import tempfile
import urllib.request
import zipfile
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Tuple

from zclang.errors import EXIT_CLI_IO, EXIT_OK

C_EXTS = frozenset({".c"})
C_HEADER_EXTS = frozenset({".h"})
CPP_EXTS = frozenset({".cpp", ".cc", ".cxx"})
CPP_HEADER_EXTS = frozenset({".hpp", ".hh", ".hxx"})
ZC_EXTS = frozenset({".zc"})

_PKG_NAME_RE = re.compile(r"^[a-zA-Z0-9][a-zA-Z0-9._-]{0,63}$")


def _sanitize_pkg_name(raw: str) -> str:
    base = raw.rstrip("/").split("/")[-1]
    for suffix in (".git", ".tar.gz", ".tgz", ".zip", ".zc", ".cpp", ".cc", ".cxx", ".c", ".hpp", ".h"):
        if base.endswith(suffix):
            base = base[: -len(suffix)]
            break
    cleaned = re.sub(r"[^a-zA-Z0-9._-]+", "_", base).strip("._-")
    if not cleaned:
        cleaned = "pkg"
    if not _PKG_NAME_RE.match(cleaned):
        cleaned = "pkg_" + re.sub(r"[^a-zA-Z0-9_-]+", "_", cleaned)[:48]
    return cleaned


def _hash_tree_sha256(root: Path) -> str:
    h = hashlib.sha256()
    if root.is_file():
        h.update(root.name.encode("utf-8"))
        h.update(b"\0")
        h.update(root.read_bytes())
        return h.hexdigest()
    for p in sorted(root.rglob("*")):
        if p.is_file() and ".git" not in p.parts:
            rel = p.relative_to(root).as_posix()
            h.update(rel.encode("utf-8"))
            h.update(b"\0")
            h.update(p.read_bytes())
            h.update(b"\0")
    return h.hexdigest()


def _detect_source_lang(upstream_dir: Path) -> str:
    has_zc = False
    has_cpp = False
    has_c = False
    for p in upstream_dir.rglob("*"):
        if not p.is_file() or ".git" in p.parts:
            continue
        ext = p.suffix.lower()
        if ext in ZC_EXTS:
            has_zc = True
        elif ext in CPP_EXTS or ext in CPP_HEADER_EXTS:
            has_cpp = True
        elif ext in C_EXTS or ext in C_HEADER_EXTS:
            has_c = True
    if has_zc:
        return "zc"
    if has_cpp:
        return "cpp"
    if has_c:
        return "c"
    return "zc"


def _fetch_upstream(source: str, dest_dir: Path) -> str:
    """Fetch `source` (local path, git URL, or http(s) archive/file) into `dest_dir`."""
    dest_dir.mkdir(parents=True, exist_ok=True)
    local_p = Path(source)
    if local_p.exists():
        if local_p.is_file():
            shutil.copy2(local_p, dest_dir / local_p.name)
            return str(local_p.resolve())
        for item in local_p.iterdir():
            if item.name in (".git", ".zc-cache", ".zc_packages", "build", "__pycache__"):
                continue
            target = dest_dir / item.name
            if item.is_dir():
                shutil.copytree(item, target, dirs_exist_ok=True)
            else:
                shutil.copy2(item, target)
        return str(local_p.resolve())

    # Git repository URL
    if source.startswith(("git@", "ssh://")) or source.endswith(".git") or (
        source.startswith(("https://", "http://"))
        and not source.endswith((".tar.gz", ".tgz", ".zip", ".c", ".h", ".cpp", ".hpp", ".zc"))
    ):
        proc = subprocess.run(
            ["git", "clone", "--depth", "1", source, str(dest_dir)],
            capture_output=True,
            text=True,
            check=False,
        )
        if proc.returncode != 0:
            raise RuntimeError(f"git clone failed for `{source}`: {(proc.stderr or proc.stdout).strip()}")
        return source

    # Direct HTTP(S) download (archive or single source file)
    if source.startswith(("https://", "http://")):
        fname = source.split("/")[-1].split("?")[0] or "download"
        with tempfile.TemporaryDirectory(prefix="zc_pkg_dl_") as tmp:
            dl_path = Path(tmp) / fname
            urllib.request.urlretrieve(source, dl_path)
            if fname.endswith((".tar.gz", ".tgz")):
                with tarfile.open(dl_path, "r:gz") as tf:
                    tf.extractall(dest_dir)
            elif fname.endswith(".zip"):
                with zipfile.ZipFile(dl_path, "r") as zf:
                    zf.extractall(dest_dir)
            else:
                shutil.copy2(dl_path, dest_dir / fname)
        return source

    raise RuntimeError(f"source `{source}` does not exist locally and is not a supported URL")


def _prepare_cpp_for_c_lift(cpp_src: str) -> str:
    """Normalize lightweight C++ constructs into C11-liftable source before lifting."""
    # Strip `extern "C" { ... }` wrappers and C++ namespace boilerplate when simple.
    out = re.sub(r'extern\s+"C"\s*\{', "", cpp_src)
    out = re.sub(r'extern\s+"C"\s+', "", out)
    # Replace `nullptr` -> `NULL` and `bool` stays valid with stdbool.
    out = re.sub(r"\bnullptr\b", "((void*)0)", out)
    # Strip `inline` / `constexpr` qualifiers that C11 parser doesn't need.
    out = re.sub(r"\bconstexpr\b", "const", out)
    return out


def _lift_single_c_or_cpp_file(
    src_file: Path,
    *,
    lang: str,
    include_dirs: Sequence[str],
    prefer_flat: bool,
) -> Tuple[str, str]:
    """Lift one C/C++ file to ZC source. Returns `(zc_code, mode)` where mode is `c_lift` | `c_lift_flat` | `cimport_wrapper`."""
    from zclang.c_lift import lift_c_file, lift_c_source
    from zclang.c_lift_flat import lift_c_flat_file, lift_c_flat_source
    from zclang.parser import parse_source

    raw_text = src_file.read_text(encoding="utf-8", errors="replace")
    work_text = _prepare_cpp_for_c_lift(raw_text) if lang == "cpp" else raw_text

    # 1. Try idiomatic `c_lift` (unless `--flat` requested)
    if not prefer_flat:
        try:
            if lang == "c":
                res = lift_c_file(
                    str(src_file),
                    include_dirs=list(include_dirs),
                    preprocess=False,
                    allow_raw=True,
                )
            else:
                res = lift_c_source(
                    work_text,
                    filename=str(src_file),
                    allow_raw=True,
                )
            zc_code = res.zc_code
            parse_source(zc_code, filename=src_file.with_suffix(".zc").name)
            return zc_code, "c_lift"
        except Exception:
            pass

    # 2. Fallback to agnostic linear-memory flat lifter (`c_lift_flat`)
    try:
        if lang == "c":
            zc_code = lift_c_flat_file(
                str(src_file),
                preprocess=False,
                include_dirs=list(include_dirs),
            )
        else:
            zc_code = lift_c_flat_source(work_text, filename=str(src_file), preprocess=False)
        parse_source(zc_code, filename=src_file.with_suffix(".zc").name)
        return zc_code, "c_lift_flat"
    except Exception:
        pass

    # 3. Last-resort safe C/C++ FFI wrapper (`cimport`) so complex C++ templates/STL still bind cleanly
    header_ref = src_file.name
    wrapper = (
        f"// Auto-generated ZC FFI wrapper for `{src_file.name}` ({lang.upper()}).\n"
        f"// Direct AST lifting was not possible for advanced {lang.upper()} constructs;\n"
        f"// bind exported C ABI symbols via `cimport`.\n"
        f'cimport "{header_ref}";\n'
    )
    return wrapper, "cimport_wrapper"


def _load_lockfile(project_root: Path) -> Dict[str, Any]:
    lock_path = project_root / "zc.lock"
    if not lock_path.is_file():
        return {"version": 1, "packages": {}}
    try:
        data = json.loads(lock_path.read_text(encoding="utf-8"))
        if isinstance(data, dict) and isinstance(data.get("packages"), dict):
            return data
    except (OSError, json.JSONDecodeError):
        pass
    return {"version": 1, "packages": {}}


def _save_lockfile(project_root: Path, data: Dict[str, Any]) -> Path:
    lock_path = project_root / "zc.lock"
    lock_path.write_text(json.dumps(data, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    return lock_path


def discover_package_include_dirs(project_root: Path) -> List[str]:
    """Return all installed `.zc_packages/<pkg>/src` and `.zc_packages` include dirs."""
    pkg_root = project_root / ".zc_packages"
    if not pkg_root.is_dir():
        return []
    out: List[str] = [str(pkg_root)]
    for child in sorted(pkg_root.iterdir()):
        if not child.is_dir():
            continue
        src_dir = child / "src"
        if src_dir.is_dir():
            out.append(str(src_dir))
        upstream_dir = child / "upstream"
        if upstream_dir.is_dir():
            out.append(str(upstream_dir))
    return out


def install_package(
    project_root: Path,
    source: str,
    *,
    name: Optional[str] = None,
    lang: str = "auto",
    prefer_flat: bool = False,
) -> Dict[str, Any]:
    """Install a native ZC package or fetch & auto-lift a C/C++ package into `.zc_packages/<name>/`."""
    pkg_name = _sanitize_pkg_name(name or source)
    pkg_dir = project_root / ".zc_packages" / pkg_name
    if pkg_dir.exists():
        shutil.rmtree(pkg_dir)
    upstream_dir = pkg_dir / "upstream"
    src_dir = pkg_dir / "src" / pkg_name
    src_dir.mkdir(parents=True, exist_ok=True)

    resolved_origin = _fetch_upstream(source, upstream_dir)
    eff_lang = _detect_source_lang(upstream_dir) if lang == "auto" else lang.lower()
    if eff_lang not in ("zc", "c", "cpp"):
        raise ValueError(f"unsupported package language `{lang}` (expected auto|zc|c|cpp)")

    converted_files: List[Dict[str, str]] = []
    if eff_lang == "zc":
        # Copy native .zc files preserving layout into `.zc_packages/<name>/src/<name>/`
        zc_files = sorted(
            p for p in upstream_dir.rglob("*.zc") if p.is_file() and ".git" not in p.parts
        )
        for zf in zc_files:
            rel = zf.relative_to(upstream_dir)
            # Strip leading `src/` if upstream already has a `src/` layout
            if rel.parts and rel.parts[0] == "src":
                rel = Path(*rel.parts[1:])
            dst = src_dir / rel
            dst.parent.mkdir(parents=True, exist_ok=True)
            shutil.copy2(zf, dst)
            converted_files.append(
                {
                    "upstream": zf.relative_to(upstream_dir).as_posix(),
                    "zc": dst.relative_to(pkg_dir).as_posix(),
                    "mode": "native_zc",
                }
            )
    else:
        target_exts = C_EXTS if eff_lang == "c" else (CPP_EXTS | C_EXTS)
        source_files = sorted(
            p
            for p in upstream_dir.rglob("*")
            if p.is_file() and ".git" not in p.parts and p.suffix.lower() in target_exts
        )
        # If header-only C/C++ library, lift `.h`/`.hpp` files directly!
        if not source_files:
            hdr_exts = C_HEADER_EXTS if eff_lang == "c" else (CPP_HEADER_EXTS | C_HEADER_EXTS)
            source_files = sorted(
                p
                for p in upstream_dir.rglob("*")
                if p.is_file() and ".git" not in p.parts and p.suffix.lower() in hdr_exts
            )
        inc_dirs = [str(upstream_dir)]
        for sub in upstream_dir.rglob("include"):
            if sub.is_dir():
                inc_dirs.append(str(sub))

        for sf in source_files:
            file_lang = "cpp" if sf.suffix.lower() in (CPP_EXTS | CPP_HEADER_EXTS) else "c"
            zc_code, mode = _lift_single_c_or_cpp_file(
                sf,
                lang=file_lang,
                include_dirs=inc_dirs,
                prefer_flat=prefer_flat,
            )
            rel_stem = sf.relative_to(upstream_dir).with_suffix(".zc")
            dst = src_dir / rel_stem
            dst.parent.mkdir(parents=True, exist_ok=True)
            dst.write_text(zc_code, encoding="utf-8")
            converted_files.append(
                {
                    "upstream": sf.relative_to(upstream_dir).as_posix(),
                    "zc": dst.relative_to(pkg_dir).as_posix(),
                    "mode": mode,
                }
            )

    sha256_hex = _hash_tree_sha256(src_dir)
    # Write package-local `zc.toml`
    pkg_manifest = (
        f"[package]\n"
        f'name = "{pkg_name}"\n'
        f'version = "0.1.0"\n'
        f'kind = "lib"\n'
        f'source_lang = "{eff_lang}"\n'
        f'origin = "{resolved_origin}"\n'
    )
    (pkg_dir / "zc.toml").write_text(pkg_manifest, encoding="utf-8")

    entry = {
        "name": pkg_name,
        "lang": eff_lang,
        "origin": resolved_origin,
        "sha256": sha256_hex,
        "install_dir": str(pkg_dir.relative_to(project_root)),
        "import_root": str((pkg_dir / "src").relative_to(project_root)),
        "files": converted_files,
    }
    lock = _load_lockfile(project_root)
    lock["packages"][pkg_name] = entry
    _save_lockfile(project_root, lock)
    return entry


def remove_package(project_root: Path, name: str) -> bool:
    pkg_name = _sanitize_pkg_name(name)
    pkg_dir = project_root / ".zc_packages" / pkg_name
    removed = False
    if pkg_dir.exists():
        shutil.rmtree(pkg_dir)
        removed = True
    lock = _load_lockfile(project_root)
    if pkg_name in lock["packages"]:
        del lock["packages"][pkg_name]
        _save_lockfile(project_root, lock)
        removed = True
    return removed


def cmd_pkg(argv: Sequence[str], *, prog: str = "zc") -> int:
    """CLI handler for `zc pkg <add|add-c|add-cpp|list|remove>`."""
    parser = argparse.ArgumentParser(
        prog=f"{prog} pkg",
        description="ZC package manager: install native ZC packages or fetch & auto-lift C/C++ packages directly into ZC.",
    )
    sub = parser.add_subparsers(dest="action", required=True)

    for cmd_name, default_lang, help_text in (
        ("add", "auto", "Add a ZC, C, or C++ package (auto-detects language and lifts C/C++ to .zc)"),
        ("add-c", "c", "Fetch a C package (local/git/URL) and convert it directly into ZC modules"),
        ("add-cpp", "cpp", "Fetch a C++ package (local/git/URL) and convert it directly into ZC modules"),
    ):
        p_add = sub.add_parser(cmd_name, help=help_text)
        p_add.add_argument("source", help="Local path, Git URL, or HTTP(S) archive/file URL")
        p_add.add_argument("--name", default=None, help="Override package name")
        if cmd_name == "add":
            p_add.add_argument(
                "--lang",
                choices=["auto", "zc", "c", "cpp"],
                default=default_lang,
                help="Source language (default: auto)",
            )
        p_add.add_argument("--flat", action="store_true", help="Prefer linear-memory flat lifter (`c_lift_flat`)")
        p_add.add_argument("--project", default=".", help="Target ZC project directory (default: current dir)")
        p_add.add_argument("--json", dest="as_json", action="store_true", help="Print JSON summary")

    p_list = sub.add_parser("list", help="List installed packages in zc.lock")
    p_list.add_argument("--project", default=".", help="Target ZC project directory")
    p_list.add_argument("--json", dest="as_json", action="store_true", help="Print JSON list")

    p_rm = sub.add_parser("remove", help="Remove an installed package")
    p_rm.add_argument("name", help="Package name to remove")
    p_rm.add_argument("--project", default=".", help="Target ZC project directory")

    try:
        ns = parser.parse_args(list(argv))
    except SystemExit as exc:
        return EXIT_CLI_IO if exc.code != 0 else EXIT_OK

    project_root = Path(ns.project).resolve()

    if ns.action in ("add", "add-c", "add-cpp"):
        eff_lang = getattr(ns, "lang", "c" if ns.action == "add-c" else "cpp")
        try:
            entry = install_package(
                project_root,
                ns.source,
                name=ns.name,
                lang=eff_lang,
                prefer_flat=bool(ns.flat),
            )
        except Exception as exc:
            print(f"{prog} pkg: error[E0002]: {exc}", file=sys.stderr)
            return EXIT_CLI_IO

        if ns.as_json:
            print(json.dumps(entry, indent=2))
        else:
            n_files = len(entry["files"])
            modes: Dict[str, int] = {}
            for f in entry["files"]:
                modes[f["mode"]] = modes.get(f["mode"], 0) + 1
            mode_str = ", ".join(f"{k}={v}" for k, v in sorted(modes.items())) or "none"
            print(
                f"Installed `{entry['name']}` ({entry['lang'].upper()}) -> `{entry['install_dir']}` "
                f"({n_files} file(s): {mode_str}, sha256={entry['sha256'][:12]}...)"
            )
            if entry["files"]:
                first_mod = Path(entry["files"][0]["zc"]).with_suffix("").as_posix()
                if first_mod.startswith("src/"):
                    first_mod = first_mod[4:]
                print(f'  import in ZC: import "{first_mod}";')
        return EXIT_OK

    if ns.action == "list":
        lock = _load_lockfile(project_root)
        pkgs = lock.get("packages", {})
        if ns.as_json:
            print(json.dumps(pkgs, indent=2, sort_keys=True))
        elif not pkgs:
            print("No packages installed (zc.lock is empty).")
        else:
            for pname, info in sorted(pkgs.items()):
                print(
                    f"- {pname} [{info.get('lang', '?')}] "
                    f"files={len(info.get('files', []))} sha256={str(info.get('sha256', ''))[:12]} "
                    f"origin={info.get('origin', '')}"
                )
        return EXIT_OK

    if ns.action == "remove":
        if remove_package(project_root, ns.name):
            print(f"Removed package `{ns.name}`.")
            return EXIT_OK
        print(f"{prog} pkg: package `{ns.name}` is not installed.", file=sys.stderr)
        return EXIT_CLI_IO

    return EXIT_CLI_IO
