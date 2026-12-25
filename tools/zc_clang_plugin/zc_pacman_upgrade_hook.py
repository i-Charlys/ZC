#!/usr/bin/env python3
"""Arch / CachyOS Pacman ALPM PostTransaction hook for ZC Sovereign.

Reads upgraded/installed package names from stdin (ALPM `NeedsTargets`),
runs `zc-clang-cc` on all C units listed in the manifest (default:
`/etc/zc-sovereign/targets.json` or `--manifest`), relies on `zc-clang-cc`'s
automatic `extern "C"` fallback whenever a rewrite or plugin call breaks,
writes a structured JSON upgrade report, and ALWAYS exits 0 so `pacman`
upgrades are never blocked.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import subprocess
import sys
import time
from pathlib import Path

_SCRIPT_DIR = Path(__file__).resolve().parent
_DEFAULT_WRAPPER = _SCRIPT_DIR / "zc-clang-cc"
_DEFAULT_PLUGIN_DIR = (
    _SCRIPT_DIR
    if (_SCRIPT_DIR / "Makefile").is_file()
    else Path("/usr/local/lib/zc_clang_plugin")
)
_COMPILER_PKGS = frozenset({"clang", "llvm-libs"})
_EAC_PROTECTED_TOKENS = (
    "linux-cachyos-eac",
    "easyanticheat",
    "proton",
    "wine",
    "vkd3d",
    "dxvk",
    "steam",
)


def _is_eac_protected(package: str, path_str: str) -> bool:
    hay = f"{package} {path_str}".lower()
    return any(tok in hay for tok in _EAC_PROTECTED_TOKENS)


def _audit_binary_targets(binary_targets: list[dict[str, object]]) -> list[dict[str, object]]:
    out: list[dict[str, object]] = []
    if not binary_targets:
        return out
    zc_root = _SCRIPT_DIR.parent.parent
    if str(zc_root) not in sys.path:
        sys.path.insert(0, str(zc_root))
    try:
        from zclang.zword_harvest import sweep_elf64_provenance  # type: ignore[import-not-found]
    except Exception as exc:
        for bt in binary_targets:
            pkg = str(bt.get("package", ""))
            p_str = str(bt.get("path", ""))
            if _is_eac_protected(pkg, p_str):
                out.append({"path": p_str, "package": pkg, "status": "skipped_eac_protected"})
            else:
                out.append({"path": p_str, "status": "unavailable", "error": str(exc)})
        return out
    for bt in binary_targets:
        pkg = str(bt.get("package", ""))
        p = Path(str(bt.get("path", "")))
        if _is_eac_protected(pkg, str(p)):
            out.append({"path": str(p), "package": pkg, "status": "skipped_eac_protected"})
            continue
        if not p.is_file():
            out.append({"path": str(p), "status": "skipped_missing"})
            continue
        try:
            data = p.read_bytes()
            sw = sweep_elf64_provenance(data)
            fns = sw.get("functions", []) if isinstance(sw, dict) else []
            out.append({
                "path": str(p),
                "package": str(bt.get("package", "")),
                "status": "audited",
                "sha256": hashlib.sha256(data).hexdigest(),
                "functions_total": len(fns),
            })
        except Exception as exc:
            out.append({"path": str(p), "status": "error", "error": str(exc)})
    return out


def _rebuild_plugin_if_needed(packages: list[str], plugin_dir: Path) -> dict[str, object] | None:
    if not any(p in _COMPILER_PKGS for p in packages):
        return None
    if not (plugin_dir / "Makefile").is_file():
        return {"status": "skipped_no_makefile", "plugin_dir": str(plugin_dir)}
    try:
        r = subprocess.run(["make"], cwd=str(plugin_dir), text=True, capture_output=True, timeout=300)
        return {
            "status": "ok" if r.returncode == 0 else "failed",
            "rc": r.returncode,
            "plugin_dir": str(plugin_dir),
            "stderr_tail": (r.stderr or "")[-400:] if r.returncode != 0 else "",
        }
    except Exception as exc:
        return {"status": "failed", "plugin_dir": str(plugin_dir), "error": str(exc)}


def run_upgrade_hook(
    packages: list[str],
    manifest_path: Path | None,
    report_path: Path,
    wrapper_bin: Path,
    out_dir: Path,
    plugin_dir: Path = _DEFAULT_PLUGIN_DIR,
) -> dict[str, object]:
    t0 = time.monotonic()
    plugin_rebuild = _rebuild_plugin_if_needed(packages, plugin_dir)

    targets: list[dict[str, object]] = []
    binary_targets: list[dict[str, object]] = []
    if manifest_path is not None and manifest_path.is_file():
        data = json.loads(manifest_path.read_text(encoding="utf-8"))
        if isinstance(data, dict):
            raw_targets = data.get("targets", [])
            if isinstance(raw_targets, list):
                targets = [t for t in raw_targets if isinstance(t, dict)]
            raw_bins = data.get("binary_targets", [])
            if isinstance(raw_bins, list):
                binary_targets = [b for b in raw_bins if isinstance(b, dict)]

    out_dir.mkdir(parents=True, exist_ok=True)
    cc_log = out_dir / "zc_clang_cc.jsonl"
    cc_log.unlink(missing_ok=True)

    results: list[dict[str, object]] = []
    env = os.environ.copy()
    env["ZC_CLANG_CC_LOG"] = str(cc_log)

    for idx, tgt in enumerate(targets):
        src = str(tgt.get("source", ""))
        pkg = str(tgt.get("package", ""))
        if _is_eac_protected(pkg, src):
            results.append({"source": src, "package": pkg, "status": "skipped_eac_protected"})
            continue
        if not src or not os.path.isfile(src):
            results.append({"source": src, "status": "skipped_missing"})
            continue
        cflags = [str(f) for f in tgt.get("cflags", ["-O2"])]
        out_obj = out_dir / f"unit_{idx}.o"
        cmd = [sys.executable, str(wrapper_bin), *cflags, "-c", src, "-o", str(out_obj)]
        r = subprocess.run(cmd, env=env, text=True, capture_output=True)
        results.append({
            "source": src,
            "package": str(tgt.get("package", "")),
            "rc": r.returncode,
            "obj_exists": out_obj.is_file(),
            "status": "ok" if r.returncode == 0 else "fallback_failed",
        })

    cc_events: list[dict[str, object]] = []
    if cc_log.is_file():
        for ln in cc_log.read_text(encoding="utf-8", errors="replace").splitlines():
            if ln.strip():
                try:
                    cc_events.append(json.loads(ln))
                except json.JSONDecodeError:
                    pass

    binary_audits = _audit_binary_targets(binary_targets)

    eac_skipped = sum(1 for r in results if r.get("status") == "skipped_eac_protected") + sum(
        1 for b in binary_audits if b.get("status") == "skipped_eac_protected"
    )

    report: dict[str, object] = {
        "packages_upgraded": packages,
        "manifest": str(manifest_path) if manifest_path else None,
        "dual_boot_fallback_policy": "keep_stock_cachyos_entry",
        "eac_protected_skipped": eac_skipped,
        "plugin_rebuild": plugin_rebuild,
        "targets_processed": len(results),
        "binary_targets_audited": len(binary_audits),
        "rewritten_zc": sum(1 for e in cc_events if e.get("status") == "rewritten_zc"),
        "analyzed_native": sum(1 for e in cc_events if e.get("status") == "analyzed_native"),
        "fallback_extern_c": sum(1 for e in cc_events if e.get("status") == "fallback_extern_c"),
        "results": results,
        "binary_audits": binary_audits,
        "cc_events": cc_events,
        "elapsed_ms": round((time.monotonic() - t0) * 1000.0, 2),
    }
    canon = json.dumps(report, sort_keys=True, separators=(",", ":")).encode("utf-8")
    report["report_sha256"] = hashlib.sha256(canon).hexdigest()
    report_path.parent.mkdir(parents=True, exist_ok=True)
    report_path.write_text(json.dumps(report, indent=2, sort_keys=True), encoding="utf-8")
    return report


def main() -> int:
    ap = argparse.ArgumentParser(description="ZC Sovereign Pacman ALPM PostTransaction hook runner.")
    ap.add_argument("--manifest", default="/etc/zc-sovereign/targets.json")
    ap.add_argument("--report", default="/var/log/zc-sovereign-upgrade.json")
    ap.add_argument("--wrapper", default=str(_DEFAULT_WRAPPER))
    ap.add_argument("--out-dir", default="/tmp/zc_pacman_upgrade")
    ap.add_argument("--plugin-dir", default=str(_DEFAULT_PLUGIN_DIR))
    args = ap.parse_args()

    pkgs = [ln.strip() for ln in sys.stdin.read().splitlines() if ln.strip()]
    try:
        rep = run_upgrade_hook(
            packages=pkgs,
            manifest_path=Path(args.manifest),
            report_path=Path(args.report),
            wrapper_bin=Path(args.wrapper),
            out_dir=Path(args.out_dir),
            plugin_dir=Path(args.plugin_dir),
        )
        print(json.dumps({
            "hook": "ok",
            "packages": len(pkgs),
            "targets": rep["targets_processed"],
            "binary_targets": rep["binary_targets_audited"],
            "rewritten_zc": rep["rewritten_zc"],
            "fallback_extern_c": rep["fallback_extern_c"],
            "report_sha256": rep["report_sha256"],
        }))
    except Exception as exc:
        # Never block a pacman transaction!
        print(json.dumps({"hook": "degraded_noop", "error": str(exc)}), file=sys.stderr)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
