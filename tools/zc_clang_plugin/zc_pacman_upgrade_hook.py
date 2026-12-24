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
import json
import os
import subprocess
import sys
import time
from pathlib import Path

_SCRIPT_DIR = Path(__file__).resolve().parent
_DEFAULT_WRAPPER = _SCRIPT_DIR / "zc-clang-cc"


def run_upgrade_hook(
    packages: list[str],
    manifest_path: Path | None,
    report_path: Path,
    wrapper_bin: Path,
    out_dir: Path,
) -> dict[str, object]:
    t0 = time.monotonic()
    targets: list[dict[str, object]] = []
    if manifest_path is not None and manifest_path.is_file():
        data = json.loads(manifest_path.read_text(encoding="utf-8"))
        if isinstance(data, dict):
            raw_targets = data.get("targets", [])
            if isinstance(raw_targets, list):
                targets = [t for t in raw_targets if isinstance(t, dict)]

    out_dir.mkdir(parents=True, exist_ok=True)
    cc_log = out_dir / "zc_clang_cc.jsonl"
    cc_log.unlink(missing_ok=True)

    results: list[dict[str, object]] = []
    env = os.environ.copy()
    env["ZC_CLANG_CC_LOG"] = str(cc_log)

    for idx, tgt in enumerate(targets):
        src = str(tgt.get("source", ""))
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

    report: dict[str, object] = {
        "packages_upgraded": packages,
        "manifest": str(manifest_path) if manifest_path else None,
        "targets_processed": len(results),
        "rewritten_zc": sum(1 for e in cc_events if e.get("status") == "rewritten_zc"),
        "analyzed_native": sum(1 for e in cc_events if e.get("status") == "analyzed_native"),
        "fallback_extern_c": sum(1 for e in cc_events if e.get("status") == "fallback_extern_c"),
        "results": results,
        "cc_events": cc_events,
        "elapsed_ms": round((time.monotonic() - t0) * 1000.0, 2),
    }
    report_path.parent.mkdir(parents=True, exist_ok=True)
    report_path.write_text(json.dumps(report, indent=2, sort_keys=True), encoding="utf-8")
    return report


def main() -> int:
    ap = argparse.ArgumentParser(description="ZC Sovereign Pacman ALPM PostTransaction hook runner.")
    ap.add_argument("--manifest", default="/etc/zc-sovereign/targets.json")
    ap.add_argument("--report", default="/var/log/zc-sovereign-upgrade.json")
    ap.add_argument("--wrapper", default=str(_DEFAULT_WRAPPER))
    ap.add_argument("--out-dir", default="/tmp/zc_pacman_upgrade")
    args = ap.parse_args()

    pkgs = [ln.strip() for ln in sys.stdin.read().splitlines() if ln.strip()]
    try:
        rep = run_upgrade_hook(
            packages=pkgs,
            manifest_path=Path(args.manifest),
            report_path=Path(args.report),
            wrapper_bin=Path(args.wrapper),
            out_dir=Path(args.out_dir),
        )
        print(json.dumps({
            "hook": "ok",
            "packages": len(pkgs),
            "targets": rep["targets_processed"],
            "rewritten_zc": rep["rewritten_zc"],
            "fallback_extern_c": rep["fallback_extern_c"],
        }))
    except Exception as exc:
        # Never block a pacman transaction!
        print(json.dumps({"hook": "degraded_noop", "error": str(exc)}), file=sys.stderr)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
