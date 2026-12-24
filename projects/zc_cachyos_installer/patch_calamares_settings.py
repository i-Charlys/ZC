#!/usr/bin/env python3
"""Idempotent patcher for CachyOS Calamares `settings.conf`.

Injects `shellprocess@zc_sovereign` into CachyOS's official Calamares pipeline
while preserving 100% of CachyOS's interactive UI (partitioning, KDE Plasma /
desktop selection, netinstall, users, chwd, pacstrap, bootloader).
"""

from __future__ import annotations

import argparse
import shutil
import sys
from pathlib import Path

_INSTANCE_BLOCK = """  - id: zc_sovereign
    module: shellprocess
    config: shellprocess_zc_sovereign.conf
"""

_EXEC_LINE = "    - shellprocess@zc_sovereign\n"


def patch_settings_text(text: str) -> tuple[str, bool]:
    changed = False
    lines = text.splitlines(keepends=True)

    # 1. Insert instance entry under `instances:` if absent.
    if "id: zc_sovereign" not in text:
        out: list[str] = []
        inserted = False
        for ln in lines:
            out.append(ln)
            if not inserted and ln.strip() == "instances:":
                out.append(_INSTANCE_BLOCK)
                inserted = True
                changed = True
        if not inserted:
            out.append("\ninstances:\n" + _INSTANCE_BLOCK)
            changed = True
        lines = out

    # 2. Insert `- shellprocess@zc_sovereign` right before cleanup_calamares or umount.
    joined = "".join(lines)
    if "shellprocess@zc_sovereign" not in joined:
        out2: list[str] = []
        inserted = False
        for ln in lines:
            s = ln.strip()
            if not inserted and s in ("- shellprocess@cleanup_calamares", "- umount"):
                out2.append(_EXEC_LINE)
                inserted = True
                changed = True
            out2.append(ln)
        if not inserted:
            raise RuntimeError("Could not find `- shellprocess@cleanup_calamares` or `- umount` in settings.conf")
        lines = out2

    return "".join(lines), changed


def main() -> int:
    ap = argparse.ArgumentParser(description="Patch CachyOS Calamares settings.conf with ZC Sovereign hook.")
    ap.add_argument("settings_conf", type=Path, help="Path to /etc/calamares/settings.conf")
    args = ap.parse_args()

    p = args.settings_conf
    if not p.is_file():
        print(f"ERROR: {p} not found", file=sys.stderr)
        return 1

    bak = p.with_suffix(p.suffix + ".cachyos.bak")
    if not bak.exists():
        shutil.copy2(p, bak)

    orig = p.read_text(encoding="utf-8")
    patched, changed = patch_settings_text(orig)
    if changed:
        p.write_text(patched, encoding="utf-8")
        print(f"[zc-calamares] Patched {p} (backup: {bak})")
    else:
        print(f"[zc-calamares] Already patched: {p}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
