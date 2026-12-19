#!/usr/bin/env python3
"""Verify GitHub Actions supply-chain pinning and root lean-toolchain."""
from __future__ import annotations

import pathlib
import re

ROOT = pathlib.Path(__file__).resolve().parent.parent


def test_workflow_actions_pinned_and_least_privilege() -> None:
    wf = (ROOT / ".github" / "workflows" / "zc_ci.yml").read_text(encoding="utf-8")
    assert "permissions:\n  contents: read" in wf, "missing top-level permissions: contents: read"
    assert "persist-credentials: false" in wf, "missing persist-credentials: false on checkout"
    uses = re.findall(r"uses:\s*([^\s#]+)", wf)
    assert uses, "expected at least one uses: directive"
    for ref in uses:
        assert re.fullmatch(r"[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+@[0-9a-f]{40}", ref), (
            f"action ref is not pinned to a 40-hex commit SHA: {ref}"
        )
    assert "curl -sSf https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh" not in wf
    assert "sha256sum -c -" in wf, "missing sha256sum verification for elan-init.sh"


def test_lean_toolchain_pinned() -> None:
    tc = (ROOT / "lean-toolchain").read_text(encoding="utf-8").strip()
    assert tc == "leanprover/lean4:v4.36.0", f"unexpected lean-toolchain: {tc!r}"


if __name__ == "__main__":
    for fn in (test_workflow_actions_pinned_and_least_privilege, test_lean_toolchain_pinned):
        fn()
        print(f"PASS {fn.__name__}")
    print("ALL 2/2 PASSED")
