#!/usr/bin/env python3
"""Tests for the strict Lean 4 lexical lock in scripts/zc_ci_verify.py."""
from __future__ import annotations

import pathlib
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))

import zc_ci_verify  # noqa: E402


def test_allows_forbidden_words_in_comments_and_strings() -> None:
    sample = """
-- We never use native_decide or sorry here.
/- Nested /- bv_decide -/ admit trustEvalAsAxioms -/
def note : String := "no nativeEqTrue or sorryAx allowed"
theorem ok : 1 = 1 := rfl
"""
    assert zc_ci_verify.check_lean_forbidden_tokens(sample) is None


def test_rejects_every_executable_bypass_token() -> None:
    for tok in (
        "sorry",
        "sorryAx",
        "native_decide",
        "bv_decide",
        "nativeEqTrue",
        "trustEvalAsAxioms",
        "admit",
    ):
        sample = f"theorem bad : 1 = 1 := by {tok}\n"
        got = zc_ci_verify.check_lean_forbidden_tokens(sample)
        assert got == tok, f"expected {tok!r}, got {got!r}"


def test_all_repo_lean_files_pass_lexical_lock() -> None:
    lean_files = sorted((ROOT / "lean4").glob("*.lean"))
    assert lean_files, "expected Lean files in lean4/"
    for lf in lean_files:
        bad = zc_ci_verify.check_lean_forbidden_tokens(lf.read_text(encoding="utf-8"))
        assert bad is None, f"{lf.name} contains forbidden executable token `{bad}`"


def test_lean_env_comment_strip_keeps_strings() -> None:
    a = '-- doc comment\ndef s := "alpha"\n/- nested /- c -/ -/\ntheorem t : 1 = 1 := rfl\n'
    b = '-- changed comment\ndef s := "alpha"\ntheorem t : 1 = 1 := rfl\n'
    c = 'def s := "beta"\ntheorem t : 1 = 1 := rfl\n'
    norm = lambda s: "\n".join(ln.rstrip() for ln in zc_ci_verify.strip_lean_comments_keep_strings(s).splitlines() if ln.strip())
    sa, sb, sc = norm(a), norm(b), norm(c)
    assert sa == sb, f"comment-only change should match:\n{sa!r}\nvs\n{sb!r}"
    assert sa != sc, "string literal change must NOT be stripped"


if __name__ == "__main__":
    for fn in (
        test_allows_forbidden_words_in_comments_and_strings,
        test_rejects_every_executable_bypass_token,
        test_all_repo_lean_files_pass_lexical_lock,
        test_lean_env_comment_strip_keeps_strings,
    ):
        fn()
        print(f"PASS {fn.__name__}")
    print("ALL 4/4 PASSED")
