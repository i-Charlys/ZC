#!/usr/bin/env python3
"""`zc test --failed` reruns what failed, and forgets it once it passes."""

from __future__ import annotations

import pathlib
import subprocess
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parent.parent

GOOD = "fn test_a() { assert(1 == 1) }\nfn test_c() { assert(3 == 3) }\n"
BAD = "fn test_b() { assert(2 == 3) }\n"
FIXED = "fn test_b() { assert(3 == 3) }\n"


def zc(cwd: pathlib.Path, *args: str) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        [sys.executable, str(ROOT / "bin" / "zc"), *args], cwd=str(cwd), capture_output=True, text=True
    )


def check(run: subprocess.CompletedProcess[str], rc: int, *wanted: str, absent: str = "") -> None:
    text = run.stdout + run.stderr
    assert run.returncode == rc, f"rc {run.returncode}, expected {rc}:\n{text}"
    for part in wanted:
        assert part in text, f"missing {part!r}:\n{text}"
    assert not absent or absent not in text, f"unexpected {absent!r}:\n{text}"


def main() -> int:
    with tempfile.TemporaryDirectory(prefix="zc_rerun_") as tmp:
        proj = pathlib.Path(tmp)
        check(zc(proj, "init"), 0)
        tests = proj / "tests"
        tests.mkdir(exist_ok=True)
        for old in tests.glob("*.zc"):
            old.unlink()
        (tests / "good.zc").write_text(GOOD, encoding="utf-8")
        bad = tests / "bad one.zc"  # a space in the name must survive the record
        bad.write_text(BAD, encoding="utf-8")

        # Nothing recorded yet: everything runs.
        check(zc(proj, "test", "--failed"), 1, "no recorded failure", "test_a", "test_b ... FAIL")
        check(zc(proj, "test", "--failed"), 1, "running 1 test\n", "test_b ... FAIL", absent="test_a")
        # A run that does not include the failed test keeps it on record.
        check(zc(proj, "test", "--filter", "test_a"), 0, "test_a ... PASS")
        bad.write_text(FIXED, encoding="utf-8")
        check(zc(proj, "test", "--failed"), 0, "running 1 test\n", "test_b ... PASS")
        check(zc(proj, "test", "--failed"), 0, "no recorded failure", "test_a ... PASS", "test_c ... PASS")
        # Two shards cover the three tests once each.
        parts = [zc(proj, "test", "--shard", f"{i}/2").stdout for i in (1, 2)]
        for name in ("test_a", "test_b", "test_c"):
            assert sum(f"::{name} ... PASS" in p for p in parts) == 1, parts
        check(zc(proj, "test", "--shard", "3/2"), 1, "expected I/N")
    print("OK rerun of failed tests and shards")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
