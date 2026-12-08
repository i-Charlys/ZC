#!/usr/bin/env python3
"""
Exact Verification Harness for the ZC 3.0 Mathematical Syscall Optimization Layer.

Zero floats (strictly arbitrary-precision int and fractions.Fraction).
Performs:
  1. Lean 4.36.0 proof verification & axiom audit on lean4/ZcvidAdaptiveSpinClock.lean
  2. Static audit (zero malloc/calloc/realloc/free/<stdlib.h> in C11; zero float in Python/C)
  3. C11 compilation & execution under BOTH strict ISO C11 -O3 -Wpedantic -Werror
     AND UBSan+ASan (-fsanitize=undefined,address -fno-sanitize-recover=all)
  4. Exact exhaustive mathematical verification of:
     - Theorem 1: 2-Competitive Ski-Rental & Zero-Syscall Burst
     - Theorem 2: Exact Integer Hardware-Clock Calibration & Rational Enclosure
     - Theorem 3: Farkas Disjoint-Slice, Strided Affine Non-Aliasing & IoVec Bound
"""

import ast
import os
import re
import subprocess
import sys
import tempfile
from fractions import Fraction
from pathlib import Path


REPO_ROOT = Path(__file__).resolve().parent.parent
LEAN_FILE = REPO_ROOT / "lean4" / "ZcvidAdaptiveSpinClock.lean"
HEADER_FILE = REPO_ROOT / "csrc" / "zcvid_syscall_math.h"
TEST_C_FILE = REPO_ROOT / "csrc" / "test_syscall_math.c"
SELF_PY_FILE = Path(__file__).resolve()

LEAN_BIN_CANDIDATES = [
    Path("/home/kylian/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean"),
    Path.home() / ".elan" / "toolchains" / "leanprover--lean4---v4.36.0" / "bin" / "lean",
]

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def find_lean_bin() -> Path:
    for cand in LEAN_BIN_CANDIDATES:
        if cand.is_file():
            return cand
    raise FileNotFoundError(
        "Lean 4.36.0 binary not found in expected elan toolchain locations"
    )


def strip_c_comments(source: str) -> str:
    # Remove /* ... */ block comments and // ... line comments
    no_block = re.sub(r"/\*.*?\*/", " ", source, flags=re.DOTALL)
    no_line = re.sub(r"//[^\n]*", " ", no_block)
    return no_line


def step_1_verify_lean() -> None:
    print("[1/4] Verifying Lean 4.36.0 proofs (lean4/ZcvidAdaptiveSpinClock.lean)...")
    lean_bin = find_lean_bin()
    assert LEAN_FILE.is_file(), f"Missing {LEAN_FILE}"

    # Static check: no sorry / native_decide in Lean source
    lean_src = LEAN_FILE.read_text(encoding="utf-8")
    # Strip Lean /- ... -/ block comments and -- line comments
    lean_no_block = re.sub(r"/-.*?-/", " ", lean_src, flags=re.DOTALL)
    lean_clean = re.sub(r"--[^\n]*", " ", lean_no_block)
    assert not re.search(r"\bsorry\b", lean_clean), "Forbidden 'sorry' in Lean source"
    assert not re.search(
        r"\bnative_decide\b", lean_clean
    ), "Forbidden 'native_decide' in Lean source"

    proc = subprocess.run(
        [str(lean_bin), str(LEAN_FILE)],
        capture_output=True,
        text=True,
        check=False,
    )
    if proc.returncode != 0:
        print(proc.stdout)
        print(proc.stderr, file=sys.stderr)
        raise AssertionError(f"Lean exited with code {proc.returncode}")

    combined = proc.stdout + "\n" + proc.stderr
    assert "warning:" not in combined.lower(), f"Lean emitted warnings:\n{combined}"
    assert "sorryax" not in combined.lower(), f"Lean used sorryAx:\n{combined}"
    assert "error:" not in combined.lower(), f"Lean emitted errors:\n{combined}"

    axiom_lines = [
        line.strip()
        for line in proc.stdout.splitlines()
        if "depends on axioms:" in line or "does not depend on any axioms" in line
    ]
    assert len(axiom_lines) >= 10, f"Expected >= 10 #print axioms lines, got {len(axiom_lines)}"

    for line in axiom_lines:
        if "does not depend on any axioms" in line:
            continue
        m = re.search(r"depends on axioms:\s*\[([^\]]*)\]", line)
        assert m is not None, f"Unparseable axiom line: {line}"
        raw_axioms = [a.strip() for a in m.group(1).split(",") if a.strip()]
        bad = set(raw_axioms) - ALLOWED_AXIOMS
        assert not bad, f"Disallowed axioms {bad} in line: {line}"

    print(f"  PASS: Lean 4.36.0 exited 0, 0 warnings, {len(axiom_lines)} theorems audited (standard Core axioms only)")
    for line in axiom_lines:
        print(f"    {line}")


def step_2_static_audit() -> None:
    print("[2/4] Running static audit (zero-malloc C11, zero-float Python/C)...")

    forbidden_heap = re.compile(r"\b(malloc|calloc|realloc|free)\b")
    forbidden_stdlib = re.compile(r"<\s*stdlib\.h\s*>")
    forbidden_c_float = re.compile(r"\b(float|double)\b")

    for path in (HEADER_FILE, TEST_C_FILE):
        assert path.is_file(), f"Missing {path}"
        stripped = strip_c_comments(path.read_text(encoding="utf-8"))
        # Also remove string literals so printed messages don't false-trigger
        stripped_no_str = re.sub(r'"(?:\\.|[^"\\])*"', '""', stripped)

        heap_hits = forbidden_heap.findall(stripped_no_str)
        assert not heap_hits, f"Forbidden heap calls {heap_hits} in {path}"

        stdlib_hits = forbidden_stdlib.findall(stripped_no_str)
        assert not stdlib_hits, f"Forbidden <stdlib.h> include in {path}"

        float_hits = forbidden_c_float.findall(stripped_no_str)
        assert not float_hits, f"Forbidden float/double type {float_hits} in {path}"

    # Audit python/test_syscall_math.py for zero float literals & zero float() casts
    py_src = SELF_PY_FILE.read_text(encoding="utf-8")
    tree = ast.parse(py_src, filename=str(SELF_PY_FILE))
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant):
            assert type(node.value).__name__ != "float", (
                f"Forbidden float literal {node.value!r} at line {node.lineno}"
            )
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name):
            assert node.func.id != "float", (
                f"Forbidden float() cast at line {node.lineno}"
            )

    print("  PASS: 0 malloc/calloc/realloc/free/<stdlib.h> in C11; 0 float literals/casts in Python & C11")


def step_3_build_and_run_c11() -> None:
    print("[3/4] Compiling & running csrc/test_syscall_math.c (strict ISO C11 -O3 & UBSan+ASan)...")

    configs = [
        (
            "ISO-C11-O3",
            [
                "gcc",
                "-std=c11",
                "-O3",
                "-Wall",
                "-Wextra",
                "-Werror",
                "-Wpedantic",
                "-UNDEBUG",
            ],
        ),
        (
            "UBSan-ASan",
            [
                "gcc",
                "-std=c11",
                "-O1",
                "-g",
                "-Wall",
                "-Wextra",
                "-Werror",
                "-Wpedantic",
                "-UNDEBUG",
                "-fsanitize=undefined,address",
                "-fno-sanitize-recover=all",
            ],
        ),
    ]

    with tempfile.TemporaryDirectory(prefix="zc_syscall_math_") as tmpdir:
        for label, flags in configs:
            out_bin = os.path.join(tmpdir, f"test_syscall_math_{label}")
            cmd = flags + [str(TEST_C_FILE), "-o", out_bin]
            comp = subprocess.run(cmd, capture_output=True, text=True, check=False)
            if comp.returncode != 0:
                print(comp.stdout)
                print(comp.stderr, file=sys.stderr)
                raise AssertionError(f"Compilation failed ({label}): {' '.join(cmd)}")
            assert comp.stderr.strip() == "", f"Non-empty compiler stderr ({label}):\n{comp.stderr}"

            run = subprocess.run([out_bin], capture_output=True, text=True, check=False)
            if run.returncode != 0:
                print(run.stdout)
                print(run.stderr, file=sys.stderr)
                raise AssertionError(f"Test binary failed ({label}) with exit code {run.returncode}")
            assert run.stderr.strip() == "", f"Non-empty runtime stderr ({label}):\n{run.stderr}"

            print(f"  --- {label} output ---")
            for line in run.stdout.splitlines():
                print(f"    {line}")

    print("  PASS: Both strict ISO C11 -O3 and UBSan+ASan compiled with 0 warnings and passed all tests")


def py_mul_u64_shr(a: int, b: int, shift: int) -> int:
    """Bit-exact Python mirror of C11 zc_mul_u64_shr_ (32-bit limbs)."""
    mask32 = 0xFFFFFFFF
    mask64 = 0xFFFFFFFFFFFFFFFF
    a0 = a & mask32
    a1 = (a >> 32) & mask32
    b0 = b & mask32
    b1 = (b >> 32) & mask32

    p0 = a0 * b0
    p1 = a0 * b1
    p2 = a1 * b0
    p3 = a1 * b1

    mid = (p0 >> 32) + (p1 & mask32) + (p2 & mask32)
    lo = ((p0 & mask32) | ((mid << 32) & mask64)) & mask64
    hi = (p3 + (p1 >> 32) + (p2 >> 32) + (mid >> 32)) & mask64

    if shift == 0:
        return lo
    return ((lo >> shift) | ((hi << (64 - shift)) & mask64)) & mask64


def step_4_exact_python_verification() -> None:
    print("[4/4] Running exact Python int/Fraction verification of Theorems 1, 2, 3...")

    # --- Theorem 1: Exhaustive 2-Competitive Ski-Rental ---
    th1_pairs = 0
    for c_wake in range(0, 101):
        for w in range(0, 251):
            online = w if w <= c_wake else (c_wake + c_wake)
            opt = min(w, c_wake)
            syscalls = 0 if w <= c_wake else 1

            assert online <= 2 * opt, f"2-comp violated at c_wake={c_wake}, w={w}"
            if opt > 0:
                assert Fraction(online, opt) <= Fraction(2, 1)
            if w <= c_wake:
                assert syscalls == 0 and online == opt
            if c_wake > 0 and w == c_wake + 1:
                assert Fraction(online, opt) == Fraction(2, 1)
            th1_pairs += 1

    # --- Theorem 2: Exact Integer Hardware-Clock Calibration & Enclosure ---
    freqs = [
        1,
        1000,
        19200000,
        23999999,
        24000000,
        25000000,
        100000000,
        1000000000,
        1000000007,
        2400000000,
        3133700000,
        10000000000,
    ]
    shifts = [0, 8, 16, 24, 32]
    sample_ticks = [
        0,
        1,
        2,
        7,
        999,
        24000,
        1000000,
        24000000,
        24000000 * 3600,             # 1 hour at 24 MHz
        24000000 * 86400 * 365 * 100 # 100 years at 24 MHz
    ]
    th2_checks = 0
    for freq in freqs:
        for s in shifts:
            pow2s = 1 << s
            mult = (1000000000 * pow2s) // freq
            prev = 0
            for ticks in sample_ticks:
                ns = (ticks * mult) // pow2s
                # Monotonicity
                assert ns >= prev
                prev = ns
                # Exact Fraction upper enclosure (never overestimates real ns)
                real_ns = Fraction(ticks * 1000000000, freq)
                assert Fraction(ns, 1) <= real_ns
                # Cleared-denominator Lean Theorem 2 upper & lower enclosures
                assert ns * freq <= ticks * 1000000000
                assert ticks * 1000000000 * pow2s < (ns + 1) * freq * pow2s + ticks * freq
                # Bit-exact check against C11 32-bit-limb helper when inputs & output fit u64
                if ticks <= 0xFFFFFFFFFFFFFFFF and mult <= 0xFFFFFFFFFFFFFFFF and ns <= 0xFFFFFFFFFFFFFFFF:
                    assert py_mul_u64_shr(ticks, mult, s) == ns
                th2_checks += 1

    # Additional extreme 64x64->128 limb checks
    extreme_u64 = [0, 1, 0xFFFFFFFF, 0x100000000, 0x7FFFFFFFFFFFFFFF, 0xFFFFFFFFFFFFFFFF]
    for a in extreme_u64:
        for b in extreme_u64:
            for s in (1, 16, 32, 63):
                exact = ((a * b) >> s) & 0xFFFFFFFFFFFFFFFF
                assert py_mul_u64_shr(a, b, s) == exact

    # --- Theorem 3: Farkas Disjoint Intervals, Strided Affine, IoVec Coalescing ---
    th3_interval_checks = 0
    for l1 in range(-6, 7):
        for r1 in range(l1, 7):
            s1 = set(range(l1, r1))
            for l2 in range(-6, 7):
                for r2 in range(l2, 7):
                    s2 = set(range(l2, r2))
                    cert_disjoint = (l1 == r1) or (l2 == r2) or (r1 <= l2) or (r2 <= l1)
                    assert cert_disjoint == s1.isdisjoint(s2)
                    th3_interval_checks += 1

    th3_affine_checks = 0
    for stride in range(1, 13):
        for off1 in range(0, stride):
            for off2 in range(0, stride):
                if off1 == off2:
                    continue
                for i in range(-15, 16):
                    for j in range(-15, 16):
                        assert (stride * i + off1) != (stride * j + off2)
                        th3_affine_checks += 1

    # Ordered K-slice iovec sum <= cap across exhaustive 3-slice chains
    cap = 12
    th3_iovec_checks = 0
    for l1 in range(0, cap + 1):
        for r1 in range(l1, cap + 1):
            for l2 in range(r1, cap + 1):
                for r2 in range(l2, cap + 1):
                    for l3 in range(r2, cap + 1):
                        for r3 in range(l3, cap + 1):
                            total = (r1 - l1) + (r2 - l2) + (r3 - l3)
                            assert total <= cap
                            th3_iovec_checks += 1

    print(
        f"  PASS: Thm1={th1_pairs} pairs, Thm2={th2_checks} clock enclosures, "
        f"Thm3={th3_interval_checks} interval + {th3_affine_checks} affine + "
        f"{th3_iovec_checks} iovec checks (exact int/Fraction, 0 floats)"
    )


def main() -> None:
    print("=== ZC 3.0 Syscall Math Full Verification Suite ===")
    step_1_verify_lean()
    step_2_static_audit()
    step_3_build_and_run_c11()
    step_4_exact_python_verification()
    print("=== ALL VERIFICATION STAGES PASSED ===")


if __name__ == "__main__":
    main()
