#!/usr/bin/env python3
"""Exact Verification Harness for ZC 5.0 Proof-Carrying Automatic Parallelization.

Verifies all 4 layers end-to-end:
  1. Pure Lean 4.36.0 Core proofs (`lean4/ZcvidParForCert.lean`):
     exit 0, 0 warnings, 0 sorry/sorryAx, axioms strictly in {propext, Classical.choice, Quot.sound}.
  2. Static 0-malloc / 0-stdlib / 0-float audit on:
     `csrc/zcvid_par_for.h`, `csrc/test_par_for.c`, and `python/test_par_for.py`.
  3. C11 multi-core tests & real Apple M1 speedup benchmark (`csrc/test_par_for.c`)
     under BOTH strict ISO C11 `-O3 -Wpedantic -pthread` AND
     UBSan+ASan (`-fsanitize=undefined,address -fno-sanitize-recover=all -pthread`).
  4. Exact Python `int` / `fractions.Fraction` verification of all 5 Lean theorems
     plus exact Farkas Diophantine completeness cross-check.

Constraints strictly enforced:
  - Python 3 standard library ONLY (ZERO numpy, ZERO floating-point literals or casts).
  - Exact arbitrary-precision `int` and `fractions.Fraction` arithmetic.
"""

from __future__ import annotations

import ast
from fractions import Fraction
from functools import reduce
import math
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile


ROOT = Path(__file__).resolve().parent.parent
LEAN_FILE = ROOT / "lean4" / "ZcvidParForCert.lean"
C_HEADER = ROOT / "csrc" / "zcvid_par_for.h"
C_TEST = ROOT / "csrc" / "test_par_for.c"
PY_SELF = ROOT / "python" / "test_par_for.py"

ALLOWED_AXIOMS = frozenset({"propext", "Classical.choice", "Quot.sound"})

EXPECTED_LEAN_THEOREMS = (
    "ZcvidParForCert.affine_injective_no_waw",
    "ZcvidParForCert.affine_multi_lane_no_waw",
    "ZcvidParForCert.farkas_gcd_no_collision",
    "ZcvidParForCert.farkas_interval_disjoint_no_collision",
    "ZcvidParForCert.red_black_even_odd_independent",
    "ZcvidParForCert.red_black_2d_independent",
    "ZcvidParForCert.monoid_foldl_shift",
    "ZcvidParForCert.monoid_tree_reduce_eq_seq",
    "ZcvidParForCert.monoid_chunks_reduce_eq_seq",
    "ZcvidParForCert.int_add_tree_reduce_eq_seq",
    "ZcvidParForCert.int_mul_tree_reduce_eq_seq",
    "ZcvidParForCert.int_min_opt_tree_reduce_eq_seq",
    "ZcvidParForCert.int_max_opt_tree_reduce_eq_seq",
    "ZcvidParForCert.int_min_bounded_tree_reduce_eq_seq",
    "ZcvidParForCert.int_max_bounded_tree_reduce_eq_seq",
    "ZcvidParForCert.nat_xor_tree_reduce_eq_seq",
    "ZcvidParForCert.u64_add_tree_reduce_eq_seq",
    "ZcvidParForCert.u64_mul_tree_reduce_eq_seq",
    "ZcvidParForCert.u64_xor_tree_reduce_eq_seq",
    "ZcvidParForCert.chunkLo_overflow_safe_eq",
    "ZcvidParForCert.chunk_partition_covers_range",
    "ZcvidParForCert.chunk_partition_disjoint",
    "ZcvidParForCert.chunk_partition_unique_owner",
)


# ============================================================================
# Step 1: Lean 4.36.0 Core Verification & Axiom Audit
# ============================================================================

def find_lean_binary() -> Path:
    candidates = [
        Path.home() / ".elan" / "toolchains" / "leanprover--lean4---v4.36.0" / "bin" / "lean",
        Path.home() / ".elan" / "toolchains" / "leanprover--lean4---v4.36.0" / "bin" / "lean.exe",
    ]
    for c in candidates:
        if c.is_file():
            return c
    which_lean = shutil.which("lean")
    if which_lean is not None:
        return Path(which_lean)
    raise RuntimeError("Lean 4.36.0 binary not found")


def verify_lean_proofs() -> dict[str, tuple[str, ...]]:
    lean_bin = find_lean_binary()
    proc = subprocess.run(
        [str(lean_bin), str(LEAN_FILE)],
        cwd=str(ROOT),
        capture_output=True,
        text=True,
        check=False,
    )
    combined = proc.stdout + proc.stderr
    if proc.returncode != 0:
        raise AssertionError(f"Lean failed (exit {proc.returncode}):\n{combined}")
    if "warning:" in combined:
        raise AssertionError(f"Lean emitted warnings:\n{combined}")
    if "sorry" in combined or "Lean.ofReduceBool" in combined:
        raise AssertionError(f"Lean output contains forbidden sorry/native_decide:\n{combined}")

    # Also statically inspect the Lean source for sorry / axiom / native_decide
    src = LEAN_FILE.read_text(encoding="utf-8")
    code_only = re.sub(r"/-.*?-/", "", src, flags=re.DOTALL)
    code_only = re.sub(r"--[^\n]*", "", code_only)
    for bad in ("sorry", "native_decide", "axiom "):
        if re.search(rf"\b{bad.strip()}\b", code_only):
            raise AssertionError(f"Forbidden keyword '{bad.strip()}' found in {LEAN_FILE}")

    axiom_re = re.compile(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$")
    no_axiom_re = re.compile(r"^'([^']+)' does not depend on any axioms$")
    parsed: dict[str, tuple[str, ...]] = {}

    for line in combined.splitlines():
        s = line.strip()
        m1 = axiom_re.match(s)
        if m1:
            thm = m1.group(1)
            raw = m1.group(2).strip()
            axioms = tuple(a.strip() for a in raw.split(",") if a.strip())
            for ax in axioms:
                if ax not in ALLOWED_AXIOMS:
                    raise AssertionError(f"Disallowed axiom '{ax}' in theorem '{thm}'")
            parsed[thm] = axioms
            continue
        m2 = no_axiom_re.match(s)
        if m2:
            parsed[m2.group(1)] = ()

    missing = [t for t in EXPECTED_LEAN_THEOREMS if t not in parsed]
    if missing:
        raise AssertionError(f"Missing expected Lean axiom audits: {missing}")

    print(f"[PASS] Lean 4.36.0 Core: {len(parsed)} theorems verified, 0 warnings, 0 sorryAx")
    return parsed


# ============================================================================
# Step 2: Static 0-malloc / 0-stdlib / 0-float Audit
# ============================================================================

def strip_c_comments_and_strings(src: str) -> str:
    # Remove /* ... */, // ..., and "..." / '...' literals so we inspect actual C code tokens
    pattern = re.compile(
        r'/\*.*?\*/|//[^\n]*|"(?:\\.|[^"\\])*"|\'(?:\\.|[^\'\\])*\'',
        flags=re.DOTALL,
    )
    return pattern.sub(" ", src)


def audit_c_file(path: Path) -> None:
    raw = path.read_text(encoding="utf-8")
    if re.search(r"#\s*include\s*[<\"']stdlib\.h[>\"']", raw):
        raise AssertionError(f"Forbidden <stdlib.h> include in {path}")

    code = strip_c_comments_and_strings(raw)
    forbidden_tokens = (
        "malloc", "calloc", "realloc", "free", "aligned_alloc",
        "float", "double", "_Float32", "_Float64", "long double",
    )
    for tok in forbidden_tokens:
        if re.search(rf"\b{re.escape(tok)}\b", code):
            raise AssertionError(f"Forbidden C token '{tok}' in {path}")

    # Check no floating-point numeric literals like 1.5 or 1e-3 in C code
    if re.search(r"(?<![A-Za-z0-9_])\d+\.\d+", code):
        raise AssertionError(f"Forbidden fractional numeric literal in {path}")
    if re.search(r"(?<![A-Za-z0-9_])\d+[eE][+-]?\d+", code):
        raise AssertionError(f"Forbidden exponent numeric literal in {path}")


def audit_python_file(path: Path) -> None:
    src = path.read_text(encoding="utf-8")
    tree = ast.parse(src, filename=str(path))
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and type(node.value).__name__ == "float":
            raise AssertionError(f"Forbidden float literal at line {node.lineno} in {path}")
        if isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name == "numpy":
                    raise AssertionError(f"Forbidden numpy import in {path}")
        if isinstance(node, ast.ImportFrom) and node.module == "numpy":
            raise AssertionError(f"Forbidden numpy import in {path}")
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name):
            if node.func.id == "float":
                raise AssertionError(f"Forbidden float() call at line {node.lineno} in {path}")


def run_static_audits() -> None:
    audit_c_file(C_HEADER)
    audit_c_file(C_TEST)
    audit_python_file(PY_SELF)
    print("[PASS] Static 0-malloc / 0-stdlib / 0-float audit (zcvid_par_for.h, test_par_for.c, test_par_for.py)")


# ============================================================================
# Step 3: Compile & Run C11 Suite under Strict ISO C11 -O3 AND UBSan+ASan
# ============================================================================

def run_c11_builds_and_tests() -> tuple[str, str]:
    cc = shutil.which("gcc") or shutil.which("cc")
    if cc is None:
        raise RuntimeError("C11 compiler (gcc/cc) not found")

    with tempfile.TemporaryDirectory(prefix="zc_par_for_") as tmpdir:
        bin_o3 = Path(tmpdir) / "test_par_for_o3"
        bin_san = Path(tmpdir) / "test_par_for_san"

        cmd_o3 = [
            cc, "-std=c11", "-O3", "-Wall", "-Wextra", "-Werror",
            "-Wpedantic", "-UNDEBUG", str(C_TEST), "-pthread", "-o", str(bin_o3),
        ]
        comp_o3 = subprocess.run(cmd_o3, cwd=str(ROOT), capture_output=True, text=True, check=False)
        if comp_o3.returncode != 0 or comp_o3.stderr.strip():
            raise AssertionError(f"Strict C11 -O3 build failed:\n{comp_o3.stdout}{comp_o3.stderr}")

        run_o3 = subprocess.run([str(bin_o3)], cwd=str(ROOT), capture_output=True, text=True, check=False)
        if run_o3.returncode != 0:
            raise AssertionError(f"Strict C11 -O3 test failed:\n{run_o3.stdout}{run_o3.stderr}")
        if "ALL C11 PAR_FOR TESTS & BENCHMARKS PASSED." not in run_o3.stdout:
            raise AssertionError(f"Unexpected C11 -O3 output:\n{run_o3.stdout}")

        cmd_san = [
            cc, "-std=c11", "-O1", "-g", "-Wall", "-Wextra", "-Werror",
            "-Wpedantic", "-UNDEBUG",
            "-fsanitize=undefined,address", "-fno-sanitize-recover=all",
            str(C_TEST), "-pthread", "-o", str(bin_san),
        ]
        comp_san = subprocess.run(cmd_san, cwd=str(ROOT), capture_output=True, text=True, check=False)
        if comp_san.returncode != 0 or comp_san.stderr.strip():
            raise AssertionError(f"UBSan+ASan build failed:\n{comp_san.stdout}{comp_san.stderr}")

        run_san = subprocess.run([str(bin_san)], cwd=str(ROOT), capture_output=True, text=True, check=False)
        if run_san.returncode != 0:
            raise AssertionError(f"UBSan+ASan test failed:\n{run_san.stdout}{run_san.stderr}")
        if "ALL C11 PAR_FOR TESTS & BENCHMARKS PASSED." not in run_san.stdout:
            raise AssertionError(f"Unexpected UBSan+ASan output:\n{run_san.stdout}")

    print("[PASS] C11 strict ISO -O3 -Wpedantic -pthread & UBSan+ASan builds + executions (0 warnings, 0 sanitizer errors)")
    return run_o3.stdout, run_san.stdout


# ============================================================================
# Step 4: Exact Python `int` / `Fraction` Verification of All 5 Lean Theorems
# ============================================================================

def verify_thm1_affine_injective() -> None:
    for a in range(-10, 11):
        if a == 0:
            continue
        for b in (-13, 0, 7):
            seen: dict[int, int] = {}
            for i in range(-25, 26):
                val = a * i + b
                assert Fraction(val - b, a) == Fraction(i, 1)
                if val in seen:
                    raise AssertionError(f"Collision for a={a}, b={b}: i={seen[val]} vs {i}")
                seen[val] = i
    print("[PASS] Exact Python Theorem 1: affine_injective_no_waw (exact int + Fraction inverse)")


def verify_thm2_affine_multilane() -> None:
    for stride in range(2, 9):
        for off1 in range(stride):
            for off2 in range(off1 + 1, stride):
                s1 = {stride * i + off1 for i in range(-30, 31)}
                s2 = {stride * j + off2 for j in range(-30, 31)}
                assert s1.isdisjoint(s2)
                for idx in s1:
                    assert idx % stride == off1
                for idx in s2:
                    assert idx % stride == off2
    print("[PASS] Exact Python Theorem 2: affine_multi_lane_no_waw (strides 2..8 disjoint)")


def verify_thm3_red_black() -> None:
    for k1 in range(-50, 51):
        for k2 in range(-50, 51):
            assert 2 * k1 != 2 * k2 - 1
            assert 2 * k1 != 2 * k2 + 1
            assert (2 * k1 + 1) != 2 * k2
            assert (2 * k1 + 1) != 2 * k2 + 2

    # 2D parity independence
    for r1 in range(-8, 9):
        for c1 in range(-8, 9):
            for r2 in range(-8, 9):
                for c2 in range(-8, 9):
                    if (r1 + c1) % 2 == (r2 + c2) % 2:
                        assert (r1, c1) not in (
                            (r2 - 1, c2), (r2 + 1, c2), (r2, c2 - 1), (r2, c2 + 1)
                        )

    # Exact Fraction 1D red-black Jacobi/Gauss-Seidel invariant check
    n = 32
    grid = [Fraction(i * i - 10 * i, 3) for i in range(n)]
    grid_seq = list(grid)
    for _ in range(10):
        # Phase 0: even interior indices (reads only odd neighbors)
        evens = [i for i in range(1, n - 1) if i % 2 == 0]
        snap_odd = {i: grid[i] for i in range(n) if i % 2 == 1}
        for i in evens:
            assert (i - 1) in snap_odd and (i + 1) in snap_odd
            grid[i] = (snap_odd[i - 1] + 2 * grid[i] + snap_odd[i + 1]) / 4
        # Phase 1: odd interior indices (reads only even neighbors)
        odds = [i for i in range(1, n - 1) if i % 2 == 1]
        snap_even = {i: grid[i] for i in range(n) if i % 2 == 0}
        for i in odds:
            assert (i - 1) in snap_even and (i + 1) in snap_even
            grid[i] = (snap_even[i - 1] + 2 * grid[i] + snap_even[i + 1]) / 4

        # Direct in-place order (independent of iteration order within each color)
        for i in reversed(evens):
            grid_seq[i] = (grid_seq[i - 1] + 2 * grid_seq[i] + grid_seq[i + 1]) / 4
        for i in reversed(odds):
            grid_seq[i] = (grid_seq[i - 1] + 2 * grid_seq[i] + grid_seq[i + 1]) / 4

    assert grid == grid_seq
    print("[PASS] Exact Python Theorem 3: red_black_even_odd_independent + 2D + exact Fraction 2-phase")


def verify_thm4_monoid_tree_reduce() -> None:
    # Deterministic sequence via exact integer LCG
    state = 123456789
    xs_int: list[int] = []
    xs_nat: list[int] = []
    xs_u64: list[int] = []
    xs_frac: list[Fraction] = []
    mask64 = (1 << 64) - 1
    for idx in range(257):
        state = (state * 6364136223846793005 + 1442695040888963407) & mask64
        signed_small = (state % 2001) - 1000
        xs_int.append(signed_small)
        xs_nat.append(state & 0xFFFF)
        xs_u64.append(state | 1)
        xs_frac.append(Fraction(signed_small, (idx % 7) + 1))

    monoids = [
        ("Int ADD", xs_int, 0, lambda a, b: a + b),
        ("Int MUL", xs_int[:40], 1, lambda a, b: a * b),
        ("Int MIN", xs_int, 10**18, lambda a, b: a if a < b else b),
        ("Int MAX", xs_int, -(10**18), lambda a, b: a if a > b else b),
        ("Nat XOR", xs_nat, 0, lambda a, b: a ^ b),
        ("U64 ADD", xs_u64, 0, lambda a, b: (a + b) & mask64),
        ("U64 MUL", xs_u64, 1, lambda a, b: (a * b) & mask64),
        ("U64 XOR", xs_u64, 0, lambda a, b: a ^ b),
        ("U64 MIN", xs_u64, mask64, lambda a, b: a if a < b else b),
        ("U64 MAX", xs_u64, 0, lambda a, b: a if a > b else b),
        ("Frac ADD", xs_frac, Fraction(0, 1), lambda a, b: a + b),
        ("Frac MUL", xs_frac[:30], Fraction(1, 1), lambda a, b: a * b),
    ]

    for name, data, ident, op in monoids:
        seq_res = reduce(op, data, ident)
        n = len(data)
        for p in range(1, 17):
            chunks = [data[(k * n) // p : ((k + 1) * n) // p] for k in range(p)]
            partials = [reduce(op, ch, ident) for ch in chunks]
            # Sequential combine of chunks
            par_seq_comb = reduce(op, partials, ident)
            assert par_seq_comb == seq_res, f"Mismatch on {name}, P={p}"
            # Binary tree combine of chunks
            level = list(partials)
            while len(level) > 1:
                nxt = []
                for i in range(0, len(level), 2):
                    if i + 1 < len(level):
                        nxt.append(op(level[i], level[i + 1]))
                    else:
                        nxt.append(level[i])
                level = nxt
            par_tree_comb = level[0] if level else ident
            assert par_tree_comb == seq_res, f"Tree mismatch on {name}, P={p}"

    print("[PASS] Exact Python Theorem 4: monoid_tree_reduce_eq_seq (12 monoids x P=1..16)")


def verify_thm5_chunk_partition() -> None:
    for n in range(0, 101):
        for p in range(1, 17):
            lo = lambda k, n=n, p=p: (k * n) // p
            hi = lambda k, n=n, p=p: ((k + 1) * n) // p
            assert lo(0) == 0
            assert hi(p - 1) == n
            covered: list[int] = []
            for k in range(p):
                lk = lo(k)
                hk = hi(k)
                assert 0 <= lk <= hk <= n
                assert hk == lo(k + 1)
                # Overflow-safe quotient-remainder formula exact identity
                q, r = divmod(n, p)
                assert k * q + (k * r) // p == lk
                # Exact Fraction balance: |chunk_len - n/p| < 1
                diff = abs(Fraction(hk - lk, 1) - Fraction(n, p))
                assert diff < Fraction(1, 1)
                covered.extend(range(lk, hk))
            assert covered == list(range(n))

    # Huge n overflow-safe check
    huge_n = 10**15 + 7
    for p in range(1, 17):
        q, r = divmod(huge_n, p)
        total = 0
        for k in range(p):
            lk = k * q + (k * r) // p
            hk = (k + 1) * q + ((k + 1) * r) // p
            assert lk == (k * huge_n) // p
            assert hk == ((k + 1) * huge_n) // p
            assert abs(Fraction(hk - lk, 1) - Fraction(huge_n, p)) < Fraction(1, 1)
            total += hk - lk
        assert total == huge_n

    print("[PASS] Exact Python Theorem 5: chunk_partition_covers_range + overflow-safe + exact Fraction balance")


def py_farkas_has_conflict(a1: int, b1: int, a2: int, b2: int, lo: int, hi: int) -> tuple[bool, tuple[int, int, int] | None]:
    """Exact Python mirror of `zc_farkas_check_pair` in `csrc/zcvid_par_for.h`."""
    span = hi - lo
    if span <= 1:
        return False, None
    f1 = (a1 * lo + b1, a1 * (hi - 1) + b1)
    f2 = (a2 * lo + b2, a2 * (hi - 1) + b2)
    if max(f1) < min(f2) or max(f2) < min(f1):
        return False, None
    if a1 == 0 and a2 == 0:
        return (True, (lo, lo + 1, b1)) if b1 == b2 else (False, None)
    if a1 == 0:
        rhs = b1 - b2
        if rhs % a2 != 0:
            return False, None
        j = rhs // a2
        if lo <= j < hi:
            i = (lo + 1) if j == lo else lo
            return True, (i, j, b1)
        return False, None
    if a2 == 0:
        rhs = b2 - b1
        if rhs % a1 != 0:
            return False, None
        i = rhs // a1
        if lo <= i < hi:
            j = (lo + 1) if i == lo else lo
            return True, (i, j, b2)
        return False, None

    c = (a2 * lo + b2) - (a1 * lo + b1)
    u1, u2 = abs(a1), abs(a2)
    g = math.gcd(u1, u2)
    if c % g != 0:
        return False, None

    # Extended gcd
    old_r, r = u1, u2
    old_s, s = 1, 0
    while r != 0:
        q = old_r // r
        old_r, r = r, old_r - q * r
        old_s, s = s, old_s - q * s
    x = old_s
    a1p, a2p, cp = a1 // g, a2 // g, c // g
    s1 = 1 if a1 > 0 else -1
    m = abs(a2p)
    i0 = ((s1 * x) % m) * (cp % m) % m
    j0 = (a1p * i0 - cp) // a2p
    step_i = m
    step_j = a1p if a2p > 0 else -a1p

    def ceil_div(num: int, den: int) -> int:
        return -((-num) // den)

    t_lo = ceil_div(-i0, step_i)
    t_hi = ((span - 1) - i0) // step_i
    if step_j > 0:
        t_lo2 = ceil_div(-j0, step_j)
        t_hi2 = ((span - 1) - j0) // step_j
    else:
        d = -step_j
        t_lo2 = ceil_div(j0 - (span - 1), d)
        t_hi2 = j0 // d
    t_lo = max(t_lo, t_lo2)
    t_hi = min(t_hi, t_hi2)
    if t_lo > t_hi:
        return False, None

    ip = i0 + step_i * t_lo
    jp = j0 + step_j * t_lo
    if ip == jp:
        if step_i == step_j or t_lo == t_hi:
            return False, None
        ip = i0 + step_i * (t_lo + 1)
        jp = j0 + step_j * (t_lo + 1)
    ia, ib = lo + ip, lo + jp
    return True, (ia, ib, a1 * ia + b1)


def verify_farkas_completeness_oracle() -> None:
    checked = 0
    lo, hi = -3, 9
    for a1 in (-3, -2, -1, 0, 1, 2, 3):
        for b1 in (-2, 0, 1, 5):
            for a2 in (-3, -2, -1, 0, 1, 2, 3):
                for b2 in (-2, 0, 1, 4):
                    got, witness = py_farkas_has_conflict(a1, b1, a2, b2, lo, hi)
                    brute = any(
                        a1 * i + b1 == a2 * j + b2
                        for i in range(lo, hi)
                        for j in range(lo, hi)
                        if i != j
                    )
                    assert got == brute, (
                        f"Farkas mismatch for ({a1},{b1}) vs ({a2},{b2}): got={got}, brute={brute}"
                    )
                    if got:
                        assert witness is not None
                        ia, ib, idx = witness
                        assert lo <= ia < hi and lo <= ib < hi and ia != ib
                        assert a1 * ia + b1 == idx and a2 * ib + b2 == idx
                    checked += 1
    print(f"[PASS] Exact Python Farkas Diophantine Completeness Oracle ({checked} exhaustive affine pairs)")


def main() -> int:
    print("=== ZC 5.0 Proof-Carrying Automatic Parallelization Verification ===\n")
    axioms = verify_lean_proofs()
    run_static_audits()
    o3_out, _san_out = run_c11_builds_and_tests()
    verify_thm1_affine_injective()
    verify_thm2_affine_multilane()
    verify_thm3_red_black()
    verify_thm4_monoid_tree_reduce()
    verify_thm5_chunk_partition()
    verify_farkas_completeness_oracle()

    print("\n--- Lean 4.36.0 Axiom Summary ---")
    for thm in EXPECTED_LEAN_THEOREMS:
        ax_list = ", ".join(axioms[thm]) if axioms[thm] else "NONE"
        print(f"  {thm}: [{ax_list}]")

    print("\n--- C11 Strict ISO -O3 Test & Real Apple M1 Benchmark Output ---")
    for line in o3_out.strip().splitlines():
        print(f"  {line}")

    print("\nALL ZC 5.0 PAR_FOR VERIFICATION LAYERS PASSED.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
