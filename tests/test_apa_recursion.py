#!/usr/bin/env python3
"""Wave 6 Pillar 1 Verification Suite — Certified Algebraic Recursion Lifting (APA):
  1. Strict Zero-Float AST Audit on `zclang/apa_recursion.py` (0 float literals, 0 float(), 0 `/`).
  2. Exact Python Mathematical Oracles (Classes 1a–1e + non-commutative matrix monoid + chaotic rejection).
  3. E2E `.zc` compilation & execution at `-O3` + UBSan + strict pedantic C11 (`-Wall -Wextra -Werror -Wpedantic -Wvla -Wshadow -Wstrict-prototypes`):
     - Class 1a: Unipotent `(I + N)^n -> O(1)` (`sum(10^18)`, `sum_sq(10^9)`, `sum_cubes(10^9)`, degree-3 poly, `for`-loop).
     - Class 1b: 2-adic Chebyshev (`cheb_u64(x, 10^18)` O(1)) & `F_p` Chebyshev (`cheb_fp(4, 10^18, BabyBear)` & KoalaBear O(log n + log p)).
     - Class 1c: Standard `(+, *)` (`fib(10^18)`, `fib_mod`, `tribonacci`, affine, mutual recursion) & Tropical `(min, +)` / `(max, +)` (`trop_dp(10^18)`).
     - Class 1d: DAG-stratified Carleman (`carleman_demo(10^18)` + chaotic negative control) & Projective Riccati `PGL_2` (`F_p` with `q != 0` guard, 2-adic odd-denominator, renormalized `f64`, AND negative control rejecting truncating integer `/`).
     - Class 1e: Rank-1 Two-Sided `(L, R, S)` Monoid (`twosided_u64(x0, l, r, s, 10^18)`).
  4. Structured Algebraic Certificate Inspection (`kind`, `complexity`, `witness_matrix`, `nilpotent_index`).
  5. Strict C11 Hygiene Audit (0 `if ((...))`, 0 `__int128`, 0 `0b`, 0 `malloc`).
"""

from __future__ import annotations

import ast
from fractions import Fraction
import math
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from zclang.apa_recursion import (
    MASK64,
    MOD64,
    binom_mod_2p64,
    chebyshev_2adic_eval,
    chebyshev_fp_eval,
    eval_unipotent_mod_2p64,
    lift_carleman_system,
    mat_pow_mod,
    mat_pow_trop,
    mat_vec_mod,
    mat_vec_trop,
    nilpotent_index,
    odd_inv_2p64,
    poly_add,
    poly_const,
    poly_mul,
    poly_var,
    riccati_pgl2_2adic,
    riccati_pgl2_exact_rational,
    riccati_pgl2_fp,
    twosided_apply_mat,
    twosided_apply_scalar,
    twosided_compose_mat,
    twosided_pow_mat,
    twosided_pow_scalar,
    unipotent_binomial_coeffs,
)
from zclang.aara_verifier import verify_aara_bounds
from zclang.codegen_c11 import _C11Codegen
from zclang.parser import parse_source
from zclang.qtt_regions import analyze_qtt_regions
from zclang.storage_coloring import analyze_storage_coloring
from zclang.typecheck import check_program

ZC_BIN = [sys.executable, "-B", str(REPO_ROOT / "bin" / "zc")]
IS_WIN = sys.platform == "win32"
BABYBEAR = 2013265921
KOALABEAR = 2130706433
N_HUGE = 10**18
N_BILLION = 10**9


def _find_non_elan_cc(name: str) -> str | None:
    p = shutil.which(name)
    if p and ".elan" not in p:
        return p
    return None


def _run(cmd: list[str], *, timeout: int = 120) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        cmd,
        cwd=str(REPO_ROOT),
        capture_output=True,
        text=True,
        timeout=timeout,
    )


def _compile_and_run_zc(
    src: str,
    tmp: Path,
    stem: str,
    *,
    opt: str = "O3",
    sanitize: str = "ubsan",
    cc: str = "auto",
) -> tuple[subprocess.CompletedProcess[str], Path, str]:
    if IS_WIN:
        sanitize = "none"
    zc_file = tmp / f"{stem}.zc"
    c_file = tmp / f"{stem}.c"
    exe = tmp / (f"{stem}.exe" if IS_WIN else stem)
    zc_file.write_text(src, encoding="utf-8")

    r_emit = _run(ZC_BIN + [str(zc_file), "--emit-c", str(c_file), "--strict-syntax"])
    assert r_emit.returncode == 0, f"emit-c failed for {stem}:\n{r_emit.stdout}\n{r_emit.stderr}"
    ctxt = c_file.read_text(encoding="utf-8")

    # C11 hygiene audit on emitted APA sections
    assert "__int128" not in ctxt, f"{stem} emitted forbidden __int128!"
    assert "malloc(" not in ctxt and "calloc(" not in ctxt and "realloc(" not in ctxt, f"{stem} emitted malloc!"
    assert re.search(r"\b0[bB][01]", ctxt) is None, f"{stem} emitted non-ISO-C11 binary literal!"
    # True balanced double-paren check: verify no `if ((entire_condition))` exists
    for m in re.finditer(r"\bif\s*\(", ctxt):
        pos = m.end()
        depth = 1
        start = pos
        while pos < len(ctxt) and depth > 0:
            ch = ctxt[pos]
            if ch == "(":
                depth += 1
            elif ch == ")":
                depth -= 1
            pos += 1
        cond = ctxt[start : pos - 1].strip()
        if len(cond) >= 2 and cond[0] == "(" and cond[-1] == ")":
            d2 = 0
            wraps_all = True
            for i_ch, ch in enumerate(cond):
                if ch == "(":
                    d2 += 1
                elif ch == ")":
                    d2 -= 1
                    if d2 == 0 and i_ch < len(cond) - 1:
                        wraps_all = False
                        break
            assert not wraps_all, f"{stem} emitted forbidden double-paren `if ({cond})`!"

    cmd = (
        ZC_BIN
        + [
            str(zc_file),
            "-o",
            str(exe),
            "--opt",
            opt,
            "--sanitize",
            sanitize,
            "--strict-syntax",
        ]
        + (["--cc", cc] if cc != "auto" else [])
    )
    r_cc = _run(cmd)
    assert r_cc.returncode == 0, f"compile failed for {stem}:\n{r_cc.stdout}\n{r_cc.stderr}"

    # Also compile the emitted C file directly under maximum strict pedantic C11 flags!
    if not IS_WIN:
        for cc_name in ("gcc", "clang"):
            cc_path = _find_non_elan_cc(cc_name)
            if cc_path is None:
                continue
            ped_exe = tmp / f"{stem}_{cc_name}_ped"
            r_ped = _run(
                [
                    cc_path,
                    "-std=c11",
                    "-O3",
                    "-Wall",
                    "-Wextra",
                    "-Werror",
                    "-Wpedantic",
                    "-Wvla",
                    "-Wshadow",
                    "-Wstrict-prototypes",
                    "-UNDEBUG",
                    f"-I{REPO_ROOT / 'csrc'}",
                    str(c_file),
                    "-lm",
                    "-o",
                    str(ped_exe),
                ]
            )
            assert r_ped.returncode == 0, (
                f"Strict pedantic {cc_name} failed for {stem}:\n{r_ped.stdout}\n{r_ped.stderr}"
            )

    r_run = _run([str(exe)], timeout=15)
    assert r_run.returncode == 0, f"runtime failed for {stem}: rc={r_run.returncode}\n{r_run.stdout}\n{r_run.stderr}"
    return r_run, c_file, ctxt


def _collect_apa_certs(src: str) -> dict[str, dict]:
    prog = parse_source(src, "<apa_cert_test>")
    tc = check_program(prog)
    qr = analyze_qtt_regions(prog, tc)
    sc = analyze_storage_coloring(prog, tc, qr)
    aara = verify_aara_bounds(prog, tc, qr)
    gen = _C11Codegen(prog, tc, qr, sc, aara)
    gen.generate()
    return dict(gen._apa_certs)


# ============================================================================
# Test 1: Strict Zero-Float AST Audit
# ============================================================================


def test_zero_float_ast_audit() -> None:
    apa_path = REPO_ROOT / "zclang" / "apa_recursion.py"
    tree = ast.parse(apa_path.read_text(encoding="utf-8"), filename=str(apa_path))
    violations: list[tuple[str, int]] = []
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            violations.append(("float_literal", node.lineno))
        if isinstance(node, ast.Div):
            violations.append(("ast_Div", getattr(node, "lineno", 0)))
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "float":
            violations.append(("float_call", node.lineno))
    assert not violations, f"Zero-float AST violations in apa_recursion.py: {violations}"
    print("[PASS] 1. Strict Zero-Float AST Audit on zclang/apa_recursion.py (0 float literals, 0 float(), 0 `/`)")


# ============================================================================
# Test 2: Exact Python Mathematical Oracles (All 5 Classes)
# ============================================================================


def test_exact_math_oracles() -> None:
    # 1a: odd_inv_2p64 & binom_mod_2p64
    for d in (1, 3, 5, 7, 9, 15, 255, 65537, (1 << 63) - 1, MASK64):
        inv = odd_inv_2p64(d)
        assert (d * inv) & MASK64 == 1
    for n in (0, 1, 2, 3, 4, 5, 17, 100, 10**6, N_BILLION, N_HUGE):
        for j in range(6):
            got = binom_mod_2p64(n, j)
            exp = math.comb(n, j) & MASK64
            assert got == exp, f"binom({n}, {j}) mismatch: {got} != {exp}"

    # 1b: 2-adic Chebyshev
    for x0 in (0, 1, 2, 3, 4, 5, 7, 14, 123456789, 123456788, MASK64, MASK64 - 1):
        x = x0 & MASK64
        for n in range(70):
            assert chebyshev_2adic_eval(x0, n) == x
            x = (x * x - 2) & MASK64
        assert chebyshev_2adic_eval(x0, N_HUGE) == (MASK64 if (x0 & 1) else 2)

    # 1b: F_p Chebyshev (BabyBear, KoalaBear, small primes, QR & NQR & D=0)
    for p in (7, 13, 97, 1009, BABYBEAR, KOALABEAR):
        for x0 in (0, 1, 2, 3, 4, 5, p - 2, p - 1):
            x = x0 % p
            for n in range(25):
                got = chebyshev_fp_eval(x0, n, p)
                exp = x0 if n == 0 else x
                assert got == exp, f"cheb_fp({x0}, {n}, {p}): {got} != {exp}"
                x = (x * x - 2) % p

    # 1c: Tropical (min, +) and (max, +)
    m_min = [[5, 7], [0, None]]
    v0 = [3, 0]
    a, b = 0, 3
    for n in range(2, 20):
        nxt = min(b + 5, a + 7)
        a, b = b, nxt
        got = mat_vec_trop(mat_pow_trop(m_min, n - 1, "min"), v0, "min")[0]
        assert got == b

    # 1d: Carleman DAG lifting + honest chaotic rejection
    # Solvable: c' = c + a^2 + 2b, b' = b + a, a' = 2a + 1
    updates_ok = {
        "c": poly_add(poly_add(poly_var("c"), poly_mul(poly_var("a"), poly_var("a"))), poly_mul(poly_const(2), poly_var("b"))),
        "b": poly_add(poly_var("b"), poly_var("a")),
        "a": poly_add(poly_mul(poly_const(2), poly_var("a")), poly_const(1)),
    }
    carl = lift_carleman_system(["c", "b", "a"], updates_ok)
    assert carl is not None and carl.is_strictly_nonlinear
    # Chaotic: x' = x^2 + 1 MUST be rejected
    assert lift_carleman_system(["x"], {"x": poly_add(poly_mul(poly_var("x"), poly_var("x")), poly_const(1))}) is None
    # Coupled nonlinear SCC: x' = x*y, y' = x + y MUST be rejected
    assert lift_carleman_system(["x", "y"], {"x": poly_mul(poly_var("x"), poly_var("y")), "y": poly_add(poly_var("x"), poly_var("y"))}) is None

    # 1d: Riccati PGL_2 over F_p, 2-adic, and exact Q
    for p in (97, BABYBEAR):
        x = 5 % p
        for n in range(15):
            assert riccati_pgl2_fp(5, 2, 1, 1, 3, n, p) == x
            x = ((2 * x + 1) * pow((x + 3) % p, p - 2, p)) % p
    # Pole guard `q == 0` in F_p: (x + 1) / (x - 5) at x0 = 5, n = 1 -> q1 = 0 -> None
    assert riccati_pgl2_fp(5, 1, 1, 1, 97 - 5, 1, 97) is None
    # 2-adic Riccati
    x2 = 7
    for n in range(15):
        assert riccati_pgl2_2adic(7, 3, 1, 2, 1, n) == x2
        x2 = ((3 * x2 + 1) * odd_inv_2p64((2 * x2 + 1) & MASK64)) & MASK64
    # Exact rational Riccati
    xq = Fraction(1, 2)
    for n in range(10):
        assert riccati_pgl2_exact_rational(Fraction(1, 2), Fraction(2), Fraction(1), Fraction(1), Fraction(2), n) == xq
        xq = Fraction((2 * xq + 1).numerator * (xq + 2).denominator, (2 * xq + 1).denominator * (xq + 2).numerator)

    # 1e: Non-commutative 2x2 Matrix Rank-1 Two-Sided `(L, R, S)` Monoid
    e1 = ([[1, 2], [3, 4]], [[5, 6], [7, 8]], [[2, 1], [0, 3]])
    e2 = ([[2, 1], [1, 3]], [[4, 1], [2, 5]], [[1, 4], [2, 1]])
    e3 = ([[3, 0], [2, 1]], [[1, 3], [4, 2]], [[5, 2], [1, 0]])
    assert twosided_compose_mat(twosided_compose_mat(e3, e2, BABYBEAR), e1, BABYBEAR) == twosided_compose_mat(
        e3, twosided_compose_mat(e2, e1, BABYBEAR), BABYBEAR
    )
    x_mat = [[7, 11], [13, 17]]
    cur = [row[:] for row in x_mat]
    for step in range(10):
        assert twosided_apply_mat(twosided_pow_mat(e1, step, BABYBEAR), x_mat, BABYBEAR) == cur
        cur = twosided_apply_mat(e1, cur, BABYBEAR)
    print("[PASS] 2. Exact Python Mathematical Oracles (Classes 1a–1e + non-commutative matrix monoid)")


# ============================================================================
# Test 3: E2E Class 1a — Unipotent O(1) (`sum`, `sum_sq`, `sum_cubes`, poly3)
# ============================================================================


def test_e2e_class1a_unipotent_o1(tmp: Path) -> None:
    exp_sum_1e18 = ((N_HUGE * (N_HUGE + 1)) // 2) & MASK64
    exp_sum_sq_1e9 = ((N_BILLION * (N_BILLION + 1) * (2 * N_BILLION + 1)) // 6) & MASK64
    exp_sum_cubes_1e9 = (((N_BILLION * (N_BILLION + 1)) // 2) ** 2) & MASK64
    # For loop 0..10^9 of i^3 = sum_{i=0}^{10^9 - 1} i^3
    m = N_BILLION - 1
    exp_loop_cubes = (((m * (m + 1)) // 2) ** 2) & MASK64
    # General degree-3 poly: sum_{k=1}^{n} (3k^3 - 2k^2 + 5k + 7)
    n3 = 50000  # the largest round value whose exact sum fits i64 (n = 100000 traps)
    exp_poly3_mod = sum(3 * k**3 - 2 * k**2 + 5 * k + 7 for k in range(1, 100001)) & MASK64
    exp_poly3_mod -= (exp_poly3_mod >> 63) << 64
    exp_poly3 = (
        3 * ((n3 * (n3 + 1) // 2) ** 2)
        - 2 * (n3 * (n3 + 1) * (2 * n3 + 1) // 6)
        + 5 * (n3 * (n3 + 1) // 2)
        + 7 * n3
    ) & MASK64

    src = f"""
fn make_u64(a: u64, b: u64) -> u64 {{ return a * b }}

fn sum_rec(n: u64) -> u64 {{
    if n == 0u64 {{ return 0u64 }}
    return n + sum_rec(n - 1u64)
}}

fn sum_sq(n: u64) -> u64 {{
    if n == 0u64 {{ return 0u64 }}
    return n * n + sum_sq(n - 1u64)
}}

fn sum_cubes(n: u64) -> u64 {{
    if n == 0u64 {{ return 0u64 }}
    return n * n * n + sum_cubes(n - 1u64)
}}

fn sum_poly3(n: i64) -> i64 {{
    if n <= 0 {{ return 0 }}
    return 3 * n * n * n - 2 * n * n + 5 * n + 7 + sum_poly3(n - 1)
}}

fn sum_poly3_mod(n: i64) -> i64 {{
    if n <= 0 {{ return 0 }}
    return 3 *% n *% n *% n -% 2 *% n *% n +% 5 *% n +% 7 +% sum_poly3_mod(n - 1)
}}

fn sum_cubes_loop(n: u64) -> u64 {{
    s := 0u64
    for i in 0u64..n {{
        s += i * i * i
    }}
    return s
}}

fn main() -> i64 {{
    n18 := make_u64(1000000000u64, 1000000000u64)
    n9 := make_u64(1000u64, 1000000u64)
    if sum_rec(0u64) != 0u64 {{ return 1 }}
    if sum_rec(n18) != {exp_sum_1e18}u64 {{ return 2 }}
    if sum_sq(n9) != {exp_sum_sq_1e9}u64 {{ return 3 }}
    if sum_cubes(n9) != {exp_sum_cubes_1e9}u64 {{ return 4 }}
    if u64(sum_poly3(50000)) != {exp_poly3}u64 {{ return 5 }}
    if sum_poly3_mod(100000) != {exp_poly3_mod} {{ return 8 }}
    if sum_poly3(-5) != 0 {{ return 6 }}
    if sum_cubes_loop(n9) != {exp_loop_cubes}u64 {{ return 7 }}
    return 0
}}
"""
    _, _, ctxt = _compile_and_run_zc(src, tmp, "apa_1a_unipotent")
    assert ctxt.count("[ZC APA] Class 1a unipotent_o1") >= 5
    certs = _collect_apa_certs(src)
    assert certs["sum_rec"]["kind"] == "unipotent_o1" and certs["sum_rec"]["complexity"] == "O(1)"
    assert certs["sum_cubes"]["nilpotent_index"] == 5
    assert certs["sum_cubes_loop"]["kind"] == "unipotent_o1" and certs["sum_cubes_loop"]["nilpotent_index"] == 5
    print("[PASS] 3. E2E Class 1a Unipotent O(1) (`sum(10^18)`, `sum_sq(10^9)`, `sum_cubes(10^9)`, poly3, loop)")


def test_signed_closed_forms_trap_like_the_source(tmp: Path) -> None:
    """`+ - *` on i64 trap; the closed form must not turn that into a wrapped value."""
    fib = "fn fib(n: i64) -> i64 { if n <= 1 { return n }\n return fib(n - 1) + fib(n - 2) }\n"
    poly = (
        "fn poly(n: i64) -> i64 { if n <= 0 { return 0 }\n"
        " return 3 * n * n * n - 2 * n * n + 5 * n + 7 + poly(n - 1) }\n"
    )
    loop = "fn loop(m: i64) -> i64 { n := 9223372036854775800\n for i in 0..m { n += 1 }\n n }\n"
    for name, fn, arg in (("fib", fib, 93), ("poly", poly, 100000), ("loop", loop, 8)):
        src = tmp / f"trap_{name}.zc"
        src.write_text(fn + f"fn main() -> i64 {{ {name}({arg}) }}\n", encoding="utf-8")
        res = _run(ZC_BIN + [str(src), "--run"])
        assert res.returncode != 0 and "overflow" in res.stderr, (name, res.returncode, res.stderr)
    certs = _collect_apa_certs(fib + "fn main() -> i64 { fib(9) }\n")
    assert certs["fib"]["max_n"] == 92, certs["fib"]
    # A huge constant must not shrink the range of the closed form: past that range the tree
    # recursion runs, in exponential time. `(mode, f(0), f(1), w1, w2, f(10^6))`
    w = 3074457345618258602
    for i, (mode, a0, a1, w1, w2, want) in enumerate((
        ("min", 0, 1, 10, w, 9999991),
        ("max", 0, -1, -10, -w, -9999991),
        ("min", -3, 4, -5, w, -4999991),
        ("max", 931, 2, -w, 2, 1000931),
        ("min", -3, -w, 2, w, -w + 1999998),
    )):
        src = tmp / f"trop_{i}.zc"
        src.write_text(
            f"fn f(n: i64) -> i64 {{ if n <= 0 {{ return {a0} }}\n if n == 1 {{ return {a1} }}\n"
            f" return {mode}(f(n - 1) + {w1}, f(n - 2) + {w2}) }}\n"
            f"fn main() -> i32 {{ if f(1000000) != {want} {{ return 1i32 }}\n 0i32 }}\n",
            encoding="utf-8",
        )
        res = _run(ZC_BIN + [str(src), "--run"], timeout=60)
        assert res.returncode == 0, (i, res.returncode, res.stderr)
    print("[PASS] signed closed forms stop where the source overflows (fib(93), poly3, counting loop)")


# ============================================================================
# Test 4: E2E Class 1b — 2-adic & F_p Chebyshev Collapse
# ============================================================================


def test_e2e_class1b_chebyshev(tmp: Path) -> None:
    exp_bb_4 = chebyshev_fp_eval(4, N_HUGE, BABYBEAR)
    exp_bb_3 = chebyshev_fp_eval(3, N_HUGE, BABYBEAR)
    exp_kb_5 = chebyshev_fp_eval(5, N_HUGE, KOALABEAR)
    exp_u64_5 = chebyshev_2adic_eval(3, 5)
    exp_u64_62 = chebyshev_2adic_eval(3, 62)

    src = f"""
fn make_u64(a: u64, b: u64) -> u64 {{ return a * b }}

fn cheb_u64(x: u64, n: u64) -> u64 {{
    if n == 0u64 {{ return x }}
    return cheb_u64(x * x - 2u64, n - 1u64)
}}

fn cheb_u64_loop(x0: u64, n: u64) -> u64 {{
    x := x0
    i := 0u64
    while i < n {{
        x = x * x - 2u64
        i += 1u64
    }}
    return x
}}

fn cheb_fp(x: u64, n: u64, p: u64) -> u64 {{
    if n == 0u64 {{ return x }}
    return cheb_fp((x * x + p - 2u64) % p, n - 1u64, p)
}}

fn cheb_bb_loop(x0: u64, n: u64) -> u64 {{
    x := x0
    i := 0u64
    while i < n {{
        x = (x * x + 2013265919u64) % 2013265921u64
        i += 1u64
    }}
    return x
}}

fn main() -> i64 {{
    n18 := make_u64(1000000000u64, 1000000000u64)
    if cheb_u64(4u64, n18) != 2u64 {{ return 1 }}
    if cheb_u64(3u64, n18) != 18446744073709551615u64 {{ return 2 }}
    if cheb_u64(3u64, 5u64) != {exp_u64_5}u64 {{ return 3 }}
    if cheb_u64(3u64, 62u64) != {exp_u64_62}u64 {{ return 4 }}
    if cheb_u64_loop(6u64, n18) != 2u64 {{ return 5 }}
    if cheb_u64_loop(7u64, n18) != 18446744073709551615u64 {{ return 6 }}
    if cheb_fp(4u64, n18, 2013265921u64) != {exp_bb_4}u64 {{ return 7 }}
    if cheb_fp(3u64, n18, 2013265921u64) != {exp_bb_3}u64 {{ return 8 }}
    if cheb_fp(5u64, n18, 2130706433u64) != {exp_kb_5}u64 {{ return 9 }}
    if cheb_bb_loop(4u64, n18) != {exp_bb_4}u64 {{ return 10 }}
    return 0
}}
"""
    _, _, ctxt = _compile_and_run_zc(src, tmp, "apa_1b_chebyshev")
    assert "[ZC APA] Class 1b chebyshev_2adic_o1" in ctxt
    assert "[ZC APA] Class 1b chebyshev_fp_log" in ctxt
    certs = _collect_apa_certs(src)
    assert certs["cheb_u64"]["kind"] == "chebyshev_2adic_o1" and certs["cheb_u64"]["complexity"] == "O(1)"
    assert certs["cheb_fp"]["kind"] == "chebyshev_fp_log" and certs["cheb_fp"]["complexity"] == "O(log n + log p)"
    print(f"[PASS] 4. E2E Class 1b 2-adic & F_p Chebyshev (`cheb_u64(10^18)` O(1), `cheb_fp(4, 10^18, BabyBear)={exp_bb_4}`)")


# ============================================================================
# Test 5: E2E Class 1c — Standard & Tropical Semiring Matrix Exp M^n
# ============================================================================


def test_e2e_class1c_semiring_matrix_exp(tmp: Path) -> None:
    exp_fib_1e18 = mat_vec_mod(mat_pow_mod([[1, 1], [1, 0]], N_HUGE - 1, MOD64), [1, 0], MOD64)[0]
    exp_fib_mod = mat_vec_mod(mat_pow_mod([[1, 1], [1, 0]], N_HUGE - 1, 1000000007), [1, 0], 1000000007)[0]
    exp_trib_1e18 = mat_vec_mod(mat_pow_mod([[1, 1, 1], [1, 0, 0], [0, 1, 0]], N_HUGE - 2, MOD64), [1, 0, 0], MOD64)[0]
    # Affine: f(0) = 1, f(n) = 3*f(n-1) + 2
    exp_aff_1e18 = mat_vec_mod(mat_pow_mod([[3, 2], [0, 1]], N_HUGE, MOD64), [1, 1], MOD64)[0]
    # Mutual: f(0) = 1, g(0) = 0; f(n) = f(n-1) + g(n-1), g(n) = 2*f(n-1) + g(n-1)
    exp_mut_f_1e18 = mat_vec_mod(mat_pow_mod([[1, 1], [2, 1]], N_HUGE, MOD64), [1, 0], MOD64)[0]
    # Tropical min-plus: dp(0) = 0, dp(1) = 3, dp(n) = min(dp(n-1) + 5, dp(n-2) + 7)
    # At n = 10^18 (even): (10^18 / 2) * 7 = 3500000000000000000
    exp_trop_min_1e18 = mat_vec_trop(mat_pow_trop([[5, 7], [0, None]], N_HUGE - 1, "min"), [3, 0], "min")[0]
    assert exp_trop_min_1e18 == 3500000000000000000
    # Tropical max-plus: dp(0) = 0, dp(1) = 2, dp(n) = max(dp(n-1) + 3, dp(n-2) + 5)
    # At n = 10^18: 3 * 10^18 (Wait: dp(0)=0, dp(1)=2, dp(2)=max(5,5)=5, dp(3)=8, ..., dp(n) = 3n - 1 for n>=1!)
    exp_trop_max_1e18 = mat_vec_trop(mat_pow_trop([[3, 5], [0, None]], N_HUGE - 1, "max"), [2, 0], "max")[0]
    assert exp_trop_max_1e18 == 3 * N_HUGE - 1

    src = f"""
fn make_u64(a: u64, b: u64) -> u64 {{ return a * b }}
fn make_i64(a: i64, b: i64) -> i64 {{ return a * b }}

fn fib(n: i64) -> i64 {{
    if n <= 1 {{ return n }}
    return fib(n - 1) + fib(n - 2)
}}

fn fib_wrap(n: i64) -> i64 {{
    if n <= 1 {{ return n }}
    return fib_wrap(n - 1) +% fib_wrap(n - 2)
}}

fn fib_mod(n: u64) -> u64 {{
    if n <= 1u64 {{ return n }}
    return (fib_mod(n - 1u64) + fib_mod(n - 2u64)) % 1000000007u64
}}

fn tribonacci(n: u64) -> u64 {{
    if n == 0u64 {{ return 0u64 }}
    if n == 1u64 {{ return 0u64 }}
    if n == 2u64 {{ return 1u64 }}
    return tribonacci(n - 1u64) + tribonacci(n - 2u64) + tribonacci(n - 3u64)
}}

fn affine_rec(n: u64) -> u64 {{
    if n == 0u64 {{ return 1u64 }}
    return 3u64 * affine_rec(n - 1u64) + 2u64
}}

fn coupled_tail(n: u64, f: u64, g: u64) -> u64 {{
    if n == 0u64 {{ return f }}
    return coupled_tail(n - 1u64, f + g, 2u64 * f + g)
}}

fn trop_dp(n: i64) -> i64 {{
    if n <= 0 {{ return 0 }}
    if n == 1 {{ return 3 }}
    return min(trop_dp(n - 1) + 5, trop_dp(n - 2) + 7)
}}

fn trop_max_dp(n: i64) -> i64 {{
    if n <= 0 {{ return 0 }}
    if n == 1 {{ return 2 }}
    return max(trop_max_dp(n - 1) + 3, trop_max_dp(n - 2) + 5)
}}

fn main() -> i64 {{
    n18u := make_u64(1000000000u64, 1000000000u64)
    n18i := make_i64(1000000000, 1000000000)
    if fib(80) != 23416728348467685 {{ return 1 }}
    if fib(92) != 7540113804746346429 {{ return 13 }}
    if u64(fib_wrap(n18i)) != {exp_fib_1e18}u64 {{ return 2 }}
    if fib_mod(n18u) != {exp_fib_mod}u64 {{ return 3 }}
    if tribonacci(n18u) != {exp_trib_1e18}u64 {{ return 4 }}
    if affine_rec(n18u) != {exp_aff_1e18}u64 {{ return 5 }}
    if coupled_tail(n18u, 1u64, 0u64) != {exp_mut_f_1e18}u64 {{ return 6 }}
    if trop_dp(0) != 0 {{ return 7 }}
    if trop_dp(1) != 3 {{ return 8 }}
    if trop_dp(2) != 7 {{ return 9 }}
    if trop_dp(3) != 10 {{ return 10 }}
    if trop_dp(n18i) != {exp_trop_min_1e18} {{ return 11 }}
    if trop_max_dp(n18i) != {exp_trop_max_1e18} {{ return 12 }}
    return 0
}}
"""
    _, _, ctxt = _compile_and_run_zc(src, tmp, "apa_1c_semiring")
    assert "[ZC APA] Class 1c linear_matrix_log" in ctxt
    assert "[ZC APA] Class 1c tropical_matrix_log (min, +)" in ctxt
    assert "[ZC APA] Class 1c tropical_matrix_log (max, +)" in ctxt
    certs = _collect_apa_certs(src)
    assert certs["fib"]["kind"] == "linear_matrix_log" and certs["fib"]["witness_matrix"] == [[1, 1], [1, 0]]
    assert certs["coupled_tail"]["kind"] == "linear_matrix_log" and certs["coupled_tail"]["complexity"] == "O(log n)"
    assert certs["trop_dp"]["kind"] == "tropical_matrix_log" and certs["trop_dp"]["domain"] == "tropical_min_plus"
    assert certs["trop_max_dp"]["kind"] == "tropical_matrix_log" and certs["trop_max_dp"]["domain"] == "tropical_max_plus"

    # Also verify mutual linear recursion lifting directly via `analyze_fn_apa`
    mut_src = """
fn mut_f(n: u64) -> u64 {
    if n == 0u64 { return 1u64 }
    return mut_f(n - 1u64) + mut_g(n - 1u64)
}
fn mut_g(n: u64) -> u64 {
    if n == 0u64 { return 0u64 }
    return 2u64 * mut_f(n - 1u64) + mut_g(n - 1u64)
}
"""
    from zclang.apa_recursion import analyze_fn_apa
    from zclang.typesys import U64_TY
    m_prog = parse_source(mut_src, "<mut>")
    m_tc = check_program(m_prog)
    m_fns = {it.name: it for it in m_prog.items}
    m_plan = analyze_fn_apa(
        m_fns["mut_f"], m_tc.fns["mut_f"], ["zc_n"], [U64_TY], U64_TY, program_fns=m_fns
    )
    assert m_plan is not None and m_plan.cert["witness_matrix"] == [[1, 1], [2, 1]]
    print("[PASS] 5. E2E Class 1c Standard & Tropical Matrix Exp (`fib(10^18)`, `tribonacci`, coupled/mutual, `trop_dp(10^18)`)")


# ============================================================================
# Test 6: E2E Class 1d (Carleman + Riccati PGL_2 + Negative Controls) & Class 1e (Monoid)
# ============================================================================


def test_e2e_class1d_and_1e(tmp: Path) -> None:
    # Exact Carleman oracle for `c' = c + a^2 + 2b; b' = b + a; a' = 2a + 1`, init a=1, b=0, c=0
    carl_mat = [
        [1, 2, 0, 0, 1],  # c
        [0, 1, 1, 0, 0],  # b
        [0, 0, 2, 1, 0],  # a
        [0, 0, 0, 1, 0],  # 1
        [0, 0, 4, 1, 4],  # a^2
    ]
    exp_carl_1e18 = mat_vec_mod(mat_pow_mod(carl_mat, N_HUGE, MOD64), [0, 0, 1, 1, 1], MOD64)[0]
    exp_ric_fp_1e18 = riccati_pgl2_fp(5, 2, 1, 1, 3, N_HUGE, BABYBEAR)
    exp_ric_2adic_1e18 = riccati_pgl2_2adic(7, 3, 1, 2, 1, N_HUGE)
    exp_ts_1e18 = twosided_apply_scalar(twosided_pow_scalar((5, 7, 11), N_HUGE, MOD64), 3, MOD64)
    # Direct truncating integer division oracle: x0=10, 5 steps of (2*x + 1) // (x + 2)
    xt = 10
    for _ in range(5):
        xt = (2 * xt + 1) // (xt + 2)
    # Direct chaotic x' = x^2 + 1 oracle: x0=2, 4 steps
    xc = 2
    for _ in range(4):
        xc = (xc * xc + 1) & MASK64

    src = f"""
fn make_u64(a: u64, b: u64) -> u64 {{ return a * b }}
fn make_i64(a: i64, b: i64) -> i64 {{ return a * b }}

fn mod_pow(base: u64, exp: u64, p: u64) -> u64 {{
    res := 1u64
    b := base % p
    e := exp
    while e > 0u64 {{
        if (e & 1u64) != 0u64 {{
            res = (res * b) % p
        }}
        b = (b * b) % p
        e = e >> 1u64
    }}
    return res
}}

fn odd_inv_u64(d: u64) -> u64 {{
    x := d
    x = x * (2u64 - d * x)
    x = x * (2u64 - d * x)
    x = x * (2u64 - d * x)
    x = x * (2u64 - d * x)
    x = x * (2u64 - d * x)
    return x
}}

fn carleman_demo(n: u64) -> u64 {{
    c := 0u64
    b := 0u64
    a := 1u64
    i := 0u64
    while i < n {{
        c = c + a * a + 2u64 * b
        b = b + a
        a = 2u64 * a + 1u64
        i += 1u64
    }}
    return c
}}

fn chaotic_not_lifted(x0: u64, n: u64) -> u64 {{
    x := x0
    i := 0u64
    while i < n {{
        x = x * x + 1u64
        i += 1u64
    }}
    return x
}}

fn riccati_fp(x0: u64, n: u64, p: u64) -> u64 {{
    x := x0 % p
    i := 0u64
    while i < n {{
        num := (2u64 * x + 1u64) % p
        den := (x + 3u64) % p
        inv := mod_pow(den, p - 2u64, p)
        x = (num * inv) % p
        i += 1u64
    }}
    return x
}}

fn riccati_2adic(x0: u64, n: u64) -> u64 {{
    x := x0
    i := 0u64
    while i < n {{
        num := 3u64 * x + 1u64
        den := 2u64 * x + 1u64
        x = num * odd_inv_u64(den)
        i += 1u64
    }}
    return x
}}

fn riccati_f64(x0: f64, n: i64) -> f64 {{
    x := x0
    for i in 0..n {{
        x = (2.0 * x + 1.0) / (x + 2.0)
    }}
    return x
}}

fn riccati_int_trunc_rejected(x0: i64, n: i64) -> i64 {{
    x := x0
    for i in 0..n {{
        x = (2 * x + 1) / (x + 2)
    }}
    return x
}}

fn twosided_u64(x0: u64, l: u64, r: u64, s: u64, n: u64) -> u64 {{
    x := x0
    i := 0u64
    while i < n {{
        x = l * x * r + s
        i += 1u64
    }}
    return x
}}

fn main() -> i64 {{
    n18u := make_u64(1000000000u64, 1000000000u64)
    n18i := make_i64(1000000000, 1000000000)
    if carleman_demo(n18u) != {exp_carl_1e18}u64 {{ return 1 }}
    if chaotic_not_lifted(2u64, 4u64) != {xc}u64 {{ return 2 }}
    if riccati_fp(5u64, n18u, 2013265921u64) != {exp_ric_fp_1e18}u64 {{ return 3 }}
    if riccati_2adic(7u64, n18u) != {exp_ric_2adic_1e18}u64 {{ return 4 }}
    rf := riccati_f64(0.5, n18i)
    if rf < 0.999999999 || rf > 1.000000001 {{ return 5 }}
    if riccati_int_trunc_rejected(10, 5) != {xt} {{ return 6 }}
    if twosided_u64(3u64, 5u64, 7u64, 11u64, n18u) != {exp_ts_1e18}u64 {{ return 7 }}
    return 0
}}
"""
    _, _, ctxt = _compile_and_run_zc(src, tmp, "apa_1d_1e")
    assert "[ZC APA] Class 1d carleman_dag_log" in ctxt
    assert "[ZC APA] Class 1d riccati_pgl2_log (F_p)" in ctxt
    assert "[ZC APA] Class 1d riccati_pgl2_log (2-adic Z/2^64Z)" in ctxt
    assert "[ZC APA] Class 1d riccati_pgl2_log (renormalized f64)" in ctxt
    assert "[ZC APA] Class 1e rank1_twosided_monoid" in ctxt

    # Verify negative controls were NOT lifted!
    certs = _collect_apa_certs(src)
    assert "carleman_demo" in certs and certs["carleman_demo"]["kind"] == "carleman_dag_log"
    assert "riccati_fp" in certs and certs["riccati_fp"]["domain"] == "F_p"
    assert "riccati_2adic" in certs and certs["riccati_2adic"]["domain"] == "Z/2^64Z"
    assert "riccati_f64" in certs and certs["riccati_f64"]["domain"] == "f64_renorm"
    assert "twosided_u64" in certs and certs["twosided_u64"]["kind"] == "rank1_twosided_monoid"
    assert "chaotic_not_lifted" not in certs, "Chaotic x^2 + 1 MUST NOT be lifted!"
    assert "riccati_int_trunc_rejected" not in certs, "Truncating integer `/` Riccati MUST NOT be lifted!"
    print("[PASS] 6. E2E Class 1d (Carleman, Riccati F_p/2-adic/f64 + negative controls) & Class 1e Rank-1 `(L, R, S)` Monoid")


def main() -> int:
    test_zero_float_ast_audit()
    test_exact_math_oracles()
    with tempfile.TemporaryDirectory(prefix="zc_wave6_apa_") as td:
        tmp = Path(td)
        test_e2e_class1a_unipotent_o1(tmp)
        test_signed_closed_forms_trap_like_the_source(tmp)
        test_e2e_class1b_chebyshev(tmp)
        test_e2e_class1c_semiring_matrix_exp(tmp)
        test_e2e_class1d_and_1e(tmp)
    print("\nALL WAVE 6 PILLAR 1 APA RECURSION TESTS PASSED (6/6)!")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
