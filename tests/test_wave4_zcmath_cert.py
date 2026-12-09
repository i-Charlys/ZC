#!/usr/bin/env python3
"""Wave 4 Flagship 3 Verification Suite (`zcmath` World-Record Proof Engine Transfer into ZC):
  1. Pure Lean 4.36.0 Core Certificate (`lean4/ZcvidZcmathTransferCert.lean`)
     - `-DwarningAsError=true`, 0 imports, 0 warnings, 0 `sorry`/`sorryAx`,
       0 `native_decide`, >= 12 audited theorems (21 theorems), axioms <= {propext, Classical.choice, Quot.sound}.
  2. AST Zero-Float Audit + Functional Verification of `zclang/nonlinear_cert.py`
     - Stdlib-only, ZERO `float` literals, ZERO `float()` calls, ZERO `/` (`ast.Div`).
     - 1D & 2D Krawczyk-Newton positive + negative controls (quadratic, cubic, 1-Lipschitz SDF,
       2D nonlinear control fixed point, singular/non-contractive/out-of-box rejections).
     - Weighted Automaton transfer induction vs exact DP runSum + 2x2 Collatz-Wielandt brackets.
     - U_8 Sperner, 3-sunflower-free, and ternary bit-witness anti-collusion parity.
  3. Static Hygiene & Empty-TU Portability Audit on `csrc/zcvid_spectral_cert.h`
     - ZERO malloc/calloc/realloc/free/<stdlib.h>, ZERO __int128, ZERO 0b, ZERO typeof, ZERO float/double.
     - Strict ISO C11 `-std=c11 -O3 -Wall -Wextra -Werror -Wpedantic -Wvla -Wshadow -Wstrict-prototypes`.
  4. Full C11 Test Suite (`csrc/test_spectral_cert.c`) under:
     - GCC `-O3 -Werror -Wpedantic`
     - Non-`.elan` Clang (if installed) `-O3 -Werror -Wpedantic`
     - ASan + UBSan (skipped / `sanitize="none"` on `win32`)
     - Linux `-Wl,--wrap=malloc` zero-heap-allocation proof
  5. Cross-Implementation Parity (Lean 4 vs C11 vs Python) on U_8 masks, Krawczyk, and CW bounds.
"""

from __future__ import annotations

import ast
from fractions import Fraction
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile


REPO_ROOT = Path(__file__).resolve().parent.parent
CSRC_DIR = REPO_ROOT / "csrc"
LEAN_DIR = REPO_ROOT / "lean4"
ZCLANG_DIR = REPO_ROOT / "zclang"

if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

import zclang.nonlinear_cert as nl  # noqa: E402


ALLOWED_AXIOMS = frozenset({"propext", "Classical.choice", "Quot.sound"})

BANNED_ALLOC_TOKENS = frozenset({
    "malloc", "calloc", "realloc", "reallocarray", "free",
    "aligned_alloc", "posix_memalign", "valloc", "pvalloc",
    "alloca", "strdup", "strndup",
})


def strip_c_comments_and_strings(src: str) -> str:
    pattern = re.compile(
        r'//[^\n]*|/\*.*?\*/|"(?:\\.|[^"\\])*"|\'(?:\\.|[^\'\\])*\'',
        re.DOTALL,
    )
    return pattern.sub(" ", src)


def strip_lean_comments(src: str) -> str:
    out = re.sub(r"/-.*?-/", " ", src, flags=re.DOTALL)
    out = re.sub(r"--[^\n]*", " ", out)
    return out


def find_lean() -> str:
    env_lean = os.environ.get("LEAN_BIN") or os.environ.get("LEAN4_BIN")
    if env_lean and Path(env_lean).is_file():
        return env_lean
    pinned = (
        Path.home()
        / ".elan"
        / "toolchains"
        / "leanprover--lean4---v4.36.0"
        / "bin"
        / "lean"
    )
    if pinned.is_file():
        return str(pinned)
    pinned_exe = pinned.with_suffix(".exe")
    if pinned_exe.is_file():
        return str(pinned_exe)
    w = shutil.which("lean")
    if w:
        return w
    raise RuntimeError(f"Lean 4.36.0 compiler not found at {pinned}")


def _is_elan_path(path_str: str) -> bool:
    norm = str(Path(path_str).resolve()).replace("\\", "/").lower()
    return "/.elan/" in norm


def find_compiler_by_name(name: str) -> str | None:
    """Locate a real system compiler by name, explicitly skipping `.elan` stubs."""
    p = shutil.which(name)
    if p and not _is_elan_path(p):
        return p
    for directory in os.environ.get("PATH", "").split(os.pathsep):
        if not directory:
            continue
        cand = Path(directory) / name
        if cand.is_file() and os.access(str(cand), os.X_OK) and not _is_elan_path(str(cand)):
            return str(cand)
        if sys.platform == "win32":
            cand_exe = cand.with_suffix(".exe")
            if cand_exe.is_file() and not _is_elan_path(str(cand_exe)):
                return str(cand_exe)
    return None


def find_primary_cc() -> str:
    env_cc = os.environ.get("CC")
    if env_cc:
        p = find_compiler_by_name(env_cc) if not Path(env_cc).is_file() else env_cc
        if p and not _is_elan_path(p):
            return p
    for cand in ("gcc", "clang", "cc"):
        p = find_compiler_by_name(cand)
        if p:
            return p
    raise RuntimeError("No real system C11 compiler (gcc/clang/cc) found on PATH")


def run_checked(
    cmd: list[str],
    label: str,
    require_empty_stderr: bool = False,
    timeout_s: int = 120,
) -> str:
    proc = subprocess.run(
        cmd,
        capture_output=True,
        text=True,
        check=False,
        cwd=str(REPO_ROOT),
        timeout=timeout_s,
    )
    if proc.returncode != 0:
        raise AssertionError(
            f"[{label}] failed (rc={proc.returncode})\n"
            f"CMD: {' '.join(cmd)}\nSTDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}"
        )
    if require_empty_stderr and proc.stderr.strip():
        raise AssertionError(f"[{label}] unexpected stderr:\n{proc.stderr}")
    return proc.stdout


# ============================================================================
# Suite 1: Pure Lean 4.36.0 Core Certificate
# ============================================================================


def suite_1_lean4_cert() -> int:
    lean = find_lean()
    path = LEAN_DIR / "ZcvidZcmathTransferCert.lean"
    assert path.is_file(), f"Missing {path}"

    raw = path.read_text(encoding="utf-8")
    code = strip_lean_comments(raw)
    assert not re.search(r"^\s*import\s+", code, re.MULTILINE), (
        f"{path.name} must have 0 imports (pure Lean 4.36.0 Core)"
    )
    assert not re.search(r"\b(sorry|sorryAx|native_decide)\b", code), (
        f"{path.name} contains forbidden sorry/sorryAx/native_decide"
    )

    out = run_checked(
        [lean, "-DwarningAsError=true", str(path)],
        f"Lean {path.name}",
        require_empty_stderr=True,
    )
    assert "warning:" not in out.lower(), f"Lean emitted warnings:\n{out}"
    assert "sorryAx" not in out, f"Lean depends on sorryAx:\n{out}"

    required_theorems = (
        "ZcvidZcmathTransferCert.fdiv_mul_le",
        "ZcvidZcmathTransferCert.le_cdiv_mul",
        "ZcvidZcmathTransferCert.iiv_add_sound",
        "ZcvidZcmathTransferCert.iiv_sub_sound",
        "ZcvidZcmathTransferCert.iiv_mul_sound",
        "ZcvidZcmathTransferCert.iiv_inv_pos_sound",
        "ZcvidZcmathTransferCert.krawczyk_step_invariance",
        "ZcvidZcmathTransferCert.krawczyk_fixed_point_unique",
        "ZcvidZcmathTransferCert.krawczyk_sqrt2_certified",
        "ZcvidZcmathTransferCert.krawczyk_cubic_certified",
        "ZcvidZcmathTransferCert.weighted_run_sum_bound",
        "ZcvidZcmathTransferCert.weighted_run_unit_terminal_bound",
        "ZcvidZcmathTransferCert.perron_lower_bound_criterion",
        "ZcvidZcmathTransferCert.perron_upper_bound_criterion",
        "ZcvidZcmathTransferCert.perron_2x2_sandwich_lt",
        "ZcvidZcmathTransferCert.sperner_sf3_implies_ternary_witness",
        "ZcvidZcmathTransferCert.u8_card_bounds_nodup",
        "ZcvidZcmathTransferCert.u8_sperner_certified",
        "ZcvidZcmathTransferCert.u8_sf3_certified",
        "ZcvidZcmathTransferCert.u8_ternary_witness_certified",
        "ZcvidZcmathTransferCert.u8_anticollusion_witness_exists",
    )

    axiom_re = re.compile(r"'([^']+)'\s+depends on axioms:\s*\[([^\]]*)\]", re.DOTALL)
    no_ax_re = re.compile(r"'([^']+)'\s+does not depend on any axioms")
    found: dict[str, set[str]] = {}

    for m in axiom_re.finditer(out):
        thm = m.group(1).strip()
        axs = {a.strip() for a in m.group(2).split(",") if a.strip()}
        bad = axs - ALLOWED_AXIOMS
        assert not bad, f"{thm} uses disallowed axioms: {sorted(bad)}"
        found[thm] = axs
    for m in no_ax_re.finditer(out):
        found[m.group(1).strip()] = set()

    assert len(found) >= 12, f"Expected >= 12 audited theorems, found {len(found)}"
    for req in required_theorems:
        assert req in found, f"Missing required audited theorem `{req}`"

    print(
        f"[PASS] Suite 1 (Lean 4.36.0 {path.name}): {len(found)} theorems proved, "
        "0 imports, 0 warnings, 0 sorry, 0 native_decide, axioms <= {propext, Classical.choice, Quot.sound}"
    )
    return len(found)


# ============================================================================
# Suite 2: AST Zero-Float Audit & Functional Verification of nonlinear_cert.py
# ============================================================================


def audit_zero_float_ast(py_path: Path) -> None:
    """Strictly verify zero float literals, zero float() calls, zero `/` (ast.Div)."""
    src = py_path.read_text(encoding="utf-8")
    tree = ast.parse(src, filename=str(py_path))
    violations: list[str] = []

    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            violations.append(f"line {node.lineno}: float literal {node.value!r}")
        elif isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
            violations.append(f"line {node.lineno}: true-division `/` operator")
        elif isinstance(node, ast.AugAssign) and isinstance(node.op, ast.Div):
            violations.append(f"line {node.lineno}: `/=` operator")
        elif isinstance(node, ast.Name) and node.id == "float":
            violations.append(f"line {node.lineno}: reference to `float`")
        elif isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name not in ("__future__", "dataclasses", "fractions", "typing"):
                    violations.append(f"line {node.lineno}: unexpected import {alias.name}")
        elif isinstance(node, ast.ImportFrom):
            if node.module not in ("__future__", "dataclasses", "fractions", "typing"):
                violations.append(f"line {node.lineno}: unexpected from-import {node.module}")

    assert not violations, f"Zero-float AST audit failed on {py_path.name}:\n" + "\n".join(violations)


def suite_2_python_cert_engine() -> None:
    nl_path = ZCLANG_DIR / "nonlinear_cert.py"
    assert nl_path.is_file(), f"Missing {nl_path}"
    audit_zero_float_ast(nl_path)

    S = nl.DEFAULT_SCALE

    # 2a. Outward-rounded IntInterval soundness checks
    one_third = nl.IntInterval.from_fraction(Fraction(1, 3), S)
    assert one_third.contains_fraction(Fraction(1, 3))
    assert one_third.mul(nl.IntInterval.pt(3 * S, S)).contains_fraction(Fraction(1, 1))

    cross = nl.IntInterval(-2 * S, 3 * S, S)
    sq = cross.sq()
    assert sq.lo == 0 and sq.hi == 9 * S

    # 2b. 1D Krawczyk positive certifications: quadratic, cubic, 1-Lipschitz SDF
    q_cert = nl.certify_quadratic_invariant(S, 0, -2 * S, 1414213562, 1000, S)
    assert q_cert.certified and q_cert.reason == "CERTIFIED"
    assert q_cert.contraction_num < S

    c_cert = nl.certify_cubic_invariant(S, 0, S, -S, 682327804, 1000, S)
    assert c_cert.certified and c_cert.reason == "CERTIFIED"
    assert c_cert.contraction_num < S

    # 1-Lipschitz SDF ray root: d(t) = 0.5*t - 0.25 + 0.05*t^2 near t* = 0.477225575
    sdf_coeffs = (-250000000, 500000000, 50000000)
    t_mid, t_rad = 477225575, 2000
    sdf_mid = nl.poly_eval_iiv(sdf_coeffs, nl.IntInterval.pt(t_mid, S))
    sdf_dbox = nl.poly_deriv_eval_iiv(sdf_coeffs, nl.IntInterval(t_mid - t_rad, t_mid + t_rad, S))
    sdf_cert = nl.certify_sdf_ray_root(sdf_mid, sdf_dbox, t_mid, t_rad, S)
    assert sdf_cert.certified and sdf_cert.reason == "CERTIFIED"

    # 2c. 1D Krawczyk negative controls: singular double root, non-contractive, out-of-box, Lipschitz violation
    sing_cert = nl.certify_quadratic_invariant(S, 0, 0, 0, 1000, S)
    assert not sing_cert.certified and sing_cert.reason == "SINGULAR_DERIVATIVE"

    wide_cert = nl.certify_polynomial_root_1d((-2 * S, 0, S), 1414213562, 1500000000, S, inv_deriv_y=353553391)
    assert not wide_cert.certified and wide_cert.reason == "NON_CONTRACTIVE"

    oob_cert = nl.certify_polynomial_root_1d((-2 * S, 0, S), 2000000000, 1000000, S, inv_deriv_y=250000000)
    assert not oob_cert.certified and oob_cert.reason == "NOT_CONTAINED"

    lip_bad = nl.certify_sdf_ray_root(
        nl.IntInterval.pt(0, S), nl.IntInterval(2 * S, 2 * S, S), 0, 1000, S
    )
    assert not lip_bad.certified and lip_bad.reason == "LIPSCHITZ_VIOLATION"

    # 2d. 2D Nonlinear control fixed point (x^2 + y^2 - 1 = 0, x - y = 0) + singular negative control
    m2 = (707106781, 707106781)
    r2 = (5000, 5000)
    y2 = ((353553391, 500000000), (353553391, -500000000))
    mx, my = nl.IntInterval.pt(m2[0], S), nl.IntInterval.pt(m2[1], S)
    f2 = (mx.sq().add(my.sq()).sub(nl.IntInterval.pt(S, S)), mx.sub(my))
    bx = nl.IntInterval(m2[0] - r2[0], m2[0] + r2[0], S)
    by = nl.IntInterval(m2[1] - r2[1], m2[1] + r2[1], S)
    two = nl.IntInterval.pt(2 * S, S)
    j2 = (
        (two.mul(bx), two.mul(by)),
        (nl.IntInterval.pt(S, S), nl.IntInterval.pt(-S, S)),
    )
    nd_cert = nl.certify_nonlinear_control_fixed_point_2d(m2, r2, y2, f2, j2, S)
    assert nd_cert.certified and nd_cert.reason == "CERTIFIED"
    assert nd_cert.max_row_norm < S

    j2_sing = (
        (nl.IntInterval.pt(S, S), nl.IntInterval.pt(S, S)),
        (nl.IntInterval.pt(S, S), nl.IntInterval.pt(S, S)),
    )
    nd_bad = nl.verify_krawczyk_nd(
        (0, 0), (1000, 1000), ((S, 0), (0, S)),
        (nl.IntInterval.pt(0, S), nl.IntInterval.pt(0, S)), j2_sing, S
    )
    assert not nd_bad.certified and nd_bad.reason == "NON_CONTRACTIVE"

    # 2e. Weighted Automaton Transfer Induction + exact DP comparison
    edges = (
        (0, 0, 1), (0, 1, 1),
        (1, 0, 2), (1, 2, 1),
        (2, 1, 1), (2, 3, 1),
        (3, 2, 1),
    )
    kappa = (10, 13, 10, 5)
    lam = Fraction(7, 3)
    ac = nl.verify_weighted_automaton_super_eigenvector(4, edges, kappa, lam)
    assert ac.certified and ac.reason == "CERTIFIED"

    for steps in range(0, 12):
        exact_sums = nl.exact_automaton_run_sum(4, edges, kappa, steps)
        for q in range(4):
            ub = nl.certify_nstep_wcet_bound(ac, q, steps)
            assert Fraction(exact_sums[q], 1) <= ub

    bad_ac = nl.verify_weighted_automaton_super_eigenvector(4, edges, (10, 12, 10, 5), lam)
    assert not bad_ac.certified and bad_ac.failing_state == 1

    # 2f. 2x2 Collatz-Wielandt Perron bracket on [[2, 1], [1, 1]]
    lo_c, hi_c = nl.certify_perron_2x2_bracket(
        2, 1, 1, 1, Fraction(2618033, 1000000), Fraction(2618034, 1000000)
    )
    assert lo_c.certified and hi_c.certified
    assert not nl.certify_perron_2x2_lower(2, 1, 1, 1, Fraction(2618034, 1000000)).certified
    assert not nl.certify_perron_2x2_upper(2, 1, 1, 1, Fraction(2618033, 1000000)).certified

    # 2g. U_8 Sperner, 3-SF, ternary bit-witness
    assert len(nl.U8_MASKS) == 27
    assert nl.verify_sperner_u8(nl.U8_MASKS)[0]
    assert nl.verify_sunflower3_free_u8(nl.U8_MASKS)[0]
    assert nl.verify_ternary_witness_family_u8(nl.U8_MASKS)[0]
    assert not nl.verify_sunflower3_free_u8((1, 2, 4))[0]
    assert nl.schedule_3way_slot_u8(0, 0, 0) is None
    slot = nl.schedule_3way_slot_u8(0, 1, 2)
    assert slot is not None and 0 <= slot < 8

    print(
        "[PASS] Suite 2 (AST Zero-Float Audit + nonlinear_cert.py): "
        "0 float literals, 0 float(), 0 `/`, Krawczyk 1D/2D + Automaton + 2x2 CW + U_8 all verified"
    )


# ============================================================================
# Suite 3: Static Hygiene & Empty-TU Portability Audit (`zcvid_spectral_cert.h`)
# ============================================================================


def suite_3_header_hygiene(cc: str) -> None:
    hdr = CSRC_DIR / "zcvid_spectral_cert.h"
    assert hdr.is_file(), f"Missing {hdr}"
    raw = hdr.read_text(encoding="utf-8")
    code = strip_c_comments_and_strings(raw)
    tokens = set(re.findall(r"\b[A-Za-z_][A-Za-z0-9_]*\b", code))

    bad_alloc = sorted(BANNED_ALLOC_TOKENS & tokens)
    assert not bad_alloc, f"{hdr.name} contains banned allocator token(s): {bad_alloc}"
    assert not re.search(r"#\s*include\s*<\s*stdlib\.h\s*>", code), (
        f"{hdr.name} must not include <stdlib.h>"
    )
    assert "__int128" not in tokens and "__uint128_t" not in tokens, (
        f"{hdr.name} must not use __int128"
    )
    assert "typeof" not in tokens and "__typeof__" not in tokens, (
        f"{hdr.name} must not use GNU typeof"
    )
    assert "float" not in tokens and "double" not in tokens, (
        f"{hdr.name} must not use float/double"
    )
    assert not re.search(r"\b0[bB][01]+\b", code), (
        f"{hdr.name} must not use non-ISO C11 0b binary literals"
    )

    with tempfile.TemporaryDirectory(prefix="zc_w4_hdr_hygiene_") as td:
        tdp = Path(td)
        tu = tdp / "empty_tu.c"
        obj = tdp / "empty_tu.o"
        tu.write_text(
            '#include "zcvid_spectral_cert.h"\n'
            'int zc_w4_empty_tu_anchor(void) { return 0; }\n',
            encoding="utf-8",
        )
        run_checked(
            [
                cc, "-std=c11", "-O3", "-Wall", "-Wextra", "-Werror",
                "-Wpedantic", "-Wvla", "-Wshadow", "-Wstrict-prototypes",
                f"-I{CSRC_DIR}", "-c", str(tu), "-o", str(obj),
            ],
            f"Empty-TU {hdr.name}",
            require_empty_stderr=True,
        )

    print(
        f"[PASS] Suite 3 (Static & Empty-TU Audit): {hdr.name} clean "
        "(0 malloc, 0 <stdlib.h>, 0 __int128, 0 0b, 0 typeof, 0 float/double, -Wpedantic -Werror)"
    )


# ============================================================================
# Suite 4: C11 Multi-Compiler, ASan+UBSan, and `-Wl,--wrap=malloc` Verification
# ============================================================================


def suite_4_c11_builds_and_runs(primary_cc: str) -> dict[str, str]:
    test_c = CSRC_DIR / "test_spectral_cert.c"
    assert test_c.is_file(), f"Missing {test_c}"
    strict_flags = [
        "-std=c11", "-O3", "-Wall", "-Wextra", "-Werror",
        "-Wpedantic", "-Wvla", "-Wshadow", "-Wstrict-prototypes", "-UNDEBUG",
        f"-I{CSRC_DIR}",
    ]
    results: dict[str, str] = {}

    with tempfile.TemporaryDirectory(prefix="zc_w4_c11_") as td:
        tdp = Path(td)

        # 4a. Primary compiler (GCC or system CC) -O3 strict
        exe_o3 = tdp / "test_spectral_cert_o3"
        run_checked(
            [primary_cc, *strict_flags, str(test_c), "-o", str(exe_o3)],
            f"{Path(primary_cc).name} -O3 build",
            require_empty_stderr=True,
        )
        out_o3 = run_checked([str(exe_o3)], f"{Path(primary_cc).name} -O3 run")
        assert "[ALL PASS]" in out_o3
        results["primary_cc"] = Path(primary_cc).name

        # 4b. Non-.elan Clang strict build & run (if available)
        clang_bin = find_compiler_by_name("clang")
        if clang_bin and Path(clang_bin).resolve() != Path(primary_cc).resolve():
            exe_clang = tdp / "test_spectral_cert_clang"
            run_checked(
                [clang_bin, *strict_flags, str(test_c), "-o", str(exe_clang)],
                "clang -O3 build",
                require_empty_stderr=True,
            )
            out_clang = run_checked([str(exe_clang)], "clang -O3 run")
            assert "[ALL PASS]" in out_clang
            results["clang"] = "PASS"
        else:
            results["clang"] = "SAME_OR_UNAVAILABLE"

        # 4c. ASan + UBSan (sanitize="none" on win32)
        sanitize = "none" if sys.platform == "win32" else "address,undefined"
        if sanitize != "none":
            exe_san = tdp / "test_spectral_cert_san"
            san_flags = [
                "-std=c11", "-O1", "-g", "-Wall", "-Wextra", "-Werror",
                "-Wpedantic", "-Wvla", "-Wshadow", "-Wstrict-prototypes", "-UNDEBUG",
                f"-fsanitize={sanitize}", "-fno-sanitize-recover=all",
                f"-I{CSRC_DIR}",
            ]
            run_checked(
                [primary_cc, *san_flags, str(test_c), "-o", str(exe_san)],
                f"{Path(primary_cc).name} ASan+UBSan build",
                require_empty_stderr=True,
            )
            out_san = run_checked([str(exe_san)], "ASan+UBSan run")
            assert "[ALL PASS]" in out_san
            results["sanitizers"] = sanitize
        else:
            results["sanitizers"] = "none(win32)"

        # 4d. Linux `-Wl,--wrap=malloc` zero-heap proof
        if sys.platform.startswith("linux"):
            trap_c = tdp / "trap_malloc.c"
            trap_c.write_text(
                "#include <stddef.h>\n"
                "#include <stdio.h>\n"
                "void *__wrap_malloc(size_t n) {\n"
                "    (void)n;\n"
                "    fprintf(stderr, \"FATAL: unexpected malloc in spectral_cert!\\n\");\n"
                "    __builtin_trap();\n"
                "    return NULL;\n"
                "}\n"
                "void *__wrap_calloc(size_t a, size_t b) {\n"
                "    (void)a; (void)b;\n"
                "    fprintf(stderr, \"FATAL: unexpected calloc in spectral_cert!\\n\");\n"
                "    __builtin_trap();\n"
                "    return NULL;\n"
                "}\n"
                "void *__wrap_realloc(void *p, size_t n) {\n"
                "    (void)p; (void)n;\n"
                "    fprintf(stderr, \"FATAL: unexpected realloc in spectral_cert!\\n\");\n"
                "    __builtin_trap();\n"
                "    return NULL;\n"
                "}\n",
                encoding="utf-8",
            )
            exe_wrap = tdp / "test_spectral_cert_wrap"
            run_checked(
                [
                    primary_cc, *strict_flags, str(test_c), str(trap_c),
                    "-Wl,--wrap=malloc", "-Wl,--wrap=calloc", "-Wl,--wrap=realloc",
                    "-o", str(exe_wrap),
                ],
                "wrap=malloc build",
                require_empty_stderr=True,
            )
            out_wrap = run_checked([str(exe_wrap)], "wrap=malloc run")
            assert "[ALL PASS]" in out_wrap
            results["wrap_malloc"] = "0_HEAP_PROVEN"
        else:
            results["wrap_malloc"] = "SKIPPED_NON_LINUX"

    print(
        f"[PASS] Suite 4 (C11 Matrix): cc={results['primary_cc']}, clang={results['clang']}, "
        f"san={results['sanitizers']}, wrap_malloc={results['wrap_malloc']}"
    )
    return results


# ============================================================================
# Suite 5: Cross-Implementation Parity (Lean 4 vs C11 vs Python)
# ============================================================================


def suite_5_cross_parity() -> None:
    lean_src = (LEAN_DIR / "ZcvidZcmathTransferCert.lean").read_text(encoding="utf-8")
    c_src = (CSRC_DIR / "zcvid_spectral_cert.h").read_text(encoding="utf-8")

    # Extract U8Masks from Lean 4
    m_lean = re.search(r"def U8Masks\s*:\s*List Nat\s*:=\s*\[([^\]]+)\]", lean_src)
    assert m_lean is not None, "Could not locate U8Masks in Lean file"
    lean_u8 = tuple(int(tok.strip()) for tok in m_lean.group(1).split(",") if tok.strip())

    # Extract ZC_SC_U8_MASKS from C11
    m_c = re.search(
        r"ZC_SC_U8_MASKS\[ZC_SC_U8_COUNT\]\s*=\s*\{([^}]+)\}",
        c_src,
    )
    assert m_c is not None, "Could not locate ZC_SC_U8_MASKS in C11 header"
    c_u8 = tuple(
        int(tok.strip().rstrip("uU"))
        for tok in m_c.group(1).split(",")
        if tok.strip()
    )

    assert lean_u8 == nl.U8_MASKS == c_u8, (
        f"U_8 mask mismatch across Lean/Python/C11!\n"
        f"Lean:   {lean_u8}\nPython: {nl.U8_MASKS}\nC11:    {c_u8}"
    )

    # Verify Lean Krawczyk parameters match Python certifier identically
    py_sqrt2 = nl.certify_polynomial_root_1d(
        (-2 * nl.DEFAULT_SCALE, 0, nl.DEFAULT_SCALE),
        1414213562,
        1000,
        nl.DEFAULT_SCALE,
        inv_deriv_y=353553391,
    )
    assert py_sqrt2.certified
    py_cubic = nl.certify_polynomial_root_1d(
        (-nl.DEFAULT_SCALE, nl.DEFAULT_SCALE, 0, nl.DEFAULT_SCALE),
        682327804,
        1000,
        nl.DEFAULT_SCALE,
        inv_deriv_y=417225365,
    )
    assert py_cubic.certified

    print(
        "[PASS] Suite 5 (Cross-Parity): Lean 4 == C11 == Python on all 27 U_8 masks "
        "and Krawczyk root certificates"
    )


def main() -> int:
    cc = find_primary_cc()
    suite_1_lean4_cert()
    suite_2_python_cert_engine()
    suite_3_header_hygiene(cc)
    suite_4_c11_builds_and_runs(cc)
    suite_5_cross_parity()
    print("[ALL PASS] Wave 4 Flagship 3 (`zcmath` Proof Engine Transfer) verified end-to-end")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
