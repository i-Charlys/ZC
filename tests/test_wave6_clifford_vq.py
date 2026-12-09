#!/usr/bin/env python3
"""Wave 6 Pillar 4 Verification Suite (Bent-Clifford MUB, Honest True-bpw E8-240 &
RM(1,3) WHT-GEMV x MoR, Perfect Hamming C_3/C_4 + CanLift, & Remaining zcmath Transfers):

  1. Pure Lean 4.36.0 Core Certificate (`lean4/ZcvidCliffordLatticeCert.lean`)
     - `-DwarningAsError=true`, 0 imports, 0 warnings, 0 `sorry`/`sorryAx`,
       0 `native_decide`, >= 14 audited theorems (19 proved), axioms <= {propext, Classical.choice, Quot.sound}.
  2. Static Hygiene & Empty-TU Portability Audit (`csrc/zcvid_clifford_vq.h`)
     - ZERO malloc/calloc/realloc/free/<stdlib.h>/<math.h>, ZERO __int128, ZERO 0b, ZERO typeof.
     - Strict ISO C11 `-std=c11 -O3 -Wall -Wextra -Werror -Wpedantic -Wvla -Wshadow
       -Wstrict-prototypes -Wconversion -Wsign-conversion`.
  3. Full C11 Test Suite (`csrc/test_clifford_vq.c`) under:
     - Primary CC (GCC) `-O3 -Werror -Wpedantic -Wconversion -Wsign-conversion -Wstack-usage=65536`
     - Non-`.elan` Clang (if installed) `-O3 -Werror -Wpedantic -Wconversion -Wsign-conversion`
     - ASan + UBSan (`sanitize="none"` on `win32`)
     - Linux `-Wl,--wrap=malloc` zero-heap-allocation proof
  4. Strict Zero-Float AST Audit + Functional & Negative-Control Verification of the
     3 Remaining `zcmath` Transfers in `zclang/nonlinear_cert.py`:
     - `certify_krawczyk_chain(...)` (from `Av1324C30aBreakthrough.lean`)
     - `verify_closed_walk_sync(...)` & `contract_dp_directed_2x2(...)` (from `CapSetC4aBreakthrough.lean`)
     - `glue_sperner_sf3_blocks(...)` (from `ErdosSzemerediC49aBreakthrough.lean`)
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


def is_gcc_compiler(cc: str) -> bool:
    proc = subprocess.run([cc, "--version"], capture_output=True, text=True, check=False)
    text = (proc.stdout + proc.stderr).lower()
    return "clang" not in text and ("gcc" in text or "free software foundation" in text)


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
# Suite 1: Pure Lean 4.36.0 Core Certificate (`ZcvidCliffordLatticeCert.lean`)
# ============================================================================


def suite_1_lean4_cert() -> int:
    lean = find_lean()
    path = LEAN_DIR / "ZcvidCliffordLatticeCert.lean"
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
        "ZcvidCliffordLatticeCert.bent_mub_d2_orthogonality",
        "ZcvidCliffordLatticeCert.bent_mub_d2_flat_std_and_walsh",
        "ZcvidCliffordLatticeCert.bent_mub_d4_orthogonality",
        "ZcvidCliffordLatticeCert.bent_mub_d4_flat_std_and_walsh",
        "ZcvidCliffordLatticeCert.plain_fwht_d4_walsh_spike",
        "ZcvidCliffordLatticeCert.e8_root_count_240",
        "ZcvidCliffordLatticeCert.e8_all_240_norm_sq_two",
        "ZcvidCliffordLatticeCert.e8_all_240_distinct",
        "ZcvidCliffordLatticeCert.e8_type1_sparse2_and_type2_even_parity",
        "ZcvidCliffordLatticeCert.e8_pair_bijection",
        "ZcvidCliffordLatticeCert.rm13_wht_dot_equivalence",
        "ZcvidCliffordLatticeCert.rm13_16_distinct_norm8",
        "ZcvidCliffordLatticeCert.hamming_c3_perfect_covering_and_mse",
        "ZcvidCliffordLatticeCert.hamming_c4_basis_packing_and_mse",
        "ZcvidCliffordLatticeCert.hamming_general_mse_formula",
        "ZcvidCliffordLatticeCert.canlift_u4_v4_intertwining_and_parity",
        "ZcvidCliffordLatticeCert.krawczyk_junction_branch_agreement",
        "ZcvidCliffordLatticeCert.krawczyk_chain_continuation_sound",
        "ZcvidCliffordLatticeCert.mor_clifford_r4_compression_bounds",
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

    assert len(found) >= 14, f"Expected >= 14 audited theorems, found {len(found)}"
    for req in required_theorems:
        assert req in found, f"Missing required audited theorem `{req}`"

    print(
        f"[PASS] Suite 1 (Lean 4.36.0 {path.name}): {len(found)} theorems proved, "
        "0 imports, 0 warnings, 0 sorry, 0 native_decide, axioms <= {propext, Classical.choice, Quot.sound}"
    )
    return len(found)


# ============================================================================
# Suite 2: Static Hygiene & Empty-TU Portability Audit (`zcvid_clifford_vq.h`)
# ============================================================================


def suite_2_header_hygiene(cc: str) -> None:
    hdr = CSRC_DIR / "zcvid_clifford_vq.h"
    assert hdr.is_file(), f"Missing {hdr}"
    raw = hdr.read_text(encoding="utf-8")
    code = strip_c_comments_and_strings(raw)
    tokens = set(re.findall(r"\b[A-Za-z_][A-Za-z0-9_]*\b", code))

    bad_alloc = sorted(BANNED_ALLOC_TOKENS & tokens)
    assert not bad_alloc, f"{hdr.name} contains banned allocator token(s): {bad_alloc}"
    assert not re.search(r"#\s*include\s*<\s*stdlib\.h\s*>", code), (
        f"{hdr.name} must not include <stdlib.h>"
    )
    assert not re.search(r"#\s*include\s*<\s*math\.h\s*>", code), (
        f"{hdr.name} must not include <math.h>"
    )
    assert "__int128" not in tokens and "__uint128_t" not in tokens, (
        f"{hdr.name} must not use __int128"
    )
    assert "typeof" not in tokens and "__typeof__" not in tokens, (
        f"{hdr.name} must not use GNU typeof"
    )
    assert not re.search(r"\b0[bB][01]+\b", code), (
        f"{hdr.name} must not use non-ISO C11 0b binary literals"
    )

    with tempfile.TemporaryDirectory(prefix="zc_w6_hdr_hygiene_") as td:
        tdp = Path(td)
        tu = tdp / "empty_tu.c"
        obj = tdp / "empty_tu.o"
        tu.write_text(
            '#include "zcvid_clifford_vq.h"\n'
            'int zc_w6_empty_tu_anchor(void) { return 0; }\n',
            encoding="utf-8",
        )
        run_checked(
            [
                cc, "-std=c11", "-O3", "-Wall", "-Wextra", "-Werror",
                "-Wpedantic", "-Wvla", "-Wshadow", "-Wstrict-prototypes",
                "-Wconversion", "-Wsign-conversion",
                f"-I{CSRC_DIR}", "-c", str(tu), "-o", str(obj),
            ],
            f"Empty-TU {hdr.name}",
            require_empty_stderr=True,
        )

    print(
        f"[PASS] Suite 2 (Static & Empty-TU Audit): {hdr.name} clean "
        "(0 malloc, 0 <stdlib.h>, 0 <math.h>, 0 __int128, 0 0b, 0 typeof, -Wpedantic -Wconversion -Werror)"
    )


# ============================================================================
# Suite 3: C11 Multi-Compiler, ASan+UBSan, & `-Wl,--wrap=malloc` Matrix
# ============================================================================


def suite_3_c11_builds_and_runs(primary_cc: str) -> dict[str, str]:
    test_c = CSRC_DIR / "test_clifford_vq.c"
    assert test_c.is_file(), f"Missing {test_c}"
    base_strict = [
        "-std=c11", "-O3", "-Wall", "-Wextra", "-Werror",
        "-Wpedantic", "-Wvla", "-Wshadow", "-Wstrict-prototypes",
        "-Wconversion", "-Wsign-conversion", "-UNDEBUG",
        f"-I{CSRC_DIR}",
    ]
    gcc_strict = base_strict + (["-Wstack-usage=65536"] if is_gcc_compiler(primary_cc) else [])
    results: dict[str, str] = {}

    with tempfile.TemporaryDirectory(prefix="zc_w6_c11_") as td:
        tdp = Path(td)

        # 3a. Primary compiler -O3 strict (+ -Wstack-usage=65536 on GCC)
        exe_o3 = tdp / "test_clifford_vq_o3"
        run_checked(
            [primary_cc, *gcc_strict, str(test_c), "-o", str(exe_o3)],
            f"{Path(primary_cc).name} -O3 build",
            require_empty_stderr=True,
        )
        out_o3 = run_checked([str(exe_o3)], f"{Path(primary_cc).name} -O3 run")
        for tag in ("Part A", "Part B", "Part C", "Part D", "Part E", "[ALL PASS]"):
            assert tag in out_o3, f"Missing `{tag}` in C11 test output:\n{out_o3}"
        results["primary_cc"] = Path(primary_cc).name
        results["c11_output"] = out_o3.strip()

        # 3b. Non-.elan Clang strict build & run (if available)
        clang_bin = find_compiler_by_name("clang")
        if clang_bin and Path(clang_bin).resolve() != Path(primary_cc).resolve():
            exe_clang = tdp / "test_clifford_vq_clang"
            run_checked(
                [clang_bin, *base_strict, str(test_c), "-o", str(exe_clang)],
                "clang -O3 build",
                require_empty_stderr=True,
            )
            out_clang = run_checked([str(exe_clang)], "clang -O3 run")
            assert "[ALL PASS]" in out_clang
            results["clang"] = "PASS"
        else:
            results["clang"] = "SAME_OR_UNAVAILABLE"

        # 3c. ASan + UBSan (sanitize="none" on win32)
        sanitize = "none" if sys.platform == "win32" else "address,undefined"
        if sanitize != "none":
            exe_san = tdp / "test_clifford_vq_san"
            san_flags = [
                "-std=c11", "-O1", "-g", "-Wall", "-Wextra", "-Werror",
                "-Wpedantic", "-Wvla", "-Wshadow", "-Wstrict-prototypes",
                "-Wconversion", "-Wsign-conversion", "-UNDEBUG",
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

        # 3d. Linux `-Wl,--wrap=malloc` zero-heap proof
        if sys.platform.startswith("linux"):
            trap_c = tdp / "trap_malloc.c"
            trap_c.write_text(
                "#include <stddef.h>\n"
                "#include <stdio.h>\n"
                "void *__wrap_malloc(size_t n) {\n"
                "    (void)n;\n"
                "    fprintf(stderr, \"FATAL: unexpected malloc in clifford_vq!\\n\");\n"
                "    __builtin_trap();\n"
                "    return NULL;\n"
                "}\n"
                "void *__wrap_calloc(size_t a, size_t b) {\n"
                "    (void)a; (void)b;\n"
                "    fprintf(stderr, \"FATAL: unexpected calloc in clifford_vq!\\n\");\n"
                "    __builtin_trap();\n"
                "    return NULL;\n"
                "}\n"
                "void *__wrap_realloc(void *p, size_t n) {\n"
                "    (void)p; (void)n;\n"
                "    fprintf(stderr, \"FATAL: unexpected realloc in clifford_vq!\\n\");\n"
                "    __builtin_trap();\n"
                "    return NULL;\n"
                "}\n",
                encoding="utf-8",
            )
            exe_wrap = tdp / "test_clifford_vq_wrap"
            run_checked(
                [
                    primary_cc, *gcc_strict, str(test_c), str(trap_c),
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
        f"[PASS] Suite 3 (C11 Matrix): cc={results['primary_cc']}, clang={results['clang']}, "
        f"san={results['sanitizers']}, wrap_malloc={results['wrap_malloc']}"
    )
    return results


# ============================================================================
# Suite 4: Zero-Float AST Audit & Remaining `zcmath` Transfers in nonlinear_cert.py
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


def _isqrt_scaled(val_scaled: int, scale: int) -> int:
    """Exact integer approximation of sqrt(val_scaled / scale) * scale (zero float)."""
    target = val_scaled * scale
    lo = 0
    hi = max(target, scale)
    while lo < hi:
        mid = (lo + hi + 1) // 2
        if mid * mid <= target:
            lo = mid
        else:
            hi = mid - 1
    return lo


def suite_4_zcmath_transfers() -> None:
    nl_path = ZCLANG_DIR / "nonlinear_cert.py"
    assert nl_path.is_file(), f"Missing {nl_path}"
    audit_zero_float_ast(nl_path)

    S = nl.DEFAULT_SCALE

    # --- 4a. Multi-box overlapping Krawczyk chain: x^2 - (1 + z) = 0 across z in [0, 1] ---
    # 4 overlapping boxes on [0, 1/4], [1/4, 1/2], [1/2, 3/4], [3/4, 1]
    z_grid = [Fraction(k, 4) for k in range(5)]
    boxes: list[nl.KrawczykChainBox] = []
    for k in range(4):
        zlo, zhi = z_grid[k], z_grid[k + 1]
        z_mid_frac = (zlo + zhi) * Fraction(1, 2)
        z_iv = nl.IntInterval(
            nl.fdiv(zlo.numerator * S, zlo.denominator),
            nl.cdiv(zhi.numerator * S, zhi.denominator),
            S,
        )
        one_plus_z = nl.IntInterval.pt(S, S).add(z_iv)
        mid_x = _isqrt_scaled(
            nl.fdiv((Fraction(1, 1) + z_mid_frac).numerator * S, (Fraction(1, 1) + z_mid_frac).denominator),
            S,
        )
        rad_x = 180000000  # 0.18 * S -> generous overlap between consecutive sqrt(1+z) boxes
        x_box = nl.IntInterval(mid_x - rad_x, mid_x + rad_x, S)
        y_inv = (S * S) // (2 * mid_x)
        f_mid = nl.IntInterval.pt(mid_x, S).sq().sub(one_plus_z)
        j_box = nl.IntInterval.pt(2 * S, S).mul(x_box)
        boxes.append(
            nl.KrawczykChainBox(
                z_lo=zlo,
                z_hi=zhi,
                mid=(mid_x,),
                radius=(rad_x,),
                y_mat=((y_inv,),),
                f_mid=(f_mid,),
                j_box=((j_box,),),
            )
        )

    junctions: list[nl.KrawczykJunction] = []
    for k in range(3):
        ov = nl.compute_krawczyk_overlap(boxes[k], boxes[k + 1])
        assert ov is not None
        sc, sr = ov
        z_junc = boxes[k].z_hi
        z_pt = nl.IntInterval.from_fraction(Fraction(1, 1) + z_junc, S)
        f_j = nl.IntInterval.pt(sc[0], S).sq().sub(z_pt)
        j_j = nl.IntInterval.pt(2 * S, S).mul(nl.IntInterval(sc[0] - sr[0], sc[0] + sr[0], S))
        junctions.append(nl.KrawczykJunction(f_mid=(f_j,), j_box=((j_j,),)))

    chain_ok = nl.certify_krawczyk_chain(
        boxes, junctions, Fraction(0, 1), Fraction(1, 1), initial_point=(S,), scale=S
    )
    assert chain_ok.certified and chain_ok.reason == "CERTIFIED"
    assert chain_ok.num_boxes == 4 and chain_ok.num_junctions == 3
    assert chain_ok.max_contraction_num < S

    # Negative controls for certify_krawczyk_chain:
    # (1) Z gap between box 1 and box 2
    bad_gap_boxes = list(boxes)
    b2 = boxes[2]
    bad_gap_boxes[2] = nl.KrawczykChainBox(
        z_lo=Fraction(51, 100), z_hi=b2.z_hi, mid=b2.mid, radius=b2.radius,
        y_mat=b2.y_mat, f_mid=b2.f_mid, j_box=b2.j_box,
    )
    c_gap = nl.certify_krawczyk_chain(bad_gap_boxes, junctions, Fraction(0, 1), Fraction(1, 1), (S,), S)
    assert not c_gap.certified and c_gap.reason == "Z_GAP_AT_JUNCTION"

    # (2) Disjoint overlap
    bad_ov_boxes = list(boxes)
    b1 = boxes[1]
    bad_ov_boxes[1] = nl.KrawczykChainBox(
        z_lo=b1.z_lo, z_hi=b1.z_hi, mid=(b1.mid[0] + 500000000,), radius=(1000000,),
        y_mat=b1.y_mat, f_mid=(nl.IntInterval.pt(0, S),), j_box=((nl.IntInterval.pt(2 * S, S),),),
    )
    # Use a valid tiny box far away so box check passes and junction overlap fails:
    far_mid = 3 * S
    far_rad = 1000
    far_y = (S * S) // (2 * far_mid)
    bad_ov_boxes[1] = nl.KrawczykChainBox(
        z_lo=b1.z_lo, z_hi=b1.z_hi, mid=(far_mid,), radius=(far_rad,),
        y_mat=((far_y,),), f_mid=(nl.IntInterval.pt(0, S),),
        j_box=((nl.IntInterval.pt(2 * far_mid, S),),),
    )
    c_ov = nl.certify_krawczyk_chain(bad_ov_boxes, junctions, Fraction(0, 1), Fraction(1, 1), (S,), S)
    assert not c_ov.certified and c_ov.reason == "DISJOINT_OVERLAP"

    # (3) Initial point outside box 0
    c_init = nl.certify_krawczyk_chain(boxes, junctions, Fraction(0, 1), Fraction(1, 1), (2 * S,), S)
    assert not c_init.certified and c_init.reason == "INITIAL_POINT_OUTSIDE_BOX0"

    # (4) Corrupted junction residual
    bad_juncs = list(junctions)
    bad_juncs[1] = nl.KrawczykJunction(
        f_mid=(nl.IntInterval.pt(2 * S, S),), j_box=junctions[1].j_box
    )
    c_jbad = nl.certify_krawczyk_chain(boxes, bad_juncs, Fraction(0, 1), Fraction(1, 1), (S,), S)
    assert not c_jbad.certified and c_jbad.reason == "JUNCTION_NOT_CONTAINED"

    # --- 4b. Closed-Walk Sync & Directed-Rounding 2x2 DP Contraction (CapSetC4a) ---
    capset_u8_rows = (
        209, 57, 85, 177, 29, 109, 205, 229, 233, 173, 99, 139, 39, 120,
        75, 135, 180, 216, 116, 236, 226, 18, 156, 198, 170, 46, 78,
    )
    sync_ok = nl.verify_closed_walk_sync(
        n_b=13, n_a=13, thresh_s1=13, thresh_s2=25,
        gadget_rows=capset_u8_rows, src_bit=0, tgt_bit=1, real_bits=(2, 3, 4, 5, 6, 7),
    )
    assert sync_ok.certified and sync_ok.reason == "CERTIFIED"
    assert sync_ok.c1_sum == 38 and sync_ok.c2_sum == 38
    assert sync_ok.blocking_rows == (236,)

    # Negative controls for verify_closed_walk_sync:
    assert nl.verify_closed_walk_sync(13, 13, 12, 25).reason == "STATE1_SYNC_FAILED"
    assert nl.verify_closed_walk_sync(13, 13, 13, 26).reason == "STATE2_SYNC_FAILED"
    bad_cap_rows = list(capset_u8_rows)
    bad_cap_rows[0] ^= 1
    assert nl.verify_closed_walk_sync(13, 13, 13, 25, gadget_rows=bad_cap_rows).reason == "TERNARY_WITNESS_FAILED"

    # Directed-rounding 2x2 DP contraction: verify exact lower/upper bracket vs exact rational DP
    tab0_a0 = (
        (0, 0, False, Fraction(2, 3)), (0, 1, False, Fraction(1, 3)),
        (1, 0, False, Fraction(1, 5)), (1, 1, True, Fraction(2, 7)),
    )
    tab0_a1 = (
        (0, 0, False, Fraction(1, 4)), (0, 1, False, Fraction(3, 5)),
        (1, 0, True, Fraction(1, 3)), (1, 1, False, Fraction(2, 3)),
    )
    tab_mid = (
        (0, 0, False, Fraction(3, 7)), (0, 1, False, Fraction(2, 5)),
        (1, 0, False, Fraction(4, 9)), (1, 1, False, Fraction(5, 11)),
    )
    tabL_b0 = (
        (0, 0, False, Fraction(5, 7)), (0, 1, False, Fraction(1, 3)),
        (1, 0, False, Fraction(2, 5)), (1, 1, False, Fraction(3, 8)),
    )
    tabL_b1 = (
        (0, 0, False, Fraction(1, 3)), (0, 1, False, Fraction(4, 7)),
        (1, 0, False, Fraction(3, 5)), (1, 1, True, Fraction(5, 9)),
    )
    dp_scale = 1000000
    w1_vec = (1, 1, 2, 2)
    w2_vec = (1, 2, 1, 1)
    t1, t2 = 2, 4

    dp_lo = nl.contract_dp_directed_2x2(
        (tab0_a0, tab0_a1), (tab_mid, tab_mid), (tabL_b0, tabL_b1),
        scale=dp_scale, round_mode="floor",
        sync_weights_1=w1_vec, sync_weights_2=w2_vec, thresh_s1=t1, thresh_s2=t2,
    )
    dp_hi = nl.contract_dp_directed_2x2(
        (tab0_a0, tab0_a1), (tab_mid, tab_mid), (tabL_b0, tabL_b1),
        scale=dp_scale, round_mode="ceil",
        sync_weights_1=w1_vec, sync_weights_2=w2_vec, thresh_s1=t1, thresh_s2=t2,
    )
    assert dp_lo.certified and dp_hi.certified

    # Exact rational brute-force closed-walk DP to verify directed bracket soundness
    tabs_seq_0 = (tab0_a0, tab0_a1)
    tabs_seq_L = (tabL_b0, tabL_b1)
    for a in (0, 1):
        for b in (0, 1):
            exact_tot = Fraction(0, 1)
            for p0 in (0, 1):
                for e0 in tabs_seq_0[a]:
                    if e0[0] != p0:
                        continue
                    for e1 in tab_mid:
                        if e1[0] != e0[1]:
                            continue
                        for e2 in tab_mid:
                            if e2[0] != e1[1]:
                                continue
                            for e3 in tabs_seq_L[b]:
                                if e3[0] != e2[1] or e3[1] != p0:
                                    continue
                                blk = e0[2] or e1[2] or e2[2] or e3[2]
                                s1 = w1_vec[0] * e0[0] + w1_vec[1] * e1[0] + w1_vec[2] * e2[0] + w1_vec[3] * e3[0]
                                s2 = w2_vec[0] * e0[0] + w2_vec[1] * e1[0] + w2_vec[2] * e2[0] + w2_vec[3] * e3[0]
                                if blk or (s1 >= t1 and s2 <= t2):
                                    exact_tot += e0[3] * e1[3] * e2[3] * e3[3]
            scaled_exact = exact_tot * dp_scale
            assert Fraction(dp_lo.matrix[a][b], 1) <= scaled_exact <= Fraction(dp_hi.matrix[a][b], 1)

    # Feed directed-rounded 2x2 matrices directly into Collatz-Wielandt Perron certifier!
    m_lo = dp_lo.matrix
    m_hi = dp_hi.matrix
    # Rough exact lower/upper rates from row sums
    r_lo = Fraction(min(m_lo[0][0] + m_lo[0][1], m_lo[1][0] + m_lo[1][1]), 1)
    r_hi = Fraction(max(m_hi[0][0] + m_hi[0][1], m_hi[1][0] + m_hi[1][1]) + 1, 1)
    assert nl.certify_perron_2x2_lower(m_lo[0][0], m_lo[0][1], m_lo[1][0], m_lo[1][1], r_lo).certified
    assert nl.certify_perron_2x2_upper(m_hi[0][0], m_hi[0][1], m_hi[1][0], m_hi[1][1], r_hi).certified

    # Negative controls for contract_dp_directed_2x2:
    bad_wt = (((0, 0, False, Fraction(-1, 2)),), tab0_a1)
    assert nl.contract_dp_directed_2x2(bad_wt, (), (tabL_b0, tabL_b1), dp_scale, "floor").reason == "BAD_TRANSITION"
    assert nl.contract_dp_directed_2x2((tab0_a0, tab0_a1), (), (tabL_b0, tabL_b1), dp_scale, "nearest").reason == "INVALID_ARGS"

    # --- 4c. Exact Port-Balanced Sperner & 3-SF Block Gluing (ErdosSzemerediC49a) ---
    h11 = nl.build_h11_masks()
    assert len(h11) == 121
    assert nl.verify_sperner_masks(h11)[0]
    assert nl.verify_sunflower3_free_masks(h11)[0]
    p0_h11 = sum(1 for x in h11 if (x & 1) == 0)
    p1_h11 = sum(1 for x in h11 if (x & 1) == 1)
    assert (p0_h11, p1_h11) == (46, 75)

    # Glue canonical U_8 (27 sets, 8 bits) at port 2 with H_11 (121 sets, 11 bits) + lifted-core E_2
    e2_extra = (75, 113, 147, 169, 226)
    glued = nl.glue_sperner_sf3_blocks(
        base_masks=nl.U8_MASKS,
        base_bits=8,
        base_port=2,
        aux_masks=h11,
        aux_bits=11,
        aux_port=0,
        extra_masks=e2_extra,
        chain_port0=0,
        chain_port1=1,
        verify_glued=True,
    )
    assert glued.certified and glued.reason == "CERTIFIED"
    assert glued.total_bits == 17
    assert glued.extra_count == 5
    assert glued.total_count == glued.main_count + 5
    pc = glued.port_counts
    assert pc[0][0] + pc[0][1] + pc[1][0] + pc[1][1] == glued.total_count

    # Negative controls for glue_sperner_sf3_blocks:
    bad_extra_port = nl.glue_sperner_sf3_blocks(
        nl.U8_MASKS, 8, 2, h11, 11, 0, extra_masks=(1 << 2,),
    )
    assert not bad_extra_port.certified and bad_extra_port.reason == "INVALID_EXTRA_MASK"

    bad_extra_sperner = nl.glue_sperner_sf3_blocks(
        nl.U8_MASKS, 8, 2, h11, 11, 0, extra_masks=(0,),
    )
    assert not bad_extra_sperner.certified and bad_extra_sperner.reason == "GLUED_NOT_SPERNER"

    bad_base_sf3 = nl.glue_sperner_sf3_blocks(
        (1, 2, 4), 4, 3, (1, 2), 2, 0,
    )
    assert not bad_base_sf3.certified and bad_base_sf3.reason == "BASE_NOT_SPERNER_SF3"

    print(
        "[PASS] Suite 4 (Zero-Float AST Audit + 3 Remaining zcmath Transfers): "
        "0 floats, 0 `/`; certify_krawczyk_chain (4-box), verify_closed_walk_sync + "
        f"contract_dp_directed_2x2 (floor<=exact<=ceil), glue_sperner_sf3_blocks "
        f"(U8 x H11 + E2 = {glued.total_count} sets on 17 bits) + all negative controls PASS"
    )


def main() -> int:
    cc = find_primary_cc()
    suite_1_lean4_cert()
    suite_2_header_hygiene(cc)
    suite_3_c11_builds_and_runs(cc)
    suite_4_zcmath_transfers()
    print("[ALL PASS] Wave 6 Pillar 4 (Clifford MUB + E8-240 + RM(1,3) + Hamming + MoR + zcmath) verified end-to-end")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
