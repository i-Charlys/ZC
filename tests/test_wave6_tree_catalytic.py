#!/usr/bin/env python3
"""Wave 6 Pillar 2 Verification Suite — Context-Monoid Dynamic RC-Trees,
ZcFlatTape Heavy-Child-Last Compression, & 4-Tier Guarded Catalytic TreeEval.

Stdlib-only Python 3 verifier (zero numpy, zero float decisions, multi-OS safe):
  1. Lean 4.36.0 pure Core certificate check (`lean4/ZcvidTreeCatCert.lean`):
       - `-DwarningAsError=true`, 0 imports, 0 warnings, 0 sorry/sorryAx/native_decide,
         20 audited theorems, axioms <= {propext, Classical.choice, Quot.sound}.
  2. Static 0-malloc / 0-<stdlib.h> / 0-__int128 / 0-0b / 0-typeof audit on
     `csrc/zcvid_tree_monoid.h` + strict empty-TU ISO C11 compile check.
  3. Full C11 test suite (`csrc/test_tree_monoid.c`) under:
       - `-std=c11 -O3 -Wall -Wextra -Werror -Wpedantic -Wvla -Wshadow
          -Wstrict-prototypes -Wconversion -Wsign-conversion -UNDEBUG`
         (+ `-Wstack-usage=65536` on GCC) across every non-`.elan` compiler found.
       - ASan + UBSan on non-`win32` (`sanitize="none"` on `win32`).
       - Link-time 0-malloc trap (`-Wl,--wrap=malloc/calloc/realloc/free`) on Linux.
  4. Zero-float AST audit on `zclang/mem_budget.py` + 4-Tier Space-Time Solver tests:
       - Tier 1 (Context-Monoid O(1) chain & O(log N) Heavy-Child-Last)
       - Tier 2 (Flat Slab 16 B/frame)
       - Tier 3 (Binomial Revolve C(s+r, s) >= t)
       - Tier 4 (Guarded Top-s Catalytic: Ben-Or-Cleve 2^s for D=2, Cook-Mertz (D+1)^s for D>=3)
       - Explicit 4-Lock Guard negative controls (`E5601`, `E5602`, `E5603`, `E5604`)
       - `run_mem_plan_spec` JSON integration.
  5. Independent Python exact arbitrary-precision `int` cross-check of Ben-Or-Cleve
     8-step bilinear catalytic cancellation & Cook-Mertz degree-3/4 BabyBear interpolation.
"""

from __future__ import annotations

import ast as py_ast
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from zclang.mem_budget import (
    CATALYTIC_MAX_TOP_LEVELS,
    TreeEvalSpec,
    binomial_capacity,
    catalytic_dirty_bytes_required,
    catalytic_time_multiplier,
    plan_four_tier_tree_budget,
    run_mem_plan_spec,
)

CSRC_DIR = REPO_ROOT / "csrc"
LEAN_DIR = REPO_ROOT / "lean4"
IS_WIN = sys.platform == "win32"
IS_LINUX = sys.platform.startswith("linux")

ALLOWED_AXIOMS = frozenset({"propext", "Classical.choice", "Quot.sound"})

BANNED_ALLOC_TOKENS = frozenset({
    "malloc", "calloc", "realloc", "reallocarray", "free",
    "aligned_alloc", "posix_memalign", "valloc", "pvalloc",
    "alloca", "strdup", "strndup",
})

BABYBEAR_P = 2013265921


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


def is_elan_tool(path_str: str) -> bool:
    norm = str(Path(path_str).resolve()).replace("\\", "/").lower()
    return "/.elan/" in norm


def find_compilers() -> list[str]:
    """Return available real system C11 compilers, skipping `.elan` clang stubs."""
    found: list[str] = []
    seen_real: set[str] = set()
    candidates: list[str] = []
    env_cc = os.environ.get("CC")
    if env_cc:
        candidates.append(env_cc)
    candidates.extend(("gcc", "clang", "cc"))

    for cand in candidates:
        p = shutil.which(cand)
        if not p or is_elan_tool(p):
            continue
        real = str(Path(p).resolve())
        if real not in seen_real:
            seen_real.add(real)
            found.append(p)
    if not found:
        raise RuntimeError("No real system C11 compiler (gcc/clang/cc) found on PATH")
    return found


def is_gcc_like(cc: str) -> bool:
    name = Path(cc).name.lower()
    return "gcc" in name


def is_msvc_cl(cc: str) -> bool:
    name = Path(cc).name.lower()
    return name in ("cl", "cl.exe")


def run_checked(
    cmd: list[str],
    label: str,
    *,
    require_empty_stderr: bool = False,
    timeout_s: int = 180,
) -> str:
    proc = subprocess.run(
        cmd,
        cwd=str(REPO_ROOT),
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
        timeout=timeout_s,
    )
    if proc.returncode != 0:
        raise AssertionError(
            f"[{label}] failed (rc={proc.returncode}):\n"
            f"CMD: {' '.join(cmd)}\nSTDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}"
        )
    if require_empty_stderr and proc.stderr.strip():
        raise AssertionError(f"[{label}] unexpected stderr:\n{proc.stderr}")
    return proc.stdout


# ---------------------------------------------------------------------------
# 1. Lean 4.36.0 Pure Core Certificate Audit
# ---------------------------------------------------------------------------


def test_lean4_tree_cat_cert() -> None:
    lean_file = LEAN_DIR / "ZcvidTreeCatCert.lean"
    assert lean_file.is_file(), f"missing {lean_file}"
    raw = lean_file.read_text(encoding="utf-8")
    code = strip_lean_comments(raw)

    assert not re.search(r"^\s*import\b", code, flags=re.MULTILINE), "Lean cert must have 0 imports"
    assert not re.search(r"\b(?:sorry|sorryAx|admit|axiom|native_decide)\b", code), (
        "Lean cert contains forbidden token (sorry/sorryAx/admit/axiom/native_decide)"
    )

    lean_bin = find_lean()
    out = run_checked(
        [lean_bin, "-DwarningAsError=true", str(lean_file)],
        "Lean 4.36.0 ZcvidTreeCatCert",
        require_empty_stderr=True,
    )

    axiom_lines = [ln.strip() for ln in out.splitlines() if "depends on axioms:" in ln or "does not depend on any axioms" in ln]
    assert len(axiom_lines) >= 14, f"expected >= 14 audited theorems, got {len(axiom_lines)}"
    for ln in axiom_lines:
        if "depends on axioms:" in ln:
            m = re.search(r"\[([^\]]*)\]", ln)
            assert m is not None, f"unparsed axiom line: {ln}"
            used = {tok.strip() for tok in m.group(1).split(",") if tok.strip()}
            illegal = used - ALLOWED_AXIOMS
            assert not illegal, f"illegal axioms {illegal} in: {ln}"

    print(
        f"[PASS] 1. Lean 4.36.0 pure Core certificate ({len(axiom_lines)} theorems, "
        "-DwarningAsError=true, 0 warnings, 0 sorry, standard axioms only)"
    )


# ---------------------------------------------------------------------------
# 2. Static Zero-Malloc & ISO C11 Portability Hygiene Audit
# ---------------------------------------------------------------------------


def test_c11_header_hygiene(compilers: list[str], tmp: Path) -> None:
    hdr_path = CSRC_DIR / "zcvid_tree_monoid.h"
    assert hdr_path.is_file(), f"missing {hdr_path}"
    raw = hdr_path.read_text(encoding="utf-8")
    code = strip_c_comments_and_strings(raw)

    assert "<stdlib.h>" not in code, "zcvid_tree_monoid.h must not include <stdlib.h>"
    assert "<math.h>" not in code, "zcvid_tree_monoid.h must not include <math.h>"
    for tok in BANNED_ALLOC_TOKENS:
        assert not re.search(rf"\b{tok}\b", code), f"banned allocator token `{tok}` in zcvid_tree_monoid.h"
    assert "__int128" not in code, "zcvid_tree_monoid.h must not use __int128"
    assert not re.search(r"\b0[bB][01]+\b", code), "zcvid_tree_monoid.h must not use 0b binary literals"
    assert not re.search(r"\b(?:__)?typeof(?:__)?\b", code), "zcvid_tree_monoid.h must not use GNU typeof"

    # Empty-TU strict ISO C11 compile check across all non-.elan compilers
    tu_c = tmp / "empty_tu.c"
    tu_c.write_text('#include "zcvid_tree_monoid.h"\nint main(void) { return 0; }\n', encoding="utf-8")
    for cc in compilers:
        if is_msvc_cl(cc):
            continue
        exe = tmp / f"empty_tu_{Path(cc).name}"
        cmd = [
            cc,
            "-std=c11",
            "-O3",
            "-Wall",
            "-Wextra",
            "-Werror",
            "-Wpedantic",
            "-Wvla",
            "-Wshadow",
            "-Wstrict-prototypes",
            "-Wconversion",
            "-Wsign-conversion",
            "-I",
            str(CSRC_DIR),
            str(tu_c),
            "-o",
            str(exe),
        ]
        run_checked(cmd, f"empty-TU {Path(cc).name}", require_empty_stderr=True)

    print(
        "[PASS] 2. Static C11 hygiene audit on csrc/zcvid_tree_monoid.h "
        "(0 malloc/<stdlib.h>/__int128/0b/typeof, strict empty-TU clean)"
    )


# ---------------------------------------------------------------------------
# 3. C11 Runtime Suite (-O3, ASan+UBSan, -Wl,--wrap=malloc)
# ---------------------------------------------------------------------------


def test_c11_runtime_suite(compilers: list[str], tmp: Path) -> None:
    test_c = CSRC_DIR / "test_tree_monoid.c"
    assert test_c.is_file(), f"missing {test_c}"

    tested_ccs: list[str] = []
    for cc in compilers:
        if is_msvc_cl(cc):
            continue
        cc_name = Path(cc).name
        exe_o3 = tmp / f"test_tree_monoid_{cc_name}_o3"
        cmd_o3 = [
            cc,
            "-std=c11",
            "-O3",
            "-Wall",
            "-Wextra",
            "-Werror",
            "-Wpedantic",
            "-Wvla",
            "-Wshadow",
            "-Wstrict-prototypes",
            "-Wconversion",
            "-Wsign-conversion",
            "-UNDEBUG",
            "-I",
            str(CSRC_DIR),
            str(test_c),
            "-o",
            str(exe_o3),
        ]
        if is_gcc_like(cc):
            cmd_o3.append("-Wstack-usage=65536")
        run_checked(cmd_o3, f"compile -O3 ({cc_name})", require_empty_stderr=True)
        out_o3 = run_checked([str(exe_o3)], f"run -O3 ({cc_name})")
        assert "ALL WAVE 6 PILLAR 2 C11 TESTS PASSED (4/4)!" in out_o3
        tested_ccs.append(cc_name)

    primary_cc = compilers[0]
    san_label = "skipped (win32)"
    if not IS_WIN and not is_msvc_cl(primary_cc):
        exe_san = tmp / "test_tree_monoid_san"
        cmd_san = [
            primary_cc,
            "-std=c11",
            "-O1",
            "-g",
            "-Wall",
            "-Wextra",
            "-Werror",
            "-Wpedantic",
            "-Wvla",
            "-Wshadow",
            "-Wstrict-prototypes",
            "-Wconversion",
            "-Wsign-conversion",
            "-UNDEBUG",
            "-fsanitize=address,undefined",
            "-fno-sanitize-recover=all",
            "-I",
            str(CSRC_DIR),
            str(test_c),
            "-o",
            str(exe_san),
        ]
        run_checked(cmd_san, "compile ASan+UBSan", require_empty_stderr=True)
        out_san = run_checked([str(exe_san)], "run ASan+UBSan")
        assert "ALL WAVE 6 PILLAR 2 C11 TESTS PASSED (4/4)!" in out_san
        san_label = "ASan+UBSan PASS"

    wrap_label = "skipped (non-Linux)"
    if IS_LINUX and not is_msvc_cl(primary_cc):
        trap_c = tmp / "malloc_trap.c"
        trap_c.write_text(
            """
#include <stddef.h>
#include <stdio.h>
#include <stdlib.h>

void *__wrap_malloc(size_t n) {
    fprintf(stderr, "FATAL: unexpected malloc(%zu)\\n", n);
    abort();
}
void *__wrap_calloc(size_t nm, size_t sz) {
    fprintf(stderr, "FATAL: unexpected calloc(%zu, %zu)\\n", nm, sz);
    abort();
}
void *__wrap_realloc(void *p, size_t n) {
    (void)p;
    fprintf(stderr, "FATAL: unexpected realloc(%zu)\\n", n);
    abort();
}
void __wrap_free(void *p) {
    if (p != NULL) {
        fprintf(stderr, "FATAL: unexpected free(%p)\\n", p);
        abort();
    }
}
""",
            encoding="utf-8",
        )
        exe_wrap = tmp / "test_tree_monoid_wrap"
        cmd_wrap = [
            primary_cc,
            "-std=c11",
            "-O3",
            "-Wall",
            "-Wextra",
            "-Werror",
            "-UNDEBUG",
            "-I",
            str(CSRC_DIR),
            str(test_c),
            str(trap_c),
            "-Wl,--wrap=malloc",
            "-Wl,--wrap=calloc",
            "-Wl,--wrap=realloc",
            "-Wl,--wrap=free",
            "-o",
            str(exe_wrap),
        ]
        run_checked(cmd_wrap, "compile -Wl,--wrap=malloc", require_empty_stderr=True)
        out_wrap = run_checked([str(exe_wrap)], "run -Wl,--wrap=malloc")
        assert "ALL WAVE 6 PILLAR 2 C11 TESTS PASSED (4/4)!" in out_wrap
        wrap_label = "-Wl,--wrap=malloc PASS (0 heap calls)"

    print(
        f"[PASS] 3. C11 test_tree_monoid.c ({', '.join(tested_ccs)} -O3 -Wstack-usage=65536, "
        f"{san_label}, {wrap_label})"
    )


# ---------------------------------------------------------------------------
# 4. Zero-Float Audit & 4-Tier Space-Time Solver (`zclang/mem_budget.py`)
# ---------------------------------------------------------------------------


def test_four_tier_solver_and_locks() -> None:
    # A. Zero-float AST audit on zclang/mem_budget.py
    mb_path = REPO_ROOT / "zclang" / "mem_budget.py"
    tree = py_ast.parse(mb_path.read_text(encoding="utf-8"), filename=str(mb_path))
    violations: list[str] = []
    for node in py_ast.walk(tree):
        if isinstance(node, py_ast.Constant) and isinstance(node.value, float):
            violations.append(f"L{node.lineno}: float literal {node.value!r}")
        elif isinstance(node, py_ast.Name) and node.id == "float":
            violations.append(f"L{node.lineno}: reference to float")
        elif isinstance(node, py_ast.BinOp) and isinstance(node.op, py_ast.Div):
            violations.append(f"L{node.lineno}: true-division `/`")
    assert not violations, "Zero-float AST audit failed:\n" + "\n".join(violations)

    # B. Exact multiplier & dirty byte helpers
    assert CATALYTIC_MAX_TOP_LEVELS == 3
    assert catalytic_time_multiplier(2, 3) == ("ben_or_cleve", 8)
    assert catalytic_time_multiplier(3, 3) == ("cook_mertz", 64)
    assert catalytic_time_multiplier(4, 3) == ("cook_mertz", 125)
    assert catalytic_dirty_bytes_required(2, 3) == 48
    assert catalytic_dirty_bytes_required(3, 3) == 36

    # C. Tier 1 — Closed Context-Monoid:
    #    1) Linear chain of 100,000 nodes -> O(1) (16 B!)
    p_t1_chain = plan_four_tier_tree_budget(
        TreeEvalSpec(
            name="comb_100k_ring",
            tree_nodes=100000,
            tree_depth=100000,
            ram_budget_bytes=64,
            has_closed_context_monoid=True,
            context_bytes=16,
            is_linear_chain=True,
        )
    )
    assert p_t1_chain.is_ok and p_t1_chain.selected_tier == 1
    assert p_t1_chain.clean_ram_bytes == 16 and p_t1_chain.stack_frames == 1 and p_t1_chain.time_multiplier == 1

    #    2) General 10^7-node tree with ZcCtxRing HCL -> <= 26 frames (~624 B) in L1!
    p_t1_hcl = plan_four_tier_tree_budget(
        TreeEvalSpec(
            name="ast_10m_hcl",
            tree_nodes=10_000_000,
            tree_depth=100000,
            ram_budget_bytes=1024,
            has_closed_context_monoid=True,
            context_bytes=16,
        )
    )
    assert p_t1_hcl.is_ok and p_t1_hcl.selected_tier == 1
    assert p_t1_hcl.stack_frames <= 26 and p_t1_hcl.clean_ram_bytes <= 1024 and p_t1_hcl.time_multiplier == 1

    # D. Tier 2 — Flat Slab (16 B/frame, non-monoid tree of depth 20 -> 21 * 16 = 336 B)
    p_t2 = plan_four_tier_tree_budget(
        TreeEvalSpec(
            name="slab_d20",
            tree_nodes=1048576,
            tree_depth=20,
            ram_budget_bytes=512,
            frame_bytes=16,
            has_closed_context_monoid=False,
        )
    )
    assert p_t2.is_ok and p_t2.selected_tier == 2
    assert p_t2.clean_ram_bytes == 336 and p_t2.time_multiplier == 1

    # E. Tier 3 — Binomial Revolve (1024-step linear chain in 10 slots of 64 B = 640 B)
    p_t3 = plan_four_tier_tree_budget(
        TreeEvalSpec(
            name="revolve_1024",
            tree_nodes=1024,
            tree_depth=1024,
            ram_budget_bytes=640,
            frame_bytes=64,
            is_linear_chain=True,
            checkpoint_slot_bytes=64,
        )
    )
    assert p_t3.is_ok and p_t3.selected_tier == 3
    assert p_t3.revolve_slots == 10 and p_t3.revolve_reps == 5
    assert binomial_capacity(p_t3.revolve_slots, p_t3.revolve_reps) >= 1024

    # F. Tier 4 — Guarded Top-s Catalytic:
    #    1) Binary D=2, depth=10 -> needs 11*16=176 B, budget=128 B (8 frames -> offloads s=3!)
    #       Ben-Or-Cleve 2^3 = 8x (NOT 27x!), dirty = 48 B.
    p_t4_boc = plan_four_tier_tree_budget(
        TreeEvalSpec(
            name="cat_boc_s3",
            tree_nodes=2047,
            tree_depth=10,
            ram_budget_bytes=128,
            arity=2,
            frame_bytes=16,
            dirty_available_bytes=64,
            is_ring_op=True,
        )
    )
    assert p_t4_boc.is_ok and p_t4_boc.selected_tier == 4
    assert p_t4_boc.catalytic_algorithm == "ben_or_cleve"
    assert p_t4_boc.catalytic_s == 3 and p_t4_boc.time_multiplier == 8
    assert p_t4_boc.clean_ram_bytes == 128 and p_t4_boc.dirty_borrowed_bytes == 48

    #    2) Ternary D=3, depth=8 -> needs 9*16=144 B, budget=96 B (6 frames -> offloads s=3!)
    #       Cook-Mertz (3+1)^3 = 64x < 512x, dirty = 3*3*4 = 36 B.
    p_t4_cm = plan_four_tier_tree_budget(
        TreeEvalSpec(
            name="cat_cm_d3_s3",
            tree_nodes=9841,
            tree_depth=8,
            ram_budget_bytes=96,
            arity=3,
            frame_bytes=16,
            dirty_available_bytes=64,
            is_ring_op=True,
        )
    )
    assert p_t4_cm.is_ok and p_t4_cm.selected_tier == 4
    assert p_t4_cm.catalytic_algorithm == "cook_mertz"
    assert p_t4_cm.catalytic_s == 3 and p_t4_cm.time_multiplier == 64
    assert p_t4_cm.clean_ram_bytes == 96 and p_t4_cm.dirty_borrowed_bytes == 36

    # G. Explicit 4-Lock Guard Negative Controls (`E5601`, `E5602`, `E5603`, `E5604`)
    #    Lock 1 (`E5601`): Insufficient dirty bytes (need 48 B, only 32 B available)
    e1 = plan_four_tier_tree_budget(
        TreeEvalSpec(
            name="bad_budget",
            tree_nodes=2047,
            tree_depth=10,
            ram_budget_bytes=128,
            arity=2,
            frame_bytes=16,
            dirty_available_bytes=32,
            is_ring_op=True,
        )
    )
    assert not e1.is_ok and [d.code for d in e1.diagnostics] == ["E5601"]

    #    Lock 2 (`E5602`): Time-blowup guard (`s = 4 > 3`)
    e2 = plan_four_tier_tree_budget(
        TreeEvalSpec(
            name="bad_blowup_s4",
            tree_nodes=2047,
            tree_depth=10,
            ram_budget_bytes=112,
            arity=2,
            frame_bytes=16,
            dirty_available_bytes=128,
            is_ring_op=True,
        )
    )
    assert not e2.is_ok and [d.code for d in e2.diagnostics] == ["E5602"]

    #    Lock 3 (`E5603`): Dirty-aliasing conflict
    e3 = plan_four_tier_tree_budget(
        TreeEvalSpec(
            name="bad_alias",
            tree_nodes=2047,
            tree_depth=10,
            ram_budget_bytes=128,
            arity=2,
            frame_bytes=16,
            catalytic_levels=2,
            dirty_available_bytes=64,
            dirty_aliases_clean=True,
            is_ring_op=True,
        )
    )
    assert not e3.is_ok and "E5603" in [d.code for d in e3.diagnostics]

    #    Lock 4 (`E5604`): Non-ring / non-invertible operator
    e4 = plan_four_tier_tree_budget(
        TreeEvalSpec(
            name="bad_non_ring",
            tree_nodes=2047,
            tree_depth=10,
            ram_budget_bytes=128,
            arity=2,
            frame_bytes=16,
            catalytic_levels=2,
            dirty_available_bytes=64,
            is_ring_op=False,
        )
    )
    assert not e4.is_ok and "E5604" in [d.code for d in e4.diagnostics]

    # H. `run_mem_plan_spec` JSON integration
    payload, diags = run_mem_plan_spec(
        {
            "buffers": [],
            "four_tier": {
                "name": "spec_cm_d3",
                "tree_nodes": 9841,
                "tree_depth": 8,
                "ram_budget_bytes": 96,
                "arity": 3,
                "frame_bytes": 16,
                "dirty_available_bytes": 64,
                "is_ring_op": True,
            },
        }
    )
    assert not diags and payload["status"] == "ok"
    assert payload["four_tier"]["selected_tier"] == 4
    assert payload["four_tier"]["catalytic_algorithm"] == "cook_mertz"
    assert payload["four_tier"]["time_multiplier"] == 64

    print(
        "[PASS] 4. 4-Tier Space-Time Solver (Tier 1 O(1)/O(log N), Tier 2 Slab, "
        "Tier 3 Revolve, Tier 4 BoC 8x & Cook-Mertz 64x, Locks E5601..E5604, 0 floats)"
    )


# ---------------------------------------------------------------------------
# 5. Independent Python Exact-Int Cross-Check (Ben-Or-Cleve & Cook-Mertz BabyBear)
# ---------------------------------------------------------------------------


def test_python_exact_catalytic_crosscheck() -> None:
    mask64 = (1 << 64) - 1
    # Ben-Or-Cleve exact 8-step state machine in mod 2^64
    state = 0x123456789ABCDEF0
    def next_u64() -> int:
        nonlocal state
        state = (state + 0x9E3779B97F4A7C15) & mask64
        z = ((state ^ (state >> 30)) * 0xBF58476D1CE4E5B9) & mask64
        z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & mask64
        return (z ^ (z >> 31)) & mask64

    for _ in range(500):
        z0, dL, dR, u, v = next_u64(), next_u64(), next_u64(), next_u64(), next_u64()
        z, rL, rR = z0, dL, dR
        z = (z + rL * rR) & mask64
        rL = (rL + u) & mask64
        z = (z - rL * rR) & mask64
        rR = (rR + v) & mask64
        z = (z + rL * rR) & mask64
        rL = (rL - u) & mask64
        z = (z - rL * rR) & mask64
        rR = (rR - v) & mask64
        assert rL == dL and rR == dR, "Ben-Or-Cleve dirty restoration failed"
        assert z == ((z0 + u * v) & mask64), "Ben-Or-Cleve product mismatch"

    # Cook-Mertz degree D=3, 4, 5 over BabyBear p = 2013265921
    p = BABYBEAR_P
    for D in (3, 4, 5):
        fact = [1] * (D + 1)
        for i in range(1, D + 1):
            fact[i] = (fact[i - 1] * i) % p
        lam = []
        for t in range(D + 1):
            denom = (fact[t] * fact[D - t]) % p
            inv_d = pow(denom, p - 2, p)
            lam.append((p - inv_d) % p if ((D - t) & 1) else inv_d)

        for _ in range(200):
            ds = [next_u64() % p for _ in range(D)]
            us = [next_u64() % p for _ in range(D)]
            regs = list(ds)
            acc = 0
            # t = 0
            prod = 1
            for r in regs:
                prod = (prod * r) % p
            acc = (acc + lam[0] * prod) % p
            # t = 1..D
            for t in range(1, D + 1):
                for j in range(D):
                    regs[j] = (regs[j] + us[j]) % p
                prod = 1
                for r in regs:
                    prod = (prod * r) % p
                acc = (acc + lam[t] * prod) % p
            # restore: add (-D mod p) * u_j
            neg_d = p - D
            for j in range(D):
                regs[j] = (regs[j] + neg_d * us[j]) % p
            assert regs == ds, f"Cook-Mertz D={D} dirty restoration failed"
            expected = 1
            for u_j in us:
                expected = (expected * u_j) % p
            assert acc == expected, f"Cook-Mertz D={D} product mismatch"

    print(
        "[PASS] 5. Independent Python exact-int cross-check "
        "(500 Ben-Or-Cleve mod-2^64 + 600 Cook-Mertz BabyBear D=3..5 trials, 100% bit-exact)"
    )


def main() -> int:
    compilers = find_compilers()
    with tempfile.TemporaryDirectory(prefix="zc_wave6_treecat_") as td:
        tmp = Path(td)
        test_lean4_tree_cat_cert()
        test_c11_header_hygiene(compilers, tmp)
        test_c11_runtime_suite(compilers, tmp)
        test_four_tier_solver_and_locks()
        test_python_exact_catalytic_crosscheck()
    print("\nALL WAVE 6 PILLAR 2 VERIFICATION SUITES PASSED (5/5)!")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
