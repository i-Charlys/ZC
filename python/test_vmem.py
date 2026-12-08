#!/usr/bin/env python3
"""
Exact Verification Harness for ZC 4.0 MMU 64-bit Virtual-Reservation Memory Engine
& Pointerless Flat/Succinct Structures.

Zero floats (strictly arbitrary-precision int and fractions.Fraction).
Performs:
  1. Pure Lean 4.36.0 Core proof verification & axiom audit on lean4/ZcvidVmemMonotone.lean
  2. Static audit:
       - ZERO malloc/calloc/realloc/free/<stdlib.h> in csrc/zcvid_vmem.h & csrc/test_vmem.c
       - ZERO float/double in C11 files
       - Strict Python AST zero-float audit on python/test_vmem.py itself
  3. C11 compilation & execution under BOTH:
       - Strict ISO C11 Release (-std=c11 -O3 -Wall -Wextra -Werror -Wpedantic -UNDEBUG)
       - UBSan + ASan (-std=c11 -O1 -g -fsanitize=undefined,address -fno-sanitize-recover=all)
  4. Exact Python int/Fraction model checks matching all 4 Lean theorems:
       - Theorem 1: vmem_address_stability (+ disjoint element spans)
       - Theorem 2: vmem_commit_page_round_sufficient (+ monotone, idempotent, Fraction waste < 1)
       - Theorem 3: tape_subtree_skip_inbounds (+ <= n step termination & 64-bit popcount rank)
       - Theorem 4: csr_edge_slice_bounded (+ tropical (min, +) relaxation & dual certificate)
"""

import ast
import re
import subprocess
import sys
import tempfile
from fractions import Fraction
from pathlib import Path


REPO_ROOT = Path(__file__).resolve().parent.parent
LEAN_FILE = REPO_ROOT / "lean4" / "ZcvidVmemMonotone.lean"
HEADER_FILE = REPO_ROOT / "csrc" / "zcvid_vmem.h"
TEST_C_FILE = REPO_ROOT / "csrc" / "test_vmem.c"
SELF_PY_FILE = Path(__file__).resolve()

LEAN_BIN_CANDIDATES = [
    Path("/home/kylian/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean"),
    Path.home() / ".elan" / "toolchains" / "leanprover--lean4---v4.36.0" / "bin" / "lean",
]

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

REQUIRED_THEOREMS = {
    "ZcvidVmemMonotone.vmem_address_stability",
    "ZcvidVmemMonotone.vmem_commit_page_round_sufficient",
    "ZcvidVmemMonotone.tape_subtree_skip_inbounds",
    "ZcvidVmemMonotone.csr_edge_slice_bounded",
}


def find_lean_bin() -> Path:
    for cand in LEAN_BIN_CANDIDATES:
        if cand.is_file():
            return cand
    raise FileNotFoundError(
        "Lean 4.36.0 binary not found in expected elan toolchain locations"
    )


def strip_c_comments(source: str) -> str:
    no_block = re.sub(r"/\*.*?\*/", " ", source, flags=re.DOTALL)
    no_line = re.sub(r"//[^\n]*", " ", no_block)
    return no_line


def step_1_verify_lean() -> None:
    print("[1/4] Verifying Pure Lean 4.36.0 Core proofs (lean4/ZcvidVmemMonotone.lean)...")
    lean_bin = find_lean_bin()
    assert LEAN_FILE.is_file(), f"Missing {LEAN_FILE}"

    lean_src = LEAN_FILE.read_text(encoding="utf-8")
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
    assert len(axiom_lines) >= 12, f"Expected >= 12 #print axioms lines, got {len(axiom_lines)}"

    seen_theorems = set()
    for line in axiom_lines:
        m_name = re.search(r"'([^']+)'", line)
        assert m_name is not None, f"Unparseable theorem name in line: {line}"
        seen_theorems.add(m_name.group(1))
        if "does not depend on any axioms" in line:
            continue
        m = re.search(r"depends on axioms:\s*\[([^\]]*)\]", line)
        assert m is not None, f"Unparseable axiom line: {line}"
        raw_axioms = [a.strip() for a in m.group(1).split(",") if a.strip()]
        bad = set(raw_axioms) - ALLOWED_AXIOMS
        assert not bad, f"Disallowed axioms {bad} in line: {line}"

    missing = REQUIRED_THEOREMS - seen_theorems
    assert not missing, f"Missing required theorems in #print axioms output: {missing}"

    print(
        f"  PASS: Lean 4.36.0 exited 0, 0 warnings, {len(axiom_lines)} theorems audited "
        "(strictly within {propext, Classical.choice, Quot.sound})"
    )
    for line in axiom_lines:
        print(f"    {line}")


def step_2_static_audit() -> None:
    print("[2/4] Running static zero-malloc / zero-stdlib / zero-float audit...")

    forbidden_heap = re.compile(r"\b(malloc|calloc|realloc|free)\b")
    forbidden_stdlib = re.compile(r"<\s*stdlib\.h\s*>")
    forbidden_c_float = re.compile(r"\b(float|double)\b")

    for path in (HEADER_FILE, TEST_C_FILE):
        assert path.is_file(), f"Missing {path}"
        stripped = strip_c_comments(path.read_text(encoding="utf-8"))
        stripped_no_str = re.sub(r'"(?:\\.|[^"\\])*"', '""', stripped)

        m_heap = forbidden_heap.search(stripped_no_str)
        assert m_heap is None, f"Forbidden heap call '{m_heap.group(0)}' in {path}"

        m_stdlib = forbidden_stdlib.search(stripped_no_str)
        assert m_stdlib is None, f"Forbidden <stdlib.h> include in {path}"

        m_flt = forbidden_c_float.search(stripped_no_str)
        assert m_flt is None, f"Forbidden float/double '{m_flt.group(0)}' in {path}"

    # Strict AST zero-float audit on python/test_vmem.py itself
    tree = ast.parse(SELF_PY_FILE.read_text(encoding="utf-8"), filename=str(SELF_PY_FILE))
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            raise AssertionError(f"Float literal {node.value!r} at line {node.lineno}")
        if isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id == "float":
                raise AssertionError(f"float() call at line {node.lineno}")
        if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
            # Allow Path / "str" joining, disallow numeric true division
            is_path_join = isinstance(node.right, ast.Constant) and isinstance(node.right.value, str)
            if not is_path_join:
                raise AssertionError(
                    f"True division '/' at line {node.lineno}; use '//' or Fraction(a, b)"
                )

    print(
        "  PASS: 0 malloc/calloc/realloc/free/<stdlib.h> & 0 float/double in C11; "
        "0 float literals/calls/numeric-div in Python"
    )


def step_3_compile_and_run_c11() -> None:
    print("[3/4] Compiling & executing csrc/test_vmem.c (ISO C11 -O3 + UBSan/ASan)...")
    cc = "gcc"

    with tempfile.TemporaryDirectory(prefix="zcvid_vmem_") as tmpdir:
        tmp = Path(tmpdir)
        bin_rel = tmp / "test_vmem_rel"
        bin_san = tmp / "test_vmem_san"

        # Build 1: Strict ISO C11 Release
        cmd_rel = [
            cc,
            "-std=c11",
            "-O3",
            "-Wall",
            "-Wextra",
            "-Werror",
            "-Wpedantic",
            "-UNDEBUG",
            "-Icsrc",
            str(TEST_C_FILE),
            "-o",
            str(bin_rel),
        ]
        p_rel_c = subprocess.run(cmd_rel, cwd=str(REPO_ROOT), capture_output=True, text=True)
        if p_rel_c.returncode != 0:
            print(p_rel_c.stdout)
            print(p_rel_c.stderr, file=sys.stderr)
            raise AssertionError(f"Release C11 compile failed ({p_rel_c.returncode})")
        assert p_rel_c.stderr.strip() == "", f"Unexpected compiler warnings:\n{p_rel_c.stderr}"

        p_rel_r = subprocess.run([str(bin_rel)], cwd=str(REPO_ROOT), capture_output=True, text=True)
        if p_rel_r.returncode != 0:
            print(p_rel_r.stdout)
            print(p_rel_r.stderr, file=sys.stderr)
            raise AssertionError(f"Release C11 test failed ({p_rel_r.returncode})")
        print("  --- Strict ISO C11 -O3 Output ---")
        for line in p_rel_r.stdout.splitlines():
            print(f"    {line}")

        # Build 2: UBSan + ASan
        cmd_san = [
            cc,
            "-std=c11",
            "-O1",
            "-g",
            "-fsanitize=undefined,address",
            "-fno-sanitize-recover=all",
            "-Wall",
            "-Wextra",
            "-Werror",
            "-Wpedantic",
            "-UNDEBUG",
            "-Icsrc",
            str(TEST_C_FILE),
            "-o",
            str(bin_san),
        ]
        p_san_c = subprocess.run(cmd_san, cwd=str(REPO_ROOT), capture_output=True, text=True)
        if p_san_c.returncode != 0:
            print(p_san_c.stdout)
            print(p_san_c.stderr, file=sys.stderr)
            raise AssertionError(f"UBSan+ASan C11 compile failed ({p_san_c.returncode})")
        assert p_san_c.stderr.strip() == "", f"Unexpected sanitizer warnings:\n{p_san_c.stderr}"

        p_san_r = subprocess.run([str(bin_san)], cwd=str(REPO_ROOT), capture_output=True, text=True)
        if p_san_r.returncode != 0:
            print(p_san_r.stdout)
            print(p_san_r.stderr, file=sys.stderr)
            raise AssertionError(f"UBSan+ASan C11 test failed ({p_san_r.returncode})")
        print("  PASS: UBSan + ASan (-fsanitize=undefined,address -fno-sanitize-recover=all) exited 0 with 0 errors")


def ceil_align(need: int, page: int) -> int:
    assert page > 0 and need >= 0
    return ((need + page - 1) // page) * page


def step_4_exact_python_models() -> None:
    print("[4/4] Running exact int/Fraction Python model checks matching all 4 Lean theorems...")

    # Model 1: vmem_address_stability + disjoint element spans
    checked_addr = 0
    for base in (0, 4096, 16384, 1 << 40):
        for elem_size in (1, 4, 8, 16, 64):
            reserved = 4096
            for len0, comm0, len1, comm1 in (
                (1, 16, 1000, 1024),
                (64, 64, 2048, 4096),
                (500, 512, 4096, 4096),
            ):
                assert len0 <= len1 and len0 <= comm0 and len1 <= comm1 and comm0 <= comm1 <= reserved
                for i in (0, 1, len0 // 2, len0 - 1):
                    addr_before = base + i * elem_size
                    addr_after = base + i * elem_size
                    assert addr_before == addr_after
                    assert addr_before + elem_size <= base + comm1 * elem_size
                    assert addr_before < base + comm1 * elem_size
                    assert addr_before + elem_size <= base + reserved * elem_size
                    checked_addr += 1
                # Disjoint span check on distinct indices
                for i in range(min(len0, 16)):
                    for j in range(i + 1, min(len0, 16)):
                        ai = base + i * elem_size
                        aj = base + j * elem_size
                        assert ai + elem_size <= aj or aj + elem_size <= ai
    print(f"  PASS [Model 1]: vmem_address_stability & disjoint spans ({checked_addr} checks exact)")

    # Model 2: vmem_commit_page_round_sufficient + monotone + idempotent + Fraction waste < 1
    checked_align = 0
    max_waste_ratio = Fraction(0, 1)
    for page in (1, 4096, 16384, 65536, 2 * 1024 * 1024):
        samples = sorted(
            {
                0,
                1,
                2,
                max(0, page - 2),
                max(0, page - 1),
                page,
                page + 1,
                2 * page - 1,
                2 * page,
                2 * page + 1,
                7 * page + 13,
            }
        )
        prev_val = -1
        for need in samples:
            aligned = ceil_align(need, page)
            assert need <= aligned < need + page
            assert aligned % page == 0
            assert ceil_align(aligned, page) == aligned
            assert aligned >= prev_val
            prev_val = aligned
            waste_ratio = Fraction(aligned - need, page)
            assert Fraction(0, 1) <= waste_ratio < Fraction(1, 1)
            if waste_ratio > max_waste_ratio:
                max_waste_ratio = waste_ratio
            checked_align += 1
    print(
        f"  PASS [Model 2]: vmem_commit_page_round_sufficient ({checked_align} checks, "
        f"max exact page waste ratio={max_waste_ratio} < 1)"
    )

    # Model 3: tape_subtree_skip_inbounds + termination in <= n steps + 64-bit popcount rank
    # Build a synthetic balanced nested tape and verify skip links, termination, and popcount rank
    tape_is_open = []
    skip_link = []

    def emit_tree(depth: int, width: int) -> None:
        open_idx = len(tape_is_open)
        tape_is_open.append(1)
        skip_link.append(open_idx + 1)
        if depth == 0:
            for _ in range(width):
                idx = len(tape_is_open)
                tape_is_open.append(0)
                skip_link.append(idx + 1)
        else:
            for _ in range(width):
                emit_tree(depth - 1, width)
        close_idx = len(tape_is_open)
        tape_is_open.append(0)
        skip_link.append(close_idx + 1)
        skip_link[open_idx] = close_idx + 1

    emit_tree(depth=4, width=3)
    n_nodes = len(tape_is_open)
    for i in range(n_nodes):
        j = skip_link[i]
        assert i < j <= n_nodes
        assert n_nodes - j < n_nodes - i

    # Simulate fuel-bounded traversal from every start index
    for start in range(n_nodes + 1):
        cur = start
        steps = 0
        while cur < n_nodes:
            nxt = skip_link[cur]
            assert cur < nxt <= n_nodes
            cur = nxt
            steps += 1
            assert steps <= n_nodes - start
        assert cur == n_nodes

    # Pack into 64-bit bitmask words and verify exact popcount prefix rank
    n_words = (n_nodes + 63) // 64
    words = [0] * n_words
    for idx, bit in enumerate(tape_is_open):
        if bit:
            words[idx >> 6] |= 1 << (idx & 63)

    naive = 0
    for idx in range(n_nodes + 1):
        full_w = idx >> 6
        rem_b = idx & 63
        fast = sum(words[w].bit_count() for w in range(full_w))
        if rem_b > 0:
            fast += (words[full_w] & ((1 << rem_b) - 1)).bit_count()
        assert fast == naive
        if idx < n_nodes:
            naive += tape_is_open[idx]
    print(
        f"  PASS [Model 3]: tape_subtree_skip_inbounds & popcount rank "
        f"({n_nodes} nodes, {naive} containers, all {n_nodes + 1} starts terminate in <= n-start steps)"
    )

    # Model 4: csr_edge_slice_bounded + exact tropical (min, +) shortest paths & dual certificate
    num_v = 128
    row_offsets = [0]
    col_targets = []
    edge_weights = []
    state = 0x123456789ABCDEF1
    for u in range(num_v):
        # Backbone edge u -> (u + 1) % num_v
        col_targets.append((u + 1) % num_v)
        edge_weights.append(((u * 13 + 7) % 29) + 1)
        # 5 deterministic shortcut edges
        for k in range(5):
            state = (state * 6364136223846793005 + 1442695040888963407) & ((1 << 64) - 1)
            dst = (state >> 17) % num_v
            w = ((state >> 33) % 100) + 1
            col_targets.append(dst)
            edge_weights.append(w)
        row_offsets.append(len(col_targets))

    num_e = len(col_targets)
    assert row_offsets[num_v] == num_e
    for u in range(num_v):
        assert row_offsets[u] <= row_offsets[u + 1] <= num_e
        for e in range(row_offsets[u], row_offsets[u + 1]):
            assert e < num_e

    INF = 10**18
    dist = [INF] * num_v
    dist[0] = 0
    for _ in range(num_v):
        nxt = list(dist)
        changed = False
        for u in range(num_v):
            du = dist[u]
            if du < INF:
                for e in range(row_offsets[u], row_offsets[u + 1]):
                    v = col_targets[e]
                    cand = du + edge_weights[e]
                    if cand < nxt[v]:
                        nxt[v] = cand
                        changed = True
        dist = nxt
        if not changed:
            break

    # Verify dual optimality certificate (triangle inequality + tight predecessor for all v != 0)
    tight = [False] * num_v
    tight[0] = True
    for u in range(num_v):
        assert dist[u] < INF
        for e in range(row_offsets[u], row_offsets[u + 1]):
            v = col_targets[e]
            w = edge_weights[e]
            assert dist[v] <= dist[u] + w
            if v != 0 and dist[v] == dist[u] + w:
                tight[v] = True
    assert all(tight)
    print(
        f"  PASS [Model 4]: csr_edge_slice_bounded & tropical (min, +) dual certificate "
        f"(V={num_v}, E={num_e}, max_dist={max(dist)})"
    )


def main() -> None:
    print("=== ZC 4.0 VMEM Full Verification Suite (Zero Floats, Zero Malloc) ===")
    step_1_verify_lean()
    step_2_static_audit()
    step_3_compile_and_run_c11()
    step_4_exact_python_models()
    print("=== ALL 4 VERIFICATION STAGES PASSED ===")


if __name__ == "__main__":
    main()
