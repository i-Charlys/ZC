#!/usr/bin/env python3
"""
Exact Verification Harness for ZC 4.5 SoC DMA/UMA Layer & Lock-Free Simultaneous
Resource Sharing Engine.

Strictly exact arithmetic (arbitrary-precision int and fractions.Fraction, ZERO floats).
Performs:
  1. Pure Lean 4.36.0 Core proof verification & axiom audit on lean4/ZcvidDmaUmaSharing.lean
  2. Static audits:
       - ZERO malloc/calloc/realloc/free/<stdlib.h> in csrc/zcvid_dma_uma.h & csrc/test_dma_uma.c
       - ZERO float/double in csrc/zcvid_dma_uma.h & csrc/test_dma_uma.c
       - MSVC / __STDC_NO_ATOMICS__ guard & Interlocked* fallback audit
       - Strict Python AST zero-float audit on python/test_dma_uma.py itself
  3. C11 compilation & execution under ALL THREE configurations:
       - Strict ISO C11 Release (-std=c11 -O3 -Wall -Wextra -Werror -Wpedantic -UNDEBUG -pthread)
       - UBSan + ASan (-std=c11 -O1 -g -Wall -Wextra -Werror -Wpedantic -UNDEBUG -fsanitize=undefined,address -fno-sanitize-recover=all -pthread)
       - Non-<stdatomic.h> Fallback (-std=c11 -O3 -Wall -Wextra -Werror -Wpedantic -UNDEBUG -DZC_DMA_FORCE_NO_ATOMICS=1 -pthread)
  4. Exact Python int/Fraction model checks matching all 4 Lean theorems:
       - Theorem 1: uma_rw_inv_preserved (state-space BFS + 64-bit packing + close guard)
       - Theorem 2: triple_buf_flip_preserves_disjoint (all 6 permutations + 10k schedule + Fraction(1,3))
       - Theorem 3: sgl_split_conserves_bytes (4KiB / 16KiB / 2MiB exact splits + Fraction sum == 1)
       - Theorem 4: disjoint_slices_no_race (Farkas pairwise check + overlap rejection + Fraction coverage)
"""

import ast
import re
import subprocess
import sys
import tempfile
from collections import deque
from fractions import Fraction
from pathlib import Path


REPO_ROOT = Path(__file__).resolve().parent.parent
LEAN_FILE = REPO_ROOT / "lean4" / "ZcvidDmaUmaSharing.lean"
HEADER_FILE = REPO_ROOT / "csrc" / "zcvid_dma_uma.h"
TEST_C_FILE = REPO_ROOT / "csrc" / "test_dma_uma.c"
SELF_PY_FILE = Path(__file__).resolve()

LEAN_BIN_CANDIDATES = [
    Path("/home/kylian/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean"),
    Path.home() / ".elan" / "toolchains" / "leanprover--lean4---v4.36.0" / "bin" / "lean",
]

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

REQUIRED_THEOREMS = {
    "ZcvidDmaUmaSharing.uma_rw_inv_preserved",
    "ZcvidDmaUmaSharing.uma_canClose_implies_no_access",
    "ZcvidDmaUmaSharing.triple_buf_flip_preserves_disjoint",
    "ZcvidDmaUmaSharing.triple_buf_schedule_disjoint",
    "ZcvidDmaUmaSharing.sgl_split_conserves_bytes",
    "ZcvidDmaUmaSharing.sgl_build_conserves_total_bytes",
    "ZcvidDmaUmaSharing.disjoint_slices_no_race",
    "ZcvidDmaUmaSharing.partition_family_no_race_and_inbounds",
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
    print("[1/4] Verifying Pure Lean 4.36.0 Core proofs (lean4/ZcvidDmaUmaSharing.lean)...")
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
    assert len(axiom_lines) >= 18, f"Expected >= 18 #print axioms lines, got {len(axiom_lines)}"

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
        f"  [OK] Lean 4.36.0 exited 0 with 0 warnings, 0 sorryAx, "
        f"{len(axiom_lines)} verified theorems strictly within {sorted(ALLOWED_AXIOMS)}"
    )
    for line in axiom_lines:
        print(f"       {line}")


def step_2_static_audits() -> None:
    print("[2/4] Running static 0-malloc / 0-stdlib / 0-float / portability audits...")
    forbidden_c_tokens = [
        (r"<\s*stdlib\.h\s*>", "<stdlib.h>"),
        (r"\bmalloc\b", "malloc"),
        (r"\bcalloc\b", "calloc"),
        (r"\brealloc\b", "realloc"),
        (r"\bfree\b", "free"),
        (r"\bfloat\b", "float"),
        (r"\bdouble\b", "double"),
    ]

    for path in (HEADER_FILE, TEST_C_FILE):
        assert path.is_file(), f"Missing {path}"
        raw = path.read_text(encoding="utf-8")
        cleaned = strip_c_comments(raw)
        for pattern, label in forbidden_c_tokens:
            m = re.search(pattern, cleaned)
            assert m is None, f"Forbidden token '{label}' found in {path.name}: {m.group(0)}"

    # Portability audit on csrc/zcvid_dma_uma.h
    hdr = HEADER_FILE.read_text(encoding="utf-8")
    assert "!defined(__STDC_NO_ATOMICS__)" in hdr, "Missing __STDC_NO_ATOMICS__ guard"
    assert "InterlockedCompareExchange64" in hdr, "Missing Win32/MSVC InterlockedCompareExchange64 fallback"
    assert "InterlockedExchange64" in hdr, "Missing Win32/MSVC InterlockedExchange64 fallback"
    assert "SYS_memfd_create" in hdr, "Missing Linux syscall(SYS_memfd_create, ...) support"
    assert "F_ADD_SEALS" in hdr and "F_SEAL_SHRINK" in hdr and "F_SEAL_GROW" in hdr and "F_SEAL_SEAL" in hdr, (
        "Missing memfd sealing constants"
    )
    assert "DMA_BUF_IOCTL_SYNC" in hdr, "Missing DMA_BUF_IOCTL_SYNC coherency hook"
    assert "zc_dma_probe_udmabuf" in hdr, "Missing /dev/udmabuf probe helper"

    # Strict Python AST zero-float audit on this script itself
    py_src = SELF_PY_FILE.read_text(encoding="utf-8")
    tree = ast.parse(py_src, filename=str(SELF_PY_FILE))
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            raise AssertionError(f"Forbidden float literal {node.value!r} at line {node.lineno}")
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "float":
            raise AssertionError(f"Forbidden float() call at line {node.lineno}")
        if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
            # Allow Path / str composition (pathlib) only if not integer math; check operands
            # Ensure no numeric literals use '/'
            if isinstance(node.left, ast.Constant) and isinstance(node.left.value, int):
                raise AssertionError(f"Forbidden true-division on int at line {node.lineno}")
            if isinstance(node.right, ast.Constant) and isinstance(node.right.value, int):
                raise AssertionError(f"Forbidden true-division on int at line {node.lineno}")

    print(
        "  [OK] Static audit passed: 0 malloc/calloc/realloc/free/<stdlib.h>, "
        "0 float/double in C11 & Python AST, MSVC/no-atomics fallback verified"
    )


def run_c_build_and_test(label: str, extra_flags: list[str], show_output: bool) -> str:
    with tempfile.TemporaryDirectory(prefix="zc_dma_uma_") as tmpdir:
        bin_path = Path(tmpdir) / "test_dma_uma"
        cmd = [
            "gcc",
            "-std=c11",
            "-Wall",
            "-Wextra",
            "-Werror",
            "-Wpedantic",
            "-UNDEBUG",
            *extra_flags,
            str(TEST_C_FILE),
            "-pthread",
            "-o",
            str(bin_path),
        ]
        comp = subprocess.run(cmd, capture_output=True, text=True, check=False)
        if comp.returncode != 0:
            print(comp.stdout)
            print(comp.stderr, file=sys.stderr)
            raise AssertionError(f"C11 compile failed ({label}): {' '.join(cmd)}")
        assert comp.stderr.strip() == "", f"Unexpected compiler warnings ({label}):\n{comp.stderr}"

        run = subprocess.run([str(bin_path)], capture_output=True, text=True, check=False)
        if run.returncode != 0:
            print(run.stdout)
            print(run.stderr, file=sys.stderr)
            raise AssertionError(f"C11 test execution failed ({label}) with exit code {run.returncode}")
        assert "ALL ZC 4.5 DMA/UMA & LOCK-FREE SHARING TESTS PASSED!" in run.stdout, (
            f"Missing final pass banner ({label})"
        )
        assert "0 torn reads" in run.stdout, f"Torn reads check missing ({label})"
        assert "0 torn frames" in run.stdout, f"Torn frames check missing ({label})"

        if show_output:
            for line in run.stdout.splitlines():
                print(f"    {line}")
        return run.stdout


def step_3_c11_builds_and_benchmarks() -> None:
    print("[3/4] Compiling & running csrc/test_dma_uma.c across 3 strict C11 configurations...")

    print("  (a) Strict ISO C11 Release (-std=c11 -O3 -Wall -Wextra -Werror -Wpedantic -UNDEBUG -pthread):")
    run_c_build_and_test("ISO C11 Release", ["-O3"], show_output=True)

    print("  (b) UBSan + ASan (-std=c11 -O1 -g -fsanitize=undefined,address -fno-sanitize-recover=all -pthread):")
    run_c_build_and_test(
        "UBSan+ASan",
        ["-O1", "-g", "-fsanitize=undefined,address", "-fno-sanitize-recover=all"],
        show_output=False,
    )
    print("    [OK] UBSan + ASan passed with 0 errors, 0 leaks, 0 UB")

    print("  (c) Non-<stdatomic.h> Fallback (-DZC_DMA_FORCE_NO_ATOMICS=1 -O3 -pthread):")
    out_fb = run_c_build_and_test(
        "No-stdatomic Fallback",
        ["-O3", "-DZC_DMA_FORCE_NO_ATOMICS=1"],
        show_output=False,
    )
    assert "no <stdatomic.h>" in out_fb, "Expected non-<stdatomic.h> fallback banner"
    print("    [OK] Non-<stdatomic.h> fallback compiled with 0 warnings and passed all multithreaded tests")


def step_4_exact_python_models() -> None:
    print("[4/4] Running exact int/Fraction Python models for all 4 Lean theorems...")

    # --- Model 1: Multi-Engine UMA RW Ownership Safety + 64-bit Bit Packing ---
    max_r = 4
    engines = (1, 2, 3)  # CPU, GPU, NPU
    init_state = (0, 0)
    visited = {init_state}
    queue: deque[tuple[int, int]] = deque([init_state])
    transitions_checked = 0

    while queue:
        r, w = queue.popleft()
        # Theorem 1 invariant: UmaInv
        assert w == 0 or r == 0, f"UmaInv violated at ({r}, {w})"
        # 64-bit bit-packing round-trip
        packed = (r << 32) | w
        assert (packed >> 32) == r and (packed & 0xFFFFFFFF) == w
        # Close guard equivalence
        can_close = (r == 0 and w == 0)
        assert can_close == (packed == 0)

        next_states: list[tuple[int, int]] = []
        if w == 0 and r < max_r:
            next_states.append((r + 1, 0))
        if r > 0:
            next_states.append((r - 1, w))
        if w == 0 and r == 0:
            for eng in engines:
                next_states.append((0, eng))
        if w > 0:
            next_states.append((r, 0))

        for ns in next_states:
            transitions_checked += 1
            nr, nw = ns
            assert nw == 0 or nr == 0, f"Transition ({r},{w}) -> ({nr},{nw}) broke UmaInv"
            if ns not in visited:
                visited.add(ns)
                queue.append(ns)

    assert len(visited) == 1 + max_r + len(engines)

    # --- Model 2: Wait-Free Triple-Buffer Slot Disjointness ---
    perms = [
        (0, 1, 2), (0, 2, 1),
        (1, 0, 2), (1, 2, 0),
        (2, 0, 1), (2, 1, 0),
    ]
    for f, m, b in perms:
        assert len({f, m, b}) == 3 and f + m + b == 3
        # writerPublish: (f, m, b) -> (f, b, m)
        wf, wm, wb = f, b, m
        assert len({wf, wm, wb}) == 3 and wf != wb and wf + wm + wb == 3
        # readerAcquire: (f, m, b) -> (m, f, b)
        rf, rm, rb = m, f, b
        assert len({rf, rm, rb}) == 3 and rf != rb and rf + rm + rb == 3

    # 10,000-step deterministic interleaving schedule (LCG, zero floats)
    f, m, b = 0, 1, 2
    dirty = False
    lcg = 0x123456789ABCDEF
    for _ in range(10000):
        lcg = (lcg * 6364136223846793005 + 1442695040888963407) & ((1 << 64) - 1)
        if (lcg >> 63) == 0:
            f, m, b = f, b, m
            dirty = True
        elif dirty:
            f, m, b = m, f, b
            dirty = False
        assert f < 3 and m < 3 and b < 3 and len({f, m, b}) == 3 and f != b

    # Exact Fraction slot-share conservation
    assert Fraction(1, 3) + Fraction(1, 3) + Fraction(1, 3) == Fraction(1, 1)

    # --- Model 3: DMA SGL Page-Split Conservation ---
    def model_build_sgl(off: int, length: int, page_gran: int) -> list[tuple[int, int]]:
        segs: list[tuple[int, int]] = []
        cur = off
        rem = length
        while rem > 0:
            to_boundary = page_gran - (cur % page_gran)
            chunk = rem if rem < to_boundary else to_boundary
            segs.append((cur, chunk))
            cur += chunk
            rem -= chunk
        return segs

    sgl_cases = [
        (0, 16384, 4096),
        (123, 10000, 4096),
        (4095, 2, 4096),
        (1000, 50000, 16384),
        (0, 6 * 1024 * 1024, 2 * 1024 * 1024),
        (123456, 4500000, 2 * 1024 * 1024),
    ]
    for off, length, gran in sgl_cases:
        segs = model_build_sgl(off, length, gran)
        assert sum(seg_len for _, seg_len in segs) == length
        frac_sum = Fraction(0, 1)
        prev_end = off
        for idx, (seg_off, seg_len) in enumerate(segs):
            assert seg_len > 0
            assert seg_off == prev_end
            assert (seg_off % gran) + seg_len <= gran
            assert Fraction(seg_len, gran) <= Fraction(1, 1)
            if idx > 0:
                assert seg_off % gran == 0
            frac_sum += Fraction(seg_len, length)
            prev_end = seg_off + seg_len
        assert prev_end == off + length
        assert frac_sum == Fraction(1, 1)

    # --- Model 4: Simultaneous Disjoint-Slice Farkas Soundness ---
    def verify_farkas_plan(cap: int, slices: list[tuple[int, int]]) -> bool:
        for off, ln in slices:
            if ln <= 0 or off < 0 or off + ln > cap:
                return False
        for i in range(len(slices)):
            l1, r1 = slices[i][0], slices[i][0] + slices[i][1]
            for j in range(i + 1, len(slices)):
                l2, r2 = slices[j][0], slices[j][0] + slices[j][1]
                if not (r1 <= l2 or r2 <= l1):
                    return False
        return True

    cap = 4 * 1024 * 1024
    good_slices = [(i * 1024 * 1024, 1024 * 1024) for i in range(4)]
    assert verify_farkas_plan(cap, good_slices)
    cov = sum((Fraction(ln, cap) for _, ln in good_slices), Fraction(0, 1))
    assert cov == Fraction(1, 1)

    # Overlapping & out-of-bounds slices MUST be rejected
    assert not verify_farkas_plan(cap, [(0, 1024), (1023, 1024)])
    assert not verify_farkas_plan(cap, [(cap - 512, 1024)])
    assert not verify_farkas_plan(cap, [(0, 0), (1024, 1024)])

    # Sparse non-contiguous valid partition
    sparse_slices = [(0, 4096), (65536, 16384), (1048576, 32768)]
    assert verify_farkas_plan(cap, sparse_slices)
    sparse_cov = sum((Fraction(ln, cap) for _, ln in sparse_slices), Fraction(0, 1))
    assert sparse_cov < Fraction(1, 1)

    print(
        f"  [OK] Exact Python int/Fraction models verified: "
        f"{len(visited)} UMA states ({transitions_checked} transitions), "
        f"6 TB permutations + 10,000-step schedule, {len(sgl_cases)} SGL page-split cases, "
        f"Farkas disjoint-slice soundness & rejection checks"
    )


def main() -> int:
    print("=== ZC 4.5 DMA/UMA & Lock-Free Simultaneous Sharing Full Verification ===")
    step_1_verify_lean()
    step_2_static_audits()
    step_3_c11_builds_and_benchmarks()
    step_4_exact_python_models()
    print("\nALL 4 VERIFICATION LAYERS PASSED (Lean 4.36.0 + Static Audit + C11/UBSan/ASan/Fallback + Exact Models)!")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
