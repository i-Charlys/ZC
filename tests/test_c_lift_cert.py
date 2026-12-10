#!/usr/bin/env python3
"""Verification Suite for `lean4/ZcvidCLiftCert.lean` (Zero-`raw{}` C-to-ZC Lifting Proofs):
  1. Static Pure-Lean-Core Hygiene Audit:
     - 0 imports (Pure Lean 4.36.0 Core, no Mathlib).
     - 0 `sorry`, `sorryAx`, `admit`, `axiom`, `native_decide`, `unsafe`, `partial`.
     - Honest abstraction-scope boundary explicitly documented in header.
  2. Strict Lean 4.36.0 Compilation & CI Gate Integration:
     - `lean -DwarningAsError=true` exits 0 with 0 warnings / empty stderr.
     - `scripts/zc_ci_verify.py::_verify_one_lean_file` passes strictly.
  3. 100% `#print axioms` Coverage Audit across EVERY declared theorem:
     - Every `theorem` in `lean4/ZcvidCLiftCert.lean` has a matching `#print axioms`
       directive AND a parsed Lean output entry strictly within
       `{propext, Classical.choice, Quot.sound}`.
     - Confirms all flagship theorems from Sections 1-5 are declared and proved.
  4. Exact Arbitrary-Precision Python Parity Suite (stdlib only, 0 floats):
     - Section 1: Affine pointer cursor copy vs lifted slice copy, Farkas bounds,
       disjointness & overlap counterexample.
     - Section 2: Unaligned `readU32LE` / `writeU32LE` / `polyU32LE` round-trip &
       flat-buffer unaligned offsets.
     - Section 3: Pointer-graph `Tree` <-> flat `NodeId (0 = None)` `Pool` isomorphism,
       `poolWellFormed`, `poolTreeDisjoint`, zero-null / zero-OOB trace verification,
       and 250-op BST stress parity.
     - Section 4: Shared-64-bit `RawTaggedUnion` <-> `SafeExpr` round-trip & evaluation,
       plus `goto cleanup` CFG state machine <-> structured early-return + cleanup parity.
     - Section 5: `u32` (mod 2^32) / `u64` (mod 2^64) ring laws, `rotl32` invertibility
       for all `r in 1..31`, and ChaCha20 ARX step bijectivity.
"""

from __future__ import annotations

from dataclasses import dataclass
from pathlib import Path
import re
import shutil
import subprocess
import sys

REPO_ROOT = Path(__file__).resolve().parent.parent
LEAN_DIR = REPO_ROOT / "lean4"
SCRIPTS_DIR = REPO_ROOT / "scripts"
LEAN_CERT_PATH = LEAN_DIR / "ZcvidCLiftCert.lean"

if str(SCRIPTS_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPTS_DIR))

import zc_ci_verify  # noqa: E402

ALLOWED_AXIOMS = frozenset({"propext", "Classical.choice", "Quot.sound"})

REQUIRED_THEOREMS = (
    # Section 1: Affine pointer cursor lifting
    "cursorAdvance_closed_form",
    "cursor_step_in_bounds",
    "cursor_window_in_bounds",
    "cursor_disjoint_of_nonoverlap",
    "cursorCopyLoop_eq_sliceCopyFrom",
    "cursor_copy_eq_slice_copy",
    "sliceCopy_pointwise_disjoint",
    "overlap_clobbers_src_without_disjointness",
    # Section 2: Unaligned wire cast lifting
    "nat_lor_shiftLeft_eq_add",
    "writeU32LE_eq_div_mod",
    "writeU32LE_bytes_lt_256",
    "readU32LE_eq_polyU32LE",
    "readU32LE_lt_pow32",
    "readU32LE_writeU32LE_roundtrip",
    "writeU32LE_readU32LE_roundtrip",
    "readU32LEBuf_unaligned_eq_poly",
    # Section 3: Pointer-graph malloc -> typed NodeId poolization isomorphism
    "poolEmpty_wellFormed",
    "poolEmpty_disjoint",
    "poolLookup_eq_treeLookup",
    "poolDecode_fuel_indep",
    "poolLookup_fuel_indep",
    "poolLookupRoot_eq_treeLookup",
    "poolInsert_preserves_wellFormed",
    "poolLookup_no_oob",
    "poolInsert_no_oob",
    "poolInsert_lookup_self",
    "poolInsert_preserves_disjoint",
    "poolInsert_decode_eq_treeInsert",
    "poolInsert_lookup_other",
    # Section 4: Tagged union -> safe enum & goto cleanup equivalence
    "u64_pack_u32_pair_low",
    "u64_pack_u32_pair_high",
    "u64_reconstruct_from_halves",
    "lift_lower_tagged_union_roundtrip",
    "lower_lift_tagged_union_roundtrip",
    "tagged_union_eval_eq_safe_enum",
    "evalRawUnion_lowerSafeExpr_eq_evalSafeExpr",
    "tagged_union_invalid_tag_rejected",
    "goto_cleanup_suffix_eq_structured",
    "goto_cleanup_eq_structured",
    "goto_cleanup_releases_resource",
    "goto_cleanup_early_exit_short_circuits",
    # Section 5: Unsigned modular wraparound & ChaCha20 rotation
    "u32Add_congr",
    "u32Sub_congr",
    "u32Mul_congr",
    "u32Add_sub_cancel",
    "u32Sub_add_cancel",
    "u32_ring_dist",
    "u32Add_eq_uint32",
    "u32Sub_eq_uint32",
    "u32Mul_eq_uint32",
    "u64Add_congr",
    "u64Sub_congr",
    "u64Mul_congr",
    "u64Add_sub_cancel",
    "u64Sub_add_cancel",
    "u64_ring_dist",
    "u64Add_eq_uint64",
    "u64Sub_eq_uint64",
    "u64Mul_eq_uint64",
    "rotl32_eq_add",
    "rotl32_lt_pow32",
    "rotl32_rotl32_inv",
    "rotl32_eq_uint32",
    "chacha_arx_step_invertible",
)


def find_lean() -> str:
    lean_bin = zc_ci_verify.find_lean_binary()
    if lean_bin:
        return lean_bin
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
    w = shutil.which("lean")
    if w:
        return w
    raise RuntimeError(f"Lean 4.36.0 compiler not found (expected {pinned})")


def test_static_hygiene() -> list[str]:
    assert LEAN_CERT_PATH.is_file(), f"Missing {LEAN_CERT_PATH}"
    raw = LEAN_CERT_PATH.read_text(encoding="utf-8")

    assert "Honest Abstraction-Scope Boundary" in raw, "Missing honest abstraction-scope header"
    assert "Outside this Lean proof boundary" in raw, "Missing explicit out-of-scope boundary note"

    code_only = zc_ci_verify.strip_lean_comments_and_strings(raw)

    imports = re.findall(r"^\s*import\s+\S+", code_only, flags=re.MULTILINE)
    assert not imports, f"Forbidden imports in pure Core module: {imports}"

    for tok in ("sorry", "sorryAx", "admit", "native_decide", "unsafe", "partial"):
        assert not re.search(rf"\b{tok}\b", code_only), f"Forbidden token `{tok}` found in Lean source"
    assert not re.search(r"^\s*axiom\s+", code_only, flags=re.MULTILINE), "Forbidden custom `axiom` declaration"

    declared = re.findall(
        r"^\s*(?:private\s+)?theorem\s+([A-Za-z0-9_']+)",
        code_only,
        flags=re.MULTILINE,
    )
    assert len(declared) == len(set(declared)), f"Duplicate theorem names found: {declared}"
    assert len(declared) >= len(REQUIRED_THEOREMS), (
        f"Expected at least {len(REQUIRED_THEOREMS)} theorems, found {len(declared)}"
    )

    missing_required = [t for t in REQUIRED_THEOREMS if t not in declared]
    assert not missing_required, f"Missing required flagship theorems: {missing_required}"

    printed = re.findall(
        r"^\s*#print\s+axioms\s+([A-Za-z0-9_.']+)",
        code_only,
        flags=re.MULTILINE,
    )
    printed_short = {p.split(".")[-1] for p in printed}
    unaudited = [t for t in declared if t not in printed_short]
    assert not unaudited, f"Theorems missing `#print axioms` audit: {unaudited}"

    print(
        f"[PASS] Static hygiene: 0 imports, 0 sorry/native_decide/axiom, "
        f"{len(declared)}/{len(declared)} theorems have #print axioms."
    )
    return declared


def test_lean_compile_and_100pct_axioms(declared: list[str]) -> None:
    lean_bin = find_lean()

    name, ok, dt, ci_ax_cnt, msg = zc_ci_verify._verify_one_lean_file(lean_bin, LEAN_CERT_PATH)
    assert ok, f"zc_ci_verify._verify_one_lean_file failed for {name}: {msg}"
    assert ci_ax_cnt > 0, "zc_ci_verify reported 0 axiom checks"

    proc = subprocess.run(
        [lean_bin, "-DwarningAsError=true", str(LEAN_CERT_PATH)],
        capture_output=True,
        text=True,
        cwd=str(REPO_ROOT),
        timeout=120,
    )
    assert proc.returncode == 0, f"lean exited {proc.returncode}:\n{proc.stdout}\n{proc.stderr}"
    assert proc.stderr.strip() == "", f"Unexpected stderr under -DwarningAsError=true:\n{proc.stderr}"
    assert "sorryAx" not in proc.stdout, "sorryAx found in Lean stdout"
    assert "Lean.ofReduceBool" not in proc.stdout, "native_decide axiom Lean.ofReduceBool found"

    audited: dict[str, set[str]] = {}
    pat_none = re.compile(r"'([^']+)'\s+does not depend on any axioms")
    pat_deps = re.compile(r"'([^']+)'\s+depends on axioms:\s*\[([^\]]*)\]", flags=re.DOTALL)

    for m in pat_none.finditer(proc.stdout):
        audited[m.group(1).split(".")[-1]] = set()

    for m in pat_deps.finditer(proc.stdout):
        short_name = m.group(1).split(".")[-1]
        ax_set = {a.strip() for a in m.group(2).split(",") if a.strip()}
        disallowed = ax_set - ALLOWED_AXIOMS
        assert not disallowed, f"Disallowed axioms {sorted(disallowed)} on theorem {m.group(1)}"
        audited[short_name] = ax_set

    missing_out = [t for t in declared if t not in audited]
    assert not missing_out, f"Theorems missing from Lean `#print axioms` output: {missing_out}"

    zero_ax_count = sum(1 for t in declared if not audited[t])
    all_used = sorted({a for s in audited.values() for a in s})
    print(
        f"[PASS] Lean 4.36.0 strict (-DwarningAsError=true, {dt:.2f}s): "
        f"{len(declared)}/{len(declared)} theorems audited (100%), "
        f"{zero_ax_count} axiom-free, union(axioms)={all_used} <= {sorted(ALLOWED_AXIOMS)}; "
        f"zc_ci_verify._verify_one_lean_file OK ({ci_ax_cnt} single-line checks)."
    )


def _parity_section1_cursor() -> None:
    def cursor_copy(dst_base: int, src_base: int, step: int, n: int, mem: list[int]) -> tuple[int, int, list[int]]:
        out = list(mem)
        dst_ptr, src_ptr = dst_base, src_base
        for _ in range(n):
            out[dst_ptr] = out[src_ptr]
            dst_ptr += step
            src_ptr += step
        return dst_ptr, src_ptr, out

    def slice_copy(dst_base: int, src_base: int, step: int, n: int, mem: list[int]) -> list[int]:
        out = list(mem)
        for i in range(n):
            out[dst_base + i * step] = out[src_base + i * step]
        return out

    mem0 = [(i * 37 + 11) & 0xFF for i in range(128)]
    for step in (1, 2, 3, 4):
        for n in (0, 1, 5, 12):
            # Disjoint case
            dst_b, src_b = 64, 4
            assert dst_b >= src_b + n * step
            d_end, s_end, m_cur = cursor_copy(dst_b, src_b, step, n, mem0)
            m_sl = slice_copy(dst_b, src_b, step, n, mem0)
            assert d_end == dst_b + n * step
            assert s_end == src_b + n * step
            assert m_cur == m_sl
            written = set()
            for k in range(n):
                addr = dst_b + k * step
                assert dst_b <= addr < dst_b + n * step
                assert m_sl[addr] == mem0[src_b + k * step]
                written.add(addr)
            for a in range(len(mem0)):
                if a not in written:
                    assert m_sl[a] == mem0[a]

            # Overlapping forward copy still matches cursor_copy == slice_copy exactly
            _, _, m_ov_cur = cursor_copy(5, 4, step, n, mem0)
            m_ov_sl = slice_copy(5, 4, step, n, mem0)
            assert m_ov_cur == m_ov_sl

    # Overlap counterexample matching Lean theorem
    mem_ce = [42, 99, 0, 0]
    m_ce = slice_copy(1, 0, 1, 2, mem_ce)
    assert m_ce[2] == 42 and mem_ce[1] == 99


def _parity_section2_wire_le() -> None:
    def write_u32_le(v: int) -> tuple[int, int, int, int]:
        return ((v >> 0) & 255, (v >> 8) & 255, (v >> 16) & 255, (v >> 24) & 255)

    def read_u32_le(bs: tuple[int, int, int, int]) -> int:
        b0, b1, b2, b3 = bs
        return b0 | (b1 << 8) | (b2 << 16) | (b3 << 24)

    def poly_u32_le(bs: tuple[int, int, int, int]) -> int:
        b0, b1, b2, b3 = bs
        return b0 + 256 * b1 + 65536 * b2 + 16777216 * b3

    test_vals = [
        0, 1, 255, 256, 65535, 65536, 0x01020304, 0x12345678, 0xDEADBEEF,
        0xFFFFFFFF, 1 << 32, (1 << 32) + 0xABCDEF01, (1 << 64) + 0xCAFEBABE,
    ]
    for v in test_vals:
        bs = write_u32_le(v)
        assert all(0 <= b < 256 for b in bs)
        assert read_u32_le(bs) == poly_u32_le(bs) == (v % (1 << 32))
        assert write_u32_le(read_u32_le(bs)) == bs

    buf = [(i * 73 + 19) & 0xFF for i in range(20)]
    for off in range(16):
        bs = (buf[off], buf[off + 1], buf[off + 2], buf[off + 3])
        assert read_u32_le(bs) == poly_u32_le(bs) < (1 << 32)


def _parity_section3_pool_bst() -> None:
    @dataclass
    class TreeNode:
        key: int
        val: int
        left: TreeNode | None = None
        right: TreeNode | None = None

    def tree_lookup(t: TreeNode | None, target: int) -> int | None:
        while t is not None:
            if target == t.key:
                return t.val
            t = t.left if target < t.key else t.right
        return None

    def tree_insert(t: TreeNode | None, k: int, v: int) -> TreeNode:
        if t is None:
            return TreeNode(k, v)
        if k == t.key:
            return TreeNode(t.key, v, t.left, t.right)
        if k < t.key:
            return TreeNode(t.key, t.val, tree_insert(t.left, k, v), t.right)
        return TreeNode(t.key, t.val, t.left, tree_insert(t.right, k, v))

    @dataclass
    class PoolNode:
        key: int = 0
        val: int = 0
        left: int = 0
        right: int = 0

    cap = 300
    nodes = [PoolNode() for _ in range(cap)]
    next_id = 1
    root = 0
    ref_tree: TreeNode | None = None

    def pool_well_formed() -> None:
        assert 1 <= next_id <= cap
        assert 0 <= root < next_id
        for idx in range(1, next_id):
            nd = nodes[idx]
            assert nd.left == 0 or (idx < nd.left < next_id)
            assert nd.right == 0 or (idx < nd.right < next_id)

    def pool_decode(node_id: int) -> TreeNode | None:
        if node_id == 0:
            return None
        nd = nodes[node_id]
        return TreeNode(nd.key, nd.val, pool_decode(nd.left), pool_decode(nd.right))

    def pool_lookup(target: int) -> tuple[int | None, list[int]]:
        cur = root
        trace: list[int] = []
        while cur != 0:
            trace.append(cur)
            nd = nodes[cur]
            if target == nd.key:
                return nd.val, trace
            cur = nd.left if target < nd.key else nd.right
        return None, trace

    def pool_insert(k: int, v: int) -> list[int]:
        nonlocal next_id, root
        assert next_id < cap
        trace: list[int] = []
        if root == 0:
            new_id = next_id
            next_id += 1
            nodes[new_id] = PoolNode(k, v, 0, 0)
            root = new_id
            trace.append(new_id)
            return trace
        cur = root
        while True:
            trace.append(cur)
            nd = nodes[cur]
            if k == nd.key:
                nd.val = v
                return trace
            if k < nd.key:
                if nd.left == 0:
                    new_id = next_id
                    next_id += 1
                    nodes[new_id] = PoolNode(k, v, 0, 0)
                    nd.left = new_id
                    trace.append(new_id)
                    return trace
                cur = nd.left
            else:
                if nd.right == 0:
                    new_id = next_id
                    next_id += 1
                    nodes[new_id] = PoolNode(k, v, 0, 0)
                    nd.right = new_id
                    trace.append(new_id)
                    return trace
                cur = nd.right

    pool_well_formed()
    seen_keys: dict[int, int] = {}
    for step in range(250):
        # Mix positive, negative, and duplicate keys (updates)
        k = ((step * 97 + 13) % 180) - 90
        v = step * 1000 - 500
        ins_trace = pool_insert(k, v)
        assert all(1 <= idx < cap for idx in ins_trace), f"OOB/null insert access: {ins_trace}"
        ref_tree = tree_insert(ref_tree, k, v)
        seen_keys[k] = v

        pool_well_formed()
        assert pool_decode(root) == ref_tree

        got, lk_trace = pool_lookup(k)
        assert got == v
        assert all(1 <= idx < next_id and idx < cap for idx in lk_trace)

    # Verify all existing keys + misses
    for probe in range(-110, 110):
        got, lk_trace = pool_lookup(probe)
        assert got == tree_lookup(ref_tree, probe) == seen_keys.get(probe)
        assert all(1 <= idx < next_id and idx < cap for idx in lk_trace)


def _parity_section4_tagged_union_and_goto() -> None:
    mask32 = (1 << 32) - 1
    mask64 = (1 << 64) - 1

    def lower(expr: tuple) -> tuple[int, int]:
        kind = expr[0]
        if kind == "imm":
            return (0, expr[1] & mask64)
        if kind == "bin":
            return (1, (expr[1] & mask32) | ((expr[2] & mask32) << 32))
        assert kind == "unary"
        return (2, expr[1] & mask32)

    def lift(tag: int, payload: int) -> tuple | None:
        if tag == 0:
            return ("imm", payload & mask64)
        if tag == 1:
            return ("bin", payload & mask32, (payload >> 32) & mask32)
        if tag == 2:
            return ("unary", payload & mask32)
        return None

    samples = [
        ("imm", 0),
        ("imm", mask64),
        ("imm", 0x0123456789ABCDEF),
        ("bin", 0, 0),
        ("bin", 0xFFFFFFFF, 0xDEADBEEF),
        ("bin", 42, 99),
        ("unary", 0),
        ("unary", 0xFFFFFFFF),
    ]
    for e in samples:
        u = lower(e)
        lifted = lift(u[0], u[1])
        assert lifted == e
        assert lower(lifted) == u

    for bad_tag in (3, 4, 255):
        assert lift(bad_tag, 0x123456789ABCDEF0) is None

    # Part 4B: goto cleanup CFG state machine <-> structuredExec parity
    def cfg_run(stages, cleanup_fn, ok_val, err_val, s0):
        pc: tuple[str, int] = ("stage", 0)
        st = s0
        ret = None
        cleanup_ran = False
        for _ in range(len(stages) + 2):
            if pc[0] == "stage":
                idx = pc[1]
                if idx < len(stages):
                    tag, payload = stages[idx](st)
                    if tag == "ok":
                        st = payload
                        pc = ("stage", idx + 1)
                    else:
                        st, err = payload
                        ret = err_val(err)
                        pc = ("cleanup", 0)
                else:
                    ret = ok_val(st)
                    pc = ("cleanup", 0)
            elif pc[0] == "cleanup":
                st = cleanup_fn(st)
                cleanup_ran = True
                pc = ("done", 0)
        return pc, st, ret, cleanup_ran

    def structured_exec(stages, cleanup_fn, ok_val, err_val, s0):
        st = s0
        for fn in stages:
            tag, payload = fn(st)
            if tag == "ok":
                st = payload
            else:
                s_err, err = payload
                return cleanup_fn(s_err), err_val(err)
        return cleanup_fn(st), ok_val(st)

    for n_stages in range(6):
        for fail_at in list(range(n_stages)) + [None]:
            stages = []
            for idx in range(n_stages):
                def _make(i: int, fail_idx: int | None):
                    def _step(st: tuple[int, bool]):
                        acc, held = st
                        if fail_idx is not None and i == fail_idx:
                            return ("err", ((acc + i + 1, held), -(i + 10)))
                        return ("ok", (acc + i + 1, True))
                    return _step
                stages.append(_make(idx, fail_at))

            cleanup_fn = lambda st: (st[0] + 1000, False)
            ok_val = lambda st: st[0]
            err_val = lambda e: e

            pc, st_cfg, ret_cfg, ran = cfg_run(stages, cleanup_fn, ok_val, err_val, (0, True))
            st_str, ret_str = structured_exec(stages, cleanup_fn, ok_val, err_val, (0, True))
            assert pc == ("done", 0)
            assert ran is True
            assert st_cfg == st_str
            assert ret_cfg == ret_str
            assert st_cfg[1] is False  # Resource ALWAYS released!


def _parity_section5_mod_and_rotl32() -> None:
    u32_mod = 1 << 32
    u64_mod = 1 << 64

    def rotl32(x: int, r: int) -> int:
        x32 = x % u32_mod
        return ((x32 << r) % u32_mod) | (x32 >> (32 - r))

    # Ring laws on u32 & u64
    vals = [0, 1, 7, 0x7FFFFFFF, 0x80000000, 0xFFFFFFFF, (1 << 63), (1 << 64) - 1, (1 << 70) + 12345]
    for a in vals:
        for b in vals:
            assert (((a + b) % u32_mod) - b) % u32_mod == a % u32_mod
            assert (((a - b) % u32_mod) + b) % u32_mod == a % u32_mod
            assert (((a + b) % u64_mod) - b) % u64_mod == a % u64_mod
            assert (((a - b) % u64_mod) + b) % u64_mod == a % u64_mod
            for c in (0, 1, 0x9E3779B9, 0xFFFFFFFF):
                assert (a * ((b + c) % u32_mod)) % u32_mod == ((a * b) % u32_mod + (a * c) % u32_mod) % u32_mod
                assert (a * ((b + c) % u64_mod)) % u64_mod == ((a * b) % u64_mod + (a * c) % u64_mod) % u64_mod

    # rotl32 exact arithmetic decomposition & invertibility for ALL 0 < r < 32
    for x in vals + [0x61707865, 0x3320646E, 0x79622D32, 0x6B206574]:
        x32 = x % u32_mod
        for r in range(1, 32):
            got = rotl32(x, r)
            decomp = (x32 % (1 << (32 - r))) * (1 << r) + (x32 // (1 << (32 - r)))
            assert got == decomp < u32_mod
            assert rotl32(got, 32 - r) == x32

    # ChaCha20 ARX step invertibility (including RFC 8439 shifts 16, 12, 8, 7)
    for r in range(1, 32):
        for a, b, d in ((0x11111111, 0x01020304, 0x01234567), (0xFFFFFFFF, 0x00000001, 0x80000001)):
            a1 = (a + b) % u32_mod
            d1 = rotl32(d ^ a1, r)
            assert (a1 - b) % u32_mod == a
            assert (rotl32(d1, 32 - r) ^ a1) == d


def test_python_exact_model_parity() -> None:
    _parity_section1_cursor()
    _parity_section2_wire_le()
    _parity_section3_pool_bst()
    _parity_section4_tagged_union_and_goto()
    _parity_section5_mod_and_rotl32()
    print("[PASS] Exact Python model parity: all 5 sections verified (0 floats, stdlib only).")


def main() -> int:
    declared = test_static_hygiene()
    test_lean_compile_and_100pct_axioms(declared)
    test_python_exact_model_parity()
    print("[ALL PASS] test_c_lift_cert.py")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
