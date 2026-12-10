"""Exact arbitrary-precision & SHA-256 parity test suite for the Lean 4 -> C11
certified code generator `lean4/ZcvidMagicDivGen.lean` -> `csrc/zcvid_magic_div_gen.h`.

Pure Python standard library ONLY (`fractions.Fraction`, arbitrary-precision `int`,
`hashlib`, `subprocess`, `re`; ZERO `numpy`, ZERO `float` calls or float literals).

Checks performed:
  1. Lean 4.36.0 pure-core verification (`lean lean4/ZcvidMagicDivGen.lean`,
     0 errors, 0 warnings, zero `native_decide` / `sorry` / custom `axiom`,
     and `#print axioms` strictly within `{propext, Classical.choice, Quot.sound}`).
  2. Exact SHA-256 byte-for-byte parity between `lean --run lean4/ZcvidMagicDivGen.lean`
     captured into memory and `csrc/zcvid_magic_div_gen.h` on disk.
  3. Header hygiene: zero CRLF (`\\r`) bytes, zero `<stdlib.h>`, zero
     `malloc` / `calloc` / `realloc` / `free` calls or code tokens, zero
     `#define _Static_assert`, and all 96 `ZC_MAGIC_STATIC_ASSERT` checks present.
  4. Exact `fractions.Fraction` + arbitrary-precision `int` audit of EVERY emitted
     magic divisor constant (20 real protocol/audio/video/MTU divisors) and EVERY
     emitted odd-cache-line SoA stride constant (6 profiles, zero cache-set
     collisions across 64 and 128 sets).
"""

from __future__ import annotations

import hashlib
import math
import os
import re
import shutil
import subprocess
import sys
import tempfile
from fractions import Fraction
from pathlib import Path
from typing import List, Tuple

ROOT = Path(__file__).resolve().parent.parent
LEAN_FILE = ROOT / "lean4" / "ZcvidMagicDivGen.lean"
HEADER_FILE = ROOT / "csrc" / "zcvid_magic_div_gen.h"

W32: int = 1 << 32
U32_MAX: int = W32 - 1

EXPECTED_DIVISORS: List[int] = [
    3, 5, 6, 7, 10, 12, 15, 24, 30, 48,
    60, 100, 120, 240, 1000, 1200, 1404, 1472, 1500, 48000,
]

EXPECTED_STRIDES: List[Tuple[str, int, int, int, int, int]] = [
    ("ZC_SOA_STRIDE_GEN_1024_F32_L64",  1024, 4, 64,  4160,  1040),
    ("ZC_SOA_STRIDE_GEN_1024_F32_L128", 1024, 4, 128, 4224,  1056),
    ("ZC_SOA_STRIDE_GEN_4096_F32_L64",  4096, 4, 64,  16448, 4112),
    ("ZC_SOA_STRIDE_GEN_4096_F32_L128", 4096, 4, 128, 16512, 4128),
    ("ZC_SOA_STRIDE_GEN_8192_F32_L128", 8192, 4, 128, 32896, 8224),
    ("ZC_SOA_STRIDE_GEN_4096_F64_L128", 4096, 8, 128, 32896, 4112),
]

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
AXIOM_LINE_RE = re.compile(
    r"^'([^']+)'\s+(?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])",
    re.MULTILINE | re.DOTALL,
)
AUDITED_THEOREMS: List[str] = [
    "ZcvidMagicDivGen.pow2_pos",
    "ZcvidMagicDivGen.div_eq_of_bounds",
    "ZcvidMagicDivGen.div_pow2_split",
    "ZcvidMagicDivGen.mul_pow2_add_div",
    "ZcvidMagicDivGen.gm_upper_bound_div_iff",
    "ZcvidMagicDivGen.div_pow2_eq_zero_of_ge32",
    "ZcvidMagicDivGen.lt_of_mul_lt_mul_right",
    "ZcvidMagicDivGen.le_of_mul_le_mul_right",
    "ZcvidMagicDivGen.magic_div_exact_general",
    "ZcvidMagicDivGen.magic_div_exact",
    "ZcvidMagicDivGen.magic_div_mulhi_shift_exact",
    "ZcvidMagicDivGen.mulhi_le_self",
    "ZcvidMagicDivGen.addshift_halving_add_eq",
    "ZcvidMagicDivGen.addshift_no_overflow",
    "ZcvidMagicDivGen.addshift_eq_full_div",
    "ZcvidMagicDivGen.magic_div_addshift_exact",
    "ZcvidMagicDivGen.magicEntry_sound",
    "ZcvidMagicDivGen.checkMagicEntry_sound",
    "ZcvidMagicDivGen.all_magic_entries_sound",
    "ZcvidMagicDivGen.certifiedMagicTable_strictly_increasing",
    "ZcvidMagicDivGen.certifiedMagicTable_length",
    "ZcvidMagicDivGen.certifiedMagicTable_has_both_modes",
    "ZcvidMagicDivGen.cert_7_and_1404_require_addshift",
    "ZcvidMagicDivGen.odd_dvd_pow2_mul",
    "ZcvidMagicDivGen.odd_cacheline_stride_element_injective",
    "ZcvidMagicDivGen.soa_fields_byte_disjoint",
    "ZcvidMagicDivGen.strideEntry_conflict_free_sound",
    "ZcvidMagicDivGen.checkStrideEntry_sound",
    "ZcvidMagicDivGen.all_stride_entries_sound",
    "ZcvidMagicDivGen.certifiedStrideTable_length",
    "ZcvidMagicDivGen.certifiedStrideTable_distinct_keys",
    "ZcvidMagicDivGen.witness_stride_4096_f32_l128",
]


def find_lean() -> str:
    env = os.environ.get("LEAN")
    if env and Path(env).exists():
        return env
    elan = (
        Path.home()
        / ".elan"
        / "toolchains"
        / "leanprover--lean4---v4.36.0"
        / "bin"
        / ("lean.exe" if sys.platform == "win32" else "lean")
    )
    if elan.exists():
        return str(elan)
    w = shutil.which("lean")
    if w:
        return w
    raise RuntimeError("Lean 4.36.0 binary not found")


def strip_c_comments(text: str) -> str:
    no_block = re.sub(r"/\*.*?\*/", "", text, flags=re.DOTALL)
    return re.sub(r"//[^\n]*", "", no_block)


def strip_lean_comments_and_strings(text: str) -> str:
    no_block = re.sub(r"/-.*?-/", "", text, flags=re.DOTALL)
    no_line = re.sub(r"--[^\n]*", "", no_block)
    return re.sub(r'"(?:\\.|[^"\\])*"', '""', no_line)


def verify_lean_and_axioms(lean_bin: str) -> None:
    lean_src = LEAN_FILE.read_text(encoding="utf-8")
    lean_code = strip_lean_comments_and_strings(lean_src)
    for forbidden in ("native_decide", "sorry", "sorryAx"):
        assert re.search(rf"\b{forbidden}\b", lean_code) is None, (
            f"Forbidden token `{forbidden}` found in {LEAN_FILE}"
        )
    assert re.search(r"^\s*axiom\b", lean_code, flags=re.MULTILINE) is None, (
        f"Custom `axiom` declaration found in {LEAN_FILE}"
    )

    # Dynamically confirm EVERY public `theorem` in the file is covered by AUDITED_THEOREMS.
    discovered_public = [
        f"ZcvidMagicDivGen.{m.group(1)}"
        for m in re.finditer(r"^(?!private\s+)theorem\s+([A-Za-z0-9_']+)", lean_code, flags=re.MULTILINE)
    ]
    unaudited = set(discovered_public) - set(AUDITED_THEOREMS)
    assert not unaudited, f"Public theorems missing from AUDITED_THEOREMS: {sorted(unaudited)}"

    r_check = subprocess.run(
        [lean_bin, "-DwarningAsError=true", str(LEAN_FILE)],
        capture_output=True,
        text=True,
        check=False,
    )
    assert r_check.returncode == 0, (
        f"Lean check failed ({r_check.returncode}):\n{r_check.stdout}\n{r_check.stderr}"
    )
    unexpected = [
        ln for ln in (r_check.stdout + "\n" + r_check.stderr).splitlines()
        if ln.strip() and "depends on axioms:" not in ln and "does not depend on any axioms" not in ln
    ]
    assert not unexpected, f"Lean emitted unexpected output/warnings:\n" + "\n".join(unexpected)

    axiom_cmds = "\n".join(f"#print axioms {thm}" for thm in AUDITED_THEOREMS) + "\n"
    r_ax = subprocess.run(
        [lean_bin, "--stdin"],
        input=lean_src + "\n" + axiom_cmds,
        capture_output=True,
        text=True,
        check=False,
    )
    assert r_ax.returncode == 0, (
        f"Lean axiom audit failed ({r_ax.returncode}):\n{r_ax.stdout}\n{r_ax.stderr}"
    )
    ax_out = r_ax.stdout + r_ax.stderr
    assert "sorryAx" not in ax_out and "ofReduceBool" not in ax_out and "trustCompiler" not in ax_out, (
        f"Forbidden kernel axiom in output:\n{ax_out}"
    )
    seen = set()
    for m in AXIOM_LINE_RE.finditer(r_ax.stdout):
        thm_name = m.group(1)
        ax_list = m.group(2)
        seen.add(thm_name)
        if ax_list is not None:
            used = {tok.strip() for tok in ax_list.replace("\n", " ").split(",") if tok.strip()}
            bad = used - ALLOWED_AXIOMS
            assert not bad, f"{thm_name}: disallowed axioms {bad}"
    missing = set(AUDITED_THEOREMS) - seen
    assert not missing, f"Missing #print axioms output for: {sorted(missing)}"
    print(f"[OK] Lean 4.36.0 pure-core check & axiom audit ({len(AUDITED_THEOREMS)} theorems, 0 warnings)")


def verify_sha256_parity_and_hygiene(lean_bin: str) -> str:
    # 1. Verify CLI `--check` mode succeeds on the committed header.
    r_chk = subprocess.run(
        [lean_bin, "--run", str(LEAN_FILE), "--check", str(HEADER_FILE)],
        capture_output=True,
        text=True,
        check=False,
    )
    assert r_chk.returncode == 0, (
        f"lean --run --check failed ({r_chk.returncode}):\n{r_chk.stdout}\n{r_chk.stderr}"
    )

    # 2. Verify CLI `--out` mode reproduces exact bytes and `--check` rejects drift.
    with tempfile.TemporaryDirectory() as tmpdir:
        tmp_out = Path(tmpdir) / "magic_div_gen_out.h"
        r_out = subprocess.run(
            [lean_bin, "--run", str(LEAN_FILE), "--out", str(tmp_out)],
            capture_output=True,
            text=True,
            check=False,
        )
        assert r_out.returncode == 0, (
            f"lean --run --out failed ({r_out.returncode}):\n{r_out.stdout}\n{r_out.stderr}"
        )
        out_bytes = tmp_out.read_bytes()

        r_chk_out = subprocess.run(
            [lean_bin, "--run", str(LEAN_FILE), "--check", str(tmp_out)],
            capture_output=True,
            text=True,
            check=False,
        )
        assert r_chk_out.returncode == 0, "--check failed on freshly --out generated file"

        tmp_bad = Path(tmpdir) / "magic_div_gen_drift.h"
        tmp_bad.write_bytes(out_bytes + b"\n/* drift */\n")
        r_chk_bad = subprocess.run(
            [lean_bin, "--run", str(LEAN_FILE), "--check", str(tmp_bad)],
            capture_output=True,
            text=True,
            check=False,
        )
        assert r_chk_bad.returncode != 0, "--check must fail when header drifts"

        tmp_crlf = Path(tmpdir) / "magic_div_gen_crlf.h"
        tmp_crlf.write_bytes(out_bytes.replace(b"\n", b"\r\n"))
        r_chk_crlf = subprocess.run(
            [lean_bin, "--run", str(LEAN_FILE), "--check", str(tmp_crlf)],
            capture_output=True,
            text=True,
            check=False,
        )
        assert r_chk_crlf.returncode != 0, "--check must fail on CRLF line endings"

        r_usage = subprocess.run(
            [lean_bin, "--run", str(LEAN_FILE), "--invalid-flag"],
            capture_output=True,
            text=True,
            check=False,
        )
        assert r_usage.returncode == 2, f"Expected exit code 2 on invalid CLI args, got {r_usage.returncode}"

    # 3. Verify bare `lean --run` stdout exact SHA-256 parity with on-disk header & --out file.
    r_gen = subprocess.run(
        [lean_bin, "--run", str(LEAN_FILE)],
        capture_output=True,
        check=False,
    )
    assert r_gen.returncode == 0, (
        f"lean --run failed ({r_gen.returncode}):\n{r_gen.stderr.decode('utf-8', errors='replace')}"
    )
    # Strip leading `#print axioms` diagnostic lines emitted by Lean before `main()` runs
    raw_lines = r_gen.stdout.splitlines(keepends=True)
    hdr_lines = [
        ln for ln in raw_lines
        if b"depends on axioms:" not in ln and b"does not depend on any axioms" not in ln
    ]
    emitted_bytes = b"".join(hdr_lines)
    disk_bytes = HEADER_FILE.read_bytes()

    emitted_sha = hashlib.sha256(emitted_bytes).hexdigest()
    disk_sha = hashlib.sha256(disk_bytes).hexdigest()
    out_sha = hashlib.sha256(out_bytes).hexdigest()
    assert emitted_bytes == disk_bytes and emitted_sha == disk_sha, (
        f"SHA-256 mismatch between lean --run and {HEADER_FILE}:\n"
        f"  emitted: {emitted_sha} ({len(emitted_bytes)} bytes)\n"
        f"  on disk: {disk_sha} ({len(disk_bytes)} bytes)"
    )
    assert out_bytes == disk_bytes and out_sha == disk_sha, (
        f"SHA-256 mismatch between --out and {HEADER_FILE}:\n"
        f"  --out  : {out_sha} ({len(out_bytes)} bytes)\n"
        f"  on disk: {disk_sha} ({len(disk_bytes)} bytes)"
    )

    # Zero CRLF / CR bytes.
    assert b"\r\n" not in disk_bytes, f"CRLF found in {HEADER_FILE}"
    assert b"\r" not in disk_bytes, f"CR byte found in {HEADER_FILE}"

    header_text = disk_bytes.decode("utf-8")
    # Zero C++ reserved-identifier macro redefinitions (#define _Static_assert / #undef _Static_assert).
    assert re.search(r"^\s*#\s*define\s+_Static_assert\b", header_text, flags=re.MULTILINE) is None, (
        f"Forbidden reserved-identifier `#define _Static_assert` found in {HEADER_FILE}"
    )
    assert re.search(r"^\s*#\s*undef\s+_Static_assert\b", header_text, flags=re.MULTILINE) is None, (
        f"Forbidden reserved-identifier `#undef _Static_assert` found in {HEADER_FILE}"
    )
    assert "#define ZC_MAGIC_STATIC_ASSERT(cond, msg) static_assert(cond, msg)" in header_text, (
        f"Missing C++ ZC_MAGIC_STATIC_ASSERT macro in {HEADER_FILE}"
    )
    assert "#define ZC_MAGIC_STATIC_ASSERT(cond, msg) _Static_assert(cond, msg)" in header_text, (
        f"Missing C11 ZC_MAGIC_STATIC_ASSERT macro in {HEADER_FILE}"
    )

    # Zero heap allocators anywhere in raw header text or C11 code.
    assert re.search(r"\b(malloc|calloc|realloc|free)\b", header_text) is None, (
        f"Forbidden allocator token found in {HEADER_FILE}"
    )
    code_only = strip_c_comments(header_text)
    assert re.search(r"\b(malloc|calloc|realloc|free)\b", code_only) is None, (
        f"Forbidden allocator identifier found in C11 code of {HEADER_FILE}"
    )
    assert "<stdlib.h>" not in header_text, f"Unexpected <stdlib.h> include in {HEADER_FILE}"

    static_assert_count = len(
        re.findall(r"^\s*ZC_MAGIC_STATIC_ASSERT\s*\(", code_only, flags=re.MULTILINE)
    )
    expected_sa = len(EXPECTED_DIVISORS) * 3 + len(EXPECTED_STRIDES) * 6
    assert static_assert_count == expected_sa, (
        f"Expected {expected_sa} ZC_MAGIC_STATIC_ASSERT checks, found {static_assert_count}"
    )

    print(
        f"[OK] Exact SHA-256 & --check/--out parity: {disk_sha} "
        f"({len(disk_bytes)} bytes, 0 CRLF, 0 #define _Static_assert, "
        f"0 allocators, {static_assert_count} ZC_MAGIC_STATIC_ASSERTs)"
    )
    return header_text


def parse_u32_macro(text: str, name: str) -> int:
    m = re.search(rf"^#define\s+{re.escape(name)}\s+(0x[0-9A-Fa-f]+|[0-9]+)u\b", text, flags=re.MULTILINE)
    assert m is not None, f"Missing macro `#define {name} ...u` in {HEADER_FILE}"
    return int(m.group(1), 0)


def verify_emitted_magic_constants(header_text: str) -> None:
    count = parse_u32_macro(header_text, "ZC_MAGIC_GEN_COUNT")
    assert count == len(EXPECTED_DIVISORS)

    found_divs = sorted(
        int(m.group(1))
        for m in re.finditer(r"^#define\s+ZC_MAGIC_GEN_D([0-9]+)_DIV\b", header_text, flags=re.MULTILINE)
    )
    assert found_divs == EXPECTED_DIVISORS, f"Divisor table mismatch: {found_divs} != {EXPECTED_DIVISORS}"

    mulshift_n = 0
    addshift_n = 0
    for d in EXPECTED_DIVISORS:
        prefix = f"ZC_MAGIC_GEN_D{d}"
        d_val = parse_u32_macro(header_text, f"{prefix}_DIV")
        mult = parse_u32_macro(header_text, f"{prefix}_MULT")
        shift = parse_u32_macro(header_text, f"{prefix}_SHIFT")
        is_add = parse_u32_macro(header_text, f"{prefix}_IS_ADD_SHIFT")

        assert d_val == d
        assert 0 <= mult < W32
        assert is_add in (0, 1)

        # Verify emitted struct initializer, lookup switch case, IS_ADD_SHIFT assert, and overflow-proof upper bound.
        assert f"static const ZcMagicGenEntry {prefix} = {{" in header_text, (
            f"Missing static const struct {prefix}"
        )
        assert f"case {d}u: return &{prefix};" in header_text, (
            f"Missing lookup switch case for d = {d}"
        )
        assert f"{prefix}_IS_ADD_SHIFT == {is_add}u" in header_text, (
            f"Missing ZC_MAGIC_STATIC_ASSERT check on {prefix}_IS_ADD_SHIFT"
        )
        assert "/ (uint64_t)0xFFFFFFFFu" in header_text, (
            "Missing overflow-proof GM upper-bound ZC_MAGIC_STATIC_ASSERT"
        )

        B = 1 << (32 + shift)
        if is_add == 1:
            addshift_n += 1
            assert 1 <= shift <= 32
            M_eff = W32 + mult
        else:
            mulshift_n += 1
            assert 0 <= shift < 32
            M_eff = mult

        # 1. Exact Granlund-Montgomery integer inequalities.
        assert B <= M_eff * d
        err = M_eff * d - B
        assert err * U32_MAX < B

        # 2. Exact rational Fraction error check: 0 <= M_eff/B - 1/d < 1 / (d * (2^32 - 1)).
        frac_err = Fraction(M_eff, B) - Fraction(1, d)
        assert frac_err >= Fraction(0, 1)
        assert frac_err * U32_MAX < Fraction(1, d)

        # 3. Verify exactness on boundary + worst-case rounding cliffs.
        q_max = U32_MAX // d
        m_max = q_max * d
        xs = sorted({
            0, 1, 2, d - 1, d, d + 1,
            (1 << 31) - 1, 1 << 31, (1 << 31) + 1,
            max(0, m_max - 1), m_max,
            U32_MAX - 2, U32_MAX - 1, U32_MAX,
        })
        for x in xs:
            q0 = (x * mult) >> 32
            assert 0 <= q0 <= x < W32
            if is_add == 1:
                t = q0 + ((x - q0) >> 1)
                assert t == ((x + q0) >> 1)
                assert 0 <= t < W32
                q = t >> (shift - 1)
            else:
                q = q0 >> shift
            assert q == x // d
            assert q * d <= x
            assert x - q * d == x % d

    assert mulshift_n == 18 and addshift_n == 2

    # Verify d = 7 and d = 1404 genuinely fail 32-bit mul-shift at floor(log2 d).
    for d_add in (7, 1404):
        l = d_add.bit_length() - 1
        B_lo = 1 << (32 + l)
        M_lo = (B_lo + d_add - 1) // d_add
        frac_err_lo = Fraction(M_lo, B_lo) - Fraction(1, d_add)
        assert frac_err_lo * U32_MAX >= Fraction(1, d_add)

    print(
        f"[OK] Exact Fraction & integer audit of {count} emitted magic divisors "
        f"({mulshift_n} mul-shift, {addshift_n} add-shift)"
    )


def verify_emitted_stride_constants(header_text: str) -> None:
    count = parse_u32_macro(header_text, "ZC_SOA_STRIDE_GEN_COUNT")
    assert count == len(EXPECTED_STRIDES)

    for macro, n_elems, elem_bytes, line_bytes, exp_bytes, exp_elems in EXPECTED_STRIDES:
        sb = parse_u32_macro(header_text, macro)
        se = parse_u32_macro(header_text, f"{macro}_ELEMS")
        sl = parse_u32_macro(header_text, f"{macro}_LINES")

        assert sb == exp_bytes
        assert se == exp_elems
        assert sl * line_bytes == sb
        assert sb >= n_elems * elem_bytes
        assert sb % line_bytes == 0
        assert (sb // line_bytes) % 2 == 1
        assert sb < n_elems * elem_bytes + 2 * line_bytes
        assert se * elem_bytes == sb
        assert se >= n_elems

        # Exact overhead fraction strictly < 2 cache lines.
        overhead_lines = Fraction(sb - n_elems * elem_bytes, line_bytes)
        assert Fraction(0, 1) <= overhead_lines < Fraction(2, 1)

        # Verify exact coprimality and zero-collision bijection for 64 and 128 sets.
        odd_lines = sb // line_bytes
        for num_sets in (64, 128):
            assert math.gcd(odd_lines, num_sets) == 1
            for base in (0, 64, 128, 1337, 4096):
                for idx in (0, 1, 15, 31, n_elems // 2, n_elems - 1):
                    sets = {
                        ((base + f * sb + idx * elem_bytes) // line_bytes) % num_sets
                        for f in range(num_sets)
                    }
                    assert len(sets) == num_sets

    print(
        f"[OK] Exact Fraction & conflict-freedom audit of {count} emitted SoA stride constants "
        f"(0 collisions across 64 & 128 sets)"
    )


def main() -> int:
    lean_bin = find_lean()
    verify_lean_and_axioms(lean_bin)
    header_text = verify_sha256_parity_and_hygiene(lean_bin)
    verify_emitted_magic_constants(header_text)
    verify_emitted_stride_constants(header_text)
    print("[PASS] test_magic_div_gen.py: all Lean 4 <-> C11 certified codegen checks passed!")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
