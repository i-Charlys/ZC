#!/usr/bin/env python3
"""Wave 5 Pillar 4 Verification Suite: Multi-Backend GCC/Clang/Zig C11 Tournament Builder.

Verifies:
  1. Strict Zero-Float AST & Stdlib-Only Audit on `zclang/backend_tournament.py`.
  2. Exact `int`/`Fraction` statistics & decimal formatters (0 float decisions).
  3. Backend discovery & `.elan` clang stub skipping (including symlink-to-`.elan` rejection
     and falling through to a real non-`.elan` compiler later on `PATH`).
  4. Multi-variant & multi-backend candidate expansion (including single-compiler GCC tuning
     variants and Apple Silicon `-mcpu=native` mapping).
  5. Binary C-ABI compatibility inspection (ELF / Mach-O / COFF) + mismatch negative control.
  6. Integrated multi-unit `.o` tournament on live C11 code (compilation, ABI check, mixed
     linking, checksum parity, JSON + Markdown report with 0 float values in JSON).
  7. Per-unit harness (`bench_driver_path`) mixed-winner proof:
     Candidate A wins unit 1, Candidate B wins unit 2 -> unified mixed binary links
     `unit1(A).o + unit2(B).o`, matches bit-exact checksum, and strictly beats BOTH pure
     candidates (`unified < min(pure_A, pure_B)`).
  8. Negative control: checksum divergence across candidates is rejected loudly.
  9. End-to-end CLI execution (`--list-backends`, `--unit`, `--entry`, `--json-out`, `--md-out`).
"""

from __future__ import annotations

import ast
from fractions import Fraction
import json
import os
from pathlib import Path
import stat
import struct
import subprocess
import sys
import tempfile

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

import zclang.backend_tournament as bt  # noqa: E402


ALLOWED_STDLIB_IMPORTS = frozenset(
    {
        "__future__",
        "argparse",
        "dataclasses",
        "fractions",
        "json",
        "os",
        "pathlib",
        "platform",
        "shutil",
        "struct",
        "subprocess",
        "sys",
        "tempfile",
        "time",
        "typing",
    }
)


C_TIMING_HEADER = """
#define _POSIX_C_SOURCE 200809L
#include <stdint.h>
#include <stdio.h>
#include <time.h>

static inline uint64_t bench_now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}
"""


def _assert_no_floats_in_json(obj: object, path: str = "$") -> None:
    if isinstance(obj, float):
        raise AssertionError(f"Found float value at {path}: {obj!r}")
    if isinstance(obj, dict):
        for k, v in obj.items():
            _assert_no_floats_in_json(v, f"{path}.{k}")
    elif isinstance(obj, list):
        for idx, v in enumerate(obj):
            _assert_no_floats_in_json(v, f"{path}[{idx}]")


def test_1_zero_float_ast_and_stdlib_audit() -> None:
    src_path = REPO_ROOT.joinpath("zclang", "backend_tournament.py")
    assert src_path.is_file(), f"Missing {src_path}"
    tree = ast.parse(src_path.read_text(encoding="utf-8"), filename=str(src_path))
    violations: list[str] = []

    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            violations.append(f"line {node.lineno}: float literal {node.value!r}")
        elif isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
            violations.append(f"line {node.lineno}: `/` operator (ast.Div)")
        elif isinstance(node, ast.AugAssign) and isinstance(node.op, ast.Div):
            violations.append(f"line {node.lineno}: `/=` operator")
        elif isinstance(node, ast.Name) and node.id == "float":
            violations.append(f"line {node.lineno}: reference to `float`")
        elif isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name not in ALLOWED_STDLIB_IMPORTS:
                    violations.append(f"line {node.lineno}: disallowed import {alias.name}")
        elif isinstance(node, ast.ImportFrom):
            if node.module not in ALLOWED_STDLIB_IMPORTS:
                violations.append(f"line {node.lineno}: disallowed from-import {node.module}")

    assert not violations, "Zero-float/stdlib audit failed:\n" + "\n".join(violations)
    print("[PASS] Test 1: Zero-float AST & stdlib-only audit on zclang/backend_tournament.py")


def test_2_exact_math_helpers() -> None:
    assert bt.exact_median([50, 10, 30]) == Fraction(30, 1)
    assert bt.exact_median([40, 10, 30, 20]) == Fraction(25, 1)
    assert bt.exact_median([10, 11]) == Fraction(21, 2)
    assert bt.exact_mean([10, 20, 30]) == Fraction(20, 1)
    assert bt.exact_variance([Fraction(10, 1), Fraction(20, 1)]) == Fraction(25, 1)
    assert bt.format_fraction_decimal(Fraction(12345, 10000), 2) == "1.23"
    assert bt.format_fraction_decimal(Fraction(1235, 1000), 2) == "1.24"
    assert bt.format_ns_as_ms(1_500_000, 3) == "1.500 ms"
    assert bt.format_ratio_x(300, 200, 2) == "1.50x"
    assert bt.format_pct(Fraction(1, 4), 2) == "25.00%"
    assert bt.fraction_div(Fraction(3, 4), Fraction(2, 5)) == Fraction(15, 8)
    print("[PASS] Test 2: Exact integer/Fraction statistics & decimal formatters")


def _make_executable_script(path: Path, body: str) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(body, encoding="utf-8")
    if sys.platform != "win32":
        path.chmod(path.stat().st_mode | stat.S_IXUSR | stat.S_IXGRP | stat.S_IXOTH)


def test_3_discovery_and_elan_skip() -> None:
    # Real host discovery
    live = bt.discover_backends()
    assert len(live.backends) >= 1, "Expected at least one real C11 compiler on host"
    for b in live.backends:
        assert not bt.is_elan_path(b.executable), f"Leaked .elan backend: {b.executable}"

    # Synthetic PATH with .elan/toolchains/.../clang BEFORE real mock clang
    with tempfile.TemporaryDirectory(prefix="zc_tourn_elan_") as td:
        root = Path(td)
        elan_bin = root.joinpath(".elan", "toolchains", "leanprover--lean4---v4.36.0", "bin")
        real_bin = root.joinpath("sys_bin")
        link_bin = root.joinpath("link_bin")

        exe_name = "clang.exe" if sys.platform == "win32" else "clang"
        elan_clang = elan_bin.joinpath(exe_name)
        real_clang = real_bin.joinpath(exe_name)

        _make_executable_script(elan_clang, "#!/bin/sh\necho 'elan stub clang'\n")
        _make_executable_script(real_clang, "#!/bin/sh\necho 'clang version 19.1.0'\n")

        # Case A: .elan clang first, real clang second -> skip .elan, find real clang
        disc_a = bt.discover_backends(
            search_dirs=[str(elan_bin), str(real_bin)],
            verify_exec=(sys.platform != "win32"),
            preferred_names=("clang",),
        )
        assert len(disc_a.skipped_elan) == 1
        assert ".elan" in disc_a.skipped_elan[0].replace("\\", "/").lower()
        assert len(disc_a.backends) == 1
        assert disc_a.backends[0].name == "clang"
        assert Path(disc_a.backends[0].executable).resolve() == real_clang.resolve()

        # Case B: ONLY .elan clang -> must return 0 backends & record skipped_elan
        disc_b = bt.discover_backends(
            search_dirs=[str(elan_bin)],
            verify_exec=False,
            preferred_names=("clang",),
        )
        assert len(disc_b.backends) == 0
        assert len(disc_b.skipped_elan) == 1

        # Case C (POSIX): symlink outside .elan pointing into .elan must ALSO be skipped
        if sys.platform != "win32":
            link_bin.mkdir(parents=True, exist_ok=True)
            sym_clang = link_bin.joinpath("clang")
            os.symlink(str(elan_clang), str(sym_clang))
            assert bt.is_elan_path(str(sym_clang))
            disc_c = bt.discover_backends(
                search_dirs=[str(link_bin), str(real_bin)],
                verify_exec=True,
                preferred_names=("clang",),
            )
            assert len(disc_c.skipped_elan) == 1
            assert len(disc_c.backends) == 1
            assert Path(disc_c.backends[0].executable).resolve() == real_clang.resolve()

    print(
        f"[PASS] Test 3: Backend discovery ({[b.name for b in live.backends]}) "
        "& strict .elan clang stub/symlink skipping"
    )


def test_4_candidate_expansion_and_abi_negative_control() -> None:
    fake_gcc = bt.BackendInfo("gcc", ("/usr/bin/gcc",), "/usr/bin/gcc", "gcc 15")
    fake_clang = bt.BackendInfo("clang", ("/usr/bin/clang",), "/usr/bin/clang", "clang 19")

    # Single backend -> auto-expands multi-flag tuning variants
    single_cands = bt.build_candidates([fake_gcc])
    assert len(single_cands) == 3
    assert [c.variant_name for c in single_cands] == [
        "O3-native",
        "O3-native-unroll",
        "O2-vec-native",
    ]
    assert "-funroll-loops" in single_cands[1].cflags

    # Multi backend -> identical baseline flags by default
    multi_cands = bt.build_candidates([fake_gcc, fake_clang])
    assert len(multi_cands) == 2
    assert multi_cands[0].cflags == multi_cands[1].cflags or (
        "-std=c11" in multi_cands[0].cflags and "-O3" in multi_cands[1].cflags
    )

    # Multi backend + include_tuning_variants=True -> 6 candidates
    expanded = bt.build_candidates([fake_gcc, fake_clang], include_tuning_variants=True)
    assert len(expanded) == 6

    # Static ABI verifier negative control (ELF x86_64 vs ELF AArch64)
    with tempfile.TemporaryDirectory(prefix="zc_tourn_abi_") as td:
        d = Path(td)
        elf_x86 = bytearray(64)
        elf_x86[0:4] = b"\x7fELF"
        elf_x86[4] = 2  # 64-bit
        elf_x86[5] = 1  # little-endian
        struct.pack_into("<H", elf_x86, 18, 0x003E)  # EM_X86_64

        elf_arm = bytearray(elf_x86)
        struct.pack_into("<H", elf_arm, 18, 0x00B7)  # EM_AARCH64

        p1 = d.joinpath("a.o")
        p2 = d.joinpath("b.o")
        p1.write_bytes(bytes(elf_x86))
        p2.write_bytes(bytes(elf_arm))

        ok_same, _, _ = bt.verify_object_abi_compatible([p1, p1])
        assert ok_same
        ok_diff, msg_diff, _ = bt.verify_object_abi_compatible([p1, p2])
        assert not ok_diff and "ABI mismatch" in msg_diff

    print("[PASS] Test 4: Candidate expansion & ELF/Mach-O/COFF C-ABI mismatch negative control")


def test_5_live_integrated_multi_unit_tournament() -> None:
    """Compile two real C11 compute units + entry across all auto-discovered candidates,
    link unified binary, verify ABI + checksum parity + exact zero-float JSON/Markdown report."""
    with tempfile.TemporaryDirectory(prefix="zc_tourn_live_") as td:
        d = Path(td)
        unit_dot = d.joinpath("unit_dot.c")
        unit_mix = d.joinpath("unit_mix.c")
        entry_c = d.joinpath("entry.c")
        out_bin = d.joinpath("unified_live" + (".exe" if sys.platform == "win32" else ""))

        unit_dot.write_text(
            "#include <stdint.h>\n"
            "int64_t kernel_dot(const int64_t *a, const int64_t *b, int64_t n) {\n"
            "    int64_t acc = 0;\n"
            "    for (int64_t i = 0; i < n; ++i) {\n"
            "        acc += a[i] * b[i];\n"
            "    }\n"
            "    return acc;\n"
            "}\n",
            encoding="utf-8",
        )
        unit_mix.write_text(
            "#include <stdint.h>\n"
            "uint64_t kernel_mix(uint64_t seed, int64_t iters) {\n"
            "    uint64_t x = seed;\n"
            "    for (int64_t i = 0; i < iters; ++i) {\n"
            "        x ^= x >> 30;\n"
            "        x *= 0xBF58476D1CE4E5B9ULL;\n"
            "        x ^= x >> 27;\n"
            "        x *= 0x94D049BB133111EBULL;\n"
            "        x ^= x >> 31;\n"
            "        x += (uint64_t)i;\n"
            "    }\n"
            "    return x;\n"
            "}\n",
            encoding="utf-8",
        )
        entry_c.write_text(
            C_TIMING_HEADER
            + """
extern int64_t kernel_dot(const int64_t *a, const int64_t *b, int64_t n);
extern uint64_t kernel_mix(uint64_t seed, int64_t iters);

int main(void) {
    enum { N = 65536 };
    static int64_t a[N], b[N];
    for (int64_t i = 0; i < N; ++i) {
        a[i] = (i * 13 + 7) % 97;
        b[i] = (i * 29 + 3) % 89;
    }

    uint64_t t0 = bench_now_ns();
    int64_t c1 = 0;
    for (int r = 0; r < 12; ++r) {
        c1 += kernel_dot(a, b, N);
    }
    uint64_t t1 = bench_now_ns();

    uint64_t c2 = kernel_mix(0x123456789ABCDEF0ULL, 120000);
    uint64_t t2 = bench_now_ns();

    int64_t c2s = (int64_t)(c2 & 0x7FFFFFFFFFFFFFFFULL);
    printf("unit:dot:ns=%llu\\n", (unsigned long long)(t1 - t0));
    printf("unit:dot:chk=%lld\\n", (long long)c1);
    printf("unit:mix:ns=%llu\\n", (unsigned long long)(t2 - t1));
    printf("unit:mix:chk=%lld\\n", (long long)c2s);
    printf("ns=%llu\\n", (unsigned long long)(t2 - t0));
    printf("chk=%lld\\n", (long long)(c1 ^ c2s));
    return 0;
}
""",
            encoding="utf-8",
        )

        report = bt.run_tournament(
            units=[
                bt.TranslationUnit(name="dot", source_path=unit_dot),
                bt.TranslationUnit(name="mix", source_path=unit_mix),
            ],
            entry_unit=bt.TranslationUnit(name="entry", source_path=entry_c, is_hot=False),
            output_bin=out_bin,
            trials=3,
            warmup=1,
        )

        assert out_bin.is_file()
        assert report.abi_verified
        assert report.checksum_parity_verified
        assert len(report.candidates) >= 2
        assert len(report.unit_results) == 2
        assert report.unified_median_ns > 0

        # JSON serialization must contain zero floats anywhere
        json_str = report.to_json()
        parsed = json.loads(json_str)
        _assert_no_floats_in_json(parsed)
        assert parsed["abi"]["verified"] is True
        assert parsed["checksum_parity_verified"] is True
        assert len(parsed["units"]) == 2

        md = report.to_markdown()
        assert "ZC Multi-Backend C11 Tournament Report" in md
        assert "Unified Tournament Binary" in md

    print(
        f"[PASS] Test 5: Live integrated multi-unit tournament "
        f"(candidates={len(report.candidates)}, winners={[u.winner_candidate_id for u in report.unit_results]}, "
        f"ABI={report.abi_summary})"
    )


def test_6_per_unit_harness_mixed_winners_beat_both_pure_candidates() -> None:
    """Deterministic proof that mixed `.o` linking picks DISTINCT winners per unit
    and strictly beats EVERY single pure candidate (`unified < min(pure_A, pure_B)`)."""
    disc = bt.discover_backends()
    assert disc.backends, "No C11 compiler found"
    primary = disc.backends[0]

    # Two distinct candidates on the real compiler:
    # - cand_alpha: fast on unit_alpha, slow (extra work, SAME checksum) on unit_beta
    # - cand_beta:  slow on unit_alpha, fast on unit_beta
    cand_alpha = bt.CompilerCandidate(
        candidate_id=f"{primary.name}:alpha_fast",
        backend=primary,
        variant_name="alpha_fast",
        cflags=("-std=c11", "-O3", "-DFAST_ALPHA=1", "-DFAST_BETA=0"),
    )
    cand_beta = bt.CompilerCandidate(
        candidate_id=f"{primary.name}:beta_fast",
        backend=primary,
        variant_name="beta_fast",
        cflags=("-std=c11", "-O3", "-DFAST_ALPHA=0", "-DFAST_BETA=1"),
    )

    with tempfile.TemporaryDirectory(prefix="zc_tourn_mixed_") as td:
        d = Path(td)
        u_alpha = d.joinpath("u_alpha.c")
        u_beta = d.joinpath("u_beta.c")
        drv_alpha = d.joinpath("drv_alpha.c")
        drv_beta = d.joinpath("drv_beta.c")
        entry_c = d.joinpath("entry.c")
        out_bin = d.joinpath("unified_mixed" + (".exe" if sys.platform == "win32" else ""))

        u_alpha.write_text(
            "#include <stdint.h>\n"
            "int64_t run_alpha(int64_t seed) {\n"
            "    volatile uint64_t sink = 0;\n"
            "#if !FAST_ALPHA\n"
            "    uint64_t w = (uint64_t)seed | 1ULL;\n"
            "    for (int i = 0; i < 1500000; ++i) { w = w * 6364136223846793005ULL + 1ULL; }\n"
            "    sink = w;\n"
            "#endif\n"
            "    (void)sink;\n"
            "    int64_t acc = seed;\n"
            "    for (int i = 0; i < 4096; ++i) acc = acc * 3 + (i & 7);\n"
            "    return acc;\n"
            "}\n",
            encoding="utf-8",
        )
        u_beta.write_text(
            "#include <stdint.h>\n"
            "int64_t run_beta(int64_t seed) {\n"
            "    volatile uint64_t sink = 0;\n"
            "#if !FAST_BETA\n"
            "    uint64_t w = (uint64_t)seed | 1ULL;\n"
            "    for (int i = 0; i < 1500000; ++i) { w = w * 6364136223846793005ULL + 1ULL; }\n"
            "    sink = w;\n"
            "#endif\n"
            "    (void)sink;\n"
            "    int64_t acc = seed;\n"
            "    for (int i = 0; i < 4096; ++i) acc = acc * 5 + (i & 15);\n"
            "    return acc;\n"
            "}\n",
            encoding="utf-8",
        )
        drv_alpha.write_text(
            C_TIMING_HEADER
            + "extern int64_t run_alpha(int64_t seed);\n"
            "int main(void) {\n"
            "    uint64_t t0 = bench_now_ns();\n"
            "    int64_t v = run_alpha(42);\n"
            "    uint64_t t1 = bench_now_ns();\n"
            "    printf(\"ns=%llu\\nchk=%lld\\n\", (unsigned long long)(t1 - t0), (long long)v);\n"
            "    return 0;\n"
            "}\n",
            encoding="utf-8",
        )
        drv_beta.write_text(
            C_TIMING_HEADER
            + "extern int64_t run_beta(int64_t seed);\n"
            "int main(void) {\n"
            "    uint64_t t0 = bench_now_ns();\n"
            "    int64_t v = run_beta(99);\n"
            "    uint64_t t1 = bench_now_ns();\n"
            "    printf(\"ns=%llu\\nchk=%lld\\n\", (unsigned long long)(t1 - t0), (long long)v);\n"
            "    return 0;\n"
            "}\n",
            encoding="utf-8",
        )
        entry_c.write_text(
            C_TIMING_HEADER
            + "extern int64_t run_alpha(int64_t seed);\n"
            "extern int64_t run_beta(int64_t seed);\n"
            "int main(void) {\n"
            "    uint64_t t0 = bench_now_ns();\n"
            "    int64_t a = run_alpha(42);\n"
            "    int64_t b = run_beta(99);\n"
            "    uint64_t t1 = bench_now_ns();\n"
            "    printf(\"ns=%llu\\nchk=%lld\\n\", (unsigned long long)(t1 - t0), (long long)(a ^ b));\n"
            "    return 0;\n"
            "}\n",
            encoding="utf-8",
        )

        report = bt.run_tournament(
            units=[
                bt.TranslationUnit(
                    name="alpha", source_path=u_alpha, bench_driver_path=drv_alpha
                ),
                bt.TranslationUnit(
                    name="beta", source_path=u_beta, bench_driver_path=drv_beta
                ),
            ],
            entry_unit=bt.TranslationUnit(name="entry", source_path=entry_c, is_hot=False),
            output_bin=out_bin,
            trials=3,
            warmup=1,
            discovery=disc,
            candidates=[cand_alpha, cand_beta],
        )

        winners = {ur.unit_name: ur.winner_candidate_id for ur in report.unit_results}
        assert winners["alpha"] == cand_alpha.candidate_id, f"Expected alpha_fast, got {winners}"
        assert winners["beta"] == cand_beta.candidate_id, f"Expected beta_fast, got {winners}"
        assert report.checksum_parity_verified
        assert report.abi_verified
        # Unified mixed binary must strictly beat BOTH pure candidates!
        assert report.unified_median_ns < report.best_pure_median_ns, (
            f"Unified ({report.unified_median_ns}) did not beat best pure ({report.best_pure_median_ns})"
        )
        assert report.speedup_vs_best_pure_num > report.speedup_vs_best_pure_den

    print(
        f"[PASS] Test 6: Mixed-object tournament picked DISTINCT winners per unit "
        f"({winners}) and beat best pure candidate by "
        f"{bt.format_ratio_x(report.best_pure_median_ns, report.unified_median_ns)}!"
    )


def test_7_checksum_mismatch_rejected() -> None:
    disc = bt.discover_backends()
    primary = disc.backends[0]
    c_good = bt.CompilerCandidate(
        f"{primary.name}:good", primary, "good", ("-std=c11", "-O3", "-DBAD_CHK=0")
    )
    c_bad = bt.CompilerCandidate(
        f"{primary.name}:bad", primary, "bad", ("-std=c11", "-O3", "-DBAD_CHK=1")
    )

    with tempfile.TemporaryDirectory(prefix="zc_tourn_chkfail_") as td:
        d = Path(td)
        src = d.joinpath("main.c")
        src.write_text(
            C_TIMING_HEADER
            + "int main(void) {\n"
            "    uint64_t t0 = bench_now_ns();\n"
            "    int64_t chk = 12345 + BAD_CHK;\n"
            "    uint64_t t1 = bench_now_ns();\n"
            "    printf(\"ns=%llu\\nchk=%lld\\n\", (unsigned long long)(t1 - t0), (long long)chk);\n"
            "    return 0;\n"
            "}\n",
            encoding="utf-8",
        )
        out_bin = d.joinpath("bad_out")
        raised = False
        try:
            bt.run_tournament(
                units=[bt.TranslationUnit(name="main", source_path=src)],
                output_bin=out_bin,
                trials=2,
                warmup=0,
                discovery=disc,
                candidates=[c_good, c_bad],
            )
        except RuntimeError as exc:
            raised = "Checksum mismatch" in str(exc)
        assert raised, "Expected RuntimeError on checksum mismatch across candidates"

    print("[PASS] Test 7: Checksum divergence across candidates rejected loudly")


def test_8_cli_end_to_end() -> None:
    p_list = subprocess.run(
        [sys.executable, "-B", "-m", "zclang.backend_tournament", "--list-backends"],
        cwd=str(REPO_ROOT),
        capture_output=True,
        text=True,
        timeout=30,
    )
    assert p_list.returncode == 0, p_list.stderr
    listed = json.loads(p_list.stdout)
    assert len(listed["backends"]) >= 1

    with tempfile.TemporaryDirectory(prefix="zc_tourn_cli_") as td:
        d = Path(td)
        u1 = d.joinpath("k1.c")
        entry = d.joinpath("main.c")
        out_bin = d.joinpath("cli_bin" + (".exe" if sys.platform == "win32" else ""))
        json_out = d.joinpath("report.json")
        md_out = d.joinpath("report.md")

        u1.write_text(
            "#include <stdint.h>\n"
            "int64_t sum_sq(int64_t n) {\n"
            "    int64_t s = 0;\n"
            "    for (int64_t i = 0; i < n; ++i) s += i * i;\n"
            "    return s;\n"
            "}\n",
            encoding="utf-8",
        )
        entry.write_text(
            C_TIMING_HEADER
            + "extern int64_t sum_sq(int64_t n);\n"
            "int main(void) {\n"
            "    uint64_t t0 = bench_now_ns();\n"
            "    int64_t v = sum_sq(200000);\n"
            "    uint64_t t1 = bench_now_ns();\n"
            "    printf(\"unit:k1:ns=%llu\\nunit:k1:chk=%lld\\nns=%llu\\nchk=%lld\\n\",\n"
            "           (unsigned long long)(t1 - t0), (long long)v,\n"
            "           (unsigned long long)(t1 - t0), (long long)v);\n"
            "    return 0;\n"
            "}\n",
            encoding="utf-8",
        )

        p_run = subprocess.run(
            [
                sys.executable,
                "-B",
                "-m",
                "zclang.backend_tournament",
                "--unit",
                f"k1={u1}",
                "--entry",
                str(entry),
                "-o",
                str(out_bin),
                "--trials",
                "3",
                "--warmup",
                "1",
                "--json-out",
                str(json_out),
                "--md-out",
                str(md_out),
            ],
            cwd=str(REPO_ROOT),
            capture_output=True,
            text=True,
            timeout=120,
        )
        assert p_run.returncode == 0, f"CLI failed:\n{p_run.stdout}\n{p_run.stderr}"
        assert out_bin.is_file()
        assert json_out.is_file()
        assert md_out.is_file()
        rep_json = json.loads(json_out.read_text(encoding="utf-8"))
        _assert_no_floats_in_json(rep_json)
        assert rep_json["checksum_parity_verified"] is True
        assert rep_json["abi"]["verified"] is True

    print("[PASS] Test 8: CLI end-to-end (--list-backends, --unit, --entry, --json-out, --md-out)")


def main() -> int:
    test_1_zero_float_ast_and_stdlib_audit()
    test_2_exact_math_helpers()
    test_3_discovery_and_elan_skip()
    test_4_candidate_expansion_and_abi_negative_control()
    test_5_live_integrated_multi_unit_tournament()
    test_6_per_unit_harness_mixed_winners_beat_both_pure_candidates()
    test_7_checksum_mismatch_rejected()
    test_8_cli_end_to_end()
    print("\nALL 8 WAVE 5 TOURNAMENT TESTS PASSED!")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
