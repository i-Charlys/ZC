#!/usr/bin/env python3
"""BrokenZC Adversarial Mutator (Part 2 of Missing Tool T*).

Inspired by MathArena BrokenArXiv & ProofRank.
Pure Python 3 stdlib only — zero float assertions, exact int / Fraction metrics.

Verifies that ZC (`bin/zc --strict-syntax` and self-hosted `zc1` where supported)
achieves a 100% rejection rate (0 silent miscompiles / 0 bluffing) against
deterministic single-edit semantic, syntax, exclusivity, region, Farkas, and
binary `ZcCapsule v3` tampering mutants.

Usage:
    python3 tools/zc_bootstrap_gate/broken_zc_mutator.py --selftest --json
    python3 tools/zc_bootstrap_gate/broken_zc_mutator.py --selftest
"""

from __future__ import annotations

import argparse
from dataclasses import dataclass
from fractions import Fraction
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile
from typing import Dict, List, Optional, Tuple

# Locate ZC repository root from tools/zc_bootstrap_gate/broken_zc_mutator.py
REPO_ROOT = Path(__file__).resolve().parents[2]
BIN_ZC = REPO_ROOT / "bin" / "zc"
EXAMPLES_DIR = REPO_ROOT / "examples"

if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

ERROR_CODE_RE = re.compile(r"\bE\d{4}\b")


# ---------------------------------------------------------------------------
# Canonical Base Fixtures (must pass `bin/zc --strict-syntax` & `zc fmt --check`)
# ---------------------------------------------------------------------------

FIXTURE_BASIC_CANONICAL = """fn add_one(x: i64) -> i64 {
    y := x + 1
    return y
}

fn main() -> i64 {
    res := add_one(41)
    return res - 42
}
"""

FIXTURE_EXCLUSIVITY = """fn main() -> i64 {
    a := [1, 2, 3, 4]
    b := [5, 6, 7, 8]
    f := |x: i64[], y: i64[]| -> i64 {
        x[0] = 10
        y[0] = 20
        x[0]
    }
    return f(a[0..4], b[0..4])
}
"""

FIXTURE_REGION_SLICE = """fn smuggle(dst: &const i64[], src: const i64[]) {
    dst = src
}

fn main() -> i64 {
    base := [10, 20, 30]
    out := base[0..3]
    {
        local := [1, 2, 3]
        smuggle(&out, base[0..3])
        _ := local[0]
    }
    return out[0]
}
"""

FIXTURE_FARKAS_PAR = """fn main() -> i64 {
    a := [0; 32]
    par for i in 0..32 {
        a[i] = i + 1
    }
    return a[0]
}
"""

FIXTURE_CAPSULE_KERNEL = """fn kernel_mix(x: i64, y: i64) -> i64 {
    a := (x + y) * 3
    b := a ^ 7
    return b + x
}
"""


@dataclass(frozen=True)
class SourceMutantSpec:
    mutant_id: str
    category: str
    expected_code: str
    base_name: str
    base_source: str
    target_snippet: str
    replacement_snippet: str
    zc1_supported: bool


@dataclass(frozen=True)
class MutantResult:
    mutant_id: str
    category: str
    expected_code: str
    rejected: bool
    silent_miscompile: bool
    zc_returncode: int
    zc_observed_codes: List[str]
    zc_code_match: bool
    zc1_supported: bool
    zc1_rejected: Optional[bool]
    zc1_observed_codes: List[str]
    zc1_code_match: Optional[bool]
    edit_byte_delta: int
    detail: str


def _apply_single_edit(src: str, target: str, replacement: str, mutant_id: str) -> str:
    count = src.count(target)
    if count != 1:
        raise ValueError(
            f"Mutant {mutant_id}: expected target snippet to occur exactly once, found {count}"
        )
    return src.replace(target, replacement, 1)


def _extract_error_codes(text: str) -> List[str]:
    seen: List[str] = []
    for code in ERROR_CODE_RE.findall(text):
        if code not in seen:
            seen.append(code)
    return seen


def _run_cmd(cmd: List[str], *, cwd: Path = REPO_ROOT) -> Tuple[int, str, str]:
    proc = subprocess.run(
        cmd,
        cwd=str(cwd),
        capture_output=True,
        text=True,
        check=False,
    )
    return proc.returncode, proc.stdout, proc.stderr


def _resolve_zc1_binary() -> Optional[Path]:
    try:
        from zclang.driver import ensure_selfhost_zc1_binary

        p = ensure_selfhost_zc1_binary()
        if p is not None and Path(p).is_file():
            return Path(p)
    except Exception:
        pass
    cache_dir = REPO_ROOT / ".zc-cache" / "zc1"
    if cache_dir.is_dir():
        candidates = sorted(
            (p for p in cache_dir.iterdir() if p.is_file() and p.name.startswith("zc1_")),
            key=lambda p: p.stat().st_mtime,
            reverse=True,
        )
        if candidates:
            return candidates[0]
    return None


def _verify_base_fixture(name: str, src: str, tmpdir: Path) -> None:
    """Assert that every base fixture is canonical (`zc fmt --check` + `--strict-syntax`)."""
    p = tmpdir / f"base_{name}.zc"
    p.write_text(src, encoding="utf-8")

    rc_fmt, out_fmt, err_fmt = _run_cmd([str(BIN_ZC), "fmt", "--check", str(p)])
    if rc_fmt != 0:
        raise RuntimeError(
            f"Base fixture {name!r} failed `zc fmt --check` (rc={rc_fmt}):\n{out_fmt}{err_fmt}"
        )

    rc_chk, out_chk, err_chk = _run_cmd(
        [str(BIN_ZC), "--check-only", "--strict-syntax", str(p)]
    )
    if rc_chk != 0:
        raise RuntimeError(
            f"Base fixture {name!r} failed `bin/zc --check-only --strict-syntax` "
            f"(rc={rc_chk}):\n{out_chk}{err_chk}"
        )


def _build_default_mutants() -> Tuple[Dict[str, str], List[SourceMutantSpec]]:
    base_fixtures: Dict[str, str] = {
        "basic_canonical": FIXTURE_BASIC_CANONICAL,
        "exclusivity": FIXTURE_EXCLUSIVITY,
        "region_slice": FIXTURE_REGION_SLICE,
        "farkas_par": FIXTURE_FARKAS_PAR,
    }

    mutants: List[SourceMutantSpec] = [
        SourceMutantSpec(
            mutant_id="mut_e4002_legacy_let",
            category="legacy_syntax",
            expected_code="E4002",
            base_name="basic_canonical",
            base_source=FIXTURE_BASIC_CANONICAL,
            target_snippet="y := x + 1",
            replacement_snippet="let y = x + 1",
            zc1_supported=True,
        ),
        SourceMutantSpec(
            mutant_id="mut_e2001_type_mismatch",
            category="type_error",
            expected_code="E2001",
            base_name="basic_canonical",
            base_source=FIXTURE_BASIC_CANONICAL,
            target_snippet="return y",
            replacement_snippet='return "not_an_i64"',
            zc1_supported=False,
        ),
        SourceMutantSpec(
            mutant_id="mut_e2012_exclusivity_alias",
            category="exclusivity_aliasing",
            expected_code="E2012",
            base_name="exclusivity",
            base_source=FIXTURE_EXCLUSIVITY,
            target_snippet="return f(a[0..4], b[0..4])",
            replacement_snippet="return f(a[0..4], a[0..4])",
            zc1_supported=False,
        ),
        SourceMutantSpec(
            mutant_id="mut_e3007_escaping_slice",
            category="escaping_slice",
            expected_code="E3007",
            base_name="region_slice",
            base_source=FIXTURE_REGION_SLICE,
            target_snippet="smuggle(&out, base[0..3])",
            replacement_snippet="smuggle(&out, local[0..3])",
            zc1_supported=False,
        ),
        SourceMutantSpec(
            mutant_id="mut_e5101_farkas_race",
            category="farkas_disjoint_write",
            expected_code="E5101",
            base_name="farkas_par",
            base_source=FIXTURE_FARKAS_PAR,
            target_snippet="a[i] = i + 1",
            replacement_snippet="a[0] = i + 1",
            zc1_supported=False,
        ),
    ]

    # Also include a real repository example fixture if present and canonical.
    ex01 = EXAMPLES_DIR / "01_enum_fbip_shape.zc"
    if ex01.is_file():
        ex01_src = ex01.read_text(encoding="utf-8")
        if "Shape.Circle(r)" in ex01_src:
            base_fixtures["example_01_enum"] = ex01_src
            mutants.append(
                SourceMutantSpec(
                    mutant_id="mut_e4002_example01_legacy_scope",
                    category="legacy_syntax_real_example",
                    expected_code="E4002",
                    base_name="example_01_enum",
                    base_source=ex01_src,
                    target_snippet="Shape.Circle(r) => 3 * r * r",
                    replacement_snippet="Shape::Circle(r) => 3 * r * r",
                    zc1_supported=True,
                )
            )

    return base_fixtures, mutants


def _verify_capsule_v3_bytes(blob: bytes) -> Tuple[bool, str]:
    """Verify a ZcCapsule v3 binary blob using zclang.capsule_v3 + FNV-1a 64-bit seal.

    Mirrors `csrc/zcvid_capsule_v3_gen.h` line 462:
      `if (zcvid_cap3_fnv1a64(buf, len) != h.witness_hash) return 16;`
    """
    from zclang.capsule_v3 import CAP3_SEAL_OFF, decode_capsule_v3, fnv1a64_bytes

    try:
        dec = decode_capsule_v3(blob)
    except ValueError as exc:
        return False, f"CAP3_DECODE_ERR:{exc}"

    computed_seal = fnv1a64_bytes(blob, zero_range=(CAP3_SEAL_OFF, CAP3_SEAL_OFF + 8))
    if computed_seal != dec.witness_hash:
        return False, "CAP3_SEAL_MISMATCH_16"

    return True, "CAP3_OK"


def _run_capsule_v3_mutants() -> Tuple[int, List[MutantResult]]:
    """Build a valid sealed ZcCapsule v3 from canonical ZC, then test binary tampering mutants."""
    from zclang.capsule_v3 import pack_capsule_v3_from_zc_fn

    valid_blob = pack_capsule_v3_from_zc_fn(FIXTURE_CAPSULE_KERNEL, "kernel_mix")
    ok, msg = _verify_capsule_v3_bytes(valid_blob)
    if not ok:
        raise RuntimeError(f"Untampered ZcCapsule v3 failed self-verification: {msg}")

    capsule_size = len(valid_blob)
    results: List[MutantResult] = []

    # 1. Single-bit tamper in magic header (byte 0)
    bad_magic = bytearray(valid_blob)
    bad_magic[0] ^= 0x01
    ok_m, msg_m = _verify_capsule_v3_bytes(bytes(bad_magic))
    results.append(
        MutantResult(
            mutant_id="mut_cap3_tamper_magic",
            category="capsule_v3_binary",
            expected_code="CAP3_DECODE_ERR",
            rejected=not ok_m,
            silent_miscompile=ok_m,
            zc_returncode=0 if ok_m else 1,
            zc_observed_codes=[msg_m.split(":")[0]],
            zc_code_match=msg_m.startswith("CAP3_DECODE_ERR"),
            zc1_supported=False,
            zc1_rejected=None,
            zc1_observed_codes=[],
            zc1_code_match=None,
            edit_byte_delta=1,
            detail=msg_m,
        )
    )

    # 2. Single-bit tamper in node payload (last byte) -> must fail FNV-1a 64-bit seal
    bad_payload = bytearray(valid_blob)
    bad_payload[-1] ^= 0x01
    ok_p, msg_p = _verify_capsule_v3_bytes(bytes(bad_payload))
    results.append(
        MutantResult(
            mutant_id="mut_cap3_tamper_seal",
            category="capsule_v3_binary",
            expected_code="CAP3_SEAL_MISMATCH_16",
            rejected=not ok_p,
            silent_miscompile=ok_p,
            zc_returncode=0 if ok_p else 16,
            zc_observed_codes=[msg_p],
            zc_code_match=(msg_p == "CAP3_SEAL_MISMATCH_16"),
            zc1_supported=False,
            zc1_rejected=None,
            zc1_observed_codes=[],
            zc1_code_match=None,
            edit_byte_delta=1,
            detail=msg_p,
        )
    )

    # 3. Single-byte truncation -> must fail length check
    bad_trunc = valid_blob[:-1]
    ok_t, msg_t = _verify_capsule_v3_bytes(bad_trunc)
    results.append(
        MutantResult(
            mutant_id="mut_cap3_tamper_truncate",
            category="capsule_v3_binary",
            expected_code="CAP3_DECODE_ERR",
            rejected=not ok_t,
            silent_miscompile=ok_t,
            zc_returncode=0 if ok_t else 1,
            zc_observed_codes=[msg_t.split(":")[0]],
            zc_code_match=msg_t.startswith("CAP3_DECODE_ERR"),
            zc1_supported=False,
            zc1_rejected=None,
            zc1_observed_codes=[],
            zc1_code_match=None,
            edit_byte_delta=1,
            detail=msg_t,
        )
    )

    return capsule_size, results


def run_broken_zc_suite() -> Dict[str, object]:
    """Execute the full BrokenZC adversarial mutation suite and return an exact JSON-ready dict."""
    base_fixtures, mutant_specs = _build_default_mutants()
    zc1_bin = _resolve_zc1_binary()
    results: List[MutantResult] = []

    with tempfile.TemporaryDirectory(prefix="broken_zc_mutator_") as tmp:
        tmpdir = Path(tmp)

        # Step 1: verify all base fixtures are valid canonical ZC (0 fmt drift, 0 strict errors)
        for name, src in base_fixtures.items():
            _verify_base_fixture(name, src, tmpdir)

        # Step 2: mutate & verify 100% rejection by `bin/zc --strict-syntax` (+ `zc1` where supported)
        for spec in mutant_specs:
            mutated_src = _apply_single_edit(
                spec.base_source,
                spec.target_snippet,
                spec.replacement_snippet,
                spec.mutant_id,
            )
            mut_path = tmpdir / f"{spec.mutant_id}.zc"
            mut_path.write_text(mutated_src, encoding="utf-8")

            rc, out, err = _run_cmd(
                [str(BIN_ZC), "--check-only", "--strict-syntax", str(mut_path)]
            )
            combined = f"{out}\n{err}"
            observed_codes = _extract_error_codes(combined)
            rejected = rc != 0
            code_match = spec.expected_code in observed_codes

            zc1_rejected: Optional[bool] = None
            zc1_codes: List[str] = []
            zc1_code_match: Optional[bool] = None
            if spec.zc1_supported and zc1_bin is not None:
                rc1, out1, err1 = _run_cmd(
                    [str(zc1_bin), "--check", str(mut_path), "--strict-syntax"]
                )
                zc1_rejected = rc1 != 0
                zc1_codes = _extract_error_codes(f"{out1}\n{err1}")
                zc1_code_match = spec.expected_code in zc1_codes

            byte_delta = abs(
                len(spec.replacement_snippet.encode("utf-8"))
                - len(spec.target_snippet.encode("utf-8"))
            )
            if byte_delta == 0:
                byte_delta = sum(
                    1
                    for a, b in zip(
                        spec.target_snippet.encode("utf-8"),
                        spec.replacement_snippet.encode("utf-8"),
                    )
                    if a != b
                )

            first_err_line = next(
                (ln.strip() for ln in combined.splitlines() if ln.strip()),
                f"rc={rc}",
            )
            results.append(
                MutantResult(
                    mutant_id=spec.mutant_id,
                    category=spec.category,
                    expected_code=spec.expected_code,
                    rejected=rejected,
                    silent_miscompile=not rejected,
                    zc_returncode=rc,
                    zc_observed_codes=observed_codes,
                    zc_code_match=code_match,
                    zc1_supported=spec.zc1_supported and (zc1_bin is not None),
                    zc1_rejected=zc1_rejected,
                    zc1_observed_codes=zc1_codes,
                    zc1_code_match=zc1_code_match,
                    edit_byte_delta=byte_delta,
                    detail=first_err_line,
                )
            )

    # Step 3: ZcCapsule v3 binary tampering mutants
    capsule_bytes, cap_results = _run_capsule_v3_mutants()
    results.extend(cap_results)

    # Exact integer / Fraction ProofRank metrics (zero float assertions)
    total_mutants = len(results)
    rejected_mutants = sum(1 for r in results if r.rejected)
    silent_miscompiles = sum(1 for r in results if r.silent_miscompile)
    exact_code_matches = sum(1 for r in results if r.zc_code_match)
    zc1_checked = [r for r in results if r.zc1_supported]
    zc1_parity_matches = sum(
        1 for r in zc1_checked if r.zc1_rejected is True and r.zc1_code_match is True
    )

    rejection_ratio = Fraction(rejected_mutants, total_mutants) if total_mutants > 0 else Fraction(0, 1)
    # ProofRank conciseness: rejected mutants per 1024 bytes of ZcCapsule v3 certificate
    conciseness_per_kib = Fraction(rejected_mutants * 1024, capsule_bytes) if capsule_bytes > 0 else Fraction(0, 1)

    passed = (
        total_mutants > 0
        and rejected_mutants == total_mutants
        and silent_miscompiles == 0
        and exact_code_matches == total_mutants
        and zc1_parity_matches == len(zc1_checked)
    )

    return {
        "tool": "broken_zc_mutator",
        "passed": passed,
        "base_fixtures_verified": sorted(base_fixtures.keys()),
        "zc1_binary_available": zc1_bin is not None,
        "summary": {
            "total_mutants": total_mutants,
            "rejected_mutants": rejected_mutants,
            "silent_miscompiles": silent_miscompiles,
            "rejection_rate_exact": f"{rejected_mutants}/{total_mutants}",
            "rejection_rate_num": rejection_ratio.numerator,
            "rejection_rate_den": rejection_ratio.denominator,
            "exact_error_code_matches": exact_code_matches,
            "zc1_checked_count": len(zc1_checked),
            "zc1_parity_matches": zc1_parity_matches,
        },
        "proofrank_metrics": {
            "capsule_v3_bytes": capsule_bytes,
            "mutants_rejected": rejected_mutants,
            "rejections_per_kib_capsule_num": conciseness_per_kib.numerator,
            "rejections_per_kib_capsule_den": conciseness_per_kib.denominator,
            "total_edit_byte_delta": sum(r.edit_byte_delta for r in results),
        },
        "mutants": [
            {
                "mutant_id": r.mutant_id,
                "category": r.category,
                "expected_code": r.expected_code,
                "rejected": r.rejected,
                "silent_miscompile": r.silent_miscompile,
                "zc_returncode": r.zc_returncode,
                "zc_observed_codes": r.zc_observed_codes,
                "zc_code_match": r.zc_code_match,
                "zc1_supported": r.zc1_supported,
                "zc1_rejected": r.zc1_rejected,
                "zc1_observed_codes": r.zc1_observed_codes,
                "zc1_code_match": r.zc1_code_match,
                "edit_byte_delta": r.edit_byte_delta,
                "detail": r.detail,
            }
            for r in results
        ],
    }


def main(argv: Optional[List[str]] = None) -> int:
    parser = argparse.ArgumentParser(
        description="BrokenZC Adversarial Mutator — 100% rejection & ProofRank conciseness gate"
    )
    parser.add_argument(
        "--selftest",
        action="store_true",
        help="Run the built-in BrokenZC adversarial mutation suite and exit 0 on 100%% rejection",
    )
    parser.add_argument(
        "--json",
        action="store_true",
        help="Emit machine-readable JSON summary to stdout",
    )
    args = parser.parse_args(argv)

    if not args.selftest:
        parser.print_help()
        return 0

    report = run_broken_zc_suite()
    if args.json:
        print(json.dumps(report, indent=2, sort_keys=False))
    else:
        s = report["summary"]
        p = report["proofrank_metrics"]
        print(
            f"[BrokenZC] passed={report['passed']} "
            f"rejection={s['rejection_rate_exact']} "
            f"silent_miscompiles={s['silent_miscompiles']} "
            f"error_code_matches={s['exact_error_code_matches']}/{s['total_mutants']} "
            f"zc1_parity={s['zc1_parity_matches']}/{s['zc1_checked_count']} "
            f"capsule_bytes={p['capsule_v3_bytes']}"
        )
        for m in report["mutants"]:
            status = "REJECTED" if m["rejected"] and m["zc_code_match"] else "FAIL"
            print(
                f"  [{status}] {m['mutant_id']} ({m['category']}) "
                f"expected={m['expected_code']} got={m['zc_observed_codes']} "
                f"zc1_parity={m['zc1_code_match']}"
            )

    return 0 if report["passed"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
