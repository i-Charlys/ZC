#!/usr/bin/env python3
"""Canonical CLI runner for the ZC Opaque-Box 4-Tier E2E Test Suite.

Usage:
    python3 -B tests/e2e_suite/run_e2e.py --tier <1|2|3|4|all> [--verbose] [--filter <substr>]

Exit codes:
    0: All selected tests passed (>= 1 test matched).
    1: One or more selected tests failed.
    2: Invalid CLI arguments or zero matched tests.
"""

from __future__ import annotations

import argparse
import importlib
from pathlib import Path
import sys
import time

# Support direct execution (`python3 -B tests/e2e_suite/run_e2e.py`) without
# requiring PYTHONPATH manipulation. Never imports `zclang`.
_THIS_FILE = Path(__file__).resolve()
_REPO_ROOT = _THIS_FILE.parents[2]
if str(_REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(_REPO_ROOT))

from tests.e2e_suite import ALL_AREAS, AREA_NAMES  # noqa: E402
from tests.e2e_suite.harness import E2ESession, TestCase, TestResult, run_test_case  # noqa: E402

_TIER_MODULES: dict[int, tuple[str, ...]] = {
    1: (
        "tests.e2e_suite.tier1_core_lang",
        "tests.e2e_suite.tier1_control_modules",
        "tests.e2e_suite.tier1_cli_stdlib_docs",
    ),
    2: (
        "tests.e2e_suite.tier2_soundness_safety",
        "tests.e2e_suite.tier2_parser_cli_stdlib_docs",
    ),
    3: ("tests.e2e_suite.tier3_combinations",),
    4: ("tests.e2e_suite.tier4_scenarios",),
}


def discover_tests(tiers: tuple[int, ...]) -> list[TestCase]:
    cases: list[TestCase] = []
    seen_ids: set[str] = set()
    suite_dir = _THIS_FILE.parent

    for tier in tiers:
        for mod_name in _TIER_MODULES.get(tier, ()):
            stem = mod_name.rsplit(".", 1)[-1]
            mod_path = suite_dir / f"{stem}.py"
            if not mod_path.exists():
                continue
            mod = importlib.import_module(mod_name)
            get_tests = getattr(mod, "get_tests", None)
            if not callable(get_tests):
                raise RuntimeError(f"Module `{mod_name}` missing callable `get_tests()`")
            for tc in get_tests():
                if not isinstance(tc, TestCase):
                    raise RuntimeError(f"Module `{mod_name}` returned non-TestCase: {tc!r}")
                if tc.tier != tier:
                    raise RuntimeError(
                        f"Test `{tc.id}` in `{mod_name}` declared tier={tc.tier}, expected {tier}"
                    )
                if tc.id in seen_ids:
                    raise RuntimeError(f"Duplicate E2E test ID detected: `{tc.id}`")
                seen_ids.add(tc.id)
                cases.append(tc)
    return cases


def _format_summary_tables(results: list[TestResult], total_wall_s: float) -> str:
    lines: list[str] = []

    # Per-tier table
    lines.append("")
    lines.append("=== E2E Summary by Tier ===")
    lines.append(f"{'Tier':<8} | {'Total':>5} | {'Passed':>6} | {'Failed':>6} | {'HarnessErr':>10} | {'Duration':>9}")
    lines.append("-" * 62)
    tiers_present = sorted({r.case.tier for r in results})
    for t in tiers_present:
        subset = [r for r in results if r.case.tier == t]
        passed = sum(1 for r in subset if r.passed)
        failed = len(subset) - passed
        herr = sum(1 for r in subset if r.error_kind == "INTERNAL_HARNESS_ERROR")
        dur = sum(r.duration_s for r in subset)
        lines.append(
            f"Tier {t:<3} | {len(subset):>5} | {passed:>6} | {failed:>6} | {herr:>10} | {dur:>8.2f}s"
        )
    tot_pass = sum(1 for r in results if r.passed)
    tot_fail = len(results) - tot_pass
    tot_herr = sum(1 for r in results if r.error_kind == "INTERNAL_HARNESS_ERROR")
    lines.append("-" * 62)
    lines.append(
        f"{'TOTAL':<8} | {len(results):>5} | {tot_pass:>6} | {tot_fail:>6} | {tot_herr:>10} | {total_wall_s:>8.2f}s"
    )

    # Per-area table
    lines.append("")
    lines.append("=== E2E Summary by Requirement Area ===")
    lines.append(
        f"{'Area':<4} | {'Requirement Domain':<50} | {'Total':>5} | {'Pass':>5} | {'Fail':>5} | {'Duration':>8}"
    )
    lines.append("-" * 92)
    for area in ALL_AREAS:
        subset = [r for r in results if r.case.area == area]
        if not subset:
            continue
        passed = sum(1 for r in subset if r.passed)
        failed = len(subset) - passed
        dur = sum(r.duration_s for r in subset)
        domain = AREA_NAMES.get(area, area)[:50]
        lines.append(
            f"{area:<4} | {domain:<50} | {len(subset):>5} | {passed:>5} | {failed:>5} | {dur:>7.2f}s"
        )
    return "\n".join(lines)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        prog="run_e2e.py",
        description="ZC Independent Opaque-Box 4-Tier E2E Test Suite Runner",
    )
    parser.add_argument(
        "--tier",
        choices=("1", "2", "3", "4", "all"),
        default="all",
        help="Tier to run (1, 2, 3, 4, or all). Default: all.",
    )
    parser.add_argument(
        "--verbose",
        action="store_true",
        help="Print per-test status, timing, and detailed failure diagnostics.",
    )
    parser.add_argument(
        "--filter",
        default="",
        help="Case-insensitive substring filter matching test ID, area, features, or title.",
    )
    args = parser.parse_args(argv)

    tiers = (1, 2, 3, 4) if args.tier == "all" else (int(args.tier),)
    try:
        cases = discover_tests(tiers)
    except Exception as exc:  # noqa: BLE001
        print(f"[ERROR] Test discovery failed: {exc}", file=sys.stderr)
        return 2

    flt = args.filter.strip().lower()
    if flt:
        cases = [
            c
            for c in cases
            if flt in c.id.lower()
            or flt in c.area.lower()
            or flt in c.title.lower()
            or any(flt in f.lower() for f in c.features)
        ]

    if not cases:
        print(
            f"[ERROR] Zero tests matched (--tier={args.tier}, --filter={args.filter!r}).",
            file=sys.stderr,
        )
        return 2

    print(f"Running {len(cases)} ZC opaque-box E2E test(s) [tiers={tiers}]...")
    t_wall0 = time.monotonic()
    results: list[TestResult] = []

    with E2ESession() as session:
        for idx, case in enumerate(cases, start=1):
            res = run_test_case(session, case)
            results.append(res)
            status = "PASS" if res.passed else (
                "HARNESS_ERR" if res.error_kind == "INTERNAL_HARNESS_ERROR" else "FAIL"
            )
            feats = ",".join(case.features)
            if args.verbose or not res.passed:
                print(
                    f"[{idx:>3}/{len(cases)}] {status:<11} {case.id} "
                    f"(T{case.tier}/{case.area} [{feats}]) {res.duration_s:.2f}s"
                )
                if not res.passed and args.verbose:
                    for ln in res.detail.splitlines()[:25]:
                        print(f"    | {ln}")
            elif not args.verbose:
                # Compact pass line still gives live progress without flooding
                print(
                    f"[{idx:>3}/{len(cases)}] {status:<11} {case.id} "
                    f"(T{case.tier}/{case.area}) {res.duration_s:.2f}s"
                )

    total_wall = time.monotonic() - t_wall0
    print(_format_summary_tables(results, total_wall))

    failures = [r for r in results if not r.passed]
    harness_errs = [r for r in failures if r.error_kind == "INTERNAL_HARNESS_ERROR"]
    if harness_errs:
        print(
            f"\n[CRITICAL] {len(harness_errs)} INTERNAL_HARNESS_ERROR(s) detected!",
            file=sys.stderr,
        )
    if failures and not args.verbose:
        print("\nFailed tests (re-run with --verbose for full details):")
        for r in failures:
            first_line = r.detail.splitlines()[0] if r.detail else ""
            print(f"  - {r.case.id} [{','.join(r.case.features)}]: {first_line[:140]}")

    return 0 if not failures else 1


if __name__ == "__main__":
    raise SystemExit(main())
