#!/usr/bin/env python3
"""Stress-test zclang's C parser on real torvalds/linux kernel source files.

Records honest exact metrics: total files, total lines, parse success rate,
throughput (lines/sec), flat-lift checks on classic kernel primitives, and
top real syntax failure causes.
"""

from __future__ import annotations

import collections
import json
import os
import sys
import time
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(REPO_ROOT))

from zclang.c_lift_parser import parse_c_source
from zclang.c_lift_flat import lift_c_flat_source

LINUX_ROOT = Path("/tmp/linux_kernel_stress")
OUT_JSON = Path(__file__).resolve().parent / "linux_parser_stress_report.json"


def _categorize_error(msg: str) -> str:
    low = msg.lower()
    if "asm" in low or "__asm" in low:
        return "gnu_inline_asm"
    if "expected" in low:
        return "expected_token_macro_or_gnu"
    if "unexpected" in low:
        return "unexpected_token_macro_or_gnu"
    if "typedef" in low or "type" in low:
        return "unresolved_kernel_typedef"
    if "unterminated" in low or "string" in low or "char" in low:
        return "lexer_literal_or_macro"
    return msg.splitlines()[0][:64] if msg else "unknown"


def main() -> int:
    if not LINUX_ROOT.is_dir():
        print(f"ERROR: {LINUX_ROOT} not found", file=sys.stderr)
        return 1

    c_files = sorted(LINUX_ROOT.rglob("*.c"))
    total_files = len(c_files)
    total_lines = 0
    total_bytes = 0
    parsed_ok = 0
    parsed_fail = 0
    fail_cats: collections.Counter[str] = collections.Counter()
    ok_examples: list[str] = []
    fail_examples: list[dict[str, str]] = []
    target_samples = ["lib/rbtree.c", "lib/crc32.c", "lib/kfifo.c", "lib/chacha.c", "lib/lz4/lz4_decompress.c"]
    sample_results: list[dict[str, object]] = []

    t0 = time.perf_counter()
    for p in c_files:
        rel = p.relative_to(LINUX_ROOT).as_posix()
        try:
            src = p.read_text(encoding="utf-8", errors="replace")
        except OSError:
            continue
        lines = src.count("\n") + 1
        total_lines += lines
        total_bytes += len(src.encode("utf-8", errors="replace"))
        try:
            parse_c_source(src, filename=rel)
            parsed_ok += 1
            if len(ok_examples) < 12:
                ok_examples.append(rel)
            if rel in target_samples:
                flat_ok = False
                try:
                    lift_c_flat_source(src, filename=rel, preprocess=False)
                    flat_ok = True
                except Exception:
                    flat_ok = False
                sample_results.append({"file": rel, "lines": lines, "parse_ok": True, "flat_lift_ok": flat_ok})
        except Exception as exc:
            parsed_fail += 1
            cat = _categorize_error(str(exc))
            fail_cats[cat] += 1
            if len(fail_examples) < 8:
                fail_examples.append({"file": rel, "error": str(exc).splitlines()[0][:120]})
            if rel in target_samples:
                sample_results.append({
                    "file": rel,
                    "lines": lines,
                    "parse_ok": False,
                    "flat_lift_ok": False,
                    "error": str(exc).splitlines()[0][:120],
                })
    elapsed = max(time.perf_counter() - t0, 1e-6)
    lines_per_sec = int(total_lines // elapsed)

    report = {
        "linux_root": str(LINUX_ROOT),
        "subsystems": ["lib", "mm", "kernel/sched", "crypto", "fs/ramfs"],
        "total_c_files": total_files,
        "total_lines": total_lines,
        "total_bytes": total_bytes,
        "parsed_ok": parsed_ok,
        "parsed_fail": parsed_fail,
        "parse_ok_pct": round(100.0 * parsed_ok / max(total_files, 1), 2),
        "elapsed_sec": round(elapsed, 2),
        "lines_per_sec": lines_per_sec,
        "top_5_failure_categories": [{"category": k, "count": v} for k, v in fail_cats.most_common(5)],
        "sample_kernel_primitives": sample_results,
        "ok_examples": ok_examples,
        "fail_examples": fail_examples,
    }
    OUT_JSON.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({
        "total_c_files": total_files,
        "total_lines": total_lines,
        "parsed_ok": parsed_ok,
        "parsed_fail": parsed_fail,
        "parse_ok_pct": report["parse_ok_pct"],
        "elapsed_sec": report["elapsed_sec"],
        "lines_per_sec": lines_per_sec,
        "top_5_failure_categories": report["top_5_failure_categories"],
        "sample_kernel_primitives": sample_results,
    }, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
