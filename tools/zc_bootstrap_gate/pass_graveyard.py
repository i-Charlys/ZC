#!/usr/bin/env python3
"""Deterministic SHA-256-keyed Pass Graveyard Ledger for ZC Bootstrap Gate.

Inspired by lefttosolve.com: records rejected lowerings, counterexamples,
failed mutations, and kill-switch guard violations in a deterministic,
content-addressed JSON ledger so search/evolution loops never re-attempt
known dead ends.

Invariants:
  - Pure Python stdlib only.
  - Strictly zero floats (all numeric fields are exact `int`; float payloads
    are rejected fail-closed with `ValueError`).
  - Deterministic canonical JSON serialization (`sort_keys=True`, ASCII-safe,
    monotonic integer sequence numbers, no wall-clock timestamps).
  - Atomic JSON persistence via temp file + `os.replace`.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import sys
import tempfile
from pathlib import Path
from typing import Any, Dict, Optional, Union

SCHEMA_VERSION = "zc.pass_graveyard.v1"

VALID_CATEGORIES = frozenset(
    {
        "rejected_lowering",
        "counterexample",
        "failed_mutation",
        "guard_violation",
        "bootstrap_mismatch",
    }
)


def assert_no_floats(obj: Any, *, path: str = "$") -> None:
    """Recursively assert that `obj` contains zero Python `float` values."""
    if isinstance(obj, float):
        raise ValueError(f"Float value forbidden in deterministic ledger at {path}: {obj!r}")
    if isinstance(obj, dict):
        for k, v in obj.items():
            if not isinstance(k, str):
                raise ValueError(f"Non-string dict key forbidden at {path}: {k!r}")
            assert_no_floats(v, path=f"{path}.{k}")
    elif isinstance(obj, (list, tuple)):
        for idx, item in enumerate(obj):
            assert_no_floats(item, path=f"{path}[{idx}]")


def _normalize_payload(payload: Any) -> Any:
    """Normalize a payload into a deterministic JSON-serializable structure (zero floats)."""
    if isinstance(payload, bytes):
        return {"__bytes_sha256__": hashlib.sha256(payload).hexdigest(), "byte_len": len(payload)}
    if isinstance(payload, Path):
        return str(payload)
    if isinstance(payload, tuple):
        return [_normalize_payload(x) for x in payload]
    if isinstance(payload, list):
        return [_normalize_payload(x) for x in payload]
    if isinstance(payload, dict):
        return {str(k): _normalize_payload(v) for k, v in sorted(payload.items(), key=lambda kv: str(kv[0]))}
    if isinstance(payload, (str, int, bool)) or payload is None:
        return payload
    if isinstance(payload, float):
        raise ValueError(f"Float payload forbidden in PassGraveyard: {payload!r}")
    raise TypeError(f"Unsupported payload type for PassGraveyard: {type(payload).__name__}")


def canonical_json_bytes(obj: Any) -> bytes:
    """Encode `obj` as canonical compact UTF-8 JSON bytes (strictly zero floats)."""
    assert_no_floats(obj)
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=True).encode("utf-8")


def sha256_canonical(obj: Any) -> str:
    """Compute lowercase 64-hex SHA-256 over canonical JSON bytes of `obj`."""
    return hashlib.sha256(canonical_json_bytes(obj)).hexdigest()


def dead_end_key(category: str, payload: Any) -> str:
    """Compute deterministic SHA-256 key for `(category, payload)`."""
    if not isinstance(category, str) or not category.strip():
        raise ValueError("category must be a non-empty string")
    norm_payload = _normalize_payload(payload)
    return sha256_canonical({"category": category.strip(), "payload": norm_payload})


class PassGraveyard:
    """Deterministic SHA-256-keyed JSON ledger of known compiler/pass dead ends."""

    def __init__(self, path: Optional[Union[str, Path]] = None) -> None:
        self.path: Optional[Path] = Path(path) if path is not None else None
        self._next_seq: int = 1
        self._entries: Dict[str, Dict[str, Any]] = {}
        if self.path is not None and self.path.is_file():
            self._load_from_disk(self.path)

    def _load_from_disk(self, file_path: Path) -> None:
        raw = file_path.read_text(encoding="utf-8")
        data = json.loads(raw)
        assert_no_floats(data)
        if not isinstance(data, dict) or data.get("schema") != SCHEMA_VERSION:
            raise ValueError(f"Invalid PassGraveyard schema in {file_path}: {data.get('schema')!r}")
        next_seq = data.get("next_seq", 1)
        entries = data.get("entries", {})
        if not isinstance(next_seq, int) or isinstance(next_seq, bool) or next_seq < 1:
            raise ValueError(f"Invalid next_seq in {file_path}: {next_seq!r}")
        if not isinstance(entries, dict):
            raise ValueError(f"Invalid entries map in {file_path}")
        self._next_seq = next_seq
        self._entries = dict(entries)

    def record_dead_end(
        self,
        category: str,
        payload: Any,
        *,
        pass_name: str = "",
        reason: str = "",
        counterexample: Any = None,
        persist: bool = True,
    ) -> Dict[str, Any]:
        """Record a dead end by deterministic SHA-256 key.

        Re-recording an already-known dead end increments `hit_count` and
        updates `last_seq` without duplicating the entry.
        """
        cat = category.strip()
        if not cat:
            raise ValueError("category must be a non-empty string")
        norm_payload = _normalize_payload(payload)
        norm_ce = _normalize_payload(counterexample) if counterexample is not None else None
        assert_no_floats(norm_payload)
        assert_no_floats(norm_ce)

        key = sha256_canonical({"category": cat, "payload": norm_payload})
        payload_sha = sha256_canonical(norm_payload)
        seq = self._next_seq
        self._next_seq += 1

        existing = self._entries.get(key)
        if existing is not None:
            existing["hit_count"] = int(existing["hit_count"]) + 1
            existing["last_seq"] = seq
            if reason and not existing.get("reason"):
                existing["reason"] = reason
            if pass_name and not existing.get("pass_name"):
                existing["pass_name"] = pass_name
            if norm_ce is not None and existing.get("counterexample") is None:
                existing["counterexample"] = norm_ce
            entry = dict(existing)
        else:
            entry = {
                "key": key,
                "category": cat,
                "pass_name": pass_name,
                "reason": reason,
                "payload_sha256": payload_sha,
                "counterexample": norm_ce,
                "hit_count": 1,
                "first_seq": seq,
                "last_seq": seq,
            }
            self._entries[key] = entry

        if persist and self.path is not None:
            self.save()
        return dict(entry)

    def is_known_dead_end(self, category: str, payload: Any) -> bool:
        """Return True iff `(category, payload)` is already recorded in the graveyard."""
        key = dead_end_key(category, payload)
        return key in self._entries

    def lookup_dead_end(self, category: str, payload: Any) -> Optional[Dict[str, Any]]:
        """Return the stored entry dict for `(category, payload)`, or None."""
        key = dead_end_key(category, payload)
        found = self._entries.get(key)
        return dict(found) if found is not None else None

    def to_dict(self) -> Dict[str, Any]:
        """Return the canonical dictionary representation of the ledger."""
        sorted_entries = {k: self._entries[k] for k in sorted(self._entries.keys())}
        doc: Dict[str, Any] = {
            "schema": SCHEMA_VERSION,
            "next_seq": self._next_seq,
            "entry_count": len(sorted_entries),
            "entries": sorted_entries,
        }
        assert_no_floats(doc)
        return doc

    def to_canonical_json(self) -> str:
        """Return deterministic pretty-printed ASCII JSON with trailing newline."""
        return json.dumps(self.to_dict(), sort_keys=True, indent=2, ensure_ascii=True) + "\n"

    def ledger_sha256(self) -> str:
        """Return deterministic SHA-256 over the canonical ledger document."""
        return sha256_canonical(self.to_dict())

    def summary(self) -> Dict[str, Any]:
        """Return deterministic exact-integer summary statistics."""
        by_category: Dict[str, int] = {}
        total_hits = 0
        for entry in self._entries.values():
            cat = str(entry["category"])
            by_category[cat] = by_category.get(cat, 0) + 1
            total_hits += int(entry["hit_count"])
        out = {
            "schema": SCHEMA_VERSION,
            "entry_count": len(self._entries),
            "total_hits": total_hits,
            "by_category": dict(sorted(by_category.items())),
            "ledger_sha256": self.ledger_sha256(),
        }
        assert_no_floats(out)
        return out

    def save(self, target_path: Optional[Union[str, Path]] = None) -> Path:
        """Atomically persist the ledger JSON to disk."""
        dest = Path(target_path) if target_path is not None else self.path
        if dest is None:
            raise ValueError("Cannot save in-memory PassGraveyard without a target_path")
        dest.parent.mkdir(parents=True, exist_ok=True)
        content = self.to_canonical_json()
        fd, tmp_name = tempfile.mkstemp(prefix=".graveyard_", suffix=".tmp", dir=str(dest.parent))
        try:
            with os.fdopen(fd, "w", encoding="utf-8", newline="\n") as fh:
                fh.write(content)
            os.replace(tmp_name, dest)
        except Exception:
            try:
                os.unlink(tmp_name)
            except OSError:
                pass
            raise
        self.path = dest
        return dest

    @classmethod
    def load(cls, path: Union[str, Path]) -> "PassGraveyard":
        """Load an existing graveyard ledger from `path`."""
        p = Path(path)
        if not p.is_file():
            raise FileNotFoundError(f"PassGraveyard file not found: {p}")
        return cls(p)


def record_dead_end(
    ledger: Union[PassGraveyard, str, Path],
    category: str,
    payload: Any,
    *,
    pass_name: str = "",
    reason: str = "",
    counterexample: Any = None,
) -> Dict[str, Any]:
    """Module-level convenience API to record a dead end into a ledger path or instance."""
    gy = ledger if isinstance(ledger, PassGraveyard) else PassGraveyard(ledger)
    return gy.record_dead_end(
        category,
        payload,
        pass_name=pass_name,
        reason=reason,
        counterexample=counterexample,
        persist=True,
    )


def is_known_dead_end(
    ledger: Union[PassGraveyard, str, Path],
    category: str,
    payload: Any,
) -> bool:
    """Module-level convenience API to query whether `(category, payload)` is a known dead end."""
    if isinstance(ledger, PassGraveyard):
        return ledger.is_known_dead_end(category, payload)
    p = Path(ledger)
    if not p.is_file():
        return False
    return PassGraveyard(p).is_known_dead_end(category, payload)


def run_selftest() -> Dict[str, Any]:
    """Run deterministic self-tests in a temporary directory and clean up completely."""
    with tempfile.TemporaryDirectory(prefix="zc_pass_graveyard_selftest_") as td:
        tmp = Path(td)
        ledger_a = tmp / "graveyard_a.json"
        ledger_b = tmp / "graveyard_b.json"

        # 1. Record 3 distinct dead ends via module-level API
        p1 = {"pass": "zc1_emit_c", "ir_hash": "a1b2c3", "flags": ["O3", "strict"]}
        e1 = record_dead_end(
            ledger_a,
            "rejected_lowering",
            p1,
            pass_name="zc1_emit_c",
            reason="E5101: Farkas disjoint-write proof failed",
            counterexample={"lane_a": 0, "lane_b": 0, "overlap_offset": 4},
        )
        assert e1["hit_count"] == 1 and e1["first_seq"] == 1

        p2 = {"fn": "decode_frame", "input_hex": "deadbeef"}
        e2 = record_dead_end(
            ledger_a,
            "counterexample",
            p2,
            pass_name="ubsan_diff",
            reason="UBSAN: signed integer overflow at line 42",
            counterexample={"n": -2147483648, "shift": 31},
        )
        assert e2["hit_count"] == 1 and e2["first_seq"] == 2

        p3 = "fn main() -> i32 { let x := 1; 0i32 }"
        e3 = record_dead_end(
            ledger_a,
            "failed_mutation",
            p3,
            pass_name="broken_zc_mutator",
            reason="E4002: legacy `let` syntax rejected",
        )
        assert e3["hit_count"] == 1 and e3["first_seq"] == 3

        # 2. Verify canonical key equivalence (key-order permutation) & negative lookup
        p1_reordered = {"flags": ["O3", "strict"], "ir_hash": "a1b2c3", "pass": "zc1_emit_c"}
        assert is_known_dead_end(ledger_a, "rejected_lowering", p1) is True
        assert is_known_dead_end(ledger_a, "rejected_lowering", p1_reordered) is True
        assert is_known_dead_end(ledger_a, "counterexample", p2) is True
        assert is_known_dead_end(ledger_a, "failed_mutation", p3) is True
        assert is_known_dead_end(ledger_a, "failed_mutation", "fn main() -> i32 { 0i32 }") is False
        assert is_known_dead_end(ledger_a, "counterexample", p1) is False

        # 3. Verify deduplication & deterministic hit_count increment
        e1_dup = record_dead_end(
            ledger_a,
            "rejected_lowering",
            p1_reordered,
            pass_name="zc1_emit_c",
            reason="E5101: Farkas disjoint-write proof failed",
        )
        assert e1_dup["key"] == e1["key"]
        assert e1_dup["hit_count"] == 2
        assert e1_dup["first_seq"] == 1
        assert e1_dup["last_seq"] == 4

        # 4. Verify bit-exact determinism across two independent ledgers
        gy_b = PassGraveyard(ledger_b)
        gy_b.record_dead_end(
            "rejected_lowering",
            p1,
            pass_name="zc1_emit_c",
            reason="E5101: Farkas disjoint-write proof failed",
            counterexample={"overlap_offset": 4, "lane_b": 0, "lane_a": 0},
        )
        gy_b.record_dead_end(
            "counterexample",
            p2,
            pass_name="ubsan_diff",
            reason="UBSAN: signed integer overflow at line 42",
            counterexample={"shift": 31, "n": -2147483648},
        )
        gy_b.record_dead_end(
            "failed_mutation",
            p3,
            pass_name="broken_zc_mutator",
            reason="E4002: legacy `let` syntax rejected",
        )
        gy_b.record_dead_end(
            "rejected_lowering",
            p1_reordered,
            pass_name="zc1_emit_c",
            reason="E5101: Farkas disjoint-write proof failed",
        )

        gy_a_reloaded = PassGraveyard.load(ledger_a)
        sha_a = gy_a_reloaded.ledger_sha256()
        sha_b = gy_b.ledger_sha256()
        assert sha_a == sha_b, f"Determinism mismatch: {sha_a} != {sha_b}"
        assert ledger_a.read_bytes() == ledger_b.read_bytes(), "Serialized ledger JSON not byte-identical"

        # 5. Verify zero-float fail-closed guard
        float_rejected = False
        try:
            gy_b.record_dead_end("counterexample", {"bad_float": 1.25})
        except ValueError:
            float_rejected = True
        assert float_rejected, "PassGraveyard failed to reject float payload"

        summary = gy_a_reloaded.summary()
        assert summary["entry_count"] == 3
        assert summary["total_hits"] == 4

        result = {
            "status": "PASS",
            "schema": SCHEMA_VERSION,
            "checks_passed": 5,
            "checks_total": 5,
            "determinism_sha256": sha_a,
            "float_guard_rejected": True,
            "summary": summary,
        }
        assert_no_floats(result)
        return result


def main(argv: Optional[list[str]] = None) -> int:
    parser = argparse.ArgumentParser(
        description="Deterministic SHA-256-keyed Pass Graveyard Ledger for ZC Bootstrap Gate."
    )
    parser.add_argument("--selftest", action="store_true", help="Run self-tests and exit 0 on pass")
    parser.add_argument("--json", action="store_true", help="Emit JSON output")
    parser.add_argument("--ledger", type=str, default=None, help="Path to graveyard JSON file")
    parser.add_argument("--stats", action="store_true", help="Print ledger summary stats")
    args = parser.parse_args(argv)

    if args.selftest:
        res = run_selftest()
        if args.json:
            print(json.dumps(res, sort_keys=True, indent=2, ensure_ascii=True))
        else:
            print(
                f"[PASS] pass_graveyard selftest: {res['checks_passed']}/{res['checks_total']} checks, "
                f"entries={res['summary']['entry_count']}, hits={res['summary']['total_hits']}, "
                f"determinism_sha256={res['determinism_sha256']}"
            )
        return 0

    if args.stats:
        if not args.ledger:
            print("error: --stats requires --ledger <path>", file=sys.stderr)
            return 2
        gy = PassGraveyard.load(args.ledger)
        summary = gy.summary()
        if args.json:
            print(json.dumps(summary, sort_keys=True, indent=2, ensure_ascii=True))
        else:
            print(
                f"entries={summary['entry_count']} hits={summary['total_hits']} "
                f"ledger_sha256={summary['ledger_sha256']}"
            )
        return 0

    parser.print_help()
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
