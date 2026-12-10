#!/usr/bin/env python3
"""
End-to-end verification, semantic parity & benchmark suite for the
ZC Streaming Lean-4 JSONL Deduplicator & 128-Bucket Hash Partitioner
(`projects/zc_stream_unify/`).

Verifies:
  1. `zc fmt --check`, `--strict-syntax`, `zc build`, `--opt O3 --march native`,
     and zero-float static audit across all ZC sources.
  2. Strict C11 `-std=c11 -O3 -Wall -Wextra -Werror -UNDEBUG` + linker
     `-Wl,--wrap=malloc/calloc/realloc` (hard abort on any heap call -> 0 malloc
     proven at runtime on Linux ELF) + UBSan (`-fsanitize=undefined
     -fno-sanitize-recover=all -Wpedantic`) with bit-identical outputs.
  3. Exact semantic parity vs pure Python reference on adversarial Lean 4 edge cases:
     nested `/- /- sorry -/ -/`, `-- sorry`, `-- /-` line-comment isolation,
     `/- -- -/ sorry`, real `sorry`/`admit`/`native_decide`, non-stub identifiers
     (`sorry_not_a_stub`, `admit2`, `sorry'`, `my_native_decide`), JSON escapes &
     UTF-16 surrogate pairs, cross-repo signature normalization & dedup, Tier-2 ->
     Tier-1 promotion, short-sig `doc_id` fallback, 128-bucket distribution, and
     single-bucket `--bucket B` O(1)-RAM streaming mode.
  4. Honest benchmark on a realistic 50,000-record (~25 MiB) Lean 4 JSONL workload:
     ZC (`-O3 -march=native`, 0 malloc) vs an **idiomatic `unify_streaming.py`-style
     Python Pass-1 baseline** (using C-backed `"sorry" not in s` fast paths, compiled
     `re` patterns, and `hashlib.blake2b` — NO strawman Python byte loops!), plus
     single-pass bit-identical 128-bit hash/bucket/checksum parity against the exact
     reference. Reports median of 5 runs (wall time, MB/s throughput, honest speedup).
"""

from __future__ import annotations

import hashlib
import json
import os
import re
import shutil
import statistics
import subprocess
import sys
import tempfile
import time
from pathlib import Path
from typing import Any, Dict, List, Tuple

ROOT = Path(__file__).resolve().parent.parent
ZC_BIN = ROOT / "bin" / "zc"
PROJ_DIR = ROOT / "projects" / "zc_stream_unify"
SRC_DIR = PROJ_DIR / "src"
CSRC_DIR = ROOT / "csrc"

MASK64 = 0xFFFFFFFFFFFFFFFF
FNV_OFFSET_64 = 14695981039346656037
FNV_PRIME_64 = 1099511628211
NUM_BUCKETS = 128
STMT_CLEAN_CAP = 1600
BODY_CLEAN_CAP = 2400

DECL_MODS = ("private", "protected", "noncomputable", "partial", "unsafe", "local", "scoped")
DECL_KINDS = ("theorem", "lemma", "def", "structure", "abbrev", "inductive", "class", "axiom", "conjecture")
UNPROVEN_TOKENS = {"sorry", "admit", "native_decide"}
STUB_KINDS = {"axiom", "conjecture", "prover_repo_doc"}
FILTER_CI_SUBSTRS = (
    "/test/",
    "/tests/",
    "/benchmark/",
    "/benchmarks/",
    "/golden/",
    "/goldens/",
    "/example/",
    "/examples/",
)


def find_cc() -> str:
    for cc in ("gcc", "clang"):
        if shutil.which(cc):
            return cc
    raise RuntimeError("No C11 compiler (gcc/clang) found")


# ===========================================================================
# Pure Python Reference Implementation (Exact Pass-1 + 128-Bucket Dedup)
# ===========================================================================


def py_is_space(b: int) -> bool:
    return b in (32, 9, 10, 13, 11, 12)


def py_is_ident_char(b: int) -> bool:
    return (
        (97 <= b <= 122)
        or (65 <= b <= 90)
        or (48 <= b <= 57)
        or b == 95
        or b == 39
    )


def py_is_decl_name_char(b: int) -> bool:
    return py_is_ident_char(b) or b == 46


def py_splitmix64(x: int) -> int:
    z = (x + 0x9E3779B97F4A7C15) & MASK64
    z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & MASK64
    z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & MASK64
    return (z ^ (z >> 31)) & MASK64


def py_rotl64(x: int, r: int) -> int:
    return ((x << r) | (x >> (64 - r))) & MASK64


def py_hash128_bytes(data: bytes, tag: int) -> Tuple[int, int]:
    n = len(data)
    h1 = (FNV_OFFSET_64 ^ tag) & MASK64
    for b in data:
        h1 = ((h1 ^ b) * FNV_PRIME_64) & MASK64
    h1 = py_splitmix64(h1 ^ n)

    v0 = (0x736F6D6570736575 ^ ((n * 0x9E3779B97F4A7C15) & MASK64) ^ tag) & MASK64
    v1 = (0x646F72616E646F6D ^ ((tag << 56) & MASK64)) & MASK64
    p = 0
    while p + 8 <= n:
        w = int.from_bytes(data[p : p + 8], "little")
        v0 = (v0 + w) & MASK64
        v1 = py_rotl64(v1, 13) ^ v0
        v0 = py_rotl64(v0, 32)
        v0 = (v0 + v1) & MASK64
        v1 = py_rotl64(v1, 17) ^ v0
        p += 8
    tail_w = ((n & 255) << 56) & MASK64
    for k, b in enumerate(data[p:]):
        tail_w |= b << (k * 8)
    v0 = (v0 + tail_w) & MASK64
    v1 = py_rotl64(v1, 13) ^ v0
    v0 = py_rotl64(v0, 32)
    v0 = (v0 + v1) & MASK64
    v1 = py_rotl64(v1, 17) ^ v0
    h2 = py_splitmix64(v0 ^ v1)
    if h1 == 0 and h2 == 0:
        h2 = 1
    return h1, h2


def py_hash31_repo(repo: bytes) -> int:
    h = FNV_OFFSET_64
    for b in repo:
        h = ((h ^ b) * FNV_PRIME_64) & MASK64
    r = py_splitmix64(h ^ len(repo)) & 0x7FFFFFFF
    return 1 if r == 0 else r


def py_has_unproven_placeholder(src: bytes) -> bool:
    n = len(src)
    i = 0
    block_depth = 0
    in_line_comment = False
    tok_start = -1
    while i < n:
        if in_line_comment:
            if src[i] == 10:
                in_line_comment = False
            i += 1
            continue
        if block_depth > 0:
            if src[i] == 47 and i + 1 < n and src[i + 1] == 45:
                block_depth += 1
                i += 2
                continue
            if src[i] == 45 and i + 1 < n and src[i + 1] == 47:
                block_depth -= 1
                i += 2
                continue
            i += 1
            continue
        if src[i] == 47 and i + 1 < n and src[i + 1] == 45:
            if tok_start >= 0:
                if src[tok_start:i].decode("latin1") in UNPROVEN_TOKENS:
                    return True
                tok_start = -1
            block_depth = 1
            i += 2
            continue
        if src[i] == 45 and i + 1 < n and src[i + 1] == 45:
            if tok_start >= 0:
                if src[tok_start:i].decode("latin1") in UNPROVEN_TOKENS:
                    return True
                tok_start = -1
            in_line_comment = True
            i += 2
            continue
        if py_is_ident_char(src[i]):
            if tok_start < 0:
                tok_start = i
        elif tok_start >= 0:
            if src[tok_start:i].decode("latin1") in UNPROVEN_TOKENS:
                return True
            tok_start = -1
        i += 1
    if tok_start >= 0 and src[tok_start:n].decode("latin1") in UNPROVEN_TOKENS:
        return True
    return False


def py_strip_and_collapse(src: bytes, max_out: int) -> bytes:
    n = len(src)
    i = 0
    block_depth = 0
    in_line_comment = False
    out = bytearray()
    need_space = False
    while i < n:
        if in_line_comment:
            if src[i] == 10:
                in_line_comment = False
                if len(out) > 0:
                    need_space = True
            i += 1
            continue
        if block_depth > 0:
            if src[i] == 47 and i + 1 < n and src[i + 1] == 45:
                block_depth += 1
                i += 2
                continue
            if src[i] == 45 and i + 1 < n and src[i + 1] == 47:
                block_depth -= 1
                i += 2
                continue
            i += 1
            continue
        if src[i] == 47 and i + 1 < n and src[i + 1] == 45:
            block_depth = 1
            i += 2
            continue
        if src[i] == 45 and i + 1 < n and src[i + 1] == 45:
            in_line_comment = True
            i += 2
            continue
        c = src[i]
        i += 1
        if py_is_space(c):
            if len(out) > 0:
                need_space = True
            continue
        if need_space:
            if len(out) < max_out:
                out.append(32)
            need_space = False
        if len(out) < max_out:
            out.append(c)
    return bytes(out)


def py_strip_decl_header(sc: bytes) -> bytes:
    n = len(sc)
    pos = 0
    while pos < n and py_is_space(sc[pos]):
        pos += 1
    for _ in range(64):
        if pos + 1 >= n or sc[pos] != 64 or sc[pos + 1] != 91:
            break
        close = sc.find(b"]", pos + 2)
        if close < 0:
            break
        pos = close + 1
        while pos < n and py_is_space(sc[pos]):
            pos += 1
    for _ in range(16):
        matched = False
        for m in DECL_MODS:
            mb = m.encode("ascii")
            if sc.startswith(mb, pos) and pos + len(mb) < n and sc[pos + len(mb)] == 32:
                pos += len(mb) + 1
                matched = True
                break
        if not matched:
            break
    for k in DECL_KINDS:
        kb = k.encode("ascii")
        if sc.startswith(kb, pos) and pos + len(kb) < n and sc[pos + len(kb)] == 32:
            name_start = pos + len(kb) + 1
            name_end = name_start
            while name_end < n and py_is_decl_name_char(sc[name_end]):
                name_end += 1
            if name_end > name_start:
                rest = name_end
                while rest < n and sc[rest] == 32:
                    rest += 1
                return sc[rest:]
            break
    return sc


def py_has_real_doc(stmt_raw: bytes) -> bool:
    idx = stmt_raw.find(b"/--")
    if idx < 0:
        return False
    end = stmt_raw.find(b"-/", idx + 3)
    if end < 0:
        return False
    body = stmt_raw[idx + 3 : end]
    a = 0
    b = len(body)
    while a < b and py_is_space(body[a]):
        a += 1
    while b > a and py_is_space(body[b - 1]):
        b -= 1
    return (b - a) >= 30


def py_is_private_decl(stmt_raw: bytes) -> bool:
    n = len(stmt_raw)
    pos = 0
    while pos < n and py_is_space(stmt_raw[pos]):
        pos += 1
    for _ in range(64):
        if pos + 1 >= n or stmt_raw[pos] != 64 or stmt_raw[pos + 1] != 91:
            break
        close = stmt_raw.find(b"]", pos + 2)
        if close < 0:
            break
        pos = close + 1
        while pos < n and py_is_space(stmt_raw[pos]):
            pos += 1
    if not stmt_raw.startswith(b"private", pos):
        return False
    end = pos + 7
    return end == n or not py_is_ident_char(stmt_raw[end])


def py_is_filtered_file(rel_file: str) -> bool:
    if not rel_file:
        return False
    if "/Generated/" in rel_file:
        return True
    low = rel_file.lower()
    if any(sub in low for sub in FILTER_CI_SUBSTRS):
        return True
    return low.endswith("goldens.lean") or low.endswith("benchmarks.lean")


def py_classify_tier_score(kind: str, stmt_raw: bytes, stmt_clean_len: int, body_clean_len: int) -> Tuple[int, int]:
    if kind in ("axiom", "conjecture"):
        return 2, 0
    is_priv = py_is_private_decl(stmt_raw)
    has_doc = py_has_real_doc(stmt_raw)
    capped = min(body_clean_len, 2000)
    if is_priv and body_clean_len < 200:
        return 2, 15
    if kind in ("structure", "class", "inductive"):
        return (1, 130) if (stmt_clean_len + body_clean_len) >= 120 else (2, 30)
    if kind in ("theorem", "lemma"):
        if has_doc and body_clean_len >= 60:
            return 1, 170 + capped // 10
        if body_clean_len >= 160:
            return 1, 130 + capped // 10
        return 2, 35
    if kind in ("def", "abbrev"):
        if has_doc and body_clean_len >= 140:
            return 1, 120
        return 2, 25
    return 2, 20


def run_python_reference(jsonl_path: Path, bucket_filter: int = -1) -> Dict[str, Any]:
    """Exact pure-Python Pass-1 + 128-bucket dedup reference matching ZC bit-for-bit."""
    bytes_processed = jsonl_path.stat().st_size
    records_read = 0
    stubs_input = 0
    stubs_demoted = 0
    dropped_filtered = 0
    dropped_empty = 0
    candidates = 0
    pass1_tier1 = 0
    pass1_tier2 = 0
    unique_sigs = 0
    unique_tier1 = 0
    unique_tier2 = 0
    deduped_exact = 0
    deduped_cross_repo = 0
    unique_checksum = 0

    bucket_total = [0] * NUM_BUCKETS
    bucket_unique = [0] * NUM_BUCKETS
    bucket_dups = [0] * NUM_BUCKETS
    # Map (h1, h2) -> [tier, score, first_repo_h31]
    seen: Dict[Tuple[int, int], List[int]] = {}

    with jsonl_path.open("rb") as fh:
        for raw_line in fh:
            line = raw_line.strip()
            if not line:
                continue
            rec = json.loads(line.decode("utf-8"))
            records_read += 1

            source = str(rec.get("source") or "")
            verified = int(rec.get("verified", 0))
            if verified != 1 or source == "upstream_lean_stub":
                stubs_input += 1
                continue

            meta = rec.get("metadata") if isinstance(rec.get("metadata"), dict) else {}
            repo = str(meta.get("repo") or "unknown")
            rel_file = str(meta.get("file") or "")
            kind = str(meta.get("kind") or "")
            doc_id = str(rec.get("doc_id") or "")
            stmt_b = str(rec.get("statement") or "").encode("utf-8")
            body_b = str(rec.get("proof_or_body") or "").encode("utf-8")

            if (
                kind in STUB_KINDS
                or py_has_unproven_placeholder(stmt_b)
                or py_has_unproven_placeholder(body_b)
            ):
                stubs_demoted += 1
                continue

            if py_is_filtered_file(rel_file):
                dropped_filtered += 1
                continue

            stmt_clean = py_strip_and_collapse(stmt_b, STMT_CLEAN_CAP)
            if not stmt_clean:
                dropped_empty += 1
                continue
            body_clean_len = len(py_strip_and_collapse(body_b, BODY_CLEAN_CAP))
            tier, score = py_classify_tier_score(kind, stmt_b, len(stmt_clean), body_clean_len)

            sig_key = py_strip_decl_header(stmt_clean)
            if len(sig_key) >= 20:
                h = py_hash128_bytes(sig_key, 0)
            else:
                h = py_hash128_bytes(doc_id.encode("utf-8"), 1)

            b = h[0] & 127
            candidates += 1
            if tier == 1:
                pass1_tier1 += 1
            else:
                pass1_tier2 += 1
            bucket_total[b] += 1

            if bucket_filter >= 0 and b != bucket_filter:
                continue

            repo_h31 = py_hash31_repo(repo.encode("utf-8"))
            cur = seen.get(h)
            if cur is None:
                seen[h] = [tier, score, repo_h31]
                unique_sigs += 1
                bucket_unique[b] += 1
                unique_checksum ^= h[0] ^ h[1]
                if tier == 1:
                    unique_tier1 += 1
                else:
                    unique_tier2 += 1
            else:
                deduped_exact += 1
                bucket_dups[b] += 1
                if repo_h31 != cur[2]:
                    deduped_cross_repo += 1
                if tier < cur[0] or (tier == cur[0] and score > cur[1]):
                    if cur[0] == 2 and tier == 1:
                        unique_tier2 -= 1
                        unique_tier1 += 1
                    cur[0] = tier
                    cur[1] = score

    nonempty = sum(1 for c in bucket_total if c > 0)
    return {
        "bytes": bytes_processed,
        "records": records_read,
        "stubs_input": stubs_input,
        "stubs_demoted": stubs_demoted,
        "dropped_filtered": dropped_filtered,
        "dropped_empty": dropped_empty,
        "candidates": candidates,
        "pass1_tier1": pass1_tier1,
        "pass1_tier2": pass1_tier2,
        "unique_sigs": unique_sigs,
        "unique_tier1": unique_tier1,
        "unique_tier2": unique_tier2,
        "deduped_exact": deduped_exact,
        "deduped_cross_repo": deduped_cross_repo,
        "overflows": 0,
        "nonempty_buckets": nonempty,
        "min_bucket": min(bucket_total),
        "max_bucket": max(bucket_total),
        "checksum": f"{unique_checksum:016x}",
        "bucket_total": bucket_total,
        "bucket_unique": bucket_unique,
        "bucket_dups": bucket_dups,
    }


# ===========================================================================
# Idiomatic `unify_streaming.py`-Style Python Pass-1 Baseline (C-backed re +
# blake2b + substring fast paths — honest apples-to-apples benchmark baseline!)
# ===========================================================================

IDIOM_WS_RE = re.compile(r"\s+")
IDIOM_LINE_COMMENT_RE = re.compile(r"--[^\n]*")
IDIOM_BLOCK_COMMENT_RE = re.compile(r"/-[\s\S]*?-/")
IDIOM_DOC_RE = re.compile(r"/--([\s\S]*?)-/")
IDIOM_PRIV_RE = re.compile(r"^\s*(?:@\[[^\]]*\]\s*)*private(?![A-Za-z0-9_'])")
IDIOM_UNPROVEN_RE = re.compile(r"(?<![A-Za-z0-9_'])(?:sorry|admit|native_decide)(?![A-Za-z0-9_'])")
IDIOM_DECL_FULL_RE = re.compile(
    r"^(?:@\[[^\]]*\]\s*)*(?:private |protected |noncomputable |partial |unsafe |local |scoped )*"
    r"(?:theorem|lemma|def|structure|abbrev|inductive|class|axiom|conjecture) [A-Za-z0-9_'.]+ ?"
)
IDIOM_TEST_FIXTURE_RE = re.compile(
    r"/(?:test|tests|benchmark|benchmarks|golden|goldens|example|examples)/|Goldens\.lean$|Benchmarks\.lean$",
    re.I,
)


def _idiom_strip_comments(text: str, sep: str = "") -> str:
    """Fast path via C-backed regex when non-nested & no `--`/`/-` interaction; exact stack fallback otherwise."""
    has_block = "/-" in text
    has_line = "--" in text
    if not has_block:
        return IDIOM_LINE_COMMENT_RE.sub(sep, text) if has_line else text
    if not has_line and text.count("/-") == 1 and text.count("-/") == 1:
        return IDIOM_BLOCK_COMMENT_RE.sub(sep, text)
    # Exact nested block + line comment stripper (handles `/- /- -/ -/`, `-- /-`, `/- -- -/`, `/-/`)
    parts: List[str] = []
    n = len(text)
    i = 0
    depth = 0
    seg_start = 0
    while i < n:
        if depth == 0:
            if text[i] == "/" and i + 1 < n and text[i + 1] == "-":
                if i > seg_start:
                    parts.append(text[seg_start:i])
                if sep:
                    parts.append(sep)
                depth = 1
                i += 2
                continue
            if text[i] == "-" and i + 1 < n and text[i + 1] == "-":
                nl = text.find("\n", i + 2)
                if nl < 0:
                    if i > seg_start:
                        parts.append(text[seg_start:i])
                    seg_start = n
                    break
                if i > seg_start:
                    parts.append(text[seg_start:i])
                seg_start = nl
                i = nl + 1
                continue
            i += 1
        else:
            if text[i] == "/" and i + 1 < n and text[i + 1] == "-":
                depth += 1
                i += 2
            elif text[i] == "-" and i + 1 < n and text[i + 1] == "/":
                depth -= 1
                i += 2
                if depth == 0:
                    seg_start = i
            else:
                i += 1
    if depth == 0 and seg_start < n:
        parts.append(text[seg_start:])
    return "".join(parts)


def _idiom_has_unproven(text: str) -> bool:
    if not text:
        return False
    if "sorry" not in text and "admit" not in text and "native_decide" not in text:
        return False
    return bool(IDIOM_UNPROVEN_RE.search(_idiom_strip_comments(text, sep=" ")))


def run_idiomatic_python_pass1(jsonl_path: Path) -> Dict[str, Any]:
    """
    Idiomatic `unify_streaming.py`-style Python Pass-1 + 128-bucket dedup baseline:
    uses C-backed `json.loads`, `"sorry" not in text` fast paths, compiled `re`
    regexes, and C-backed `hashlib.blake2b` (128-bit digest + `h[0] & 127` bucketing).
    """
    bytes_processed = jsonl_path.stat().st_size
    records_read = 0
    stubs_input = 0
    stubs_demoted = 0
    dropped_filtered = 0
    dropped_empty = 0
    candidates = 0
    pass1_tier1 = 0
    pass1_tier2 = 0
    unique_sigs = 0
    unique_tier1 = 0
    unique_tier2 = 0
    deduped_exact = 0
    deduped_cross_repo = 0

    bucket_total = [0] * NUM_BUCKETS
    # Map 16-byte blake2b sig digest -> [tier, score, first_repo]
    seen: Dict[bytes, List[Any]] = {}

    blake2b = hashlib.blake2b
    loads = json.loads
    ws_sub = IDIOM_WS_RE.sub
    decl_match = IDIOM_DECL_FULL_RE.match
    doc_search = IDIOM_DOC_RE.search
    priv_match = IDIOM_PRIV_RE.match
    test_search = IDIOM_TEST_FIXTURE_RE.search

    with jsonl_path.open("rb") as fh:
        for raw_line in fh:
            if not raw_line.strip():
                continue
            rec = loads(raw_line)
            records_read += 1

            source = rec.get("source") or ""
            verified = int(rec.get("verified", 0))
            if verified != 1 or source == "upstream_lean_stub":
                stubs_input += 1
                continue

            meta = rec.get("metadata")
            if not isinstance(meta, dict):
                meta = {}
            repo = meta.get("repo") or "unknown"
            rel_file = meta.get("file") or ""
            kind = meta.get("kind") or ""
            stmt = rec.get("statement") or ""
            body = rec.get("proof_or_body") or ""

            if kind in STUB_KINDS or _idiom_has_unproven(stmt) or _idiom_has_unproven(body):
                stubs_demoted += 1
                continue

            if rel_file and ("/Generated/" in rel_file or test_search(rel_file)):
                dropped_filtered += 1
                continue

            stmt_clean = ws_sub(" ", _idiom_strip_comments(stmt)).strip()[:STMT_CLEAN_CAP]
            if not stmt_clean:
                dropped_empty += 1
                continue
            body_clean_len = len(ws_sub(" ", _idiom_strip_comments(body)).strip()[:BODY_CLEAN_CAP])

            is_priv = ("private" in stmt[:80]) and bool(priv_match(stmt))
            has_doc = False
            if "/--" in stmt:
                dm = doc_search(stmt)
                if dm and len(dm.group(1).strip()) >= 30:
                    has_doc = True
            capped = body_clean_len if body_clean_len <= 2000 else 2000
            if is_priv and body_clean_len < 200:
                tier, score = 2, 15
            elif kind in ("structure", "class", "inductive"):
                tier, score = (1, 130) if (len(stmt_clean) + body_clean_len) >= 120 else (2, 30)
            elif kind in ("theorem", "lemma"):
                if has_doc and body_clean_len >= 60:
                    tier, score = 1, 170 + capped // 10
                elif body_clean_len >= 160:
                    tier, score = 1, 130 + capped // 10
                else:
                    tier, score = 2, 35
            elif kind in ("def", "abbrev"):
                tier, score = (1, 120) if (has_doc and body_clean_len >= 140) else (2, 25)
            else:
                tier, score = 2, 20

            m = decl_match(stmt_clean)
            sig_key = stmt_clean[m.end() :] if m else stmt_clean
            if len(sig_key) >= 20:
                sig_hash = blake2b(b"\x00" + sig_key.encode("utf-8"), digest_size=16).digest()
            else:
                sig_hash = blake2b(b"\x01" + str(rec.get("doc_id") or "").encode("utf-8"), digest_size=16).digest()

            b = sig_hash[0] & 127
            candidates += 1
            if tier == 1:
                pass1_tier1 += 1
            else:
                pass1_tier2 += 1
            bucket_total[b] += 1

            cur = seen.get(sig_hash)
            if cur is None:
                seen[sig_hash] = [tier, score, repo]
                unique_sigs += 1
                if tier == 1:
                    unique_tier1 += 1
                else:
                    unique_tier2 += 1
            else:
                deduped_exact += 1
                if repo != cur[2]:
                    deduped_cross_repo += 1
                if tier < cur[0] or (tier == cur[0] and score > cur[1]):
                    if cur[0] == 2 and tier == 1:
                        unique_tier2 -= 1
                        unique_tier1 += 1
                    cur[0] = tier
                    cur[1] = score

    return {
        "bytes": bytes_processed,
        "records": records_read,
        "stubs_input": stubs_input,
        "stubs_demoted": stubs_demoted,
        "dropped_filtered": dropped_filtered,
        "dropped_empty": dropped_empty,
        "candidates": candidates,
        "pass1_tier1": pass1_tier1,
        "pass1_tier2": pass1_tier2,
        "unique_sigs": unique_sigs,
        "unique_tier1": unique_tier1,
        "unique_tier2": unique_tier2,
        "deduped_exact": deduped_exact,
        "deduped_cross_repo": deduped_cross_repo,
        "nonempty_buckets": sum(1 for c in bucket_total if c > 0),
    }


def parse_zc_output(stdout: str) -> Dict[str, Any]:
    out: Dict[str, Any] = {}
    for raw in stdout.splitlines():
        line = raw.strip()
        if line.startswith("STREAM_SUMMARY "):
            for tok in line.split()[1:]:
                k, v = tok.split("=", 1)
                if k == "checksum":
                    out[k] = v
                else:
                    out[k] = int(v)
        elif line.startswith("BUCKETS_TOTAL ["):
            inner = line[len("BUCKETS_TOTAL [") : -1]
            out["bucket_total"] = [int(x) for x in inner.split(",") if x]
        elif line.startswith("BUCKETS_UNIQUE ["):
            inner = line[len("BUCKETS_UNIQUE [") : -1]
            out["bucket_unique"] = [int(x) for x in inner.split(",") if x]
        elif line.startswith("BUCKETS_DUPS ["):
            inner = line[len("BUCKETS_DUPS [") : -1]
            out["bucket_dups"] = [int(x) for x in inner.split(",") if x]
    assert "records" in out and "checksum" in out, f"Missing STREAM_SUMMARY in:\n{stdout}"
    return out


def assert_bit_identical(zc_res: Dict[str, Any], py_res: Dict[str, Any], label: str) -> None:
    keys = [
        "bytes",
        "records",
        "stubs_input",
        "stubs_demoted",
        "dropped_filtered",
        "dropped_empty",
        "candidates",
        "pass1_tier1",
        "pass1_tier2",
        "unique_sigs",
        "unique_tier1",
        "unique_tier2",
        "deduped_exact",
        "deduped_cross_repo",
        "overflows",
        "nonempty_buckets",
        "min_bucket",
        "max_bucket",
        "checksum",
    ]
    for k in keys:
        assert zc_res[k] == py_res[k], (
            f"[{label}] Mismatch on `{k}`: ZC={zc_res[k]!r} vs Python={py_res[k]!r}"
        )
    for arr_key in ("bucket_total", "bucket_unique", "bucket_dups"):
        if arr_key in zc_res:
            assert zc_res[arr_key] == py_res[arr_key], (
                f"[{label}] Mismatch on `{arr_key}`"
            )


# ===========================================================================
# Synthetic Edge-Case & 50,000-Record Realistic Lean 4 JSONL Generators
# ===========================================================================


def write_edge_case_jsonl(path: Path) -> None:
    """Adversarial Lean 4 edge cases covering every comment, stub, filter & dedup nuance."""
    recs = [
        # 1. Nested block comments hiding sorry/admit/native_decide -> VERIFIED (NOT a stub!)
        {
            "doc_id": "edge:nested_comments_ok",
            "source": "upstream_lean",
            "statement": "/-- This docstring is definitely longer than thirty characters for Tier 1 testing. -/\ntheorem Nested.ok /- outer /- sorry admit -/ native_decide -/ (n : Nat) : n + 0 = n",
            "proof_or_body": ":= by\n  /- /- sorry -/ admit -/\n  -- native_decide\n  induction n with | zero => rfl | succ k ih => simp [Nat.add_zero, ih]",
            "verified": 1,
            "metadata": {"repo": "mathlib4", "file": "Mathlib/Data/Nat/Basic.lean", "kind": "theorem", "name": "Nested.ok"},
        },
        # 2. Cross-repo exact duplicate of #1 with different name, attrs, comments, whitespace (Tier 2 -> loses to #1)
        {
            "doc_id": "edge:nested_comments_dup_repo2",
            "source": "upstream_lean",
            "statement": "@[simp] lemma OtherRepo.nat_add_zero\n  (n : Nat)\n  : n + 0 = n -- trailing line comment",
            "proof_or_body": ":= by simp",
            "verified": 1,
            "metadata": {"repo": "formal_book", "file": "Book/Nat.lean", "kind": "lemma", "name": "nat_add_zero"},
        },
        # 3. Non-stub identifiers containing sorry/admit/native_decide -> VERIFIED!
        {
            "doc_id": "edge:ident_not_stub",
            "source": "upstream_lean",
            "statement": "theorem sorry_not_a_stub (admit2 : Nat) (sorry' : Nat) : my_native_decide admit2 sorry' = admit2",
            "proof_or_body": ":= by\n  have h_sorry_aux := sorry_not_a_stub_helper\n  have h_admit := admit_lemma\n  have h_nd := native_decide_eq\n  exact h_nd",
            "verified": 1,
            "metadata": {"repo": "mathlib4", "file": "Mathlib/Logic/Ident.lean", "kind": "theorem", "name": "sorry_not_a_stub"},
        },
        # 4. Real sorry AFTER nested block comments -> DEMOTED STUB!
        {
            "doc_id": "edge:real_sorry_after_nested",
            "source": "upstream_lean",
            "statement": "theorem RealStub.after_nested (x : Int) : x * 1 = x",
            "proof_or_body": ":= by /- outer /- inner -/ -/ sorry",
            "verified": 1,
            "metadata": {"repo": "mathlib4", "file": "Mathlib/Int.lean", "kind": "theorem", "name": "after_nested"},
        },
        # 5. Line comment containing `/-` MUST NOT swallow next line's `sorry` -> DEMOTED STUB!
        {
            "doc_id": "edge:line_comment_open_block_trap",
            "source": "upstream_lean",
            "statement": "theorem RealStub.line_trap (x : Int) : x + 1 = 1 + x",
            "proof_or_body": ":= by\n  -- /- this does NOT open a block comment!\n  sorry",
            "verified": 1,
            "metadata": {"repo": "mathlib4", "file": "Mathlib/Int.lean", "kind": "theorem", "name": "line_trap"},
        },
        # 6. Block comment containing `--` MUST still close at `-/` so trailing `admit` is caught -> DEMOTED STUB!
        {
            "doc_id": "edge:block_comment_dashes_trap",
            "source": "upstream_lean",
            "statement": "theorem RealStub.block_dash_trap (x : Nat) : x = x",
            "proof_or_body": ":= by /- -- -/ admit",
            "verified": 1,
            "metadata": {"repo": "mathlib4", "file": "Mathlib/Nat.lean", "kind": "theorem", "name": "block_dash_trap"},
        },
        # 7. Real `native_decide` outside comments -> DEMOTED STUB!
        {
            "doc_id": "edge:real_native_decide",
            "source": "upstream_lean",
            "statement": "theorem RealStub.nd_check (n : Nat) : n < n + 1",
            "proof_or_body": ":= by foo/-split-/native_decide",
            "verified": 1,
            "metadata": {"repo": "compfiles", "file": "Compfiles/Imo.lean", "kind": "theorem", "name": "nd_check"},
        },
        # 8. Real `sorry` inside statement itself -> DEMOTED STUB!
        {
            "doc_id": "edge:sorry_in_stmt",
            "source": "upstream_lean",
            "statement": "theorem RealStub.in_stmt (h : sorry) : True",
            "proof_or_body": ":= trivial",
            "verified": 1,
            "metadata": {"repo": "mathlib4", "file": "Mathlib/Stmt.lean", "kind": "theorem", "name": "in_stmt"},
        },
        # 9. `/-/` edge case: `/-` opens comment, trailing `/` does NOT close it; real `-/` closes it, then `sorry` -> DEMOTED STUB!
        {
            "doc_id": "edge:slash_dash_slash_trap",
            "source": "upstream_lean",
            "statement": "theorem RealStub.sds (a : Nat) : a + a = 2 * a",
            "proof_or_body": ":= by /-/ still inside comment -/ sorry",
            "verified": 1,
            "metadata": {"repo": "mathlib4", "file": "Mathlib/Sds.lean", "kind": "theorem", "name": "sds"},
        },
        # 10. Input stub (`verified=0`) -> stubs_input
        {
            "doc_id": "edge:unverified_input",
            "source": "upstream_lean",
            "statement": "theorem Unverified.thm (x : Nat) : x = x",
            "proof_or_body": ":= rfl",
            "verified": 0,
            "metadata": {"repo": "formal_conjectures", "file": "Conjectures/C1.lean", "kind": "theorem", "name": "thm"},
        },
        # 11. Input stub (`source=upstream_lean_stub`) -> stubs_input
        {
            "doc_id": "edge:stub_source",
            "source": "upstream_lean_stub",
            "statement": "theorem StubSrc.thm (x : Nat) : x = x",
            "proof_or_body": ":= rfl",
            "verified": 1,
            "metadata": {"repo": "formal_conjectures", "file": "Conjectures/C2.lean", "kind": "theorem", "name": "thm"},
        },
        # 12. Axiom kind -> stubs_demoted
        {
            "doc_id": "edge:axiom_kind",
            "source": "upstream_lean",
            "statement": "axiom Choice.my_ax (alpha : Type) : Nonempty alpha -> alpha",
            "proof_or_body": "",
            "verified": 1,
            "metadata": {"repo": "mathlib4", "file": "Mathlib/Axiom.lean", "kind": "axiom", "name": "my_ax"},
        },
        # 13. Filtered test file -> dropped_filtered
        {
            "doc_id": "edge:filtered_test",
            "source": "upstream_lean",
            "statement": "theorem Test.foo (n : Nat) : n + 1 = Nat.succ n",
            "proof_or_body": ":= rfl",
            "verified": 1,
            "metadata": {"repo": "mathlib4", "file": "Mathlib/Tests/NatTest.lean", "kind": "theorem", "name": "foo"},
        },
        # 14. Filtered Generated file -> dropped_filtered
        {
            "doc_id": "edge:filtered_gen",
            "source": "upstream_lean",
            "statement": "theorem Gen.bar (n : Nat) : n + 2 = Nat.succ (Nat.succ n)",
            "proof_or_body": ":= rfl",
            "verified": 1,
            "metadata": {"repo": "mathlib4", "file": "Mathlib/Generated/Auto.lean", "kind": "theorem", "name": "bar"},
        },
        # 15. Empty cleaned statement (comment-only) -> dropped_empty
        {
            "doc_id": "edge:empty_stmt",
            "source": "upstream_lean",
            "statement": "/- only a comment -/ -- and a line comment\n   ",
            "proof_or_body": ":= rfl",
            "verified": 1,
            "metadata": {"repo": "mathlib4", "file": "Mathlib/Empty.lean", "kind": "lemma", "name": "empty"},
        },
        # 16. Tier-2 first, then promoted to Tier-1 by cross-repo duplicate (#17)!
        {
            "doc_id": "edge:promo_t2",
            "source": "upstream_lean",
            "statement": "private lemma Repo1.farkas_short (A : Matrix m n Rat) (b : m -> Rat) : FarkasAlt A b",
            "proof_or_body": ":= by exact farkas_core A b",
            "verified": 1,
            "metadata": {"repo": "farkas_lean", "file": "Farkas/Core.lean", "kind": "lemma", "name": "farkas_short"},
        },
        # 17. Same normalized sig as #16, with docstring + long proof -> promotes Tier-2 to Tier-1!
        {
            "doc_id": "edge:promo_t1",
            "source": "upstream_lean",
            "statement": "/-- Canonical Farkas lemma certificate theorem with full documentation text. -/\ntheorem Repo2.farkas_main (A : Matrix m n Rat) (b : m -> Rat) : FarkasAlt A b",
            "proof_or_body": ":= by\n  intro h_infeas\n  obtain ⟨y, hy_nonneg, hy_dual⟩ := polyhedral_cone_separation A b h_infeas\n  exact ⟨y, hy_nonneg, hy_dual⟩",
            "verified": 1,
            "metadata": {"repo": "leanprover_lp", "file": "LP/Farkas.lean", "kind": "theorem", "name": "farkas_main"},
        },
        # 18 & 19. Short signatures (< 20 bytes) MUST NOT merge across distinct doc_ids!
        {
            "doc_id": "edge:short_sig_1",
            "source": "upstream_lean",
            "statement": "theorem Short.a : True",
            "proof_or_body": ":= trivial",
            "verified": 1,
            "metadata": {"repo": "mathlib4", "file": "Mathlib/Short1.lean", "kind": "theorem", "name": "a"},
        },
        {
            "doc_id": "edge:short_sig_2",
            "source": "upstream_lean",
            "statement": "theorem Short.b : True",
            "proof_or_body": ":= trivial",
            "verified": 1,
            "metadata": {"repo": "formal_book", "file": "Book/Short2.lean", "kind": "theorem", "name": "b"},
        },
        # 20. Unicode escapes (`\u2200`, `\u2192`, surrogate pair `\uD835\uDC00` = 𝐀) & raw UTF-8 duplicate (#21)
        {
            "doc_id": "edge:unicode_escaped",
            "source": "upstream_lean",
            "statement": "theorem Uni.escaped (\u2200 x : \U0001D400, x \u2192 x) : True := by trivial",
            "proof_or_body": ":= by intro h; exact trivial",
            "verified": 1,
            "metadata": {"repo": "carleson", "file": "Carleson/Uni.lean", "kind": "theorem", "name": "escaped"},
        },
        {
            "doc_id": "edge:unicode_raw",
            "source": "upstream_lean",
            "statement": "lemma Uni.raw (\u2200 x : \U0001D400, x \u2192 x) : True := by trivial",
            "proof_or_body": ":= by intro h; exact trivial",
            "verified": 1,
            "metadata": {"repo": "physlib", "file": "PhysLib/Uni.lean", "kind": "lemma", "name": "raw"},
        },
    ]

    with path.open("w", encoding="utf-8") as fh:
        for idx, r in enumerate(recs):
            # Force \uXXXX ASCII escaping on record #20 (index 19) and raw UTF-8 on #21 (index 20)
            ensure_ascii = (idx == 19)
            fh.write(json.dumps(r, ensure_ascii=ensure_ascii, separators=(",", ":")))
            # Leave blank line in the middle and NO trailing newline on the final record!
            if idx == 5:
                fh.write("\n\n")
            elif idx + 1 < len(recs):
                fh.write("\n")


def generate_benchmark_jsonl(path: Path, num_records: int = 50000) -> int:
    """Generate a realistic ~25 MiB (50,000-record) Lean 4 declaration JSONL corpus."""
    repos = (
        "mathlib4",
        "carleson",
        "prime_number_theorem_and",
        "imperial_flt",
        "sphere_packing_lean",
        "formal_book",
        "physlib",
        "farkas_lean",
        "compcert4lean",
        "iris_lean",
    )
    kinds = ("theorem", "lemma", "def", "structure", "abbrev")
    domains = ("Algebra", "Analysis", "NumberTheory", "Combinatorics", "Topology", "Polyhedral", "Spectral", "Logic")

    t1_doc = "/-- Verified formalization of the spectral and algebraic invariant for Lean 4 math RAG indexing. -/\n"
    long_proof = (
        ":= by\n"
        "  intro h_hyp h_pos\n"
        "  /- nested /- proof note -/ verified step -/\n"
        "  have h1 := Finset.sum_nonneg (fun i hi => mul_nonneg (h_pos i hi) (h_pos i hi))\n"
        "  have h2 := le_trans h1 (Finset.sum_le_sum (fun i _ => h_hyp i))\n"
        "  -- finish via exact linear combination\n"
        "  exact le_trans h2 (by ring_nf; linarith)\n"
    )
    short_proof = ":= by\n  -- trivial one-liner\n  simp [Nat.add_comm, Nat.add_assoc]"
    stub_proof_sorry = ":= by\n  intro h\n  sorry"
    stub_proof_nd = ":= by\n  native_decide"

    with path.open("w", encoding="utf-8", buffering=1 << 20) as fh:
        for i in range(num_records):
            repo = repos[i % len(repos)]
            dom = domains[(i // 3) % len(domains)]
            kind = kinds[i % len(kinds)]
            mod = i % 20

            # 25% exact cross-repo duplicates (12,500 records across 5 mod slots)
            if mod == 4:
                sig_id = i - 4  # duplicates mod=0 (verified unique)
                is_dup = True
            elif mod == 8:
                sig_id = i - 2  # duplicates mod=6 (verified unique)
                is_dup = True
            elif mod == 12:
                sig_id = i - 2  # duplicates mod=10 (verified unique)
                is_dup = True
            elif mod == 16:
                sig_id = i - 2  # duplicates mod=14 (verified unique)
                is_dup = True
            elif mod == 18:
                sig_id = i - 4  # 3rd copy of mod=14 (multi-repo merge!)
                is_dup = True
            else:
                sig_id = i
                is_dup = False
            if is_dup:
                repo = repos[(i + 3) % len(repos)]

            verified = 1
            source = "upstream_lean"
            rel_file = f"{dom}/Mod{sig_id % 64}/File{sig_id % 16}.lean"

            if mod == 1:
                verified = 0  # 5% input stubs
                body = short_proof
            elif mod == 2:
                body = stub_proof_sorry if (i % 40 == 2) else stub_proof_nd  # 5% demoted stubs
            elif mod == 3:
                rel_file = f"{dom}/Tests/Fixture{i % 16}.lean"  # 5% filtered tests
                body = short_proof
            elif mod in (5, 7, 9, 11, 13):
                body = long_proof
            else:
                body = short_proof

            prefix = t1_doc if (mod in (5, 9, 13)) else ""
            attr = "@[simp] " if (i % 6 == 0) else ""
            decl_name = f"{dom}.decl_{i}"
            stmt = (
                f"{prefix}{attr}{kind} {decl_name} "
                f"(n k : Nat) (x y : Int) (h : n + {sig_id} <= k + {sig_id * 3 + 1}) : "
                f"x * (n + {sig_id}) + y <= x * (k + {sig_id * 3 + 1}) + y -- sig_{sig_id}"
            )
            rec = {
                "doc_id": f"{repo}:{dom}.decl_{i}",
                "source": source,
                "title": f"{repo}:{decl_name} ({kind})",
                "statement": stmt,
                "proof_or_body": body,
                "verified": verified,
                "metadata": {
                    "repo": repo,
                    "file": rel_file,
                    "kind": kind,
                    "name": f"decl_{i}",
                },
            }
            fh.write(json.dumps(rec, ensure_ascii=False, separators=(",", ":")) + "\n")

    return path.stat().st_size


# ===========================================================================
# Test Steps
# ===========================================================================


def test_1_fmt_strict_build_zero_float() -> None:
    zc_files = sorted(SRC_DIR.glob("*.zc"))
    assert len(zc_files) == 3, f"Expected 3 .zc files in {SRC_DIR}, found {zc_files}"

    # 1a. zc fmt --check
    res_fmt = subprocess.run(
        [str(ZC_BIN), "fmt", "--check", *[str(f) for f in zc_files]],
        cwd=str(ROOT),
        capture_output=True,
        text=True,
    )
    assert res_fmt.returncode == 0, f"zc fmt --check failed:\n{res_fmt.stdout}\n{res_fmt.stderr}"

    # 1b. --strict-syntax --check-only
    res_chk = subprocess.run(
        [str(ZC_BIN), str(SRC_DIR / "main.zc"), "--check-only", "--strict-syntax"],
        cwd=str(ROOT),
        capture_output=True,
        text=True,
    )
    assert res_chk.returncode == 0, f"--strict-syntax failed:\n{res_chk.stdout}\n{res_chk.stderr}"

    # 1c. Zero-float static audit
    float_type_re = re.compile(r"\b(?:f32|f64|float|double)\b")
    float_lit_re = re.compile(r"(?<![A-Za-z0-9_.])\d+\.\d+(?![A-Za-z0-9_.])")
    for path in zc_files:
        text = path.read_text(encoding="utf-8")
        for lineno, raw_line in enumerate(text.splitlines(), 1):
            code = raw_line.split("//", 1)[0]
            code = re.sub(r'b?"[^"]*"', '""', code)
            assert not float_type_re.search(code), f"Float type in {path.name}:{lineno}"
            assert not float_lit_re.search(code), f"Float literal in {path.name}:{lineno}"

    # 1d. `zc build` in a temp copy of projects/zc_stream_unify (keeps repo clean!)
    with tempfile.TemporaryDirectory() as td:
        tmp_proj = Path(td) / "zc_stream_unify"
        shutil.copytree(PROJ_DIR, tmp_proj)
        res_bld = subprocess.run(
            [str(ZC_BIN), "build"],
            cwd=str(tmp_proj),
            capture_output=True,
            text=True,
        )
        assert res_bld.returncode == 0, f"zc build failed:\n{res_bld.stdout}\n{res_bld.stderr}"
        built_bin = tmp_proj / "out" / ("zc_stream_unify.exe" if os.name == "nt" else "zc_stream_unify")
        assert built_bin.exists(), f"Expected built binary at {built_bin}"
        res_self = subprocess.run([str(built_bin)], capture_output=True, text=True, check=True)
        assert "SELF_TEST ok=1" in res_self.stdout

    # 1e. `bin/zc --opt O3 --march native --strict-syntax`
    with tempfile.TemporaryDirectory() as td:
        out_bin = Path(td) / ("zsu_native.exe" if os.name == "nt" else "zsu_native")
        res_nat = subprocess.run(
            [
                str(ZC_BIN),
                str(SRC_DIR / "main.zc"),
                "--opt",
                "O3",
                "--march",
                "native",
                "--strict-syntax",
                "-o",
                str(out_bin),
            ],
            cwd=str(ROOT),
            capture_output=True,
            text=True,
        )
        assert res_nat.returncode == 0, f"bin/zc -O3 -march=native failed:\n{res_nat.stdout}\n{res_nat.stderr}"
        res_run = subprocess.run([str(out_bin)], capture_output=True, text=True, check=True)
        assert "SELF_TEST ok=1" in res_run.stdout

    print("[PASS] 1. zc fmt --check, --strict-syntax, zero-float audit, zc build, and -O3 --march native passed.")


def build_hardened_binaries(td_path: Path) -> Tuple[Path, Path]:
    cc = find_cc()
    c_out = td_path / "zc_stream_unify.c"
    wrap_c = td_path / "wrap_malloc.c"
    bin_o3 = td_path / "zsu_o3_nomalloc"
    bin_ubsan = td_path / "zsu_ubsan"

    subprocess.run(
        [
            str(ZC_BIN),
            str(SRC_DIR / "main.zc"),
            "--strict-syntax",
            "--emit-c",
            str(c_out),
        ],
        cwd=str(ROOT),
        check=True,
    )

    wrap_c.write_text(
        """
#include <stdlib.h>
#include <stdio.h>
void *__wrap_malloc(size_t n) { fprintf(stderr, "FORBIDDEN malloc(%zu)\\n", n); abort(); }
void *__wrap_calloc(size_t a, size_t b) { fprintf(stderr, "FORBIDDEN calloc(%zu,%zu)\\n", a, b); abort(); }
void *__wrap_realloc(void *p, size_t n) { (void)p; fprintf(stderr, "FORBIDDEN realloc(%zu)\\n", n); abort(); }
""",
        encoding="utf-8",
    )

    use_elf_wrap = sys.platform.startswith("linux")
    cmd_o3 = [
        cc,
        "-std=c11",
        "-O3",
        "-march=native",
        "-Wall",
        "-Wextra",
        "-Werror",
        "-UNDEBUG",
        "-I",
        str(CSRC_DIR),
        str(c_out),
        str(CSRC_DIR / "zclang_std_shim.c"),
    ]
    if use_elf_wrap:
        cmd_o3 += [
            str(wrap_c),
            "-Wl,--wrap=malloc",
            "-Wl,--wrap=calloc",
            "-Wl,--wrap=realloc",
        ]
    cmd_o3 += ["-lm", "-lpthread", "-o", str(bin_o3)]
    subprocess.run(cmd_o3, check=True)

    cmd_ub = [
        cc,
        "-std=c11",
        "-O2",
        "-Wall",
        "-Wextra",
        "-Werror",
        "-Wpedantic",
        "-UNDEBUG",
        "-fsanitize=undefined",
        "-fno-sanitize-recover=all",
        "-I",
        str(CSRC_DIR),
        str(c_out),
        str(CSRC_DIR / "zclang_std_shim.c"),
        "-lm",
        "-lpthread",
        "-o",
        str(bin_ubsan),
    ]
    subprocess.run(cmd_ub, check=True)
    return bin_o3, bin_ubsan


def test_2_parity_zero_malloc_and_ubsan(bin_o3: Path, bin_ubsan: Path, td_path: Path) -> None:
    edge_jsonl = td_path / "edge_cases.jsonl"
    write_edge_case_jsonl(edge_jsonl)

    py_ref = run_python_reference(edge_jsonl)
    # Sanity-check expected edge-case counts!
    assert py_ref["records"] == 21, py_ref
    assert py_ref["stubs_input"] == 2, py_ref        # #10 verified=0, #11 source=upstream_lean_stub
    assert py_ref["stubs_demoted"] == 7, py_ref      # #4,#5,#6,#7,#8,#9 + #12 axiom
    assert py_ref["dropped_filtered"] == 2, py_ref   # #13 /Tests/, #14 /Generated/
    assert py_ref["dropped_empty"] == 1, py_ref      # #15 comment-only stmt
    assert py_ref["candidates"] == 9, py_ref         # #1,#2,#3,#16,#17,#18,#19,#20,#21
    assert py_ref["unique_sigs"] == 6, py_ref        # {#1=#2}, {#3}, {#16=#17}, {#18}, {#19}, {#20=#21}
    assert py_ref["deduped_exact"] == 3, py_ref      # #2, #17, #21
    assert py_ref["deduped_cross_repo"] == 3, py_ref # all 3 dupes are cross-repo!
    assert py_ref["unique_tier1"] == 2, py_ref       # #1 (Tier 1) and #16->#17 (promoted to Tier 1!)
    assert py_ref["unique_tier2"] == 4, py_ref       # #3, #18, #19, #20

    res_o3 = subprocess.run(
        [str(bin_o3), str(edge_jsonl), "--verbose-buckets"],
        capture_output=True,
        text=True,
        check=True,
    )
    zc_o3 = parse_zc_output(res_o3.stdout)
    assert_bit_identical(zc_o3, py_ref, "edge_cases_o3_nomalloc")

    res_ub = subprocess.run(
        [str(bin_ubsan), str(edge_jsonl), "--verbose-buckets"],
        capture_output=True,
        text=True,
        check=True,
    )
    zc_ub = parse_zc_output(res_ub.stdout)
    assert_bit_identical(zc_ub, py_ref, "edge_cases_ubsan")

    # Verify idiomatic `unify_streaming.py`-style Python baseline also matches edge cases!
    py_idiom_edge = run_idiomatic_python_pass1(edge_jsonl)
    for k in (
        "records",
        "stubs_input",
        "stubs_demoted",
        "dropped_filtered",
        "dropped_empty",
        "candidates",
        "pass1_tier1",
        "pass1_tier2",
        "unique_sigs",
        "unique_tier1",
        "unique_tier2",
        "deduped_exact",
        "deduped_cross_repo",
    ):
        assert py_idiom_edge[k] == py_ref[k], (
            f"[edge_cases_idiomatic_python] Mismatch on `{k}`: "
            f"Idiomatic={py_idiom_edge[k]!r} vs ExactRef={py_ref[k]!r}"
        )

    # Also verify single-bucket streaming mode (`--bucket B`) on every occupied bucket!
    occupied_buckets = [b for b, cnt in enumerate(py_ref["bucket_total"]) if cnt > 0]
    assert len(occupied_buckets) >= 4
    for b in occupied_buckets:
        py_b = run_python_reference(edge_jsonl, bucket_filter=b)
        res_b = subprocess.run(
            [str(bin_o3), str(edge_jsonl), "--bucket", str(b), "--verbose-buckets"],
            capture_output=True,
            text=True,
            check=True,
        )
        zc_b = parse_zc_output(res_b.stdout)
        assert_bit_identical(zc_b, py_b, f"single_bucket_{b}")

    print(
        f"[PASS] 2. Strict C11 -O3 -Werror, --wrap=malloc (0 malloc), UBSan (-Wpedantic), "
        f"and exact Lean-4 edge-case parity passed ({py_ref['records']} records, "
        f"stubs={py_ref['stubs_input']}+{py_ref['stubs_demoted']}, "
        f"unique={py_ref['unique_sigs']}, dedup={py_ref['deduped_exact']}, "
        f"checksum={py_ref['checksum']})."
    )


def test_3_benchmark_50k(bin_o3: Path, bin_ubsan: Path, td_path: Path) -> None:
    bench_jsonl = td_path / "bench_50k.jsonl"
    n_recs = 50000
    size_bytes = generate_benchmark_jsonl(bench_jsonl, num_records=n_recs)
    size_mib = size_bytes / (1024.0 * 1024.0)
    size_mb = size_bytes / 1_000_000.0
    assert size_mib >= 20.0, f"Expected >= 20 MiB realistic 50k JSONL, got {size_mib:.2f} MiB"

    # Run 1 UBSan pass on full 50k dataset (~25 MiB) to prove 0 UB across chunk boundaries!
    res_ub = subprocess.run(
        [str(bin_ubsan), str(bench_jsonl), "--verbose-buckets"],
        capture_output=True,
        text=True,
        check=True,
    )
    zc_ub = parse_zc_output(res_ub.stdout)

    # Run exact 128-bit Python reference ONCE to verify bit-identical 128-bucket & checksum parity
    py_exact = run_python_reference(bench_jsonl)

    # Warmup + 5 timed runs for ZC (-O3 -march=native, 0 malloc)
    subprocess.run([str(bin_o3), str(bench_jsonl)], capture_output=True, text=True, check=True)
    zc_wall_s: List[float] = []
    zc_int_s: List[float] = []
    zc_last: Dict[str, Any] = {}
    for _ in range(5):
        t0 = time.perf_counter()
        res = subprocess.run(
            [str(bin_o3), str(bench_jsonl), "--verbose-buckets"],
            capture_output=True,
            text=True,
            check=True,
        )
        t1 = time.perf_counter()
        zc_wall_s.append(t1 - t0)
        zc_last = parse_zc_output(res.stdout)
        zc_int_s.append(zc_last["elapsed_us"] / 1_000_000.0)

    # Warmup + 5 timed runs for idiomatic `unify_streaming.py`-style Python Pass-1 baseline
    # (C-backed `"sorry" not in text` fast paths + compiled `re` + `hashlib.blake2b`)
    _ = run_idiomatic_python_pass1(bench_jsonl)
    py_wall_s: List[float] = []
    py_idiom_last: Dict[str, Any] = {}
    for _ in range(5):
        t0 = time.perf_counter()
        py_idiom_last = run_idiomatic_python_pass1(bench_jsonl)
        t1 = time.perf_counter()
        py_wall_s.append(t1 - t0)

    # Verify 100% bit-identical results across ZC (-O3/nomalloc), ZC (UBSan), and exact Python ref!
    assert_bit_identical(zc_last, py_exact, "bench_50k_o3_vs_exact_ref")
    assert_bit_identical(zc_ub, py_exact, "bench_50k_ubsan_vs_exact_ref")
    # Verify exact semantic count parity with the idiomatic `unify_streaming.py` Python baseline!
    for k in (
        "bytes",
        "records",
        "stubs_input",
        "stubs_demoted",
        "dropped_filtered",
        "dropped_empty",
        "candidates",
        "pass1_tier1",
        "pass1_tier2",
        "unique_sigs",
        "unique_tier1",
        "unique_tier2",
        "deduped_exact",
        "deduped_cross_repo",
        "nonempty_buckets",
    ):
        assert zc_last[k] == py_idiom_last[k], (
            f"[bench_50k_vs_idiomatic_python] Mismatch on `{k}`: "
            f"ZC={zc_last[k]!r} vs IdiomaticPython={py_idiom_last[k]!r}"
        )

    assert zc_last["nonempty_buckets"] == 128, f"Expected all 128 buckets populated, got {zc_last['nonempty_buckets']}"
    assert zc_last["overflows"] == 0, f"Unexpected table overflows: {zc_last['overflows']}"
    assert zc_last["deduped_exact"] >= 10000, f"Expected >=10000 exact duplicates, got {zc_last['deduped_exact']}"
    assert zc_last["deduped_cross_repo"] >= 10000, f"Expected >=10000 cross-repo duplicates, got {zc_last['deduped_cross_repo']}"

    med_zc_wall = statistics.median(zc_wall_s)
    med_zc_int = statistics.median(zc_int_s)
    med_py = statistics.median(py_wall_s)

    zc_wall_mbs = size_mb / med_zc_wall
    zc_int_mbs = size_mb / med_zc_int if med_zc_int > 0 else 0.0
    py_mbs = size_mb / med_py
    speedup_wall = med_py / med_zc_wall
    speedup_int = med_py / med_zc_int if med_zc_int > 0 else 0.0

    print(
        f"[PASS] 3. 50,000-record ({size_mib:.2f} MiB / {size_mb:.2f} MB) Lean-4 JSONL Benchmark "
        f"(median of 5 runs, BIT-IDENTICAL checksum={zc_last['checksum']}):"
    )
    print(
        f"          Counts: records={zc_last['records']} stubs={zc_last['stubs_input']}+{zc_last['stubs_demoted']} "
        f"filtered={zc_last['dropped_filtered']} candidates={zc_last['candidates']} "
        f"unique={zc_last['unique_sigs']} (T1={zc_last['unique_tier1']}, T2={zc_last['unique_tier2']}) "
        f"dedup={zc_last['deduped_exact']} (cross_repo={zc_last['deduped_cross_repo']}) "
        f"buckets=128/128 [min={zc_last['min_bucket']}, max={zc_last['max_bucket']}]"
    )
    print(
        f"          Python Pass-1 (idiomatic re+blake2b): {med_py * 1000.0:.2f} ms ({py_mbs:.1f} MB/s)"
    )
    print(
        f"          ZC (-O3 -march=native, 0 malloc)    : {med_zc_wall * 1000.0:.2f} ms wall ({zc_wall_mbs:.1f} MB/s, {speedup_wall:.1f}x faster) "
        f"| {med_zc_int * 1000.0:.2f} ms internal ({zc_int_mbs:.1f} MB/s, {speedup_int:.1f}x faster)"
    )
    assert speedup_wall >= 5.0, f"Expected >= 5.0x speedup over idiomatic Python, got {speedup_wall:.2f}x"


def main() -> int:
    test_1_fmt_strict_build_zero_float()
    with tempfile.TemporaryDirectory() as td:
        td_path = Path(td)
        bin_o3, bin_ubsan = build_hardened_binaries(td_path)
        test_2_parity_zero_malloc_and_ubsan(bin_o3, bin_ubsan, td_path)
        test_3_benchmark_50k(bin_o3, bin_ubsan, td_path)
    print("[ALL PASS] zc_stream_unify verified end-to-end.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
